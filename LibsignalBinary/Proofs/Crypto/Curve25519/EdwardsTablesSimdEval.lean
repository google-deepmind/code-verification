/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath -- proof-setup: allow-public-import

/-!
# AdvSIMD Evaluator Bridges & Window-Select Fast-Path Lemmas (`EdwardsTablesSimdEval`)

Pure evaluator equations for `BIT.16B`, `BIF.16B`, and `USRA.2D #51` plus shared `Reaches` / bitfield
helpers for `LookupTable::select` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval

open Arm64.Process (ProcessOutcome)
open Arm64 (
  VReg evalSimdThreeSameExt evalSimdThreeSameExtSatFlags
  evalSimdImmShiftNonZeroExt evalSimdImmShiftNonZeroExtSatFlags
  zipSimdLanes mapSimdLanes getSimdLane intToSimdLane aslRShr simdLaneUInt
)
open Carbon (
  SepProp MachineRegs Reaches CalleeSavedPreserved regsOwn ptsToUninit ptsToU128
  evalSimdThreeSamePure? evalSimdImmShiftPure?
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (mask51 bias16_0 bias16_k)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (SimdLow8 csp_iff)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath (
  w22OfByte w23OfByte w24OfByte dup_2d_const
)

theorem evalSimdThreeSamePure?_bit_16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    evalSimdThreeSamePure? pc true true 2#2 rm 3#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (rb.readVReg128 rd ^^^ ((rb.readVReg128 rd ^^^ rb.readVReg128 rn) &&& rb.readVReg128 rm))) := by
  dsimp only [evalSimdThreeSamePure?, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]

theorem evalSimdThreeSamePure?_bif_16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    evalSimdThreeSamePure? pc true true 3#2 rm 3#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (rb.readVReg128 rd ^^^ ((rb.readVReg128 rd ^^^ rb.readVReg128 rn) &&& ~~~rb.readVReg128 rm))) := by
  dsimp only [evalSimdThreeSamePure?, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]

theorem evalSimdImmShiftPure?_usra51_2d (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    evalSimdImmShiftPure? pc true true 9#4 5#3 2#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (zipSimdLanes true 64 (rb.readVReg128 rn) (rb.readVReg128 rd)
          fun lane acc => acc + intToSimdLane 64 (aslRShr (simdLaneUInt 64 lane) 51 false))) := by
  dsimp only [evalSimdImmShiftPure?, evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]
  rfl

@[expose] def sxtbInner32 (x : BitVec 64) : BitVec 32 :=
  ((x.truncate 32).zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) |||
    (if (x.truncate 32).getLsbD 7 = true then 18446744073709551615#64 else 0#64) &&&
      ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)).truncate 32

@[expose] def sbfx7Inner32 (x : BitVec 64) : BitVec 32 :=
  ((x.truncate 32).zeroExtend 64 >>> 7 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) |||
    (if (x.truncate 32).getLsbD 7 = true then 18446744073709551615#64 else 0#64) &&&
      ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).truncate 32

theorem sxtbInner32_byte (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    sxtbInner32 x = (w22OfByte d).truncate 32 := by
  have hb7 : (x.truncate 32).getLsbD 7 = ((d.zeroExtend 64).truncate 32).getLsbD 7 := by
    rw [← hx]; simp [BitVec.truncate_eq_setWidth]
  have hm8 : (x.truncate 32).zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) =
      ((d.zeroExtend 64).truncate 32).zeroExtend 64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) := by
    rw [← hx]
    have h255_lt : ∀ j : Fin 64, (255#64 : BitVec 64).getLsbD j.val = decide (j.val < 8) := by decide
    change _ &&& 255#64 = _ &&& 255#64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, h255_lt ⟨i, hi⟩]
    by_cases h8 : i < 8
    · simp [BitVec.truncate_eq_setWidth, hi, h8, show i < 32 by omega]
    · simp [h8]
  have heq : sxtbInner32 x = sxtbInner32 (d.zeroExtend 64) := by dsimp only [sxtbInner32]; rw [hb7, hm8]
  rw [heq]; clear heq hb7 hm8 hx x; revert d; decide

theorem sbfx7Inner32_byte (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    sbfx7Inner32 x = (w23OfByte d).truncate 32 := by
  have hb7 : (x.truncate 32).getLsbD 7 = ((d.zeroExtend 64).truncate 32).getLsbD 7 := by
    rw [← hx]; simp [BitVec.truncate_eq_setWidth]
  have hm1 : (x.truncate 32).zeroExtend 64 >>> 7 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) =
      ((d.zeroExtend 64).truncate 32).zeroExtend 64 >>> 7 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) := by
    rw [← hx]
    have h1_lt : ∀ j : Fin 64, (1#64 : BitVec 64).getLsbD j.val = decide (j.val = 0) := by decide
    change _ &&& 1#64 = _ &&& 1#64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, h1_lt ⟨i, hi⟩]
    by_cases h0 : i = 0
    · subst h0; simp [BitVec.truncate_eq_setWidth]
    · simp [h0]
  have heq : sbfx7Inner32 x = sbfx7Inner32 (d.zeroExtend 64) := by dsimp only [sbfx7Inner32]; rw [hb7, hm1]
  rw [heq]; clear heq hb7 hm1 hx x; revert d; decide

@[simp] theorem zext64_trunc32_w22 (d : BitVec 8) :
    ((w22OfByte d).truncate 32).zeroExtend 64 = w22OfByte d := by revert d; decide

@[simp] theorem zext64_trunc32_w23 (d : BitVec 8) :
    ((w23OfByte d).truncate 32).zeroExtend 64 = w23OfByte d := by revert d; decide

@[expose] def csetLoopW0Fast (d : BitVec 8) (k64 : BitVec 64) : BitVec 64 :=
  let w8 := (((w24OfByte d).truncate 32).zeroExtend 64 ^^^ (k64.truncate 32).zeroExtend 64).truncate 32 |>.zeroExtend 64
  let w8m := (w8 &&& 281470681808895#64).truncate 32
  let cmp := w8m != ((w23OfByte d).truncate 16).zeroExtend 32
  ((if cmp = true then (0#64).truncate 32 |>.zeroExtend 64
    else ((0#64).truncate 32 |>.zeroExtend 64) + 1#64).truncate 32).zeroExtend 64

theorem csetLoopW0Fast_byte (k : Fin 9) (hk : 1 ≤ k.val) (d : BitVec 8) :
    ((csetLoopW0Fast d (BitVec.ofNat 64 k.val)).truncate 8).zeroExtend 64 =
      if d.toInt.natAbs == k.val then 1#64 else 0#64 := by
  revert k hk d; decide

theorem ubfxSign_fast_byte (d : BitVec 8) :
    ((((((w22OfByte d).truncate 32).zeroExtend 64 >>> 7 &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).truncate 32).zeroExtend 64).truncate 8).zeroExtend 64 =
      if d.toInt < 0 then 1#64 else 0#64 := by
  revert d; decide

@[simp] theorem dup_2d_bias16_k :
    mapSimdLanes true 64 0#128 (fun _ => 36028797018963952#128) = bias16_k ++ bias16_k :=
  dup_2d_const bias16_k

@[simp] theorem dup_2d_mask51 :
    mapSimdLanes true 64 0#128 (fun _ => 2251799813685247#128) = mask51 ++ mask51 :=
  dup_2d_const mask51

@[simp] theorem dup_2d_ones :
    mapSimdLanes true 64 0#128 (fun _ => 18446744073709551615#128) =
      0xffffffffffffffffffffffffffffffff#128 :=
  dup_2d_const 0xffffffffffffffff#64

@[simp] theorem dup_2d_zero :
    mapSimdLanes true 64 0#128 (fun _ => 0#128) = 0#128 :=
  dup_2d_const 0#64

@[simp] theorem getSimdLane_64_1 (hi lo : BitVec 64) :
    getSimdLane (hi ++ lo) 64 1 = hi.zeroExtend 128 := by
  have hm : ∀ j : Fin 128, ((1#128 <<< 64 - 1#128) : BitVec 128).getLsbD j.val = decide (j.val < 64) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  dsimp only [getSimdLane]
  rw [BitVec.getLsbD_and, hm ⟨i, hi_lt⟩, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [hi_lt, h64, show ¬(64 + i < 64) by omega]
  · simp [hi_lt, h64, BitVec.getLsbD_of_ge hi i (by omega)]

@[simp] theorem truncate64_zext128 (x : BitVec 64) :
    (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi]

@[simp] theorem bv128_ext8_zero_l (n1 n0 : BitVec 64) :
    ((0#128 ++ (n1 ++ n0 : BitVec 128) : BitVec 256) >>> 64).truncate 128 = 0#64 ++ n1 := by
  have h0 : (0#128 : BitVec 128) = 0#64 ++ 0#64 := rfl
  rw [h0, EdwardsTablesSelectMath.bv128_ext8]

@[simp] theorem bv128_ext8_zero_r (m1 m0 : BitVec 64) :
    (((m1 ++ m0 : BitVec 128) ++ 0#128 : BitVec 256) >>> 64).truncate 128 = m0 ++ 0#64 := by
  have h0 : (0#128 : BitVec 128) = 0#64 ++ 0#64 := rfl
  rw [h0, EdwardsTablesSelectMath.bv128_ext8]

@[simp] theorem bv128_ext8_zero_both :
    ((0#128 ++ 0#128 : BitVec 256) >>> 64).truncate 128 = 0#128 := by decide

@[simp] theorem sub_bias2_mask51_eq (x : BitVec 64) :
    (2251799813684944#64 - x) &&& mask51 = (bias16_0 - x) &&& mask51 := by
  have hb : bias16_0 - x = (2251799813684944#64 - x) + 33776997205278720#64 := by
    rw [show bias16_0 = 2251799813684944#64 + 33776997205278720#64 by decide,
        BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.add_comm 33776997205278720#64 (-x), ← BitVec.add_assoc]
  have htr : ((2251799813684944#64 - x) + 33776997205278720#64).truncate 51 =
      (2251799813684944#64 - x).truncate 51 := by
    apply BitVec.eq_of_toNat_eq
    have hdvd : 2 ^ 51 ∣ 2 ^ 64 := ⟨2 ^ 13, by decide⟩
    have hk : (33776997205278720#64).toNat = 15 * 2 ^ 51 := by decide
    rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, hk,
        Nat.add_mul_mod_self_right _ 15 (2 ^ 51)]
  have hmsk : ∀ j : Fin 64, mask51.getLsbD j.val = decide (j.val < 51) := by decide
  have hm : ∀ u : BitVec 64, u &&& mask51 = (u.truncate 51).zeroExtend 64 := by
    intro u; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hmsk ⟨i, hi⟩]
    by_cases h51 : i < 51 <;> simp [BitVec.truncate_eq_setWidth, hi, h51]
  rw [hb, hm, hm, htr]

theorem simdLow8_of_csp {rb0 rb1 rb2 : MachineRegs}
    (h1 : SimdLow8 rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) :
    SimdLow8 rb0 rb2 := by
  dsimp only [SimdLow8] at h1 ⊢
  rw [csp_iff] at h2
  rcases h1 with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  rcases h2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, t8, t9, t10, t11, t12, t13, t14, t15⟩
  exact ⟨t8.trans s8, t9.trans s9, t10.trans s10, t11.trans s11,
         t12.trans s12, t13.trans s13, t14.trans s14, t15.trans s15⟩

theorem forget_u128_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (v : BitVec 128)
    (h : Reaches onExit pc (P ∗ ptsToUninit addr 16 ∗ Q) post) :
    Reaches onExit pc (P ∗ ptsToU128 addr .full v ∗ Q) post := by
  refine Reaches.bupd_left (Q := P ∗ ptsToUninit addr 16 ∗ Q) ?_ h
  dsimp only [ptsToU128]
  sep_frame <;> simp [Carbon.length_leBytes128]

theorem reaches_bind_regs1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R : SepProp} {rbExp : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb : MachineRegs, rb = rbExp → Reaches onExit pc (C ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (C ∗ regsOwn rbExp ∗ R) post :=
  h rbExp rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSimdEval
