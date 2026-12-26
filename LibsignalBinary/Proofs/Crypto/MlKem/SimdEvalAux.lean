/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import

/-!
# AdvSIMD Lane & Bit-Mask Helpers (`LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux`)

Internal lane-extraction, mask, and shift helper lemmas supporting
`LibsignalBinary.Proofs.Crypto.MlKem.SimdEval` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux

open Arm64 (
  zipSimdLanes mapSimdLanes aslRShr simdLaneSInt simdLaneUInt intToSimdLane
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 lane64 pack8x16 pack2x64 ext_lane16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdMul8h)

theorem ext_lane64 {u v : BitVec 128} (h0 : lane64 u ⟨0, by decide⟩ = lane64 v ⟨0, by decide⟩)
    (h1 : lane64 u ⟨1, by decide⟩ = lane64 v ⟨1, by decide⟩) : u = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · have := congrArg (fun x => x.getLsbD k) h0
    simpa [lane64, hk64] using this
  · have hk' : k - 64 < 64 := by omega
    have heq : 64 + (k - 64) = k := by omega
    have := congrArg (fun x => x.getLsbD (k - 64)) h1
    simpa [lane64, hk', heq] using this

theorem getLsbD_eq_testBit_toNat {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = x.toNat.testBit i := by
  by_cases hi : i < w
  · rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
  · have hlt : x.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [BitVec.getLsbD_of_ge x i (by omega)]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

@[simp] theorem getLsbD_0xffff_128 (t : Nat) : (0xffff#128).getLsbD t = decide (t < 16) := by
  by_cases ht : t < 16
  · have hf : ∀ i : Fin 16, (0xffff#128).getLsbD i.val = true := by decide
    simpa [ht] using hf ⟨t, ht⟩
  · have hdiv : (0xffff#128).toNat / 2 ^ t = 0 := Nat.div_eq_of_lt (calc
      (0xffff#128).toNat < 2 ^ 16 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega))
    rw [getLsbD_eq_testBit_toNat]; dsimp only [Nat.testBit]; rw [Nat.shiftRight_eq_div_pow, hdiv]; simp [ht]

@[simp] theorem getLsbD_0xffff_64 (t : Nat) : (0xffff#64).getLsbD t = decide (t < 16) := by
  by_cases ht : t < 16
  · have hf : ∀ i : Fin 16, (0xffff#64).getLsbD i.val = true := by decide
    simpa [ht] using hf ⟨t, ht⟩
  · have hdiv : (0xffff#64).toNat / 2 ^ t = 0 := Nat.div_eq_of_lt (calc
      (0xffff#64).toNat < 2 ^ 16 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega))
    rw [getLsbD_eq_testBit_toNat]; dsimp only [Nat.testBit]; rw [Nat.shiftRight_eq_div_pow, hdiv]; simp [ht]

@[simp] theorem getLsbD_0xffffffff_64 (t : Nat) : (0xffffffff#64).getLsbD t = decide (t < 32) := by
  by_cases ht : t < 32
  · have hf : ∀ i : Fin 32, (0xffffffff#64).getLsbD i.val = true := by decide
    simpa [ht] using hf ⟨t, ht⟩
  · have hdiv : (0xffffffff#64).toNat / 2 ^ t = 0 := Nat.div_eq_of_lt (calc
      (0xffffffff#64).toNat < 2 ^ 32 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega))
    rw [getLsbD_eq_testBit_toNat]; dsimp only [Nat.testBit]; rw [Nat.shiftRight_eq_div_pow, hdiv]; simp [ht]

@[simp] theorem getLsbD_0xffffffff_128 (t : Nat) : (0xffffffff#128).getLsbD t = decide (t < 32) := by
  by_cases ht : t < 32
  · have hf : ∀ i : Fin 32, (0xffffffff#128).getLsbD i.val = true := by decide
    simpa [ht] using hf ⟨t, ht⟩
  · have hdiv : (0xffffffff#128).toNat / 2 ^ t = 0 := Nat.div_eq_of_lt (calc
      (0xffffffff#128).toNat < 2 ^ 32 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega))
    rw [getLsbD_eq_testBit_toNat]; dsimp only [Nat.testBit]; rw [Nat.shiftRight_eq_div_pow, hdiv]; simp [ht]

@[simp] theorem getLsbD_0xffffffffffffffff_128 (t : Nat) :
    (0xffffffffffffffff#128).getLsbD t = decide (t < 64) := by
  by_cases ht : t < 64
  · have hf : ∀ i : Fin 64, (0xffffffffffffffff#128).getLsbD i.val = true := by decide
    simpa [ht] using hf ⟨t, ht⟩
  · have hdiv : (0xffffffffffffffff#128).toNat / 2 ^ t = 0 := Nat.div_eq_of_lt (calc
      (0xffffffffffffffff#128).toNat < 2 ^ 64 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega))
    rw [getLsbD_eq_testBit_toNat]; dsimp only [Nat.testBit]; rw [Nat.shiftRight_eq_div_pow, hdiv]; simp [ht]

theorem pure_lane16_eq (v : BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 v i = lane16 v ⟨i, hi⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane16 v i k hk]
  simp [lane16, hk, Nat.mul_comm i 16]

theorem pure_lane32_eq (v : BitVec 128) {i : Nat} (hi : i < 4) :
    AtomSep.Pure.lane32 v i = lane32 v ⟨i, hi⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane32 v i k hk]
  simp [lane32, hk, Nat.mul_comm i 32]

theorem zipSimdLanes_true_16 (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 16 vn vm f =
      (List.range 8).foldl (fun acc j =>
        acc ||| (((f ((vn >>> (j * 16)) &&& 0xffff#128)
                     ((vm >>> (j * 16)) &&& 0xffff#128)) &&& 0xffff#128) <<< (j * 16))) 0#128 := by
  dsimp only [zipSimdLanes]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem lane16_foldl_range (n : Nat) (g : Nat → BitVec 128) {i : Nat} (hi : i < 8) :
    AtomSep.Pure.lane16 ((List.range n).foldl
      (fun acc j => acc ||| (((g j) &&& 0xffff#128) <<< (j * 16))) 0#128) i =
      if i < n then (g i).setWidth 16 else 0#16 := by
  have _ := hi
  induction n with
  | zero =>
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [AtomSep.Pure.getLsbD_lane16 _ i k hk]
    simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have horr : ∀ acc : BitVec 128,
        AtomSep.Pure.lane16 (acc ||| (((g m) &&& 0xffff#128) <<< (m * 16))) i =
          if i = m then AtomSep.Pure.lane16 acc i ||| (g m).setWidth 16 else AtomSep.Pure.lane16 acc i := by
      intro acc; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [AtomSep.Pure.getLsbD_lane16 _ i k hk]
      have hlt128 : i * 16 + k < 128 := by omega
      by_cases him : i = m
      · subst him
        have hge : ¬ (i * 16 + k < i * 16) := by omega
        have hsub : i * 16 + k - i * 16 = k := by omega
        simp only [↓reduceIte, BitVec.getLsbD_or, AtomSep.Pure.getLsbD_lane16 acc i k hk, BitVec.getLsbD_setWidth]
        set_option linter.unusedSimpArgs false in
        simp [← BitVec.getLsbD_eq_getElem, getLsbD_0xffff_128, hk, show k < 128 by omega, hlt128, hge, hsub]
      · simp only [him, ↓reduceIte, AtomSep.Pure.getLsbD_lane16 acc i k hk]
        by_cases hltm : i * 16 + k < m * 16
        · simp [hlt128, hltm]
        · have hsub16 : ¬ (i * 16 + k - m * 16 < 16) := by omega
          set_option linter.unusedSimpArgs false in
          simp [← BitVec.getLsbD_eq_getElem, getLsbD_0xffff_128, hlt128, hltm, hsub16]
    rw [horr, ih]
    by_cases him : i = m
    · subst him; simp
    · by_cases hlt : i < m
      · simp [him, hlt, show i < m + 1 by omega]
      · simp [him, hlt, show ¬ (i < m + 1) by omega]

theorem simdLaneSInt16_eq_sLane16 (v : BitVec 128) (i : Nat) :
    simdLaneSInt 16 ((v >>> (i * 16)) &&& 0xffff#128) = AtomSep.Pure.sLane16 v i := by
  have hmask : ((v >>> (i * 16)) &&& 0xffff#128) &&& 0xffff#128 = (AtomSep.Pure.lane16 v i).zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, getLsbD_0xffff_128, BitVec.getLsbD_setWidth]
    simp only [hk, decide_true, Bool.true_and]
    by_cases hk16 : k < 16
    · simp only [hk16, decide_true, Bool.and_true]
      rw [AtomSep.Pure.getLsbD_lane16 v i k hk16, BitVec.getLsbD_ushiftRight]
    · simp only [hk16, decide_false, Bool.and_false]
      rw [BitVec.getLsbD_of_ge _ k (by omega)]
  have hnat : (((v >>> (i * 16)) &&& 0xffff#128) &&& 0xffff#128).toNat = (AtomSep.Pure.lane16 v i).toNat := by
    rw [hmask, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (AtomSep.Pure.lane16 v i).isLt (by decide))]
  have hbit : ((v >>> (i * 16)) &&& 0xffff#128).getLsbD 15 = (AtomSep.Pure.lane16 v i).msb := by
    rw [BitVec.getLsbD_and, getLsbD_0xffff_128, BitVec.msb_eq_getLsbD_last,
      AtomSep.Pure.getLsbD_lane16 v i 15 (by omega), BitVec.getLsbD_ushiftRight]
    simp
  dsimp only [simdLaneSInt, simdLaneUInt, AtomSep.Pure.sLane16]
  change (if ((v >>> (i * 16)) &&& 0xffff#128).getLsbD 15 then
      ((((v >>> (i * 16)) &&& 0xffff#128) &&& 0xffff#128).toNat : Int) - 65536
    else ((((v >>> (i * 16)) &&& 0xffff#128) &&& 0xffff#128).toNat : Int)) = (AtomSep.Pure.lane16 v i).toInt
  rw [hnat, hbit, BitVec.toInt_eq_msb_cond]
  have _ := (AtomSep.Pure.lane16 v i).isLt
  split <;> omega

theorem simdLaneSInt32_eq_sLane32 (v : BitVec 128) (i : Nat) :
    simdLaneSInt 32 ((v >>> (i * 32)) &&& 0xffffffff#128) = AtomSep.Pure.sLane32 v i := by
  have hmask : ((v >>> (i * 32)) &&& 0xffffffff#128) &&& 0xffffffff#128 = (AtomSep.Pure.lane32 v i).zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, getLsbD_0xffffffff_128, BitVec.getLsbD_setWidth]
    simp only [hk, decide_true, Bool.true_and]
    by_cases hk32 : k < 32
    · simp only [hk32, decide_true, Bool.and_true]
      rw [AtomSep.Pure.getLsbD_lane32 v i k hk32, BitVec.getLsbD_ushiftRight]
    · simp only [hk32, decide_false, Bool.and_false]
      rw [BitVec.getLsbD_of_ge _ k (by omega)]
  have hnat : (((v >>> (i * 32)) &&& 0xffffffff#128) &&& 0xffffffff#128).toNat = (AtomSep.Pure.lane32 v i).toNat := by
    rw [hmask, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (AtomSep.Pure.lane32 v i).isLt (by decide))]
  have hbit : ((v >>> (i * 32)) &&& 0xffffffff#128).getLsbD 31 = (AtomSep.Pure.lane32 v i).msb := by
    rw [BitVec.getLsbD_and, getLsbD_0xffffffff_128, BitVec.msb_eq_getLsbD_last,
      AtomSep.Pure.getLsbD_lane32 v i 31 (by omega), BitVec.getLsbD_ushiftRight]
    simp
  dsimp only [simdLaneSInt, simdLaneUInt, AtomSep.Pure.sLane32]
  change (if ((v >>> (i * 32)) &&& 0xffffffff#128).getLsbD 31 then
      ((((v >>> (i * 32)) &&& 0xffffffff#128) &&& 0xffffffff#128).toNat : Int) - 4294967296
    else ((((v >>> (i * 32)) &&& 0xffffffff#128) &&& 0xffffffff#128).toNat : Int)) = (AtomSep.Pure.lane32 v i).toInt
  rw [hnat, hbit, BitVec.toInt_eq_msb_cond]
  have _ := (AtomSep.Pure.lane32 v i).isLt
  split <;> omega

theorem zipSimdLanes_true_64 (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 64 vn vm f =
      (((f (vn &&& 0xffffffffffffffff#128) (vm &&& 0xffffffffffffffff#128)) &&&
          0xffffffffffffffff#128) |||
        (((f ((vn >>> 64) &&& 0xffffffffffffffff#128)
             ((vm >>> 64) &&& 0xffffffffffffffff#128)) &&&
          0xffffffffffffffff#128) <<< 64)) := by
  have hr : zipSimdLanes true 64 vn vm f =
      (List.range 2).foldl (fun acc i =>
        acc ||| (((f ((vn >>> (i * 64)) &&& 0xffffffffffffffff#128)
                     ((vm >>> (i * 64)) &&& 0xffffffffffffffff#128)) &&&
          0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hr, show List.range 2 = [0, 1] from rfl]; simp [List.foldl]

theorem mapSimdLanes_true_64 (vn : BitVec 128) (f : BitVec 128 → BitVec 128) :
    mapSimdLanes true 64 vn f =
      (((f (vn &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) |||
        (((f ((vn >>> 64) &&& 0xffffffffffffffff#128)) &&& 0xffffffffffffffff#128) <<< 64)) := by
  have hr : mapSimdLanes true 64 vn f =
      (List.range 2).foldl (fun acc i =>
        acc ||| (((f ((vn >>> (i * 64)) &&& 0xffffffffffffffff#128)) &&&
          0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hr, show List.range 2 = [0, 1] from rfl]; simp [List.foldl]

theorem getLsbD_mask64 (x : BitVec 128) (k : Nat) :
    (x &&& 0xffffffffffffffff#128).getLsbD k = (decide (k < 64) && x.getLsbD k) := by
  rw [BitVec.getLsbD_and, getLsbD_0xffffffffffffffff_128, Bool.and_comm]

theorem extract64_zeroExtend128 (x : BitVec 64) :
    ((x.zeroExtend 128) &&& 0xffffffffffffffff#128) = x.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_mask64, BitVec.getLsbD_setWidth]
  by_cases hk64 : k < 64
  · simp [hk, hk64]
  · simp [hk, hk64, BitVec.getLsbD_of_ge x k (by omega)]

theorem lane64_lo_mask (v : BitVec 128) :
    v &&& 0xffffffffffffffff#128 = (lane64 v ⟨0, by decide⟩).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_mask64, BitVec.getLsbD_setWidth]
  by_cases hk64 : k < 64
  · simp [lane64, hk, hk64]
  · have hge0 : (lane64 v ⟨0, by decide⟩).getLsbD k = false := BitVec.getLsbD_of_ge _ k (by omega)
    rw [hge0]; simp [hk, hk64]

theorem lane64_hi_mask (v : BitVec 128) :
    (v >>> 64) &&& 0xffffffffffffffff#128 = (lane64 v ⟨1, by decide⟩).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_mask64, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  by_cases hk64 : k < 64
  · simp [lane64, hk, hk64, Nat.add_comm 64 k]
  · have hge1 : (lane64 v ⟨1, by decide⟩).getLsbD k = false := BitVec.getLsbD_of_ge _ k (by omega)
    rw [hge1]; simp [hk, hk64]

theorem or_lo_hi_eq_pack2x64 (a b : BitVec 64) :
    (a.zeroExtend 128 ||| ((b.zeroExtend 128) <<< 64)) =
      pack2x64 (fun i => if i.val = 0 then a else b) := by
  apply ext_lane64
  · rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
    simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane64, hk, show k < 128 by omega]
  · rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane64, hk, show 64 + k < 128 by omega, show ¬ (64 + k < 64) by omega]

theorem zeroExtend128_add_mask64 (a b : BitVec 64) :
    ((a.zeroExtend 128 + b.zeroExtend 128) &&& 0xffffffffffffffff#128) = (a + b).zeroExtend 128 := by
  have htr : (a.zeroExtend 128 + b.zeroExtend 128).truncate 64 = a + b := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_mask64, BitVec.getLsbD_setWidth]
  by_cases hk64 : k < 64
  · have := congrArg (fun x => x.getLsbD k) htr
    simpa [BitVec.getLsbD_setWidth, hk, hk64] using this
  · simp [hk, hk64, BitVec.getLsbD_of_ge (a + b) k (by omega)]

theorem uint64_ushr_eq (x : BitVec 64) {sh : Nat} (hsh : sh ≤ 64) :
    intToSimdLane 64 (aslRShr (simdLaneUInt 64 (x.zeroExtend 128)) sh false) =
      (x >>> sh).zeroExtend 128 := by
  have _ := hsh
  have hx128 : x.toNat < 2 ^ 128 := by have := x.isLt; omega
  have hm : ((x.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)).toNat = x.toNat := by
    rw [show ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 from rfl, extract64_zeroExtend128,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx128]
  dsimp only [simdLaneUInt, aslRShr, intToSimdLane]
  simp only [Bool.false_eq_true, ↓reduceIte, hm]
  have hrhs : (if (sh == 0) = true then Int.ofNat x.toNat else Int.ofNat x.toNat / Int.ofNat (1 <<< sh)) =
      Int.ofNat (x.toNat >>> sh) := by
    by_cases h0 : sh = 0
    · subst h0; simp
    · rw [beq_false_of_ne h0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]; rfl
  rw [hrhs]
  have hlt : x.toNat >>> sh < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self x.toNat (2 ^ sh)) x.isLt
  have hofInt : BitVec.ofInt 64 (Int.ofNat (x.toNat >>> sh)) = x >>> sh := by
    apply BitVec.eq_of_toNat_eq
    have hemp : (Int.ofNat (x.toNat >>> sh) % ((2 ^ 64 : Nat) : Int)).toNat = (x.toNat >>> sh) % 2 ^ 64 := rfl
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, hemp, Nat.mod_eq_of_lt hlt]
  rw [show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_mask64, BitVec.getLsbD_setWidth]
  by_cases hk64 : k < 64
  · have := congrArg (fun u => u.getLsbD k) hofInt
    have hze : (BitVec.ofInt 128 (Int.ofNat (x.toNat >>> sh))).getLsbD k =
        (BitVec.ofInt 64 (Int.ofNat (x.toNat >>> sh))).getLsbD k := by
      have h1 : BitVec.ofInt 128 (Int.ofNat (x.toNat >>> sh)) = BitVec.ofNat 128 (x.toNat >>> sh) := rfl
      have h2 : BitVec.ofInt 64 (Int.ofNat (x.toNat >>> sh)) = BitVec.ofNat 64 (x.toNat >>> sh) := rfl
      rw [h1, h2, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]; simp [hk, hk64]
    rw [hze, this]; simp [hk, hk64]
  · simp [hk, hk64, BitVec.getLsbD_of_ge (x >>> sh) k (by omega)]

theorem setWidth16_ofInt128 (y : Int) :
    (BitVec.ofInt 128 y &&& 0xffff#128).setWidth 16 = BitVec.ofInt 16 y := by
  have hmask : (BitVec.ofInt 128 y &&& 0xffff#128).setWidth 16 = (BitVec.ofInt 128 y).setWidth 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, getLsbD_0xffff_128, BitVec.getLsbD_setWidth]
    simp [hk, show k < 128 by omega]
  rw [hmask]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hmod : (y % ((2 ^ 128 : Nat) : Int)) % ((2 ^ 16 : Nat) : Int) = y % ((2 ^ 16 : Nat) : Int) :=
    Int.emod_emod_of_dvd y (by decide)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg y (by decide : ((2 ^ 128 : Nat) : Int) ≠ 0))
  rw [← hmod, hn]; rfl

theorem sint16_sshr_eq (x : BitVec 16) {sh : Nat} (hsh0 : 0 < sh) :
    (intToSimdLane 16 (aslRShr (simdLaneSInt 16 ((x.zeroExtend 128) &&& 0xffff#128)) sh false)).setWidth 16 =
      x.sshiftRight sh := by
  have hx : ((x.zeroExtend 128) &&& 0xffff#128) = x.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, getLsbD_0xffff_128, BitVec.getLsbD_setWidth]
    by_cases hk16 : k < 16
    · simp [hk, hk16]
    · simp [hk, hk16, BitVec.getLsbD_of_ge x k (by omega)]
  have hsint : simdLaneSInt 16 (x.zeroExtend 128) = x.toInt := by
    have h0 := simdLaneSInt16_eq_sLane16 (x.zeroExtend 128) 0
    have hl0 : AtomSep.Pure.sLane16 (x.zeroExtend 128) 0 = x.toInt := by
      have hp : AtomSep.Pure.lane16 (x.zeroExtend 128) 0 = x := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [AtomSep.Pure.getLsbD_lane16 _ 0 k hk]; simp [hk, show k < 128 by omega]
      simp [AtomSep.Pure.sLane16, hp]
    simpa [hx, hl0] using h0
  have hsh_ne : (sh == 0) = false := beq_false_of_ne (by omega)
  rw [hx, hsint]; dsimp only [aslRShr, intToSimdLane]; rw [hsh_ne]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_eq, one_mul,
    show (1#128 <<< 16 - 1#128) = 0xffff#128 from rfl]
  rw [setWidth16_ofInt128]
  show BitVec.ofInt 16 (x.toInt / Int.ofNat (2 ^ sh)) = BitVec.ofInt 16 (x.toInt >>> sh)
  congr 1; rw [Int.shiftRight_eq_div_pow]; push_cast; rfl

theorem lane16_zip_trunc (vn : BitVec 128) {i : Nat} (hi : i < 8) :
    (((vn >>> (i * 16)) &&& 0xffff#128)).toNat = (lane16 vn ⟨i, hi⟩).toNat := by
  have h1 : (((vn >>> (i * 16)) &&& 0xffff#128)).setWidth 16 = lane16 vn ⟨i, hi⟩ := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, getLsbD_0xffff_128, BitVec.getLsbD_ushiftRight]
    simp [lane16, hk, Nat.mul_comm i 16]
  rw [← h1, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))).symm

theorem zipSimdLanes_mul_8h (vn vm : BitVec 128) :
    zipSimdLanes true 16 vn vm (fun a b => a * b) = simdMul8h vn vm := by
  apply ext_lane16; intro ⟨i, hi⟩
  rw [← pure_lane16_eq _ hi, ← pure_lane16_eq _ hi, zipSimdLanes_true_16,
    lane16_foldl_range 8 _ hi]
  simp only [hi, ↓reduceIte, pure_lane16_eq _ hi, simdMul8h,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_pack8x16]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, lane16_zip_trunc vn hi, lane16_zip_trunc vm hi,
    BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide)]

theorem pack4x16_low64 (f : Fin 4 → BitVec 16) :
    ((((f ⟨0, by decide⟩).zeroExtend 64 |||
      ((f ⟨1, by decide⟩).zeroExtend 64 <<< 16)) |||
      ((f ⟨2, by decide⟩).zeroExtend 64 <<< 32)) |||
      ((f ⟨3, by decide⟩).zeroExtend 64 <<< 48)).zeroExtend 128 =
      pack8x16 (fun i => if h : i.val < 4 then f ⟨i.val, h⟩ else 0#16) := by
  have hge16 : ∀ (u : BitVec 16) (m : Nat), 16 ≤ m → u.getLsbD m = false :=
    fun u m hm => BitVec.getLsbD_of_ge u m hm
  apply ext_lane16; intro ⟨i, hi⟩
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_pack8x16]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, hk, show k < 32 by omega, show k < 48 by omega,
      show k < 64 by omega, show k < 128 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, hk, show ¬ (16 + k < 16) by omega, show 16 + k < 32 by omega,
      show 16 + k < 48 by omega, show 16 + k < 64 by omega, show 16 + k < 128 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, hk, show ¬ (32 + k < 16) by omega, show ¬ (32 + k < 32) by omega,
      show 32 + k < 48 by omega, show 32 + k < 64 by omega, show 32 + k < 128 by omega,
      hge16 _ (32 + k) (by omega), show 32 + k - 16 = 16 + k by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, hk, show ¬ (48 + k < 16) by omega, show ¬ (48 + k < 32) by omega,
      show ¬ (48 + k < 48) by omega, show 48 + k < 64 by omega, show 48 + k < 128 by omega,
      hge16 _ (48 + k) (by omega), hge16 _ (32 + k) (by omega),
      show 48 + k - 16 = 32 + k by omega, show 48 + k - 32 = 16 + k by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, hk, show 64 + k < 128 by omega, hge16 _ (64 + k) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, hk, show ¬ (80 + k < 64) by omega, show 80 + k < 128 by omega, hge16 _ (80 + k) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, hk, show ¬ (96 + k < 64) by omega, show 96 + k < 128 by omega, hge16 _ (96 + k) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [lane16, hk, show ¬ (112 + k < 64) by omega, show 112 + k < 128 by omega, hge16 _ (112 + k) (by omega)]

end LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux
