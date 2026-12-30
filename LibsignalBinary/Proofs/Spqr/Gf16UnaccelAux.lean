/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Portable `unaccelerated::mul` Bit-Level Algebra (`LibsignalBinary.Proofs.Spqr.Gf16UnaccelAux`)

Internal AdvSIMD bit-level carryless-multiplication equivalence lemmas supporting
`LibsignalBinary.Proofs.Spqr.Gf16Unaccel` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Gf16UnaccelAux

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs regsOwn Reaches)
open CryptoVerification.LibsignalSpqrV1.unaccelerated (polyMul polyMulLoop)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (zext64_trunc32_xor)
open LibsignalBinary.Generated.Spqr (
  cst16_off1a0Atom cst16_off1b0Atom cst16_off1c0Atom cst16_off1d0Atom cst16_off1e0Atom cst16_off1f0Atom
)

@[expose] def xtn8bVal (vn : BitVec 128) : BitVec 128 :=
  Arm64.narrowSimdLanes false 8 0#128 vn (fun wide => wide)

theorem evalPureInstr?_xtn_8b (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc false false 0#2 0b10010#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (xtn8bVal (rb.readVReg128 rn))) :=
  rfl

private theorem getLsbD_foldl_range_lane (esize : Nat)
    (n : Nat) (hn : n * esize ≤ 128) (g : Nat → BitVec 128)
    (hmask : ∀ i, i < n → ∀ m, esize ≤ m → (g i).getLsbD m = false)
    (e : Nat) {j : Nat} (hj : j < esize) :
    ((List.range n).foldl (fun acc i => acc ||| ((g i) <<< (i * esize))) 0#128).getLsbD (e * esize + j) =
      if e < n then (g e).getLsbD j else false := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_le : m * esize ≤ 128 := by
      have : m * esize ≤ (m + 1) * esize := Nat.mul_le_mul_right esize (by omega)
      omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        BitVec.getLsbD_or, ih hm_le (fun i hi => hmask i (by omega)), BitVec.getLsbD_shiftLeft]
    by_cases hem : e = m
    · subst hem
      have hk128 : e * esize + j < 128 := by
        have : (e + 1) * esize = e * esize + esize := Nat.succ_mul e esize
        omega
      simp [hk128, show ¬ (e * esize + j < e * esize) by omega,
        show e * esize + j - e * esize = j by omega]
    · by_cases hlt : e < m
      · have hk_lt : e * esize + j < m * esize := by
          have : (e + 1) * esize ≤ m * esize := Nat.mul_le_mul_right esize (by omega)
          rw [Nat.succ_mul] at this; omega
        simp [hlt, show e < m + 1 by omega, hk_lt]
      · have hdiff : esize ≤ e * esize + j - m * esize := by
          have : (m + 1) * esize ≤ e * esize := Nat.mul_le_mul_right esize (by omega)
          rw [Nat.succ_mul] at this; omega
        simp [hlt, show ¬ (e < m + 1) by omega, hmask m (by omega) _ hdiff]

private theorem mask16_128_getLsbD (m : Nat) :
    (65535#128).getLsbD m = decide (m < 16) := by
  by_cases hm128 : m < 128
  · have hc : ∀ k : Fin 128, (65535#128).getLsbD k.val = decide (k.val < 16) := by decide
    exact hc ⟨m, hm128⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [show ¬ (m < 16) by omega]

private theorem mask32_128_getLsbD (m : Nat) :
    (4294967295#128).getLsbD m = decide (m < 32) := by
  by_cases hm128 : m < 128
  · have hc : ∀ k : Fin 128, (4294967295#128).getLsbD k.val = decide (k.val < 32) := by decide
    exact hc ⟨m, hm128⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [show ¬ (m < 32) by omega]

private theorem getLsbD_mapSimdLanes_true16 (v : BitVec 128) (f : BitVec 128 → BitVec 128)
    {e j : Nat} (he : e < 8) (hj : j < 16) :
    (Arm64.mapSimdLanes true 16 v f).getLsbD (e * 16 + j) =
      (f ((v >>> (e * 16)) &&& 65535#128)).getLsbD j := by
  have hfold : Arm64.mapSimdLanes true 16 v f =
      (List.range 8).foldl (fun acc i =>
        acc ||| (((f ((v >>> (i * 16)) &&& 65535#128)) &&& 65535#128) <<< (i * 16))) 0#128 := by
    dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold, getLsbD_foldl_range_lane 16 8 (by decide) _
    (fun _ _ m hm => by rw [BitVec.getLsbD_and, mask16_128_getLsbD]; simp [show ¬ (m < 16) by omega]) e hj]
  simp [he, mask16_128_getLsbD, hj]

private theorem getLsbD_zipSimdLanes_true16 (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) {e j : Nat} (he : e < 8) (hj : j < 16) :
    (Arm64.zipSimdLanes true 16 vn vm f).getLsbD (e * 16 + j) =
      (f ((vn >>> (e * 16)) &&& 65535#128) ((vm >>> (e * 16)) &&& 65535#128)).getLsbD j := by
  have hfold : Arm64.zipSimdLanes true 16 vn vm f =
      (List.range 8).foldl (fun acc i =>
        acc ||| (((f ((vn >>> (i * 16)) &&& 65535#128)
                     ((vm >>> (i * 16)) &&& 65535#128)) &&& 65535#128) <<< (i * 16))) 0#128 := by
    dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold, getLsbD_foldl_range_lane 16 8 (by decide) _
    (fun _ _ m hm => by rw [BitVec.getLsbD_and, mask16_128_getLsbD]; simp [show ¬ (m < 16) by omega]) e hj]
  simp [he, mask16_128_getLsbD, hj]

private theorem getLsbD_mapSimdLanes_true32 (v : BitVec 128) (f : BitVec 128 → BitVec 128)
    {e j : Nat} (he : e < 4) (hj : j < 32) :
    (Arm64.mapSimdLanes true 32 v f).getLsbD (e * 32 + j) =
      (f ((v >>> (e * 32)) &&& 4294967295#128)).getLsbD j := by
  have hfold : Arm64.mapSimdLanes true 32 v f =
      (List.range 4).foldl (fun acc i =>
        acc ||| (((f ((v >>> (i * 32)) &&& 4294967295#128)) &&& 4294967295#128) <<< (i * 32))) 0#128 := by
    dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold, getLsbD_foldl_range_lane 32 4 (by decide) _
    (fun _ _ m hm => by rw [BitVec.getLsbD_and, mask32_128_getLsbD]; simp [show ¬ (m < 32) by omega]) e hj]
  simp [he, mask32_128_getLsbD, hj]

private theorem getLsbD_zipSimdLanes_true32 (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) {e j : Nat} (he : e < 4) (hj : j < 32) :
    (Arm64.zipSimdLanes true 32 vn vm f).getLsbD (e * 32 + j) =
      (f ((vn >>> (e * 32)) &&& 4294967295#128) ((vm >>> (e * 32)) &&& 4294967295#128)).getLsbD j := by
  have hfold : Arm64.zipSimdLanes true 32 vn vm f =
      (List.range 4).foldl (fun acc i =>
        acc ||| (((f ((vn >>> (i * 32)) &&& 4294967295#128)
                     ((vm >>> (i * 32)) &&& 4294967295#128)) &&& 4294967295#128) <<< (i * 32))) 0#128 := by
    dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold, getLsbD_foldl_range_lane 32 4 (by decide) _
    (fun _ _ m hm => by rw [BitVec.getLsbD_and, mask32_128_getLsbD]; simp [show ¬ (m < 32) by omega]) e hj]
  simp [he, mask32_128_getLsbD, hj]

@[expose] def ushll4sVal (w : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:4] do
      let lane64 := (BitVec.truncate 64 w >>> (i * 16)) &&& 65535#64
      acc := acc ||| (BitVec.zeroExtend 128 lane64 <<< (i * 32))
    return acc

private theorem getLsbD_ushll4s_zero (w : BitVec 128) {e : Nat} (he : e < 4) :
    (ushll4sVal w).getLsbD (e * 32) = w.getLsbD (e * 16) := by
  have hfold : ushll4sVal w =
      (List.range 4).foldl (fun acc i =>
        acc ||| (BitVec.zeroExtend 128 ((BitVec.truncate 64 w >>> (i * 16)) &&& 65535#64) <<< (i * 32))) 0#128 := by
    dsimp only [ushll4sVal]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  have hmask : ∀ i, i < 4 → ∀ m, 32 ≤ m →
      (BitVec.zeroExtend 128 ((BitVec.truncate 64 w >>> (i * 16)) &&& 65535#64)).getLsbD m = false := by
    intro _ _ m hm
    by_cases hm128 : m < 128
    · rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
      by_cases hm64 : m < 64
      · have hc : ∀ k : Fin 64, (65535#64).getLsbD k.val = decide (k.val < 16) := by decide
        rw [BitVec.getLsbD_and, hc ⟨m, hm64⟩]; simp [hm128, show ¬ (m < 16) by omega]
      · simp only [hm128, decide_true, Bool.true_and]; exact BitVec.getLsbD_of_ge _ _ (by omega)
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  have h0 := getLsbD_foldl_range_lane 32 4 (by decide) _ hmask e (j := 0) (by decide)
  rw [Nat.add_zero] at h0; rw [hfold, h0]
  simp only [he, ↓reduceIte, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    show (0 : Nat) < 128 by decide, decide_true, Bool.true_and,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have hc : (65535#64).getLsbD 0 = true := rfl
  rw [hc, Bool.and_true, Nat.add_zero]; simp [show e * 16 < 64 by omega]

private theorem getLsbD_mask4FromHalfs (w : BitVec 128) {e j : Nat} (he : e < 4) (hj : j < 32) :
    (Arm64.mapSimdLanes true 32
      (Arm64.mapSimdLanes true 32 (ushll4sVal w) (fun lane => lane <<< 31))
      (fun a => if (!a.getLsbD 31) = true then 4294967295#128 else 0#128)).getLsbD (e * 32 + j) =
      !w.getLsbD (e * 16) := by
  rw [getLsbD_mapSimdLanes_true32 _ _ he hj]
  have hbit31 : (((Arm64.mapSimdLanes true 32 (ushll4sVal w) (fun lane => lane <<< 31)) >>> (e * 32)) &&&
      4294967295#128).getLsbD 31 = w.getLsbD (e * 16) := by
    rw [BitVec.getLsbD_and, mask32_128_getLsbD, show decide (31 < 32) = true from rfl, Bool.and_true,
        BitVec.getLsbD_ushiftRight,
        getLsbD_mapSimdLanes_true32 _ _ he (by decide : 31 < 32), BitVec.getLsbD_shiftLeft]
    simp only [show (31 : Nat) < 128 by decide, show ¬ (31 < 31) by decide, Nat.sub_self,
      decide_true, Bool.true_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      Nat.add_zero, mask32_128_getLsbD, show decide (0 < 32) = true from rfl, Bool.and_true]
    exact getLsbD_ushll4s_zero w he
  rw [hbit31]; cases w.getLsbD (e * 16) <;> simp [mask32_128_getLsbD, hj]

private theorem getLsbD_xtn8b_zero (vn : BitVec 128) {m : Nat} (hm : m < 8) :
    (xtn8bVal vn).getLsbD (m * 8) = vn.getLsbD (m * 16) := by
  unfold xtn8bVal Arm64.narrowSimdLanes Arm64.getSimdLane
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
  all_goals first | omega | simp (config := { decide := true }) [List.range, List.range.loop,
    BitVec.truncate_eq_setWidth]

private theorem getLsbD_zip1_8b_even (vn vm : BitVec 128) {e : Nat} (he : e < 4) :
    (AtomSep.evalSimdPermuteVal false 0#2 3#3 vn vm).getLsbD (e * 16) = vn.getLsbD (e * 8) := by
  unfold AtomSep.evalSimdPermuteVal Arm64.getSimdLane
  rcases e with _ | _ | _ | _ | e
  all_goals first | omega | simp (config := { decide := true }) [List.range, List.range.loop]

private theorem getLsbD_zip2_8b_even (vn vm : BitVec 128) {e : Nat} (he : e < 4) :
    (AtomSep.evalSimdPermuteVal false 0#2 7#3 vn vm).getLsbD (e * 16) = vn.getLsbD ((e + 4) * 8) := by
  unfold AtomSep.evalSimdPermuteVal Arm64.getSimdLane
  rcases e with _ | _ | _ | _ | e
  all_goals first | omega | simp (config := { decide := true }) [List.range, List.range.loop]

private theorem getLsbD_wf0_even (v3 v0 : BitVec 128) {e : Nat} (he : e < 4) :
    ((((Arm64.evalSimdDupScalar 1#5 v3 &&& 340282366920938463463374607431751499775#128 |||
          Arm64.getSimdLane v0 8 1 <<< 16) &&&
        340282366920938463463374606336551550975#128 |||
      Arm64.getSimdLane v3 8 2 <<< 32) &&&
    340282366920938463463302831312706994175#128 |||
    Arm64.getSimdLane v3 8 3 <<< 48)).getLsbD (e * 16) =
      match e with
      | 0 => v3.getLsbD 0 | 1 => v0.getLsbD 8 | 2 => v3.getLsbD 16 | _ => v3.getLsbD 24 := by
  unfold Arm64.evalSimdDupScalar Arm64.getSimdLane
  rcases e with _ | _ | _ | _ | e
  all_goals first | omega | simp (config := { decide := true })

private theorem zext128_bit_test_zero_iff (x1 : BitVec 64) {k : Nat} (hk : k < 16) :
    ((((BitVec.zeroExtend 128 x1 &&& 65535#128) &&& (1#128 <<< k)) == 0#128)) =
      !(x1.truncate 16).getLsbD k := by
  have hbit_iff : ((((BitVec.zeroExtend 128 x1 &&& 65535#128) &&& (1#128 <<< k)) == 0#128)) =
      !x1.getLsbD k := by
    cases hxk : x1.getLsbD k
    · suffices h0 : (BitVec.zeroExtend 128 x1 &&& 65535#128) &&& (1#128 <<< k) = 0#128 by rw [h0]; rfl
      apply BitVec.eq_of_getLsbD_eq; intro m hm
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, mask16_128_getLsbD]
      by_cases hmk : m = k
      · subst hmk; simp [hm, hk, hxk]
      · by_cases hlt : m < k
        · simp [hm, hlt]
        · simp [hm, hlt, BitVec.getLsbD_one, show m - k ≠ 0 by omega]
    · suffices hne : (BitVec.zeroExtend 128 x1 &&& 65535#128) &&& (1#128 <<< k) ≠ 0#128 by
        simp [beq_eq_false_iff_ne.mpr hne]
      intro heq
      have h := congrArg (fun u : BitVec 128 => u.getLsbD k) heq
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, mask16_128_getLsbD] at h
      simp [show k < 128 by omega, hk, Nat.sub_self, hxk] at h
  rw [hbit_iff, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]; simp [hk]

private theorem v1_64_bit (x1 : BitVec 64) {m : Nat} (hm : m < 8) :
    (xtn8bVal
      (Arm64.mapSimdLanes true 16
        ((Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 x1 &&& 65535#128) &&&
          word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1a0Atom.bytes 0 16) 0)
        fun a => if (a == 0#128) = true then 65535#128 else 0#128)).getLsbD (m * 8) =
      !(x1.truncate 16).getLsbD (m + 7) := by
  rw [getLsbD_xtn8b_zero _ hm, show m * 16 = m * 16 + 0 from (Nat.add_zero _).symm,
      getLsbD_mapSimdLanes_true16 _ _ hm (by decide : 0 < 16)]
  have hdup : (((Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 x1 &&& 65535#128) &&&
      word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1a0Atom.bytes 0 16) 0) >>> (m * 16)) &&& 65535#128 =
      (BitVec.zeroExtend 128 x1 &&& 65535#128) &&& (1#128 <<< (m + 7)) := by
    have hcst : ((word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1a0Atom.bytes 0 16) 0 >>> (m * 16)) &&&
        65535#128) = 1#128 <<< (m + 7) := by
      have hall : ∀ i : Fin 8,
          ((word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1a0Atom.bytes 0 16) 0 >>> (i.val * 16)) &&&
            65535#128) = 1#128 <<< (i.val + 7) := by decide
      exact hall ⟨m, hm⟩
    apply BitVec.eq_of_getLsbD_eq; intro k hk; rw [← hcst]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask16_128_getLsbD]
    by_cases hk16 : k < 16
    · rw [getLsbD_mapSimdLanes_true16 _ _ hm hk16]
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        mask16_128_getLsbD, hk, hk16, decide_true, Bool.and_true]
    · simp [hk16]
  rw [hdup, zext128_bit_test_zero_iff x1 (by omega)]
  cases (x1.truncate 16).getLsbD (m + 7) <;> rfl

private theorem v3_64_bit (x1 : BitVec 64) {m : Nat} (hm : m < 8) (hm1 : m ≠ 1) :
    (xtn8bVal
      (Arm64.zipSimdLanes true 16 ((BitVec.zeroExtend 128 x1 &&& 65535#128) <<< 16)
        (((Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 x1 &&& 65535#128) &&&
              340282366920938463463374607427473309695#128 |||
            (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 65535#64)) &&& 65535#128) <<< 16) &&&
          word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1b0Atom.bytes 0 16) 0)
        fun a b => if (a == b) = true then 65535#128 else 0#128)).getLsbD (m * 8) =
      !(x1.truncate 16).getLsbD (if m = 0 then 0 else m - 1) := by
  rw [getLsbD_xtn8b_zero _ hm, show m * 16 = m * 16 + 0 from (Nat.add_zero _).symm,
      getLsbD_zipSimdLanes_true16 _ _ _ hm (by decide : 0 < 16)]
  have hlhs : ((((BitVec.zeroExtend 128 x1 &&& 65535#128) <<< 16) >>> (m * 16)) &&& 65535#128) = 0#128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, mask16_128_getLsbD]
    by_cases hk16 : k < 16
    · by_cases hm0 : m = 0
      · subst hm0; simp [hk16]
      · rw [BitVec.getLsbD_and, mask16_128_getLsbD]; simp [hk16, show ¬ (m * 16 + k - 16 < 16) by omega]
    · simp [hk16]
  have hrhs : (((((Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 x1 &&& 65535#128) &&&
        340282366920938463463374607427473309695#128 |||
      (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 65535#64)) &&& 65535#128) <<< 16) &&&
      word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1b0Atom.bytes 0 16) 0) >>> (m * 16)) &&& 65535#128) =
      (BitVec.zeroExtend 128 x1 &&& 65535#128) &&& (1#128 <<< (if m = 0 then 0 else m - 1)) := by
    have hc1 : ∀ i : Fin 8, i.val ≠ 1 →
        ((340282366920938463463374607427473309695#128 >>> (i.val * 16)) &&& 65535#128) = 65535#128 := by decide
    have hc2 : ∀ i : Fin 8, i.val ≠ 1 →
        ((((BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 65535#64)) &&& 65535#128) <<< 16) >>> (i.val * 16)) &&& 65535#128) = 0#128 := by decide
    have hc3 : ∀ i : Fin 8, i.val ≠ 1 →
        ((word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1b0Atom.bytes 0 16) 0 >>> (i.val * 16)) &&& 65535#128) =
          1#128 <<< (if i.val = 0 then 0 else i.val - 1) := by decide
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [← hc3 ⟨m, hm⟩ hm1]
    have h1 := congrArg (fun u : BitVec 128 => u.getLsbD k) (hc1 ⟨m, hm⟩ hm1)
    have h2 := congrArg (fun u : BitVec 128 => u.getLsbD k) (hc2 ⟨m, hm⟩ hm1)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, mask16_128_getLsbD] at h1 h2 ⊢
    by_cases hk16 : k < 16
    · simp only [hk16, decide_true, Bool.and_true, BitVec.getLsbD_zero] at h1 h2 ⊢
      rw [getLsbD_mapSimdLanes_true16 _ _ hm hk16, h1, h2]
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        mask16_128_getLsbD, hk, hk16, decide_true, Bool.and_true, Bool.or_false]
    · simp [hk16]
  rw [hlhs, hrhs]
  have hsymm : (0#128 == ((BitVec.zeroExtend 128 x1 &&& 65535#128) &&& (1#128 <<< (if m = 0 then 0 else m - 1)))) =
      (((BitVec.zeroExtend 128 x1 &&& 65535#128) &&& (1#128 <<< (if m = 0 then 0 else m - 1))) == 0#128) :=
    BEq.comm
  rw [hsymm, zext128_bit_test_zero_iff x1 (by split <;> omega)]
  cases (x1.truncate 16).getLsbD (if m = 0 then 0 else m - 1) <;> rfl

private theorem v0_64_bit8 (x1 : BitVec 64) :
    (xtn8bVal
      (Arm64.zipSimdLanes true 16 ((BitVec.zeroExtend 128 x1 &&& 65535#128) <<< 16)
        (((Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 x1 &&& 65535#128) &&&
              340282366920938463463374607427473309695#128 |||
            (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 65535#64)) &&& 65535#128) <<< 16) &&&
          word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1b0Atom.bytes 0 16) 0)
        fun a b => if (b ^^^ 32768#128).ult (a ^^^ 32768#128) = true then 65535#128 else 0#128)).getLsbD 8 =
      !(x1.truncate 16).getLsbD 15 := by
  have h8 : (8 : Nat) = 1 * 8 := rfl
  rw [h8, getLsbD_xtn8b_zero _ (by decide : 1 < 8),
      show (1 : Nat) * 16 = 1 * 16 + 0 from rfl,
      getLsbD_zipSimdLanes_true16 _ _ _ (by decide : 1 < 8) (by decide : 0 < 16)]
  have hlhs : ((((BitVec.zeroExtend 128 x1 &&& 65535#128) <<< 16) >>> 16) &&& 65535#128) =
      (x1.truncate 16).zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, mask16_128_getLsbD]
    by_cases hk16 : k < 16
    · simp only [hk, hk16, show 16 + k < 128 by omega, show ¬ (16 + k < 16) by omega,
        Nat.add_sub_cancel_left, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
    · simp only [hk, hk16, decide_true, decide_false, Bool.and_false, Bool.false_and]
  have hrhs : (((((Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 x1 &&& 65535#128) &&&
        340282366920938463463374607427473309695#128 |||
      (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 65535#64)) &&& 65535#128) <<< 16) &&&
      word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1b0Atom.bytes 0 16) 0) >>> 16) &&& 65535#128) = 65535#128 := by
    have hc1 : ((340282366920938463463374607427473309695#128 >>> 16) &&& 65535#128) = 0#128 := by decide
    have hc2 : (((((BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 65535#64)) &&& 65535#128) <<< 16) &&&
        word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1b0Atom.bytes 0 16) 0) >>> 16) &&& 65535#128) = 65535#128 := by decide
    apply BitVec.eq_of_getLsbD_eq; intro k _
    have h1 := congrArg (fun u : BitVec 128 => u.getLsbD k) hc1
    have h2 := congrArg (fun u : BitVec 128 => u.getLsbD k) hc2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, mask16_128_getLsbD] at h1 h2 ⊢
    by_cases hk16 : k < 16
    · simp only [hk16, decide_true, Bool.and_true, BitVec.getLsbD_zero] at h1 h2 ⊢
      rcases (Bool.and_eq_true _ _).mp h2 with ⟨h2a, h2b⟩
      simp only [h1, h2a, h2b, Bool.and_false, Bool.false_or, Bool.and_true]
    · simp only [hk16, decide_false, Bool.and_false]
  rw [show 1 * 16 = 16 from rfl, hlhs, hrhs]
  have hult : ∀ u : BitVec 16,
      ((65535#128 ^^^ 32768#128).ult (u.zeroExtend 128 ^^^ 32768#128)) = !u.getLsbD 15 := by
    intro u
    have h65 : (65535#128 ^^^ 32768#128) = 32767#128 := rfl
    rw [h65, BitVec.ult]
    cases hb15 : u.getLsbD 15
    · let w := u.zeroExtend 128 ^^^ 32768#128
      have hw15 : w.getLsbD 15 = true := by
        dsimp only [w]
        rw [BitVec.getLsbD_xor, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
        have hc : (32768#128).getLsbD 15 = true := rfl
        simp only [show (15 : Nat) < 128 by decide, decide_true, Bool.true_and, hb15, hc]; rfl
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hw15
      have hge : 32768 ≤ w.toNat := by change (w.toNat / 32768) % 2 = 1 at hw15; omega
      change decide (32767 < w.toNat) = !false; simp [show 32767 < w.toNat by omega]
    · have heq : u.zeroExtend 128 ^^^ 32768#128 = (u &&& 32767#16).zeroExtend 128 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_xor, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
        by_cases hk15 : k = 15
        · subst hk15
          have hc1 : (32768#128).getLsbD 15 = true := rfl
          have hc2 : (32767#16).getLsbD 15 = false := rfl
          simp only [hk, decide_true, Bool.true_and, hb15, hc1, hc2]; rfl
        · by_cases hk16 : k < 16
          · have hc1 : (32768#128).getLsbD k = false := by
              have hall : ∀ i : Fin 16, i.val ≠ 15 → (32768#128).getLsbD i.val = false := by decide
              exact hall ⟨k, hk16⟩ hk15
            have hc2 : (32767#16).getLsbD k = true := by
              have hall : ∀ i : Fin 16, i.val ≠ 15 → (32767#16).getLsbD i.val = true := by decide
              exact hall ⟨k, hk16⟩ hk15
            simp only [hk, decide_true, Bool.true_and, hc1, hc2, Bool.bne_false, Bool.and_true]
          · have hc1 : (32768#128).getLsbD k = false := by
              have hall : ∀ i : Fin 128, i.val ≠ 15 → (32768#128).getLsbD i.val = false := by decide
              exact hall ⟨k, hk⟩ hk15
            have hu_hi : u.getLsbD k = false := BitVec.getLsbD_of_ge u k (by omega)
            simp only [hk, decide_true, Bool.true_and, hu_hi, hc1, Bool.false_and]; rfl
      rw [heq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (u &&& 32767#16).isLt (by decide))]
      have h32767 : (32767#128 : BitVec 128).toNat = 32767 := rfl
      have hlo : (u &&& 32767#16).toNat ≤ 32767 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
      exact decide_eq_false (by rw [h32767]; omega)
  rw [hult]; cases (x1.truncate 16).getLsbD 15 <;> rfl

@[expose] def ushlFn (a b : BitVec 128) : BitVec 128 :=
  if 0 ≤ (BitVec.truncate 8 b).toInt then
    if 32 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
    else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 4294967295#128
  else
    if 32 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
    else a >>> (-(BitVec.truncate 8 b).toInt).toNat

private theorem v5_lane_eq (x0 : BitVec 64) {e : Nat} (he : e < 4) :
    (((Arm64.mapSimdLanes true 32 0#128 fun _ =>
        BitVec.zeroExtend 128
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 x0) &&& 281470681808895#64))) &&&
          4294967295#128) >>> (e * 32)) &&& 4294967295#128) =
      (x0.truncate 16).zeroExtend 128 := by
  have hm1 : ∀ k : Fin 64, (281470681808895#64).getLsbD k.val =
      (decide (k.val < 16) || decide (32 ≤ k.val ∧ k.val < 48)) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask32_128_getLsbD]
  by_cases hk32 : k < 32
  · rw [getLsbD_mapSimdLanes_true32 _ _ he hk32]
    simp only [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, mask32_128_getLsbD, hk, hk32, decide_true, Bool.true_and, Bool.and_true]
    by_cases hk16 : k < 16
    · rw [hm1 ⟨k, by omega⟩]; simp [hk16, show k < 64 by omega]
    · rw [hm1 ⟨k, by omega⟩]; simp [hk16, show k < 64 by omega, show ¬ (32 ≤ k ∧ k < 48) by omega]
  · rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [hk, hk32, show ¬ (k < 16) by omega]

private theorem getLsbD_ushl_v5 (x0 : BitVec 64) (cstVec : BitVec 128) (sh : Nat)
    {e j : Nat} (he : e < 4) (hj : j < 32) (hsh : sh < 16)
    (hcst : ((cstVec >>> (e * 32)) &&& 4294967295#128) = BitVec.ofNat 128 sh) :
    (Arm64.zipSimdLanes true 32
      (Arm64.mapSimdLanes true 32 0#128 fun _ =>
        BitVec.zeroExtend 128
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 x0) &&& 281470681808895#64))) &&&
          4294967295#128)
      cstVec ushlFn).getLsbD (e * 32 + j) =
      (((x0.truncate 16).zeroExtend 32) <<< sh).getLsbD j := by
  rw [getLsbD_zipSimdLanes_true32 _ _ _ he hj, v5_lane_eq x0 he, hcst]
  have hb8 : BitVec.truncate 8 (BitVec.ofNat 128 sh) = BitVec.ofNat 8 sh := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (show sh < 256 by omega)]
  have htoInt : (BitVec.ofNat 8 sh).toInt = Int.ofNat sh := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [Nat.mod_eq_of_lt (show sh < 256 by omega), show 2 * sh < 256 by omega]
  unfold ushlFn; rw [hb8, htoInt]
  have hnonneg : (0 : Int) ≤ Int.ofNat sh := Int.natCast_nonneg sh
  have htoNat : (Int.ofNat sh).toNat = sh := rfl
  simp only [hnonneg, ↓reduceIte, htoNat, show ¬ (32 ≤ sh) by omega,
    BitVec.getLsbD_and, mask32_128_getLsbD, hj, decide_true, Bool.and_true,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    show j < 128 by omega, show j - sh < 128 by omega, show j - sh < 32 by omega]

private theorem fold_quad128_getLsbD (qAcc : BitVec 128) {j : Nat} (hj : j < 32) :
    let d0 : BitVec 64 :=
      BitVec.truncate 64 (BitVec.zeroExtend 128 (BitVec.truncate 64 (qAcc ^^^ BitVec.truncate 128 ((qAcc ++ qAcc) >>> 64))))
    (BitVec.truncate 32 d0 ^^^ BitVec.truncate 32 (d0 >>> 32)).getLsbD j =
      ((qAcc.getLsbD (0 * 32 + j) ^^ qAcc.getLsbD (2 * 32 + j)) ^^
       (qAcc.getLsbD (1 * 32 + j) ^^ qAcc.getLsbD (3 * 32 + j))) := by
  intro d0
  have hd0 : ∀ m, m < 64 → d0.getLsbD m = (qAcc.getLsbD m ^^ qAcc.getLsbD (64 + m)) := by
    intro m hm; dsimp only [d0]
    rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth]
    simp only [BitVec.getLsbD_setWidth, hm, show m < 128 by omega, show 64 + m < 128 by omega,
      decide_true, Bool.true_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, ↓reduceIte]
  have h1 : (BitVec.truncate 32 d0).getLsbD j = d0.getLsbD j := by
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]; simp [hj]
  have h2_32 : (BitVec.truncate 32 (d0 >>> 32)).getLsbD j = d0.getLsbD (32 + j) := by
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; simp [hj]
  rw [BitVec.getLsbD_xor, h1, h2_32, hd0 j (by omega), hd0 (32 + j) (by omega)]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  rw [show 2 * 32 + j = 64 + j by omega, show 3 * 32 + j = 64 + (32 + j) by omega]

private theorem mask16_bne_eq_getLsbD (b : BitVec 16) {s : Nat} (hs : s < 16) :
    (0#16 != (b &&& (1#16 <<< s))) = b.getLsbD s := by
  cases hbs : b.getLsbD s
  · suffices h0 : b &&& (1#16 <<< s) = 0#16 by rw [h0]; rfl
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases hks : k = s
    · subst hks; rw [hbs]; simp [hs]
    · by_cases hlt : k < s
      · simp [hk, hlt]
      · simp [hk, hlt, BitVec.getLsbD_one, show k - s ≠ 0 by omega]
  · suffices hne : 0#16 ≠ b &&& (1#16 <<< s) by exact bne_iff_ne.mpr hne
    intro heq
    have h := congrArg (fun u : BitVec 16 => u.getLsbD s) heq
    rw [BitVec.getLsbD_zero, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hbs] at h; simp [hs] at h

private theorem polyMul_getLsbD (a b : BitVec 16) {j : Nat} (_hj : j < 32) :
    (polyMul a b).getLsbD j =
      ((((((((((((((((false ^^
        (b.getLsbD 0 && (a.zeroExtend 32 <<< 0).getLsbD j)) ^^
        (b.getLsbD 1 && (a.zeroExtend 32 <<< 1).getLsbD j)) ^^
        (b.getLsbD 2 && (a.zeroExtend 32 <<< 2).getLsbD j)) ^^
        (b.getLsbD 3 && (a.zeroExtend 32 <<< 3).getLsbD j)) ^^
        (b.getLsbD 4 && (a.zeroExtend 32 <<< 4).getLsbD j)) ^^
        (b.getLsbD 5 && (a.zeroExtend 32 <<< 5).getLsbD j)) ^^
        (b.getLsbD 6 && (a.zeroExtend 32 <<< 6).getLsbD j)) ^^
        (b.getLsbD 7 && (a.zeroExtend 32 <<< 7).getLsbD j)) ^^
        (b.getLsbD 8 && (a.zeroExtend 32 <<< 8).getLsbD j)) ^^
        (b.getLsbD 9 && (a.zeroExtend 32 <<< 9).getLsbD j)) ^^
        (b.getLsbD 10 && (a.zeroExtend 32 <<< 10).getLsbD j)) ^^
        (b.getLsbD 11 && (a.zeroExtend 32 <<< 11).getLsbD j)) ^^
        (b.getLsbD 12 && (a.zeroExtend 32 <<< 12).getLsbD j)) ^^
        (b.getLsbD 13 && (a.zeroExtend 32 <<< 13).getLsbD j)) ^^
        (b.getLsbD 14 && (a.zeroExtend 32 <<< 14).getLsbD j)) ^^
        (b.getLsbD 15 && (a.zeroExtend 32 <<< 15).getLsbD j)) := by
  have hstep : ∀ (acc sh : BitVec 32) (s : Nat), s < 16 →
      (if 0#16 != (b &&& (1#16 <<< s)) then acc ^^^ sh else acc).getLsbD j =
        (acc.getLsbD j ^^ (b.getLsbD s && sh.getLsbD j)) := by
    intro acc sh s hs; rw [mask16_bne_eq_getLsbD b hs]; cases b.getLsbD s <;> simp
  unfold CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul; dsimp only [polyMulLoop]
  simp only [hstep _ _ 15 (by decide), hstep _ _ 14 (by decide), hstep _ _ 13 (by decide),
    hstep _ _ 12 (by decide), hstep _ _ 11 (by decide), hstep _ _ 10 (by decide),
    hstep _ _ 9 (by decide), hstep _ _ 8 (by decide), hstep _ _ 7 (by decide),
    hstep _ _ 6 (by decide), hstep _ _ 5 (by decide), hstep _ _ 4 (by decide),
    hstep _ _ 3 (by decide), hstep _ _ 2 (by decide), hstep _ _ 1 (by decide),
    hstep _ _ 0 (by decide), BitVec.getLsbD_zero]

private theorem bxor_mod2 (a b : Bool) : (a ^^ b).toNat % 2 = (a.toNat % 2 + b.toNat % 2) % 2 := by
  cases a <;> cases b <;> rfl

private theorem bool_eq_of_mod2 {a b : Bool} (h : a.toNat % 2 = b.toNat % 2) : a = b := by
  cases a <;> cases b <;> simp at h <;> rfl

private theorem perm16 (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : Bool) :
    (((t0 ^^ (t7 ^^ (t3 ^^ t11))) ^^ (t1 ^^ (t9 ^^ (t5 ^^ t13)))) ^^
      ((t15 ^^ (t8 ^^ (t4 ^^ t12))) ^^ (t2 ^^ (t10 ^^ (t6 ^^ t14))))) =
    ((((((((((((((((false ^^ t0) ^^ t1) ^^ t2) ^^ t3) ^^ t4) ^^ t5) ^^ t6) ^^ t7) ^^ t8) ^^ t9) ^^
      t10) ^^ t11) ^^ t12) ^^ t13) ^^ t14) ^^ t15) := by
  apply bool_eq_of_mod2; simp only [Bool.false_xor, bxor_mod2]; omega

theorem latch_v0_128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (k : ∀ qAcc : BitVec 128, qAcc = rb.simd.v0 →
      Reaches onExit pc (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := qAcc } } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  k rb.simd.v0 rfl

theorem latch_regs6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (k : ∀ v0 v1 v3 v5 v6 : BitVec 128,
      v0 = rb.simd.v0 → v1 = rb.simd.v1 → v3 = rb.simd.v3 → v5 = rb.simd.v5 → v6 = rb.simd.v6 →
      Reaches onExit pc
        (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := v0, v1 := v1, v3 := v3, v5 := v5, v6 := v6 } } ∗ R)
        post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  k rb.simd.v0 rb.simd.v1 rb.simd.v3 rb.simd.v5 rb.simd.v6 rfl rfl rfl rfl rfl

set_option maxHeartbeats 800000 in
theorem x8_at_100_eq_polyMul (x0 x1 : BitVec 64)
    {v0 v1 v3 v5 v6 qAcc : BitVec 128}
    (hv0 : v0 = xtn8bVal
      (Arm64.zipSimdLanes true 16 ((BitVec.zeroExtend 128 x1 &&& 65535#128) <<< 16)
        (((Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 x1 &&& 65535#128) &&&
              340282366920938463463374607427473309695#128 |||
            (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 65535#64)) &&& 65535#128) <<< 16) &&&
          word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1b0Atom.bytes 0 16) 0)
        fun a b => if (b ^^^ 32768#128).ult (a ^^^ 32768#128) = true then 65535#128 else 0#128))
    (hv1 : v1 = xtn8bVal
      (Arm64.mapSimdLanes true 16
        ((Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 x1 &&& 65535#128) &&&
          word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1a0Atom.bytes 0 16) 0)
        fun a => if (a == 0#128) = true then 65535#128 else 0#128))
    (hv3 : v3 = xtn8bVal
      (Arm64.zipSimdLanes true 16 ((BitVec.zeroExtend 128 x1 &&& 65535#128) <<< 16)
        (((Arm64.mapSimdLanes true 16 0#128 fun _ => BitVec.zeroExtend 128 x1 &&& 65535#128) &&&
              340282366920938463463374607427473309695#128 |||
            (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 65535#64)) &&& 65535#128) <<< 16) &&&
          word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1b0Atom.bytes 0 16) 0)
        fun a b => if (a == b) = true then 65535#128 else 0#128))
    (hv5 : v5 = Arm64.mapSimdLanes true 32 0#128 fun _ =>
      BitVec.zeroExtend 128
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 x0) &&& 281470681808895#64))) &&&
        4294967295#128)
    (hv6 : v6 = Arm64.zipSimdLanes true 32 v5
      (word128OfBytesLE (AtomSep.Pure.readSlice cst16_off1c0Atom.bytes 0 16) 0) ushlFn)
    (hqAcc : qAcc =
      (Arm64.mapSimdLanes true 32
          (Arm64.mapSimdLanes true 32
            (ushll4sVal
              ((((Arm64.evalSimdDupScalar 1#5 v3 &&& 340282366920938463463374607431751499775#128 |||
                     Arm64.getSimdLane v0 8 1 <<< 16) &&&
                   340282366920938463463374606336551550975#128 |||
                 Arm64.getSimdLane v3 8 2 <<< 32) &&&
               340282366920938463463302831312706994175#128 |||
               Arm64.getSimdLane v3 8 3 <<< 48)))
            (fun lane => lane <<< 31))
          (fun a => if (!a.getLsbD 31) = true then 4294967295#128 else 0#128) &&&
        Arm64.zipSimdLanes true 32 v5 (word128OfBytesLE cst16_off1f0Atom.bytes 0) ushlFn) ^^^
      ((Arm64.mapSimdLanes true 32
          (Arm64.mapSimdLanes true 32
            (ushll4sVal (AtomSep.evalSimdPermuteVal false 0#2 3#3 v1 (AtomSep.evalSimdPermuteVal false 0#2 7#3 v1 v0)))
            (fun lane => lane <<< 31))
          (fun a => if (!a.getLsbD 31) = true then 4294967295#128 else 0#128) &&&
        Arm64.zipSimdLanes true 32 v5 (word128OfBytesLE cst16_off1e0Atom.bytes 0) ushlFn) ^^^
      ((Arm64.mapSimdLanes true 32
          (Arm64.mapSimdLanes true 32
            (ushll4sVal (AtomSep.evalSimdPermuteVal false 0#2 7#3 v3 (AtomSep.evalSimdPermuteVal false 0#2 7#3 v1 v0)))
            (fun lane => lane <<< 31))
          (fun a => if (!a.getLsbD 31) = true then 4294967295#128 else 0#128) &&& v6) ^^^
      (Arm64.mapSimdLanes true 32
          (Arm64.mapSimdLanes true 32
            (ushll4sVal (AtomSep.evalSimdPermuteVal false 0#2 7#3 v1 v0))
            (fun lane => lane <<< 31))
          (fun a => if (!a.getLsbD 31) = true then 4294967295#128 else 0#128) &&&
        Arm64.zipSimdLanes true 32 v5 (word128OfBytesLE cst16_off1d0Atom.bytes 0) ushlFn)))) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.truncate 64 (qAcc ^^^ BitVec.truncate 128 ((qAcc ++ qAcc) >>> 64)))) ^^^
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.truncate 64 (qAcc ^^^ BitVec.truncate 128 ((qAcc ++ qAcc) >>> 64)) >>> 32)))) =
      (polyMul (x0.truncate 16) (x1.truncate 16)).zeroExtend 64 := by
  let d0 : BitVec 64 :=
    BitVec.truncate 64 (BitVec.zeroExtend 128 (BitVec.truncate 64 (qAcc ^^^ BitVec.truncate 128 ((qAcc ++ qAcc) >>> 64))))
  have hd0_eq : BitVec.truncate 64 (qAcc ^^^ BitVec.truncate 128 ((qAcc ++ qAcc) >>> 64)) = d0 := by
    dsimp only [d0]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate_eq_setWidth, hk, show k < 128 by omega]
  rw [hd0_eq, zext64_trunc32_xor]; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [fold_quad128_getLsbD qAcc hj, polyMul_getLsbD (x0.truncate 16) (x1.truncate 16) hj]
  let eIdx (e : Nat) : Nat := match e with | 0 => 0 | 1 => 15 | 2 => 1 | _ => 2
  have hq : ∀ (e : Nat), e < 4 →
      qAcc.getLsbD (e * 32 + j) =
        (((x1.truncate 16).getLsbD (eIdx e) && (((x0.truncate 16).zeroExtend 32) <<< (eIdx e)).getLsbD j) ^^
         (((x1.truncate 16).getLsbD (e + 7) && (((x0.truncate 16).zeroExtend 32) <<< (e + 7)).getLsbD j) ^^
          (((x1.truncate 16).getLsbD (e + 3) && (((x0.truncate 16).zeroExtend 32) <<< (e + 3)).getLsbD j) ^^
           ((x1.truncate 16).getLsbD (e + 11) && (((x0.truncate 16).zeroExtend 32) <<< (e + 11)).getLsbD j)))) := by
    intro e he; rw [hqAcc, hv6]; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    rw [getLsbD_mask4FromHalfs _ he hj, getLsbD_wf0_even _ _ he,
        getLsbD_mask4FromHalfs _ he hj, getLsbD_zip1_8b_even _ _ he,
        getLsbD_mask4FromHalfs _ he hj, getLsbD_zip2_8b_even _ _ he,
        getLsbD_mask4FromHalfs _ he hj, getLsbD_zip2_8b_even _ _ he]
    subst hv5
    rcases e with _ | _ | _ | _ | e
    · rw [hv3, hv1, v3_64_bit x1 (m := 0) (by decide) (by decide), v1_64_bit x1 (m := 0) (by decide),
          v3_64_bit x1 (m := 4) (by decide) (by decide), v1_64_bit x1 (m := 4) (by decide),
          getLsbD_ushl_v5 x0 _ 0 (e := 0) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 7 (e := 0) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 3 (e := 0) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 11 (e := 0) (by decide) hj (by decide) (by decide)]
      dsimp only [eIdx]; simp
    · rw [hv0, hv3, hv1, v0_64_bit8 x1, v1_64_bit x1 (m := 1) (by decide),
          v3_64_bit x1 (m := 5) (by decide) (by decide), v1_64_bit x1 (m := 5) (by decide),
          getLsbD_ushl_v5 x0 _ 15 (e := 1) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 8 (e := 1) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 4 (e := 1) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 12 (e := 1) (by decide) hj (by decide) (by decide)]
      dsimp only [eIdx]; simp
    · rw [hv3, hv1, v3_64_bit x1 (m := 2) (by decide) (by decide), v1_64_bit x1 (m := 2) (by decide),
          v3_64_bit x1 (m := 6) (by decide) (by decide), v1_64_bit x1 (m := 6) (by decide),
          getLsbD_ushl_v5 x0 _ 1 (e := 2) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 9 (e := 2) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 5 (e := 2) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 13 (e := 2) (by decide) hj (by decide) (by decide)]
      dsimp only [eIdx]; simp
    · rw [hv3, hv1, v3_64_bit x1 (m := 3) (by decide) (by decide), v1_64_bit x1 (m := 3) (by decide),
          v3_64_bit x1 (m := 7) (by decide) (by decide), v1_64_bit x1 (m := 7) (by decide),
          getLsbD_ushl_v5 x0 _ 2 (e := 3) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 10 (e := 3) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 6 (e := 3) (by decide) hj (by decide) (by decide),
          getLsbD_ushl_v5 x0 _ 14 (e := 3) (by decide) hj (by decide) (by decide)]
      dsimp only [eIdx]; simp
    · omega
  rw [hq 0 (by decide), hq 1 (by decide), hq 2 (by decide), hq 3 (by decide)]
  dsimp only [eIdx, Nat.reduceAdd]; exact perm16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end LibsignalBinary.Proofs.Spqr.Gf16UnaccelAux
