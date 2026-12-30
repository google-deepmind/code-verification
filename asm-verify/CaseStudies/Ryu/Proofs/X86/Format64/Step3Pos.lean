/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.Format64.Common
public import CaseStudies.Ryu.Proofs.Math.D2DModel

import CaseStudies.Ryu.Proofs.Shared.Format64.Step3Cert

/-!
# Step 3 Positive Exponent (`e2 ≥ 0`) of `format64` (`CaseStudies.Ryu.Proofs.X86.Format64.Step3Pos`)

Proves `step3_pos_correct` (`blk 6..11, 18..21, 25..29`), including the three `pow5_factor`
loops (`blk 9`, `blk 20`, `blk 26`), dispatching into Step 4 (`blk 30` common / `blk 32` general).
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format64

open AsmCore AtomSep
open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.Program
open CaseStudies.Ryu CaseStudies.Ryu.X86
open scoped X86.SepNotation

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, W.bits, evalBinOp])

/-! ## 1. Positive-Exponent & `pow5_factor` Arithmetic -/

private theorem u8_and127_xor64 (j : Nat) (h1 : 64 ≤ j) (h2 : j < 128) :
    BitVec.ofNat 8 j &&& 127#8 ^^^ 64#8 = BitVec.ofNat 8 (j - 64) := by
  have hAll : ∀ k : Fin 64, BitVec.ofNat 8 (k.val + 64) &&& 127#8 ^^^ 64#8 = BitVec.ofNat 8 k.val := by
    decide
  have h := hAll ⟨j - 64, by omega⟩
  simpa [show j - 64 + 64 = j by omega] using h

private theorem trunc32_zext64_shr18 (y : BitVec 32) :
    y >>> 18 = BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 + y) >>> 18) := by
  rw [BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y.toNat / 2 ^ 18 < 2 ^ 32)]

private theorem adc_neg1_ult4_eq_sub (a x : BitVec 32) :
    evalAdc W.w32 a 4294967295#32 (x.ult (BitVec.truncate 32 4#64)) =
      a - if x.ule 3#32 = true then 0#32 else 1#32 := by
  unfold evalAdc
  have hCmp : x.ult (BitVec.truncate 32 4#64) = x.ule 3#32 := by
    simp only [BitVec.ult, BitVec.ule, show (BitVec.truncate 32 4#64).toNat = 4 from rfl,
      show (3#32).toNat = 3 from rfl]
    exact decide_eq_decide.mpr (by omega)
  have hM1 : (4294967295#32 : BitVec 32) = -1#32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hCmp, hM1]
  cases x.ule 3#32
  · simp only [W.bits, Bool.false_eq_true, ↓reduceIte]
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero, ← BitVec.sub_eq_add_neg]
  · simp only [W.bits, ↓reduceIte]
    rw [show BitVec.ofNat 32 1 = 1#32 from rfl, BitVec.add_assoc,
      show (-1#32 : BitVec 32) + 1#32 = 0#32 from by decide,
      BitVec.add_zero, BitVec.sub_zero]

private theorem x86_pos_q (e2 : Nat) (he2 : e2 < 970) :
    evalAdc W.w32 ((BitVec.truncate 32 (BitVec.ofNat 64 e2) * 78913#32) >>> 18) 4294967295#32
      ((BitVec.truncate 32 (BitVec.ofNat 64 e2)).ult (BitVec.truncate 32 4#64)) =
    BitVec.ofNat 32 (f64PosQ e2) := by
  rw [adc_neg1_ult4_eq_sub, trunc32_zext64_shr18]
  exact pos_q_bv e2 he2

private theorem x86_pos_j_aux (a : BitVec 32) (j : Nat) (hJ : a + 125#32 = BitVec.ofNat 32 j)
    (h1 : 64 ≤ j) (h2 : j < 128) :
    (BitVec.truncate 8 a + 125#8 &&& 127#8 ^^^ 64#8) = BitVec.ofNat 8 (j - 64) := by
  have hBase : BitVec.truncate 8 a + 125#8 = BitVec.ofNat 8 j := by
    have hT := congrArg (BitVec.truncate 8) hJ
    have hJ8 : BitVec.truncate 8 (BitVec.ofNat 32 j) = BitVec.ofNat 8 j := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [← hJ8, ← hT]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      show (125#8).toNat = 125 from rfl, show (125#32).toNat = 125 from rfl]
    omega
  rw [hBase]
  exact u8_and127_xor64 j h1 h2

private theorem x86_pos_j (e2 : Nat) (he2 : e2 < 970) :
    (BitVec.truncate 8 (BitVec.ofNat 32 (f64PosQ e2) - BitVec.truncate 32 (BitVec.ofNat 64 e2) +
      (BitVec.ofNat 32 (f64PosQ e2) * 1217359#32) >>> 19) + 125#8 &&& 127#8 ^^^ 64#8) =
    BitVec.ofNat 8 (f64PosJ e2 - 64) := by
  have ⟨_, hj1, hj2⟩ := pos_bounds e2 he2
  have hJ := pos_j_bv e2 he2
  rw [BitVec.zero_add] at hJ
  exact x86_pos_j_aux _ _ hJ hj1 hj2

private def pow5Factor (v : Nat) : Nat :=
  if h : 0 < v ∧ v % 5 = 0 then 1 + pow5Factor (v / 5) else 0
termination_by v
decreasing_by omega

private theorem pow5Factor_dvd {v : Nat} (hv : 1 ≤ v) : 5 ^ pow5Factor v ∣ v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold pow5Factor
    split
    · rename_i h
      have hd := ih (v / 5) (by omega) (by omega)
      obtain ⟨k, hk⟩ := hd
      refine ⟨k, ?_⟩
      rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, ← hk]; omega
    · simp

private theorem pow5Factor_lt64 {v : Nat} (hv1 : 1 ≤ v) (hv : v < 2 ^ 64) : pow5Factor v < 28 := by
  have hle : 5 ^ pow5Factor v ≤ v := Nat.le_of_dvd (by omega) (pow5Factor_dvd hv1)
  have h28 : 2 ^ 64 ≤ 5 ^ 28 := by decide
  by_cases h : pow5Factor v < 28
  · exact h
  · have hpow : 5 ^ 28 ≤ 5 ^ pow5Factor v := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem pow5Factor_ge_iff {v : Nat} (hv : 1 ≤ v) (q : Nat) :
    decide (q ≤ pow5Factor v) = multipleOfPowerOf5 v q := by
  unfold multipleOfPowerOf5
  induction q generalizing v with
  | zero => simp [Nat.mod_one]
  | succ q ih =>
    unfold pow5Factor
    by_cases h5 : v % 5 = 0
    · have hcond : 0 < v ∧ v % 5 = 0 := ⟨by omega, h5⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      have h1 : decide (q + 1 ≤ 1 + pow5Factor (v / 5)) = decide (q ≤ pow5Factor (v / 5)) := by
        simp only [decide_eq_decide]; omega
      rw [h1, ih (by omega)]
      have hmod : (v % 5 ^ (q + 1) == 0) = (v / 5 % 5 ^ q == 0) := by
        rw [Nat.pow_succ, Nat.mul_comm (5 ^ q) 5]
        have hv5 : v = 5 * (v / 5) := by omega
        conv => lhs; rw [hv5]
        rw [Nat.mul_mod_mul_left]
        apply Bool.eq_iff_iff.mpr; simp; omega
      exact hmod.symm
    · have hcond : ¬(0 < v ∧ v % 5 = 0) := fun h => h5 h.2
      rw [dite_eq_right_of_eq_false (eq_false hcond)]
      simp only [show ¬(q + 1 ≤ 0) by omega, decide_false]
      symm
      rw [Bool.eq_false_iff]
      intro h0
      have h0' : v % 5 ^ (q + 1) = 0 := eq_of_beq h0
      have hdvd : 5 ^ (q + 1) ∣ v := Nat.dvd_of_mod_eq_zero h0'
      have h5dvd : 5 ∣ v := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 5 (5 ^ q)) hdvd
      exact h5 (Nat.mod_eq_zero_of_dvd h5dvd)

private theorem mul_inv5_props (v : Nat) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 v * 0xcccccccccccccccd#64).ule 0x3333333333333333#64 = decide (v % 5 = 0) ∧
    (v % 5 = 0 → BitVec.ofNat 64 v * 0xcccccccccccccccd#64 = BitVec.ofNat 64 (v / 5)) := by
  have hInv : (0xcccccccccccccccd#64).toNat = 14757395258967641293 := rfl
  have hLim : (0x3333333333333333#64).toNat = 3689348814741910323 := rfl
  have hMul : (BitVec.ofNat 64 v * 0xcccccccccccccccd#64).toNat =
      (v * 14757395258967641293) % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, hInv]
  have hMod : (v * 14757395258967641293) % 2 ^ 64 =
      (v / 5 + (v % 5) * 14757395258967641293) % 2 ^ 64 := by
    have hvEq : v = 5 * (v / 5) + v % 5 := (Nat.div_add_mod v 5).symm
    conv => lhs; rw [hvEq]
    rw [Nat.add_mul, Nat.mul_assoc 5 (v / 5), Nat.mul_left_comm 5 (v / 5),
      show 5 * 14757395258967641293 = 4 * 2 ^ 64 + 1 from by decide,
      Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc,
      Nat.add_comm ((v / 5) * 4 * 2 ^ 64), Nat.add_mul_mod_self_right]
  rw [hMod] at hMul
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [BitVec.ule_iff_le, BitVec.le_def, hMul, hLim, decide_eq_true_eq]
    have hrem : v % 5 = 0 ∨ v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by omega
    rcases hrem with hr | hr | hr | hr | hr <;> (rw [hr]; omega)
  · intro h5
    apply BitVec.eq_of_toNat_eq
    rw [hMul, h5, BitVec.toNat_ofNat]; omega

private theorem mv_mod5_check (mv : Nat) (hmv : mv < 2 ^ 60) :
    (evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w32
      (BitVec.truncate 32
        (BitVec.ofNat 64 (mv * 0x3333333333333334 / 2 ^ 64) +
         BitVec.ofNat 64 (mv * 0x3333333333333334 / 2 ^ 64) <<< 2))
      (BitVec.truncate 32 (BitVec.ofNat 64 mv))) = decide (mv % 5 ≠ 0) := by
  have hQ : mv * 0x3333333333333334 / 2 ^ 64 = mv / 5 := by
    have h1 : 5 * 0x3333333333333334 = 2 ^ 64 + 4 := by decide
    omega
  rw [hQ]
  simp only [L2.cmpPredInvert, evalCmpPred]
  have hMul5 : BitVec.truncate 32 (BitVec.ofNat 64 (mv / 5) + BitVec.ofNat 64 (mv / 5) <<< 2) =
      BitVec.ofNat 32 (5 * (mv / 5)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mv / 5 < 2 ^ 64)]
    have hsh : (mv / 5) <<< 2 = 4 * (mv / 5) := by rw [Nat.shiftLeft_eq]; omega
    rw [hsh, Nat.mod_eq_of_lt (by omega : 4 * (mv / 5) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : mv / 5 + 4 * (mv / 5) < 2 ^ 64)]
    omega
  rw [hMul5, truncate32_ofNat64]
  by_cases h5 : mv % 5 = 0
  · have heq : 5 * (mv / 5) = mv := by omega
    simp [heq, h5]
  · simp only [h5, not_false_eq_true, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hto
    have hdiff : (mv - 5 * (mv / 5)) % 2 ^ 32 = 0 := by omega
    omega

private theorem not_zext_add_eq (m2 mms : Nat) (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 53) (hmms : mms ≤ 1) :
    ~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mms)) + BitVec.ofNat 64 (4 * m2) =
      BitVec.ofNat 64 (4 * m2 - 1 - mms) := by
  rcases (by omega : mms = 0 ∨ mms = 1) with rfl | rfl
  · apply BitVec.eq_of_toNat_eq
    have h0 : (~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 0))).toNat = 2 ^ 64 - 1 := rfl
    rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    have h1 : (~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 1))).toNat = 2 ^ 64 - 2 := rfl
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem adc_neg1_ult_eq (vp k q : Nat) (hvp : vp < 2 ^ 64) (hk : k < 2 ^ 32) (hq : q < 2 ^ 32)
    (c : BitVec 64) (hc : c = -1#64) :
    evalAdc W.w64 (BitVec.ofNat 64 vp) c
      ((BitVec.ofNat 32 k).ult (BitVec.ofNat 32 q)) =
      BitVec.ofNat 64 (wsub64 vp (if decide (q ≤ k) = true then 1 else 0)) := by
  subst hc
  have hult : (BitVec.ofNat 32 k).ult (BitVec.ofNat 32 q) = decide (k < q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hq, decide_eq_true_eq]
  rw [hult]
  unfold evalAdc
  by_cases hqk : q ≤ k
  · have hlt : ¬(k < q) := by omega
    simp only [hqk, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, wsub64, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hvp]
    omega
  · have hlt : k < q := by omega
    simp only [hqk, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      BitVec.add_assoc, show (-1#64 : BitVec 64) + 1#64 = 0#64 from rfl,
      BitVec.add_zero]
    unfold wsub64
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

private theorem neg1_add_succ32 (k : Nat) :
    4294967295#32 + BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add1_add_succ32 (c : BitVec 32) (k : Nat) :
    c + 1#32 + BitVec.ofNat 32 (k + 1) = c + BitVec.ofNat 32 (k + 1 + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem blk26_loop {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {P : X86.SepProp}
    (q k0 vp : Nat) (vrBv vmBv : BitVec 64)
    (hq : q < 2 ^ 32) (hk0 : k0 < 2 ^ 32) (hvp : vp < 2 ^ 64)
    (hExit : P ⊢ f64Wp runCfg pl ctx tls x p ab 30
      [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)),
       .int .w64 0xcccccccccccccccd#64,
       .int .w64 vrBv,
       .int .w64 vmBv,
       .int .w64 (BitVec.ofNat 64 (wsub64 vp (if decide (q ≤ k0) = true then 1 else 0)))])
    (k v : Nat) (c : BitVec 32)
    (hk : pow5Factor v = k) (hv1 : 1 ≤ v) (hv : v < 2 ^ 64)
    (hc : c + BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k0) :
    P ⊢ f64Wp runCfg pl ctx tls x p ab 26
      [.int .w64 0x3333333333333333#64, .int .w64 (BitVec.zeroExtend 64 c),
       .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)),
       .int .w64 0xcccccccccccccccd#64,
       .int .w64 vrBv,
       .int .w64 (BitVec.ofNat 64 v),
       .int .w64 vmBv,
       .int .w64 (BitVec.ofNat 64 vp)] := by
  unfold f64Wp; prog_steps_block; norm_l2
  have ⟨hUle, hDiv⟩ := mul_inv5_props v hv
  cases k with
  | zero =>
    have h5ne : v % 5 ≠ 0 := by
      intro h5; unfold pow5Factor at hk
      rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, h5⟩)] at hk; omega
    simp only [h5ne, decide_false] at hUle
    simp only [hUle, Bool.false_eq_true, ↓reduceIte]
    rw [show c + 1#32 = BitVec.ofNat 32 k0 from hc]
    prog_steps_block; norm_l2
    prog_steps_block
    prog_steps_block
    have hT32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 k0)) = BitVec.ofNat 32 k0 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hT32, adc_neg1_ult_eq vp k0 q hvp hk0 hq _ (by decide)]
    exact hExit
  | succ k =>
    have h5eq : v % 5 = 0 := Classical.byContradiction fun h5 => by
      unfold pow5Factor at hk
      rw [dite_eq_right_of_eq_false (eq_false (fun h => h5 h.2))] at hk; omega
    have hk' : pow5Factor (v / 5) = k := by
      unfold pow5Factor at hk
      rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, h5eq⟩)] at hk; omega
    simp only [h5eq, decide_true] at hUle
    rw [hUle, hDiv h5eq]
    simp only [↓reduceIte]
    exact blk26_loop q k0 vp vrBv vmBv hq hk0 hvp hExit k (v / 5) (c + 1#32) hk'
      (by omega) (by omega) (by rw [add1_add_succ32]; exact hc)
termination_by k

private theorem blk20_loop {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {P : X86.SepProp}
    (q k0 : Nat) (vrBv mpBv vmBv vpBv : BitVec 64)
    (hq : q < 2 ^ 32) (hk0 : k0 < 2 ^ 32)
    (hExitTrue : decide (q ≤ k0) = true →
      P ⊢ f64Wp runCfg pl ctx tls x p ab 32
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 vrBv,
         .int .w64 (bvInsertBits 0 8 mpBv 1#64),
         .int .w64 vmBv,
         .int .w64 vpBv,
         .int .w64 0#64])
    (hExitFalse : decide (q ≤ k0) = false →
      P ⊢ f64Wp runCfg pl ctx tls x p ab 30
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 vrBv,
         .int .w64 vmBv,
         .int .w64 vpBv])
    (k v : Nat) (c : BitVec 32)
    (hk : pow5Factor v = k) (hv1 : 1 ≤ v) (hv : v < 2 ^ 64)
    (hc : c + BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k0) :
    P ⊢ f64Wp runCfg pl ctx tls x p ab 20
      [.int .w64 0x3333333333333333#64, .int .w64 (BitVec.ofNat 64 v),
       .int .w64 (BitVec.zeroExtend 64 c),
       .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)),
       .int .w64 0xcccccccccccccccd#64,
       .int .w64 vrBv,
       .int .w64 mpBv,
       .int .w64 vmBv,
       .int .w64 vpBv] := by
  unfold f64Wp; prog_steps_block; norm_l2
  have ⟨hUle, hDiv⟩ := mul_inv5_props v hv
  cases k with
  | zero =>
    have h5ne : v % 5 ≠ 0 := by
      intro h5; unfold pow5Factor at hk
      rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, h5⟩)] at hk; omega
    simp only [h5ne, decide_false] at hUle
    simp only [hUle, Bool.false_eq_true, ↓reduceIte]
    rw [show c + 1#32 = BitVec.ofNat 32 k0 from hc]
    prog_steps_block; norm_l2
    prog_steps_block; norm_l2
    have hT32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 k0)) = BitVec.ofNat 32 k0 := by
      apply BitVec.eq_of_toNat_eq; simp
    simp only [hT32, L2.cmpPredInvert, evalCmpPred, ule_ofNat32 q k0 hq hk0]
    by_cases hVm : decide (q ≤ k0) = true
    · simp only [hVm, ↓reduceIte, bvInsertBits_0_8_truncate8_pub,
        show (BitVec.truncate 8 1#64 &&& BitVec.truncate 8 1#64 != 0#8) = true from rfl]
      exact hExitTrue hVm
    · have hVmF : decide (q ≤ k0) = false := Bool.eq_false_iff.mpr hVm
      simp only [hVmF, Bool.false_eq_true, ↓reduceIte, bvInsertBits_0_8_truncate8_pub,
        show (BitVec.truncate 8 0#64 &&& BitVec.truncate 8 0#64 != 0#8) = false from rfl]
      prog_steps_block
      exact hExitFalse hVmF
  | succ k =>
    have h5eq : v % 5 = 0 := Classical.byContradiction fun h5 => by
      unfold pow5Factor at hk
      rw [dite_eq_right_of_eq_false (eq_false (fun h => h5 h.2))] at hk; omega
    have hk' : pow5Factor (v / 5) = k := by
      unfold pow5Factor at hk
      rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, h5eq⟩)] at hk; omega
    simp only [h5eq, decide_true] at hUle
    rw [hUle, hDiv h5eq]
    simp only [↓reduceIte]
    exact blk20_loop q k0 vrBv mpBv vmBv vpBv hq hk0 hExitTrue hExitFalse k (v / 5) (c + 1#32) hk'
      (by omega) (by omega) (by rw [add1_add_succ32]; exact hc)
termination_by k

private theorem blk9_loop {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {P : X86.SepProp}
    (q k0 : Nat) (vrBv vmBv vpBv : BitVec 64)
    (hq : q < 2 ^ 32) (hk0 : k0 < 2 ^ 32)
    (hExitTrue : decide (q ≤ k0) = true → ∀ vrTzReg : BitVec 64, vrTzReg.truncate 8 = 1#8 →
      P ⊢ f64Wp runCfg pl ctx tls x p ab 32
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 vrBv,
         .int .w64 0#64,
         .int .w64 vmBv,
         .int .w64 vpBv,
         .int .w64 vrTzReg])
    (hExitFalse : decide (q ≤ k0) = false →
      P ⊢ f64Wp runCfg pl ctx tls x p ab 30
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 vrBv,
         .int .w64 vmBv,
         .int .w64 vpBv])
    (k v : Nat) (c : BitVec 32)
    (hk : pow5Factor v = k) (hv1 : 1 ≤ v) (hv : v < 2 ^ 64)
    (hc : c + BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k0) :
    P ⊢ f64Wp runCfg pl ctx tls x p ab 9
      [.int .w64 0x3333333333333333#64, .int .w64 (BitVec.zeroExtend 64 c),
       .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)),
       .int .w64 0xcccccccccccccccd#64,
       .int .w64 vrBv,
       .int .w64 vmBv,
       .int .w64 vpBv,
       .int .w64 (BitVec.ofNat 64 v)] := by
  unfold f64Wp; prog_steps_block; norm_l2
  have ⟨hUle, hDiv⟩ := mul_inv5_props v hv
  cases k with
  | zero =>
    have h5ne : v % 5 ≠ 0 := by
      intro h5; unfold pow5Factor at hk
      rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, h5⟩)] at hk; omega
    simp only [h5ne, decide_false] at hUle
    simp only [hUle, Bool.false_eq_true, ↓reduceIte]
    rw [show c + 1#32 = BitVec.ofNat 32 k0 from hc]
    prog_steps_block; norm_l2
    simp only [show (BitVec.truncate 8 0#64 &&& BitVec.truncate 8 0#64 == 0#8) = true from rfl,
      ↓reduceIte]
    prog_steps_block; norm_l2
    have hT32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 k0)) = BitVec.ofNat 32 k0 := by
      apply BitVec.eq_of_toNat_eq; simp
    simp only [hT32, L2.cmpPredInvert, evalCmpPred, ule_ofNat32 q k0 hq hk0]
    by_cases hVr : decide (q ≤ k0) = true
    · simp only [hVr, ↓reduceIte, bvInsertBits_0_8_truncate8_pub,
        show (BitVec.truncate 8 1#64 &&& BitVec.truncate 8 1#64 != 0#8) = true from rfl]
      exact hExitTrue hVr _ (by rw [bvInsertBits_0_8_truncate8_pub]; rfl)
    · have hVrF : decide (q ≤ k0) = false := Bool.eq_false_iff.mpr hVr
      simp only [hVrF, Bool.false_eq_true, ↓reduceIte, bvInsertBits_0_8_truncate8_pub,
        show (BitVec.truncate 8 0#64 &&& BitVec.truncate 8 0#64 != 0#8) = false from rfl]
      exact hExitFalse hVrF
  | succ k =>
    have h5eq : v % 5 = 0 := Classical.byContradiction fun h5 => by
      unfold pow5Factor at hk
      rw [dite_eq_right_of_eq_false (eq_false (fun h => h5 h.2))] at hk; omega
    have hk' : pow5Factor (v / 5) = k := by
      unfold pow5Factor at hk
      rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, h5eq⟩)] at hk; omega
    simp only [h5eq, decide_true] at hUle
    rw [hUle, hDiv h5eq]
    simp only [↓reduceIte]
    exact blk9_loop q k0 vrBv vmBv vpBv hq hk0 hExitTrue hExitFalse k (v / 5) (c + 1#32) hk'
      (by omega) (by omega) (by rw [add1_add_succ32]; exact hc)
termination_by k

public section

/-- Step 3 non-negative exponent (`e2 ≥ 0`, `blk 6..11, 18..21, 25..29`): dispatches into `blk 30`
    (common) or `blk 32` (general) with the exact `d2dStep3Pos e2 m2 mms (m2 % 2 == 0)` state. -/
theorem step3_pos_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {bufS : List (BitVec 8)} {sign : Bool}
    (e2 m2 mms : Nat) (he2 : e2 < 970)
    (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 53) (hmms : mms ≤ 1)
    (hCommon :
      let s := d2dStep3Pos e2 m2 mms (m2 % 2 == 0)
      s.vmTz = false → s.vrTz = false →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 30
          [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 0xcccccccccccccccd#64,
           .int .w64 (BitVec.ofNat 64 s.vr),
           .int .w64 (BitVec.ofNat 64 s.vm),
           .int .w64 (BitVec.ofNat 64 s.vp)])
    (hGeneral :
      let s := d2dStep3Pos e2 m2 mms (m2 % 2 == 0)
      (s.vmTz = true ∨ s.vrTz = true) →
      ∀ (vmTzReg vrTzReg : BitVec 64),
        vmTzReg.truncate 8 = BitVec.ofNat 8 s.vmTz.toNat →
        vrTzReg.truncate 8 = BitVec.ofNat 8 s.vrTz.toNat →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 32
          [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 0xcccccccccccccccd#64,
           .int .w64 (BitVec.ofNat 64 s.vr),
           .int .w64 vmTzReg,
           .int .w64 (BitVec.ofNat 64 s.vm),
           .int .w64 (BitVec.ofNat 64 s.vp),
           .int .w64 vrTzReg]) :
    (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
      f64Wp runCfg pl ctx tls x p ab 6
        [.int .w64 (BitVec.ofNat 64 e2),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 (BitVec.ofNat 64 (4 * m2)),
         .int .w64 (BitVec.zeroExtend 64 (~~~BitVec.ofNat 32 mms)),
         .int .w64 (BitVec.ofNat 64 mms)] := by
  have ⟨hqLt, hj1, hj2⟩ := pos_bounds e2 he2
  have hLoLt : (pow5InvSplit (f64PosQ e2)).1 < 2 ^ 64 := (pow5InvSplit_lt (f64PosQ e2) (by omega)).1
  have hHiLt : (pow5InvSplit (f64PosQ e2)).2 < 2 ^ 64 := (pow5InvSplit_lt (f64PosQ e2) (by omega)).2
  let q := f64PosQ e2
  let j := f64PosJ e2
  unfold f64Wp f64Ro
  prog_steps
  norm_l2
  rw [x86_pos_q e2 he2]
  have hAddrLo : BitVec.zeroExtend 64 (BitVec.ofNat 32 q) <<< 4 +
      (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 1 =
      pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * q) := by
    rw [f64_symAddr_1, shl4_ofNat q (by omega), BitVec.add_comm]
  have hAddrHi : BitVec.zeroExtend 64 (BitVec.ofNat 32 q) <<< 4 +
      (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 2 =
      pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * q + 8) := by
    rw [f64_symAddr_2, shl4_ofNat q (by omega), BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm 8#64,
      ← BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
      (X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
       X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
       f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
       X86.ptsTo p .full bufS))) ?_
  refine f64_load_u64_slice (base := pl.atomAddr invPow5SplitAtomId)
    (off := 16 * q) (bs := invPow5SplitBytes) (by simp only [envGet, Val.as64]; exact hAddrLo)
    (by simp [invPow5SplitBytes_length]; omega) ?_
  rw [invPow5Split_word64_lo q (by omega)]
  prog_steps
  refine f64_load_u64_slice (base := pl.atomAddr invPow5SplitAtomId)
    (off := 16 * q + 8) (bs := invPow5SplitBytes) (by simp only [envGet, Val.as64]; exact hAddrHi)
    (by simp [invPow5SplitBytes_length]; omega) ?_
  rw [invPow5Split_word64_hi q (by omega)]
  prog_steps
  norm_l2
  rw [x86_pos_j e2 he2]
  have hMp : (BitVec.ofNat 64 (4 * m2) ||| 2#64).toNat = 4 * m2 + 2 := mp_toNat m2 (by omega)
  have hMm : (BitVec.signExtend 64 (~~~BitVec.ofNat 32 mms) + BitVec.ofNat 64 (4 * m2)).toNat =
      4 * m2 - 1 - mms := by
    rw [BitVec.add_comm]
    have h := mm_toNat m2 mms (by omega) hm1 hmms
    simpa [truncate32_ofNat64] using h
  have hMv : (BitVec.ofNat 64 (4 * m2)).toNat = 4 * m2 := by
    rw [BitVec.toNat_ofNat]; omega
  rw [x86_mulShift64_lane_pub _ _ _ _ _ _ hMp hLoLt hHiLt hj1 hj2,
      x86_mulShift64_lane_pub _ _ _ _ _ _ hMm hLoLt hHiLt hj1 hj2,
      x86_mulShift64_lane_pub _ _ _ _ _ _ hMv hLoLt hHiLt hj1 hj2]
  have hCmp22 : evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w32
      (BitVec.ofNat 32 q) (BitVec.truncate 32 22#64) = decide (22 ≤ q) :=
    u32_cmp_ge_ofNat q 22 (by omega) (by decide)
  rw [hCmp22]
  have hPermBack : (X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
      X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
      X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
      f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
      X86.ptsTo p .full bufS) ⊢
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
       X86.ptsTo p .full bufS) := by
    unfold f64Ro; sep_perm
  split
  · rename_i hGe22
    have hGe22' : 22 ≤ q := of_decide_eq_true hGe22
    have hModel : d2dStep3Pos e2 m2 mms (m2 % 2 == 0) =
        ⟨mulShift64 (4 * m2) (pow5InvSplit q) j,
         mulShift64 (4 * m2 + 2) (pow5InvSplit q) j,
         mulShift64 (4 * m2 - 1 - mms) (pow5InvSplit q) j,
         (q : Int), false, false⟩ := by
      simp only [d2dStep3Pos, show ¬(f64PosQ e2 ≤ 21) by omega, ↓reduceIte, q, j, f64PosQ, f64PosJ]
    have hEta : ((pow5InvSplit q).1, (pow5InvSplit q).2) = pow5InvSplit q := rfl
    refine X86.Entails.trans hPermBack ?_
    have hC := hCommon (by rw [hModel]) (by rw [hModel])
    rw [hModel] at hC
    simpa only [f64Wp, hEta, show BitVec.ofInt 32 (q : Int) = BitVec.ofNat 32 q from rfl] using hC
  · rename_i hLt22
    have hLe21 : q ≤ 21 := by
      by_cases h : 22 ≤ q
      · exact absurd (decide_eq_true h) hLt22
      · omega
    prog_steps; norm_l2
    have hMv5 : evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w32
        (BitVec.truncate 32
          (BitVec.ofNat 64 ((BitVec.ofNat 64 (4 * m2)).toNat * (0x3333333333333334#64).toNat / 2 ^ 64) +
           BitVec.ofNat 64 ((BitVec.ofNat 64 (4 * m2)).toNat * (0x3333333333333334#64).toNat / 2 ^ 64) <<< 2))
        (BitVec.truncate 32 (BitVec.ofNat 64 (4 * m2))) = decide (4 * m2 % 5 ≠ 0) := by
      rw [hMv]; exact mv_mod5_check (4 * m2) (by omega)
    have hEta : ((pow5InvSplit q).1, (pow5InvSplit q).2) = pow5InvSplit q := rfl
    have hPermBack2 : (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
        X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
        X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
        X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
        X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
        X86.ptsTo p .full bufS) ⊢
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
         X86.ptsTo p .full bufS) := by
      unfold f64Ro f64Stack3; sep_perm
    rw [hEta]
    simp only [hMv5]; split
    · -- `4 * m2 % 5 ≠ 0` (`blk 18`): loads `ab 0` byte 0 for `acceptBounds`
      rename_i hNe5
      have hNe5' : 4 * m2 % 5 ≠ 0 := of_decide_eq_true hNe5
      prog_steps
      unfold f64Stack3
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
          (X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
           X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
           X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
           X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
           X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
           X86.ptsTo p .full bufS))) ?_
      refine f64_load_slot64_u8 (addr := ab 0) (v := BitVec.ofNat 64 m2) (by simp [envGet]) ?_
      prog_steps
      rw [u8_and1_eq0_iff m2]
      split
      · -- `m2 % 2 ≠ 0` (`acceptBounds = false`): `blk 25` -> `blk 26` -> `blk 27` -> `blk 28` -> `blk 29` -> `blk 30`
        rename_i hOdd
        have hOdd' : m2 % 2 ≠ 0 := of_decide_eq_true hOdd
        prog_steps_block
        have hMpBv : BitVec.ofNat 64 (4 * m2) ||| 2#64 = BitVec.ofNat 64 (4 * m2 + 2) :=
          BitVec.eq_of_toNat_eq (by rw [hMp, BitVec.toNat_ofNat]; omega)
        rw [hMpBv]
        let k0 := pow5Factor (4 * m2 + 2)
        have hk0Lt : k0 < 28 := pow5Factor_lt64 (by omega) (by omega)
        have hModel : d2dStep3Pos e2 m2 mms (m2 % 2 == 0) =
            ⟨mulShift64 (4 * m2) (pow5InvSplit q) j,
             wsub64 (mulShift64 (4 * m2 + 2) (pow5InvSplit q) j)
               (if multipleOfPowerOf5 (4 * m2 + 2) q = true then 1 else 0),
             mulShift64 (4 * m2 - 1 - mms) (pow5InvSplit q) j,
             (q : Int), false, false⟩ := by
          simp only [d2dStep3Pos, show f64PosQ e2 ≤ 21 by omega, show ¬(4 * m2 % 5 = 0) by omega,
            show (m2 % 2 == 0) = false by simp [hOdd'], Bool.false_eq_true, ↓reduceIte, q, j, f64PosQ, f64PosJ]
        refine blk26_loop q k0 (mulShift64 (4 * m2 + 2) (pow5InvSplit q) j) _ _
          (by omega) (by omega) (Nat.mod_lt _ (Nat.two_pow_pos 64)) ?_ k0 (4 * m2 + 2) 4294967295#32
          rfl (by omega) (by omega) (neg1_add_succ32 k0)
        refine X86.Entails.trans hPermBack2 ?_
        have hC := hCommon (by rw [hModel]) (by rw [hModel])
        rw [hModel] at hC
        rw [pow5Factor_ge_iff (by omega : 1 ≤ 4 * m2 + 2) q]
        simpa only [show BitVec.ofInt 32 (q : Int) = BitVec.ofNat 32 q from rfl] using hC
      · -- `m2 % 2 = 0` (`acceptBounds = true`): `blk 19` -> `blk 20` -> `blk 21` -> `blk 28` -> `blk 32` / `blk 30`
        rename_i hEven
        have hEven' : m2 % 2 = 0 := Classical.byContradiction fun h => hEven (decide_eq_true h)
        prog_steps_block; norm_l2
        rw [not_zext_add_eq m2 mms hm1 hm2 hmms]
        let k0 := pow5Factor (4 * m2 - 1 - mms)
        have hk0Lt : k0 < 28 := pow5Factor_lt64 (by omega) (by omega)
        have hP5 := pow5Factor_ge_iff (by omega : 1 ≤ 4 * m2 - 1 - mms) q
        refine blk20_loop q k0 _ _ _ _ (by omega) (by omega) ?_ ?_ k0 (4 * m2 - 1 - mms) 4294967295#32
          rfl (by omega) (by omega) (neg1_add_succ32 k0)
        · intro hGe
          have hVm : multipleOfPowerOf5 (4 * m2 - 1 - mms) q = true := by rw [← hP5]; exact hGe
          have hModel : d2dStep3Pos e2 m2 mms (m2 % 2 == 0) =
              ⟨mulShift64 (4 * m2) (pow5InvSplit q) j,
               mulShift64 (4 * m2 + 2) (pow5InvSplit q) j,
               mulShift64 (4 * m2 - 1 - mms) (pow5InvSplit q) j,
               (q : Int), true, false⟩ := by
            simp only [d2dStep3Pos, show f64PosQ e2 ≤ 21 by omega, show ¬(4 * m2 % 5 = 0) by omega,
              show (m2 % 2 == 0) = true by simp [hEven'], hVm, ↓reduceIte, q, j, f64PosQ, f64PosJ]
          refine X86.Entails.trans hPermBack2 ?_
          have hG := hGeneral (by rw [hModel]; exact Or.inl rfl)
            (bvInsertBits 0 8 (BitVec.ofNat 64 (4 * m2) ||| 2#64) 1#64) 0#64
            (by rw [hModel, bvInsertBits_0_8_truncate8_pub]; rfl) (by rw [hModel]; rfl)
          rw [hModel] at hG
          simpa only [show BitVec.ofInt 32 (q : Int) = BitVec.ofNat 32 q from rfl] using hG
        · intro hGe
          have hVmF : multipleOfPowerOf5 (4 * m2 - 1 - mms) q = false := by rw [← hP5]; exact hGe
          have hModel : d2dStep3Pos e2 m2 mms (m2 % 2 == 0) =
              ⟨mulShift64 (4 * m2) (pow5InvSplit q) j,
               mulShift64 (4 * m2 + 2) (pow5InvSplit q) j,
               mulShift64 (4 * m2 - 1 - mms) (pow5InvSplit q) j,
               (q : Int), false, false⟩ := by
            simp only [d2dStep3Pos, show f64PosQ e2 ≤ 21 by omega, show ¬(4 * m2 % 5 = 0) by omega,
              show (m2 % 2 == 0) = true by simp [hEven'], hVmF, ↓reduceIte, q, j, f64PosQ, f64PosJ]
          refine X86.Entails.trans hPermBack2 ?_
          have hC := hCommon (by rw [hModel]) (by rw [hModel])
          rw [hModel] at hC
          simpa only [show BitVec.ofInt 32 (q : Int) = BitVec.ofNat 32 q from rfl] using hC
    · -- `4 * m2 % 5 = 0` (`blk 8` -> `blk 9` -> `blk 10` -> `blk 29` -> `blk 32` / `blk 30`)
      rename_i hEq5
      have hEq5' : 4 * m2 % 5 = 0 := Classical.byContradiction fun h => hEq5 (decide_eq_true h)
      prog_steps_block
      let k0 := pow5Factor (4 * m2)
      have hk0Lt : k0 < 28 := pow5Factor_lt64 (by omega) (by omega)
      have hP5 := pow5Factor_ge_iff (by omega : 1 ≤ 4 * m2) q
      refine blk9_loop q k0 _ _ _ (by omega) (by omega) ?_ ?_ k0 (4 * m2) 4294967295#32
        rfl (by omega) (by omega) (neg1_add_succ32 k0)
      · intro hGe vrTzReg hVrReg
        have hVr : multipleOfPowerOf5 (4 * m2) q = true := by rw [← hP5]; exact hGe
        have hModel : d2dStep3Pos e2 m2 mms (m2 % 2 == 0) =
            ⟨mulShift64 (4 * m2) (pow5InvSplit q) j,
             mulShift64 (4 * m2 + 2) (pow5InvSplit q) j,
             mulShift64 (4 * m2 - 1 - mms) (pow5InvSplit q) j,
             (q : Int), false, true⟩ := by
          simp only [d2dStep3Pos, show f64PosQ e2 ≤ 21 by omega, hEq5', hVr, ↓reduceIte,
            q, j, f64PosQ, f64PosJ]
        refine X86.Entails.trans hPermBack ?_
        have hG := hGeneral (by rw [hModel]; exact Or.inr rfl) 0#64 vrTzReg
          (by rw [hModel]; rfl) (by rw [hModel, hVrReg]; rfl)
        rw [hModel] at hG
        simpa only [show BitVec.ofInt 32 (q : Int) = BitVec.ofNat 32 q from rfl] using hG
      · intro hGe
        have hVrF : multipleOfPowerOf5 (4 * m2) q = false := by rw [← hP5]; exact hGe
        have hModel : d2dStep3Pos e2 m2 mms (m2 % 2 == 0) =
            ⟨mulShift64 (4 * m2) (pow5InvSplit q) j,
             mulShift64 (4 * m2 + 2) (pow5InvSplit q) j,
             mulShift64 (4 * m2 - 1 - mms) (pow5InvSplit q) j,
             (q : Int), false, false⟩ := by
          simp only [d2dStep3Pos, show f64PosQ e2 ≤ 21 by omega, hEq5', hVrF, ↓reduceIte,
            q, j, f64PosQ, f64PosJ]
        refine X86.Entails.trans hPermBack ?_
        have hC := hCommon (by rw [hModel]) (by rw [hModel])
        rw [hModel] at hC
        simpa only [show BitVec.ofInt 32 (q : Int) = BitVec.ofNat 32 q from rfl] using hC

end

end CaseStudies.Ryu.X86.Format64
