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
import CaseStudies.Ryu.Proofs.Shared.Format64.Step3NegCert

/-!
# Step 3 (`e2 < 0`) of `format64` (`CaseStudies.Ryu.Proofs.X86.Format64.Step3`)

Proves the negative-exponent branch (`blk 12..17, 22..24`) dispatching into Step 4 (`blk 30`
common / `blk 32` general).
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

/-! ## 1. x86-64 Negative-Exponent Arithmetic (derived from `Step3NegCert`) -/

private theorem u8_and127_xor64 (j : Nat) (h1 : 64 ≤ j) (h2 : j < 128) :
    BitVec.ofNat 8 j &&& 127#8 ^^^ 64#8 = BitVec.ofNat 8 (j - 64) := by
  have hAll : ∀ k : Fin 64, BitVec.ofNat 8 (k.val + 64) &&& 127#8 ^^^ 64#8 = BitVec.ofNat 8 k.val := by
    decide
  have h := hAll ⟨j - 64, by omega⟩
  simpa [show j - 64 + 64 = j by omega] using h

private theorem trunc32_zext64_id (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hx := x.isLt; omega

private theorem setWidth32_zext64_id (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have hx := x.isLt; omega

private theorem trunc32_zext64_shr20 (y : BitVec 32) :
    y >>> 20 = BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 + y) >>> 20) := by
  rw [BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y.toNat / 2 ^ 20 < 2 ^ 32)]

private theorem neg_sub_flag (x : BitVec 32) :
    BitVec.truncate 32 (bvInsertBits 0 8 0#64
      (if evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w32 x (BitVec.truncate 32 (-1#64)) = true
       then 1#64 else 0#64)) =
    if (x + 1#32 == 0#32) = true then 0#32 else 1#32 := by
  by_cases hx : x = -1#32
  · subst hx; decide
  · have hCmp : evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w32 x (BitVec.truncate 32 (-1#64)) = true := by
      simp only [L2.cmpPredInvert, evalCmpPred, bne_iff_ne]
      intro h; exact hx (by simpa [show BitVec.truncate 32 (-1#64) = -1#32 by decide] using h)
    have hAdd : (x + 1#32 == 0#32) = false := by
      simp only [Bool.eq_false_iff]
      intro h
      have heq := congrArg BitVec.toNat (eq_of_beq h)
      simp only [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, show (0#32).toNat = 0 from rfl] at heq
      have hlt := x.isLt
      exact hx (BitVec.eq_of_toNat_eq (by rw [show (-1#32).toNat = 2 ^ 32 - 1 by decide]; omega))
    rw [hCmp, hAdd]; decide

private theorem x86_neg_q (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076)
    (c : BitVec 64) (hc : c = -1#64) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofInt 32 (-(me2 : Int)))) * 4294234373#32) >>> 20 -
      BitVec.truncate 32 (bvInsertBits 0 8 0#64
        (if evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w32 (BitVec.ofInt 32 (-(me2 : Int)))
            (BitVec.truncate 32 c) = true then 1#64 else 0#64)) =
    BitVec.ofNat 32 (f64s3NegQ me2) := by
  subst hc
  rw [trunc32_zext64_id, trunc32_zext64_shr20, neg_sub_flag]
  exact neg_q_bv me2 h1 h2

private theorem x86_neg_j_aux (a : BitVec 32) (j : Nat) (hMod : (a + 124#32).toNat % 128 = j)
    (h1 : 64 ≤ j) (h2 : j < 128) :
    (BitVec.truncate 8 a + 124#8 &&& 127#8 ^^^ 64#8) = BitVec.ofNat 8 (j - 64) := by
  have hBase : BitVec.truncate 8 a + 124#8 = BitVec.truncate 8 (a + 124#32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      show (124#8).toNat = 124 from rfl, show (124#32).toNat = 124 from rfl]
    omega
  rw [hBase]
  have hAnd : BitVec.truncate 8 (a + 124#32) &&& 127#8 = BitVec.ofNat 8 j &&& 127#8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, show (127#8).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have : (a + 124#32).toNat % 2 ^ 8 % 2 ^ 7 = (a + 124#32).toNat % 128 := by omega
    rw [this, hMod]; omega
  rw [hAnd]
  exact u8_and127_xor64 j h1 h2

private theorem x86_neg_j (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    (BitVec.truncate 8 (BitVec.ofNat 32 (f64s3NegQ me2) -
      ((BitVec.ofInt 32 (-(me2 : Int)) + BitVec.ofNat 32 (f64s3NegQ me2)) * 65891505#32) >>> 19) +
        124#8 &&& 127#8 ^^^ 64#8) =
    BitVec.ofNat 8 (f64s3NegJ me2 - 64) := by
  have ⟨_, hj1, hj2, _⟩ := neg_bounds me2 h1 h2
  have hm := neg_j_mod me2 h1 h2
  unfold negJ32 at hm
  rw [BitVec.zero_add, BitVec.add_comm (BitVec.ofNat 32 (f64s3NegQ me2))] at hm
  exact x86_neg_j_aux _ _ hm hj1 hj2

private theorem x86_neg_i (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    0#32 - (BitVec.ofInt 32 (-(me2 : Int)) + BitVec.ofNat 32 (f64s3NegQ me2)) =
    BitVec.ofNat 32 (negI me2) := by
  rw [BitVec.add_comm]; exact neg_i_bv me2 h1 h2

private theorem x86_neg_e10 (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    BitVec.ofInt 32 (-(me2 : Int)) + BitVec.ofNat 32 (f64s3NegQ me2) =
    BitVec.ofInt 32 ((f64s3NegQ me2 : Int) - (me2 : Int)) := by
  rw [BitVec.add_comm]
  exact (setWidth32_zext64_id _).symm.trans (neg_e10_bv me2 h1 h2)

public section

/-- Step 3 negative exponent (`e2 < 0`, `blk 12..17, 22..24`): dispatches into `blk 30` (common)
    or `blk 32` (general) with the exact `d2dStep3Neg me2 m2 mms (m2 % 2 == 0)` state. -/
theorem step3_neg_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {bufS : List (BitVec 8)} {sign : Bool}
    (me2 m2 mms : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076)
    (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 53) (hmms : mms ≤ 1)
    (hCommon :
      let s := d2dStep3Neg me2 m2 mms (m2 % 2 == 0)
      s.vmTz = false → s.vrTz = false →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 30
          [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 0xcccccccccccccccd#64,
           .int .w64 (BitVec.ofNat 64 s.vr),
           .int .w64 (BitVec.ofNat 64 s.vm),
           .int .w64 (BitVec.ofNat 64 s.vp)])
    (hGeneral :
      let s := d2dStep3Neg me2 m2 mms (m2 % 2 == 0)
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
      f64Wp runCfg pl ctx tls x p ab 12
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 (-(me2 : Int)))),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 (bvInsertBits 0 8 p (BitVec.ofNat 64 mms)),
         .int .w64 (BitVec.ofNat 64 (4 * m2)),
         .int .w64 (BitVec.zeroExtend 64 (~~~BitVec.ofNat 32 mms))] := by
  unfold f64Wp
  prog_steps
  obtain ⟨hiLt, hj1, hj2, hqLt⟩ := neg_bounds me2 h1 h2
  obtain ⟨hLoLt, hHiLt⟩ := pow5Split_lt (negI me2) hiLt
  let q := f64s3NegQ me2
  let i := negI me2
  let j := f64s3NegJ me2
  unfold f64Ro
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
      (X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
       X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
       f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS))) ?_
  have hAddrLo : BitVec.zeroExtend 64 (BitVec.ofNat 32 i) <<< 4 +
      (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 3 =
      pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * i) := by
    rw [f64_symAddr_3, neg_addr me2 h1 h2, BitVec.add_comm]
  refine f64_load_u64_slice (off := 16 * i)
    (by simp only [envGet]; norm_l2; rw [x86_neg_q me2 h1 h2 _ (by decide), x86_neg_i me2 h1 h2]; exact hAddrLo)
    (by rw [pow5SplitBytes_length]; omega) ?_
  rw [pow5Split_word64_lo i hiLt]
  prog_steps
  have hAddrHi : BitVec.zeroExtend 64 (BitVec.ofNat 32 i) <<< 4 +
      (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 4 =
      pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * i + 8) := by
    rw [f64_symAddr_4, neg_addr me2 h1 h2,
      BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm 8#64, ← BitVec.add_assoc, add_ofNat_add8]
  refine f64_load_u64_slice (off := 16 * i + 8)
    (by simp only [envGet]; norm_l2; rw [x86_neg_q me2 h1 h2 _ (by decide), x86_neg_i me2 h1 h2]; exact hAddrHi)
    (by rw [pow5SplitBytes_length]; omega) ?_
  rw [pow5Split_word64_hi i hiLt]
  prog_steps; norm_l2
  rw [x86_neg_q me2 h1 h2 _ (by decide), x86_neg_j me2 h1 h2, x86_neg_e10 me2 h1 h2]
  have hMp : (BitVec.ofNat 64 (4 * m2) ||| 2#64).toNat = 4 * m2 + 2 := mp_toNat m2 (by omega)
  have hMm : (BitVec.signExtend 64 (~~~BitVec.ofNat 32 mms) + BitVec.ofNat 64 (4 * m2)).toNat =
      4 * m2 - 1 - mms := by
    rw [BitVec.add_comm]
    have hEq : BitVec.signExtend 64 (~~~BitVec.ofNat 32 mms) =
        BitVec.signExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mms)))) := by
      rcases (by omega : mms = 0 ∨ mms = 1) with rfl | rfl <;> decide
    rw [hEq]; exact mm_toNat m2 mms (by omega) hm1 hmms
  have hMv : (BitVec.ofNat 64 (4 * m2)).toNat = 4 * m2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [x86_mulShift64_lane_pub (BitVec.ofNat 64 (4 * m2)) _ (4 * m2) _ _ j hMv hLoLt hHiLt hj1 hj2,
      x86_mulShift64_lane_pub (BitVec.ofNat 64 (4 * m2) ||| 2#64) _ (4 * m2 + 2) _ _ j hMp hLoLt hHiLt hj1 hj2,
      x86_mulShift64_lane_pub (BitVec.signExtend 64 (~~~BitVec.ofNat 32 mms) + BitVec.ofNat 64 (4 * m2)) _
        (4 * m2 - 1 - mms) _ _ j hMm hLoLt hHiLt hj1 hj2]
  have hCmp2 : evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w32 (BitVec.ofNat 32 q)
      (BitVec.truncate 32 2#64) = decide (2 ≤ q) := u32_cmp_ge_ofNat q 2 (by omega) (by decide)
  rw [hCmp2]
  have hPermBack : (X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
      X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
      X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
      f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) := by
    unfold f64Ro; sep_perm
  split
  · -- `q ≥ 2` (`blk 15`)
    rename_i hGe2
    have hGe2' : 2 ≤ q := of_decide_eq_true hGe2
    prog_steps; norm_l2
    have hCmp63 : evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w32
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q))) (BitVec.truncate 32 63#64) =
        decide (63 ≤ q) := by
      have hT : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)) = BitVec.ofNat 32 q := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      rw [hT]; exact u32_cmp_ge_ofNat q 63 (by omega) (by decide)
    rw [hCmp63]; split
    · -- `q ≥ 63` (`blk 17` -> `blk 30`)
      rename_i hGe63
      have hGe63' : 63 ≤ q := of_decide_eq_true hGe63
      prog_steps_block
      have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
          ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
            (q : Int) - (me2 : Int), false, false⟩ := by
        simp only [d2dStep3Neg_eq, show ¬(f64s3NegQ me2 ≤ 1) by omega,
          show ¬(f64s3NegQ me2 < 63) by omega, ↓reduceIte, q]
      refine X86.Entails.trans hPermBack ?_
      have hC := hCommon (by rw [hModel]) (by rw [hModel])
      simpa only [hModel, negV, f64Wp] using hC
    · -- `2 ≤ q < 63` (`blk 16`)
      rename_i hLt63
      have hLt63' : q < 63 := by
        by_cases h : 63 ≤ q
        · exact absurd (decide_eq_true h) hLt63
        · omega
      prog_steps
      rw [neg_bics (4 * m2) q (by omega) (by omega) (by decide)]; split
      · -- `multipleOfPowerOf2 (4 * m2) q = true` -> `blk 23` -> `blk 24` -> `blk 32`
        rename_i hDiv2
        prog_steps_block; prog_steps_block
        have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
            ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
              (q : Int) - (me2 : Int), false, true⟩ := by
          simp only [d2dStep3Neg_eq, show ¬(f64s3NegQ me2 ≤ 1) by omega,
            show f64s3NegQ me2 < 63 by omega, ↓reduceIte, q, hDiv2]
        refine X86.Entails.trans hPermBack ?_
        have hG := hGeneral (by rw [hModel]; exact Or.inr rfl) 0#64
          (bvInsertBits 0 8 (BitVec.ofNat 64 (4 * m2)) (BitVec.zeroExtend 64 1#8))
          (by rw [hModel]; rfl) (by rw [hModel, bvInsertBits_0_8_truncate8_pub]; rfl)
        simpa only [hModel, negV, f64Wp] using hG
      · -- `multipleOfPowerOf2 (4 * m2) q = false` -> `blk 17` -> `blk 30`
        rename_i hNotDiv2
        have hDiv2F : multipleOfPowerOf2 (4 * m2) q = false := Bool.eq_false_iff.mpr hNotDiv2
        prog_steps_block
        have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
            ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
              (q : Int) - (me2 : Int), false, false⟩ := by
          simp only [d2dStep3Neg_eq, show ¬(f64s3NegQ me2 ≤ 1) by omega,
            show f64s3NegQ me2 < 63 by omega, ↓reduceIte, q, hDiv2F]
        refine X86.Entails.trans hPermBack ?_
        have hC := hCommon (by rw [hModel]) (by rw [hModel])
        simpa only [hModel, negV, f64Wp] using hC
  · -- `q ≤ 1` (`blk 13`): loads `ab 0` low byte (`m2 % 2`)
    rename_i hLt2
    have hLe1 : q ≤ 1 := by
      by_cases h : 2 ≤ q
      · exact absurd (decide_eq_true h) hLt2
      · omega
    prog_steps
    unfold f64Stack3
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
        (X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
         X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
         X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
         X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
         X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
         X86.ptsTo p .full bufS))) ?_
    refine f64_load_slot64_u8 (addr := ab 0) (v := BitVec.ofNat 64 m2) (by simp [envGet]) ?_
    prog_steps
    rw [u8_and1_eq0_iff m2]
    have hPermBack2 : (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
        X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
        X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
        X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
        X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
        X86.ptsTo p .full bufS) ⊢
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) := by
      unfold f64Ro f64Stack3; sep_perm
    split
    · -- `m2 % 2 ≠ 0` (`acceptBounds = false`): `blk 22` -> `blk 23` -> `blk 24` -> `blk 32`
      rename_i hOdd
      have hOdd' : m2 % 2 ≠ 0 := of_decide_eq_true hOdd
      prog_steps_block; prog_steps_block; prog_steps_block
      have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
          ⟨negV (4 * m2) me2, wsub64 (negV (4 * m2 + 2) me2) 1, negV (4 * m2 - 1 - mms) me2,
            (q : Int) - (me2 : Int), false, true⟩ := by
        simp only [d2dStep3Neg_eq, show f64s3NegQ me2 ≤ 1 by omega,
          show (m2 % 2 == 0) = false by simp [hOdd'], Bool.false_eq_true, ↓reduceIte, q]
      have hVpSub : BitVec.ofNat 64 (negV (4 * m2 + 2) me2) - 1#64 =
          BitVec.ofNat 64 (wsub64 (negV (4 * m2 + 2) me2) 1) :=
        neg_ofNat_sub_wsub _ 1 (Nat.mod_lt _ (by decide)) (by decide)
      have hEta : ((pow5Split (negI me2)).1, (pow5Split (negI me2)).2) = pow5Split (negI me2) := rfl
      refine X86.Entails.trans hPermBack2 ?_
      have hG := hGeneral (by rw [hModel]; exact Or.inr rfl) 0#64
        (bvInsertBits 0 8 (BitVec.ofNat 64 (4 * m2)) (BitVec.zeroExtend 64 1#8))
        (by rw [hModel]; rfl) (by rw [hModel, bvInsertBits_0_8_truncate8_pub]; rfl)
      rw [hModel] at hG
      simpa only [negV, f64Wp, hEta, hVpSub, j] using hG
    · -- `m2 % 2 = 0` (`acceptBounds = true`): `blk 14` -> `blk 24` -> `blk 32`
      rename_i hEven
      have hEven' : m2 % 2 = 0 := Classical.byContradiction fun h => hEven (decide_eq_true h)
      prog_steps_block; prog_steps_block
      have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
          ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
            (q : Int) - (me2 : Int), mms == 1, true⟩ := by
        simp only [d2dStep3Neg_eq, show f64s3NegQ me2 ≤ 1 by omega,
          show (m2 % 2 == 0) = true by simp [hEven'], ↓reduceIte, q]
      refine X86.Entails.trans hPermBack2 ?_
      have hG := hGeneral (by rw [hModel]; exact Or.inr rfl)
        (bvInsertBits 0 8 p (BitVec.ofNat 64 mms))
        (bvInsertBits 0 8 (BitVec.ofNat 64 (4 * m2)) (BitVec.zeroExtend 64 1#8))
        (by rw [hModel, bvInsertBits_0_8_truncate8_pub]
            rcases (by omega : mms = 0 ∨ mms = 1) with rfl | rfl <;> rfl)
        (by rw [hModel, bvInsertBits_0_8_truncate8_pub]; rfl)
      simpa only [hModel, negV, f64Wp] using hG

end

end CaseStudies.Ryu.X86.Format64
