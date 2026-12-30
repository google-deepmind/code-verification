/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format64.Join
import CaseStudies.Ryu.Proofs.V2.Format64.Step3Loop
import CaseStudies.Ryu.Proofs.V2.Format64.Step3Pos
import CaseStudies.Ryu.Proofs.V2.Format64.Step3Neg
import CaseStudies.Ryu.Proofs.Shared.Format64.Step3Cert
import CaseStudies.Ryu.Proofs.Shared.Format64.PrettyLemmas
import CaseStudies.Ryu.Proofs.Math.D2DEquiv

/-!
# `ryu::pretty::format64`: Entry, Zero Fast Path, Step 2, & Composition (`CaseStudies.Ryu.Proofs.Format64.Step3Entry`)

- **Role**: `Role::Proof` (untrusted). Proves the entry prologue (`+0x000..+0x01c`), sign handling
  (`+0x020..+0x040`), zero fast path (`+0x044..+0x070`), Step 2 exponent/mantissa extraction and
  dispatch (`+0x074..+0x09c`) into `f64s3_pos` / `f64s3_neg`, and composes with `D2DEquiv` down to
  `AbiCallOk` parameterized over `Format64Step4CommonOk` and `Format64Step4GeneralOk`.
- **Key Exports**: `format64_atom_ok_of_step4`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## Bit-pattern & `render64` helpers -/

private theorem unpackRaw64_eq (x : BitVec 64) :
    fpFormat64.unpackRaw x.toNat =
      (decide (2 ^ 63 ≤ x.toNat), (x.toNat % 2 ^ 63) / 2 ^ 52, x.toNat % 2 ^ 52) := by
  unfold FpFormat.unpackRaw fpFormat64
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have h1 : (x.toNat >>> (11 + 52) &&& 1 != 0) = decide (2 ^ 63 ≤ x.toNat) := by
    rw [show (11 : Nat) + 52 = 63 by rfl, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    by_cases h : 2 ^ 63 ≤ x.toNat
    · have : x.toNat / 2 ^ 63 % 2 = 1 := by omega
      simp [h, this]
    · have : x.toNat / 2 ^ 63 % 2 = 0 := by omega
      simp [h, this]
  have h2 : (x.toNat >>> 52 &&& (1 <<< 11) - 1) = (x.toNat % 2 ^ 63) / 2 ^ 52 := by
    rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) <<< 11 = 2 ^ 11 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h3 : (x.toNat &&& (1 <<< 52) - 1) = x.toNat % 2 ^ 52 := by
    rw [show (1 : Nat) <<< 52 = 2 ^ 52 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [h1, h2, h3]

private theorem f64_exp_bv (x : BitVec 64) :
    x >>> 52 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 11 - 1) =
      BitVec.ofNat 64 (x.toNat / 2 ^ 52 % 2 ^ 11) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (BitVec.ofNat 64 (Nat.shiftLeft 1 11 - 1)).toNat = 2 ^ 11 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  have := x.isLt; omega

private theorem f64_mant_bv (x : BitVec 64) :
    x &&& 4503599627370495#64 = BitVec.ofNat 64 (x.toNat % 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (4503599627370495#64).toNat = 2 ^ 52 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  have := x.isLt; omega

private theorem f64_sign_bit (x : BitVec 64) : x.getLsbD 63 = decide (2 ^ 63 ≤ x.toNat) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.mpr
  have := x.isLt; omega

private theorem f64_sign_shr (x : BitVec 64) :
    x >>> 63 = BitVec.ofNat 64 (decide (2 ^ 63 ≤ x.toNat)).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := x.isLt
  by_cases h : 2 ^ 63 ≤ x.toNat <;> simp [h] <;> omega

private theorem f64_fin_fields (x : BitVec 64) (hnan : fpFormat64.isNaNRaw x.toNat = false)
    (hinf : fpFormat64.isInfRaw x.toNat = false) : x.toNat / 2 ^ 52 % 2 ^ 11 < 2047 := by
  have hmax : fpFormat64.maxExp = 2047 := by decide
  unfold FpFormat.isNaNRaw at hnan; unfold FpFormat.isInfRaw at hinf
  rw [unpackRaw64_eq] at hnan hinf; simp only [hmax] at hnan hinf
  have := x.isLt
  refine Nat.lt_of_not_le fun hc => ?_
  have h1 : x.toNat % 2 ^ 63 / 2 ^ 52 = 2047 := by omega
  simp only [h1, beq_self_eq_true, Bool.true_and] at hnan hinf
  by_cases h0 : x.toNat % 2 ^ 52 = 0 <;> simp [h0] at hnan hinf

private theorem f64_isZero (x : BitVec 64) :
    fpFormat64.isZeroRaw x.toNat =
      decide (x.toNat % 2 ^ 52 = 0 ∧ x.toNat / 2 ^ 52 % 2 ^ 11 = 0) := by
  unfold FpFormat.isZeroRaw; rw [unpackRaw64_eq]
  have := x.isLt
  have h1 : x.toNat % 2 ^ 63 / 2 ^ 52 = x.toNat / 2 ^ 52 % 2 ^ 11 := by omega
  rw [h1]
  by_cases h2 : x.toNat / 2 ^ 52 % 2 ^ 11 = 0 <;> by_cases h3 : x.toNat % 2 ^ 52 = 0 <;>
    simp [h2, h3]

private theorem f64_render_eq (x : BitVec 64) (hnan : fpFormat64.isNaNRaw x.toNat = false)
    (hinf : fpFormat64.isInfRaw x.toNat = false) :
    render64 x =
      if x.toNat % 2 ^ 52 = 0 ∧ x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then
        (if decide (2 ^ 63 ≤ x.toNat) then ascii!"-0.0" else ascii!"0.0")
      else
        ryuLayout64 (decide (2 ^ 63 ≤ x.toNat))
          (d2d (x.toNat % 2 ^ 52) (x.toNat / 2 ^ 52 % 2 ^ 11)).1
          (d2d (x.toNat % 2 ^ 52) (x.toNat / 2 ^ 52 % 2 ^ 11)).2 := by
  have hz := f64_isZero x
  unfold render64 renderFloat
  rw [show ryuFormat64.fp = fpFormat64 from rfl, hnan, hinf, hz, unpackRaw64_eq]
  by_cases h : x.toNat % 2 ^ 52 = 0 ∧ x.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · simp [h]
  · have hc : chooseDecimal fpFormat64 x.toNat =
        d2d (x.toNat % 2 ^ 52) (x.toNat / 2 ^ 52 % 2 ^ 11) :=
      (d2d_eq_chooseDecimal64 x (by simp [hnan]) (by simp [hinf]) (by simp [hz, h])).symm
    rw [hc]; simp only [h, decide_false, Bool.false_eq_true, ite_false]; rfl

private theorem f64_or_hidden (m : Nat) (hm : m < 2 ^ 52) :
    BitVec.ofNat 64 m ||| 4503599627370496#64 = BitVec.ofNat 64 (2 ^ 52 + m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ 52 + m < 2 ^ 64),
    show 4503599627370496 % 2 ^ 64 = 2 ^ 52 by decide, Nat.or_two_pow_eq_add_of_lt hm]
  omega

private theorem f64_shl2 (m : Nat) : BitVec.ofNat 64 m <<< 2 = BitVec.ofNat 64 (4 * m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem f64_sub_pos (e : Nat) (h1 : 1077 ≤ e) (h2 : e < 2047) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 e - 1077#32) = BitVec.ofNat 64 (e - 1077) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_ofNat]; omega

private theorem f64_sub_neg (e : Nat) (h1 : 1 ≤ e) (h2 : e < 1077) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 e - 1077#32) =
      BitVec.zeroExtend 64 (BitVec.ofInt 32 (-((1077 - e : Nat) : Int))) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

private theorem f64_bit31_pos (e : Nat) (h : e < 2 ^ 31) :
    (BitVec.truncate 32 (BitVec.ofNat 64 e)).getLsbD 31 = false := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [decide_eq_false_iff_not]; omega

private theorem f64_bit31_neg (me : Nat) (h1 : 1 ≤ me) (h2 : me ≤ 1076) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofInt 32 (-(me : Int))))).getLsbD 31 = true := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofInt]
  simp only [decide_eq_true_iff]; omega

private theorem f64_trunc32_ne_zero (e : Nat) (h1 : e ≠ 0) (h2 : e < 2047) :
    (BitVec.truncate 32 (BitVec.ofNat 64 e) == BitVec.truncate 32 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega

private theorem cs_subPState_2 (exp : Nat) (he : exp < 2 ^ 32) :
    ConditionHolds CondCode.CS
      (subPState (BitVec.truncate 32 (BitVec.ofNat 64 exp)) (BitVec.truncate 32 2#64)) =
      decide (2 ≤ exp) := by
  rw [truncate32_ofNat64 exp, show BitVec.truncate 32 2#64 = 2#32 from rfl]
  simp only [ConditionHolds, subPState_c]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega

private theorem cs_pstate_zero :
    ConditionHolds CondCode.CS (PState.ofBits4 0#4) = false := by decide

private theorem f64_mmShift_bv (mant exp : Nat) (hm : mant < 2 ^ 52) (he : exp < 2047) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (if ConditionHolds CondCode.CS
            (if (BitVec.ofNat 64 mant == 0#64) = true then
               subPState (BitVec.truncate 32 (BitVec.ofNat 64 exp)) (BitVec.truncate 32 2#64)
             else PState.ofBits4 0#4) = true then
         BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
      BitVec.ofNat 64 (d2dMmShift mant exp) := by
  by_cases hmz : mant = 0
  · subst hmz
    rw [show (BitVec.ofNat 64 0 == 0#64) = true from rfl]
    simp only [↓reduceIte, cs_subPState_2 exp (by omega)]
    by_cases h2 : 2 ≤ exp
    · have hlt : ¬ exp ≤ 1 := by omega
      simp [d2dMmShift, hlt, h2]
    · have hlt : exp ≤ 1 := by omega
      simp [d2dMmShift, hlt, h2]
  · have hmn : (BitVec.ofNat 64 mant == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp [d2dMmShift, hmz, hmn, cs_pstate_zero]

private theorem ctx_expose_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)} :
    Format64Ctx onExit pl mm wm ⊢
      Format64Ctx onExit pl mm wm ∗ CodeAtomLoaded format64Atom pl := by
  have hdup : Format64Ctx onExit pl mm wm ⊢
      Format64Ctx onExit pl mm wm ∗ Format64Ctx onExit pl mm wm := by sep_perm
  refine Entails.trans hdup (sepConj_mono (Entails.refl _) ?_)
  unfold Format64Ctx; sep_perm

private theorem ptsTo_split3 (a : BitVec 64) (b0 b1 b2 : BitVec 8) (rest : List (BitVec 8))
    (hr : rest.length = 21) :
    ptsTo a .full (b0 :: b1 :: b2 :: rest) =
      ptsTo a .full [b0, b1] ∗ ptsTo (a + 2#64) .full [b2] ∗ ptsTo (a + 3#64) .full rest := by
  have h1 : ptsTo a .full ([b0, b1] ++ (b2 :: rest)) =
      ptsTo a .full [b0, b1] ∗ ptsTo (a + 2#64) .full (b2 :: rest) := ptsTo_append (by simp [hr])
  have h2 : ptsTo (a + 2#64) .full ([b2] ++ rest) =
      ptsTo (a + 2#64) .full [b2] ∗ ptsTo (a + 3#64) .full rest := by
    have ha : (a + 2#64) + BitVec.ofNat 64 1 = a + 3#64 := by bv_omega
    rw [← ha]; exact ptsTo_append (by simp [hr])
  simpa only [List.cons_append, List.nil_append, sepConj_assoc] using h1.trans (congrArg _ h2)

private theorem ptsTo_split4 (a : BitVec 64) (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8))
    (hr : rest.length = 20) :
    ptsTo a .full (b0 :: b1 :: b2 :: b3 :: rest) =
      ptsTo a .full [b0] ∗ ptsTo (a + 1#64) .full [b1, b2] ∗
      ptsTo (a + 3#64) .full [b3] ∗ ptsTo (a + 4#64) .full rest := by
  have h1 : ptsTo a .full ([b0] ++ (b1 :: b2 :: b3 :: rest)) =
      ptsTo a .full [b0] ∗ ptsTo (a + 1#64) .full (b1 :: b2 :: b3 :: rest) :=
    ptsTo_append (by simp [hr])
  have h2 : ptsTo (a + 1#64) .full ([b1, b2] ++ (b3 :: rest)) =
      ptsTo (a + 1#64) .full [b1, b2] ∗ ptsTo (a + 3#64) .full (b3 :: rest) := by
    have ha : (a + 1#64) + BitVec.ofNat 64 2 = a + 3#64 := by bv_omega
    rw [← ha]; exact ptsTo_append (by simp [hr])
  have h3 : ptsTo (a + 3#64) .full ([b3] ++ rest) =
      ptsTo (a + 3#64) .full [b3] ∗ ptsTo (a + 4#64) .full rest := by
    have ha : (a + 3#64) + BitVec.ofNat 64 1 = a + 4#64 := by bv_omega
    rw [← ha]; exact ptsTo_append (by simp [hr])
  simpa only [List.cons_append, List.nil_append, sepConj_assoc] using
    h1.trans (congrArg _ (h2.trans (congrArg _ h3)))

/-! ## Zero fast path (`+0x044..+0x070`) -/

private theorem f64_zero_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8)) (sign : Bool)
    (hal : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hsp_bound : 64 ≤ rb0.sp.toNat)
    (hhi : F64Hi rb0 rb)
    (hx8 : rb.x8 >>> 63 = BitVec.ofNat 64 sign.toNat)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx0 : rb.x0 = buf)
    (hbuf : F64Buf buf bs sign) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x044#64)
      (Format64Ctx onExit pl mm wm ∗ CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full bs)
      (f64ExitPost rb0 buf (if sign then ascii!"-0.0" else ascii!"0.0")) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  obtain ⟨hx25, hx26, hx27, hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hrb : ryuBufferBytes = 24 := rfl
  have he16 : Arm64.leBytes16 (BitVec.truncate 16 11824#64) = [48#8, 46#8] := by decide
  have he8 : BitVec.truncate 8 48#64 = 48#8 := rfl
  cases sign
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp [hrb] at hlen
    · simp [hrb] at hlen
    · simp [hrb] at hlen
    have hrest : rest.length = 21 := by simp [hrb] at hlen; omega
    sep_rw [ptsTo_split3 buf b0 b1 b2 rest hrest]
    unfold f64Frame; norm_regs
    rw [hx0, show rb.x20 = 0#64 from hx20, hsp]
    sym_steps to 0x070
    have hjoin : ptsTo buf .full (Arm64.leBytes16 (BitVec.truncate 16 11824#64)) ∗
        ptsTo (buf + 2#64) .full [BitVec.truncate 8 48#64] ∗ ptsTo (buf + 3#64) .full rest =
        ptsTo buf .full (48#8 :: 46#8 :: 48#8 :: rest) := by
      rw [he16, he8, ← ptsTo_split3 buf 48#8 46#8 48#8 rest hrest]
    sep_rw [hjoin]
    stack_frame join (rb0.sp - 64#64)
    sym_stack_free
    unfold f64ExitPost
    sym_ret!
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ (48#8 :: 46#8 :: 48#8 :: rest))
    exact pure_sepConj_intro_left
      ⟨by simpa using hlen, by rw [hx8]; decide, by rw [hx8]; decide, by rw [hx8]; rfl⟩
      (by sep_perm)
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp [hrb] at hlen
    · simp [hrb] at hlen
    · simp [hrb] at hlen
    · simp [hrb] at hlen
    have hrest : rest.length = 20 := by simp [hrb] at hlen; omega
    have hb0 : b0 = 45#8 := Option.some.inj (hsg rfl)
    subst hb0
    sep_rw [ptsTo_split4 buf 45#8 b1 b2 b3 rest hrest]
    unfold f64Frame; norm_regs
    rw [hx0, show rb.x20 = 1#64 from hx20, hsp]
    sym_steps to 0x070
    have hjoin : ptsTo buf .full [45#8] ∗
        ptsTo (buf + 1#64) .full (Arm64.leBytes16 (BitVec.truncate 16 11824#64)) ∗
        ptsTo (buf + 3#64) .full [BitVec.truncate 8 48#64] ∗ ptsTo (buf + 4#64) .full rest =
        ptsTo buf .full (45#8 :: 48#8 :: 46#8 :: 48#8 :: rest) := by
      rw [he16, he8, ← ptsTo_split4 buf 45#8 48#8 46#8 48#8 rest hrest]
    sep_rw [hjoin]
    stack_frame join (rb0.sp - 64#64)
    sym_stack_free
    unfold f64ExitPost
    sym_ret!
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ (45#8 :: 48#8 :: 46#8 :: 48#8 :: rest))
    exact pure_sepConj_intro_left
      ⟨by simpa using hlen, by rw [hx8]; decide, by rw [hx8]; decide, by rw [hx8]; rfl⟩
      (by sep_perm)

/-! ## Step 2 dispatch (`+0x074..+0x09c`) & `+0x040` zero/nonzero check -/

private theorem f64_disp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
    (hcom : Format64Step4CommonOk onExit pl mm wm)
    (hgen : Format64Step4GeneralOk onExit pl mm wm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (mant exp : Nat)
    (hal : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx0 : rb.x0 = buf)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = BitVec.ofNat 64 exp)
    (hx11 : rb.x11 = BitVec.ofNat 64 mant)
    (hbuf : F64Buf buf bs sign)
    (hm : mant < 2 ^ 52) (he : exp < 2047) (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x074#64)
      (Format64Ctx onExit pl mm wm ∗ CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (d2d mant exp).1 (d2d mant exp).2)) := by
  have hsane : (d2dStep3 mant exp).Sane := d2dStep3_sane mant exp hm he hnz
  obtain ⟨_, hb1, hb2, hb3⟩ := d2d_bounds mant exp hm he hnz
  have hres : F64ResultOk (d2dStep3 mant exp) (d2dM2 mant exp % 2 == 0) := ⟨hb1, hb2, hb3⟩
  have h1077 : BitVec.truncate 32 1077#64 = 1077#32 := rfl
  have htz : ∀ v : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := fun v => by
    apply BitVec.eq_of_toNat_eq; simp
  have hs : d2dMmShift mant exp ≤ 1 := by unfold d2dMmShift; split <;> omega
  norm_regs
  sym_steps! to 0x09c
  sym_branch hneg
  · -- Taken (`+0x1d8`): `e2 < 0` → `f64s3_neg`
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbN keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
      x0, x20, x8, x12, x13, x10]
      as [hspN, hx25N, hx26N, hx27N, hx28N, hv8N, hv9N, hv10N, hv11N, hv12N, hv13N, hv14N, hv15N,
          hx0N, hx20N, hx8N, hx12N, hx13N, hx10N]
    have hhiN : F64Hi rb0 rbN :=
      f64Hi_upd hhi hx25N hx26N hx27N hx28N hv8N hv9N hv10N hv11N hv12N hv13N hv14N hv15N
    by_cases he0 : exp = 0
    · subst he0
      have hmnz : mant ≠ 0 := by omega
      have hd3 : d2dStep3 mant 0 = d2dStep3Neg 1076 mant 1 (mant % 2 == 0) := by
        simp [d2dStep3, d2dM2, d2dMmShift, hmnz]
      have hm2 : d2dM2 mant 0 = mant := by simp [d2dM2]
      have hgoal : d2d mant 0 = d2dStep4 (d2dStep3Neg 1076 mant 1 (mant % 2 == 0)) (mant % 2 == 0) := by
        unfold d2d; rw [hd3, hm2]
      rw [hgoal]; rw [hd3] at hsane; rw [hd3, hm2] at hres
      refine Reaches.mono_pre (by sep_perm)
        (f64s3_neg hcom hgen rb0 rbN buf bs sign (mant % 2 == 0) 1076 mant 1 hal
          (hspN.trans hsp) hhiN (hx0N.trans hx0) (hx20N.trans hx20) ?_ ?_ ?_ ?_ hbuf
          (by decide) (by decide) (by omega) (by omega) (by decide) rfl hsane hres)
      · rw [hx8N, hx9, hx11]; simp
      · rw [hx12N, hx9, hx11]; simp [f64_shl2]
      · rw [hx13N, hx11, hx9]
        have hne : (BitVec.ofNat 64 mant == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        simp [hne, cs_pstate_zero]
      · rw [hx10N, hx9]; decide
    · have hne := f64_trunc32_ne_zero exp he0 he
      have hexp_lt : exp < 1077 := by
        rw [hx9] at hneg
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hneg
        apply Classical.byContradiction; intro hge
        have hsub := f64_sub_pos exp (by omega) he
        have hbit := f64_bit31_pos (exp - 1077) (by omega)
        rw [truncate32_ofNat64, h1077, hsub, hbit] at hneg
        exact Bool.false_ne_true hneg
      have hm2 : d2dM2 mant exp = 2 ^ 52 + mant := by simp [d2dM2, he0]
      have hd3 : d2dStep3 mant exp = d2dStep3Neg (1077 - exp) (2 ^ 52 + mant)
          (d2dMmShift mant exp) ((2 ^ 52 + mant) % 2 == 0) := by
        simp only [d2dStep3, hm2, he0, ite_false, show ¬ 1077 ≤ exp by omega, ite_false]
      have hgoal : d2d mant exp = d2dStep4 (d2dStep3Neg (1077 - exp) (2 ^ 52 + mant)
          (d2dMmShift mant exp) ((2 ^ 52 + mant) % 2 == 0)) ((2 ^ 52 + mant) % 2 == 0) := by
        unfold d2d; rw [hd3, hm2]
      rw [hgoal]; rw [hd3] at hsane; rw [hd3, hm2] at hres
      refine Reaches.mono_pre (by sep_perm)
        (f64s3_neg hcom hgen rb0 rbN buf bs sign ((2 ^ 52 + mant) % 2 == 0) (1077 - exp)
          (2 ^ 52 + mant) (d2dMmShift mant exp) hal (hspN.trans hsp) hhiN
          (hx0N.trans hx0) (hx20N.trans hx20) ?_ ?_ ?_ ?_ hbuf
          (by omega) (by omega) (by omega) (by omega) hs rfl hsane hres)
      · rw [hx8N, hx9, hx11, hne]; simp [f64_or_hidden mant hm]
      · rw [hx12N, hx9, hx11, hne]; simp [f64_or_hidden mant hm, f64_shl2]
      · rw [hx13N, hx11, hx9]; exact f64_mmShift_bv mant exp hm he
      · rw [hx10N, hx9, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, truncate32_ofNat64, h1077, htz]
        exact f64_sub_neg exp (by omega) hexp_lt
  · -- Fallthrough (`+0x0a0`): `e2 ≥ 0` → `f64s3_pos`
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rbP keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
      x0, x20, x8, x12, x13, x10]
      as [hspP, hx25P, hx26P, hx27P, hx28P, hv8P, hv9P, hv10P, hv11P, hv12P, hv13P, hv14P, hv15P,
          hx0P, hx20P, hx8P, hx12P, hx13P, hx10P]
    have hhiP : F64Hi rb0 rbP :=
      f64Hi_upd hhi hx25P hx26P hx27P hx28P hv8P hv9P hv10P hv11P hv12P hv13P hv14P hv15P
    have hexp_ge : 1077 ≤ exp := by
      rw [hx9] at hneg
      by_cases he0 : exp = 0
      · subst he0; simp at hneg
      · have hne := f64_trunc32_ne_zero exp he0 he
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hneg
        refine Nat.le_of_not_lt fun hlt => ?_
        have hsub := f64_sub_neg exp (by omega) hlt
        have hbit := f64_bit31_neg (1077 - exp) (by omega) (by omega)
        rw [truncate32_ofNat64, h1077, hsub, hbit] at hneg
        exact Bool.false_ne_true hneg.symm
    have he0 : exp ≠ 0 := by omega
    have hne := f64_trunc32_ne_zero exp he0 he
    have hm2 : d2dM2 mant exp = 2 ^ 52 + mant := by simp [d2dM2, he0]
    have hd3 : d2dStep3 mant exp = d2dStep3Pos (exp - 1077) (2 ^ 52 + mant)
        (d2dMmShift mant exp) ((2 ^ 52 + mant) % 2 == 0) := by
      simp only [d2dStep3, hm2, he0, ite_false, hexp_ge, ite_true]
    have hgoal : d2d mant exp = d2dStep4 (d2dStep3Pos (exp - 1077) (2 ^ 52 + mant)
        (d2dMmShift mant exp) ((2 ^ 52 + mant) % 2 == 0)) ((2 ^ 52 + mant) % 2 == 0) := by
      unfold d2d; rw [hd3, hm2]
    rw [hgoal]; rw [hd3] at hsane; rw [hd3, hm2] at hres
    refine Reaches.mono_pre (by sep_perm)
      (f64s3_pos hcom hgen rb0 rbP buf bs sign ((2 ^ 52 + mant) % 2 == 0) (exp - 1077)
        (2 ^ 52 + mant) (d2dMmShift mant exp) hal (hspP.trans hsp) hhiP
        (hx0P.trans hx0) (hx20P.trans hx20) ?_ ?_ ?_ ?_ hbuf
        (by omega) (by omega) (by omega) hs rfl hsane hres)
    · rw [hx8P, hx9, hx11, hne]; simp [f64_or_hidden mant hm]
    · rw [hx12P, hx9, hx11, hne]; simp [f64_or_hidden mant hm, f64_shl2]
    · rw [hx13P, hx11, hx9]; exact f64_mmShift_bv mant exp hm he
    · rw [hx10P, hx9, hne]
      simp only [Bool.false_eq_true, ↓reduceIte, truncate32_ofNat64, h1077, htz]
      exact f64_sub_pos exp hexp_ge he

private theorem f64_at_040 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    {wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)}
    (hcom : Format64Step4CommonOk onExit pl mm wm)
    (hgen : Format64Step4GeneralOk onExit pl mm wm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (exp : Nat)
    (hal : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hsp_bound : 64 ≤ rb0.sp.toNat)
    (hhi : F64Hi rb0 rb)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 >>> 63 = BitVec.ofNat 64 sign.toNat)
    (hx20 : rb.x20 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = BitVec.ofNat 64 exp)
    (hx11 : rb.x11 = BitVec.ofNat 64 0)
    (hbuf : F64Buf buf bs sign) (he : exp < 2047) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x040#64)
      (Format64Ctx onExit pl mm wm ∗ CodeAtomLoaded format64Atom pl ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full bs)
      (f64ExitPost rb0 buf
        (if exp = 0 then (if sign then ascii!"-0.0" else ascii!"0.0")
         else ryuLayout64 sign (d2d 0 exp).1 (d2d 0 exp).2)) := by
  norm_regs
  sym_branch hexpbr
  · have henz : exp ≠ 0 := by
      rw [hx9] at hexpbr; intro h0; rw [h0] at hexpbr; simp at hexpbr
    simp only [henz, ↓reduceIte]
    exact Reaches.mono_pre (by sep_perm)
      (f64_disp hcom hgen rb0 rb buf bs sign 0 exp hal hsp hhi hx0 hx20 hx9 hx11 hbuf
        (by decide) he (Or.inr henz))
  · have he0 : exp = 0 := by
      rw [hx9, truncate32_ofNat64] at hexpbr
      have h := of_decide_eq_true
        (by simpa [bne] using hexpbr : (BitVec.ofNat 32 exp == 0#32) = true)
      have h2 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at h2; omega
    simp only [he0, ↓reduceIte]
    exact Reaches.mono_pre (by sep_perm)
      (f64_zero_ret (mm := mm) (wm := wm) rb0 rb buf bs sign hal hsp hsp_bound hhi
        hx8 hx20 hx0 hbuf)

/-! ## Top-level entry (`+0x000` → `ret`) -/

set_option atomsep.stepper.symWriteSlice true in
/-- Placement-generic `AbiCallOk` proof for `ryu::pretty::format64`, parameterized over the two
    Step-4 continuation contracts (`Format64Step4CommonOk` and `Format64Step4GeneralOk`). -/
theorem format64_atom_ok_of_step4 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hcom : Format64Step4CommonOk onExit pl mm wm)
    (hgen : Format64Step4GeneralOk onExit pl mm wm)
    (x : BitVec 64) (buf0 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr format64AtomId)
      (Format64Ctx onExit pl mm wm) (format64Spec x buf0) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hal
  dsimp only [format64Spec]
  sym_open_inv as ⟨hv0, hnan, hinf, hlen0, hbnd0⟩
  have hfe : x.toNat / 2 ^ 52 % 2 ^ 11 < 2047 := f64_fin_fields x hnan hinf
  have hml : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hsr : x >>> 63 = BitVec.ofNat 64 (decide (2 ^ 63 ≤ x.toNat)).toNat := f64_sign_shr x
  change Reaches onExit (pl.atomAddr format64AtomId) _ (f64ExitPost rb0 rb0.x0 (render64 x))
  rw [f64_render_eq x hnan hinf]
  sep_apply ctx_expose_code
  sym_stack_alloc 64
  stack_frame split (rb0.sp - 64#64) [16, 16, 16, 16]
  norm_regs
  sym_steps to 0x020
  have hfr_ent :
      StackBelow (rb0.sp - 64#64) 0 ∗
      ptsTo (rb0.sp - 64#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
      ptsTo (rb0.sp - 64#64 + 16#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
      ptsTo (rb0.sp - 64#64 + 32#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
      ptsTo (rb0.sp - 64#64 + 48#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ⊢
      f64Frame rb0 := by
    have hp (a v1 v2 : BitVec 64) :
        ptsTo a .full (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) =
        ptsTo a .full (Arm64.leBytes64 v1) ∗ ptsTo (a + 8#64) .full (Arm64.leBytes64 v2) :=
      ptsTo_append (by show 8 + 8 ≤ 2 ^ 64; decide)
    rw [hp, hp, hp, hp]
    rw [show rb0.sp - 64#64 + 8#64 = rb0.sp - 56#64 by bv_omega,
        show rb0.sp - 64#64 + 16#64 = rb0.sp - 48#64 by bv_omega,
        show rb0.sp - 48#64 + 8#64 = rb0.sp - 40#64 by bv_omega,
        show rb0.sp - 64#64 + 32#64 = rb0.sp - 32#64 by bv_omega,
        show rb0.sp - 32#64 + 8#64 = rb0.sp - 24#64 by bv_omega,
        show rb0.sp - 64#64 + 48#64 = rb0.sp - 16#64 by bv_omega,
        show rb0.sp - 16#64 + 8#64 = rb0.sp - 8#64 by bv_omega]
    unfold f64Frame; sep_perm
  sep_apply hfr_ent
  sym_branch hsgbr
  · -- Taken (`+0x030`): `sign = true`, writes `'-'` at `buf[0]`
    have hsg : decide (2 ^ 63 ≤ x.toNat) = true := by rw [hv0, f64_sign_bit] at hsgbr; exact hsgbr
    sym_steps to 0x03c
    have h45 : ptsTo rb0.x0 .full
          (writeSlice buf0 0 [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64))]) =
        ptsTo rb0.x0 .full (writeSlice buf0 0 [45#8]) := rfl
    sep_rw [h45]
    have hbuf1 : F64Buf rb0.x0 (writeSlice buf0 0 [45#8]) true := by
      refine ⟨by rw [writeSlice_length (by rw [hlen0]; decide), hlen0], hbnd0, ?_⟩
      intro _; cases buf0 with
      | nil => simp [ryuBufferBytes] at hlen0
      | cons _ _ => simp [writeSlice]
    sym_branch hmantbr
    · have hmnz : x.toNat % 2 ^ 52 ≠ 0 := by
        rw [hv0, f64_mant_bv] at hmantbr; intro h0; rw [h0] at hmantbr; simp at hmantbr
      simp only [show ¬ (x.toNat % 2 ^ 52 = 0 ∧ x.toNat / 2 ^ 52 % 2 ^ 11 = 0) by omega,
        ↓reduceIte, hsg]
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbD keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
        x0, x20, x9, x11]
        as [hspD, hx25D, hx26D, hx27D, hx28D, hv8D, hv9D, hv10D, hv11D, hv12D, hv13D, hv14D, hv15D,
            hx0D, hx20D, hx9D, hx11D]
      exact Reaches.mono_pre (by sep_perm)
        (f64_disp hcom hgen rb0 rbD rb0.x0 (writeSlice buf0 0 [45#8]) true
          (x.toNat % 2 ^ 52) (x.toNat / 2 ^ 52 % 2 ^ 11) hal hspD
          ⟨hx25D, hx26D, hx27D, hx28D, by rw [hv8D], by rw [hv9D], by rw [hv10D], by rw [hv11D],
           by rw [hv12D], by rw [hv13D], by rw [hv14D], by rw [hv15D]⟩
          hx0D (by rw [hx20D]; decide) (by rw [hx9D, hv0, f64_exp_bv])
          (by rw [hx11D, hv0, f64_mant_bv]) hbuf1 hml hfe (Or.inl hmnz))
    · have hm0 : x.toNat % 2 ^ 52 = 0 := by
        rw [hv0, f64_mant_bv] at hmantbr
        have h := of_decide_eq_true
          (by simpa [bne] using hmantbr : (BitVec.ofNat 64 (x.toNat % 2 ^ 52) == 0#64) = true)
        have h2 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h2; omega
      simp only [hm0, true_and, hsg]
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbZ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
        x0, x8, x20, x9, x11]
        as [hspZ, hx25Z, hx26Z, hx27Z, hx28Z, hv8Z, hv9Z, hv10Z, hv11Z, hv12Z, hv13Z, hv14Z, hv15Z,
            hx0Z, hx8Z, hx20Z, hx9Z, hx11Z]
      exact Reaches.mono_pre (by sep_perm)
        (f64_at_040 hcom hgen rb0 rbZ rb0.x0 (writeSlice buf0 0 [45#8]) true
          (x.toNat / 2 ^ 52 % 2 ^ 11) hal hspZ hsp_bound
          ⟨hx25Z, hx26Z, hx27Z, hx28Z, by rw [hv8Z], by rw [hv9Z], by rw [hv10Z], by rw [hv11Z],
           by rw [hv12Z], by rw [hv13Z], by rw [hv14Z], by rw [hv15Z]⟩
          hx0Z (by rw [hx8Z, hv0, hsr, hsg]) (by rw [hx20Z]; decide)
          (by rw [hx9Z, hv0, f64_exp_bv]) (by rw [hx11Z, hv0, f64_mant_bv, hm0]) hbuf1 hfe)
  · -- Fallthrough (`+0x024`): `sign = false`
    have hsg : decide (2 ^ 63 ≤ x.toNat) = false := by rw [hv0, f64_sign_bit] at hsgbr; exact hsgbr
    have hbuf0 : F64Buf rb0.x0 buf0 false := ⟨hlen0, hbnd0, fun h => absurd h (by decide)⟩
    sym_steps to 0x028
    sym_branch hmantbr
    · have hm0 : x.toNat % 2 ^ 52 = 0 := by
        rw [hv0, f64_mant_bv] at hmantbr
        have h2 := congrArg BitVec.toNat (beq_iff_eq.mp hmantbr)
        simp only [BitVec.toNat_ofNat] at h2; omega
      simp only [hm0, true_and, hsg]
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbZ keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
        x0, x8, x20, x9, x11]
        as [hspZ, hx25Z, hx26Z, hx27Z, hx28Z, hv8Z, hv9Z, hv10Z, hv11Z, hv12Z, hv13Z, hv14Z, hv15Z,
            hx0Z, hx8Z, hx20Z, hx9Z, hx11Z]
      exact Reaches.mono_pre (by sep_perm)
        (f64_at_040 hcom hgen rb0 rbZ rb0.x0 buf0 false
          (x.toNat / 2 ^ 52 % 2 ^ 11) hal hspZ hsp_bound
          ⟨hx25Z, hx26Z, hx27Z, hx28Z, by rw [hv8Z], by rw [hv9Z], by rw [hv10Z], by rw [hv11Z],
           by rw [hv12Z], by rw [hv13Z], by rw [hv14Z], by rw [hv15Z]⟩
          hx0Z (by rw [hx8Z, hv0, hsr, hsg]) (by rw [hx20Z]; decide)
          (by rw [hx9Z, hv0, f64_exp_bv]) (by rw [hx11Z, hv0, f64_mant_bv, hm0]) hbuf0 hfe)
    · have hmnz : x.toNat % 2 ^ 52 ≠ 0 := by
        rw [hv0, f64_mant_bv] at hmantbr; intro h0; rw [h0] at hmantbr; simp at hmantbr
      simp only [show ¬ (x.toNat % 2 ^ 52 = 0 ∧ x.toNat / 2 ^ 52 % 2 ^ 11 = 0) by omega,
        ↓reduceIte, hsg]
      sym_steps to 0x074
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rbD keeping [sp, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15,
        x0, x20, x9, x11]
        as [hspD, hx25D, hx26D, hx27D, hx28D, hv8D, hv9D, hv10D, hv11D, hv12D, hv13D, hv14D, hv15D,
            hx0D, hx20D, hx9D, hx11D]
      exact Reaches.mono_pre (by sep_perm)
        (f64_disp hcom hgen rb0 rbD rb0.x0 buf0 false
          (x.toNat % 2 ^ 52) (x.toNat / 2 ^ 52 % 2 ^ 11) hal hspD
          ⟨hx25D, hx26D, hx27D, hx28D, by rw [hv8D], by rw [hv9D], by rw [hv10D], by rw [hv11D],
           by rw [hv12D], by rw [hv13D], by rw [hv14D], by rw [hv15D]⟩
          hx0D (by rw [hx20D]; decide) (by rw [hx9D, hv0, f64_exp_bv])
          (by rw [hx11D, hv0, f64_mant_bv]) hbuf0 hml hfe (Or.inl hmnz))

end CaseStudies.Ryu.Proofs.V2

end
