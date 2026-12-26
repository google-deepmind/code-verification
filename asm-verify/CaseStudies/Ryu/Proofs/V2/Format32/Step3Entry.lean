/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format32.Join
import CaseStudies.Ryu.Proofs.V2.Format32.Step3Loops
import CaseStudies.Ryu.Proofs.V2.Format32.Step3Pos
import CaseStudies.Ryu.Proofs.V2.Format32.Step3Neg
import CaseStudies.Ryu.Proofs.Shared.Format32.PrettyLemmas
import CaseStudies.Ryu.Proofs.Math.F2DEquiv
import CaseStudies.Ryu.Proofs.Math.Render32Length

/-!
# `ryu::pretty::format32` Entry, `±0.0` Fast Path, & Step 2–3 Dispatch (`CaseStudies.Ryu.Proofs.Format32.Step3Entry`)

- **Role:** `Role::Proof` (untrusted).
- **Coverage:** Prologue (`+0x000..+0x010`), sign bit & `±0.0` fast path (`+0x010..+0x028`,
  `+0x120..+0x15c`), Step 2 (`+0x02c..+0x064`), dispatch to `Step3Pos` (`+0x068`) / `Step3Neg`
  (`+0x160`), and composition with `F2DEquiv` + `Render32Length` to conclude `AbiCallOk` for
  `format32Atom` parameterized over `Format32Step4CommonOk` and `Format32Step4GeneralOk`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Pure Bit-Field, Step 2, & `render32` Bridge Lemmas -/

private theorem f32e_render_zero (x : BitVec 32)
    (hnan : fpFormat32.isNaNRaw x.toNat = false)
    (hinf : fpFormat32.isInfRaw x.toNat = false)
    (hz : fpFormat32.isZeroRaw x.toNat = true) :
    render32 x = Format32Pretty.signBytes (fpFormat32.unpackRaw x.toNat).1 ++ ascii!"0.0" := by
  unfold render32 renderFloat
  generalize hu : ryuFormat32.fp.unpackRaw x.toNat = u
  obtain ⟨sign, _, _⟩ := u
  have hu' : fpFormat32.unpackRaw x.toNat = (sign, _, _) := hu
  rw [hu']
  have hnan' : ryuFormat32.fp.isNaNRaw x.toNat = false := hnan
  have hinf' : ryuFormat32.fp.isInfRaw x.toNat = false := hinf
  have hz' : ryuFormat32.fp.isZeroRaw x.toNat = true := hz
  simp only [hnan', hinf', hz', Bool.false_eq_true, ↓reduceIte]
  cases sign <;> rfl

private theorem f32e_render_nz (x : BitVec 32)
    (hnan : fpFormat32.isNaNRaw x.toNat = false)
    (hinf : fpFormat32.isInfRaw x.toNat = false)
    (hz : fpFormat32.isZeroRaw x.toNat = false) :
    render32 x = ryuLayout32 (fpFormat32.unpackRaw x.toNat).1 (f2d32 x).1 (f2d32 x).2 := by
  have hd := f2d_eq_chooseDecimal32 x (by simp [hnan]) (by simp [hinf]) (by simp [hz])
  unfold render32 renderFloat
  generalize hu : ryuFormat32.fp.unpackRaw x.toNat = u
  obtain ⟨sign, _, _⟩ := u
  have hu' : fpFormat32.unpackRaw x.toNat = (sign, _, _) := hu
  rw [hu', hd]
  have hnan' : ryuFormat32.fp.isNaNRaw x.toNat = false := hnan
  have hinf' : ryuFormat32.fp.isInfRaw x.toNat = false := hinf
  have hz' : ryuFormat32.fp.isZeroRaw x.toNat = false := hz
  simp only [hnan', hinf', hz', Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem f32e_fields (x : BitVec 32)
    (hnan : fpFormat32.isNaNRaw x.toNat = false)
    (hinf : fpFormat32.isInfRaw x.toNat = false) :
    x.toNat / 2 ^ 23 % 2 ^ 8 < 255 ∧
      (fpFormat32.isZeroRaw x.toNat = true ↔
        (x.toNat % 2 ^ 23 = 0 ∧ x.toNat / 2 ^ 23 % 2 ^ 8 = 0)) := by
  have h := F2DFields.unpack32_snd x
  have hmax : fpFormat32.maxExp = 255 := by decide
  have hlt : x.toNat / 2 ^ 23 % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
  unfold FpFormat.isNaNRaw at hnan
  unfold FpFormat.isInfRaw at hinf
  unfold FpFormat.isZeroRaw
  rcases hu : fpFormat32.unpackRaw x.toNat with ⟨s, ex, fr⟩
  rw [hu] at h hnan hinf
  simp only [Prod.mk.injEq] at h
  obtain ⟨hex, hfr⟩ := h
  subst hex hfr
  rw [hmax] at hnan hinf
  generalize x.toNat / 2 ^ 23 % 2 ^ 8 = E at *
  generalize x.toNat % 2 ^ 23 = Fr at *
  by_cases hE : E = 255 <;> by_cases hF : Fr = 0 <;> by_cases h0 : E = 0 <;>
    simp_all <;> omega

private theorem f32e_bit31 (v : Nat) :
    (BitVec.ofNat 64 v).getLsbD 31 = decide (v / 2 ^ 31 % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]; simp

private theorem f32e_bit31_32 (v : Nat) :
    (BitVec.ofNat 32 v).getLsbD 31 = decide (v / 2 ^ 31 % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]; simp

private theorem f32e_ze (x : BitVec 32) : BitVec.zeroExtend 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem f32e_sign (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).getLsbD 31 = (fpFormat32.unpackRaw x.toNat).1 := by
  rw [f32e_ze, f32e_bit31]
  show _ = ((x.toNat >>> 31) &&& 1 != 0)
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have : x.toNat / 2 ^ 31 % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : x.toNat / 2 ^ 31 % 2 = 1 <;> simp [h] <;> omega

private theorem f32e_sign32 (x : BitVec 32) :
    x.getLsbD 31 = (fpFormat32.unpackRaw x.toNat).1 := by
  rw [← f32e_sign]
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, show (31 : Nat) < 64 by decide,
    decide_true, Bool.true_and]

private theorem f32e_x9 (x : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 x >>> 23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1))) =
      BitVec.ofNat 64 (x.toNat / 2 ^ 23 % 2 ^ 8) := by
  rw [show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 from rfl, f32e_ze]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hx1 : x.toNat % 2 ^ 64 = x.toNat := by omega
  rw [hx1, show (255 : Nat) % 2 ^ 64 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem f32e_x11 (x : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 x &&& 36028792732385279#64)) =
      BitVec.ofNat 64 (x.toNat % 2 ^ 23) := by
  have hmask : BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 36028792732385279#64) =
      x &&& 8388607#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      hi, decide_true, Bool.true_and, show i < 64 by omega]
    have hm : (36028792732385279#64).getLsbD i = (8388607#32).getLsbD i := by
      revert i hi; decide +kernel
    rw [hm]
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, show (8388607 : Nat) % 2 ^ 32 = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem f32e_ze_ofNat32 (v : Nat) (hv : v < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem f32e_lsr31 (x : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x)) >>> 31)) =
      BitVec.ofNat 64 (fpFormat32.unpackRaw x.toNat).1.toNat := by
  rw [← f32e_sign, f32e_ze x, f32e_bit31]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have h2 : x.toNat / 2 ^ 31 < 2 := by omega
  by_cases h : x.toNat / 2 ^ 31 % 2 = 1
  · simp only [h, decide_true, Bool.toNat_true, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · simp only [h, decide_false, Bool.toNat_false, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega

private theorem f32e_orz (mant exp : Nat) (hm : mant < 2 ^ 23) (he : exp < 255) :
    (BitVec.truncate 32 (BitVec.ofNat 64 exp ||| BitVec.ofNat 64 mant) == 0#32) =
      decide (mant = 0 ∧ exp = 0) := by
  have key : (BitVec.truncate 32 (BitVec.ofNat 64 exp ||| BitVec.ofNat 64 mant)).toNat =
      exp ||| mant := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_ofNat]
    have h1 : exp % 2 ^ 64 = exp := by omega
    have h2 : mant % 2 ^ 64 = mant := by omega
    rw [h1, h2]
    have : exp ||| mant < 2 ^ 32 := Nat.or_lt_two_pow (by omega) (by omega)
    omega
  by_cases h : mant = 0 ∧ exp = 0
  · obtain ⟨rfl, rfl⟩ := h; decide
  · have hne : exp ||| mant ≠ 0 := by
      intro h0; rw [Nat.or_eq_zero_iff] at h0; exact h ⟨h0.2, h0.1⟩
    simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h0; apply hne; rw [← key, h0]; rfl

private theorem f32e_ofNat32_eq0 (v : Nat) (hv : v < 2 ^ 32) :
    (BitVec.ofNat 32 v == 0#32) = decide (v = 0) := by
  by_cases h : v = 0
  · subst h; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h0; have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this; omega

private theorem f32e_step2_m2_32 (mant exp : Nat) (hm : mant < 2 ^ 23) (he : exp < 255) :
    BitVec.truncate 32
      (if (BitVec.truncate 32 (BitVec.ofNat 64 exp) == BitVec.truncate 32 0#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mant))
      else
        BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mant)) |||
            36028797027352576#64))) =
      BitVec.ofNat 32 (f2dM2 mant exp) := by
  unfold f2dM2
  rw [f32_tr_ofNat exp, f32_tr_ofNat mant, show BitVec.truncate 32 0#64 = 0#32 from rfl,
    f32e_ofNat32_eq0 exp (by omega)]
  by_cases h : exp = 0
  · subst h
    simp only [decide_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hor : BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.ofNat 32 mant) ||| 36028797027352576#64) =
        BitVec.ofNat 32 (2 ^ 23 + mant) := by
      have hmask : BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.ofNat 32 mant) ||| 36028797027352576#64) =
          BitVec.ofNat 32 mant ||| 8388608#32 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
          hi, decide_true, Bool.true_and, show i < 64 by omega]
        have hm' : (36028797027352576#64).getLsbD i = (8388608#32).getLsbD i := by
          revert i hi; decide +kernel
        rw [hm']
      rw [hmask]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : mant < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 2 ^ 23 + mant < 2 ^ 32),
        show 8388608 % 2 ^ 32 = 2 ^ 23 from rfl, Nat.or_two_pow_eq_add_of_lt hm]
      omega
    rw [hor]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem f32e_cs_sub2 (exp : Nat) (he : exp < 255) :
    ConditionHolds CondCode.CS (subPState (BitVec.ofNat 32 exp) 2#32) = decide (2 ≤ exp) := by
  revert exp he; decide +kernel

private theorem f32e_step2_mmShift (mant exp : Nat) (hm : mant < 2 ^ 23) (he : exp < 255) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (if ConditionHolds CondCode.CS
          (if (BitVec.truncate 32 (BitVec.ofNat 64 mant) == BitVec.truncate 32 0#64) = true then
            subPState (BitVec.truncate 32 (BitVec.ofNat 64 exp)) (BitVec.truncate 32 2#64)
          else PState.ofBits4 0#4) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
      BitVec.ofNat 64 (f2dMmShift mant exp) := by
  unfold f2dMmShift
  rw [f32_tr_ofNat mant, f32_tr_ofNat exp, show BitVec.truncate 32 0#64 = 0#32 from rfl,
    show BitVec.truncate 32 2#64 = 2#32 from rfl, f32e_ofNat32_eq0 mant (by omega)]
  by_cases hm0 : mant = 0
  · subst hm0
    simp only [decide_true, ↓reduceIte, f32e_cs_sub2 exp he]
    by_cases h2 : 2 ≤ exp
    · have hle : ¬(exp ≤ 1) := by omega
      simp only [h2, hle, decide_true, ↓reduceIte]; decide
    · have hle : exp ≤ 1 := by omega
      simp only [h2, hle, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · have hcs0 : ConditionHolds CondCode.CS (PState.ofBits4 0#4) = false := by decide
    simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, hcs0, ne_eq,
      not_false_eq_true, true_or]
    decide

private theorem f32e_step2_x18_tr (exp : Nat) (he : exp < 255) :
    BitVec.truncate 32
      (if (BitVec.truncate 32 (BitVec.ofNat 64 exp) == BitVec.truncate 32 0#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551465#64)
      else
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 exp) -
          BitVec.truncate 32 152#64)) =
      BitVec.ofNat 32 (((if exp = 0 then 1 else exp) + 2 ^ 32 - 152) % 2 ^ 32) := by
  rw [f32_tr_ofNat exp, show BitVec.truncate 32 0#64 = 0#32 from rfl,
    show BitVec.truncate 32 152#64 = 152#32 from rfl, f32e_ofNat32_eq0 exp (by omega)]
  by_cases h : exp = 0
  · subst h; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega

private theorem f32e_x15 (m2 : Nat) (hm : m2 < 2 ^ 24) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 m2) <<< 2)) =
      BitVec.ofNat 64 (4 * m2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem f32e_x16 (m2 : Nat) (hm : m2 < 2 ^ 24) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) &&&
          ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) <<< 2) |||
        (BitVec.zeroExtend 64 (BitVec.ofNat 32 m2) &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1)) <<< 2)) =
      BitVec.ofNat 64 (4 * m2 + 2) := by
  have h2 : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) &&&
      ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) <<< 2) = 2#64 := by decide
  have hm24 : BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) = 16777215#64 := by decide
  have hand : BitVec.zeroExtend 64 (BitVec.ofNat 32 m2) &&& 16777215#64 = BitVec.ofNat 64 m2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 64),
      show (16777215 : Nat) % 2 ^ 64 = 2 ^ 24 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h2, hm24, hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_or,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 64), show 2 % 2 ^ 64 = 2 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : m2 * 2 ^ 2 < 2 ^ 64),
    show m2 * 2 ^ 2 = m2 <<< 2 by rw [Nat.shiftLeft_eq], Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 2 < 2 ^ 2), Nat.shiftLeft_eq]
  omega

private theorem f32e_x17 (m2 mm : Nat) (hm1 : 1 ≤ m2) (hm : m2 < 2 ^ 24) (hmm : mm ≤ 1) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| ~~~BitVec.ofNat 64 mm) +
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 m2) <<< 2)) =
      BitVec.ofNat 64 (4 * m2 - 1 - mm) := by
  have hc : mm = 0 ∨ mm = 1 := by omega
  rcases hc with rfl | rfl <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq] <;>
    omega

/-! ## 2. The `±0.0` Fast Path (`+0x134..+0x15c`) -/

set_option atomsep.stepper.symWriteSlice true in
/-- `±0.0` fast path (`+0x134` → `ret`): writes `"0.0"` at `buf + sign.toNat` and returns
    `sign.toNat + 3`. -/
private theorem f32e_zero_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (hsp16 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat)
    (hB : F32S3Base rb0 rb buf sign) (hbuf : F32Buf buf bs sign)
    (h10 : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x10) >>> 31)) =
      BitVec.ofNat 64 sign.toNat) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x134#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf (Format32Pretty.signBytes sign ++ ascii!"0.0")) := by
  rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  obtain ⟨hlen, hbd, hsign⟩ := hbuf
  have hlen24 : bs.length = 24 := hlen
  have hbd24 : buf.toNat + 24 ≤ 2 ^ 64 := hbd
  cases sign
  · -- `+0.0`: writes `"0.0"` at `buf + 0` (`strb '0', [buf+2]; strh 0x2e30, [buf]`), returns `3`
    simp only [Bool.false_eq_true, ↓reduceIte] at h8
    sym_steps to 0x140
    rw [h0, h8, BitVec.add_zero]
    sym_steps to 0x14c
    have hlen24' : (AtomSep.Pure.writeSlice bs 2
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64))]).length = 24 := by
      rw [AtomSep.Pure.writeSlice_length (by simp [hlen24])]; exact hlen24
    sym_steps to 0x150
    rw [hsp]
    unfold f32Frame
    sym_steps to 0x15c
    stack_frame join (rb0.sp - 48#64)
    sym_stack_free
    unfold f32ExitPost
    sym_ret
    let buf1 := AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice bs 2
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64))]) 0
      (Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 11824#64))))
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ (sepExists_intro _ buf1)
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    have hret : (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x10) >>> 31) +
          BitVec.truncate 32 3#64)).toNat = 3 := by
      have h10' : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x10) >>> 31) =
          0#32 := by
        have := congrArg (BitVec.truncate 32) h10
        simpa [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth] using this
      rw [h10']; decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [AtomSep.Pure.writeSlice_length (by rw [hlen24']; show 0 + 2 ≤ 24; decide), hlen24']
    · rw [hret]; rfl
    · rw [hret]; decide
    · rw [hret]
      dsimp only [buf1]
      have hb1 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64)) = 48#8 := by
        decide
      have hb2 : Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 11824#64))) = [48#8, 46#8] := by decide
      rw [hb1, hb2]
      cases bs with
      | nil => simp at hlen24
      | cons a bs1 => cases bs1 with
        | nil => simp at hlen24
        | cons b bs2 => cases bs2 with
          | nil => simp at hlen24
          | cons c bs3 => rfl
  · -- `-0.0`: `bs[0] = '-'`, writes `"0.0"` at `buf + 1`, returns `4`
    simp only [↓reduceIte] at h8
    sym_steps to 0x140
    rw [h0, h8]
    sym_steps to 0x14c
    have hlen24' : (AtomSep.Pure.writeSlice bs 3
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64))]).length = 24 := by
      rw [AtomSep.Pure.writeSlice_length (by simp [hlen24])]; exact hlen24
    sym_steps to 0x150
    rw [hsp]
    unfold f32Frame
    sym_steps to 0x15c
    stack_frame join (rb0.sp - 48#64)
    sym_stack_free
    unfold f32ExitPost
    sym_ret
    let buf1 := AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice bs 3
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64))]) 1
      (Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 11824#64))))
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ (sepExists_intro _ buf1)
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    have hret : (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x10) >>> 31) +
          BitVec.truncate 32 3#64)).toNat = 4 := by
      have h10' : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x10) >>> 31) =
          1#32 := by
        have := congrArg (BitVec.truncate 32) h10
        simpa [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth] using this
      rw [h10']; decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [AtomSep.Pure.writeSlice_length (by rw [hlen24']; show 1 + 2 ≤ 24; decide), hlen24']
    · rw [hret]; rfl
    · rw [hret]; decide
    · rw [hret]
      dsimp only [buf1]
      have hb0 := hsign rfl
      have hb1 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64)) = 48#8 := by
        decide
      have hb2 : Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 11824#64))) = [48#8, 46#8] := by decide
      rw [hb1, hb2]
      cases bs with
      | nil => simp at hlen24
      | cons a bs1 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb0
        subst hb0
        cases bs1 with
        | nil => simp at hlen24
        | cons b bs2 => cases bs2 with
          | nil => simp at hlen24
          | cons c bs3 => cases bs3 with
            | nil => simp at hlen24
            | cons d bs4 => rfl

/-! ## 3. Step 2 (`+0x02c..+0x064`) & Dispatch to Pos / Neg -/

private theorem f32e_step2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (mant exp : Nat) (post : BitVec 64 → SepProp)
    (hB : F32S3Base rb0 rb buf sign)
    (h9 : rb.x9 = BitVec.ofNat 64 exp)
    (h11 : rb.x11 = BitVec.ofNat 64 mant)
    (hm : mant < 2 ^ 23) (he : exp < 255) (hnz : mant ≠ 0 ∨ exp ≠ 0)
    (hJ : F32J1 onExit pl mm rb0 buf bs sign (f2dStep3 mant exp) (f2dM2 mant exp % 2 == 0) post) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x02c#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs) post := by
  have hM1 : 1 ≤ f2dM2 mant exp := by unfold f2dM2; split <;> omega
  have hM2 : f2dM2 mant exp < 2 ^ 24 := by unfold f2dM2; split <;> omega
  have hms : f2dMmShift mant exp ≤ 1 := by unfold f2dMmShift; split <;> omega
  have hex1 : 1 ≤ (if exp = 0 then 1 else exp) := by split <;> omega
  have hex2 : (if exp = 0 then 1 else exp) < 255 := by split <;> omega
  have hst : f2dStep3 mant exp =
      if 152 ≤ (if exp = 0 then 1 else exp) then
        f2dStep3Pos ((if exp = 0 then 1 else exp) - 152) (f2dM2 mant exp) (f2dMmShift mant exp)
          (f2dM2 mant exp % 2 == 0)
      else
        f2dStep3Neg (152 - (if exp = 0 then 1 else exp)) (f2dM2 mant exp) (f2dMmShift mant exp)
          (f2dM2 mant exp % 2 == 0) := rfl
  rcases hB with ⟨hsp, h0, h8, h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  norm_regs
  sym_steps! to 0x064
  sym_branch hbrSign
  · -- `e2 < 0` (`tbnz w18, #31` taken → `0x160` `f32_step3_neg`)
    rw [h9, f32e_step2_x18_tr exp he, f32e_bit31_32] at hbrSign
    have hlt : ¬(152 ≤ (if exp = 0 then 1 else exp)) := by
      have := of_decide_eq_true hbrSign; omega
    have hmod : ((if exp = 0 then 1 else exp) + 2 ^ 32 - 152) % 2 ^ 32 =
        2 ^ 32 - (152 - (if exp = 0 then 1 else exp)) := by omega
    rw [hst] at hJ
    simp only [hlt, ↓reduceIte] at hJ
    sym_generalize_regs rb1 keeping [sp, x0, x8, x10, x14, x15, x16, x17, x18,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g8, g10, g14, g15, g16, g17, g18,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    exact f32_step3_neg rb0 rb1 buf bs sign (152 - (if exp = 0 then 1 else exp))
      (f2dM2 mant exp) (f2dMmShift mant exp) post
      ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
      (by rw [g18, h9, f32e_step2_x18_tr exp he, hmod, f32e_ze_ofNat32 _ (by omega)])
      (by rw [g10, h9, h11, f32e_step2_m2_32 mant exp hm he, f32e_ze_ofNat32 _ (by omega)])
      (by rw [g15, h9, h11, f32e_step2_m2_32 mant exp hm he, f32e_x15 _ hM2])
      (by rw [g16, h9, h11, f32e_step2_m2_32 mant exp hm he, f32e_x16 _ hM2])
      (by rw [g17, h9, h11, f32e_step2_m2_32 mant exp hm he, f32e_step2_mmShift mant exp hm he,
            f32e_x17 _ _ hM1 hM2 hms])
      (by rw [g14, h9, h11, f32e_step2_mmShift mant exp hm he])
      ⟨by omega, by omega⟩ hM1 hM2 hms hJ
  · -- `e2 ≥ 0` (`tbnz w18, #31` not taken → `0x068` `f32_pos_block`)
    rw [h9, f32e_step2_x18_tr exp he, f32e_bit31_32] at hbrSign
    have hge : 152 ≤ (if exp = 0 then 1 else exp) := by
      have := of_decide_eq_false hbrSign; omega
    have hmod : ((if exp = 0 then 1 else exp) + 2 ^ 32 - 152) % 2 ^ 32 =
        (if exp = 0 then 1 else exp) - 152 := by omega
    rw [hst] at hJ
    simp only [hge, ↓reduceIte] at hJ
    sym_generalize_regs rb1 keeping [sp, x0, x8, x10, x15, x16, x17, x18,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      as [gsp, g0, g8, g10, g15, g16, g17, g18,
        g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
    exact f32_pos_block rb0 rb1 buf bs sign ((if exp = 0 then 1 else exp) - 152)
      (f2dM2 mant exp) (f2dMmShift mant exp) post
      ⟨by rw [gsp, hsp], by rw [g0, h0], by rw [g8, h8],
        by rw [g22, h22], by rw [g23, h23], by rw [g24, h24], by rw [g25, h25],
        by rw [g26, h26], by rw [g27, h27], by rw [g28, h28],
        by rw [gv8, hv8], by rw [gv9, hv9], by rw [gv10, hv10], by rw [gv11, hv11],
        by rw [gv12, hv12], by rw [gv13, hv13], by rw [gv14, hv14], by rw [gv15, hv15]⟩
      hM1 hM2 hms (by omega)
      (by rw [g18, h9, f32e_step2_x18_tr exp he, hmod, f32e_ze_ofNat32 _ (by omega)])
      (by rw [g10, h9, h11, f32e_step2_m2_32 mant exp hm he, f32e_ze_ofNat32 _ (by omega)])
      (by rw [g15, h9, h11, f32e_step2_m2_32 mant exp hm he, f32e_x15 _ hM2])
      (by rw [g16, h9, h11, f32e_step2_m2_32 mant exp hm he, f32e_x16 _ hM2])
      (by rw [g17, h9, h11, f32e_step2_m2_32 mant exp hm he, f32e_step2_mmShift mant exp hm he,
            f32e_x17 _ _ hM1 hM2 hms])
      hJ

/-! ## 4. Non-Zero J1 Bridge & Main Exported Theorem (`format32_atom_ok_of_step4`) -/

private theorem f32e_nz_j1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hcom : Format32Step4CommonOk onExit pl mm)
    (hgen : Format32Step4GeneralOk onExit pl mm)
    (rb0 : MachineRegs) (x : BitVec 32) (bs : List (BitVec 8))
    (hsp : rb0.sp.toNat % 16 = 0)
    (hnan : fpFormat32.isNaNRaw x.toNat = false)
    (hinf : fpFormat32.isInfRaw x.toNat = false)
    (hnz0 : fpFormat32.isZeroRaw x.toNat = false)
    (hm : x.toNat % 2 ^ 23 < 2 ^ 23) (he : x.toNat / 2 ^ 23 % 2 ^ 8 < 255)
    (hnz : x.toNat % 2 ^ 23 ≠ 0 ∨ x.toNat / 2 ^ 23 % 2 ^ 8 ≠ 0)
    (hbuf : F32Buf rb0.x0 bs (fpFormat32.unpackRaw x.toNat).1) :
    F32J1 onExit pl mm rb0 rb0.x0 bs (fpFormat32.unpackRaw x.toNat).1
      (f2dStep3 (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8))
      (f2dM2 (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8) % 2 == 0)
      (f32ExitPost rb0 rb0.x0 (render32 x)) := by
  have hrend := f32e_render_nz x hnan hinf hnz0
  have hsane := f2dStep3_sane (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8) hm he hnz
  have ⟨hvr, hvp, hvm, hlrd⟩ :=
    f2dStep3_side (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8) hm he hnz
  have ⟨hb1, hb2, hb3, hb4⟩ := f2d_bounds (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8) hm he hnz
  have hlen16 : (ryuLayout32 (fpFormat32.unpackRaw x.toNat).1 (f2d32 x).1 (f2d32 x).2).length ≤
      ryuMaxF32Len := by
    rw [← hrend]; exact render32_length_le_16 x
  rw [hrend]
  exact f32_j1_of_step4 hcom hgen rb0 rb0.x0 bs (fpFormat32.unpackRaw x.toNat).1
    (f2dStep3 (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8))
    (f2dM2 (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8) % 2 == 0)
    hsp ⟨hsane, hvr, hvp, hvm, hlrd, hb1, hb2, hb3, hb4⟩ hlen16 hbuf

private theorem f32e_buf_neg (buf : BitVec 64) (buf0 : List (BitVec 8))
    (hlen : buf0.length = ryuBufferBytes) (hbd : buf.toNat + ryuBufferBytes ≤ 2 ^ 64) :
    F32Buf buf (AtomSep.Pure.writeSlice buf0 0
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64))])
      true := by
  have hb45 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64)) = 45#8 := by
    decide
  rw [hb45]
  refine ⟨by rw [AtomSep.Pure.writeSlice_length (by simp [hlen, ryuBufferBytes])]; exact hlen, hbd, ?_⟩
  intro _
  cases buf0 with
  | nil => simp [ryuBufferBytes] at hlen
  | cons a rest => rfl

set_option atomsep.stepper.symWriteSlice true in
/-- Full `AbiCallOk` for `ryu::pretty::format32` parameterized over Step 4 common and general
    continuations (`Format32Step4CommonOk` and `Format32Step4GeneralOk`). -/
theorem format32_atom_ok_of_step4 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hcom : Format32Step4CommonOk onExit pl mm)
    (hgen : Format32Step4GeneralOk onExit pl mm)
    (x : BitVec 32) (buf0 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr format32AtomId)
      (Format32Ctx onExit pl mm) (format32Spec x buf0) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [format32Spec]
  refine Reaches.mono_pre
    (P' := ⌜BitVec.truncate 32 rb0.simd.v0 = x ∧
      fpFormat32.isNaNRaw x.toNat = false ∧
      fpFormat32.isInfRaw x.toNat = false ∧
      buf0.length = ryuBufferBytes ∧ rb0.x0.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗
      (Format32Ctx onExit pl mm ∗ regsOwn rb0 ∗ StackBelow rb0.sp 48 ∗
        ptsTo rb0.x0 .full buf0))
    (by sep_perm) ?_
  apply Reaches.pure_left
  rintro ⟨hx, hnan, hinf, hlen, hbd⟩
  obtain ⟨he, hz⟩ := f32e_fields x hnan hinf
  have hm : x.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have hlen24 : buf0.length = 24 := hlen
  have hbd24 : rb0.x0.toNat + 24 ≤ 2 ^ 64 := hbd
  sym_stack_alloc 48
  stack_frame split (rb0.sp - 48#64) [16, 8, 8, 16]
  norm_regs
  sym_steps to 0x01c
  have hframe : StackBelow (rb0.sp - 48#64) 0 ∗
      ptsTo (rb0.sp - 48#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
      ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x21) ∗
      ptsToUninit (rb0.sp - 24#64) 8 ∗
      ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ⊢
      f32Frame rb0 := by
    unfold f32Frame
    have h1 := ptsTo_append (addr := rb0.sp - 48#64) (dq := .full)
      (bs1 := Arm64.leBytes64 rb0.x29) (bs2 := Arm64.leBytes64 rb0.x30)
      (by show 8 + 8 ≤ 2 ^ 64; decide)
    have h2 := ptsTo_append (addr := rb0.sp - 16#64) (dq := .full)
      (bs1 := Arm64.leBytes64 rb0.x20) (bs2 := Arm64.leBytes64 rb0.x19)
      (by show 8 + 8 ≤ 2 ^ 64; decide)
    rw [show rb0.sp - 48#64 + BitVec.ofNat 64 (Arm64.leBytes64 rb0.x29).length = rb0.sp - 40#64 by
      show rb0.sp - 48#64 + 8#64 = rb0.sp - 40#64; bv_omega] at h1
    rw [show rb0.sp - 16#64 + BitVec.ofNat 64 (Arm64.leBytes64 rb0.x20).length = rb0.sp - 8#64 by
      show rb0.sp - 16#64 + 8#64 = rb0.sp - 8#64; bv_omega] at h2
    rw [h1, h2]
    sep_perm
  sep_apply hframe
  sym_branch hsignBr
  · -- Negative sign (`tbnz w10, #31` taken → `0x120`): store `'-'`, set `x8 = 1`, check zero
    have hsg : (fpFormat32.unpackRaw x.toNat).1 = true := by
      rw [hx] at hsignBr
      rw [← f32e_sign32 x]
      exact hsignBr
    sym_steps to 0x130
    sym_branch hnzBr
    · -- Non-zero negative (`cbnz w12` taken → `0x02c` Step 2)
      have hnz : x.toNat % 2 ^ 23 ≠ 0 ∨ x.toNat / 2 ^ 23 % 2 ^ 8 ≠ 0 := by
        rw [hx, f32e_x9 x, f32e_x11 x, bne, f32e_orz _ _ hm he] at hnzBr
        simpa using hnzBr
      have hnz0 : fpFormat32.isZeroRaw x.toNat = false := by
        cases h0 : fpFormat32.isZeroRaw x.toNat
        · rfl
        · exfalso; have := hz.mp h0; omega
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g8, g9, g11,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      let bufNeg := AtomSep.Pure.writeSlice buf0 0
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64))]
      have hbuf' : F32Buf rb0.x0 bufNeg (fpFormat32.unpackRaw x.toNat).1 := by
        rw [hsg]; exact f32e_buf_neg rb0.x0 buf0 hlen hbd
      exact Reaches.mono_pre (by sep_perm)
        (f32e_step2 (mm := mm) rb0 rb1 rb0.x0 bufNeg (fpFormat32.unpackRaw x.toNat).1
          (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8)
          (f32ExitPost rb0 rb0.x0 (render32 x))
          ⟨gsp, g0, by rw [g8, hsg]; decide,
            g22, g23, g24, g25, g26, g27, g28,
            by rw [gv8], by rw [gv9], by rw [gv10], by rw [gv11],
            by rw [gv12], by rw [gv13], by rw [gv14], by rw [gv15]⟩
          (by rw [g9, hx, f32e_x9 x]) (by rw [g11, hx, f32e_x11 x]) hm he hnz
          (f32e_nz_j1 hcom hgen rb0 x bufNeg hsp hnan hinf hnz0 hm he hnz hbuf'))
    · -- `-0.0` (`cbnz w12` fallthrough → `0x134` fast path)
      have hz0 : fpFormat32.isZeroRaw x.toNat = true := by
        rw [hx, f32e_x9 x, f32e_x11 x, bne, f32e_orz _ _ hm he] at hnzBr
        exact hz.mpr (of_decide_eq_true (by simpa using hnzBr))
      have hrend := f32e_render_zero x hnan hinf hz0
      rw [hrend]
      sym_generalize_regs rb1 keeping [sp, x0, x8, x10,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g8, g10,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      let bufNeg := AtomSep.Pure.writeSlice buf0 0
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64))]
      have hbuf' : F32Buf rb0.x0 bufNeg (fpFormat32.unpackRaw x.toNat).1 := by
        rw [hsg]; exact f32e_buf_neg rb0.x0 buf0 hlen hbd
      exact Reaches.mono_pre (by sep_perm)
        (f32e_zero_tail (mm := mm) rb0 rb1 rb0.x0 bufNeg (fpFormat32.unpackRaw x.toNat).1 hsp hsp_bound
          ⟨gsp, g0, by rw [g8, hsg]; decide,
            g22, g23, g24, g25, g26, g27, g28,
            by rw [gv8], by rw [gv9], by rw [gv10], by rw [gv11],
            by rw [gv12], by rw [gv13], by rw [gv14], by rw [gv15]⟩
          hbuf' (by rw [g10, hx, f32e_lsr31 x]))
  · -- Non-negative sign (`tbnz w10, #31` fallthrough → `0x020`): `x8 = 0`, check zero
    have hsg : (fpFormat32.unpackRaw x.toNat).1 = false := by
      rw [hx] at hsignBr
      rw [← f32e_sign32 x]
      exact hsignBr
    sym_steps to 0x028
    sym_branch hzBr
    · -- `+0.0` (`cbz w12` taken → `0x134` fast path)
      have hz0 : fpFormat32.isZeroRaw x.toNat = true := by
        rw [hx, f32e_x9 x, f32e_x11 x, f32e_orz _ _ hm he] at hzBr
        exact hz.mpr (of_decide_eq_true (by simpa using hzBr))
      have hrend := f32e_render_zero x hnan hinf hz0
      rw [hrend]
      sym_generalize_regs rb1 keeping [sp, x0, x8, x10,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g8, g10,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      have hbuf' : F32Buf rb0.x0 buf0 (fpFormat32.unpackRaw x.toNat).1 :=
        ⟨hlen, hbd, by rw [hsg]; intro h; cases h⟩
      exact Reaches.mono_pre (by sep_perm)
        (f32e_zero_tail (mm := mm) rb0 rb1 rb0.x0 buf0 (fpFormat32.unpackRaw x.toNat).1 hsp hsp_bound
          ⟨gsp, g0, by rw [g8, hsg]; rfl,
            g22, g23, g24, g25, g26, g27, g28,
            by rw [gv8], by rw [gv9], by rw [gv10], by rw [gv11],
            by rw [gv12], by rw [gv13], by rw [gv14], by rw [gv15]⟩
          hbuf' (by rw [g10, hx, f32e_lsr31 x]))
    · -- Non-zero positive (`cbz w12` fallthrough → `0x02c` Step 2)
      have hnz : x.toNat % 2 ^ 23 ≠ 0 ∨ x.toNat / 2 ^ 23 % 2 ^ 8 ≠ 0 := by
        rw [hx, f32e_x9 x, f32e_x11 x, f32e_orz _ _ hm he] at hzBr
        have hne : ¬(x.toNat % 2 ^ 23 = 0 ∧ x.toNat / 2 ^ 23 % 2 ^ 8 = 0) :=
          of_decide_eq_false (by simpa using hzBr)
        by_cases h1 : x.toNat % 2 ^ 23 = 0
        · exact Or.inr (fun h2 => hne ⟨h1, h2⟩)
        · exact Or.inl h1
      have hnz0 : fpFormat32.isZeroRaw x.toNat = false := by
        cases h0 : fpFormat32.isZeroRaw x.toNat
        · rfl
        · exfalso; have := hz.mp h0; omega
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        as [gsp, g0, g8, g9, g11,
          g22, g23, g24, g25, g26, g27, g28, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
      have hbuf' : F32Buf rb0.x0 buf0 (fpFormat32.unpackRaw x.toNat).1 :=
        ⟨hlen, hbd, by rw [hsg]; intro h; cases h⟩
      exact Reaches.mono_pre (by sep_perm)
        (f32e_step2 (mm := mm) rb0 rb1 rb0.x0 buf0 (fpFormat32.unpackRaw x.toNat).1
          (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8)
          (f32ExitPost rb0 rb0.x0 (render32 x))
          ⟨gsp, g0, by rw [g8, hsg]; rfl,
            g22, g23, g24, g25, g26, g27, g28,
            by rw [gv8], by rw [gv9], by rw [gv10], by rw [gv11],
            by rw [gv12], by rw [gv13], by rw [gv14], by rw [gv15]⟩
          (by rw [g9, hx, f32e_x9 x]) (by rw [g11, hx, f32e_x11 x]) hm he hnz
          (f32e_nz_j1 hcom hgen rb0 x buf0 hsp hnan hinf hnz0 hm he hnz hbuf'))

end CaseStudies.Ryu.Proofs.V2
