/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.Shared.Interfaces
public import CaseStudies.Ryu.Proofs.Shared.RoTables
public import CaseStudies.Ryu.Generated.RyuAtoms
import ProofLib.Arm64.IPM
import ProofLib.Arm64.ABI.V2

/-!
# Verification of `ryu_format_f32` (`CaseStudies.Ryu.Proofs.RyuFormatF32`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:**
  - `ryu_format_f32_atom_ok`: verifies `ryu_format_f32Atom` (`32` instructions, `stackNeed := 80`)
    against `ryuFormatF32Spec` over abstract `pl : LinkPlacement` via hybrid `sym_*` stepping
    (pending VDec SIMD callee-arg support for `format32`'s `s0` argument) + `ProofLib.ABI.V2`
    (`CallSpec` / `FnSpecAt`) + `ProofLib.IPM` (`iFocus`, magic-wand packing, `.rodata` framing).
  - `ryu_format_f32_sym_ok` (`@[fn_spec "ryu_format_f32"]`): synthesized via `#derive_fn_specs`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink

/-! ## 1. Pure `f32` Classification & Wand-Framing Helpers -/

private theorem f32_abs_toNat (x : BitVec 32) :
    (x &&& 0x7fffffff#32).toNat = x.toNat % 2 ^ 31 := by
  have h1 : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := by decide
  rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem f32_frac_toNat (x : BitVec 32) :
    (x &&& 0x7fffff#32).toNat = x.toNat % 2 ^ 23 := by
  have h1 : (0x7fffff#32).toNat = 2 ^ 23 - 1 := by decide
  rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem setWidth32_setWidth64 (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x) = x :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth_of_le (by omega), Nat.mod_eq_of_lt x.isLt])

private theorem trunc_and_mask31 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 9223372034707292159#64) =
      x &&& 0x7fffffff#32 := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_and,
      setWidth32_setWidth64]
  have hmask : BitVec.setWidth 32 9223372034707292159#64 = 0x7fffffff#32 := by decide
  rw [hmask]

private theorem trunc_and_mask23 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 36028792732385279#64) =
      x &&& 0x7fffff#32 := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_and,
      setWidth32_setWidth64]
  have hmask : BitVec.setWidth 32 36028792732385279#64 = 0x7fffff#32 := by decide
  rw [hmask]

private theorem trunc_max_finite32 :
    BitVec.truncate 32 18446744071553679359#64 = 0x7f7fffff#32 := by decide

private theorem cond_pos_inf_frac :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 0x7f800000#32 &&& 36028792732385279#64) == 0#32) =
      true := by decide

private theorem cond_pos_inf_gt :
    ConditionHolds CondCode.GT (addPState 0x7f800000#32 (BitVec.truncate 32 1#64)) = true := by
  decide

private theorem cond_neg_inf_frac :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 0xff800000#32 &&& 36028792732385279#64) == 0#32) =
      true := by decide

private theorem cond_neg_inf_gt :
    ConditionHolds CondCode.GT (addPState 0xff800000#32 (BitVec.truncate 32 1#64)) = false := by
  decide

private theorem f32_finite_of_abs_sle (x : BitVec 32)
    (hle : (x &&& 0x7fffffff#32).sle 0x7f7fffff#32 = true) :
    fpFormat32.isNaNRaw x.toNat = false ∧ fpFormat32.isInfRaw x.toNat = false := by
  have hmod : (x &&& 0x7fffffff#32).toNat = x.toNat % 2 ^ 31 := f32_abs_toNat x
  have hleNat : x.toNat % 2 ^ 31 ≤ 0x7f7fffff := by
    rw [BitVec.sle_eq_decide] at hle
    have h1 : (x &&& 0x7fffffff#32).toInt ≤ (0x7f7fffff#32).toInt := of_decide_eq_true hle
    have hlt1 : 2 * (x &&& 0x7fffffff#32).toNat < 2 ^ 32 := by omega
    have hlt2 : 2 * (0x7f7fffff#32).toNat < 2 ^ 32 := by decide
    rw [BitVec.toInt_eq_toNat_of_lt hlt1, BitVec.toInt_eq_toNat_of_lt hlt2] at h1
    have hval : (0x7f7fffff#32).toNat = 0x7f7fffff := by decide
    omega
  have hexp : (x.toNat >>> 23) &&& 255 < 255 := by
    rw [Nat.shiftRight_eq_div_pow, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    omega
  constructor <;>
    · simp only [FpFormat.isNaNRaw, FpFormat.isInfRaw, FpFormat.unpackRaw, FpFormat.maxExp,
        fpFormat32]
      simp only [Nat.reduceShiftLeft, Nat.reduceSub, Bool.and_eq_false_iff,
        beq_eq_false_iff_ne]
      left
      omega

private theorem f32_nonfinite_cases (x : BitVec 32)
    (hgt : (x &&& 0x7fffffff#32).sle 0x7f7fffff#32 = false) :
    (x &&& 0x7fffff#32 ≠ 0#32 ∧ render32 x = ascii!"NaN") ∨
    x = 0x7f800000#32 ∨
    x = 0xff800000#32 := by
  have hmod : (x &&& 0x7fffffff#32).toNat = x.toNat % 2 ^ 31 := f32_abs_toNat x
  have hfrac : (x &&& 0x7fffff#32).toNat = x.toNat % 2 ^ 23 := f32_frac_toNat x
  have hgtNat : 0x7f7fffff < x.toNat % 2 ^ 31 := by
    rw [BitVec.sle_eq_decide] at hgt
    have h1 : ¬ ((x &&& 0x7fffffff#32).toInt ≤ (0x7f7fffff#32).toInt) :=
      of_decide_eq_false hgt
    have hlt1 : 2 * (x &&& 0x7fffffff#32).toNat < 2 ^ 32 := by omega
    have hlt2 : 2 * (0x7f7fffff#32).toNat < 2 ^ 32 := by decide
    rw [BitVec.toInt_eq_toNat_of_lt hlt1, BitVec.toInt_eq_toNat_of_lt hlt2] at h1
    have hval : (0x7f7fffff#32).toNat = 0x7f7fffff := by decide
    omega
  by_cases hf : x &&& 0x7fffff#32 = 0#32
  · right
    have hf0 : x.toNat % 2 ^ 23 = 0 := by
      have : (x &&& 0x7fffff#32).toNat = 0 := by rw [hf]; rfl
      omega
    have hxlt : x.toNat < 2 ^ 32 := x.isLt
    have hcases : x.toNat = 0x7f800000 ∨ x.toNat = 0xff800000 := by omega
    rcases hcases with hpos | hneg
    · left; exact BitVec.eq_of_toNat_eq (by simpa using hpos)
    · right; exact BitVec.eq_of_toNat_eq (by simpa using hneg)
  · left
    refine ⟨hf, ?_⟩
    have hfne : x.toNat % 2 ^ 23 ≠ 0 := by
      intro h0
      apply hf
      exact BitVec.eq_of_toNat_eq (by rw [hfrac]; exact h0)
    have hnan : fpFormat32.isNaNRaw x.toNat = true := by
      simp only [FpFormat.isNaNRaw, FpFormat.unpackRaw, FpFormat.maxExp, fpFormat32]
      simp only [Nat.reduceShiftLeft, Nat.reduceSub, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne]
      refine ⟨?_, ?_⟩
      · rw [Nat.shiftRight_eq_div_pow, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        omega
      · rw [show (8388607 : Nat) = 2 ^ 23 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact hfne
    simp only [render32, renderFloat, ryuFormat32, hnan, ↓reduceIte]

private theorem render32_pos_inf : render32 0x7f800000#32 = ascii!"inf" := by decide +kernel
private theorem render32_neg_inf : render32 0xff800000#32 = ascii!"-inf" := by decide +kernel

/-! ## 2. V2 CallSpec & Hybrid `sym_*` + IPM Atom Verification (`ryu_format_f32Atom`) -/

private abbrev ryuFormatF32CallSpec (x : BitVec 32) (buf0 : List (BitVec 8)) : CallSpec where
  sig  := { argLocs := [.x 0, .v 0], retLocs := [.x 0, .x 1], stackNeed := 80 }
  pre  := fun args =>
    (ryuFormatF32Spec x buf0).pre
      { ({} : MachineRegs) with
        x0 := CallSpec.a64 args 0
        simd := { ({} : SimdRegs) with v0 := (CallSpec.listGetD args 1 (.simd 0#128)).as128 } }
  post := fun args rets =>
    (ryuFormatF32Spec x buf0).post
      { ({} : MachineRegs) with x0 := CallSpec.a64 args 0 }
      { ({} : MachineRegs) with x0 := CallSpec.a64 rets 0, x1 := CallSpec.a64 rets 1 }

/-- Persistent `FnSpecAt` proof for `ryu_format_f32Atom` using `sym_*` stepping with IPM
    postcondition & magic-wand packing (eliminating all manual `sep_perm`/`sepImp_intro` helpers). -/
private theorem ryu_format_f32_fnSpec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fmt32 : RyuFormat32Iface onExit (pl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format32"))
    (hven : pl.veneerAt ryu_format_f32Atom.id 0x68 = none)
    (x : BitVec 32) (buf0 : List (BitVec 8)) :
    (CodeAtomLoaded ryu_format_f32Atom pl ∗ RyuRoStrsCtx pl ∗ fmt32.Ctx) ⊢
      FnSpecAt onExit (pl.atomAddr ryu_format_f32Atom.id) (ryuFormatF32CallSpec x buf0) := by
  haveI : SepPersistent fmt32.Ctx := fmt32.isPers
  refine fnSpecAt_iff_abiCallOk.mpr ?_
  change AbiCallOk onExit (pl.atomAddr ryu_format_f32Atom.id) _ (ryuFormatF32Spec x buf0)
  sym_open_inv as ⟨hv0, hbuf0Len, hbuf0Range⟩
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr
  · -- Taken (`b.le 0x64`): finite `f32`, delegate to `format32`.
    rw [hv0, trunc_and_mask31, trunc_max_finite32] at hbr
    obtain ⟨hnotNan, hnotInf⟩ := f32_finite_of_abs_sle x hbr
    sym_steps
    sym_call (fmt32.fmt32_ok x buf0)
    sym_open_inv as ⟨buf1, hbuf1Len, hlenEq, hlenLe, htake⟩
    sym_steps
    sym_stack_free
    sym_ret
    ipm enter
    ipm update intro
    ipm have [pure hva, hbuf1] by
      assert_pure_left (ptsTo_va_bound (addr := rb0.x0) (dq := .full) (bs := buf1)
        (by intro h; simp [h, ryuBufferBytes] at hbuf1Len))
    have hslice : rb_ret.x0.toNat ≤ buf1.length := by
      dsimp only [ryuBufferBytes, ryuMaxF32Len] at hbuf1Len hlenLe; omega
    ipm have [hPre, hBack] consuming hbuf1 by ptsTo_slice0 rb_ret.x0.toNat hslice
    ipm have hBack from hyp hBack with [val (render32 x)]
    ipm goal exists Dfrac.full, buf1
    ipm goal split
    · dsimp only [ryuBufferBytes, ryuMaxF32Len, USER_VA_LIMIT] at hbuf1Len hlenLe hbuf0Range hva ⊢
      omega
    · have hjoinEq : render32 x ++ buf1.drop rb_ret.x0.toNat = buf1 := by
        rw [← htake, List.take_append_drop]
      rw [htake, hjoinEq]
      ipm frame [hPre]
      ipm intro hRet
      ipm goal apply hyp hBack
      ipm goal split
      · exact hlenEq.symm
      · ipm goal exact hRet
  · -- Not taken (`0x20`): non-finite `f32` (`NaN`, `+inf`, `-inf`).
    rw [hv0, trunc_and_mask31, trunc_max_finite32] at hbr
    sym_steps
    sym_stack_free
    sym_ret
    dsimp only [RyuRoStrsCtx]
    ipm enter
    ipm update intro
    ipm have pers hinf by ro_inf_loaded pl
    ipm have pers hneginf by ro_neg_inf_loaded pl
    ipm have pers hnan by ro_nan_loaded pl
    ipm have pure hvaInf borrowing hinf by ptsTo_va_bound (bs := ascii!"inf") (by decide)
    ipm have pure hvaNegInf borrowing hneginf by ptsTo_va_bound (bs := ascii!"-inf") (by decide)
    ipm have pure hvaNan borrowing hnan by ptsTo_va_bound (bs := ascii!"NaN") (by decide)
    dsimp only [ryuBufferBytes, ryuMaxF32Len, USER_VA_LIMIT] at hbuf0Len hvaInf hvaNegInf hvaNan ⊢
    have h3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat = 3 := rfl
    have h4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) + 1#64).toNat = 4 := rfl
    ipm goal exists Dfrac.discarded, buf0
    rcases f32_nonfinite_cases x hbr with ⟨hfracNe, hrender⟩ | rfl | rfl
    · -- `NaN` (`frac ≠ 0`)
      have hcond :
          (BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 36028792732385279#64) == 0#32) =
            false := by
        rw [trunc_and_mask23]; exact beq_eq_false_iff_ne.mpr hfracNe
      simp only [hv0, hcond, Bool.false_eq_true, ↓reduceIte, hrender]
      ipm goal split; · rw [h3]; exact ⟨hbuf0Len, rfl, by decide, by omega, by omega⟩
      ipm frame; ipm intro _; ipm frame
    · -- `+inf` (`0x7f800000`)
      simp only [hv0, cond_pos_inf_frac, cond_pos_inf_gt, ↓reduceIte, render32_pos_inf]
      ipm goal split; · rw [h3]; exact ⟨hbuf0Len, rfl, by decide, by omega, by omega⟩
      ipm frame; ipm intro _; ipm frame
    · -- `-inf` (`0xff800000`)
      simp only [hv0, cond_neg_inf_frac, cond_neg_inf_gt, Bool.false_eq_true, ↓reduceIte,
        render32_neg_inf]
      ipm goal split; · rw [h4]; exact ⟨hbuf0Len, rfl, by decide, by omega, by omega⟩
      ipm frame; ipm intro _; ipm frame

/-- `ryu_format_f32Atom` satisfies `ryuFormatF32Spec` over any abstract `LinkPlacement`. -/
theorem ryu_format_f32_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fmt32 : RyuFormat32Iface onExit (pl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format32"))
    (hven : pl.veneerAt ryu_format_f32Atom.id 0x68 = none := by rfl)
    (x : BitVec 32) (buf0 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr ryu_format_f32Atom.id)
      (CodeAtomLoaded ryu_format_f32Atom pl ∗ RyuRoStrsCtx pl ∗ fmt32.Ctx)
      (ryuFormatF32Spec x buf0) := by
  haveI : SepPersistent fmt32.Ctx := fmt32.isPers
  exact abiCallOk_of_fnSpecAt (ryu_format_f32_fnSpec onExit pl fmt32 hven x buf0)

#derive_fn_specs sym "ryu_format_f32" from ryu_format_f32_atom_ok as ryu_format_f32_sym_ok

end CaseStudies.Ryu.Proofs.V2

end
