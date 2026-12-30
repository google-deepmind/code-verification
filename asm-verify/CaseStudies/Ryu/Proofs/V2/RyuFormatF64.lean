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
import ProofLib.Arm64.IPM
import ProofLib.Arm64.ABI.V2

/-!
# Verification of `ryu_format_f64` (`CaseStudies.Ryu.Proofs.RyuFormatF64`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:**
  - `ryu_format_f64_atom_ok`: verifies `ryu_format_f64Atom` (`32` instructions, `stackNeed := 96`)
    against `ryuFormatF64Spec` over abstract `pl : LinkPlacement` via hybrid `sym_*` stepping
    (pending VDec SIMD callee-arg support for `format64`'s `d0` argument) + `ProofLib.ABI.V2`
    (`CallSpec` / `FnSpecAt`) + `ProofLib.IPM` (`iFocus`, `iPure`, `iUnfold`, magic-wand packing).
  - `ryu_format_f64_sym_ok` (`@[fn_spec "ryu_format_f64"]`): synthesized via `#derive_fn_specs`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink

/-! ## 1. `binary64` Bit-Pattern & Special-Value Lemmas -/

private theorem unpackRaw64_toNat (x : BitVec 64) :
    fpFormat64.unpackRaw x.toNat =
      (decide (2 ^ 63 ≤ x.toNat), (x.toNat % 2 ^ 63) / 2 ^ 52, x.toNat % 2 ^ 52) := by
  unfold FpFormat.unpackRaw fpFormat64
  dsimp only
  have h1 : (1 : Nat) = 2 ^ 1 - 1 := rfl
  have h11 : (1 <<< 11 : Nat) = 2 ^ 11 := by decide
  have h52 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
  rw [Nat.shiftRight_eq_div_pow x.toNat (11 + 52),
      Nat.shiftRight_eq_div_pow x.toNat 52,
      h1, h11, h52,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  refine Prod.ext ?_ (Prod.ext (by dsimp only; omega) rfl)
  dsimp only
  rw [Bool.eq_iff_iff]
  simp
  omega

private theorem toNat_and_abs64 (x : BitVec 64) :
    (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and,
      show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem toNat_and_frac64 (x : BitVec 64) :
    (x &&& 0x000fffffffffffff#64).toNat = x.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and,
      show (0x000fffffffffffff#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem sle_maxFinite64_iff (x : BitVec 64) :
    ((x &&& 0x7fffffffffffffff#64).sle 0x7fefffffffffffff#64 = true) ↔
      x.toNat % 2 ^ 63 < 2047 * 2 ^ 52 := by
  have h := toNat_and_abs64 x
  simp only [BitVec.sle, BitVec.toInt, h, Nat.two_mul, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

private theorem finite64_of_sle (x : BitVec 64)
    (hle : (x &&& 0x7fffffffffffffff#64).sle 0x7fefffffffffffff#64 = true) :
    fpFormat64.isNaNRaw x.toNat = false ∧ fpFormat64.isInfRaw x.toNat = false := by
  have hle' := (sle_maxFinite64_iff x).mp hle
  have hexp : (x.toNat % 2 ^ 63) / 2 ^ 52 ≠ 2047 := by omega
  unfold FpFormat.isNaNRaw FpFormat.isInfRaw
  rw [unpackRaw64_toNat]
  dsimp only [fpFormat64, FpFormat.maxExp]
  simp [hexp]

private abbrev posInf64 : BitVec 64 := 0x7ff0000000000000#64
private abbrev negInf64 : BitVec 64 := 0xfff0000000000000#64

private theorem nonfinite64_cases (x : BitVec 64)
    (hnle : (x &&& 0x7fffffffffffffff#64).sle 0x7fefffffffffffff#64 = false) :
    (x &&& 0x000fffffffffffff#64 ≠ 0#64 ∧ render64 x = ascii!"NaN") ∨
    x = posInf64 ∨ x = negInf64 := by
  have hnle' : ¬ (x.toNat % 2 ^ 63 < 2047 * 2 ^ 52) := by
    intro h
    have ht := (sle_maxFinite64_iff x).mpr h
    rw [hnle] at ht
    cases ht
  by_cases hfrac : x &&& 0x000fffffffffffff#64 = 0#64
  · right
    have hfrac' : x.toNat % 2 ^ 52 = 0 := by
      have := congrArg BitVec.toNat hfrac
      rwa [toNat_and_frac64] at this
    have hxlt : x.toNat < 2 ^ 64 := x.isLt
    have hcases : x.toNat = 2047 * 2 ^ 52 ∨ x.toNat = 2 ^ 63 + 2047 * 2 ^ 52 := by omega
    rcases hcases with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  · left
    refine ⟨hfrac, ?_⟩
    have hfrac' : x.toNat % 2 ^ 52 ≠ 0 := by
      intro h0
      apply hfrac
      exact BitVec.eq_of_toNat_eq (by rw [toNat_and_frac64, h0]; rfl)
    have hexp : (x.toNat % 2 ^ 63) / 2 ^ 52 = 2047 := by omega
    have hnan : fpFormat64.isNaNRaw x.toNat = true := by
      unfold FpFormat.isNaNRaw
      rw [unpackRaw64_toNat]
      dsimp only [fpFormat64, FpFormat.maxExp]
      simp [hexp, hfrac']
    simp only [render64, renderFloat, ryuFormat64, hnan, ↓reduceIte]

private theorem render64_pos_inf : render64 posInf64 = ascii!"inf" := by
  have h1 : fpFormat64.isNaNRaw posInf64.toNat = false := by decide
  have h2 : fpFormat64.isInfRaw posInf64.toNat = true := by decide
  have h3 : (fpFormat64.unpackRaw posInf64.toNat).1 = false := by decide
  unfold render64 renderFloat
  dsimp only [ryuFormat64]
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

private theorem render64_neg_inf : render64 negInf64 = ascii!"-inf" := by
  have h1 : fpFormat64.isNaNRaw negInf64.toNat = false := by decide
  have h2 : fpFormat64.isInfRaw negInf64.toNat = true := by decide
  have h3 : (fpFormat64.unpackRaw negInf64.toNat).1 = true := by decide
  unfold render64 renderFloat
  dsimp only [ryuFormat64]
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

/-! ## 2. V2 CallSpec & Hybrid `sym_*` + IPM Atom Verification (`ryu_format_f64Atom`) -/

private abbrev ryuFormatF64CallSpec (x : BitVec 64) (buf0 : List (BitVec 8)) : CallSpec where
  sig  := { argLocs := [.x 0, .v 0], retLocs := [.x 0, .x 1], stackNeed := 96 }
  pre  := fun args =>
    (ryuFormatF64Spec x buf0).pre
      { ({} : MachineRegs) with
        x0 := CallSpec.a64 args 0
        simd := { ({} : SimdRegs) with v0 := CallSpec.a128 args 1 } }
  post := fun args rets =>
    (ryuFormatF64Spec x buf0).post
      { ({} : MachineRegs) with x0 := CallSpec.a64 args 0 }
      { ({} : MachineRegs) with x0 := CallSpec.a64 rets 0, x1 := CallSpec.a64 rets 1 }

/-- Persistent `FnSpecAt` proof for `ryu_format_f64Atom` using hybrid `sym_*` stepping with
    `ProofLib.ABI.V2` (`CallSpec`) and `ProofLib.IPM` (`iFocus`, `iPure`, `iUnfold`). -/
private theorem ryu_format_f64_fnSpec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fmt64 : RyuFormat64Iface onExit (pl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format64"))
    (hven : pl.veneerAt ryu_format_f64Atom.id 0x68 = none)
    (x : BitVec 64) (buf0 : List (BitVec 8)) :
    (CodeAtomLoaded ryu_format_f64Atom pl ∗ RyuRoStrsCtx pl ∗ fmt64.Ctx) ⊢
      FnSpecAt onExit (pl.atomAddr ryu_format_f64Atom.id) (ryuFormatF64CallSpec x buf0) := by
  haveI : SepPersistent fmt64.Ctx := fmt64.isPers
  refine fnSpecAt_iff_abiCallOk.mpr ?_
  change AbiCallOk onExit (pl.atomAddr ryu_format_f64Atom.id) _ (ryuFormatF64Spec x buf0)
  sym_open_inv as ⟨hv0, hbuf0Len, hbuf0Range⟩
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr
  · -- Taken (`b.le +0x64`): finite `f64`, delegate to `ryu::pretty::format64`.
    have hle : (x &&& 0x7fffffffffffffff#64).sle 0x7fefffffffffffff#64 = true := by
      simpa [hv0] using hbr
    obtain ⟨hnotNan, hnotInf⟩ := finite64_of_sle x hle
    sym_steps
    sym_call (fmt64.fmt64_ok x buf0)
    sym_open_inv as ⟨buf1, hbuf1Len, hlenEq, hlenLe, htake⟩
    sym_steps
    sym_stack_free
    sym_ret
    ipm enter
    ipm update intro
    ipm ctx rename H111 to hbuf1
    have hbuf1Ne : buf1 ≠ [] := by intro h; simp [h, ryuBufferBytes] at hbuf1Len
    ipm have pure hva borrowing hbuf1 by ptsTo_va_bound hbuf1Ne
    have hslice : rb_ret.x0.toNat ≤ buf1.length := by
      dsimp only [ryuBufferBytes, ryuMaxF64Len] at hbuf1Len hlenLe; omega
    ipm have [hPre, hBack] consuming hbuf1 by ptsTo_slice0 rb_ret.x0.toNat hslice
    ipm have hBack from hyp hBack with [val (render64 x)]
    ipm goal exists Dfrac.full, buf1
    ipm goal split
    · dsimp only [ryuBufferBytes, ryuMaxF64Len, USER_VA_LIMIT] at hbuf1Len hlenLe hbuf0Range hva ⊢
      omega
    · have hjoinEq : render64 x ++ buf1.drop rb_ret.x0.toNat = buf1 := by
        rw [← htake, List.take_append_drop]
      rw [htake, hjoinEq]
      ipm frame [hPre]
      ipm intro hRet
      ipm goal apply hyp hBack
      ipm goal split
      · exact hlenEq.symm
      · ipm goal exact hRet
  · -- Not taken (`+0x20`): non-finite `f64` (`NaN`, `+inf`, `-inf`).
    sym_steps
    sym_stack_free
    sym_ret
    have hnle : (x &&& 0x7fffffffffffffff#64).sle 0x7fefffffffffffff#64 = false := by
      simpa [hv0] using hbr
    dsimp only [RyuRoStrsCtx]
    ipm enter
    ipm update intro
    ipm have pers hinf by ro_inf_loaded pl
    ipm have pers hneginf by ro_neg_inf_loaded pl
    ipm have pers hnan by ro_nan_loaded pl
    ipm have pure hvaInf borrowing hinf by ptsTo_va_bound (bs := ascii!"inf") (by decide)
    ipm have pure hvaNegInf borrowing hneginf by ptsTo_va_bound (bs := ascii!"-inf") (by decide)
    ipm have pure hvaNan borrowing hnan by ptsTo_va_bound (bs := ascii!"NaN") (by decide)
    dsimp only [ryuBufferBytes, ryuMaxF64Len, USER_VA_LIMIT] at hbuf0Len hvaInf hvaNegInf hvaNan ⊢
    have h3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat = 3 := rfl
    have h4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) + 1#64).toNat = 4 := rfl
    ipm goal exists Dfrac.discarded, buf0
    rcases nonfinite64_cases x hnle with ⟨hfrac, hrend⟩ | rfl | rfl
    · -- `NaN` (`frac ≠ 0`)
      have hfb : (x &&& 4503599627370495#64 == 0#64) = false := beq_eq_false_iff_ne.mpr hfrac
      simp only [hv0, hfb, Bool.false_eq_true, ↓reduceIte, hrend]
      ipm goal split; · rw [h3]; exact ⟨hbuf0Len, rfl, by decide, by omega, by omega⟩
      ipm frame; ipm intro _; ipm frame
    · -- `+inf` (`0x7ff0000000000000`)
      have hfb : (posInf64 &&& 4503599627370495#64 == 0#64) = true := by decide
      have hgt : ConditionHolds CondCode.GT (addPState posInf64 1#64) = true := by decide
      simp only [hv0, hfb, hgt, ↓reduceIte, render64_pos_inf]
      ipm goal split; · rw [h3]; exact ⟨hbuf0Len, rfl, by decide, by omega, by omega⟩
      ipm frame; ipm intro _; ipm frame
    · -- `-inf` (`0xfff0000000000000`)
      have hfb : (negInf64 &&& 4503599627370495#64 == 0#64) = true := by decide
      have hgt : ConditionHolds CondCode.GT (addPState negInf64 1#64) = false := by decide
      simp only [hv0, hfb, hgt, Bool.false_eq_true, ↓reduceIte, render64_neg_inf]
      ipm goal split; · rw [h4]; exact ⟨hbuf0Len, rfl, by decide, by omega, by omega⟩
      ipm frame; ipm intro _; ipm frame

/-- `ryu_format_f64Atom` satisfies `ryuFormatF64Spec` over any abstract `LinkPlacement`. -/
theorem ryu_format_f64_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fmt64 : RyuFormat64Iface onExit (pl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format64"))
    (hven : pl.veneerAt ryu_format_f64Atom.id 0x68 = none := by rfl)
    (x : BitVec 64) (buf0 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr ryu_format_f64Atom.id)
      (CodeAtomLoaded ryu_format_f64Atom pl ∗ RyuRoStrsCtx pl ∗ fmt64.Ctx)
      (ryuFormatF64Spec x buf0) := by
  haveI : SepPersistent fmt64.Ctx := fmt64.isPers
  exact abiCallOk_of_fnSpecAt (ryu_format_f64_fnSpec onExit pl fmt64 hven x buf0)

#derive_fn_specs sym "ryu_format_f64" from ryu_format_f64_atom_ok as ryu_format_f64_sym_ok

end CaseStudies.Ryu.Proofs.V2

end
