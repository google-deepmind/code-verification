/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Pure Curve, Codec, & `.rodata` Helpers for `EdwardsDecomp` (`EdwardsDecompMath`)

Proves `0-sorry` `.rodata` constant extraction lemmas for `EDWARDS_D` and SIMD subtraction/addition
biases, plus pure mathematical bridges from `SqrtRatioIPost` and `Ed51Valid` to `decodeEdDalek`,
`encodeEd`, `edToMontU`, `edNeg`, and `ct_eq` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath

open AtomSep (Entails ptsTo ptsToU128)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpNeg fpMul fpSq fpInv sqrtM1 edD recoverXEven
  EdPoint edOnCurve edNeg encodeEd decodeEdDalek leBytesToNat natToLeBytes
)
open LibsignalBinary.Generated.Crypto (
  lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom
  cst16_off180Atom
  cst16_off190Atom
  cst16_off1a0Atom
  cst16_off9b0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 bias16_0 bias16_k fe51Bytes fe51Val fe51ToFp fe51ToFp_mod_p Fe51Tight
  fe51One fe51One_tight fe51ToFp_one
  fe51Neg fe51Neg_props
  fe51FromBytes fe51FromBytes_tight fe51ToFp_fe51FromBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  edToMontU Ed51Point Ed51Valid SqrtRatioIPost
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  roDataAtomLoaded_ptsTo_bounds natToLeBytes_32_beq_iff sqrtM1_nonsquare
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field (
  fpAdd_lt fpSub_lt fpMul_lt
  fpSq_mod_p fpMul_mod_p sqrtM1_mod_p
  fpAdd_comm fpMul_comm fpMul_assoc fpMul_zero fpMul_one fpNeg_fpMul
  fpSq_zero fpSq_one fpSq_fpMul
  fpMul_eq_zero_iff fpMul_fpInv_cancel fpInv_fpMul fpMul_cancel_left fpMul_cancel_right
  fpAdd_one_edD_fpSq_ne_zero
  fpEvenRep fpEvenRep_of_lt recoverXEven_of_curve_eq
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  Fp EdPoint.ext edOnCurve_x_lt edOnCurve_y_lt edOnCurve_edNeg
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  leBytesToNat_cons leBytesToNat_lt recoverXEven_some_props edOnCurve_of_decodeEdDalek
)

/-! ## 1. Edwards `.rodata` Constants & Extraction Lemmas -/

/-- Precomputed constant `EDWARDS_D` (`.Lanon...6`). -/
@[expose] def fe51EdD : Fe51 :=
  ⟨929955233495203#64,
   466365720129213#64,
   1662059464998953#64,
   2033849074728123#64,
   1442794654840575#64⟩

theorem fe51EdD_tight : Fe51Tight fe51EdD := by
  unfold Fe51Tight fe51EdD; decide

@[simp] theorem fe51ToFp_edD : fe51ToFp fe51EdD = edD := by
  unfold fe51ToFp fe51Val fe51EdD edD p25519; decide

theorem roData_fe51EdD (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat % 8 = 0 ∧
        (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .discarded
        (fe51Bytes fe51EdD) := by
  have hb : lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.bytes = fe51Bytes fe51EdD := by decide
  have ha : Nat.max lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.align 1 = 8 := by decide
  have hs : lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.size = 40 := by decide
  refine AtomSep.Entails.trans (roDataAtomLoaded_ptsTo_bounds
    (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom) (pl := pl)) ?_
  rw [hb, ha, hs]; exact AtomSep.Entails.rfl

theorem roData_cst16_off180 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off180Atom pl ⊢
      ⌜(pl.atomAddr cst16_off180Atom.id).toNat % 16 = 0 ∧
        (pl.atomAddr cst16_off180Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      ptsToU128 (pl.atomAddr cst16_off180Atom.id) .discarded (bias16_k ++ (bias16_0 - 1#64)) := by
  have hb : cst16_off180Atom.bytes = Arm64.leBytes128 (bias16_k ++ (bias16_0 - 1#64)) := by decide
  have ha : Nat.max cst16_off180Atom.align 1 = 16 := by decide
  have hs : cst16_off180Atom.size = 16 := by decide
  unfold ptsToU128
  refine AtomSep.Entails.trans (roDataAtomLoaded_ptsTo_bounds (atom := cst16_off180Atom) (pl := pl)) ?_
  rw [hb, ha, hs]; exact AtomSep.Entails.rfl

theorem roData_cst16_off190 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off190Atom pl ⊢
      ⌜(pl.atomAddr cst16_off190Atom.id).toNat % 16 = 0 ∧
        (pl.atomAddr cst16_off190Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      ptsToU128 (pl.atomAddr cst16_off190Atom.id) .discarded (0#64 ++ 1#64) := by
  have hb : cst16_off190Atom.bytes = Arm64.leBytes128 (0#64 ++ 1#64) := by decide
  have ha : Nat.max cst16_off190Atom.align 1 = 16 := by decide
  have hs : cst16_off190Atom.size = 16 := by decide
  unfold ptsToU128
  refine AtomSep.Entails.trans (roDataAtomLoaded_ptsTo_bounds (atom := cst16_off190Atom) (pl := pl)) ?_
  rw [hb, ha, hs]; exact AtomSep.Entails.rfl

theorem roData_cst16_off1a0 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off1a0Atom pl ⊢
      ⌜(pl.atomAddr cst16_off1a0Atom.id).toNat % 16 = 0 ∧
        (pl.atomAddr cst16_off1a0Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      ptsToU128 (pl.atomAddr cst16_off1a0Atom.id) .discarded (bias16_k ++ bias16_0) := by
  have hb : cst16_off1a0Atom.bytes = Arm64.leBytes128 (bias16_k ++ bias16_0) := by decide
  have ha : Nat.max cst16_off1a0Atom.align 1 = 16 := by decide
  have hs : cst16_off1a0Atom.size = 16 := by decide
  unfold ptsToU128
  refine AtomSep.Entails.trans (roDataAtomLoaded_ptsTo_bounds (atom := cst16_off1a0Atom) (pl := pl)) ?_
  rw [hb, ha, hs]; exact AtomSep.Entails.rfl

theorem roData_cst16_off9b0 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off9b0Atom pl ⊢
      ⌜(pl.atomAddr cst16_off9b0Atom.id).toNat % 16 = 0 ∧
        (pl.atomAddr cst16_off9b0Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      ptsToU128 (pl.atomAddr cst16_off9b0Atom.id) .discarded (bias16_k ++ bias16_0) := by
  have hb : cst16_off9b0Atom.bytes = Arm64.leBytes128 (bias16_k ++ bias16_0) := by decide
  have ha : Nat.max cst16_off9b0Atom.align 1 = 16 := by decide
  have hs : cst16_off9b0Atom.size = 16 := by decide
  unfold ptsToU128
  refine AtomSep.Entails.trans (roDataAtomLoaded_ptsTo_bounds (atom := cst16_off9b0Atom) (pl := pl)) ?_
  rw [hb, ha, hs]; exact AtomSep.Entails.rfl

/-! ## 2. Pure Curve Bridges (`decompress`, `compress`, `to_montgomery`, `neg`, `ct_eq`) -/

private theorem opt_eq_none_of_not_some {o : Option Nat} (h : ∀ x, o ≠ some x) : o = none := by
  cases o with
  | none => rfl
  | some x => exact absurd rfl (h x)

private theorem sqrtRatioIPost_true_eq {U V r : Nat} (hV_ne : V ≠ 0)
    (hpost : SqrtRatioIPost U V true r) :
    fpMul V (fpSq r) = U := by
  rcases hpost with ⟨_, _, hcond⟩
  by_cases hU0 : U = 0
  · simp only [hU0, ↓reduceIte] at hcond
    rw [hcond.2, fpSq_zero, fpMul_zero, hU0]
  · simp only [hU0, hV_ne, ↓reduceIte] at hcond
    rw [fpMul_comm]; exact hcond

private theorem sqrtRatioIPost_false_eq {U V r : Nat} (hV_ne : V ≠ 0)
    (hpost : SqrtRatioIPost U V false r) :
    U ≠ 0 ∧ fpMul (fpSq r) V = fpMul sqrtM1 U := by
  rcases hpost with ⟨_, _, hcond⟩
  by_cases hU0 : U = 0
  · simp [hU0] at hcond
  · simp only [hU0, hV_ne, Bool.false_eq_true, ↓reduceIte] at hcond
    exact ⟨hU0, hcond⟩

theorem sqrtRatioIPost_ok_true_recoverXEven {y r : Nat}
    (hpost : SqrtRatioIPost (fpSub (fpSq y) 1) (fpAdd (fpMul edD (fpSq y)) 1) true r) :
    recoverXEven y = some r := by
  have hV_ne : fpAdd (fpMul edD (fpSq y)) 1 ≠ 0 := by
    rw [fpAdd_comm (fpMul edD (fpSq y)) 1]; exact fpAdd_one_edD_fpSq_ne_zero y
  have hcurve := sqrtRatioIPost_true_eq hV_ne hpost
  have hev : fpEvenRep r = r := by
    have hlt : r < p25519 := And.left hpost
    have heven : r % 2 = 0 := And.left (And.right hpost)
    rw [← fpEvenRep_of_lt hlt, heven]; rfl
  exact (recoverXEven_of_curve_eq hcurve).trans (congrArg some hev)

private theorem sqrtRatioIPost_false_not_curve_eq {y r xEven : Nat}
    (hpost : SqrtRatioIPost (fpSub (fpSq y) 1) (fpAdd (fpMul edD (fpSq y)) 1) false r)
    (hx_lt : xEven < p25519)
    (hcurve : fpMul (fpAdd (fpMul edD (fpSq y)) 1) (fpSq xEven) = fpSub (fpSq y) 1) :
    False := by
  have hV_ne : fpAdd (fpMul edD (fpSq y)) 1 ≠ 0 := by
    rw [fpAdd_comm (fpMul edD (fpSq y)) 1]; exact fpAdd_one_edD_fpSq_ne_zero y
  rcases sqrtRatioIPost_false_eq hV_ne hpost with ⟨hU0, hcond⟩
  have hx_ne : xEven % p25519 ≠ 0 := by
    rw [Nat.mod_eq_of_lt hx_lt]
    rintro rfl
    rw [fpSq_zero, fpMul_zero] at hcurve
    exact hU0 hcurve.symm
  have hVm_ne : (fpAdd (fpMul edD (fpSq y)) 1) % p25519 ≠ 0 := by
    rw [Nat.mod_eq_of_lt (fpAdd_lt _ _)]; exact hV_ne
  rw [← hcurve] at hcond
  have h1 : fpMul (fpAdd (fpMul edD (fpSq y)) 1) (fpSq r) =
      fpMul (fpAdd (fpMul edD (fpSq y)) 1) (fpMul sqrtM1 (fpSq xEven)) := by
    rw [fpMul_comm _ (fpSq r), hcond, ← fpMul_assoc,
        fpMul_comm sqrtM1 (fpAdd (fpMul edD (fpSq y)) 1), fpMul_assoc]
  have h2 := (fpMul_cancel_left hVm_ne).mp h1
  rw [fpSq_mod_p, fpMul_mod_p] at h2
  have hsq : fpSq (fpMul r (fpInv xEven)) = sqrtM1 := by
    rw [fpSq_fpMul, h2, fpMul_assoc, ← fpSq_fpMul, fpMul_fpInv_cancel hx_ne,
        fpSq_one, fpMul_one, sqrtM1_mod_p]
  exact sqrtM1_nonsquare ⟨fpMul r (fpInv xEven), hsq⟩

theorem sqrtRatioIPost_ok_false_recoverXEven {y r : Nat}
    (hpost : SqrtRatioIPost (fpSub (fpSq y) 1) (fpAdd (fpMul edD (fpSq y)) 1) false r) :
    recoverXEven y = none :=
  opt_eq_none_of_not_some fun _ hrec =>
    let hp := recoverXEven_some_props hrec
    sqrtRatioIPost_false_not_curve_eq hpost hp.1 hp.2.2

private theorem getElem_leBytesToNat (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (bs[i]'hi).toNat = (leBytesToNat bs / 256 ^ i) % 256 := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    cases i with
    | zero =>
      have hb : b.toNat < 256 := b.isLt
      simp only [List.getElem_cons_zero, Nat.pow_zero, Nat.div_one, leBytesToNat_cons]; omega
    | succ j =>
      have hj : j < bs.length := Nat.lt_of_succ_lt_succ hi
      have hb : b.toNat < 256 := b.isLt
      simp only [List.getElem_cons_succ, ih j hj, leBytesToNat_cons, Nat.pow_succ']
      rw [← Nat.div_div_eq_div_mul,
          show (leBytesToNat bs * 256 + b.toNat) / 256 = leBytesToNat bs by omega]

private def decodeDalekWith (recFn : Nat → Option Nat) (bs : List (BitVec 8)) : Option EdPoint :=
  if bs.length != 32 then none
  else
    let n := leBytesToNat bs
    let yRaw := n % (2 ^ 255)
    let sign := (n / (2 ^ 255)) % 2
    let y := yRaw % p25519
    decodeEdDalek.match_1 (fun _ => Option EdPoint) (recFn y)
      (fun _ => none)
      (fun xEven =>
        let x := if sign == 1 then fpNeg xEven else xEven
        some ⟨x, y⟩)

private theorem decodeEdDalek_eq_with (bs : List (BitVec 8)) :
    decodeEdDalek bs = decodeDalekWith recoverXEven bs := rfl

private theorem decodeDalekWith_eval (recFn : Nat → Option Nat)
    {bs : List (BitVec 8)} {res : Option Nat}
    (hlen : bs.length = 32)
    (hrec : recFn ((leBytesToNat bs % (2 ^ 255)) % p25519) = res) :
    decodeDalekWith recFn bs =
      decodeEdDalek.match_1 (fun _ => Option EdPoint) res
        (fun _ => none)
        (fun xEven =>
          let x := if (leBytesToNat bs / (2 ^ 255)) % 2 == 1 then fpNeg xEven else xEven
          some ⟨x, (leBytesToNat bs % (2 ^ 255)) % p25519⟩) := by
  unfold decodeDalekWith
  rw [hlen]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrec]

theorem decompress_sign_eq_top_bit {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    ((bs[31]'(by omega)).toNat / 128) = (leBytesToNat bs / 2 ^ 255) % 2 := by
  have hb31 : (bs[31]'(by omega)).toNat = (leBytesToNat bs / 256 ^ 31) % 256 :=
    getElem_leBytesToNat bs 31 (by omega)
  have hlt : leBytesToNat bs < 256 ^ 32 := hlen ▸ leBytesToNat_lt bs
  have h255 : (256 : Nat) ^ 31 * 128 = 2 ^ 255 := by decide
  have h256 : (256 : Nat) ^ 32 = 2 ^ 255 * 2 := by decide
  rw [hb31, Nat.mod_eq_of_lt (by rw [h256] at hlt; omega), Nat.div_div_eq_div_mul, h255,
      Nat.mod_eq_of_lt (by rw [h256] at hlt; omega)]

theorem decompress_some_valid {bs : List (BitVec 8)} {X_even yFe X_out T_out : Fe51}
    (hlen : bs.length = 32)
    (hyFe : yFe = fe51FromBytes bs)
    (_hXe_t : Fe51Tight X_even)
    (hpost : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) true (fe51ToFp X_even))
    (hX_t : Fe51Tight X_out)
    (hX_fp : fe51ToFp X_out =
      if ((leBytesToNat bs / 2 ^ 255) % 2 == 1) then fpNeg (fe51ToFp X_even) else fe51ToFp X_even)
    (hT_t : Fe51Tight T_out)
    (hT_fp : fe51ToFp T_out = fpMul (fe51ToFp X_out) (fe51ToFp yFe)) :
    let P : EdPoint := ⟨fe51ToFp X_out, fe51ToFp yFe⟩
    decodeEdDalek bs = some P ∧ Ed51Valid ⟨X_out, yFe, fe51One, T_out⟩ P := by
  intro P
  have hy_eq : fe51ToFp yFe = (leBytesToNat bs % 2 ^ 255) % p25519 := by
    rw [hyFe, fe51ToFp_fe51FromBytes hlen]
  have hrec : recoverXEven ((leBytesToNat bs % 2 ^ 255) % p25519) = some (fe51ToFp X_even) := by
    have h1 := sqrtRatioIPost_ok_true_recoverXEven hpost
    rwa [hy_eq] at h1
  have hdec : decodeEdDalek bs = some P := by
    refine (decodeEdDalek_eq_with bs).trans ?_
    refine (decodeDalekWith_eval recoverXEven hlen hrec).trans ?_
    dsimp only [decodeEdDalek.match_1, P]
    exact congrArg some (EdPoint.ext hX_fp.symm hy_eq.symm)
  refine ⟨hdec, ?_⟩
  have hon : edOnCurve P = true := edOnCurve_of_decodeEdDalek hdec
  have hy_t : Fe51Tight yFe := hyFe ▸ fe51FromBytes_tight bs
  refine ⟨⟨hX_t, hy_t, fe51One_tight, hT_t⟩, hon, ?_, ?_, ?_, ?_⟩
  · change fe51ToFp fe51One ≠ 0; rw [fe51ToFp_one]; decide
  · change fpMul (fe51ToFp X_out) (fe51ToFp fe51One) = fe51ToFp X_out
    rw [fe51ToFp_one, fpMul_one, fe51ToFp_mod_p]
  · change fpMul (fe51ToFp yFe) (fe51ToFp fe51One) = fe51ToFp yFe
    rw [fe51ToFp_one, fpMul_one, fe51ToFp_mod_p]
  · change fpMul (fpMul (fe51ToFp X_out) (fe51ToFp yFe)) (fe51ToFp fe51One) = fe51ToFp T_out
    rw [fe51ToFp_one, fpMul_one, ← hT_fp, fe51ToFp_mod_p]

theorem decompress_none_eq {bs : List (BitVec 8)} {yFe : Fe51} {R : Nat}
    (hlen : bs.length = 32)
    (hyFe : yFe = fe51FromBytes bs)
    (hpost : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) false R) :
    decodeEdDalek bs = none := by
  have hy_eq : fe51ToFp yFe = (leBytesToNat bs % 2 ^ 255) % p25519 := by
    rw [hyFe, fe51ToFp_fe51FromBytes hlen]
  have hrec : recoverXEven ((leBytesToNat bs % 2 ^ 255) % p25519) = none := by
    have h1 := sqrtRatioIPost_ok_false_recoverXEven hpost
    rwa [hy_eq] at h1
  exact (decodeEdDalek_eq_with bs).trans (decodeDalekWith_eval recoverXEven hlen hrec)

theorem ed51Valid_affine_coords {pt : Ed51Point} {P : EdPoint} (hV : Ed51Valid pt P) :
    fpMul (fe51ToFp pt.X) (fpInv (fe51ToFp pt.Z)) = P.x ∧
    fpMul (fe51ToFp pt.Y) (fpInv (fe51ToFp pt.Z)) = P.y := by
  rcases hV with ⟨_, hon, hZ_ne, hX, hY, _⟩
  have hZm_ne : (fe51ToFp pt.Z) % p25519 ≠ 0 := by rw [fe51ToFp_mod_p]; exact hZ_ne
  have hx_lt : P.x < p25519 := edOnCurve_x_lt hon
  have hy_lt : P.y < p25519 := edOnCurve_y_lt hon
  constructor
  · rw [← hX, fpMul_assoc, fpMul_fpInv_cancel hZm_ne, fpMul_one, Nat.mod_eq_of_lt hx_lt]
  · rw [← hY, fpMul_assoc, fpMul_fpInv_cancel hZm_ne, fpMul_one, Nat.mod_eq_of_lt hy_lt]

theorem ed51Valid_to_montgomery {pt : Ed51Point} {P : EdPoint} (hV : Ed51Valid pt P) :
    fpMul (fpAdd (fe51ToFp pt.Y) (fe51ToFp pt.Z))
      (fpInv (fpSub (fe51ToFp pt.Z) (fe51ToFp pt.Y))) = edToMontU P := by
  rcases hV with ⟨_, _hon, hZ_ne, _hX, hY, _⟩
  have hZm_ne : (fe51ToFp pt.Z) % p25519 ≠ 0 := by rw [fe51ToFp_mod_p]; exact hZ_ne
  have hAdd : fpAdd (fe51ToFp pt.Y) (fe51ToFp pt.Z) = fpMul (fpAdd 1 P.y) (fe51ToFp pt.Z) := by
    apply Fp.eq_of_ofNat_eq (fpAdd_lt _ _) (fpMul_lt _ _)
    have hYfp := congrArg Fp.ofNat hY
    simp only [Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_one] at hYfp ⊢
    grind
  have hSub : fpSub (fe51ToFp pt.Z) (fe51ToFp pt.Y) = fpMul (fpSub 1 P.y) (fe51ToFp pt.Z) := by
    apply Fp.eq_of_ofNat_eq (fpSub_lt _ _) (fpMul_lt _ _)
    have hYfp := congrArg Fp.ofNat hY
    simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_one] at hYfp ⊢
    grind
  rw [hAdd, hSub, fpInv_fpMul]
  unfold edToMontU
  apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fpMul_lt _ _)
  have hZinv := congrArg Fp.ofNat (fpMul_fpInv_cancel hZm_ne)
  simp only [Fp.ofNat_fpMul, Fp.ofNat_one] at hZinv ⊢
  grind

theorem ed51Valid_neg {pt : Ed51Point} {P : EdPoint} (hV : Ed51Valid pt P) :
    Ed51Valid ⟨fe51Neg pt.X, pt.Y, pt.Z, fe51Neg pt.T⟩ (edNeg P) := by
  rcases hV with ⟨⟨hXt, hYt, hZt, hTt⟩, hon, hZ_ne, hX, hY, hT⟩
  rcases fe51Neg_props hXt.toWide with ⟨hnXt, hnXfp⟩
  rcases fe51Neg_props hTt.toWide with ⟨hnTt, hnTfp⟩
  refine ⟨⟨hnXt, hYt, hZt, hnTt⟩, edOnCurve_edNeg hon, hZ_ne, ?_, ?_, ?_⟩
  · dsimp only [edNeg]; rw [hnXfp, ← hX, fpNeg_fpMul]
  · dsimp only [edNeg]; rw [Nat.mod_eq_of_lt (edOnCurve_y_lt hon)]; exact hY
  · dsimp only [edNeg]; rw [Nat.mod_eq_of_lt (edOnCurve_y_lt hon), hnTfp, ← hT, fpNeg_fpMul, fpNeg_fpMul]

theorem ed51Valid_ct_eq {ptA ptB : Ed51Point} {P Q : EdPoint}
    (hVA : Ed51Valid ptA P) (hVB : Ed51Valid ptB Q) :
    ((natToLeBytes 32 (fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z)) ==
      natToLeBytes 32 (fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z))) &&
     (natToLeBytes 32 (fpMul (fe51ToFp ptA.Y) (fe51ToFp ptB.Z)) ==
      natToLeBytes 32 (fpMul (fe51ToFp ptB.Y) (fe51ToFp ptA.Z)))) =
    decide (P = Q) := by
  rcases hVA with ⟨_, honA, hZA_ne, hXA, hYA, _⟩
  rcases hVB with ⟨_, honB, hZB_ne, hXB, hYB, _⟩
  rw [natToLeBytes_32_beq_iff (fpMul_lt _ _) (fpMul_lt _ _),
      natToLeBytes_32_beq_iff (fpMul_lt _ _) (fpMul_lt _ _)]
  have hZAm : (fe51ToFp ptA.Z) % p25519 ≠ 0 := by rw [fe51ToFp_mod_p]; exact hZA_ne
  have hZBm : (fe51ToFp ptB.Z) % p25519 ≠ 0 := by rw [fe51ToFp_mod_p]; exact hZB_ne
  have hZprod : (fpMul (fe51ToFp ptA.Z) (fe51ToFp ptB.Z)) % p25519 ≠ 0 := by
    rw [fpMul_mod_p]; intro h0
    rcases (fpMul_eq_zero_iff _ _).mp h0 with h1 | h2
    · exact hZAm h1
    · exact hZBm h2
  have hx_iff :
      (fpMul (fe51ToFp ptA.X) (fe51ToFp ptB.Z) = fpMul (fe51ToFp ptB.X) (fe51ToFp ptA.Z)) ↔
      P.x = Q.x := by
    rw [← hXA, ← hXB, fpMul_assoc P.x, fpMul_assoc Q.x, fpMul_comm (fe51ToFp ptB.Z) (fe51ToFp ptA.Z),
        fpMul_cancel_right hZprod,
        Nat.mod_eq_of_lt (edOnCurve_x_lt honA), Nat.mod_eq_of_lt (edOnCurve_x_lt honB)]
  have hy_iff :
      (fpMul (fe51ToFp ptA.Y) (fe51ToFp ptB.Z) = fpMul (fe51ToFp ptB.Y) (fe51ToFp ptA.Z)) ↔
      P.y = Q.y := by
    rw [← hYA, ← hYB, fpMul_assoc P.y, fpMul_assoc Q.y, fpMul_comm (fe51ToFp ptB.Z) (fe51ToFp ptA.Z),
        fpMul_cancel_right hZprod,
        Nat.mod_eq_of_lt (edOnCurve_y_lt honA), Nat.mod_eq_of_lt (edOnCurve_y_lt honB)]
  have hPQ : P = Q ↔ P.x = Q.x ∧ P.y = Q.y :=
    ⟨fun h => ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨hx, hy⟩ => EdPoint.ext hx hy⟩
  by_cases hx : P.x = Q.x <;> by_cases hy : P.y = Q.y <;> simp [hx_iff, hy_iff, hPQ, hx, hy]

/-- Byte-31 sign-bit OR identity for `EdwardsPoint::compress`. -/
theorem compress_set_sign_eq_encodeEd {P : EdPoint} (hon : edOnCurve P = true)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hY :
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
      natToLeBytes 32 P.y) :
    let sign8 : BitVec 8 := if P.x % 2 == 1 then 0x80#8 else 0x00#8
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30,
     b31 ||| sign8] = encodeEd P := by
  intro sign8
  have hx_lt : P.x < p25519 := edOnCurve_x_lt hon
  have hy_lt : P.y < p25519 := edOnCurve_y_lt hon
  have hy_255 : P.y < 2 ^ 255 := Nat.lt_trans hy_lt (by unfold p25519; decide)
  unfold encodeEd; dsimp only []
  rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt]
  let s := P.x % 2
  have hs_lt : s < 2 := Nat.mod_lt P.x (by omega)
  have hsplit : ∀ n : Nat,
      natToLeBytes 32 n = natToLeBytes 31 n ++ [BitVec.ofNat 8 ((n / 256 ^ 31) % 256)] := by
    intro n; unfold natToLeBytes; rw [List.range_succ, List.map_append, List.map_singleton]
  have hY32 :
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31] =
      natToLeBytes 31 P.y ++ [BitVec.ofNat 8 ((P.y / 256 ^ 31) % 256)] := by
    exact hY.trans (hsplit P.y)
  have hprefix :
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] =
      natToLeBytes 31 P.y ∧
      b31 = BitVec.ofNat 8 ((P.y / 256 ^ 31) % 256) := by
    have h1 := List.append_inj hY32 (by simp [natToLeBytes])
    exact ⟨h1.1, List.singleton_inj.mp h1.2⟩
  have h248 : (256 : Nat) ^ 31 = 2 ^ 248 := by decide
  have h255_eq : (2 : Nat) ^ 255 = 2 ^ 248 * 128 := by decide
  have hnat31_eq : natToLeBytes 31 (P.y + s * 2 ^ 255) = natToLeBytes 31 P.y := by
    apply List.ext_getElem (by simp [natToLeBytes])
    intro i hi1 _
    simp only [natToLeBytes, List.getElem_map, List.getElem_range]
    have hi31 : i < 31 := by simpa [natToLeBytes] using hi1
    have hdvd255 : 256 ^ 31 ∣ 2 ^ 255 := ⟨128, by decide⟩
    rcases Nat.dvd_trans (Nat.pow_dvd_pow 256 (by omega : i + 1 ≤ 31)) hdvd255 with ⟨k, hk⟩
    have hmul : P.y + s * 2 ^ 255 = P.y + (s * k * 256) * 256 ^ i := by rw [hk, Nat.pow_succ]; grind
    have hpos : 0 < 256 ^ i := Nat.pow_pos (by omega)
    rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
  rw [show [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30,
       b31 ||| sign8] =
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] ++
       [b31 ||| sign8] from rfl,
      hprefix.1, hprefix.2, hsplit (P.y + P.x % 2 * 2 ^ 255),
      show natToLeBytes 31 (P.y + P.x % 2 * 2 ^ 255) = natToLeBytes 31 P.y from hnat31_eq]
  congr 2
  have hy_top_lt : P.y / 256 ^ 31 < 128 := by rw [h248]; rw [h255_eq] at hy_255; omega
  have hpos248 : 0 < 2 ^ 248 := Nat.two_pow_pos 248
  have htop_add : (P.y + P.x % 2 * 2 ^ 255) / 256 ^ 31 = P.y / 256 ^ 31 + s * 128 := by
    change (P.y + s * 2 ^ 255) / 256 ^ 31 = P.y / 256 ^ 31 + s * 128
    have hm : P.y + s * 2 ^ 255 = P.y + (s * 128) * 2 ^ 248 := by rw [h255_eq]; grind
    rw [h248, hm, Nat.add_mul_div_right _ _ hpos248]
  rw [htop_add]
  dsimp only [sign8, s]
  generalize P.y / 256 ^ 31 = top at hy_top_lt ⊢
  rcases (by omega : P.x % 2 = 0 ∨ P.x % 2 = 1) with hs0 | hs1
  · simp only [hs0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul,
      Nat.add_zero, BitVec.or_zero]
  · simp only [hs1, beq_self_eq_true, ↓reduceIte, Nat.one_mul]
    revert top; decide

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath
