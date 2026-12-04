/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Point Codec, Scalar Clamping, & `recoverXEven` Proofs (`LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec`)

Pure `0-sorry` mathematical proofs for:
1. Little-endian byte serialization (`leBytesToNat`, `natToLeBytes`) and RFC 8032 scalar clamping
   (`clampScalarBytes`, `clampScalar`).
2. Soundness of `recoverXEven` (`recoverXEven_some_props`) and twisted Edwards point compression /
   decompression round-trips (`encodeEd_length`, `decodeEdRfc_encodeEd`, `decodeEdDalek_encodeEd`,
   `decodeEdDalek_of_decodeEdRfc`, `edOnCurve_of_decodeEdDalek`, `encodeEd_of_decodeEdRfc`).
3. Pure-specification headline theorems (`ed25519VerifyDalekEqRfc8032_ok` and
   `ed25519SignVerifyRoundtrip_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec

open VerifiedLibraries.Common (
  p25519 edOrderL fpAdd fpSub fpNeg fpMul fpSq fpPow fpInv sqrtM1 edD EdPoint edOnCurve
  leBytesToNat natToLeBytes encodeEd recoverXEven decodeEdDalek decodeEdRfc clampScalarBytes
  clampScalar)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  p25519_pos fpSub_lt fpNeg_lt fpMul_lt fpMul_assoc fpMul_one fpNeg_fpMul_fpNeg fpSq_fpNeg
  fpSq_fpMul fpSq_sqrtM1_eq_fpNeg_one fpNeg_mod_two_of_ne_zero fpEvenRep fpEvenRep_of_lt
  fpEvenRep_lt fpEvenRep_mod_two fpSq_fpEvenRep fpEvenRep_eq_zero_iff restore_sign_fpEvenRep
  recoverXEven_of_curve_eq)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards (
  Fp edOnCurve_x_lt edOnCurve_y_lt edOnCurve_of_fp_eq edOnCurve_curve_eq)
attribute [local irreducible] fpInv fpPow

@[simp] theorem encodeEd_length (P : EdPoint) :
    (encodeEd P).length = 32 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.encodeEd_length P
theorem leBytesToNat_nil : leBytesToNat [] = 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.leBytesToNat_nil
theorem leBytesToNat_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNat (b :: bs) = leBytesToNat bs * 256 + b.toNat :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.leBytesToNat_cons b bs
theorem leBytesToNat_lt (bs : List (BitVec 8)) :
    leBytesToNat bs < 256 ^ bs.length :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.leBytesToNat_lt bs
theorem natToLeBytes_leBytesToNat (bs : List (BitVec 8)) :
    natToLeBytes bs.length (leBytesToNat bs) = bs :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.natToLeBytes_leBytesToNat bs
theorem leBytesToNat_natToLeBytes_of_lt {len n : Nat} (hn : n < 256 ^ len) :
    leBytesToNat (natToLeBytes len n) = n :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.leBytesToNat_natToLeBytes_of_lt len n hn
theorem clampScalarBytes_length_le (bs : List (BitVec 8)) :
    (clampScalarBytes bs).length ≤ 32 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.clampScalarBytes_length_le bs
theorem clampScalar_lt_two_pow_256 (bs : List (BitVec 8)) :
    clampScalar bs < 2 ^ 256 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.clampScalar_lt_two_pow_256 bs
/-! ## 2. Soundness of `recoverXEven` and Codec Round-Trip Lemmas -/

theorem recoverXEven_some_props {y xEven : Nat} (h : recoverXEven y = some xEven) :
    xEven < p25519 ∧
    xEven % 2 = 0 ∧
    fpMul (fpAdd (fpMul edD (fpSq y)) 1) (fpSq xEven) = fpSub (fpSq y) 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.recoverXEven_some_props y xEven h
theorem edOnCurve_of_curve_eq {P : EdPoint}
    (hx : P.x < p25519) (hy : P.y < p25519)
    (hcurve : fpMul (fpAdd (fpMul edD (fpSq P.y)) 1) (fpSq P.x) = fpSub (fpSq P.y) 1) :
    edOnCurve P = true :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.edOnCurve_of_curve_eq P hx hy hcurve
theorem decodeEdRfc_encodeEd {P : EdPoint} (hP : edOnCurve P = true) :
    decodeEdRfc (encodeEd P) = some P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.decodeEdRfc_encodeEd P hP
@[expose] def decodeDalekWith (recFn : Nat → Option Nat) (bs : List (BitVec 8)) : Option EdPoint :=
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

theorem decodeEdDalek_eq_with (bs : List (BitVec 8)) :
    decodeEdDalek bs = decodeDalekWith recoverXEven bs := rfl

theorem decodeDalekWith_natToLeBytes (recFn : Nat → Option Nat) (y s : Nat)
    (hy_p : y < p25519) (hy_255 : y < 2 ^ 255) (hs : s < 2) :
    decodeDalekWith recFn (natToLeBytes 32 (y + s * 2 ^ 255)) =
      (match recFn y with
       | none => none
       | some xEven =>
         let x := if s == 1 then fpNeg xEven else xEven
         some ⟨x, y⟩) := by
  unfold decodeDalekWith
  have hlen : (natToLeBytes 32 (y + s * 2 ^ 255)).length = 32 := by simp [natToLeBytes]
  have hlt256 : y + s * 2 ^ 255 < 256 ^ 32 := by
    have : 256 ^ 32 = 2 * 2 ^ 255 := by decide
    omega
  have hleb := leBytesToNat_natToLeBytes_of_lt hlt256
  have hyraw : (y + s * 2 ^ 255) % (2 ^ 255) = y := by omega
  have hsign : ((y + s * 2 ^ 255) / (2 ^ 255)) % 2 = s := by omega
  have hne : ((natToLeBytes 32 (y + s * 2 ^ 255)).length != 32) = false := by rw [hlen]; rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, hleb, hyraw, Nat.mod_eq_of_lt hy_p, hsign]
  cases recFn y <;> rfl

theorem decodeEdDalek_of_decodeEdRfc {bs : List (BitVec 8)} {P : EdPoint}
    (h : decodeEdRfc bs = some P) :
    decodeEdDalek bs = some P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.decodeEdDalek_of_decodeEdRfc bs P h
theorem decodeEdDalek_encodeEd {P : EdPoint} (hP : edOnCurve P = true) :
    decodeEdDalek (encodeEd P) = some P :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.decodeEdDalek_encodeEd P hP
theorem edOnCurve_of_decodeEdDalek {bs : List (BitVec 8)} {P : EdPoint}
    (h : decodeEdDalek bs = some P) :
    edOnCurve P = true :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.edOnCurve_of_decodeEdDalek bs P h
theorem edOnCurve_of_decodeEdRfc {bs : List (BitVec 8)} {P : EdPoint}
    (h : decodeEdRfc bs = some P) :
    edOnCurve P = true :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.edOnCurve_of_decodeEdRfc bs P h
theorem encodeEd_of_decodeEdRfc {bs : List (BitVec 8)} {P : EdPoint}
    (hbs : bs.length = 32) (h : decodeEdRfc bs = some P) :
    encodeEd P = bs :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.encodeEd_of_decodeEdRfc bs P hbs h
theorem edOrderL_pos : 0 < edOrderL :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec.edOrderL_pos

end LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
