/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.MathSpec.Curve25519
public import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational -- proof-setup: allow-public-import
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards

/-!
# Algebraic Equivalence Proofs for Curve25519 / Ed25519 / X25519 (`SpecLemmas.MathSpec.Curve25519`)

Proves exact equational equivalences between the raw-`Nat` Curve25519 / X25519 specifications
(`LibsignalBinary/Specifications/Curve25519.lean`,
`LibsignalBinary/Specifications/CryptoGames/DH/X25519.lean`) and the declarative Mathlib
`ZMod (2^255 - 19)` specification (`LibsignalBinary/Specifications/MathSpec/Curve25519.lean`):
1. Certified `Nat.Prime p25519` and `Fact (Nat.Prime p25519)` derived from Pocklington primality;
2. Exact algebraic identities for the 77-digit literals `edD = -121665 / 121666`,
   `edBasepoint.y = 4 / 5`, `a24 = (486662 - 2) / 4`, and `sqrtM1^2 = -1`;
3. Exact homomorphic agreement for all `fpAdd`, `fpSub`, `fpNeg`, `fpMul`, `fpSq`, `fpPow`, `fpInv`;
4. Exact agreement of twisted Edwards operations (`edOnCurve`, `edZero`, `edNeg`, `edAdd`, `edSmul`)
   with `EdAffine.{OnCurve, zero, neg, add, smul}`;
5. Exact agreement of the 255-step Montgomery ladder `CryptoGames.RFC7748.x25519Ladder` with
   `x25519LadderAlg` over `ZMod (2^255 - 19)`, plus the Kummer-line birational identity.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.SpecLemmas.MathSpec.Curve25519

open VerifiedLibraries.Common (
  p25519 modPowLoop modPow fpAdd fpSub fpNeg fpMul fpSq fpPow fpInv sqrtM1 edD EdPoint
  edZero edBasepoint edOnCurve edAdd edNeg edSmul
)
open CryptoGames.RFC7748 (
  MontProjPoint montDiffAddAndDouble montLadderLoop x25519Ladder
)
open CryptoVerification.MathSpec.Curve25519 (
  Fp EdAffine toEdAffine MontProj montDiffAddAndDoubleAlg montLadderLoopAlg x25519LadderAlg
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field (
  p25519_prime p25519_pos fpMul_eq_mul_mod fpSq_eq_pow2_mod
  fpInv_zero fpMul_fpInv_cancel fpSq_sqrtM1_eq_fpNeg_one
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edNatSmul edSmul_eq_edNatSmul
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Ladder_edToMontU
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational (
  edToMontU
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards (
  edNatSmul_zero edNatSmul_succ
)

/-! ## 1. Certified `Nat.Prime p25519` and `Field Fp` -/

theorem natPrime_p25519 : Nat.Prime p25519 :=
  Nat.prime_def.mpr p25519_prime

instance instFactPrimeP25519 : Fact (Nat.Prime p25519) :=
  ⟨natPrime_p25519⟩

/-! ## 2. Exact Field Operation Bridges (`Nat` mod `p25519` ↔ `ZMod p25519`) -/

private theorem natCast_mod_p25519 (a : Nat) : ((a % p25519 : Nat) : Fp) = (a : Fp) :=
  ZMod.natCast_mod a p25519

theorem fpAdd_cast (a b : Nat) : ((fpAdd a b : Nat) : Fp) = (a : Fp) + (b : Fp) := by
  unfold fpAdd
  rw [natCast_mod_p25519, Nat.cast_add]

theorem fpNeg_cast (a : Nat) : ((fpNeg a : Nat) : Fp) = -(a : Fp) := by
  unfold fpNeg
  have hle : a % p25519 ≤ p25519 := Nat.le_of_lt (Nat.mod_lt a p25519_pos)
  rw [natCast_mod_p25519, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, natCast_mod_p25519]

theorem fpSub_cast (a b : Nat) : ((fpSub a b : Nat) : Fp) = (a : Fp) - (b : Fp) := by
  unfold fpSub
  have hle : b % p25519 ≤ p25519 := Nat.le_of_lt (Nat.mod_lt b p25519_pos)
  rw [natCast_mod_p25519, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    add_zero, natCast_mod_p25519]

theorem fpMul_cast (a b : Nat) : ((fpMul a b : Nat) : Fp) = (a : Fp) * (b : Fp) := by
  rw [fpMul_eq_mul_mod, natCast_mod_p25519, Nat.cast_mul]

theorem fpSq_cast (a : Nat) : ((fpSq a : Nat) : Fp) = (a : Fp) ^ 2 := by
  rw [fpSq_eq_pow2_mod, natCast_mod_p25519, Nat.cast_pow]

private theorem modPowLoop_cast :
    ∀ (fuel b e acc : Nat), e < 2 ^ fuel →
      ((modPowLoop fuel b e p25519 acc : Nat) : Fp) = (acc : Fp) * (b : Fp) ^ e
  | 0, b, e, acc, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowLoop]
  | fuel + 1, b, e, acc, he => by
    unfold modPowLoop
    by_cases h0 : e == 0
    · have he0 : e = 0 := beq_iff_eq.mp h0
      subst he0
      simp
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at he; omega
      rw [modPowLoop_cast fuel _ (e / 2) _ hdiv, natCast_mod_p25519, Nat.cast_mul]
      by_cases hodd : e % 2 == 1
      · have hrem : e % 2 = 1 := beq_iff_eq.mp hodd
        simp only [hodd, ↓reduceIte, natCast_mod_p25519, Nat.cast_mul]
        have heq : 2 * (e / 2) + 1 = e := by omega
        calc ((acc : Fp) * (b : Fp)) * ((b : Fp) * (b : Fp)) ^ (e / 2)
            = (acc : Fp) * ((b : Fp) ^ (2 * (e / 2) + 1)) := by
              rw [pow_succ, pow_mul, sq]; ring
          _ = (acc : Fp) * (b : Fp) ^ e := by rw [heq]
      · have hrem : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h)
          omega
        simp only [hodd, Bool.false_eq_true, ↓reduceIte]
        have heq : 2 * (e / 2) = e := by omega
        calc (acc : Fp) * ((b : Fp) * (b : Fp)) ^ (e / 2)
            = (acc : Fp) * (b : Fp) ^ (2 * (e / 2)) := by
              rw [pow_mul, sq]
          _ = (acc : Fp) * (b : Fp) ^ e := by rw [heq]

theorem fpPow_cast (a e : Nat) (he : e < 2 ^ 256) :
    ((fpPow a e : Nat) : Fp) = (a : Fp) ^ e := by
  unfold fpPow modPow
  rw [modPowLoop_cast 256 (a % p25519) e 1 he,
    natCast_mod_p25519, Nat.cast_one, one_mul]

theorem fpInv_cast (a : Nat) : ((fpInv a : Nat) : Fp) = (a : Fp)⁻¹ := by
  by_cases ha : a % p25519 = 0
  · have ha0 : (a : Fp) = 0 := by rw [← natCast_mod_p25519, ha]; rfl
    have hinv0 : fpInv a = 0 := by
      have hmod : fpInv a = fpInv (a % p25519) := by
        unfold fpInv fpPow modPow
        rw [Nat.mod_mod]
      rw [hmod, ha, fpInv_zero]
    rw [hinv0, ha0, Nat.cast_zero, inv_zero]
  · have ha_ne : (a : Fp) ≠ 0 := by
      intro h0
      have hdvd : p25519 ∣ a := (ZMod.natCast_eq_zero_iff a p25519).mp h0
      exact ha (Nat.mod_eq_zero_of_dvd hdvd)
    have hmul : (a : Fp) * ((fpInv a : Nat) : Fp) = 1 := by
      rw [← fpMul_cast, fpMul_fpInv_cancel ha, Nat.cast_one]
    calc ((fpInv a : Nat) : Fp)
        = (a : Fp)⁻¹ * ((a : Fp) * ((fpInv a : Nat) : Fp)) := by
          rw [← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]
      _ = (a : Fp)⁻¹ := by rw [hmul, mul_one]

/-! ## 3. Exact Algebraic Constant Identities -/

theorem edD_cast_eq : ((edD : Nat) : Fp) = CryptoVerification.MathSpec.Curve25519.edD := by
  unfold CryptoVerification.MathSpec.Curve25519.edD
  have hne : (121666 : Fp) ≠ 0 := by
    intro h0
    have hdvd : p25519 ∣ 121666 := (ZMod.natCast_eq_zero_iff 121666 p25519).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    revert hle; unfold p25519; decide
  have hmul : ((edD : Nat) : Fp) * (121666 : Fp) = -(121665 : Fp) := by
    have hadd : ((edD * 121666 + 121665) % p25519) = 0 := by unfold edD p25519; decide
    have h0 : (((edD * 121666 + 121665 : Nat) : Fp)) = 0 := by
      rw [← natCast_mod_p25519, hadd]; rfl
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  calc ((edD : Nat) : Fp)
      = ((edD : Nat) : Fp) * (121666 : Fp) * (121666 : Fp)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    _ = -(121665 : Fp) * (121666 : Fp)⁻¹ := by rw [hmul]

theorem edBaseY_cast_eq :
    ((edBasepoint.y : Nat) : Fp) = CryptoVerification.MathSpec.Curve25519.edBaseY := by
  unfold CryptoVerification.MathSpec.Curve25519.edBaseY
  have hne : (5 : Fp) ≠ 0 := by
    intro h0
    have hdvd : p25519 ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p25519).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    revert hle; unfold p25519; decide
  have hmul : ((edBasepoint.y : Nat) : Fp) * (5 : Fp) = (4 : Fp) := by
    have hmod : (edBasepoint.y * 5) % p25519 = 4 := by unfold edBasepoint p25519; decide
    have h0 : (((edBasepoint.y * 5 : Nat) : Fp)) = (4 : Fp) := by
      rw [← natCast_mod_p25519, hmod]; rfl
    simpa using h0
  calc ((edBasepoint.y : Nat) : Fp)
      = ((edBasepoint.y : Nat) : Fp) * (5 : Fp) * (5 : Fp)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    _ = (4 : Fp) * (5 : Fp)⁻¹ := by rw [hmul]

theorem a24_cast_eq :
    ((CryptoGames.RFC7748.a24 : Nat) : Fp) = CryptoVerification.MathSpec.Curve25519.a24 := by
  unfold CryptoGames.RFC7748.a24 CryptoVerification.MathSpec.Curve25519.a24
  have hne : (4 : Fp) ≠ 0 := by
    intro h0
    have hdvd : p25519 ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p25519).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    revert hle; unfold p25519; decide
  have hmul : (121665 : Fp) * (4 : Fp) = (486662 : Fp) - 2 := by norm_num
  calc (121665 : Fp)
      = (121665 : Fp) * (4 : Fp) * (4 : Fp)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    _ = ((486662 : Fp) - 2) * (4 : Fp)⁻¹ := by rw [hmul]

theorem sqrtM1_cast_sq : ((sqrtM1 : Nat) : Fp) ^ 2 = -1 := by
  rw [← fpSq_cast, fpSq_sqrtM1_eq_fpNeg_one, fpNeg_cast, Nat.cast_one]

/-! ## 4. Twisted Edwards Curve & Scalar Multiplication Bridges -/

theorem edOnCurve_toEdAffine {P : EdPoint} (hP : edOnCurve P = true) :
    (toEdAffine P).OnCurve := by
  unfold edOnCurve at hP
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
  unfold EdAffine.OnCurve toEdAffine
  have hEq : ((fpAdd (fpNeg (fpSq P.x)) (fpSq P.y) : Nat) : Fp) =
      ((fpAdd 1 (fpMul edD (fpMul (fpSq P.x) (fpSq P.y))) : Nat) : Fp) :=
    congrArg (fun n : Nat => (n : Fp)) hP.2
  rw [fpAdd_cast, fpNeg_cast, fpSq_cast, fpSq_cast, fpAdd_cast, Nat.cast_one, fpMul_cast,
    fpMul_cast, fpSq_cast, fpSq_cast, edD_cast_eq] at hEq
  linear_combination hEq

theorem toEdAffine_edZero : toEdAffine edZero = EdAffine.zero := rfl

theorem toEdAffine_edNeg (P : EdPoint) : toEdAffine (edNeg P) = (toEdAffine P).neg := by
  unfold toEdAffine edNeg EdAffine.neg
  simp [fpNeg_cast]

theorem toEdAffine_edAdd (P Q : EdPoint) :
    toEdAffine (edAdd P Q) = EdAffine.add (toEdAffine P) (toEdAffine Q) := by
  unfold toEdAffine edAdd EdAffine.add
  dsimp only
  simp only [fpMul_cast, fpAdd_cast, fpSub_cast, fpInv_cast, edD_cast_eq, Nat.cast_one]
  have ht : CryptoVerification.MathSpec.Curve25519.edD * ((P.x : Fp) * (Q.x : Fp) * ((P.y : Fp) * (Q.y : Fp))) =
      CryptoVerification.MathSpec.Curve25519.edD * (P.x : Fp) * (Q.x : Fp) * (P.y : Fp) * (Q.y : Fp) := by
    ring
  rw [ht]

private theorem toEdAffine_edNatSmul (n : Nat) (P : EdPoint) :
    toEdAffine (edNatSmul n P) = EdAffine.smul n (toEdAffine P) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change toEdAffine (edAdd P (edNatSmul k P)) =
      EdAffine.add (toEdAffine P) (EdAffine.smul k (toEdAffine P))
    rw [toEdAffine_edAdd, ih]

theorem toEdAffine_edSmul {k : Nat} {P : EdPoint} (hk : k < 2 ^ 256) (hP : edOnCurve P = true) :
    toEdAffine (edSmul k P) = EdAffine.smul k (toEdAffine P) := by
  rw [edSmul_eq_edNatSmul hk hP]
  exact toEdAffine_edNatSmul k P

/-! ## 5. X25519 Montgomery Ladder & Birational Kummer-Line Bridges -/

/-- Projection from raw-`Nat` `MontProjPoint` to `ZMod (2^255 - 19)` `MontProj`. -/
@[expose] def toMontProj (p : MontProjPoint) : MontProj :=
  ⟨(p.U : Fp), (p.W : Fp)⟩

theorem montDiffAddAndDouble_cast (u1 : Nat) (p2 p3 : MontProjPoint) :
    let res := montDiffAddAndDouble u1 p2 p3
    (toMontProj res.1, toMontProj res.2) =
      montDiffAddAndDoubleAlg (u1 : Fp) (toMontProj p2) (toMontProj p3) := by
  unfold montDiffAddAndDouble montDiffAddAndDoubleAlg toMontProj
  dsimp only
  simp only [fpAdd_cast, fpSub_cast, fpMul_cast, fpSq_cast, a24_cast_eq]

theorem montLadderLoop_cast :
    ∀ (steps k u1 : Nat) (p2 p3 : MontProjPoint),
      toMontProj (montLadderLoop steps k u1 p2 p3) =
        montLadderLoopAlg steps k (u1 : Fp) (toMontProj p2) (toMontProj p3)
  | 0, _, _, _, _ => rfl
  | i + 1, k, u1, p2, p3 => by
    unfold montLadderLoop montLadderLoopAlg
    dsimp only
    have hbit : ((k >>> i) &&& 1) = k / 2 ^ i % 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rw [hbit]
    by_cases hb : (k / 2 ^ i % 2 == 1) = true
    · simp only [hb, ↓reduceIte]
      have hstep := montDiffAddAndDouble_cast u1 p3 p2
      dsimp only at hstep
      have h1 : toMontProj (montDiffAddAndDouble u1 p3 p2).1 =
          (montDiffAddAndDoubleAlg (u1 : Fp) (toMontProj p3) (toMontProj p2)).1 :=
        congrArg Prod.fst hstep
      have h2 : toMontProj (montDiffAddAndDouble u1 p3 p2).2 =
          (montDiffAddAndDoubleAlg (u1 : Fp) (toMontProj p3) (toMontProj p2)).2 :=
        congrArg Prod.snd hstep
      rw [montLadderLoop_cast i k u1 _ _, h1, h2]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hstep := montDiffAddAndDouble_cast u1 p2 p3
      dsimp only at hstep
      have h1 : toMontProj (montDiffAddAndDouble u1 p2 p3).1 =
          (montDiffAddAndDoubleAlg (u1 : Fp) (toMontProj p2) (toMontProj p3)).1 :=
        congrArg Prod.fst hstep
      have h2 : toMontProj (montDiffAddAndDouble u1 p2 p3).2 =
          (montDiffAddAndDoubleAlg (u1 : Fp) (toMontProj p2) (toMontProj p3)).2 :=
        congrArg Prod.snd hstep
      rw [montLadderLoop_cast i k u1 _ _, h1, h2]

/-- Exact equivalence between bit-exact `CryptoGames.RFC7748.x25519Ladder` and declarative
`ZMod (2^255 - 19)` `x25519LadderAlg`. -/
theorem x25519Ladder_cast (k u : Nat) :
    ((x25519Ladder k u : Nat) : Fp) = x25519LadderAlg k (u : Fp) := by
  unfold x25519Ladder x25519LadderAlg
  dsimp only
  rw [fpMul_cast, fpInv_cast]
  have hloop := montLadderLoop_cast 255 k (u % p25519) ⟨1, 0⟩ ⟨u % p25519, 1⟩
  have hu : ((u % p25519 : Nat) : Fp) = (u : Fp) := natCast_mod_p25519 u
  have hU := congrArg MontProj.U hloop
  have hW := congrArg MontProj.W hloop
  dsimp only [toMontProj] at hU hW
  rw [hU, hW, hu]
  rfl

theorem edToMontU_cast (P : EdPoint) :
    ((edToMontU P : Nat) : Fp) = (toEdAffine P).toMontU := by
  unfold edToMontU EdAffine.toMontU toEdAffine
  simp only [fpMul_cast, fpAdd_cast, fpSub_cast, fpInv_cast, Nat.cast_one]

/-- Algebraic Kummer-line identity: on every curve point `P`, `x25519LadderAlg k` agrees with
twisted Edwards scalar multiplication `[k]P` pushed forward along $(x, y) \mapsto (1+y)/(1-y)$. -/
theorem x25519LadderAlg_edToMontU {k : Nat} {P : EdPoint}
    (hk : k < 2 ^ 255) (hP : edOnCurve P = true) :
    x25519LadderAlg k (toEdAffine P).toMontU =
      (EdAffine.smul k (toEdAffine P)).toMontU := by
  rw [← edToMontU_cast P, ← x25519Ladder_cast k (edToMontU P),
    x25519Ladder_edToMontU hk hP, edToMontU_cast]
  have hsmul : toEdAffine (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul k P) =
      EdAffine.smul k (toEdAffine P) := by
    induction k with
    | zero =>
      rw [edNatSmul_zero]
      rfl
    | succ m ih =>
      rw [edNatSmul_succ]
      change toEdAffine (edAdd P _) = EdAffine.add (toEdAffine P) (EdAffine.smul m (toEdAffine P))
      rw [toEdAffine_edAdd, ih (by omega)]
  rw [hsmul]

end LibsignalBinary.Proofs.SpecLemmas.MathSpec.Curve25519
