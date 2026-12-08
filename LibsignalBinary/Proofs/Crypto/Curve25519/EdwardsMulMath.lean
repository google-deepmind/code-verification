/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Shared Algebra, Point Conversions, & Table Split Lemmas (`EdwardsMulMath`)

Provides `0-sorry` mathematical and separation-logic foundations for the Edwards scalar
multiplication proofs (`LibsignalBinary`):
1. `iterEdDouble_eq_edNatSmul` / `iterEdDouble_eq_edSmul` and the $\mathbb{Z}$-linear group
   homomorphism `edZSmul` (`edSignedSmul_eq_edZSmul`, `edZSmul_add`, `edZSmul_mul`, `edZSmul_edAdd`).
2. Odd/even radix-16 window decomposition (`oddRadix16Sum`, `evenRadix16Sum`,
   `radix16Eval_odd_even_split`) and binary NAF evaluation (`nafEval`).
3. `Completed51Point` / `Proj51Point` / `Ed51Point` coordinate conversion validity lemmas,
   fixed-stride `ptsTo` table indexing, scalar clamping byte identities, and `.rodata` helpers.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Reaches Entails emp
  ptsTo ptsToU64 ptsToU128 sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom RODataAtomLoaded
  roDataAtomLoaded_noRelocs dataAtomRealizesSlice_bounds
)
open VerifiedLibraries.Common (
  p25519 fpMul fpSq
  EdPoint edZero edOnCurve edNeg edAdd edSub edSmul edOrderL
  leBytesToNat clampScalarBytes clampScalar
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp fe51ToFp_lt fe51Zero fe51One
  fe51Zero_tight fe51One_tight fe51ToFp_zero fe51ToFp_one
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid
  Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq edSignedSmul iterEdDouble
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (
  radix16Eval
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  Fp edOnCurve_edZero edOnCurve_edNeg edOnCurve_edAdd
  edAdd_comm edAdd_edZero edAdd_edNeg_self edNeg_edZero edNeg_edNeg edNeg_edAdd
  edAdd_assoc
  edNatSmul edNatSmul_succ edOnCurve_edNatSmul edNatSmul_edZero edNatSmul_one
  edNatSmul_add edNatSmul_two edNatSmul_mul edNatSmul_edAdd edSmul_eq_edNatSmul
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  leBytesToNat_nil leBytesToNat_cons leBytesToNat_lt
)
open LibsignalBinary.Generated.Crypto (
  cst32Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)

/-! ## 1. `iterEdDouble` & $\mathbb{Z}$-Linear Group Homomorphism (`edZSmul`) -/

theorem edOnCurve_iterEdDouble (k : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    edOnCurve (iterEdDouble k P) = true := by
  induction k generalizing P with
  | zero => exact hP
  | succ k ih => exact ih (edOnCurve_edAdd hP hP)

theorem edAdd_iterEdDouble_self (m : Nat) (P : EdPoint) :
    edAdd (iterEdDouble m P) (iterEdDouble m P) = iterEdDouble (m + 1) P := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih => exact ih (edAdd P P)

theorem iterEdDouble_add (a b : Nat) (P : EdPoint) :
    iterEdDouble (a + b) P = iterEdDouble a (iterEdDouble b P) := by
  induction b generalizing P with
  | zero => simp [iterEdDouble]
  | succ b ih =>
    rw [Nat.add_succ, iterEdDouble, iterEdDouble, ih (edAdd P P)]

/-- Iterated point doubling equals Peano scalar multiplication by `2 ^ k`. -/
theorem iterEdDouble_eq_edNatSmul (k : Nat) {P : EdPoint} (hP : edOnCurve P = true) :
    iterEdDouble k P = edNatSmul (2 ^ k) P := by
  induction k generalizing P with
  | zero =>
    change P = edNatSmul 1 P
    exact (edNatSmul_one hP).symm
  | succ k ih =>
    rw [iterEdDouble, ih (edOnCurve_edAdd hP hP), ← edNatSmul_two hP,
        ← edNatSmul_mul (2 ^ k) 2 hP, Nat.pow_succ]

/-- Iterated point doubling equals `edSmul (2 ^ k) P` whenever `2 ^ k < 2 ^ 256`. -/
theorem iterEdDouble_eq_edSmul {k : Nat} {P : EdPoint}
    (hk : 2 ^ k < 2 ^ 256) (hP : edOnCurve P = true) :
    iterEdDouble k P = edSmul (2 ^ k) P := by
  rw [iterEdDouble_eq_edNatSmul k hP, edSmul_eq_edNatSmul hk hP]

/-- Unbounded $\mathbb{Z}$-linear scalar multiplication on `EdPoint`. -/
@[expose] def edZSmul (z : Int) (P : EdPoint) : EdPoint :=
  if z < 0 then edNeg (edNatSmul z.natAbs P) else edNatSmul z.natAbs P

theorem edOnCurve_edZSmul (z : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edOnCurve (edZSmul z P) = true := by
  unfold edZSmul
  split
  · exact edOnCurve_edNeg (edOnCurve_edNatSmul z.natAbs hP)
  · exact edOnCurve_edNatSmul z.natAbs hP

theorem edSignedSmul_eq_edZSmul {z : Int} {P : EdPoint}
    (hz : z.natAbs < 2 ^ 256) (hP : edOnCurve P = true) :
    edSignedSmul z P = edZSmul z P := by
  unfold edSignedSmul edZSmul
  rw [edSmul_eq_edNatSmul hz hP]

@[simp] theorem edZSmul_zero (P : EdPoint) : edZSmul 0 P = edZero := by
  simp [edZSmul]

theorem edZSmul_natCast (n : Nat) (P : EdPoint) :
    edZSmul (n : Int) P = edNatSmul n P := by
  unfold edZSmul
  have h : ¬ ((n : Int) < 0) := by omega
  simp [h]

theorem edZSmul_eq_edSmul {n : Nat} {P : EdPoint}
    (hn : n < 2 ^ 256) (hP : edOnCurve P = true) :
    edZSmul (n : Int) P = edSmul n P := by
  rw [edZSmul_natCast, edSmul_eq_edNatSmul hn hP]

theorem edZSmul_one {P : EdPoint} (hP : edOnCurve P = true) : edZSmul 1 P = P :=
  (edZSmul_natCast 1 P).trans (edNatSmul_one hP)

@[simp] theorem edZSmul_edZero (z : Int) : edZSmul z edZero = edZero := by
  unfold edZSmul
  split
  · rw [edNatSmul_edZero, edNeg_edZero]
  · rw [edNatSmul_edZero]

theorem edZSmul_neg (z : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edZSmul (-z) P = edNeg (edZSmul z P) := by
  unfold edZSmul
  by_cases hz : z < 0
  · have hpos : ¬ (-z < 0) := by omega
    simp only [hz, hpos, ↓reduceIte, Int.natAbs_neg]
    exact (edNeg_edNeg (edOnCurve_edNatSmul z.natAbs hP)).symm
  · by_cases hz0 : z = 0
    · subst hz0; simp [edNeg_edZero]
    · have hneg : -z < 0 := by omega
      simp only [hz, hneg, ↓reduceIte, Int.natAbs_neg]

theorem edNatSmul_edNeg (n : Nat) {P : EdPoint} (_hP : edOnCurve P = true) :
    edNatSmul n (edNeg P) = edNeg (edNatSmul n P) := by
  induction n with
  | zero => simp [edNeg_edZero]
  | succ k ih =>
    rw [edNatSmul_succ, edNatSmul_succ, ih, edNeg_edAdd]

private theorem edNatSmul_sub_ge {a b : Nat} {P : EdPoint}
    (hP : edOnCurve P = true) (hba : b ≤ a) :
    edAdd (edNatSmul a P) (edNeg (edNatSmul b P)) = edNatSmul (a - b) P := by
  have ha : a = (a - b) + b := by omega
  conv => lhs; lhs; rw [ha, edNatSmul_add (a - b) b hP]
  have hc1 := edOnCurve_edNatSmul (a - b) hP
  have hc2 := edOnCurve_edNatSmul b hP
  rw [edAdd_assoc hc1 hc2 (edOnCurve_edNeg hc2), edAdd_edNeg_self hc2, edAdd_edZero hc1]

private theorem edNatSmul_sub_le {a b : Nat} {P : EdPoint}
    (hP : edOnCurve P = true) (hab : a ≤ b) :
    edAdd (edNatSmul a P) (edNeg (edNatSmul b P)) = edNeg (edNatSmul (b - a) P) := by
  have hc1 := edOnCurve_edNatSmul a hP
  have h := edNatSmul_sub_ge hP hab
  have hneg := congrArg edNeg h
  rw [edNeg_edAdd, edNeg_edNeg hc1, edAdd_comm (edNeg (edNatSmul b P)) (edNatSmul a P)] at hneg
  exact hneg

theorem edZSmul_add (a b : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edZSmul (a + b) P = edAdd (edZSmul a P) (edZSmul b P) := by
  unfold edZSmul
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have hab : a + b < 0 := by omega
    have hna : (a + b).natAbs = a.natAbs + b.natAbs := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [hna, edNatSmul_add _ _ hP, edNeg_edAdd]
  · simp only [ha, hb, ↓reduceIte]
    by_cases hab : a + b < 0
    · have hle : b.natAbs ≤ a.natAbs := by omega
      have hna : (a + b).natAbs = a.natAbs - b.natAbs := by omega
      simp only [hab, ↓reduceIte]
      rw [hna, ← edNatSmul_sub_le hP hle, edAdd_comm]
    · have hle : a.natAbs ≤ b.natAbs := by omega
      have hna : (a + b).natAbs = b.natAbs - a.natAbs := by omega
      simp only [hab, ↓reduceIte]
      rw [hna, ← edNatSmul_sub_ge hP hle, edAdd_comm]
  · simp only [ha, hb, ↓reduceIte]
    by_cases hab : a + b < 0
    · have hle : a.natAbs ≤ b.natAbs := by omega
      have hna : (a + b).natAbs = b.natAbs - a.natAbs := by omega
      simp only [hab, ↓reduceIte]
      rw [hna, ← edNatSmul_sub_le hP hle]
    · have hle : b.natAbs ≤ a.natAbs := by omega
      have hna : (a + b).natAbs = a.natAbs - b.natAbs := by omega
      simp only [hab, ↓reduceIte]
      rw [hna, ← edNatSmul_sub_ge hP hle]
  · have hab : ¬ (a + b < 0) := by omega
    have hna : (a + b).natAbs = a.natAbs + b.natAbs := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [hna, edNatSmul_add _ _ hP]

theorem edZSmul_sub (a b : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edZSmul (a - b) P = edSub (edZSmul a P) (edZSmul b P) := by
  rw [Int.sub_eq_add_neg, edZSmul_add a (-b) hP, edZSmul_neg b hP]; rfl

theorem edZSmul_mul (a b : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edZSmul (a * b) P = edZSmul a (edZSmul b P) := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have hab : ¬ (a * b < 0) := by
      have hp : 0 < (-a) * (-b) := Int.mul_pos (by omega) (by omega)
      have heq : (-a) * (-b) = a * b := Int.neg_mul_neg a b
      omega
    unfold edZSmul
    simp only [ha, hb, hab, ↓reduceIte, Int.natAbs_mul]
    rw [edNatSmul_edNeg _ (edOnCurve_edNatSmul b.natAbs hP), ← edNatSmul_mul _ _ hP,
        edNeg_edNeg (edOnCurve_edNatSmul (a.natAbs * b.natAbs) hP)]
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · have hbpos : 0 < b := by omega
      have hab : a * b < 0 := Int.mul_neg_of_neg_of_pos ha hbpos
      unfold edZSmul
      simp only [ha, hb, hab, ↓reduceIte, Int.natAbs_mul]
      rw [edNatSmul_mul _ _ hP]
  · by_cases ha0 : a = 0
    · subst ha0; simp
    · have hapos : 0 < a := by omega
      have hab : a * b < 0 := Int.mul_neg_of_pos_of_neg hapos hb
      unfold edZSmul
      simp only [ha, hb, hab, ↓reduceIte, Int.natAbs_mul]
      rw [edNatSmul_edNeg _ (edOnCurve_edNatSmul b.natAbs hP), ← edNatSmul_mul _ _ hP]
  · have hab : ¬ (a * b < 0) := by
      have := Int.mul_nonneg (Int.not_lt.mp ha) (Int.not_lt.mp hb); omega
    unfold edZSmul
    simp only [ha, hb, hab, ↓reduceIte, Int.natAbs_mul]
    rw [edNatSmul_mul _ _ hP]

theorem edZSmul_edAdd (z : Int) {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true) :
    edZSmul z (edAdd P Q) = edAdd (edZSmul z P) (edZSmul z Q) := by
  unfold edZSmul
  split
  · rw [edNatSmul_edAdd z.natAbs hP hQ, edNeg_edAdd]
  · exact edNatSmul_edAdd z.natAbs hP hQ

theorem edZSmul_double (z : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    edAdd (edZSmul z P) (edZSmul z P) = edZSmul (2 * z) P := by
  rw [← edZSmul_add z z hP, show z + z = 2 * z by omega]

theorem iterEdDouble_edZSmul (k : Nat) (z : Int) {P : EdPoint} (hP : edOnCurve P = true) :
    iterEdDouble k (edZSmul z P) = edZSmul ((2 ^ k : Nat) * z) P := by
  rw [iterEdDouble_eq_edNatSmul k (edOnCurve_edZSmul z hP), ← edZSmul_natCast,
      ← edZSmul_mul _ _ hP]

/-! ## 2. Radix-16 Odd/Even Sums & Binary NAF Evaluation -/

/-- Partial odd-index sum $\sum_{i < m} d_{2i+1} \cdot 256^i$ for `EdwardsBasepointTable::mul_base`. -/
@[expose] def oddRadix16Sum (ds : List (BitVec 8)) : Nat → Int
  | 0 => 0
  | m + 1 => oddRadix16Sum ds m + (ds.getD (2 * m + 1) 0#8).toInt * (256 ^ m : Int)

/-- Partial even-index sum $\sum_{i < m} d_{2i} \cdot 256^i$ for `EdwardsBasepointTable::mul_base`. -/
@[expose] def evenRadix16Sum (ds : List (BitVec 8)) : Nat → Int
  | 0 => 0
  | m + 1 => evenRadix16Sum ds m + (ds.getD (2 * m) 0#8).toInt * (256 ^ m : Int)

theorem radix16Eval_append (xs ys : List (BitVec 8)) :
    radix16Eval (xs ++ ys) = radix16Eval xs + (16 ^ xs.length : Int) * radix16Eval ys := by
  induction xs with
  | nil => simp [radix16Eval]
  | cons d xs ih =>
    simp only [List.cons_append, List.length_cons, radix16Eval, ih, Int.pow_succ]
    rw [Int.mul_add, Int.mul_comm (16 ^ xs.length) 16, Int.mul_assoc]
    omega

private theorem take_two_succ_eq {α : Type} (xs : List α) (m : Nat) (dflt : α)
    (h : 2 * (m + 1) ≤ xs.length) :
    xs.take (2 * (m + 1)) = xs.take (2 * m) ++ [xs.getD (2 * m) dflt, xs.getD (2 * m + 1) dflt] := by
  have hm0 : 2 * m < xs.length := by omega
  have hm1 : 2 * m + 1 < xs.length := by omega
  have h1 : xs.take (2 * m + 1) = xs.take (2 * m) ++ [xs[2 * m]'hm0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hm0]; rfl
  have h2 : xs.take (2 * m + 2) = xs.take (2 * m + 1) ++ [xs[2 * m + 1]'hm1] := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hm1]; rfl
  have hg0 : xs.getD (2 * m) dflt = xs[2 * m]'hm0 := by
    simp [List.getD, List.getElem?_eq_getElem hm0]
  have hg1 : xs.getD (2 * m + 1) dflt = xs[2 * m + 1]'hm1 := by
    simp [List.getD, List.getElem?_eq_getElem hm1]
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, h2, h1, List.append_assoc, hg0, hg1]; rfl

private theorem pow16_two_mul (m : Nat) : ((16 : Int) ^ (2 * m)) = (256 : Int) ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Int.pow_add, Int.pow_succ, ih]
    rfl

theorem radix16Eval_take_odd_even (ds : List (BitVec 8)) (m : Nat) (h : 2 * m ≤ ds.length) :
    16 * oddRadix16Sum ds m + evenRadix16Sum ds m = radix16Eval (ds.take (2 * m)) := by
  induction m with
  | zero => simp [oddRadix16Sum, evenRadix16Sum, radix16Eval]
  | succ m ih =>
    rw [take_two_succ_eq ds m 0#8 h, radix16Eval_append]
    have hlen : (ds.take (2 * m)).length = 2 * m := List.length_take_of_le (by omega)
    rw [hlen, pow16_two_mul, oddRadix16Sum, evenRadix16Sum, ← ih (by omega)]
    simp only [radix16Eval]
    grind

theorem radix16Eval_odd_even_split (ds : List (BitVec 8)) (hlen : ds.length = 64) :
    16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 32 = radix16Eval ds := by
  have h := radix16Eval_take_odd_even ds 32 (by omega)
  rwa [show 2 * 32 = ds.length by omega, List.take_length] at h

/-- Evaluate a little-endian list of signed 8-bit NAF digits in base 2. -/
@[expose] def nafEval : List (BitVec 8) → Int
  | [] => 0
  | d :: ds => d.toInt + 2 * nafEval ds

theorem nafEval_replicate_zero (n : Nat) : nafEval (List.replicate n 0#8) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, nafEval, ih]

theorem nafEval_drop_all_zero (ds : List (BitVec 8)) (k : Nat)
    (hz : ∀ j, k ≤ j → j < ds.length → ds.getD j 0#8 = 0#8) :
    nafEval (ds.drop k) = 0 := by
  induction ds generalizing k with
  | nil => simp [nafEval]
  | cons d rest ih =>
    cases k with
    | zero =>
      have hd0 : d = 0#8 := by simpa [List.getD] using hz 0 (by omega) (by simp)
      have hrest : ∀ j, 0 ≤ j → j < rest.length → rest.getD j 0#8 = 0#8 := by
        intro j _ hj; simpa [List.getD] using hz (j + 1) (by omega) (by simp; omega)
      have h0 := ih 0 hrest
      simp only [List.drop_zero] at h0 ⊢
      simp [nafEval, hd0, h0]
    | succ k' =>
      have hrest : ∀ j, k' ≤ j → j < rest.length → rest.getD j 0#8 = 0#8 := by
        intro j hkj hj; simpa [List.getD] using hz (j + 1) (by omega) (by simp; omega)
      simpa using ih k' hrest

/-! ## 3. Coordinate Conversions (`Completed51Point` / `Proj51Point` / `Ed51Point`) -/

/-- Identity `Proj51Point` `(0, 1, 1)`. -/
@[expose] def fe51ProjZero : Proj51Point :=
  ⟨fe51Zero, fe51One, fe51One⟩

theorem fe51ProjZero_valid : Proj51Valid fe51ProjZero edZero := by
  refine ⟨⟨fe51Zero_tight, fe51One_tight, fe51One_tight⟩, edOnCurve_edZero, ?_, ?_, ?_⟩ <;>
    simp [fe51ProjZero, fe51ToFp_zero, fe51ToFp_one, edZero, fpMul, p25519]

theorem ed51Valid_to_proj51Valid {pt : Ed51Point} {P : EdPoint} (h : Ed51Valid pt P) :
    Proj51Valid ⟨pt.X, pt.Y, pt.Z⟩ P :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem fpMul_ne_zero {a b : Nat} (ha : a < p25519) (hb : b < p25519)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) : fpMul a b ≠ 0 := by
  have hp := Fp.mul_ne_zero (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (fun h => ha0 (congrArg Fp.val h)) (fun h => hb0 (congrArg Fp.val h))
  intro h0
  exact hp (Fp.ext h0)

private theorem fpMul_assoc (a b c : Nat) : fpMul (fpMul a b) c = fpMul a (fpMul b c) := by
  have h1 : fpMul (fpMul a b) c < p25519 := Nat.mod_lt _ (by decide)
  have h2 : fpMul a (fpMul b c) < p25519 := Nat.mod_lt _ (by decide)
  apply Fp.eq_of_ofNat_eq h1 h2
  rw [Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul, Fp.ofNat_fpMul]
  grind

private theorem fpMul_comm (a b : Nat) : fpMul a b = fpMul b a := by
  unfold fpMul; rw [Nat.mul_comm]

theorem completed51_as_proj51_valid {c : Completed51Point} {Q : EdPoint} {X' Y' Z' : Fe51}
    (hc : Completed51Valid c Q)
    (hXt : Fe51Tight X') (hX : fe51ToFp X' = fpMul (fe51ToFp c.X) (fe51ToFp c.T))
    (hYt : Fe51Tight Y') (hY : fe51ToFp Y' = fpMul (fe51ToFp c.Y) (fe51ToFp c.Z))
    (hZt : Fe51Tight Z') (hZ : fe51ToFp Z' = fpMul (fe51ToFp c.Z) (fe51ToFp c.T)) :
    Proj51Valid ⟨X', Y', Z'⟩ Q := by
  obtain ⟨_, hon, hZ0, hT0, hxZ, hyT⟩ := hc
  refine ⟨⟨hXt, hYt, hZt⟩, hon, ?_, ?_, ?_⟩
  · rw [hZ]
    exact fpMul_ne_zero (fe51ToFp_lt c.Z) (fe51ToFp_lt c.T) hZ0 hT0
  · dsimp only
    rw [hZ, hX, ← fpMul_assoc, hxZ]
  · dsimp only
    rw [hZ, hY, fpMul_comm (fe51ToFp c.Z) (fe51ToFp c.T), ← fpMul_assoc, hyT, fpMul_comm]

theorem completed51_as_ed51_valid {c : Completed51Point} {Q : EdPoint} {X' Y' Z' T' : Fe51}
    (hc : Completed51Valid c Q)
    (hXt : Fe51Tight X') (hX : fe51ToFp X' = fpMul (fe51ToFp c.X) (fe51ToFp c.T))
    (hYt : Fe51Tight Y') (hY : fe51ToFp Y' = fpMul (fe51ToFp c.Y) (fe51ToFp c.Z))
    (hZt : Fe51Tight Z') (hZ : fe51ToFp Z' = fpMul (fe51ToFp c.Z) (fe51ToFp c.T))
    (hTt : Fe51Tight T') (hT : fe51ToFp T' = fpMul (fe51ToFp c.X) (fe51ToFp c.Y)) :
    Ed51Valid ⟨X', Y', Z', T'⟩ Q := by
  have hp := completed51_as_proj51_valid hc hXt hX hYt hY hZt hZ
  obtain ⟨_, _, _, _, hxZ, hyT⟩ := hc
  refine ⟨⟨hXt, hYt, hZt, hTt⟩, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, ?_⟩
  dsimp only
  rw [hZ, hT, ← hxZ, ← hyT, fpMul_assoc Q.x Q.y _, ← fpMul_assoc Q.y (fe51ToFp c.Z) (fe51ToFp c.T),
      fpMul_comm Q.y (fe51ToFp c.Z), fpMul_assoc (fe51ToFp c.Z) Q.y (fe51ToFp c.T),
      ← fpMul_assoc Q.x (fe51ToFp c.Z) _]

theorem proj51_as_ed51_valid {p : Proj51Point} {Q : EdPoint} {X' Y' Z' T' : Fe51}
    (hp : Proj51Valid p Q)
    (hXt : Fe51Tight X') (hX : fe51ToFp X' = fpMul (fe51ToFp p.X) (fe51ToFp p.Z))
    (hYt : Fe51Tight Y') (hY : fe51ToFp Y' = fpMul (fe51ToFp p.Y) (fe51ToFp p.Z))
    (hZt : Fe51Tight Z') (hZ : fe51ToFp Z' = iterFpSq 1 (fe51ToFp p.Z))
    (hTt : Fe51Tight T') (hT : fe51ToFp T' = fpMul (fe51ToFp p.X) (fe51ToFp p.Y)) :
    Ed51Valid ⟨X', Y', Z', T'⟩ Q := by
  obtain ⟨_, hon, hZ0, hxZ, hyZ⟩ := hp
  have hZsq : fe51ToFp Z' = fpMul (fe51ToFp p.Z) (fe51ToFp p.Z) := by
    rw [hZ]; simp [iterFpSq, fpSq, fpMul]
  refine ⟨⟨hXt, hYt, hZt, hTt⟩, hon, ?_, ?_, ?_, ?_⟩
  · rw [hZsq]
    exact fpMul_ne_zero (fe51ToFp_lt p.Z) (fe51ToFp_lt p.Z) hZ0 hZ0
  · dsimp only; rw [hZsq, hX, ← fpMul_assoc, hxZ]
  · dsimp only; rw [hZsq, hY, ← fpMul_assoc, hyZ]
  · dsimp only
    rw [hZsq, hT, ← hxZ, ← hyZ, fpMul_assoc Q.x Q.y _,
        ← fpMul_assoc Q.y (fe51ToFp p.Z) (fe51ToFp p.Z),
        fpMul_comm Q.y (fe51ToFp p.Z), fpMul_assoc (fe51ToFp p.Z) Q.y (fe51ToFp p.Z),
        ← fpMul_assoc Q.x (fe51ToFp p.Z) _, fpMul_comm (fe51ToFp p.Z) Q.y]

/-! ## 4. Fixed-Stride `ptsTo` Field/Table Splits, Clamping, & `.rodata` Helpers -/

theorem ptsTo_proj51_fields (ptr : BitVec 64) (dq : Dfrac) (p : Proj51Point) :
    ptsTo ptr dq (proj51Bytes p) =
      (ptsTo ptr dq (fe51Bytes p.X) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes p.Y) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes p.Z)) := by
  dsimp only [proj51Bytes]
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]
  rfl

theorem ptsTo_ed51_fields (ptr : BitVec 64) (dq : Dfrac) (p : Ed51Point) :
    ptsTo ptr dq (ed51Bytes p) =
      (ptsTo ptr dq (fe51Bytes p.X) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes p.Y) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes p.Z) ∗
       ptsTo (ptr + 120#64) dq (fe51Bytes p.T)) := by
  dsimp only [ed51Bytes]
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]
  rfl

theorem ptsTo_completed51_fields (ptr : BitVec 64) (dq : Dfrac) (p : Completed51Point) :
    ptsTo ptr dq (completed51Bytes p) =
      (ptsTo ptr dq (fe51Bytes p.X) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes p.Y) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes p.Z) ∗
       ptsTo (ptr + 120#64) dq (fe51Bytes p.T)) := by
  dsimp only [completed51Bytes]
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  rw [AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]
  rfl

private theorem bv128_extract_lo (hi lo : BitVec 64) :
    (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  change (BitVec.extractLsb' 0 64 (hi ++ lo)).getLsbD i = lo.getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]

private theorem bv128_extract_hi (hi lo : BitVec 64) :
    (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  change (BitVec.extractLsb' 64 64 (hi ++ lo)).getLsbD i = hi.getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi64, show ¬(64 + i < 64) by omega]

theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
       ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq, AtomSep.ptsToU128_split64 ptr, AtomSep.ptsToU128_split64 (ptr + 16#64),
      bv128_extract_lo, bv128_extract_hi, bv128_extract_lo, bv128_extract_hi]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

theorem proj51Bytes_ptsToSimd_eq (ptr : BitVec 64) (dq : Dfrac) (p : Proj51Point) :
    ptsTo ptr dq (proj51Bytes p) =
      (ptsToU128 ptr dq (p.X.l1 ++ p.X.l0) ∗
       ptsToU128 (ptr + 16#64) dq (p.X.l3 ++ p.X.l2) ∗
       ptsToU128 (ptr + 32#64) dq (p.Y.l0 ++ p.X.l4) ∗
       ptsToU128 (ptr + 48#64) dq (p.Y.l2 ++ p.Y.l1) ∗
       ptsToU128 (ptr + 64#64) dq (p.Y.l4 ++ p.Y.l3) ∗
       ptsToU128 (ptr + 80#64) dq (p.Z.l1 ++ p.Z.l0) ∗
       ptsToU128 (ptr + 96#64) dq (p.Z.l3 ++ p.Z.l2) ∗
       ptsToU64 (ptr + 112#64) dq p.Z.l4) := by
  rw [ptsTo_proj51_fields, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq,
      AtomSep.ptsToU128_split64 ptr, AtomSep.ptsToU128_split64 (ptr + 16#64),
      AtomSep.ptsToU128_split64 (ptr + 32#64), AtomSep.ptsToU128_split64 (ptr + 48#64),
      AtomSep.ptsToU128_split64 (ptr + 64#64), AtomSep.ptsToU128_split64 (ptr + 80#64),
      AtomSep.ptsToU128_split64 (ptr + 96#64)]
  dsimp only [fe51PtsTo]
  simp only [bv128_extract_lo, bv128_extract_hi, BitVec.add_assoc]
  sep_perm

theorem ed51Bytes_ptsToSimd_eq (ptr : BitVec 64) (dq : Dfrac) (p : Ed51Point) :
    ptsTo ptr dq (ed51Bytes p) =
      (ptsToU128 ptr dq (p.X.l1 ++ p.X.l0) ∗
       ptsToU128 (ptr + 16#64) dq (p.X.l3 ++ p.X.l2) ∗
       ptsToU128 (ptr + 32#64) dq (p.Y.l0 ++ p.X.l4) ∗
       ptsToU128 (ptr + 48#64) dq (p.Y.l2 ++ p.Y.l1) ∗
       ptsToU128 (ptr + 64#64) dq (p.Y.l4 ++ p.Y.l3) ∗
       ptsToU128 (ptr + 80#64) dq (p.Z.l1 ++ p.Z.l0) ∗
       ptsToU128 (ptr + 96#64) dq (p.Z.l3 ++ p.Z.l2) ∗
       ptsToU128 (ptr + 112#64) dq (p.T.l0 ++ p.Z.l4) ∗
       ptsToU128 (ptr + 128#64) dq (p.T.l2 ++ p.T.l1) ∗
       ptsToU128 (ptr + 144#64) dq (p.T.l4 ++ p.T.l3)) := by
  rw [ptsTo_ed51_fields, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq,
      ptsTo_fe51Bytes_eq,
      AtomSep.ptsToU128_split64 ptr, AtomSep.ptsToU128_split64 (ptr + 16#64),
      AtomSep.ptsToU128_split64 (ptr + 32#64), AtomSep.ptsToU128_split64 (ptr + 48#64),
      AtomSep.ptsToU128_split64 (ptr + 64#64), AtomSep.ptsToU128_split64 (ptr + 80#64),
      AtomSep.ptsToU128_split64 (ptr + 96#64), AtomSep.ptsToU128_split64 (ptr + 112#64),
      AtomSep.ptsToU128_split64 (ptr + 128#64), AtomSep.ptsToU128_split64 (ptr + 144#64)]
  dsimp only [fe51PtsTo]
  simp only [bv128_extract_lo, bv128_extract_hi, BitVec.add_assoc]
  sep_perm

theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (sz : Nat)
    (hsz : ∀ x ∈ xs, (f x).length = sz) :
    (xs.flatMap f).length = xs.length * sz := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hsz x (List.mem_cons_self ..), ih (fun y hy => hsz y (List.mem_cons_of_mem _ hy)),
      Nat.succ_mul, Nat.add_comm]

/-- Split a fixed-stride `flatMap` buffer at index `i < xs.length` into prefix, entry `i`, and suffix. -/
theorem ptsTo_flatMap_split_at {α : Type} (base : BitVec 64) (dq : Dfrac)
    (xs : List α) (f : α → List (BitVec 8)) (dflt : α) (sz i : Nat)
    (hsz : ∀ x ∈ xs, (f x).length = sz)
    (hi : i < xs.length)
    (hbnd : base.toNat + xs.length * sz ≤ 2 ^ 64) :
    ptsTo base dq (xs.flatMap f) =
      (ptsTo base dq ((xs.take i).flatMap f) ∗
       ptsTo (base + BitVec.ofNat 64 (i * sz)) dq (f (xs.getD i dflt)) ∗
       ptsTo (base + BitVec.ofNat 64 ((i + 1) * sz)) dq ((xs.drop (i + 1)).flatMap f)) := by
  have hdecomp : xs = xs.take i ++ (xs.getD i dflt :: xs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i xs).symm
    have hdrop : xs.drop i = xs[i]'hi :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hgd : xs.getD i dflt = xs[i]'hi := by simp [List.getD, List.getElem?_eq_getElem hi]
    rw [hdrop, ← hgd] at h1; exact h1
  have hflat : xs.flatMap f =
      (xs.take i).flatMap f ++ (f (xs.getD i dflt) ++ (xs.drop (i + 1)).flatMap f) := by
    conv => lhs; rw [hdecomp]
    simp [List.flatMap_append]
  have hlen_take : ((xs.take i).flatMap f).length = i * sz := by
    rw [length_flatMap_const _ _ sz (fun x hx => hsz x (List.mem_of_mem_take hx)),
        List.length_take_of_le (by omega)]
  have hlen_i : (f (xs.getD i dflt)).length = sz := by
    have hgd : xs.getD i dflt = xs[i]'hi := by simp [List.getD, List.getElem?_eq_getElem hi]
    rw [hgd]; exact hsz _ (List.getElem_mem hi)
  have hlen_drop : ((xs.drop (i + 1)).flatMap f).length = (xs.length - (i + 1)) * sz := by
    rw [length_flatMap_const _ _ sz (fun x hx => hsz x (List.mem_of_mem_drop hx)), List.length_drop]
  have htot : i * sz + (sz + (xs.length - (i + 1)) * sz) = xs.length * sz := by
    have h1 : i + 1 + (xs.length - (i + 1)) = xs.length := by omega
    calc i * sz + (sz + (xs.length - (i + 1)) * sz)
      _ = (i + 1 + (xs.length - (i + 1))) * sz := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ = xs.length * sz := by rw [h1]
  rw [hflat, AtomSep.ptsTo_append (by rw [hlen_take, List.length_append, hlen_i, hlen_drop]; omega),
      AtomSep.ptsTo_append (by rw [hlen_take, hlen_i, hlen_drop] at *; omega)]
  rw [hlen_take, hlen_i]
  have haddr : base + BitVec.ofNat 64 (i * sz) + BitVec.ofNat 64 sz =
      base + BitVec.ofNat 64 ((i + 1) * sz) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.succ_mul]
    omega
  rw [haddr]

/-- Split a byte buffer `bs` at index `i < bs.length` to isolate `[bs.getD i 0#8]`. -/
theorem ptsTo_bytes_split_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (i : Nat)
    (hi : i < bs.length) (hbnd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take i) ∗
       ptsTo (base + BitVec.ofNat 64 i) dq [bs.getD i 0#8] ∗
       ptsTo (base + BitVec.ofNat 64 (i + 1)) dq (bs.drop (i + 1))) := by
  have hid : ∀ l : List (BitVec 8), l.flatMap (fun b => [b]) = l := by
    intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]
  have h := ptsTo_flatMap_split_at base dq bs (fun b => [b]) 0#8 1 i
    (fun _ _ => rfl) hi (by simpa using hbnd)
  simpa [hid, Nat.mul_one] using h

theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
  refine sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen))
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by simpa using pure_sepConj_intro_left hb.2 (Entails.rfl (P := emp)))

theorem with_roData_ptsTo {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    (atom : ObjDataAtom) {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 →
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 →
      Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢ (ctx ∗ RODataAtomLoaded atom pl ∗ R) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) ?_
    rw [sepConj_assoc]; exact sepConj_mono_right ctx (sepConj_mono_left R hro)
  refine Reaches.mono_pre hdup ?_
  have hb := roDataAtomLoaded_ptsTo_bounds (atom := atom) (pl := pl) hnorel hlen
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_left R hb)) ?_
  refine Reaches.mono_pre ?_
    (Reaches.pure_left (fun (⟨hal, hbnd⟩ :
      (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48) => hk hal hbnd))
  sep_perm

/-- Forget `ptsTo addr .full bs` into `ptsToUninit addr len` at the head of a `Reaches` precondition. -/
theorem reaches_forget_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {addr : BitVec 64} {bs : List (BitVec 8)} {len : Nat} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hlen : bs.length = len)
    (h : Reaches onExit pc (AtomSep.ptsToUninit addr len ∗ R) post) :
    Reaches onExit pc (ptsTo addr .full bs ∗ R) post := by
  subst hlen
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono (AtomSep.ptsTo_uninit_of_full addr bs) Entails.rfl)
      (AtomSep.bupd_frame_r (AtomSep.ptsToUninit addr bs.length) R))
    h

theorem lanon_0Atom_bytes_eq :
    lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.bytes = fe51Bytes fe51One := by decide

theorem cst32Atom_props :
    cst32Atom.bytes.length = 32 ∧
    leBytesToNat cst32Atom.bytes = edOrderL ∧
    edOrderL < 2 ^ 255 := by decide

theorem bv8_forall_256 (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ (hi : Fin 16) (lo : Fin 16), P (BitVec.ofNat 8 (hi.val * 16 + lo.val)))
    (b : BitVec 8) : P b := by
  have hb : b.toNat < 256 := b.isLt
  have heq : BitVec.ofNat 8 ((b.toNat / 16) * 16 + (b.toNat % 16)) = b := by
    rw [show (b.toNat / 16) * 16 + (b.toNat % 16) = b.toNat by omega]; simp
  rw [← heq]; exact h ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩

theorem list_len32_expand {α : Type} {bs : List α} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem leBytesToNat_append (xs ys : List (BitVec 8)) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + leBytesToNat ys * 256 ^ xs.length := by
  induction xs with
  | nil => simp [leBytesToNat_nil]
  | cons b xs ih =>
    simp only [List.cons_append, List.length_cons, leBytesToNat_cons, ih, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

private theorem bv8_clamp_b31_lt128 :
    ∀ b : BitVec 8, ((b &&& 0x7f#8) ||| 0x40#8).toNat < 128 :=
  bv8_forall_256 (fun b => ((b &&& 0x7f#8) ||| 0x40#8).toNat < 128) (by decide)

theorem clampScalarBytes_props {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    (clampScalarBytes bs).length = 32 ∧
    clampScalar bs = leBytesToNat (clampScalarBytes bs) ∧
    leBytesToNat (clampScalarBytes bs) < 2 ^ 255 := by
  have htake : bs.take 32 = bs := List.take_of_length_le (by omega)
  have hlen_out : (clampScalarBytes bs).length = 32 := by
    unfold clampScalarBytes
    simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop, hlen]
    omega
  refine ⟨hlen_out, by simp [clampScalar, htake], ?_⟩
  unfold clampScalarBytes
  let pref := [bs.getD 0 0#8 &&& 0xf8#8] ++ (bs.drop 1).take 30
  let b31 := ((bs.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8
  change leBytesToNat (pref ++ [b31]) < 2 ^ 255
  have hplen : pref.length = 31 := by
    simp only [pref, List.length_append, List.length_singleton, List.length_take, List.length_drop, hlen]
    omega
  rw [leBytesToNat_append pref [b31], hplen, leBytesToNat_cons, leBytesToNat_nil]
  have hplt : leBytesToNat pref < 256 ^ 31 := by rw [← hplen]; exact leBytesToNat_lt pref
  have hb31 : b31.toNat < 128 := bv8_clamp_b31_lt128 (bs.getD 31 0#8)
  have hpow : (256 : Nat) ^ 31 * 128 = 2 ^ 255 := by decide
  have hmul : (b31.toNat + 1) * 256 ^ 31 ≤ 128 * 256 ^ 31 :=
    Nat.mul_le_mul_right (256 ^ 31) (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 128, hpow] at hmul
  omega

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
