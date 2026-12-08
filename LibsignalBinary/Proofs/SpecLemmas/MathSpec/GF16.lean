/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.MathSpec.GF16
public import LibsignalBinary.Proofs.SpqrV1Sync.GF16Field -- proof-setup: allow-public-import
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Algebraic Equivalence Proofs for $\mathrm{GF}(2^{16})$ (`SpecLemmas.MathSpec.GF16`)

Establishes the ring and field isomorphism `gf16RingEquiv : LibsignalSpqrV1.GF16 ≃+* GF16Alg`
between the bit-exact software implementation in `LibsignalSpqrV1/GF16.lean` and the Mathlib
quotient ring `GF16Alg = AdjoinRoot (X ^ 16 + X ^ 12 + X ^ 3 + X + 1 : Polynomial (ZMod 2))`,
derives `Irreducible gf16ModPoly` and `Fact (Irreducible gf16ModPoly)` (activating Mathlib's
`AdjoinRoot.instField` on `GF16Alg` with zero `CommRing` diamonds), and proves exact equational
agreement for every `GF16` operation (`ZERO`, `ONE`, `add`, `sub`, `mul`, `div`, `constSub`,
`constMul`, `constDiv`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.SpecLemmas.MathSpec.GF16

open CryptoVerification.LibsignalSpqrV1 (GF16)
open CryptoVerification.MathSpec.GF16 (gf16ModPoly GF16Alg bitsToPoly ofBits ofGF16 alpha)
open CryptoVerification.SpqrV1Sync.GF16Field (
  instField add_eq mul_eq div_eq zero_eq one_eq neg_eq sub_eq inv_eq
)
open Polynomial (X C)

private theorem gf16_ext {a b : GF16} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

/-- Unique ring homomorphism $\mathbb{F}_2 \to \mathrm{GF}(2^{16})$. -/
private def zmod2ToGF16 : ZMod 2 →+* GF16 where
  toFun x := if x = 0 then 0 else 1
  map_one' := by decide
  map_mul' x y := by fin_cases x <;> fin_cases y <;> decide
  map_zero' := by decide
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

/-- Primitive polynomial root `x = 0x0002` inside bit-exact `GF16`. -/
@[expose] def genGF16 : GF16 := GF16.new 2#16

private theorem genGF16_pow_2 : genGF16 ^ 2 = GF16.new 4#16 := by decide

private theorem genGF16_pow_3 : genGF16 ^ 3 = GF16.new 8#16 := by
  calc genGF16 ^ 3 = genGF16 ^ (2 + 1) := rfl
    _ = genGF16 ^ 2 * genGF16 ^ 1 := pow_add _ 2 1
    _ = GF16.new 4#16 * genGF16 := by rw [genGF16_pow_2, pow_one]
    _ = GF16.new 8#16 := by decide

private theorem genGF16_pow_4 : genGF16 ^ 4 = GF16.new 16#16 := by
  calc genGF16 ^ 4 = genGF16 ^ (2 + 2) := rfl
    _ = genGF16 ^ 2 * genGF16 ^ 2 := pow_add _ 2 2
    _ = GF16.new 4#16 * GF16.new 4#16 := by rw [genGF16_pow_2]
    _ = GF16.new 16#16 := by decide

private theorem genGF16_pow_8 : genGF16 ^ 8 = GF16.new 256#16 := by
  calc genGF16 ^ 8 = genGF16 ^ (4 + 4) := rfl
    _ = genGF16 ^ 4 * genGF16 ^ 4 := pow_add _ 4 4
    _ = GF16.new 16#16 * GF16.new 16#16 := by rw [genGF16_pow_4]
    _ = GF16.new 256#16 := by decide

private theorem genGF16_pow_12 : genGF16 ^ 12 = GF16.new 4096#16 := by
  calc genGF16 ^ 12 = genGF16 ^ (8 + 4) := rfl
    _ = genGF16 ^ 8 * genGF16 ^ 4 := pow_add _ 8 4
    _ = GF16.new 256#16 * GF16.new 16#16 := by rw [genGF16_pow_8, genGF16_pow_4]
    _ = GF16.new 4096#16 := by decide

private theorem genGF16_pow_16 : genGF16 ^ 16 = GF16.new 0x100b#16 := by
  calc genGF16 ^ 16 = genGF16 ^ (8 + 8) := rfl
    _ = genGF16 ^ 8 * genGF16 ^ 8 := pow_add _ 8 8
    _ = GF16.new 256#16 * GF16.new 256#16 := by rw [genGF16_pow_8]
    _ = GF16.new 0x100b#16 := by decide

private theorem eval2_gf16ModPoly_gen :
    Polynomial.eval₂ zmod2ToGF16 genGF16 gf16ModPoly = 0 := by
  unfold gf16ModPoly
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
    genGF16_pow_16, genGF16_pow_12, genGF16_pow_3]
  decide

/-- Ring homomorphism `GF16Alg →+* GF16` induced by sending `X ↦ GF16.new 2#16`. -/
noncomputable def toGF16 : GF16Alg →+* GF16 :=
  AdjoinRoot.lift zmod2ToGF16 genGF16 eval2_gf16ModPoly_gen

private theorem genGF16_pow_eq (i : Nat) (hi : i < 16) :
    genGF16 ^ i = GF16.new (1#16 <<< i) := by
  induction i with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, ih (by omega)]
    match k, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => decide
    | _ + 15, hi => omega

private theorem sum_range_getLsbD_gf16 (v : BitVec 16) :
    ∀ n ≤ 16, ∀ k < 16,
      (∑ i ∈ Finset.range n,
        (if v.getLsbD i then GF16.new (1#16 <<< i) else (0 : GF16))).value.getLsbD k =
        (decide (k < n) && v.getLsbD k)
  | 0, _, k, _ => by
    simp [zero_eq, GF16.ZERO]
  | n + 1, hn, k, hk => by
    rw [Finset.sum_range_succ, add_eq, GF16.add, BitVec.getLsbD_xor,
      sum_range_getLsbD_gf16 v n (by omega) k hk]
    by_cases hkn : k < n
    · have hkn1 : k < n + 1 := by omega
      cases hvn : v.getLsbD n
      · simp [zero_eq, GF16.ZERO, hkn, hkn1]
      · simp [GF16.new, hk, hkn, hkn1]
    · by_cases heq : k = n
      · subst heq
        cases hvk : v.getLsbD k <;> simp [zero_eq, GF16.ZERO, GF16.new, hk]
      · have hkn1 : ¬ k < n + 1 := by omega
        have hsub : k - n ≠ 0 := by omega
        cases hvn : v.getLsbD n
        · simp [zero_eq, GF16.ZERO, hkn, hkn1]
        · simp [GF16.new, hk, hkn, hkn1, hsub]

theorem toGF16_ofGF16 (x : GF16) : toGF16 (ofGF16 x) = x := by
  unfold toGF16 ofGF16 ofBits bitsToPoly
  rw [AdjoinRoot.lift_mk, Polynomial.eval₂_finsetSum]
  have hsum :
      (∑ i : Fin 16,
          Polynomial.eval₂ zmod2ToGF16 genGF16
            (if x.value.getLsbD i.val then (X : Polynomial (ZMod 2)) ^ i.val else 0)) =
        ∑ i ∈ Finset.range 16, if x.value.getLsbD i then GF16.new (1#16 <<< i) else (0 : GF16) := by
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      Polynomial.eval₂ zmod2ToGF16 genGF16
        (if x.value.getLsbD i then (X : Polynomial (ZMod 2)) ^ i else 0)) 16]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi16 : i < 16 := Finset.mem_range.mp hi
    by_cases hb : x.value.getLsbD i
    · simp only [hb, ↓reduceIte, Polynomial.eval₂_pow, Polynomial.eval₂_X, genGF16_pow_eq i hi16]
    · simp [hb]
  rw [hsum]
  apply gf16_ext
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simpa [hk] using sum_range_getLsbD_gf16 x.value 16 (le_refl 16) k hk

theorem gf16ModPoly_natDegree : gf16ModPoly.natDegree = 16 := by
  unfold gf16ModPoly
  have htail : ((X : Polynomial (ZMod 2)) ^ 12 + X ^ 3 + X + 1).natDegree < 16 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    simp only [Polynomial.natDegree_one, max_lt_iff]
    refine ⟨?_, by omega⟩
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    simp only [Polynomial.natDegree_X, max_lt_iff]
    refine ⟨?_, by omega⟩
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    simp
  rw [show (X : Polynomial (ZMod 2)) ^ 16 + X ^ 12 + X ^ 3 + X + 1 =
      X ^ 16 + (X ^ 12 + X ^ 3 + X + 1) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa [Polynomial.natDegree_X_pow] using htail)]
  exact Polynomial.natDegree_X_pow 16

theorem gf16ModPoly_monic : gf16ModPoly.Monic := by
  unfold gf16ModPoly
  have htail : ((X : Polynomial (ZMod 2)) ^ 12 + X ^ 3 + X + 1).degree <
      ((X : Polynomial (ZMod 2)) ^ 16).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by simp))
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (by simp))
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega)
    · rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega)
  rw [show (X : Polynomial (ZMod 2)) ^ 16 + X ^ 12 + X ^ 3 + X + 1 =
      X ^ 16 + (X ^ 12 + X ^ 3 + X + 1) by ring]
  exact (Polynomial.monic_X_pow 16).add_of_left htail

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private def polyToBitsAux (r : Polynomial (ZMod 2)) : Nat → BitVec 16
  | 0 => 0#16
  | n + 1 => polyToBitsAux r n ^^^ (if r.coeff n = 0 then 0#16 else 1#16 <<< n)

private theorem polyToBitsAux_getLsbD (r : Polynomial (ZMod 2)) :
    ∀ n ≤ 16, ∀ k < 16,
      (polyToBitsAux r n).getLsbD k = (decide (k < n) && decide (r.coeff k ≠ 0))
  | 0, _, k, _ => by simp [polyToBitsAux]
  | n + 1, hn, k, hk => by
    unfold polyToBitsAux
    rw [BitVec.getLsbD_xor, polyToBitsAux_getLsbD r n (by omega) k hk]
    by_cases hkn : k < n
    · have hkn1 : k < n + 1 := by omega
      by_cases hrc : r.coeff n = 0
      · simp [hrc, hkn, hkn1]
      · simp [hrc, BitVec.getLsbD_shiftLeft, hkn, hkn1]
    · by_cases heq : k = n
      · subst heq
        by_cases hrc : r.coeff k = 0 <;> simp [hrc, hk]
      · have hkn1 : ¬ k < n + 1 := by omega
        have hsub : k - n ≠ 0 := by omega
        by_cases hrc : r.coeff n = 0
        · simp [hrc, hkn, hkn1]
        · simp [hrc, BitVec.getLsbD_shiftLeft, hkn, hkn1, hsub]

private theorem bitsToPoly_of_degree_lt (r : Polynomial (ZMod 2)) (hr : r.degree < 16) :
    ∃ v : BitVec 16, bitsToPoly v = r := by
  refine ⟨polyToBitsAux r 16, ?_⟩
  ext k
  unfold bitsToPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 16
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin 16)]
    · have hbit : (polyToBitsAux r 16).getLsbD k = decide (r.coeff k ≠ 0) := by
        simpa [hk] using polyToBitsAux_getLsbD r 16 (le_refl 16) k hk
      rw [hbit]
      rcases zmod2_eq_zero_or_one (r.coeff k) with h0 | h1
      · simp [h0]
      · simp [h1]
    · intro i _ hne
      have hki : k ≠ i.val := fun h => hne (Fin.ext h.symm)
      split_ifs
      · simp [Polynomial.coeff_X_pow, hki]
      · simp
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hle : (16 : WithBot ℕ) ≤ (k : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk)
    have hrc : r.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr hle)
    rw [hrc]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hki : k ≠ i.val := by omega
    split_ifs
    · simp [Polynomial.coeff_X_pow, hki]
    · simp

theorem ofGF16_toGF16 (y : GF16Alg) : ofGF16 (toGF16 y) = y := by
  refine AdjoinRoot.induction_on (f := gf16ModPoly) y fun p => ?_
  have hmod_eq : AdjoinRoot.mk gf16ModPoly p = AdjoinRoot.mk gf16ModPoly (p %ₘ gf16ModPoly) := by
    have hdiv := Polynomial.modByMonic_add_div p gf16ModPoly
    have hmk := congrArg (AdjoinRoot.mk gf16ModPoly) hdiv
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
    exact hmk.symm
  rw [hmod_eq]
  have hdeg : (p %ₘ gf16ModPoly).degree < 16 := by
    have hlt := Polynomial.degree_modByMonic_lt p gf16ModPoly_monic
    rwa [Polynomial.degree_eq_natDegree gf16ModPoly_monic.ne_zero, gf16ModPoly_natDegree] at hlt
  obtain ⟨v, hv⟩ := bitsToPoly_of_degree_lt (p %ₘ gf16ModPoly) hdeg
  rw [← hv]
  change ofGF16 (toGF16 (ofGF16 (GF16.new v))) = ofGF16 (GF16.new v)
  rw [toGF16_ofGF16]

/-- Ring isomorphism between bit-exact `LibsignalSpqrV1.GF16` and Mathlib's `GF16Alg`. -/
noncomputable def gf16RingEquiv : GF16 ≃+* GF16Alg where
  toFun := ofGF16
  invFun := toGF16
  left_inv := toGF16_ofGF16
  right_inv := ofGF16_toGF16
  map_mul' a b := by
    apply Function.LeftInverse.injective ofGF16_toGF16
    rw [toGF16_ofGF16, map_mul, toGF16_ofGF16, toGF16_ofGF16]
  map_add' a b := by
    apply Function.LeftInverse.injective ofGF16_toGF16
    rw [toGF16_ofGF16, map_add, toGF16_ofGF16, toGF16_ofGF16]

theorem gf16RingEquiv_apply (x : GF16) : gf16RingEquiv x = ofGF16 x := by
  unfold gf16RingEquiv
  rfl

theorem gf16RingEquiv_symm_apply (y : GF16Alg) : gf16RingEquiv.symm y = toGF16 y := by
  unfold gf16RingEquiv
  rfl

/-- Irreducibility of $x^{16} + x^{12} + x^3 + x + 1 \in \mathbb{F}_2[x]$, deduced directly from
the isomorphism `GF16 ≃+* GF16Alg` and `Field GF16`. -/
theorem gf16ModPoly_irreducible : Irreducible gf16ModPoly := by
  have hisField : IsField GF16Alg :=
    { exists_pair_ne := ⟨0, 1, fun h => by
        have h01 := congrArg toGF16 h
        rw [map_zero, map_one] at h01
        exact zero_ne_one h01⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha => by
        refine ⟨ofGF16 (toGF16 a)⁻¹, ?_⟩
        have hta : toGF16 a ≠ 0 := by
          intro h0
          apply ha
          rw [← ofGF16_toGF16 a, h0, ← gf16RingEquiv_apply, gf16RingEquiv.map_zero]
        have h1 : gf16RingEquiv (toGF16 a * (toGF16 a)⁻¹) = 1 := by
          rw [mul_inv_cancel₀ hta, gf16RingEquiv.map_one]
        simpa only [gf16RingEquiv.map_mul, gf16RingEquiv_apply, ofGF16_toGF16] using h1 }
  have hmax : (Ideal.span ({gf16ModPoly} : Set (Polynomial (ZMod 2)))).IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hisField
  have hprime : Prime gf16ModPoly :=
    (Ideal.span_singleton_prime gf16ModPoly_monic.ne_zero).mp hmax.isPrime
  exact hprime.irreducible

/-- Fact instance activating Mathlib's `AdjoinRoot.instField` on `GF16Alg`. -/
instance instFactIrreducibleGf16ModPoly : Fact (Irreducible gf16ModPoly) :=
  ⟨gf16ModPoly_irreducible⟩

/-! ## Equational Equivalences for Bit-Exact `GF16` Operations -/

theorem ofGF16_zero : ofGF16 GF16.ZERO = 0 := by
  rw [← zero_eq, ← gf16RingEquiv_apply]
  exact gf16RingEquiv.map_zero

theorem ofGF16_one : ofGF16 GF16.ONE = 1 := by
  rw [← one_eq, ← gf16RingEquiv_apply]
  exact gf16RingEquiv.map_one

theorem ofGF16_add (a b : GF16) : ofGF16 (GF16.add a b) = ofGF16 a + ofGF16 b := by
  rw [← add_eq, ← gf16RingEquiv_apply, ← gf16RingEquiv_apply a, ← gf16RingEquiv_apply b]
  exact gf16RingEquiv.map_add a b

theorem ofGF16_sub (a b : GF16) : ofGF16 (GF16.sub a b) = ofGF16 a - ofGF16 b := by
  have hsub : GF16.sub a b = a - b := rfl
  rw [hsub, ← gf16RingEquiv_apply, ← gf16RingEquiv_apply a, ← gf16RingEquiv_apply b]
  exact gf16RingEquiv.map_sub a b

theorem ofGF16_mul (a b : GF16) : ofGF16 (GF16.mul a b) = ofGF16 a * ofGF16 b := by
  rw [← mul_eq, ← gf16RingEquiv_apply, ← gf16RingEquiv_apply a, ← gf16RingEquiv_apply b]
  exact gf16RingEquiv.map_mul a b

theorem ofGF16_div (a b : GF16) : ofGF16 (GF16.div a b) = ofGF16 a / ofGF16 b := by
  have hdiv : GF16.div a b = a / b := rfl
  rw [hdiv]
  change gf16RingEquiv.toRingHom (a / b) = gf16RingEquiv.toRingHom a / gf16RingEquiv.toRingHom b
  exact map_div₀ gf16RingEquiv.toRingHom a b

theorem ofGF16_constSub (a b : GF16) : ofGF16 (GF16.constSub a b) = ofGF16 a - ofGF16 b :=
  ofGF16_sub a b

theorem ofGF16_constMul (a b : GF16) : ofGF16 (GF16.constMul a b) = ofGF16 a * ofGF16 b :=
  ofGF16_mul a b

private theorem constDivLoop_eq_divImplLoop :
    ∀ (n : Nat) (s o : GF16),
      GF16.constDivLoop n s o = ⟨GF16.divImplLoop n (GF16.mul s s).value o.value⟩
  | 0, _, _ => rfl
  | n + 1, s, o => by
    unfold GF16.constDivLoop GF16.divImplLoop CryptoVerification.LibsignalSpqrV1.mul2U16
    dsimp only
    have hmul : s.constMul s = GF16.mul s s := rfl
    have hcomm : o.constMul (GF16.mul s s) = GF16.mul (GF16.mul s s) o := by
      change o * (s * s) = (s * s) * o
      exact mul_comm o (s * s)
    rw [hmul, hcomm]
    exact constDivLoop_eq_divImplLoop n (GF16.mul s s) (GF16.mul (GF16.mul s s) o)

theorem constDiv_eq_div (a b : GF16) : GF16.constDiv a b = GF16.div a b :=
  constDivLoop_eq_divImplLoop 15 b a

theorem ofGF16_constDiv (a b : GF16) : ofGF16 (GF16.constDiv a b) = ofGF16 a / ofGF16 b := by
  rw [constDiv_eq_div]
  exact ofGF16_div a b

theorem ofGF16_gen : ofGF16 genGF16 = alpha := by
  unfold genGF16 ofGF16 ofBits bitsToPoly alpha GF16.new
  have hbits :
      (∑ i : Fin 16,
          if (2#16 : BitVec 16).getLsbD i.val then (X : Polynomial (ZMod 2)) ^ i.val else 0) = X := by
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin 16)]
    · simp
    · intro i _ hne
      fin_cases i <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hbits]
  rfl

end LibsignalBinary.Proofs.SpecLemmas.MathSpec.GF16
