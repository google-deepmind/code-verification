/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.MathSpec.Poly
public import LibsignalBinary.Proofs.SpecLemmas.MathSpec.GF16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.ErasureDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1Sync.Erasure.ComputeAt
import LibsignalBinary.Proofs.SpqrV1Sync.Erasure.Interpolate

/-!
# Algebraic Equivalence Proofs for SPQR Polynomial Erasure Coding (`SpecLemmas.MathSpec.Poly`)

Proves exact equational equivalences between the bit-exact Rust-transcribed polynomial operations
in `LibsignalBinary/Specifications/LibsignalSpqrV1/Poly.lean` (`Poly.computeAt`,
`Poly.lagrangeInterpolate`) and the declarative Mathlib specification in
`LibsignalBinary/Specifications/MathSpec/Poly.lean` (`Polynomial.eval`, `Lagrange.interpolate`
over `GF16Alg`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.SpecLemmas.MathSpec.Poly

open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly)
open CryptoVerification.MathSpec.GF16 (GF16Alg ofGF16)
open CryptoVerification.MathSpec.Poly (toPolynomial evalAt lagrangeInterpolateAlg ptToAlg)
open CryptoVerification.SpqrV1Sync.GF16Field (instField)
open CryptoVerification.SpqrV1Sync.Erasure (polyOf)
open CryptoVerification.SpqrV1Sync.Erasure.DegreePolyOf (degree_polyOf_lt_proof)
open CryptoVerification.SpqrV1Sync.Erasure.ComputeAt (computeAt_spec_proof)
open CryptoVerification.SpqrV1Sync.Erasure.Interpolate (lagrangeInterpolate_spec)
open LibsignalBinary.Proofs.SpecLemmas.MathSpec.GF16 (
  gf16RingEquiv gf16RingEquiv_apply gf16RingEquiv_symm_apply toGF16_ofGF16
  instFactIrreducibleGf16ModPoly
)
open Polynomial (X C)

/-- `toPolynomial p` is the image of `Erasure.polyOf p.coefficients` under `gf16RingEquiv`. -/
theorem toPolynomial_eq_map_polyOf (p : Poly) :
    toPolynomial p = (polyOf p.coefficients).map gf16RingEquiv.toRingHom := by
  unfold toPolynomial polyOf
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    gf16RingEquiv_apply]

/-- `Poly.computeAt` matches Mathlib's `Polynomial.eval` over `GF16Alg`. -/
theorem computeAt_equiv (p : Poly) (x : GF16) :
    p.computeAt x = .ok (gf16RingEquiv.symm (evalAt p x)) := by
  rw [computeAt_spec_proof p x]
  congr 1
  unfold evalAt
  rw [toPolynomial_eq_map_polyOf, ← gf16RingEquiv_apply x]
  change Polynomial.eval x (polyOf p.coefficients) =
    gf16RingEquiv.symm
      (Polynomial.eval (gf16RingEquiv.toRingHom x) (Polynomial.map gf16RingEquiv.toRingHom (polyOf p.coefficients)))
  rw [Polynomial.eval_map_apply]
  exact (gf16RingEquiv.symm_apply_apply _).symm

/-- Direct evaluation equation: if `p.computeAt x = .ok y`, then `ofGF16 y = (toPolynomial p).eval (ofGF16 x)`. -/
theorem ofGF16_computeAt_eq_evalAt {p : Poly} {x y : GF16} (h : p.computeAt x = .ok y) :
    ofGF16 y = evalAt p x := by
  rw [computeAt_equiv p x, Except.ok.injEq] at h
  subst h
  rw [← gf16RingEquiv_apply, gf16RingEquiv.apply_symm_apply]

/-- `Poly.lagrangeInterpolate` produces the exact Mathlib `Lagrange.interpolate` polynomial over
`GF16Alg` for any list of points with distinct `x`-coordinates. -/
theorem lagrangeInterpolate_equiv (pts : List Pt) (hnd : (pts.map Pt.x).Nodup) :
    ∃ p : Poly,
      Poly.lagrangeInterpolate pts = .ok p ∧
      p.coefficients.length = pts.length ∧
      toPolynomial p = lagrangeInterpolateAlg (pts.map ptToAlg) := by
  obtain ⟨p, hok, hlen, heval⟩ := lagrangeInterpolate_spec pts hnd
  refine ⟨p, hok, hlen, ?_⟩
  classical
  have hinj : Set.InjOn (fun i : Fin (pts.map ptToAlg).length => ((pts.map ptToAlg)[i]).1)
      (Finset.univ : Finset (Fin (pts.map ptToAlg).length)) := by
    intro i _ j _ hij
    have hi : i.val < pts.length := by simpa using i.isLt
    have hj : j.val < pts.length := by simpa using j.isLt
    change ((pts.map ptToAlg)[i.val]'(i.isLt)).1 = ((pts.map ptToAlg)[j.val]'(j.isLt)).1 at hij
    simp only [List.getElem_map, ptToAlg, ← gf16RingEquiv_apply] at hij
    have hx : pts[i.val].x = pts[j.val].x := gf16RingEquiv.injective hij
    have hfin : (⟨i.val, by simpa using hi⟩ : Fin (pts.map Pt.x).length) =
        ⟨j.val, by simpa using hj⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) (by simpa using hx)
    exact Fin.ext (Fin.mk.inj hfin)
  have hdeg : (toPolynomial p).degree < (Finset.univ : Finset (Fin (pts.map ptToAlg).length)).card := by
    rw [toPolynomial_eq_map_polyOf, Finset.card_univ, Fintype.card_fin, List.length_map, ← hlen]
    exact lt_of_le_of_lt Polynomial.degree_map_le (degree_polyOf_lt_proof p.coefficients)
  have hlag := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin (pts.map ptToAlg).length)))
    (v := fun i => ((pts.map ptToAlg)[i]).1)
    hinj hdeg
  unfold lagrangeInterpolateAlg
  rw [hlag]
  refine congrArg (Lagrange.interpolate _ _) ?_
  funext i
  have hi : i.val < pts.length := by simpa using i.isLt
  change (toPolynomial p).eval ((pts.map ptToAlg)[i.val]'(i.isLt)).1 =
    ((pts.map ptToAlg)[i.val]'(i.isLt)).2
  simp only [List.getElem_map, ptToAlg, toPolynomial_eq_map_polyOf, ← gf16RingEquiv_apply]
  change Polynomial.eval (gf16RingEquiv.toRingHom pts[i.val].x)
      (Polynomial.map gf16RingEquiv.toRingHom (polyOf p.coefficients)) =
    gf16RingEquiv.toRingHom pts[i.val].y
  rw [Polynomial.eval_map_apply]
  exact congrArg gf16RingEquiv.toRingHom (heval pts[i.val] (List.getElem_mem hi))

end LibsignalBinary.Proofs.SpecLemmas.MathSpec.Poly
