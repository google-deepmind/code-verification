/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import LibsignalBinary.Specifications.MathSpec.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly

/-!
# Declarative Algebraic Specification of SPQR Polynomial Erasure Coding (`MathSpec.Poly`)

**Checked by Lean.** Opt-in Mathlib algebraic companion specification for
`LibsignalBinary/Specifications/LibsignalSpqrV1/Poly.lean`; not imported by promoted headlines.

Expresses polynomial evaluation and Lagrange interpolation declaratively using Mathlib's
`Polynomial.eval` and `Lagrange.interpolate` over any field `F` (specialized to `GF16Alg` in the
companion proof module), isolating all Rust `SortedSet<Pt>` / `PolyPanic` indexing mechanics into
the bit-exact model.

Machine-checked equivalence proofs against `LibsignalSpqrV1.Poly.computeAt` and
`LibsignalSpqrV1.Poly.lagrangeInterpolate` live in
`LibsignalBinary/Proofs/SpecLemmas/MathSpec/Poly.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.MathSpec.Poly

open Polynomial
open CryptoVerification.MathSpec.GF16 (GF16Alg ofGF16)

/-- Lift a coefficient list of `LibsignalSpqrV1.Poly` into `Polynomial GF16Alg`. -/
noncomputable def toPolynomial (p : CryptoVerification.LibsignalSpqrV1.Poly) : Polynomial GF16Alg :=
  ∑ k ∈ Finset.range p.coefficients.length,
    C (ofGF16 (p.coefficients.getD k CryptoVerification.LibsignalSpqrV1.GF16.ZERO)) * X ^ k

/-- Declarative polynomial evaluation in `GF16Alg`. -/
noncomputable def evalAt (p : CryptoVerification.LibsignalSpqrV1.Poly)
    (x : CryptoVerification.LibsignalSpqrV1.GF16) : GF16Alg :=
  (toPolynomial p).eval (ofGF16 x)

/-- Declarative Lagrange interpolant through an indexed list of `(x, y)` points over a field `F`,
expressed directly via Mathlib's `Lagrange.interpolate`. -/
noncomputable def lagrangeInterpolateAlg {F : Type} [Field F] [DecidableEq F]
    (pts : List (F × F)) : Polynomial F :=
  Lagrange.interpolate (Finset.univ : Finset (Fin pts.length))
    (fun i => (pts[i]).1)
    (fun i => (pts[i]).2)

/-- Lift a `LibsignalSpqrV1.Pt` to an algebraic point in `GF16Alg × GF16Alg`. -/
noncomputable def ptToAlg (pt : CryptoVerification.LibsignalSpqrV1.Pt) : GF16Alg × GF16Alg :=
  (ofGF16 pt.x, ofGF16 pt.y)

end CryptoVerification.MathSpec.Poly
