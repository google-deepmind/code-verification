/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16

/-!
# Declarative Algebraic Specification of $\mathrm{GF}(2^{16})$ (`MathSpec.GF16`)

**Checked by Lean.** Opt-in Mathlib algebraic companion specification for
`LibsignalBinary/Specifications/LibsignalSpqrV1/GF16.lean`; not imported by promoted headlines.

Defines $\mathrm{GF}(2^{16})$ directly as the quotient ring
$\mathbb{F}_2[x] / (x^{16} + x^{12} + x^3 + x + 1)$ using Mathlib's `ZMod 2`, `Polynomial`, and
`AdjoinRoot`, together with the canonical bit-vector embedding `ofBits : BitVec 16 → GF16Alg`
and `ofGF16 : LibsignalSpqrV1.GF16 → GF16Alg`.

Machine-checked ring and field isomorphism proofs equating this algebraic specification to the
bit-exact software implementation in `LibsignalSpqrV1.GF16` (`GF16.add`, `GF16.sub`, `GF16.mul`,
`GF16.div`, `GF16.constSub`, `GF16.constMul`, `GF16.constDiv`) live in
`LibsignalBinary/Proofs/SpecLemmas/MathSpec/GF16.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.MathSpec.GF16

open Polynomial

/-- Irreducible modulus polynomial $x^{16} + x^{12} + x^3 + x + 1 \in \mathbb{F}_2[x]$ matching
`CryptoVerification.LibsignalSpqrV1.POLY = 0x1100b`. -/
noncomputable def gf16ModPoly : Polynomial (ZMod 2) :=
  X ^ 16 + X ^ 12 + X ^ 3 + X + 1

/-- Declarative algebraic model of $\mathrm{GF}(2^{16}) = \mathbb{F}_2[x]/(x^{16} + x^{12} + x^3 + x + 1)$. -/
abbrev GF16Alg : Type :=
  AdjoinRoot gf16ModPoly

/-- Lift a 16-bit word to its degree-`< 16` polynomial $\sum_{i=0}^{15} b_i x^i \in \mathbb{F}_2[x]$. -/
noncomputable def bitsToPoly (v : BitVec 16) : Polynomial (ZMod 2) :=
  ∑ i : Fin 16, if v.getLsbD i.val then (X : Polynomial (ZMod 2)) ^ i.val else 0

/-- Canonical embedding of a 16-bit word into `GF16Alg`. -/
noncomputable def ofBits (v : BitVec 16) : GF16Alg :=
  AdjoinRoot.mk gf16ModPoly (bitsToPoly v)

/-- Canonical embedding of `LibsignalSpqrV1.GF16` into `GF16Alg`. -/
noncomputable def ofGF16 (x : CryptoVerification.LibsignalSpqrV1.GF16) : GF16Alg :=
  ofBits x.value

/-- Generator $\alpha = x \bmod (x^{16} + x^{12} + x^3 + x + 1) \in \mathrm{GF}(2^{16})$. -/
noncomputable def alpha : GF16Alg :=
  AdjoinRoot.root gf16ModPoly

end CryptoVerification.MathSpec.GF16
