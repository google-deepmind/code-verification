/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Data.ZMod.Basic
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519

/-!
# Declarative Algebraic Specification of Curve25519 / Ed25519 / X25519 (`MathSpec.Curve25519`)

**Checked by Lean.** Opt-in Mathlib algebraic companion specification for
`LibsignalBinary/Specifications/Curve25519.lean` and
`LibsignalBinary/Specifications/CryptoGames/DH/X25519.lean`; not imported by promoted headlines.

Replaces raw `Nat` modular arithmetic, 77-digit decimal literals (`edD`, `sqrtM1`, `edBasepoint`),
and extended projective coordinate loops with declarative definitions over
$\mathbb{F}_p = \mathrm{ZMod}\,(2^{255} - 19)$:
* Field constants `edD = -121665 / 121666`, `edBaseY = 4 / 5`, and `a24 = (486662 - 2) / 4`;
* Affine twisted Edwards curve $E(\mathbb{F}_p) : -x^2 + y^2 = 1 + d x^2 y^2$ (`EdAffine`,
  `EdAffine.OnCurve`, `EdAffine.zero`, `EdAffine.neg`, `EdAffine.add`, `EdAffine.smul`);
* Birational Kummer-line map `EdAffine.toMontU` and algebraic Montgomery ladder
  (`montDiffAddAndDoubleAlg`, `montLadderLoopAlg`, `x25519LadderAlg`) over `ZMod (2^255 - 19)`.

Machine-checked equivalence proofs against the bit-exact specifications live in
`LibsignalBinary/Proofs/SpecLemmas/MathSpec/Curve25519.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.MathSpec.Curve25519

/-- Prime field $\mathbb{F}_p$ with $p = 2^{255} - 19$. -/
abbrev Fp : Type :=
  ZMod VerifiedLibraries.Common.p25519

/-- Twisted Edwards parameter $d = -121665 / 121666 \in \mathbb{F}_p$ (RFC 8032 §5.1). -/
def edD : Fp :=
  -(121665 : Fp) * (121666 : Fp)⁻¹

/-- Basepoint $y$-coordinate $B_y = 4 / 5 \in \mathbb{F}_p$ (RFC 8032 §5.1). -/
def edBaseY : Fp :=
  (4 : Fp) * (5 : Fp)⁻¹

/-- Montgomery curve constant $a_{24} = (486662 - 2) / 4 = 121665 \in \mathbb{F}_p$ (RFC 7748 §5). -/
def a24 : Fp :=
  ((486662 : Fp) - 2) * (4 : Fp)⁻¹

/-- Affine point $(x, y) \in \mathbb{F}_p^2$ on the twisted Edwards curve Ed25519. -/
structure EdAffine where
  x : Fp
  y : Fp
  deriving DecidableEq

namespace EdAffine

/-- Curve equation $-x^2 + y^2 = 1 + d x^2 y^2$ over $\mathbb{F}_p$. -/
def OnCurve (P : EdAffine) : Prop :=
  -P.x ^ 2 + P.y ^ 2 = 1 + edD * P.x ^ 2 * P.y ^ 2

/-- Identity element $(0, 1) \in E(\mathbb{F}_p)$. -/
def zero : EdAffine :=
  ⟨0, 1⟩

/-- Negation $-(x, y) = (-x, y)$ on $E(\mathbb{F}_p)$. -/
def neg (P : EdAffine) : EdAffine :=
  ⟨-P.x, P.y⟩

/-- Complete twisted Edwards addition law on $E(\mathbb{F}_p)$ (complete because $d$ is non-square). -/
def add (P Q : EdAffine) : EdAffine :=
  let t := edD * P.x * Q.x * P.y * Q.y
  ⟨(P.x * Q.y + P.y * Q.x) * (1 + t)⁻¹, (P.y * Q.y + P.x * Q.x) * (1 - t)⁻¹⟩

/-- Declarative natural-number scalar multiplication $[k]P$ on $E(\mathbb{F}_p)$. -/
def smul : Nat → EdAffine → EdAffine
  | 0, _ => zero
  | k + 1, P => add P (smul k P)

/-- Birational map from twisted Edwards coordinates to Montgomery $u$-coordinate $(1+y)/(1-y)$. -/
def toMontU (P : EdAffine) : Fp :=
  (1 + P.y) * (1 - P.y)⁻¹

end EdAffine

/-- Canonical projection from `VerifiedLibraries.Common.EdPoint` (raw `Nat`) to `EdAffine` (`ZMod p`). -/
def toEdAffine (P : VerifiedLibraries.Common.EdPoint) : EdAffine :=
  ⟨(P.x : Fp), (P.y : Fp)⟩

/-- Projective Kummer-line point $(U : W)$ over $\mathbb{F}_p$ representing $u = U / W$. -/
structure MontProj where
  U : Fp
  W : Fp
  deriving DecidableEq

/-- RFC 7748 Montgomery differential addition and doubling step directly over `ZMod (2^255 - 19)`. -/
def montDiffAddAndDoubleAlg (u1 : Fp) (p2 p3 : MontProj) : MontProj × MontProj :=
  let a := p2.U + p2.W
  let aa := a ^ 2
  let b := p2.U - p2.W
  let bb := b ^ 2
  let e := aa - bb
  let c := p3.U + p3.W
  let d := p3.U - p3.W
  let da := d * a
  let cb := c * b
  let u3' := (da + cb) ^ 2
  let w3' := u1 * (da - cb) ^ 2
  let u2' := aa * bb
  let w2' := e * (aa + a24 * e)
  (⟨u2', w2'⟩, ⟨u3', w3'⟩)

/-- 255-step Montgomery ladder loop over `ZMod (2^255 - 19)`. -/
def montLadderLoopAlg : Nat → Nat → Fp → MontProj → MontProj → MontProj
  | 0, _, _, p2, _ => p2
  | i + 1, k, u1, p2, p3 =>
    let bit := (k >>> i) &&& 1
    if bit == 1 then
      let (q2, q3) := montDiffAddAndDoubleAlg u1 p3 p2
      montLadderLoopAlg i k u1 q3 q2
    else
      let (q2, q3) := montDiffAddAndDoubleAlg u1 p2 p3
      montLadderLoopAlg i k u1 q2 q3

/-- RFC 7748 X25519 scalar multiplication on the Kummer line over `ZMod (2^255 - 19)`. -/
def x25519LadderAlg (k : Nat) (u : Fp) : Fp :=
  let res := montLadderLoopAlg 255 k u ⟨1, 0⟩ ⟨u, 1⟩
  res.U * res.W⁻¹

end CryptoVerification.MathSpec.Curve25519
