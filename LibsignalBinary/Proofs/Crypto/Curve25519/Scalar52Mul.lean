/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulHalf1
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulHalf2

/-!
# Top-Level `Scalar52::mul` Assembly (`Scalar52Mul`)

Composes `Scalar52MulHalf1` and `Scalar52MulHalf2`, exporting `scalar52_mul_atom_ok` and
`scalar52_mul_sym_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac Entails Reaches StackBelow emp
  ptsTo ptsToUninit regsOwn sepConj_emp sepConj_mono_right sepExists_mono
)
open Carbon.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (Scalar52 scalar52Bytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase (
  scalar52MulSym scalar52MulAtom Scalar52MulPlacement Scalar52MulLoadedCtx scalar52MulSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulHalf1 (scalar52_mul_half1_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulHalf2 (scalar52_mul_half2_ok)

/-- `AbiCallOk` on `scalar52MulAtom` composing `Scalar52MulHalf1` and `Scalar52MulHalf2`. -/
theorem scalar52_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Scalar52MulPlacement pl)
    (outPtr aPtr bPtr : BitVec 64) (dqA dqB : Dfrac) (a b : Scalar52) :
    AbiCallOk onExit (pl.atomAddr scalar52MulAtom.id)
      (Scalar52MulLoadedCtx pl) (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [scalar52MulSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = outPtr ∧ rb0.x1 = aPtr ∧ rb0.x2 = bPtr ∧
        Scalar52Base.Scalar52Limbs52 a ∧ Scalar52Base.Scalar52Limbs52 b ∧
        Scalar52Base.scalar52Val a * Scalar52Base.scalar52Val b <
          Scalar52Base.pow2_260 * VerifiedLibraries.Common.edOrderL⌝ ∗
      (Scalar52MulLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 288 ∗
        ptsToUninit outPtr 40 ∗
        ptsTo aPtr dqA (scalar52Bytes a) ∗
        ptsTo bPtr dqB (scalar52Bytes b) ∗ emp))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, ha, hb, hprod⟩ => ?_
  refine scalar52_mul_half1_ok.run hpl hsp hx0 hx1 hx2 ha hb hprod fun rbM hmid => ?_
  exact Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by dsimp only [scalar52MulSpec]; sep_cancel))
    (scalar52_mul_half2_ok.run hpl hsp hmid)

/-- Thin `0-sorry` symbol-addressed `AbiCallOk` for `Scalar52::mul`. -/
theorem scalar52_mul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Scalar52MulPlacement pl)
    (outPtr aPtr bPtr : BitVec 64) (dqA dqB : Dfrac) (a b : Scalar52) :
    AbiCallOk onExit (pl.symAddr scalar52MulSym)
      (Scalar52MulLoadedCtx pl) (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b) := by
  rw [hpl.sym_scalar52_mul]
  exact scalar52_mul_atom_ok hpl outPtr aPtr bPtr dqA dqB a b

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul
