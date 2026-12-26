/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.F2DEquivPos
public import CaseStudies.Ryu.Proofs.Math.F2DEquivNeg
public import CaseStudies.Ryu.Proofs.Math.F2DFields

/-!
# `f2d` computes `chooseDecimal32` (`CaseStudies.Ryu.Proofs.F2DEquiv`)

- **Role**: `Role::Proof` (untrusted). Bridges the executable model `f2d` of `ryu::f2s::f2d`
  (`F2DModel`) to the spec selector `chooseDecimal32` (`Spec/Model.lean`), by assembling the
  branch lemmas `F2DEq.pos_hyp` / `F2DEq.neg_hyp`, the generic Step 4 lemma `F2DEq.step4_of`
  and the field lemmas of `F2DFields`.
- **Key Exports**:
  - `fin32_iff` (from `F2DFields`): finiteness / non-zero predicates on raw fields.
  - `f2d_eq_chooseDecimal32`: `f2d32 x = chooseDecimal32 x` for finite non-zero `x`.
  - `f2dStep3_sane`: `(f2dStep3 mant exp).Sane` for finite non-zero fields.
  - `f2dStep3_side`: the 32-bit / digit bounds on Step 3's state.
  - `f2d_bounds`: `1 ≤ d < 10^9` and `-45 ≤ k ≤ 38` for `(d, k) = f2d mant exp`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace F2DEquiv

open AsmCore RyuMath F2DFields

theorem wlOf_eq (m sh : Nat) (e2 : Int) : wlOf m sh e2 = F2DEq.fWl m sh (scaleNat e2) := rfl

theorem whOf_eq (m : Nat) (e2 : Int) : whOf m e2 = F2DEq.fWh m (scaleNat e2) := rfl

/-- Step 3 of `f2d` satisfies `F2DEq.Hyp` for the spec's scale of `e2 = max(exp, 1) - 152`. -/
theorem step3_hyp (mant exp : Nat) (hm : mant < 2 ^ 23) (he : exp < 255)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    ∃ q, F2DEq.Hyp (f2dStep3 mant exp) (f2dM2 mant exp) (f2dMmShift mant exp)
      (scaleNat ((f2dExOf exp : Int) - 152)) q (scaleExp ((f2dExOf exp : Int) - 152)) := by
  rw [f2dStep3_eq]
  obtain ⟨hM1, hM, hsh, -⟩ := m2_bounds mant exp hm he hnz
  obtain ⟨hex1, hex2⟩ := exOf_bounds exp he
  generalize f2dM2 mant exp = M at *
  generalize f2dMmShift mant exp = sh at *
  generalize f2dExOf exp = ex at *
  split
  · rename_i hpos
    obtain ⟨hS, hE⟩ := scale_pos ex hpos
    rw [hS, hE]
    exact ⟨_, F2DEq.pos_hyp (ex - 152) M sh (by omega) hM1 hM hsh⟩
  · rename_i hneg
    obtain ⟨hS, hE⟩ := scale_neg ex (by omega)
    rw [hS, hE]
    exact ⟨_, F2DEq.neg_hyp (152 - ex) M sh (by omega) (by omega) hM1 hM hsh⟩

/-- `f2d mant exp` is the spec tail of the scaled interval. -/
theorem f2d_eq_tail (mant exp : Nat) (hm : mant < 2 ^ 23) (he : exp < 255)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    f2d mant exp =
      specFinal (shrinkInterval10 1200
        (wlOf (f2dM2 mant exp) (f2dMmShift mant exp) ((f2dExOf exp : Int) - 152))
        (4 * f2dM2 mant exp * scaleNat ((f2dExOf exp : Int) - 152))
        (whOf (f2dM2 mant exp) ((f2dExOf exp : Int) - 152))
        (scaleExp ((f2dExOf exp : Int) - 152)) 0 true) := by
  obtain ⟨q, H⟩ := step3_hyp mant exp hm he hnz
  unfold f2d
  rw [F2DEq.step4_of H, wlOf_eq, whOf_eq]
  rfl

end F2DEquiv

open AsmCore RyuMath F2DFields F2DEquiv

/-- **`f2d` computes the spec's decimal** for every finite non-zero `f32` bit pattern. -/
theorem f2d_eq_chooseDecimal32 (x : BitVec 32)
    (hnan : !fpFormat32.isNaNRaw x.toNat) (hinf : !fpFormat32.isInfRaw x.toNat)
    (hzero : !fpFormat32.isZeroRaw x.toNat) : f2d32 x = chooseDecimal32 x := by
  obtain ⟨he, hnz⟩ := (fin32_iff x).mp ⟨hnan, hinf, hzero⟩
  have hm : x.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold f2d32
  rw [chooseDecimal32_eq_tail, f2d_eq_tail _ _ hm he hnz]

/-- Step 3 of `f2d` is sane (`vmTz → 1 ≤ vm`) on finite non-zero fields. -/
theorem f2dStep3_sane (mant exp : Nat) (hm : mant < 2 ^ 23) (he : exp < 255)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) : (f2dStep3 mant exp).Sane := by
  obtain ⟨q, H⟩ := step3_hyp mant exp hm he hnz
  exact F2DEq.sane_of H

/-- Step 3's state fits the machine registers on finite non-zero fields. -/
theorem f2dStep3_side (mant exp : Nat) (hm : mant < 2 ^ 23) (he : exp < 255)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    (f2dStep3 mant exp).vr < 2 ^ 32 ∧ (f2dStep3 mant exp).vp < 2 ^ 32 ∧
      (f2dStep3 mant exp).vm < 2 ^ 32 ∧ (f2dStep3 mant exp).lrd < 10 := by
  obtain ⟨q, H⟩ := step3_hyp mant exp hm he hnz
  exact F2DEq.side_of H

/-- Range of `f2d` on finite non-zero fields. -/
theorem f2d_bounds (mant exp : Nat) (hm : mant < 2 ^ 23) (he : exp < 255)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    1 ≤ (f2d mant exp).1 ∧ (f2d mant exp).1 < 10 ^ 9 ∧
      -45 ≤ (f2d mant exp).2 ∧ (f2d mant exp).2 ≤ 38 := by
  obtain ⟨x, hmant, hexp⟩ := exists_fields mant exp hm he
  obtain ⟨hnan, hinf, hzero⟩ := (fin32_iff x).mpr ⟨by rw [hexp]; exact he, by
    rw [hmant, hexp]; exact hnz⟩
  have hd := f2d_eq_chooseDecimal32 x hnan hinf hzero
  unfold f2d32 at hd
  rw [hmant, hexp] at hd
  rw [hd]
  exact chooseDecimal32_bounds x hnan hinf hzero

end CaseStudies.Ryu
