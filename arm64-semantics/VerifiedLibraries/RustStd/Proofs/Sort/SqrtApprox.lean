/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.DriftPure

/-!
# `core::slice::sort::stable::drift::sqrt_approx` Proof (`VerifiedLibraries.RustStd.Proofs.Sort.SqrtApprox`)

Verifies `rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom`
(`44` B / `11` instructions, `stackNeed = 0`, zero memory accesses) against `Pure.sqrtApprox`,
and registers `@[fn_spec "_RNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approx"]`
via `#derive_fn_specs`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

/-- AAPCS64 contract for `core::slice::sort::stable::drift::sqrt_approx(n: usize) -> usize`:
    zero stack need, zero memory accesses, returns `Pure.sqrtApprox rb.x0` in `x0`. -/
@[expose] def sqrtApproxSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = Pure.sqrtApprox rb.x0⌝

@[simp] theorem sqrtApproxSpec_frameX16 : sqrtApproxSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sqrtApproxSpec_frameX30 : sqrtApproxSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem arm64_clz_loop_skip {n : Nat} (bv : BitVec n) :
    ∀ {k m : Nat}, m ≤ k → (∀ j, m ≤ j → j < k → bv.getLsbD j = false) →
      Arm64.countLeadingZeros.loop bv k = Arm64.countLeadingZeros.loop bv m
  | 0, 0, _, _ => rfl
  | 0, _ + 1, hle, _ => absurd hle (by omega)
  | k + 1, m, hle, hzero => by
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · conv => lhs; unfold Arm64.countLeadingZeros.loop
      have hmk : m ≤ k := Nat.le_of_lt_succ hlt
      rw [hzero k hmk (Nat.lt_succ_self k)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact arm64_clz_loop_skip bv hmk
        (fun j hmj hjk => hzero j hmj (Nat.lt_succ_of_lt hjk))

private theorem arm64_clz64_eq_clz_toNat (v : BitVec 64) (hv : v ≠ 0#64) :
    Arm64.countLeadingZeros v = v.clz.toNat := by
  let m := Nat.log2 v.toNat
  have hv_pos : 0 < v.toNat := Nat.pos_of_ne_zero fun h0 => hv (BitVec.eq_of_toNat_eq h0)
  have hm_le : 2 ^ m ≤ v.toNat := Nat.log2_self_le (Nat.ne_of_gt hv_pos)
  have hm_lt_pow : v.toNat < 2 ^ (m + 1) := Nat.lt_log2_self
  have hm_lt64 : m < 64 := by
    by_cases h : m < 64
    · exact h
    · have : 2 ^ 64 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      exact absurd v.isLt (by omega)
  have hbit_m : v.getLsbD m = true := by
    change v.toNat.testBit m = true
    have hdiv : v.toNat / 2 ^ m = 1 := by
      have h1 : 1 ≤ v.toNat / 2 ^ m := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr (by omega)
      have h2 : v.toNat / 2 ^ m < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
        simpa [Nat.pow_succ, Nat.mul_comm] using hm_lt_pow
      omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rfl
  have hzero_above : ∀ j, m + 1 ≤ j → j < 64 → v.getLsbD j = false := by
    intro j hmj _
    change v.toNat.testBit j = false
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hm_lt_pow (Nat.pow_le_pow_right (by omega) hmj))
  unfold Arm64.countLeadingZeros
  rw [arm64_clz_loop_skip v (m := m + 1) (by omega) hzero_above]
  unfold Arm64.countLeadingZeros.loop
  rw [hbit_m]
  simp only [↓reduceIte]
  rw [Pure.bv64_clz_toNat_eq hv]

private theorem sqrt_shift_nat_fin64 :
    ∀ cf : Fin 64,
      (((cf.val % 4294967296 ^^^ 63) % 2 + (cf.val % 4294967296 ^^^ 63) >>> 1) % 64) =
        ((63 - cf.val) &&& 1) + ((63 - cf.val) >>> 1) := by
  decide

/-- Atom-level verification of `core::slice::sort::stable::drift::sqrt_approx`. -/
theorem sqrtApprox_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom.id)
      (CodeAtomLoaded rNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approxAtom pl)
      sqrtApproxSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sqrtApproxSpec]
  norm_regs
  sym_steps
  sym_ret
  have hnz : rb.x0 ||| 1#64 ≠ 0#64 := Pure.bv64_or_one_ne_zero rb.x0
  have hclz_eq : Arm64.countLeadingZeros (rb.x0 ||| 1#64) = (rb.x0 ||| 1#64).clz.toNat :=
    arm64_clz64_eq_clz_toNat (rb.x0 ||| 1#64) hnz
  simp only [hclz_eq, Pure.sqrtApprox]
  have hfin := sqrt_shift_nat_fin64 ⟨(rb.x0 ||| 1#64).clz.toNat, Pure.bv64_or_one_clz_lt rb.x0⟩
  dsimp only at hfin
  rw [hfin]
  rfl

#derive_fn_specs sym "_RNvNtNtNtNtCs2kXltWtc1W_4core5slice4sort6stable5drift11sqrt_approx"
  from sqrtApprox_atom_ok as sqrtApprox_sym_ok

end VerifiedLibraries.RustStd

end
