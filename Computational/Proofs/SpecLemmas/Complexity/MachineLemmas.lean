/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.Machine

/-!
# Lemmas for Word-RAM Machine Budgets and Unbundling (`MachineLemmas`)

**Checked by Lean.** Companion proof lemmas moved out of
`Computational/Specifications/Complexity/Machine.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SpecLemmas.Complexity.MachineLemmas

open MainSecurity (Fits RAMWidthOK RAMWordWindow ramWireMax)
open MainSecurity.Complexity (AddressBankCap AdmissibleBudget MachineReq)

/-- Evaluates `AddressBankCap.single.toNat w` to `2 ^ (w - 4)`. -/
@[simp] theorem toNat_single (w : ℕ) :
    AddressBankCap.single.toNat w = 2 ^ (w - 4) := rfl

/-- Evaluates `AddressBankCap.double.toNat w` to `2 * 2 ^ (w - 4)`. -/
@[simp] theorem toNat_double (w : ℕ) :
    AddressBankCap.double.toNat w = 2 * 2 ^ (w - 4) := rfl

/-- Evaluates `AddressBankCap.quad.toNat w` to `4 * 2 ^ (w - 4)`. -/
@[simp] theorem toNat_quad (w : ℕ) :
    AddressBankCap.quad.toNat w = 4 * 2 ^ (w - 4) := rfl

/-- Every address-bank ceiling fits strictly inside a `w`-bit word whenever `4 ≤ w`. -/
theorem fits_toNat (cap : AddressBankCap) {w : ℕ} (hw : 4 ≤ w) :
    Fits w (cap.toNat w) := by
  unfold Fits
  have hpow : 2 ^ w = 16 * 2 ^ (w - 4) := by
    have hsplit : w = (w - 4) + 4 := by omega
    conv_lhs => rw [hsplit, Nat.pow_add, Nat.mul_comm]
  have hpos : 0 < 2 ^ (w - 4) := Nat.two_pow_pos (w - 4)
  cases cap <;> simp only [AddressBankCap.toNat, hpow] <;> omega

/-- Exact unbundling equivalence between universal quantification over `AdmissibleBudget req`
and the raw four-variable quantifier list `(w n T D : ℕ)` with explicit side conditions. -/
theorem forall_admissibleBudget_iff (req : MachineReq) (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    (∀ b : AdmissibleBudget req, P b.w b.n b.steps b.advice) ↔
      ∀ (w n T D : ℕ),
        RAMWordWindow w →
        req.minWire ≤ n →
        RAMWidthOK w (req.addrScale * req.addrBudget T n) (req.ioBound n) →
        Fits w (req.linkFactor * D + req.reductionAdvice) →
        P w n T D := by
  constructor
  · intro h w n T D hWin hMin hW hFit
    exact h ⟨w, n, T, D, hWin, hMin, hW, hFit⟩
  · intro h b
    exact h b.w b.n b.steps b.advice b.hWindow b.hWireMin b.hWidthOK b.hAdviceFits

/-- Unbundling equivalence for headlines imposing the wire ceiling `n ≤ ramWireMax` (Lemma 1). -/
theorem forall_admissibleBudget_wireMax_iff (req : MachineReq) (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    (∀ b : AdmissibleBudget req, b.n ≤ ramWireMax → P b.w b.n b.steps b.advice) ↔
      ∀ (w n T D : ℕ),
        RAMWordWindow w →
        req.minWire ≤ n →
        n ≤ ramWireMax →
        RAMWidthOK w (req.addrScale * req.addrBudget T n) (req.ioBound n) →
        Fits w (req.linkFactor * D + req.reductionAdvice) →
        P w n T D := by
  constructor
  · intro h w n T D hWin hMin hMax hW hFit
    exact h ⟨w, n, T, D, hWin, hMin, hW, hFit⟩ hMax
  · intro h b hMax
    exact h b.w b.n b.steps b.advice b.hWindow b.hWireMin hMax b.hWidthOK b.hAdviceFits

/-- Unbundling equivalence when `req.linkFactor = 1` and `req.reductionAdvice = 0`
(simplifying `Fits w (1 * D + 0)` to `Fits w D`, as in Lemmas 1 and 2). -/
theorem forall_admissibleBudget_directAdvice_iff (req : MachineReq)
    (hLink : req.linkFactor = 1) (hRed : req.reductionAdvice = 0)
    (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    (∀ b : AdmissibleBudget req, P b.w b.n b.steps b.advice) ↔
      ∀ (w n T D : ℕ),
        RAMWordWindow w →
        req.minWire ≤ n →
        RAMWidthOK w (req.addrScale * req.addrBudget T n) (req.ioBound n) →
        Fits w D →
        P w n T D := by
  rw [forall_admissibleBudget_iff]
  simp only [hLink, hRed, Nat.one_mul, Nat.add_zero]

end Computational.Proofs.SpecLemmas.Complexity.MachineLemmas
