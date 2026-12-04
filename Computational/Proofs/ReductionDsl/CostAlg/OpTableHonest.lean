/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.Work  -- proof-setup: allow-public-import

/-!
# `OpTableOK` against the honest per-call charge `Ops.honestCost` (P1)

Untrusted. The Step-1 trusted table charges an operator call
`O.honestCost o x = O.cost o + O.ioW o x`: the constant part `O.cost o` (summed statically by
`Expr.cost` / `totalCost`) plus the actual I/O words `O.ioW o x` of argument and result.

* `OpTableOKHonestOn opX P κop`: every op in `P` runs in at most `κop * O.honestCost o x` extra steps
  (`opX` is the implementation's per-call extra time, e.g. the Word-RAM `ExtCode.opX`).
* `exprIO e ρ := exprWork O.ioW e ρ`: the dynamic I/O words of the calls the evaluation of `e`
  at `ρ` actually makes.
* `exprWork_le_honest`: `exprWork opX e ρ ≤ κop * e.cost + κop * exprIO e ρ`.

The static part `κop * e.cost` is what a `cX * costBudget` gate absorbs. The dynamic part is per-call
I/O, to be charged against per-kind I/O budgets (R1). Nothing here uses the static `ioTotal W` cap.
-/
open ReductionDsl (Env Expr Ops Sig Ty)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_add
  exprWork_le_cost_on exprWork_mul)

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Env Ops Expr)

variable {S : Sig} {O : Ops S}

/-- Honest op table at slope `κop` on ops satisfying `P`. -/
@[expose] def OpTableOKHonestOn (opX : (o : O.Op) → (O.dom o).denote → ℕ) (P : O.Op → Prop) (κop : ℕ) :
    Prop :=
  ∀ (o : O.Op), P o → ∀ (x : (O.dom o).denote), opX o x ≤ κop * O.honestCost o x

/-- Unrestricted form. -/
@[expose] def OpTableOKHonest (opX : (o : O.Op) → (O.dom o).denote → ℕ) (κop : ℕ) : Prop :=
  OpTableOKHonestOn opX (fun _ => True) κop

theorem OpTableOKHonestOn.mono {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κ κ' : ℕ} (h : OpTableOKHonestOn opX P κ) (hk : κ ≤ κ') : OpTableOKHonestOn opX P κ' :=
  fun o ho x => (h o ho x).trans (Nat.mul_le_mul_right _ hk)

/-- Dynamic I/O words of the operator calls made while evaluating `e` at `ρ`. -/
@[expose] def exprIO {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ) : ℕ :=
  exprWork O.ioW e ρ

/-- **Honest expression bound**: static constant part plus dynamic I/O part, both at slope `κop`. -/
theorem exprWork_le_honest {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop : ℕ} (h : OpTableOKHonestOn opX P κop)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ) :
    exprWork opX e ρ ≤ κop * e.cost + κop * exprIO e ρ := by
  have hadd := exprWork_le_add (f₁ := fun o _ => κop * O.cost o) (f₂ := fun o x => κop * O.ioW o x)
    (fun o ho x => by
      have := h o ho x
      simp only [ReductionDsl.Ops.honestCost, Nat.mul_add] at this
      exact this) e he ρ
  have hc := exprWork_le_cost_on (opX := fun o _ => κop * O.cost o) (P := P) (cOp := κop)
    (fun _ _ _ => le_rfl) e he ρ
  have hm := exprWork_mul O.ioW κop e ρ
  unfold exprIO
  omega

/-- Unrestricted variant. -/
theorem exprWork_le_honest_all {opX : (o : O.Op) → (O.dom o).denote → ℕ} {κop : ℕ}
    (h : OpTableOKHonest opX κop) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (he : ExprOps (fun _ => True) e) (ρ : Env Γ) :
    exprWork opX e ρ ≤ κop * e.cost + κop * exprIO e ρ :=
  exprWork_le_honest h e he ρ

/-- The `κ_gen = 2^14` cost gate from a table slope `κop` plus per-unit compile overhead `ovh`. -/
theorem kGen_gate_of_opTable {κop ovh : ℕ} (hκ : κop ≤ 2 ^ 13) (hovh : ovh ≤ 2 ^ 13 - 35) :
    35 + (κop + ovh) ≤ 2 ^ 14 := by
  have : (2:ℕ) ^ 13 = 8192 := rfl
  have : (2:ℕ) ^ 14 = 16384 := rfl
  omega

end Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest
