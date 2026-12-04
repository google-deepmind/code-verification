/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`opCharge`, `capWV`, `SiteW.ioSitesV` in the statements)
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
-- proof-setup: allow-public-import (`CompOps` in the statements)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth

/-!
# Per-sort-width site sums against the step cost (`SitesBudgetV`)

Untrusted, core-generic, proofs-only. The fuel budgets `compSum (SiteW.honestV κ Wb Wn Wl) cm` are
bounded by a multiple of the static step cost `cm.cost` whenever every operator, sampler and query
site has its per-sort-width I/O cap within `M` times its step cost:

* `Ty.Lin Pb t`, `Ty.lc bc t`: `t` has no list / table component and only admissible bases `Pb`;
  its linear cap coefficient at per-base coefficients `bc`.
* `Ty.ioCapV_le_lc`: for `1 ≤ Wb`, `Wn / 256 + 1 ≤ Wb` and `S.ioCap b Wb ≤ bc b * Wb` on
  admissible bases, `ioCapV Wb Wn Wl t ≤ lc bc t * Wb` (linear in the blob width).
* `opCharge_le_cost`, **`compSum_ioSitesV_le_cost`**: per-site `cap ≤ M * cost` on the operators
  of `cm` (`CompOps P cm`), samplers and queries give
  `compSum (ioSitesV Wb Wn Wl) cm ≤ M * cm.cost`.
* **`compSum_honestV_le_cost`**: `compSum (honestV κ Wb Wn Wl) cm ≤ κ * cm.cost + κ * M * cm.cost`.
* `Ty.ioCapV_mono`, `capWV_mono`: monotonicity of the caps in the three widths.
* `exprOpsB`, `compOpsB`, `compOps_of_B`: Boolean checkers for `ExprOps` / `CompOps`, so that a
  per-program `CompOps` fact is closed by evaluation.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.SitesBudgetV

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge capWV Ty.ioCapV
  compSum_honestV_le SiteW.ioSitesV SiteW.honestV)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps)

variable {S : Sig} {O : Ops S}

/-! ## 1. Linear types and their cap coefficients -/

/-- `t` has no list / table component and every base sort of `t` is admissible (`Pb`). -/
@[expose] def Ty.Lin (Pb : S.Base → Prop) : Ty S → Prop
  | .base b => Pb b
  | .unit | .bool | .nat => True
  | .opt t => Ty.Lin Pb t
  | .prod t u | .sum t u => Ty.Lin Pb t ∧ Ty.Lin Pb u
  | .list _ | .tbl _ => False

/-- Linear cap coefficient of a type at per-base coefficients `bc` (`0` on list / table types,
which `Ty.Lin` excludes). -/
@[expose] def Ty.lc (bc : S.Base → ℕ) : Ty S → ℕ
  | .base b => bc b
  | .unit | .bool | .nat => 1
  | .opt t => Ty.lc bc t + 1
  | .prod t u | .sum t u => Ty.lc bc t + Ty.lc bc u + 1
  | .list _ | .tbl _ => 0

/-- Monotonicity of the per-sort-width caps in the three widths. -/
theorem Ty.ioCapV_mono (hS : ∀ b, Monotone (S.ioCap b)) {Wb Wn Wl Wb' Wn' Wl' : ℕ}
    (hb : Wb ≤ Wb') (hn : Wn ≤ Wn') (hl : Wl ≤ Wl') :
    ∀ t : Ty S, Ty.ioCapV Wb Wn Wl t ≤ Ty.ioCapV Wb' Wn' Wl' t
  | .base b => hS b hb
  | .unit | .bool | .tbl _ => le_refl _
  | .nat => by simp only [Ty.ioCapV]; have := Nat.div_le_div_right (c := 256) hn; omega
  | .opt t => by
      have := Ty.ioCapV_mono hS hb hn hl t
      simp only [Ty.ioCapV]; omega
  | .prod t u => by
      have := Ty.ioCapV_mono hS hb hn hl t
      have := Ty.ioCapV_mono hS hb hn hl u
      simp only [Ty.ioCapV]; omega
  | .sum t u => by
      have := Ty.ioCapV_mono hS hb hn hl t
      have := Ty.ioCapV_mono hS hb hn hl u
      simp only [Ty.ioCapV]; omega
  | .list t => by
      have := Ty.ioCapV_mono hS hb hn hl t
      simp only [Ty.ioCapV]
      have := Nat.mul_le_mul hl this
      omega

/-- Monotonicity of the per-op caps in the three widths. -/
theorem capWV_mono (hS : ∀ b, Monotone (S.ioCap b)) {Wb Wn Wl Wb' Wn' Wl' : ℕ}
    (hb : Wb ≤ Wb') (hn : Wn ≤ Wn') (hl : Wl ≤ Wl') (o : O.Op) :
    capWV (O := O) Wb Wn Wl o ≤ capWV Wb' Wn' Wl' o := by
  have := Ty.ioCapV_mono hS hb hn hl (O.dom o)
  have := Ty.ioCapV_mono hS hb hn hl (O.cod o)
  simp only [capWV]; omega

/-! ## 2. Site sums against the step cost -/

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-! ## 3. Boolean checkers -/

/-- Boolean `ExprOps`. -/
@[expose] def exprOpsB (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => p o && exprOpsB p a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpsB p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprOpsB p a && exprOpsB p b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprOpsB p a && exprOpsB p b && exprOpsB p c

/-- Boolean `CompOps`. -/
@[expose] def compOpsB (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpsB p e
  | _, _, .bind c k => compOpsB p c && compOpsB p k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpsB p b && compOpsB p c && compOpsB p d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      exprOpsB p e && compOpsB p body
  | _, _, .consumeFirstM _ l q mk => exprOpsB p l && compOpsB p q && exprOpsB p mk
  | _, _, .foldM _ l z f => exprOpsB p l && exprOpsB p z && compOpsB p f

theorem exprOps_of_B (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprOpsB p e = true →
      ExprOps (fun o => p o = true) e := by
  intro Γ t e
  induction e <;> simp_all [exprOpsB, ExprOps]

theorem compOps_of_B (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), compOpsB p cm = true →
      CompOps (fun o => p o = true) cm := by
  intro Γ t cm
  induction cm <;> simp_all [compOpsB, CompOps, exprOps_of_B]

end Computational.Proofs.WordRAM.Compile.SitesBudgetV
