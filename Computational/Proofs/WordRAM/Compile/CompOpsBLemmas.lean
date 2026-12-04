/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compOpsB`, `exprOpsB` in the statements)
public import Computational.Proofs.WordRAM.Compile.SitesBudgetV
-- proof-setup: allow-public-import (`compRename`, `exprRename` in the statements)
public import Computational.Proofs.SignalPqxdh.AtomicLift

/-!
# Generic `compOpsB` / `exprOpsB` lemmas (`CompOpsBLemmas`)

Untrusted, proofs-only, generic in the operator predicate `p`: congruences for `caseSum`, `bind`,
`ite`; monotonicity in `p` (`compOpsB_mono`); invariance under variable renaming
(`compOpsB_rename`), so weakened (`compRename`) subterms need no kernel re-evaluation.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.CompOpsBLemmas

open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface Var)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)
open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename compRename)

section
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem compOpsB_caseSum {p : O.Op → Bool} {Γ : List (Ty S)} {a b t : Ty S}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    (he : exprOpsB p e = true) (hl : compOpsB p l = true) (hr : compOpsB p r = true) :
    compOpsB p (.caseSum e l r) = true := by
  simp [compOpsB, he, hl, hr]

theorem compOpsB_bind {p : O.Op → Bool} {Γ : List (Ty S)} {a t : Ty S}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    (hc : compOpsB p c = true) (hk : compOpsB p k = true) : compOpsB p (.bind c k) = true := by
  simp [compOpsB, hc, hk]

theorem compOpsB_iteD {p : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S}
    {e : Expr O Γ .bool} {l r : Comp O I Γ t}
    (he : exprOpsB p e = true) (hl : compOpsB p l = true) (hr : compOpsB p r = true) :
    compOpsB p (.ite e l r) = true := by
  simp [compOpsB, he, hl, hr]

theorem exprOpsB_mono {p q : O.Op → Bool} (hpq : ∀ o, p o = true → q o = true) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprOpsB p e = true →
      exprOpsB q e = true := by
  intro Γ t e
  induction e <;> simp_all [exprOpsB]

theorem compOpsB_mono {p q : O.Op → Bool} (hpq : ∀ o, p o = true → q o = true) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compOpsB p c = true →
      compOpsB q c = true := by
  intro Γ t c
  induction c <;> simp_all [compOpsB, exprOpsB_mono hpq]

theorem exprOpsB_rename (p : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      exprOpsB p (exprRename ξ e) = exprOpsB p e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, exprOpsB, *]

theorem compOpsB_rename (p : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compOpsB p (compRename ξ c) = compOpsB p c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compOpsB, exprOpsB_rename, *]
end

end Computational.Proofs.WordRAM.Compile.CompOpsBLemmas
