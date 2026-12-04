/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqBlobOps  -- proof-setup: allow-public-import

/-!
# Declared-Width Answer Truncation (`CanonTruncE`)

Untrusted, proofs only. Provides the type-directed truncation `truncE t e`, which cuts every
`pbytes k` leaf of `e : t` to its declared width `k` via `pbytesTakeK k k` (recursing through
`prod` and `opt`; all other leaves are untouched), together with:

1. `DeclLe t v`: every `pbytes k` leaf of `v` has length `≤ k`.
2. `truncE_eval_of_declLe`: `truncE` is the identity on `DeclLe` values.
3. `declLe_truncE_eval`: the output of `truncE` is always `DeclLe`.
4. `truncE_exprOpsB`: `truncE` preserves any operator filter `p` accepting all `pbytesTakeK k k`
   (in particular `pqMFOpB` and `opBlobB L`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE

open _root_.ReductionDsl (Ty Env Expr AtomicPureOp pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)

/-- Truncate every `pbytes k` leaf of `e : t` to its declared width `k`. Intended for `e = .var _`
(the `prod` case duplicates `e`). -/
@[expose] def truncE {Γ : List (Ty pqAtomicSig)} :
    (t : Ty pqAtomicSig) → Expr pqAtomicOps Γ t → Expr pqAtomicOps Γ t
  | .base (.pbytes k), e => .op (O := pqAtomicOps) (.pbytesTakeK k k) e
  | .prod a b, e => .pair (truncE a (.fst e)) (truncE b (.snd e))
  | .opt a, e => .caseOpt e .none (.some (truncE a (.var .zero)))
  | _, e => e

/-- Every `pbytes k` leaf has length at most its declared width `k`. -/
@[expose] def DeclLe : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base (.pbytes k), v => List.length (α := UInt8) v ≤ k
  | .prod a b, v => DeclLe a v.1 ∧ DeclLe b v.2
  | .opt a, v => ∀ x, v = some x → DeclLe a x
  | _, _ => True

theorem truncE_eval_of_declLe {Γ : List (Ty pqAtomicSig)} :
    ∀ (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      DeclLe t (e.eval ρ) → (truncE t e).eval ρ = e.eval ρ
  | .base b, e, ρ, h => by
      cases b <;> try rfl
      exact List.take_of_length_le h
  | .prod a b, e, ρ, h => by
      have ha := truncE_eval_of_declLe a (.fst e) ρ h.1
      have hb := truncE_eval_of_declLe b (.snd e) ρ h.2
      change ((truncE a (.fst e)).eval ρ, (truncE b (.snd e)).eval ρ) = e.eval ρ
      rw [ha, hb]; rfl
  | .opt a, e, ρ, h => by
      rcases hv : e.eval ρ with _ | x
      · simp only [truncE, Expr.eval, hv]
      · have hx : DeclLe a x := h x hv
        have ih := truncE_eval_of_declLe a (.var .zero) (.cons x ρ) hx
        simp only [truncE, Expr.eval, hv, ih]
        rfl
  | .unit, _, _, _ => rfl
  | .bool, _, _, _ => rfl
  | .nat, _, _, _ => rfl
  | .sum _ _, _, _, _ => rfl
  | .list _, _, _, _ => rfl
  | .tbl _, _, _, _ => rfl

theorem declLe_truncE_eval {Γ : List (Ty pqAtomicSig)} :
    ∀ (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      DeclLe t ((truncE t e).eval ρ)
  | .base b, e, ρ => by
      cases b <;> try trivial
      exact List.length_take_le _ _
  | .prod a b, e, ρ => ⟨declLe_truncE_eval a (.fst e) ρ, declLe_truncE_eval b (.snd e) ρ⟩
  | .opt a, e, ρ => by
      intro x hx
      rcases hv : e.eval ρ with _ | y
      · simp only [truncE, Expr.eval, hv] at hx; cases hx
      · simp only [truncE, Expr.eval, hv, Option.some.injEq] at hx
        subst hx
        exact declLe_truncE_eval a (.var .zero) (.cons y ρ)
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, _, _ => trivial
  | .sum _ _, _, _ => trivial
  | .list _, _, _ => trivial
  | .tbl _, _, _ => trivial

theorem truncE_exprOpsB (p : AtomicPureOp → Bool) (hp : ∀ k, p (.pbytesTakeK k k) = true)
    {Γ : List (Ty pqAtomicSig)} :
    ∀ (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t),
      exprOpsB p (truncE t e) = exprOpsB p e
  | .base b, e => by
      cases b <;> try rfl
      simp only [truncE, exprOpsB, hp, Bool.true_and]
  | .prod a b, e => by
      simp only [truncE, exprOpsB, truncE_exprOpsB p hp a, truncE_exprOpsB p hp b, Bool.and_self]
  | .opt a, e => by
      simp only [truncE, exprOpsB, truncE_exprOpsB p hp a, Bool.and_true]
  | .unit, _ => rfl
  | .bool, _ => rfl
  | .nat, _ => rfl
  | .sum _ _, _ => rfl
  | .list _, _ => rfl
  | .tbl _, _ => rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
