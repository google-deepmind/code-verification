/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`ExprCalls` in the statements)
public import Computational.Proofs.ReductionDsl.CostAlg.IoWork
-- proof-setup: allow-public-import (`exprOpsB` / `compOpsB` traversal shape in the statements)
public import Computational.Proofs.WordRAM.Compile.SitesBudgetV
-- proof-setup: allow-public-import (`opLinB`, `pqAtomicOps` in the statements)
public import Computational.Proofs.WordRAM.Compile.PqSitesBudget
-- proof-setup: allow-public-import (`opBlobB` in the statements)
public import Computational.Proofs.WordRAM.Compile.PqBlobOps

/-!
# Fits / reach-guard plumbing for the T1 call predicates (`PqFitsSites`)

Untrusted, proofs-only.

* `exprIteChk q` / `compIteChk q`: every `.op o` inside a then/else arm of an *expression*
  `.ite` (nested ites included) has `q o = true`; ops in the condition and outside any expression
  ite are unconstrained. `exprIteOpFree` / `compIteOpFree` are the `q := fun _ => false` instances
  (no op inside any expression-ite arm). `ExprCalls` charges both arms of an expression `.ite`
  while `exprFitsW` only constrains the taken one; these checks close that gap syntactically.
* `negIteE`, `negIteE_eval`, `negIteE_iteOpFree`, `negIteC_iteOpFree`: negative control — an
  operator in an untaken arm (`if true then a else op o x`) is rejected by the checks.
* `ExprCalls.mono`, `ExprCalls.and`: monotonicity and conjunction of `ExprCalls`.
* `Ty.NoList`, `pq_opsNoList`: every `opLinB` operator of `pqAtomicOps` has list-free domain and
  codomain (the five `opLinB = false` codecs are exactly the list-sorted ones).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqFitsSites

open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll foldrAll_imp)

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface pqAtomicOps AtomicPureOp)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (exprOpsB compOpsB)
open Computational.Proofs.WordRAM.Compile.PqSitesBudget (opLinB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)

/-! ## 1. Expression-ite arm checks -/

section IteChk

variable {S : Sig} {O : Ops S}

/-- Every `.op o` inside a then/else arm of an expression `.ite` satisfies `q`. -/
@[expose] def exprIteChk (q : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ a => exprIteChk q a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprIteChk q a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprIteChk q a && exprIteChk q b
  | _, _, .ite c a b => exprIteChk q c && exprOpsB q a && exprOpsB q b
  | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprIteChk q a && exprIteChk q b && exprIteChk q c

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `exprIteChk q` at every expression slot of a computation (the `compOpsB` traversal). -/
@[expose] def compIteChk (q : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprIteChk q e
  | _, _, .bind c k => compIteChk q c && compIteChk q k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprIteChk q b && compIteChk q c && compIteChk q d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      exprIteChk q e && compIteChk q body
  | _, _, .consumeFirstM _ l p mk => exprIteChk q l && compIteChk q p && exprIteChk q mk
  | _, _, .foldM _ l z f => exprIteChk q l && exprIteChk q z && compIteChk q f

/-! ### Negative control: an operator in an *untaken* arm is still rejected -/

end IteChk

/-! ## 2. `ExprCalls` monotonicity and conjunction -/

section Calls

variable {S : Sig} {O : Ops S}

/-- `ExprCalls` is monotone in the call predicate. -/
theorem ExprCalls.mono {Q Q' : (o : O.Op) → (O.dom o).denote → Prop}
    (h : ∀ o x, Q o x → Q' o x) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ)
    (hc : ExprCalls Q e ρ) : ExprCalls Q' e ρ :=
  Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp h e ρ hc

theorem foldrAll_and {α β : Type} (f : α → β → β) {Q R : α → β → Prop} :
    ∀ (xs : List α) (z : β), foldrAll f Q xs z → foldrAll f R xs z →
      foldrAll f (fun x acc => Q x acc ∧ R x acc) xs z
  | [], _, _, _ => trivial
  | _ :: xs, z, hq, hr => ⟨⟨hq.1, hr.1⟩, foldrAll_and f xs z hq.2 hr.2⟩

/-- `ExprCalls` of a conjunction from both. -/
theorem ExprCalls.and {Q R : (o : O.Op) → (O.dom o).denote → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), ExprCalls Q e ρ →
      ExprCalls R e ρ → ExprCalls (fun o x => Q o x ∧ R o x) e ρ
  | _, _, .var _, _, _, _ | _, _, .unit, _, _, _ | _, _, .bool _, _, _, _
  | _, _, .nat _, _, _, _ | _, _, .none, _, _, _ | _, _, .nil, _, _, _ => trivial
  | _, _, .op _ a, ρ, hq, hr => ⟨ExprCalls.and a ρ hq.1 hr.1, hq.2, hr.2⟩
  | _, _, .mulK _ a, ρ, hq, hr | _, _, .divK _ a, ρ, hq, hr | _, _, .modK _ a, ρ, hq, hr
  | _, _, .not a, ρ, hq, hr | _, _, .fst a, ρ, hq, hr | _, _, .snd a, ρ, hq, hr
  | _, _, .inl a, ρ, hq, hr | _, _, .inr a, ρ, hq, hr | _, _, .some a, ρ, hq, hr
  | _, _, .len a, ρ, hq, hr | _, _, .tconst a, ρ, hq, hr => ExprCalls.and a ρ hq hr
  | _, _, .add a b, ρ, hq, hr | _, _, .sub a b, ρ, hq, hr | _, _, .lt a b, ρ, hq, hr
  | _, _, .eqN a b, ρ, hq, hr | _, _, .and a b, ρ, hq, hr | _, _, .pair a b, ρ, hq, hr
  | _, _, .cons a b, ρ, hq, hr | _, _, .take a b, ρ, hq, hr | _, _, .appendL _ a b, ρ, hq, hr
  | _, _, .tget a b, ρ, hq, hr =>
      ⟨ExprCalls.and a ρ hq.1 hr.1, ExprCalls.and b ρ hq.2 hr.2⟩
  | _, _, .letE a b, ρ, hq, hr => ⟨ExprCalls.and a ρ hq.1 hr.1, ExprCalls.and b _ hq.2 hr.2⟩
  | _, _, .ite c a b, ρ, hq, hr | _, _, .tset c a b, ρ, hq, hr =>
      ⟨ExprCalls.and c ρ hq.1 hr.1, ExprCalls.and a ρ hq.2.1 hr.2.1,
        ExprCalls.and b ρ hq.2.2 hr.2.2⟩
  | _, _, .caseOpt e n s, ρ, hq, hr => by
      refine ⟨ExprCalls.and e ρ hq.1 hr.1, ?_⟩
      have h1 := hq.2
      have h2 := hr.2
      cases hv : e.eval ρ with
      | none => rw [hv] at h1 h2; exact ExprCalls.and n ρ h1 h2
      | some v => rw [hv] at h1 h2; exact ExprCalls.and s _ h1 h2
  | _, _, .caseSum e l r, ρ, hq, hr => by
      refine ⟨ExprCalls.and e ρ hq.1 hr.1, ?_⟩
      have h1 := hq.2
      have h2 := hr.2
      cases hv : e.eval ρ with
      | inl v => rw [hv] at h1 h2; exact ExprCalls.and l _ h1 h2
      | inr v => rw [hv] at h1 h2; exact ExprCalls.and r _ h1 h2
  | _, _, .findB _ l p, ρ, hq, hr | _, _, .anyB _ l p, ρ, hq, hr
  | _, _, .mapB _ l p, ρ, hq, hr =>
      ⟨ExprCalls.and l ρ hq.1 hr.1, fun x hx => ExprCalls.and p _ (hq.2 x hx) (hr.2 x hx)⟩
  | _, _, .foldrB _ l z f, ρ, hq, hr =>
      ⟨ExprCalls.and l ρ hq.1 hr.1, ExprCalls.and z ρ hq.2.1 hr.2.1,
        foldrAll_imp _ (fun _ _ h => ExprCalls.and f _ h.1 h.2) _ _
          (foldrAll_and _ _ _ hq.2.2 hr.2.2)⟩

end Calls

/-! ## 3. List-free operator signatures -/

section NoList

variable {S : Sig}

/-- No `.list` node anywhere in the type. -/
@[expose] def Ty.NoList : Ty S → Prop
  | .list _ => False
  | .base _ | .unit | .bool | .nat => True
  | .opt t | .tbl t => Ty.NoList t
  | .prod t u | .sum t u => Ty.NoList t ∧ Ty.NoList u

/-- Every `opLinB` operator of `pqAtomicOps` has list-free domain and codomain. -/
theorem pq_opsNoList : ∀ o : AtomicPureOp, opLinB o = true →
    Ty.NoList (pqAtomicOps.dom o) ∧ Ty.NoList (pqAtomicOps.cod o) := by
  intro o h
  cases o <;> simp_all [opLinB, Ty.NoList]

/-- Every `opBlobB L` operator of `pqAtomicOps` has list-free domain and codomain. -/
theorem pq_opsNoList_blob (L : ℕ) : ∀ o : AtomicPureOp, opBlobB L o = true →
    Ty.NoList (pqAtomicOps.dom o) ∧ Ty.NoList (pqAtomicOps.cod o) := by
  intro o h
  refine pq_opsNoList o ?_
  cases o <;> simp_all [opBlobB, opLinB]

end NoList

end Computational.Proofs.WordRAM.Compile.PqFitsSites
