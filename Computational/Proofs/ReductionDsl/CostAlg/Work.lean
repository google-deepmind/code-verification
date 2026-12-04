/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core

/-!
# Dynamic per-op work along an expression evaluation

Untrusted, core-generic. `exprWork opX e ρ` sums a per-call weight `opX o x` over the operator calls
that the evaluation of `e` at `ρ` actually performs (taken branches only; bounded loops over the
iterations actually run). It is clause-for-clause the recursion of the Word-RAM `exprExtra E`
with `opX := E.opX`, so a compiler built on any core consumes it unchanged.

* `exprWork_le_cost_on`: if `opX o x ≤ cOp * O.cost o` on ops in `P`, then
  `exprWork opX e ρ ≤ cOp * e.cost` (the static `Expr.cost` bound).
* `exprWork_le_add`, `exprWork_mul`: subadditivity and homogeneity in `opX`.
-/
open ReductionDsl (Env Expr Ops Sig Ty)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.Work

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Env Ops Expr)

variable {S : Sig} {O : Ops S}

/-- Work of a bounded loop: the body's work summed over the (at most `K`) iterations. -/
@[expose] def loopX {α : Type} (K : ℕ) (xs : List α) (f : α → ℕ) : ℕ := ((xs.take K).map f).sum

/-- Work of `foldr f z xs` when the step on `x` with accumulator `acc` costs `g x acc`. -/
@[expose] def foldrX {α β : Type} (f : α → β → β) (g : α → β → ℕ) : List α → β → ℕ
  | [], _ => 0
  | x :: xs, z => g x (xs.foldr f z) + foldrX f g xs z

/-- Every `.op o _` in `e` satisfies `P o`. -/
@[expose] def ExprOps (P : O.Op → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .op o a => P o ∧ ExprOps P a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => ExprOps P a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => ExprOps P a ∧ ExprOps P b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => ExprOps P a ∧ ExprOps P b ∧ ExprOps P c

/-- Dynamic per-op work of evaluating `e` at `ρ`, with per-call weight `opX`. -/
@[expose] def exprWork (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Env Γ → ℕ
  | _, _, .var _, _ => 0
  | _, _, .unit, _ => 0
  | _, _, .bool _, _ => 0
  | _, _, .nat _, _ => 0
  | _, _, .add a b, ρ => exprWork opX a ρ + exprWork opX b ρ
  | _, _, .sub a b, ρ => exprWork opX a ρ + exprWork opX b ρ
  | _, _, .mulK _ a, ρ => exprWork opX a ρ
  | _, _, .divK _ a, ρ => exprWork opX a ρ
  | _, _, .modK _ a, ρ => exprWork opX a ρ
  | _, _, .lt a b, ρ => exprWork opX a ρ + exprWork opX b ρ
  | _, _, .eqN a b, ρ => exprWork opX a ρ + exprWork opX b ρ
  | _, _, .not a, ρ => exprWork opX a ρ
  | _, _, .and a b, ρ => exprWork opX a ρ + exprWork opX b ρ
  | _, _, .ite c a b, ρ => exprWork opX c ρ + max (exprWork opX a ρ) (exprWork opX b ρ)
  | _, _, .pair a b, ρ => exprWork opX a ρ + exprWork opX b ρ
  | _, _, .fst a, ρ => exprWork opX a ρ
  | _, _, .snd a, ρ => exprWork opX a ρ
  | _, _, .inl a, ρ => exprWork opX a ρ
  | _, _, .inr a, ρ => exprWork opX a ρ
  | _, _, .none, _ => 0
  | _, _, .some a, ρ => exprWork opX a ρ
  | _, _, .caseOpt e n s, ρ =>
      exprWork opX e ρ + Option.elim (e.eval ρ) (exprWork opX n ρ) (fun v => exprWork opX s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => exprWork opX e ρ +
      Sum.elim (fun a => exprWork opX l (.cons a ρ)) (fun b => exprWork opX r (.cons b ρ)) (e.eval ρ)
  | _, _, .letE x b, ρ => exprWork opX x ρ + exprWork opX b (.cons (x.eval ρ) ρ)
  | _, _, .op o a, ρ => exprWork opX a ρ + opX o (a.eval ρ)
  | _, _, .nil, _ => 0
  | _, _, .cons x l, ρ => exprWork opX x ρ + exprWork opX l ρ
  | _, _, .len l, ρ => exprWork opX l ρ
  | _, _, .take n l, ρ => exprWork opX n ρ + exprWork opX l ρ
  | _, _, .appendL _ a b, ρ => exprWork opX a ρ + exprWork opX b ρ
  | _, _, .findB K l q, ρ => exprWork opX l ρ + loopX K (l.eval ρ) (fun x => exprWork opX q (.cons x ρ))
  | _, _, .anyB K l q, ρ => exprWork opX l ρ + loopX K (l.eval ρ) (fun x => exprWork opX q (.cons x ρ))
  | _, _, .mapB K l f, ρ => exprWork opX l ρ + loopX K (l.eval ρ) (fun x => exprWork opX f (.cons x ρ))
  | _, _, .foldrB K l z f, ρ => exprWork opX l ρ + exprWork opX z ρ +
      foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => exprWork opX f (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)
  | _, _, .tconst a, ρ => exprWork opX a ρ
  | _, _, .tget m i, ρ => exprWork opX m ρ + exprWork opX i ρ
  | _, _, .tset m i a, ρ => exprWork opX m ρ + exprWork opX i ρ + exprWork opX a ρ

theorem loopX_le_mul {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ} (hf : ∀ x, f x ≤ c) :
    loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum (fun x _ => hf x)
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  have h3 : (xs.take K).length ≤ K := by simp only [List.length_take]; omega
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ K * c := Nat.mul_le_mul_right c h3

theorem foldrX_le_length_mul {α β : Type} (f : α → β → β) {g : α → β → ℕ} (c : ℕ)
    (hg : ∀ x acc, g x acc ≤ c) : ∀ (xs : List α) (z : β), foldrX f g xs z ≤ xs.length * c
  | [], _ => Nat.zero_le _
  | x :: xs, z => by
      have ih := foldrX_le_length_mul f c hg xs z
      have hx := hg x (xs.foldr f z)
      simp only [foldrX, List.length_cons, Nat.succ_mul]; omega

theorem foldrX_le_mul {α β : Type} (f : α → β → β) {g : α → β → ℕ} (K c : ℕ) (xs : List α)
    (z : β) (hg : ∀ x acc, g x acc ≤ c) : foldrX f g (xs.take K) z ≤ K * c := by
  have h := foldrX_le_length_mul f c hg (xs.take K) z
  have h3 : (xs.take K).length ≤ K := by simp only [List.length_take]; omega
  exact h.trans (Nat.mul_le_mul_right c h3)

theorem loopX_le_add {α : Type} (K : ℕ) (xs : List α) (f g h : α → ℕ) (hf : ∀ x, f x ≤ g x + h x) :
    loopX K xs f ≤ loopX K xs g + loopX K xs h := by
  unfold loopX
  rw [← List.sum_map_add]
  exact List.sum_le_sum (fun x _ => hf x)

theorem foldrX_le_add {α β : Type} (f : α → β → β) (g g₁ g₂ : α → β → ℕ)
    (hg : ∀ x acc, g x acc ≤ g₁ x acc + g₂ x acc) :
    ∀ (xs : List α) (z : β), foldrX f g xs z ≤ foldrX f g₁ xs z + foldrX f g₂ xs z
  | [], _ => Nat.zero_le _
  | x :: xs, z => by
      have ih := foldrX_le_add f g g₁ g₂ hg xs z
      have hx := hg x (xs.foldr f z)
      simp only [foldrX]; omega

theorem loopX_mul {α : Type} (K κ : ℕ) (xs : List α) (f : α → ℕ) :
    loopX K xs (fun x => κ * f x) = κ * loopX K xs f := by
  unfold loopX
  rw [List.sum_map_mul_left]

theorem foldrX_mul {α β : Type} (f : α → β → β) (g : α → β → ℕ) (κ : ℕ) :
    ∀ (xs : List α) (z : β), foldrX f (fun x acc => κ * g x acc) xs z = κ * foldrX f g xs z
  | [], _ => by simp only [foldrX, Nat.mul_zero]
  | x :: xs, z => by simp only [foldrX, foldrX_mul f g κ xs z, Nat.mul_add]

/-- Static bound: per-call work at most `cOp * O.cost o` gives total work at most `cOp * e.cost`. -/
theorem exprWork_le_cost_on {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop} {cOp : ℕ}
    (hop : ∀ (o : O.Op), P o → ∀ (x : (O.dom o).denote), opX o x ≤ cOp * O.cost o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e → ∀ (ρ : Env Γ),
      exprWork opX e ρ ≤ cOp * e.cost
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => Nat.zero_le _
  | _, _, .op o a, he, ρ => by
      have iha := exprWork_le_cost_on hop a he.2 ρ
      have ho := hop o he.1 (a.eval ρ)
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add]; omega
  | _, _, .mulK _ a, he, ρ | _, _, .divK _ a, he, ρ | _, _, .modK _ a, he, ρ => by
      have iha := exprWork_le_cost_on hop a he ρ
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add]; omega
  | _, _, .not a, he, ρ | _, _, .fst a, he, ρ | _, _, .snd a, he, ρ | _, _, .inl a, he, ρ
  | _, _, .inr a, he, ρ | _, _, .some a, he, ρ | _, _, .len a, he, ρ | _, _, .tconst a, he, ρ => by
      have iha := exprWork_le_cost_on hop a he ρ
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .add a b, he, ρ | _, _, .sub a b, he, ρ | _, _, .lt a b, he, ρ | _, _, .eqN a b, he, ρ
  | _, _, .and a b, he, ρ | _, _, .pair a b, he, ρ | _, _, .cons a b, he, ρ | _, _, .take a b, he, ρ
  | _, _, .appendL _ a b, he, ρ | _, _, .tget a b, he, ρ => by
      have iha := exprWork_le_cost_on hop a he.1 ρ
      have ihb := exprWork_le_cost_on hop b he.2 ρ
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .letE a b, he, ρ => by
      have iha := exprWork_le_cost_on hop a he.1 ρ
      have ihb := exprWork_le_cost_on hop b he.2 (.cons (a.eval ρ) ρ)
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .tset m i a, he, ρ => by
      have ihm := exprWork_le_cost_on hop m he.1 ρ
      have ihi := exprWork_le_cost_on hop i he.2.1 ρ
      have iha := exprWork_le_cost_on hop a he.2.2 ρ
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add]; omega
  | _, _, .ite c a b, he, ρ => by
      have ihc := exprWork_le_cost_on hop c he.1 ρ
      have iha := exprWork_le_cost_on hop a he.2.1 ρ
      have ihb := exprWork_le_cost_on hop b he.2.2 ρ
      have hmax : max (exprWork opX a ρ) (exprWork opX b ρ) ≤ cOp * max a.cost b.cost :=
        max_le (le_trans iha (Nat.mul_le_mul_left cOp (Nat.le_max_left _ _)))
          (le_trans ihb (Nat.mul_le_mul_left cOp (Nat.le_max_right _ _)))
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .caseOpt e n s, he, ρ => by
      have ihe := exprWork_le_cost_on hop e he.1 ρ
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]
      cases e.eval ρ with
      | none =>
          have ihn := le_trans (exprWork_le_cost_on hop n he.2.1 ρ)
            (Nat.mul_le_mul_left cOp (Nat.le_max_left n.cost s.cost))
          simp only [Option.elim]; omega
      | some v =>
          have ihs := le_trans (exprWork_le_cost_on hop s he.2.2 (.cons v ρ))
            (Nat.mul_le_mul_left cOp (Nat.le_max_right n.cost s.cost))
          simp only [Option.elim]; omega
  | _, _, .caseSum e l r, he, ρ => by
      have ihe := exprWork_le_cost_on hop e he.1 ρ
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]
      cases e.eval ρ with
      | inl v =>
          have ihl := le_trans (exprWork_le_cost_on hop l he.2.1 (.cons v ρ))
            (Nat.mul_le_mul_left cOp (Nat.le_max_left l.cost r.cost))
          simp only [Sum.elim_inl]; omega
      | inr v =>
          have ihr := le_trans (exprWork_le_cost_on hop r he.2.2 (.cons v ρ))
            (Nat.mul_le_mul_left cOp (Nat.le_max_right l.cost r.cost))
          simp only [Sum.elim_inr]; omega
  | _, _, .findB K l q, he, ρ | _, _, .anyB K l q, he, ρ | _, _, .mapB K l q, he, ρ => by
      have ihl := exprWork_le_cost_on hop l he.1 ρ
      have hloop : loopX K (l.eval ρ) (fun x => exprWork opX q (.cons x ρ)) ≤ K * (cOp * q.cost) :=
        loopX_le_mul K (cOp * q.cost) (l.eval ρ) (fun x => exprWork_le_cost_on hop q he.2 (.cons x ρ))
      rw [Nat.mul_left_comm] at hloop
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .foldrB K l z f, he, ρ => by
      have ihl := exprWork_le_cost_on hop l he.1 ρ
      have ihz := exprWork_le_cost_on hop z he.2.1 ρ
      have hfx : foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => exprWork opX f (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ) ≤
          K * (cOp * f.cost) :=
        foldrX_le_mul _ K (cOp * f.cost) (l.eval ρ) (z.eval ρ)
          (fun x acc => exprWork_le_cost_on hop f he.2.2 (.cons x (.cons acc ρ)))
      rw [Nat.mul_left_comm] at hfx
      simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega

/-- Subadditivity of `exprWork` in the per-op extra time (on ops satisfying `P`). -/
theorem exprWork_le_add {f f₁ f₂ : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    (hop : ∀ (o : O.Op), P o → ∀ (x : (O.dom o).denote), f o x ≤ f₁ o x + f₂ o x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e → ∀ (ρ : Env Γ),
      exprWork f e ρ ≤ exprWork f₁ e ρ + exprWork f₂ e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => Nat.zero_le _
  | _, _, .op o a, he, ρ => by
      have iha := exprWork_le_add hop a he.2 ρ
      have ho := hop o he.1 (a.eval ρ)
      simp only [exprWork]; omega
  | _, _, .mulK _ a, he, ρ | _, _, .divK _ a, he, ρ | _, _, .modK _ a, he, ρ
  | _, _, .not a, he, ρ | _, _, .fst a, he, ρ | _, _, .snd a, he, ρ | _, _, .inl a, he, ρ
  | _, _, .inr a, he, ρ | _, _, .some a, he, ρ | _, _, .len a, he, ρ | _, _, .tconst a, he, ρ => by
      have iha := exprWork_le_add hop a he ρ
      simp only [exprWork]; omega
  | _, _, .add a b, he, ρ | _, _, .sub a b, he, ρ | _, _, .lt a b, he, ρ | _, _, .eqN a b, he, ρ
  | _, _, .and a b, he, ρ | _, _, .pair a b, he, ρ | _, _, .cons a b, he, ρ | _, _, .take a b, he, ρ
  | _, _, .appendL _ a b, he, ρ | _, _, .tget a b, he, ρ => by
      have iha := exprWork_le_add hop a he.1 ρ
      have ihb := exprWork_le_add hop b he.2 ρ
      simp only [exprWork]; omega
  | _, _, .letE a b, he, ρ => by
      have iha := exprWork_le_add hop a he.1 ρ
      have ihb := exprWork_le_add hop b he.2 (.cons (a.eval ρ) ρ)
      simp only [exprWork]; omega
  | _, _, .tset m i a, he, ρ => by
      have ihm := exprWork_le_add hop m he.1 ρ
      have ihi := exprWork_le_add hop i he.2.1 ρ
      have iha := exprWork_le_add hop a he.2.2 ρ
      simp only [exprWork]; omega
  | _, _, .ite c a b, he, ρ => by
      have ihc := exprWork_le_add hop c he.1 ρ
      have iha := exprWork_le_add hop a he.2.1 ρ
      have ihb := exprWork_le_add hop b he.2.2 ρ
      simp only [exprWork]; omega
  | _, _, .caseOpt e n s, he, ρ => by
      have ihe := exprWork_le_add hop e he.1 ρ
      simp only [exprWork]
      cases e.eval ρ with
      | none =>
          have ihn := exprWork_le_add hop n he.2.1 ρ
          simp only [Option.elim]; omega
      | some v =>
          have ihs := exprWork_le_add hop s he.2.2 (.cons v ρ)
          simp only [Option.elim]; omega
  | _, _, .caseSum e l r, he, ρ => by
      have ihe := exprWork_le_add hop e he.1 ρ
      simp only [exprWork]
      cases e.eval ρ with
      | inl v =>
          have ihl := exprWork_le_add hop l he.2.1 (.cons v ρ)
          simp only [Sum.elim_inl]; omega
      | inr v =>
          have ihr := exprWork_le_add hop r he.2.2 (.cons v ρ)
          simp only [Sum.elim_inr]; omega
  | _, _, .findB K l q, he, ρ | _, _, .anyB K l q, he, ρ | _, _, .mapB K l q, he, ρ => by
      have ihl := exprWork_le_add hop l he.1 ρ
      have hq := loopX_le_add K (l.eval ρ) _ _ _
        (fun x => exprWork_le_add hop q he.2 (.cons x ρ))
      simp only [exprWork]; omega
  | _, _, .foldrB K l z f, he, ρ => by
      have ihl := exprWork_le_add hop l he.1 ρ
      have ihz := exprWork_le_add hop z he.2.1 ρ
      have hf := foldrX_le_add (fun x acc => f.eval (.cons x (.cons acc ρ))) _ _ _
        (fun x acc => exprWork_le_add hop f he.2.2 (.cons x (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ)
      simp only [exprWork]; omega

/-- `exprWork` is homogeneous in the per-op extra time. -/
theorem exprWork_mul (f : (o : O.Op) → (O.dom o).denote → ℕ) (κ : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      exprWork (fun o x => κ * f o x) e ρ = κ * exprWork f e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => by simp only [exprWork, Nat.mul_zero]
  | _, _, .op o a, ρ => by
      simp only [exprWork, exprWork_mul f κ a ρ, Nat.mul_add]
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ
  | _, _, .not a, ρ | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ
  | _, _, .inr a, ρ | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => by
      simp only [exprWork, exprWork_mul f κ a ρ]
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => by
      simp only [exprWork, exprWork_mul f κ a ρ, exprWork_mul f κ b ρ,
        Nat.mul_add]
  | _, _, .letE a b, ρ => by
      simp only [exprWork, exprWork_mul f κ a ρ, exprWork_mul f κ b,
        Nat.mul_add]
  | _, _, .tset m i a, ρ => by
      simp only [exprWork, exprWork_mul f κ m ρ, exprWork_mul f κ i ρ,
        exprWork_mul f κ a ρ, Nat.mul_add]
  | _, _, .ite c a b, ρ => by
      simp only [exprWork, exprWork_mul f κ c ρ, exprWork_mul f κ a ρ,
        exprWork_mul f κ b ρ, Nat.mul_add, Nat.mul_max_mul_left]
  | _, _, .caseOpt e n s, ρ => by
      simp only [exprWork, exprWork_mul f κ e ρ, Nat.mul_add]
      cases e.eval ρ with
      | none => simp only [Option.elim, exprWork_mul f κ n ρ]
      | some v => simp only [Option.elim, exprWork_mul f κ s]
  | _, _, .caseSum e l r, ρ => by
      simp only [exprWork, exprWork_mul f κ e ρ, Nat.mul_add]
      cases e.eval ρ with
      | inl v => simp only [Sum.elim_inl, exprWork_mul f κ l]
      | inr v => simp only [Sum.elim_inr, exprWork_mul f κ r]
  | _, _, .findB K l q, ρ | _, _, .anyB K l q, ρ | _, _, .mapB K l q, ρ => by
      simp only [exprWork, exprWork_mul f κ l ρ, exprWork_mul f κ q,
        loopX_mul, Nat.mul_add]
  | _, _, .foldrB K l z g, ρ => by
      simp only [exprWork, exprWork_mul f κ l ρ, exprWork_mul f κ z ρ,
        exprWork_mul f κ g, foldrX_mul, Nat.mul_add]

end Computational.Proofs.ReductionDsl.CostAlg.Work
