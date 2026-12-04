/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest  -- proof-setup: allow-public-import

/-!
# G3: per-op honest work against the static I/O charge `Expr.ioCharge W`

Untrusted, core-generic. This file connects the dynamic per-call I/O work
`exprIO e ρ = exprWork O.ioW e ρ` to the static charge `Expr.ioCharge W` of the honest core.

* `ExprCalls Q e ρ` says that every operator call `O.eval o x` which `exprWork` charges (both `ite`
  arms, taken `caseOpt`/`caseSum` arms, and at most `K` loop iterations) satisfies `Q o x`. It is the
  interface to the run-fit layer (B2 / G2). There, `Q := IoCapped W` is discharged from `Ty.Fits` of
  the call arguments and results.
* `exprWork_mono_calls`: pointwise `f ≤ g` on the charged calls gives `exprWork f ≤ exprWork g`.
* `exprWork_capW_le_ioCharge`: `exprWork` at the static per-op cap `capW W o` is at most `e.ioCharge W`.
* `exprIO_le_ioCharge`: if every charged call is `IoCapped W`, then `exprIO e ρ ≤ e.ioCharge W`.
* `exprWork_le_honest_static` (**G3 headline, additive model**): `OpTableOKHonestOn opX P κop` gives
  `exprWork opX e ρ ≤ κop * e.cost + κop * e.ioCharge W`.
* `exprWork_le_cost_of_calls` and `exprWork_le_mulHonest` cover the **multiplicative model**
  `opX o x ≤ κop * O.cost o * (1 + O.ioW o x)`. With a uniform per-op cap `capW W o ≤ Mop`, this
  gives `exprWork opX e ρ ≤ κop * (1 + Mop) * e.cost`.
-/
open ReductionDsl (Env Expr Ops Sig Ty)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.IoWork

open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (exprIO exprWork_le_honest
  OpTableOKHonestOn)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_cost_on foldrX
  foldrX_le_mul loopX loopX_le_mul)

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Env Ops Expr)

variable {S : Sig} {O : Ops S}

/-- Every accumulator step of `foldr f z xs` satisfies `Q` (mirrors `foldrX`). -/
@[expose] def foldrAll {α β : Type} (f : α → β → β) (Q : α → β → Prop) : List α → β → Prop
  | [], _ => True
  | x :: xs, z => Q x (xs.foldr f z) ∧ foldrAll f Q xs z

/-- Every operator call charged by `exprWork _ e ρ` satisfies `Q`. -/
@[expose] def ExprCalls (Q : (o : O.Op) → (O.dom o).denote → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Env Γ → Prop
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => True
  | _, _, .op o a, ρ => ExprCalls Q a ρ ∧ Q o (a.eval ρ)
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => ExprCalls Q a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => ExprCalls Q a ρ ∧ ExprCalls Q b ρ
  | _, _, .letE a b, ρ => ExprCalls Q a ρ ∧ ExprCalls Q b (.cons (a.eval ρ) ρ)
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ =>
      ExprCalls Q c ρ ∧ ExprCalls Q a ρ ∧ ExprCalls Q b ρ
  | _, _, .caseOpt e n s, ρ =>
      ExprCalls Q e ρ ∧ Option.elim (e.eval ρ) (ExprCalls Q n ρ) (fun v => ExprCalls Q s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => ExprCalls Q e ρ ∧
      Sum.elim (fun a => ExprCalls Q l (.cons a ρ)) (fun b => ExprCalls Q r (.cons b ρ)) (e.eval ρ)
  | _, _, .findB K l q, ρ | _, _, .anyB K l q, ρ | _, _, .mapB K l q, ρ =>
      ExprCalls Q l ρ ∧ ∀ x ∈ (l.eval ρ).take K, ExprCalls Q q (.cons x ρ)
  | _, _, .foldrB K l z f, ρ => ExprCalls Q l ρ ∧ ExprCalls Q z ρ ∧
      foldrAll (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => ExprCalls Q f (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)

theorem loopX_mono {α : Type} (K : ℕ) (xs : List α) {f g : α → ℕ}
    (h : ∀ x ∈ xs.take K, f x ≤ g x) : loopX K xs f ≤ loopX K xs g := by
  unfold loopX
  exact List.sum_le_sum h

theorem foldrX_mono {α β : Type} (f : α → β → β) {g h : α → β → ℕ} :
    ∀ (xs : List α) (z : β), foldrAll f (fun x acc => g x acc ≤ h x acc) xs z →
      foldrX f g xs z ≤ foldrX f h xs z
  | [], _, _ => le_rfl
  | _ :: xs, z, hc => by
      have ih := foldrX_mono f xs z hc.2
      have hx := hc.1
      simp only [foldrX]; omega

theorem foldrAll_imp {α β : Type} (f : α → β → β) {Q R : α → β → Prop}
    (hQR : ∀ x acc, Q x acc → R x acc) :
    ∀ (xs : List α) (z : β), foldrAll f Q xs z → foldrAll f R xs z
  | [], _, _ => trivial
  | _ :: xs, z, hc => ⟨hQR _ _ hc.1, foldrAll_imp f hQR xs z hc.2⟩

/-- Monotonicity of `exprWork` in the per-call weight, on the calls actually charged. -/
theorem exprWork_mono_calls {f g : (o : O.Op) → (O.dom o).denote → ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      ExprCalls (fun o x => f o x ≤ g o x) e ρ → exprWork f e ρ ≤ exprWork g e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => le_rfl
  | _, _, .op o a, ρ, hc => by
      have iha := exprWork_mono_calls a ρ hc.1
      have ho := hc.2
      simp only [exprWork]; omega
  | _, _, .mulK _ a, ρ, hc | _, _, .divK _ a, ρ, hc | _, _, .modK _ a, ρ, hc
  | _, _, .not a, ρ, hc | _, _, .fst a, ρ, hc | _, _, .snd a, ρ, hc | _, _, .inl a, ρ, hc
  | _, _, .inr a, ρ, hc | _, _, .some a, ρ, hc | _, _, .len a, ρ, hc
  | _, _, .tconst a, ρ, hc => by
      have iha := exprWork_mono_calls a ρ hc
      simp only [exprWork]; omega
  | _, _, .add a b, ρ, hc | _, _, .sub a b, ρ, hc | _, _, .lt a b, ρ, hc | _, _, .eqN a b, ρ, hc
  | _, _, .and a b, ρ, hc | _, _, .pair a b, ρ, hc | _, _, .cons a b, ρ, hc
  | _, _, .take a b, ρ, hc | _, _, .appendL _ a b, ρ, hc | _, _, .tget a b, ρ, hc => by
      have iha := exprWork_mono_calls a ρ hc.1
      have ihb := exprWork_mono_calls b ρ hc.2
      simp only [exprWork]; omega
  | _, _, .letE a b, ρ, hc => by
      have iha := exprWork_mono_calls a ρ hc.1
      have ihb := exprWork_mono_calls b _ hc.2
      simp only [exprWork]; omega
  | _, _, .ite c a b, ρ, hc | _, _, .tset c a b, ρ, hc => by
      have ihc := exprWork_mono_calls c ρ hc.1
      have iha := exprWork_mono_calls a ρ hc.2.1
      have ihb := exprWork_mono_calls b ρ hc.2.2
      simp only [exprWork]; omega
  | _, _, .caseOpt e n s, ρ, hc => by
      have ihe := exprWork_mono_calls e ρ hc.1
      have h2 := hc.2
      simp only [exprWork]
      cases hv : e.eval ρ with
      | none =>
          rw [hv] at h2
          have ihn := exprWork_mono_calls n ρ h2
          simp only [Option.elim]; omega
      | some v =>
          rw [hv] at h2
          have ihs := exprWork_mono_calls s _ h2
          simp only [Option.elim]; omega
  | _, _, .caseSum e l r, ρ, hc => by
      have ihe := exprWork_mono_calls e ρ hc.1
      have h2 := hc.2
      simp only [exprWork]
      cases hv : e.eval ρ with
      | inl v =>
          rw [hv] at h2
          have ihl := exprWork_mono_calls l _ h2
          simp only [Sum.elim_inl]; omega
      | inr v =>
          rw [hv] at h2
          have ihr := exprWork_mono_calls r _ h2
          simp only [Sum.elim_inr]; omega
  | _, _, .findB K l q, ρ, hc | _, _, .anyB K l q, ρ, hc | _, _, .mapB K l q, ρ, hc => by
      have ihl := exprWork_mono_calls l ρ hc.1
      have hq := loopX_mono K (l.eval ρ) (fun x hx => exprWork_mono_calls q _ (hc.2 x hx))
      simp only [exprWork]; omega
  | _, _, .foldrB K l z f', ρ, hc => by
      have ihl := exprWork_mono_calls l ρ hc.1
      have ihz := exprWork_mono_calls z ρ hc.2.1
      have hf := foldrX_mono (fun x acc => f'.eval (.cons x (.cons acc ρ))) ((l.eval ρ).take K)
        (z.eval ρ) (foldrAll_imp _ (fun x acc h => exprWork_mono_calls f' _ h) _ _ hc.2.2)
      simp only [exprWork]; omega

/-- Static per-op I/O cap at width `W`: the input and output caps of `o`. -/
@[expose] def capW (W : ℕ) (o : O.Op) : ℕ := (O.dom o).ioCap W + (O.cod o).ioCap W

/-- The call `O.eval o x` moves at most its static cap of I/O words. -/
@[expose] def IoCapped (W : ℕ) (o : O.Op) (x : (O.dom o).denote) : Prop := O.ioW o x ≤ capW W o

/-- The static per-op cap summed over the charged calls is at most `Expr.ioCharge W`. -/
theorem exprWork_capW_le_ioCharge (W : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      exprWork (fun o _ => capW W o) e ρ ≤ e.ioCharge W
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => Nat.zero_le _
  | _, _, .op o a, ρ => by
      have iha := exprWork_capW_le_ioCharge W a ρ
      have hcap : capW (O := O) W o = (O.dom o).ioCap W + (O.cod o).ioCap W := rfl
      simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ
  | _, _, .not a, ρ | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ
  | _, _, .inr a, ρ | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => by
      have iha := exprWork_capW_le_ioCharge W a ρ
      simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => by
      have iha := exprWork_capW_le_ioCharge W a ρ
      have ihb := exprWork_capW_le_ioCharge W b ρ
      simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | _, _, .letE a b, ρ => by
      have iha := exprWork_capW_le_ioCharge W a ρ
      have ihb := exprWork_capW_le_ioCharge W b (.cons (a.eval ρ) ρ)
      simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | _, _, .tset m i a, ρ => by
      have ihm := exprWork_capW_le_ioCharge W m ρ
      have ihi := exprWork_capW_le_ioCharge W i ρ
      have iha := exprWork_capW_le_ioCharge W a ρ
      simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | _, _, .ite c a b, ρ => by
      have ihc := exprWork_capW_le_ioCharge W c ρ
      have iha := exprWork_capW_le_ioCharge W a ρ
      have ihb := exprWork_capW_le_ioCharge W b ρ
      simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | _, _, .caseOpt e n s, ρ => by
      have ihe := exprWork_capW_le_ioCharge W e ρ
      simp only [exprWork, ReductionDsl.Expr.ioCharge]
      cases e.eval ρ with
      | none =>
          have ihn := exprWork_capW_le_ioCharge W n ρ
          simp only [Option.elim]; omega
      | some v =>
          have ihs := exprWork_capW_le_ioCharge W s (.cons v ρ)
          simp only [Option.elim]; omega
  | _, _, .caseSum e l r, ρ => by
      have ihe := exprWork_capW_le_ioCharge W e ρ
      simp only [exprWork, ReductionDsl.Expr.ioCharge]
      cases e.eval ρ with
      | inl v =>
          have ihl := exprWork_capW_le_ioCharge W l (.cons v ρ)
          simp only [Sum.elim_inl]; omega
      | inr v =>
          have ihr := exprWork_capW_le_ioCharge W r (.cons v ρ)
          simp only [Sum.elim_inr]; omega
  | _, _, .findB K l q, ρ | _, _, .anyB K l q, ρ | _, _, .mapB K l q, ρ => by
      have ihl := exprWork_capW_le_ioCharge W l ρ
      have hloop := loopX_le_mul K (q.ioCharge W) (l.eval ρ)
        (fun x => exprWork_capW_le_ioCharge W q (.cons x ρ))
      simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | _, _, .foldrB K l z f, ρ => by
      have ihl := exprWork_capW_le_ioCharge W l ρ
      have ihz := exprWork_capW_le_ioCharge W z ρ
      have hfx := foldrX_le_mul (fun x acc => f.eval (.cons x (.cons acc ρ))) K (f.ioCharge W)
        (l.eval ρ) (z.eval ρ) (fun x acc => exprWork_capW_le_ioCharge W f (.cons x (.cons acc ρ)))
      simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega

/-- **Dynamic I/O is bounded by the static charge** when every charged call is `IoCapped W`. -/
theorem exprIO_le_ioCharge (W : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ)
    (hc : ExprCalls (IoCapped W) e ρ) : exprIO e ρ ≤ e.ioCharge W :=
  (exprWork_mono_calls (g := fun o _ => capW W o) e ρ hc).trans (exprWork_capW_le_ioCharge W e ρ)

/-- **G3 headline (additive honest model).** An honest op table at slope `κop`, with every charged
call `IoCapped W`, bounds the per-op work by `κop` times the static honest charge
`e.cost + e.ioCharge W`. -/
theorem exprWork_le_honest_static {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop : ℕ} (h : OpTableOKHonestOn opX P κop) (W : ℕ) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ) (hc : ExprCalls (IoCapped W) e ρ) :
    exprWork opX e ρ ≤ κop * e.cost + κop * e.ioCharge W := by
  have h1 := exprWork_le_honest h e he ρ
  have h2 := Nat.mul_le_mul_left κop (exprIO_le_ioCharge W e ρ hc)
  omega

/-- Static cost bound from a per-call bound that holds only on the charged calls. -/
theorem exprWork_le_cost_of_calls {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {cOp : ℕ} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ)
    (hc : ExprCalls (fun o x => opX o x ≤ cOp * O.cost o) e ρ) :
    exprWork opX e ρ ≤ cOp * e.cost :=
  (exprWork_mono_calls (g := fun o _ => cOp * O.cost o) e ρ hc).trans
    (exprWork_le_cost_on (P := P) (fun _ _ _ => le_rfl) e he ρ)

theorem ExprCalls.imp {Q R : (o : O.Op) → (O.dom o).denote → Prop}
    (hQR : ∀ o x, Q o x → R o x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), ExprCalls Q e ρ → ExprCalls R e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .op _ a, ρ, hc => ⟨ExprCalls.imp hQR a ρ hc.1, hQR _ _ hc.2⟩
  | _, _, .mulK _ a, ρ, hc | _, _, .divK _ a, ρ, hc | _, _, .modK _ a, ρ, hc
  | _, _, .not a, ρ, hc | _, _, .fst a, ρ, hc | _, _, .snd a, ρ, hc | _, _, .inl a, ρ, hc
  | _, _, .inr a, ρ, hc | _, _, .some a, ρ, hc | _, _, .len a, ρ, hc
  | _, _, .tconst a, ρ, hc => ExprCalls.imp hQR a ρ hc
  | _, _, .add a b, ρ, hc | _, _, .sub a b, ρ, hc | _, _, .lt a b, ρ, hc | _, _, .eqN a b, ρ, hc
  | _, _, .and a b, ρ, hc | _, _, .pair a b, ρ, hc | _, _, .cons a b, ρ, hc
  | _, _, .take a b, ρ, hc | _, _, .appendL _ a b, ρ, hc | _, _, .tget a b, ρ, hc =>
      ⟨ExprCalls.imp hQR a ρ hc.1, ExprCalls.imp hQR b ρ hc.2⟩
  | _, _, .letE a b, ρ, hc => ⟨ExprCalls.imp hQR a ρ hc.1, ExprCalls.imp hQR b _ hc.2⟩
  | _, _, .ite c a b, ρ, hc | _, _, .tset c a b, ρ, hc =>
      ⟨ExprCalls.imp hQR c ρ hc.1, ExprCalls.imp hQR a ρ hc.2.1, ExprCalls.imp hQR b ρ hc.2.2⟩
  | _, _, .caseOpt e n s, ρ, hc => by
      refine ⟨ExprCalls.imp hQR e ρ hc.1, ?_⟩
      have h2 := hc.2
      cases hv : e.eval ρ with
      | none => rw [hv] at h2; exact ExprCalls.imp hQR n ρ h2
      | some v => rw [hv] at h2; exact ExprCalls.imp hQR s _ h2
  | _, _, .caseSum e l r, ρ, hc => by
      refine ⟨ExprCalls.imp hQR e ρ hc.1, ?_⟩
      have h2 := hc.2
      cases hv : e.eval ρ with
      | inl v => rw [hv] at h2; exact ExprCalls.imp hQR l _ h2
      | inr v => rw [hv] at h2; exact ExprCalls.imp hQR r _ h2
  | _, _, .findB _ l q, ρ, hc | _, _, .anyB _ l q, ρ, hc | _, _, .mapB _ l q, ρ, hc =>
      ⟨ExprCalls.imp hQR l ρ hc.1, fun x hx => ExprCalls.imp hQR q _ (hc.2 x hx)⟩
  | _, _, .foldrB _ l z f, ρ, hc =>
      ⟨ExprCalls.imp hQR l ρ hc.1, ExprCalls.imp hQR z ρ hc.2.1,
        foldrAll_imp _ (fun _ _ h => ExprCalls.imp hQR f _ h) _ _ hc.2.2⟩

/-- Multiplicative honest op table: `opX o x ≤ κop * O.cost o * (1 + O.ioW o x)` on ops in `P`. -/
@[expose] def OpTableOKMulOn (opX : (o : O.Op) → (O.dom o).denote → ℕ) (P : O.Op → Prop) (κop : ℕ) :
    Prop :=
  ∀ (o : O.Op), P o → ∀ (x : (O.dom o).denote), opX o x ≤ κop * O.cost o * (1 + O.ioW o x)

/-- On ops with `1 ≤ O.cost o`, the additive table implies the multiplicative one at the same slope
(`cost + io ≤ cost * (1 + io)`). -/
theorem OpTableOKHonestOn.toMul {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop : ℕ} (h : OpTableOKHonestOn opX P κop) (hc1 : ∀ o, P o → 1 ≤ O.cost o) :
    OpTableOKMulOn opX P κop := by
  intro o ho x
  have h1 := h o ho x
  have hc := hc1 o ho
  simp only [ReductionDsl.Ops.honestCost] at h1
  have : O.cost o + O.ioW o x ≤ O.cost o * (1 + O.ioW o x) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hc) _
  calc opX o x ≤ κop * (O.cost o + O.ioW o x) := h1
    _ ≤ κop * (O.cost o * (1 + O.ioW o x)) := Nat.mul_le_mul_left κop this
    _ = κop * O.cost o * (1 + O.ioW o x) := (Nat.mul_assoc _ _ _).symm

/-- **G3, multiplicative model.** With a uniform per-op cap `capW W o ≤ Mop` on ops in `P` and every
charged call `IoCapped W`, the per-op work is at most `κop * (1 + Mop) * e.cost`. -/
theorem exprWork_le_mulHonest {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop Mop : ℕ} (h : OpTableOKMulOn opX P κop) (W : ℕ) (hM : ∀ o, P o → capW W o ≤ Mop)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ)
    (hc : ExprCalls (fun o x => P o ∧ IoCapped W o x) e ρ) :
    exprWork opX e ρ ≤ κop * (1 + Mop) * e.cost := by
  refine exprWork_le_cost_of_calls e he ρ (ExprCalls.imp ?_ e ρ hc)
  rintro o x ⟨ho, hio⟩
  have h1 := h o ho x
  have h2 : 1 + O.ioW o x ≤ 1 + Mop := Nat.add_le_add_left (hio.trans (hM o ho)) 1
  calc opX o x ≤ κop * O.cost o * (1 + O.ioW o x) := h1
    _ ≤ κop * O.cost o * (1 + Mop) := Nat.mul_le_mul_left _ h2
    _ = κop * (1 + Mop) * O.cost o := by ring

end Computational.Proofs.ReductionDsl.CostAlg.IoWork
