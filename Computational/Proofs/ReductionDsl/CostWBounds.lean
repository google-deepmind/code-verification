/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Tactics.RdslBoundsAttr -- proof-setup: allow-public-import
public import Computational.Proofs.GameHop.ReductionDsl.CostUB -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8ExcessCosts -- proof-setup: allow-public-import

/-!
# Additive Weighted-Cost Upper Bounds & `rdsl_*_le` Tactics

Provides:
- Branch-free additive upper bounds `exprCostWUB` / `compCostWUB` on `exprCostW` / `compCostW`
  (replacing `max` with `+` to avoid exponential `split_ifs` blowup);
- Pre-indexed `@[rdsl_costW]` and `@[rdsl_excess]` simp sets covering all `Expr` / `Comp` AST
  constructors and `v0`..`v7`;
- One-line tactics `rdsl_cost_le`, `rdsl_costW_le`, `rdsl_costW_ub`, and `rdsl_excess_le`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.ReductionDsl.CostWBounds

open _root_.ReductionDsl (Sig Ty Var Ops Iface Expr Comp bits)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW
  exprCostW_rename compCostW_rename)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (exprExcessUB compExcessUB)
open Computational.Proofs.GameHop.ReductionDsl.CostUB (exprCostUB compCostUB
  exprCost_le_costUB compCost_le_costUB)

/-! ## Branch-free additive upper bounds for `exprCostW` and `compCostW` -/

@[expose] def exprCostWUB {S : Sig} {O : Ops S} (opC : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 1
  | _, _, .nat n => bits n
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .letE a b => exprCostWUB opC a + exprCostWUB opC b + 1
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => exprCostWUB opC a + bits k
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => exprCostWUB opC a + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
    exprCostWUB opC c + (exprCostWUB opC a + exprCostWUB opC b) + 1
  | _, _, .op o a => exprCostWUB opC a + opC o
  | _, _, .appendL K a b => exprCostWUB opC a + exprCostWUB opC b + K + 1
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    exprCostWUB opC l + K * (exprCostWUB opC p + 1) + 1
  | _, _, .foldrB K l z f =>
    exprCostWUB opC l + exprCostWUB opC z + K * (exprCostWUB opC f + 1) + 1
  | _, _, .tget m i => exprCostWUB opC m + exprCostWUB opC i + 64
  | _, _, .tset m i a => exprCostWUB opC m + exprCostWUB opC i + exprCostWUB opC a + 128

@[expose] def compCostWUB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprCostWUB opC e + 1
  | _, _, .bind c k => compCostWUB opC sC qC c + compCostWUB opC sC qC k + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    exprCostWUB opC b + (compCostWUB opC sC qC c + compCostWUB opC sC qC d) + 1
  | _, _, .sample s e => exprCostWUB opC e + sC s
  | _, _, .query g e => exprCostWUB opC e + qC g
  | _, _, .iter n e body => exprCostWUB opC e + n * (compCostWUB opC sC qC body + 1) + 1
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
    exprCostWUB opC l + K * (compCostWUB opC sC qC p + 1) + 1
  | _, _, .consumeFirstM K l p mk =>
    exprCostWUB opC l + K * (compCostWUB opC sC qC p + exprCostWUB opC mk + 1) + 1
  | _, _, .foldM K l z f =>
    exprCostWUB opC l + exprCostWUB opC z + K * (compCostWUB opC sC qC f + 1) + 1

theorem exprCostW_le_costWUB {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprCostW opC e ≤ exprCostWUB opC e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | op _ _ ih =>
    simp only [exprCostW, exprCostWUB]; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
    simp only [exprCostW, exprCostWUB]; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
    simp only [exprCostW, exprCostWUB]; omega
  | findB K _ _ ihl ihp | anyB K _ _ ihl ihp | mapB K _ _ ihl ihp =>
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ihp 1)
    simp only [exprCostW, exprCostWUB]; omega
  | foldrB K _ _ _ ihl ihz ihf =>
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ihf 1)
    simp only [exprCostW, exprCostWUB]; omega

theorem compCostW_le_costWUB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compCostW opC sC qC c ≤ compCostWUB opC sC qC c := by
  induction c with
  | ret e =>
    have he := exprCostW_le_costWUB opC e
    simp only [compCostW, compCostWUB]; omega
  | bind _ _ ih1 ih2 =>
    simp only [compCostW, compCostWUB]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have hb := exprCostW_le_costWUB opC b
    simp only [compCostW, compCostWUB]; omega
  | sample _ e | query _ e =>
    have he := exprCostW_le_costWUB opC e
    simp only [compCostW, compCostWUB]; omega
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
    have he := exprCostW_le_costWUB opC e
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ih 1)
    simp only [compCostW, compCostWUB]; omega
  | consumeFirstM K l p mk ihp =>
    have hl := exprCostW_le_costWUB opC l
    have hmk := exprCostW_le_costWUB opC mk
    have hm := Nat.mul_le_mul_left K (by omega : compCostW opC sC qC p + exprCostW opC mk + 1 ≤
      compCostWUB opC sC qC p + exprCostWUB opC mk + 1)
    simp only [compCostW, compCostWUB]; omega
  | foldM K l z _ ihf =>
    have hl := exprCostW_le_costWUB opC l
    have hz := exprCostW_le_costWUB opC z
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ihf 1)
    simp only [compCostW, compCostWUB]; omega

/-! ## `@[rdsl_costW]` simp lemmas for `exprCostW`, `compCostW`, `exprCostWUB`, `compCostWUB` -/

attribute [rdsl_costW] exprCostW_rename compCostW_rename

@[rdsl_costW] theorem exprCostW_var {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (v : Var Γ t) : exprCostW opC (.var v) = 1 := rfl
@[rdsl_costW] theorem exprCostW_v0 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {t : Ty S} {Γ : List (Ty S)} : exprCostW opC (.v0 : Expr O (t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostW_v1 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {a t : Ty S} {Γ : List (Ty S)} : exprCostW opC (.v1 : Expr O (a :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostW_v2 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {a b t : Ty S} {Γ : List (Ty S)} : exprCostW opC (.v2 : Expr O (a :: b :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostW_v3 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {a b c t : Ty S} {Γ : List (Ty S)} :
    exprCostW opC (.v3 : Expr O (a :: b :: c :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostW_v4 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {a b c d t : Ty S} {Γ : List (Ty S)} :
    exprCostW opC (.v4 : Expr O (a :: b :: c :: d :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostW_v5 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {a b c d e t : Ty S} {Γ : List (Ty S)} :
    exprCostW opC (.v5 : Expr O (a :: b :: c :: d :: e :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostW_v6 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {a b c d e f t : Ty S} {Γ : List (Ty S)} :
    exprCostW opC (.v6 : Expr O (a :: b :: c :: d :: e :: f :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostW_v7 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {a b c d e f g t : Ty S} {Γ : List (Ty S)} :
    exprCostW opC (.v7 : Expr O (a :: b :: c :: d :: e :: f :: g :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostW_unit {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)} :
    exprCostW opC (.unit : Expr O Γ .unit) = 1 := rfl
@[rdsl_costW] theorem exprCostW_bool {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (b : Bool) : exprCostW opC (.bool b : Expr O Γ .bool) = 1 := rfl
@[rdsl_costW] theorem exprCostW_nat {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (n : ℕ) : exprCostW opC (.nat n : Expr O Γ .nat) = bits n := rfl
@[rdsl_costW] theorem exprCostW_none {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} : exprCostW opC (.none : Expr O Γ (.opt t)) = 1 := rfl
@[rdsl_costW] theorem exprCostW_nil {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} : exprCostW opC (.nil : Expr O Γ (.list t)) = 1 := rfl
@[rdsl_costW] theorem exprCostW_add {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (a b : Expr O Γ .nat) : exprCostW opC (.add a b) = exprCostW opC a + exprCostW opC b + 1 := rfl
@[rdsl_costW] theorem exprCostW_sub {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (a b : Expr O Γ .nat) : exprCostW opC (.sub a b) = exprCostW opC a + exprCostW opC b + 1 := rfl
@[rdsl_costW] theorem exprCostW_mulK {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (k : ℕ) (a : Expr O Γ .nat) : exprCostW opC (.mulK k a) = exprCostW opC a + bits k := rfl
@[rdsl_costW] theorem exprCostW_divK {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (k : ℕ) (a : Expr O Γ .nat) : exprCostW opC (.divK k a) = exprCostW opC a + bits k := rfl
@[rdsl_costW] theorem exprCostW_modK {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (k : ℕ) (a : Expr O Γ .nat) : exprCostW opC (.modK k a) = exprCostW opC a + bits k := rfl
@[rdsl_costW] theorem exprCostW_lt {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (a b : Expr O Γ .nat) : exprCostW opC (.lt a b) = exprCostW opC a + exprCostW opC b + 1 := rfl
@[rdsl_costW] theorem exprCostW_eqN {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (a b : Expr O Γ .nat) : exprCostW opC (.eqN a b) = exprCostW opC a + exprCostW opC b + 1 := rfl
@[rdsl_costW] theorem exprCostW_not {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (a : Expr O Γ .bool) : exprCostW opC (.not a) = exprCostW opC a + 1 := rfl
@[rdsl_costW] theorem exprCostW_and {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (a b : Expr O Γ .bool) : exprCostW opC (.and a b) = exprCostW opC a + exprCostW opC b + 1 := rfl
@[rdsl_costW] theorem exprCostW_ite {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (c : Expr O Γ .bool) (a b : Expr O Γ t) :
    exprCostW opC (.ite c a b) = exprCostW opC c + max (exprCostW opC a) (exprCostW opC b) + 1 := rfl
@[rdsl_costW] theorem exprCostW_pair {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {a b : Ty S} (x : Expr O Γ a) (y : Expr O Γ b) :
    exprCostW opC (.pair x y) = exprCostW opC x + exprCostW opC y + 1 := rfl
@[rdsl_costW] theorem exprCostW_fst {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {a b : Ty S} (x : Expr O Γ (.prod a b)) : exprCostW opC (.fst x) = exprCostW opC x + 1 := rfl
@[rdsl_costW] theorem exprCostW_snd {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {a b : Ty S} (x : Expr O Γ (.prod a b)) : exprCostW opC (.snd x) = exprCostW opC x + 1 := rfl
@[rdsl_costW] theorem exprCostW_inl {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {a b : Ty S} (x : Expr O Γ a) :
    exprCostW opC (.inl x : Expr O Γ (.sum a b)) = exprCostW opC x + 1 := rfl
@[rdsl_costW] theorem exprCostW_inr {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {a b : Ty S} (x : Expr O Γ b) :
    exprCostW opC (.inr x : Expr O Γ (.sum a b)) = exprCostW opC x + 1 := rfl
@[rdsl_costW] theorem exprCostW_some {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (x : Expr O Γ t) : exprCostW opC (.some x) = exprCostW opC x + 1 := rfl
@[rdsl_costW] theorem exprCostW_caseOpt {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {a b : Ty S} (x : Expr O Γ (.opt a)) (n : Expr O Γ b) (s : Expr O (a :: Γ) b) :
    exprCostW opC (.caseOpt x n s) =
      exprCostW opC x + max (exprCostW opC n) (exprCostW opC s) + 1 := rfl
@[rdsl_costW] theorem exprCostW_caseSum {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {a b c : Ty S} (x : Expr O Γ (.sum a b)) (l : Expr O (a :: Γ) c) (r : Expr O (b :: Γ) c) :
    exprCostW opC (.caseSum x l r) =
      exprCostW opC x + max (exprCostW opC l) (exprCostW opC r) + 1 := rfl
@[rdsl_costW] theorem exprCostW_letE {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {a b : Ty S} (x : Expr O Γ a) (k : Expr O (a :: Γ) b) :
    exprCostW opC (.letE x k) = exprCostW opC x + exprCostW opC k + 1 := rfl
@[rdsl_costW] theorem exprCostW_op {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    (o : O.Op) (a : Expr O Γ (O.dom o)) : exprCostW opC (.op o a) = exprCostW opC a + opC o := rfl
@[rdsl_costW] theorem exprCostW_cons {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (x : Expr O Γ t) (xs : Expr O Γ (.list t)) :
    exprCostW opC (.cons x xs) = exprCostW opC x + exprCostW opC xs + 1 := rfl
@[rdsl_costW] theorem exprCostW_len {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (xs : Expr O Γ (.list t)) : exprCostW opC (.len xs) = exprCostW opC xs + 1 := rfl
@[rdsl_costW] theorem exprCostW_take {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (n : Expr O Γ .nat) (xs : Expr O Γ (.list t)) :
    exprCostW opC (.take n xs) = exprCostW opC n + exprCostW opC xs + 1 := rfl
@[rdsl_costW] theorem exprCostW_appendL {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (K : ℕ) (a b : Expr O Γ (.list t)) :
    exprCostW opC (.appendL K a b) = exprCostW opC a + exprCostW opC b + K + 1 := rfl
@[rdsl_costW] theorem exprCostW_findB {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool) :
    exprCostW opC (.findB K l p) = exprCostW opC l + K * (exprCostW opC p + 1) + 1 := rfl
@[rdsl_costW] theorem exprCostW_anyB {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool) :
    exprCostW opC (.anyB K l p) = exprCostW opC l + K * (exprCostW opC p + 1) + 1 := rfl
@[rdsl_costW] theorem exprCostW_mapB {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u) :
    exprCostW opC (.mapB K l f) = exprCostW opC l + K * (exprCostW opC f + 1) + 1 := rfl
@[rdsl_costW] theorem exprCostW_foldrB {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) :
    exprCostW opC (.foldrB K l z f) =
      exprCostW opC l + exprCostW opC z + K * (exprCostW opC f + 1) + 1 := rfl
@[rdsl_costW] theorem exprCostW_tconst {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (a : Expr O Γ t) : exprCostW opC (.tconst a) = exprCostW opC a + 1 := rfl
@[rdsl_costW] theorem exprCostW_tget {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat) :
    exprCostW opC (.tget m i) = exprCostW opC m + exprCostW opC i + 64 := rfl
@[rdsl_costW] theorem exprCostW_tset {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {Γ : List (Ty S)}
    {t : Ty S} (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat) (a : Expr O Γ t) :
    exprCostW opC (.tset m i a) = exprCostW opC m + exprCostW opC i + exprCostW opC a + 128 := rfl

@[rdsl_costW] theorem compCostW_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    compCostW opC sC qC (.ret e) = exprCostW opC e + 1 := rfl
@[rdsl_costW] theorem compCostW_bind {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {a b : Ty S} (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) :
    compCostW opC sC qC (.bind c k) = compCostW opC sC qC c + compCostW opC sC qC k + 1 := rfl
@[rdsl_costW] theorem compCostW_ite {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t) :
    compCostW opC sC qC (.ite b c d) =
      exprCostW opC b + max (compCostW opC sC qC c) (compCostW opC sC qC d) + 1 := rfl
@[rdsl_costW] theorem compCostW_caseOpt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {a b : Ty S} (x : Expr O Γ (.opt a))
    (n : Comp O I Γ b) (s : Comp O I (a :: Γ) b) : compCostW opC sC qC (.caseOpt x n s) =
      exprCostW opC x + max (compCostW opC sC qC n) (compCostW opC sC qC s) + 1 := rfl
@[rdsl_costW] theorem compCostW_caseSum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {a b c : Ty S} (x : Expr O Γ (.sum a b))
    (l : Comp O I (a :: Γ) c) (r : Comp O I (b :: Γ) c) : compCostW opC sC qC (.caseSum x l r) =
      exprCostW opC x + max (compCostW opC sC qC l) (compCostW opC sC qC r) + 1 := rfl
@[rdsl_costW] theorem compCostW_sample {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) :
    compCostW opC sC qC (.sample s e) = exprCostW opC e + sC s := rfl
@[rdsl_costW] theorem compCostW_query {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) :
    compCostW opC sC qC (.query g e) = exprCostW opC e + qC g := rfl
@[rdsl_costW] theorem compCostW_iter {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t) :
    compCostW opC sC qC (.iter n e body) =
      exprCostW opC e + n * (compCostW opC sC qC body + 1) + 1 := rfl
@[rdsl_costW] theorem compCostW_findM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) :
    compCostW opC sC qC (.findM K l p) =
      exprCostW opC l + K * (compCostW opC sC qC p + 1) + 1 := rfl
@[rdsl_costW] theorem compCostW_anyM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) :
    compCostW opC sC qC (.anyM K l p) =
      exprCostW opC l + K * (compCostW opC sC qC p + 1) + 1 := rfl
@[rdsl_costW] theorem compCostW_mapM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (f : Comp O I (t :: Γ) u) :
    compCostW opC sC qC (.mapM K l f) =
      exprCostW opC l + K * (compCostW opC sC qC f + 1) + 1 := rfl
@[rdsl_costW] theorem compCostW_consumeFirstM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool)
    (mk : Expr O (t :: Γ) t) :
    compCostW opC sC qC (.consumeFirstM K l p mk) =
      exprCostW opC l + K * (compCostW opC sC qC p + exprCostW opC mk + 1) + 1 := rfl
@[rdsl_costW] theorem compCostW_foldM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (z : Expr O Γ u)
    (f : Comp O I (t :: u :: Γ) u) :
    compCostW opC sC qC (.foldM K l z f) =
      exprCostW opC l + exprCostW opC z + K * (compCostW opC sC qC f + 1) + 1 := rfl

@[rdsl_costW] theorem exprCostWUB_v0 {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {t : Ty S}
    {Γ : List (Ty S)} : exprCostWUB opC (.v0 : Expr O (t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostWUB_v1 {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {a t : Ty S}
    {Γ : List (Ty S)} : exprCostWUB opC (.v1 : Expr O (a :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostWUB_v2 {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {a b t : Ty S}
    {Γ : List (Ty S)} : exprCostWUB opC (.v2 : Expr O (a :: b :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostWUB_v3 {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {a b c t : Ty S}
    {Γ : List (Ty S)} : exprCostWUB opC (.v3 : Expr O (a :: b :: c :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostWUB_v4 {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {a b c d t : Ty S}
    {Γ : List (Ty S)} : exprCostWUB opC (.v4 : Expr O (a :: b :: c :: d :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostWUB_v5 {S : Sig} {O : Ops S} (opC : O.Op → ℕ) {a b c d e t : Ty S}
    {Γ : List (Ty S)} : exprCostWUB opC (.v5 : Expr O (a :: b :: c :: d :: e :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostWUB_v6 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {a b c d e f t : Ty S} {Γ : List (Ty S)} :
    exprCostWUB opC (.v6 : Expr O (a :: b :: c :: d :: e :: f :: t :: Γ) t) = 1 := rfl
@[rdsl_costW] theorem exprCostWUB_v7 {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {a b c d e f g t : Ty S} {Γ : List (Ty S)} :
    exprCostWUB opC (.v7 : Expr O (a :: b :: c :: d :: e :: f :: g :: t :: Γ) t) = 1 := rfl

@[rdsl_costW] theorem exprCostWUB_rename {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    exprCostWUB opC (Expr.renameM ξ e) = exprCostWUB opC e := by
  induction e generalizing Δ <;> simp [Expr.renameM, exprCostWUB, *]

@[rdsl_costW] theorem compCostWUB_rename {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    compCostWUB opC sC qC (Comp.renameM ξ c) = compCostWUB opC sC qC c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compCostWUB, exprCostWUB_rename, *]

attribute [rdsl_costW] exprCostWUB compCostWUB

/-! ## Small `bits` constants for all three simp sets -/

@[rdsl_costW, rdsl_excess, rdsl_sizeW] theorem rdsl_bits_0 : bits 0 = 1 := rfl
@[rdsl_costW, rdsl_excess, rdsl_sizeW] theorem rdsl_bits_1 : bits 1 = 1 := rfl
@[rdsl_costW, rdsl_excess, rdsl_sizeW] theorem rdsl_bits_2 : bits 2 = 2 := rfl
@[rdsl_costW, rdsl_excess, rdsl_sizeW] theorem rdsl_bits_3 : bits 3 = 2 := rfl
@[rdsl_costW, rdsl_excess, rdsl_sizeW] theorem rdsl_bits_4 : bits 4 = 3 := rfl

/-! ## `@[rdsl_excess]` simp attribute tags for `Fig8ExcessCosts` -/

attribute [rdsl_excess]
  Fig8ExcessCosts.exprExcessUB_var Fig8ExcessCosts.exprExcessUB_v0
  Fig8ExcessCosts.exprExcessUB_v1 Fig8ExcessCosts.exprExcessUB_v2
  Fig8ExcessCosts.exprExcessUB_v3 Fig8ExcessCosts.exprExcessUB_v4
  Fig8ExcessCosts.exprExcessUB_v5 Fig8ExcessCosts.exprExcessUB_v6
  Fig8ExcessCosts.exprExcessUB_v7 Fig8ExcessCosts.exprExcessUB_unit
  Fig8ExcessCosts.exprExcessUB_bool Fig8ExcessCosts.exprExcessUB_nat
  Fig8ExcessCosts.exprExcessUB_none Fig8ExcessCosts.exprExcessUB_nil
  Fig8ExcessCosts.exprExcessUB_add Fig8ExcessCosts.exprExcessUB_sub
  Fig8ExcessCosts.exprExcessUB_mulK Fig8ExcessCosts.exprExcessUB_divK
  Fig8ExcessCosts.exprExcessUB_modK Fig8ExcessCosts.exprExcessUB_lt
  Fig8ExcessCosts.exprExcessUB_eqN Fig8ExcessCosts.exprExcessUB_not
  Fig8ExcessCosts.exprExcessUB_and Fig8ExcessCosts.exprExcessUB_ite
  Fig8ExcessCosts.exprExcessUB_pair Fig8ExcessCosts.exprExcessUB_fst
  Fig8ExcessCosts.exprExcessUB_snd Fig8ExcessCosts.exprExcessUB_inl
  Fig8ExcessCosts.exprExcessUB_inr Fig8ExcessCosts.exprExcessUB_some
  Fig8ExcessCosts.exprExcessUB_caseOpt Fig8ExcessCosts.exprExcessUB_caseSum
  Fig8ExcessCosts.exprExcessUB_letE Fig8ExcessCosts.exprExcessUB_op
  Fig8ExcessCosts.exprExcessUB_cons Fig8ExcessCosts.exprExcessUB_len
  Fig8ExcessCosts.exprExcessUB_take Fig8ExcessCosts.exprExcessUB_appendL
  Fig8ExcessCosts.exprExcessUB_findB Fig8ExcessCosts.exprExcessUB_anyB
  Fig8ExcessCosts.exprExcessUB_mapB Fig8ExcessCosts.exprExcessUB_foldrB
  Fig8ExcessCosts.exprExcessUB_tconst Fig8ExcessCosts.exprExcessUB_tget
  Fig8ExcessCosts.exprExcessUB_tset
  Fig8ExcessCosts.compExcessUB_ret Fig8ExcessCosts.compExcessUB_bind
  Fig8ExcessCosts.compExcessUB_ite Fig8ExcessCosts.compExcessUB_caseOpt
  Fig8ExcessCosts.compExcessUB_caseSum Fig8ExcessCosts.compExcessUB_sample
  Fig8ExcessCosts.compExcessUB_query

/-! ## Single-pass `rdsl_*_le` tactics -/

/-- Discharge `Expr.cost` / `Comp.cost` / `exprCostUB` / `compCostUB` upper-bound goals. -/
syntax "rdsl_cost_le" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rdsl_cost_le) =>
    `(tactic| (
      try (first
        | refine Nat.le_trans (Computational.Proofs.GameHop.ReductionDsl.CostUB.exprCost_le_costUB _) ?_
        | refine Nat.le_trans (Computational.Proofs.GameHop.ReductionDsl.CostUB.compCost_le_costUB _) ?_);
      simp only [dsl_cost, rdsl_costW, Nat.reduceAdd, Nat.reduceMul];
      omega))
  | `(tactic| rdsl_cost_le [$ls,*]) =>
    `(tactic| (
      try (first
        | refine Nat.le_trans (Computational.Proofs.GameHop.ReductionDsl.CostUB.exprCost_le_costUB _) ?_
        | refine Nat.le_trans (Computational.Proofs.GameHop.ReductionDsl.CostUB.compCost_le_costUB _) ?_);
      simp only [$ls,*, dsl_cost, rdsl_costW, Nat.reduceAdd, Nat.reduceMul];
      omega))

/-- Discharge `exprCostW` / `compCostW` upper-bound goals (exact `max`, closing with `omega`). -/
syntax "rdsl_costW_le" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rdsl_costW_le) =>
    `(tactic| (simp only [rdsl_costW, Nat.reduceAdd, Nat.reduceMul]; omega))
  | `(tactic| rdsl_costW_le [$ls,*]) =>
    `(tactic| (simp only [$ls,*, rdsl_costW, Nat.reduceAdd, Nat.reduceMul]; omega))

/-- Discharge `exprCostW` / `compCostW` upper-bound goals via additive `exprCostWUB` / `compCostWUB`. -/
syntax "rdsl_costW_ub" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rdsl_costW_ub) =>
    `(tactic| (
      try (first
        | refine Nat.le_trans (Computational.Proofs.ReductionDsl.CostWBounds.exprCostW_le_costWUB _ _) ?_
        | refine Nat.le_trans (Computational.Proofs.ReductionDsl.CostWBounds.compCostW_le_costWUB _ _ _ _) ?_);
      simp only [rdsl_costW, Nat.reduceAdd, Nat.reduceMul];
      omega))
  | `(tactic| rdsl_costW_ub [$ls,*]) =>
    `(tactic| (
      try (first
        | refine Nat.le_trans (Computational.Proofs.ReductionDsl.CostWBounds.exprCostW_le_costWUB _ _) ?_
        | refine Nat.le_trans (Computational.Proofs.ReductionDsl.CostWBounds.compCostW_le_costWUB _ _ _ _) ?_);
      simp only [$ls,*, rdsl_costW, Nat.reduceAdd, Nat.reduceMul];
      omega))

/-- Discharge `exprExcessUB` / `compExcessUB` upper-bound goals. -/
syntax "rdsl_excess_le" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rdsl_excess_le) =>
    `(tactic| (simp only [rdsl_excess, Nat.reduceAdd, Nat.reduceMul]; omega))
  | `(tactic| rdsl_excess_le [$ls,*]) =>
    `(tactic| (simp only [$ls,*, rdsl_excess, Nat.reduceAdd, Nat.reduceMul]; omega))

end Computational.Proofs.ReductionDsl.CostWBounds
