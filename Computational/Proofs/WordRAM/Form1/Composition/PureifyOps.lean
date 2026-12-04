/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMCore
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import

/-!
# Pure-op projection after op-as-query lifting & macro-free table assembly (`PureifyOps`, SC5)

Untrusted, proofs only. After `OpQuery.liftRed` / `liftRed2` (with `e2eTbl` or `e2eRawTbl`), every
primitive operation of `atomicE2EOps ℓ P C K decT encT` has been turned into an oracle query on
`MPrimG ℓ Pt`: only left-nested pure operations `.inl (.inl p)` (`p : AtomicPureOp`) remain in the
AST. This file:

1. **Projects `Ops.sum O₁ O₂` onto `O₁`** (`Expr.unInl`, `Comp.unInl`, `CostedReduction.unInl`,
   `TwoStageCostedReduction.unInl`) whenever `ExprOps (·.isLeft = true)` holds, with **exact**
   (`=`) preservation of `eval`, `eval1`, `eval2`, `cost`, `size`, `queries`, `totalCost`, and
   `totalQueries`, and specializes this twice (`pureifyRed`, `pureifyRed2`) from
   `atomicE2EOps ℓ P C K decT encT` directly onto `atomicPureOps ℓ Pt` (eliminating `P`, `C`, `K`,
   `decT`, `encT` from the compiled op table completely).
2. **Bounds `O.opSize o` by `R.size`** (`redOps_opSize_le`, `red2Ops_opSize_le`), so any reduction
   with `R.size ≤ reductionSizeBudget` (`2 ^ 24`, proved for `atomicFamily` in `M4AtomicWitness`)
   only calls ops with `opSize ≤ 2 ^ 24`.
3. **Combines `CompMFTable.compMFTbl` + `atomicLitTbl (2 ^ 24)` with an `extraTbl` for the
   remaining non-literal pure ops** (`compFullEMF`), proving macro-free `ExtOKOn` at
   `RAMMacros.none` across every op with `opSize ≤ reductionSizeBudget` (so `.bytesLit` and
   `.pbytesLit` require **zero** open hypotheses at any literal length `≤ 2 ^ 24`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros RAMWidthOK ramTime)
open _root_.MainSecurity.RAMBound (ramTimeK)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Mid Iface GameCodec CostedReduction
  TwoStageCostedReduction handlerImpl runFuel bits reductionSizeBudget AtomicPureOp atomicSig
  atomicPureOps atomicE2EOps)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE inlineE_extOKOn)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl atomicLitTbl_OK
  atomicLitTbl_covers_bytesLit atomicLitTbl_covers_pbytesLit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_OK compMFOpB
  compMFOpB_covers)

/-! ## 1. Left projection `Ops.sum O₁ O₂ → O₁` -/

section UnInl

variable {S : Sig} {O₁ O₂ : Ops S}

/-- Predicate stating an op of `Ops.sum O₁ O₂` lies in the left summand `O₁`. -/
@[expose] def IsInlOp (o : (Ops.sum O₁ O₂).Op) : Prop := o.isLeft = true

/-- Extract the `O₁.Op` witness from `IsInlOp o`. -/
@[expose] def unInlOp : (o : (Ops.sum O₁ O₂).Op) → IsInlOp o → O₁.Op
  | .inl o, _ => o
  | .inr _, h => nomatch h

/-- Project an `Expr (Ops.sum O₁ O₂)` whose ops all satisfy `IsInlOp` onto `Expr O₁` (zero casts,
since `(Ops.sum O₁ O₂).dom (.inl o)` and `.cod (.inl o)` are definitionally `O₁.dom o` and
`O₁.cod o`). -/
@[expose] def exprUnInl : {Γ : List (Ty S)} → {t : Ty S} →
    (e : Expr (Ops.sum O₁ O₂) Γ t) → ExprOps IsInlOp e → Expr O₁ Γ t
  | _, _, .var v, _ => .var v
  | _, _, .unit, _ => .unit
  | _, _, .bool b, _ => .bool b
  | _, _, .nat n, _ => .nat n
  | _, _, .none, _ => .none
  | _, _, .nil, _ => .nil
  | _, _, .op o a, h =>
    match o, h.1 with
    | Sum.inl o₁, _ => .op o₁ (exprUnInl a h.2)
    | Sum.inr _, ho => nomatch ho
  | _, _, .mulK k a, h => .mulK k (exprUnInl a h)
  | _, _, .divK k a, h => .divK k (exprUnInl a h)
  | _, _, .modK k a, h => .modK k (exprUnInl a h)
  | _, _, .not a, h => .not (exprUnInl a h)
  | _, _, .fst a, h => .fst (exprUnInl a h)
  | _, _, .snd a, h => .snd (exprUnInl a h)
  | _, _, .inl a, h => .inl (exprUnInl a h)
  | _, _, .inr a, h => .inr (exprUnInl a h)
  | _, _, .some a, h => .some (exprUnInl a h)
  | _, _, .len a, h => .len (exprUnInl a h)
  | _, _, .tconst a, h => .tconst (exprUnInl a h)
  | _, _, .add a b, h => .add (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .sub a b, h => .sub (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .lt a b, h => .lt (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .eqN a b, h => .eqN (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .and a b, h => .and (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .pair a b, h => .pair (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .cons a b, h => .cons (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .take a b, h => .take (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .appendL K a b, h => .appendL K (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .findB K l p, h => .findB K (exprUnInl l h.1) (exprUnInl p h.2)
  | _, _, .anyB K l p, h => .anyB K (exprUnInl l h.1) (exprUnInl p h.2)
  | _, _, .mapB K l f, h => .mapB K (exprUnInl l h.1) (exprUnInl f h.2)
  | _, _, .tget m i, h => .tget (exprUnInl m h.1) (exprUnInl i h.2)
  | _, _, .letE a b, h => .letE (exprUnInl a h.1) (exprUnInl b h.2)
  | _, _, .ite c a b, h => .ite (exprUnInl c h.1) (exprUnInl a h.2.1) (exprUnInl b h.2.2)
  | _, _, .caseOpt e n s, h => .caseOpt (exprUnInl e h.1) (exprUnInl n h.2.1) (exprUnInl s h.2.2)
  | _, _, .caseSum e l r, h => .caseSum (exprUnInl e h.1) (exprUnInl l h.2.1) (exprUnInl r h.2.2)
  | _, _, .foldrB K l z f, h =>
    .foldrB K (exprUnInl l h.1) (exprUnInl z h.2.1) (exprUnInl f h.2.2)
  | _, _, .tset m i a, h => .tset (exprUnInl m h.1) (exprUnInl i h.2.1) (exprUnInl a h.2.2)

@[simp] theorem exprUnInl_eval {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) (ρ : Env Γ) :
    (exprUnInl e h).eval ρ = e.eval ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    rcases o with o₁ | o₂
    · exact congrArg (O₁.eval o₁) (ih h.2 ρ)
    · exact nomatch h.1
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih
  | some a ih | len a ih => simp only [exprUnInl, Expr.eval, ih h ρ]
  | tconst a ih => funext i; simp only [exprUnInl, Expr.eval, ih h ρ]
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2 | and a b ih1 ih2
  | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2 | appendL _ a b ih1 ih2
  | tget a b ih1 ih2 => simp only [exprUnInl, Expr.eval, ih1 h.1 ρ, ih2 h.2 ρ]
  | letE a b ih1 ih2 => simp only [exprUnInl, Expr.eval, ih1 h.1 ρ, ih2 h.2]
  | findB _ l p ihl ihp =>
    simp only [exprUnInl, Expr.eval, ihl h.1 ρ]; congr 1; funext x; exact ihp h.2 (.cons x ρ)
  | anyB _ l p ihl ihp =>
    simp only [exprUnInl, Expr.eval, ihl h.1 ρ]; congr 1; funext x; exact ihp h.2 (.cons x ρ)
  | mapB _ l f ihl ihf =>
    simp only [exprUnInl, Expr.eval, ihl h.1 ρ]; congr 1; funext x; exact ihf h.2 (.cons x ρ)
  | ite c a b ihc iha ihb =>
    simp only [exprUnInl, Expr.eval, ihc h.1 ρ]
    cases c.eval ρ <;> [exact ihb h.2.2 ρ; exact iha h.2.1 ρ]
  | caseOpt e n s ihe ihn ihs =>
    simp only [exprUnInl, Expr.eval, ihe h.1 ρ]
    cases e.eval ρ with
    | none => exact ihn h.2.1 ρ
    | some x => exact ihs h.2.2 (.cons x ρ)
  | caseSum e l r ihe ihl ihr =>
    simp only [exprUnInl, Expr.eval, ihe h.1 ρ]
    cases e.eval ρ with
    | inl x => exact ihl h.2.1 (.cons x ρ)
    | inr y => exact ihr h.2.2 (.cons y ρ)
  | foldrB _ l z f ihl ihz ihf =>
    simp only [exprUnInl, Expr.eval, ihl h.1 ρ, ihz h.2.1 ρ]
    congr 1; funext x acc; exact ihf h.2.2 (.cons x (.cons acc ρ))
  | tset m i a ihm ihi iha =>
    funext j; simp only [exprUnInl, Expr.eval, ihm h.1 ρ, ihi h.2.1 ρ, iha h.2.2 ρ]

@[simp] theorem exprUnInl_cost {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) :
    (exprUnInl e h).cost = e.cost := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    rcases o with o₁ | o₂
    · exact congrArg (· + O₁.cost o₁) (ih h.2)
    · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih => simp only [exprUnInl, Expr.cost, ih h]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => simp only [exprUnInl, Expr.cost, ih1 h.1, ih2 h.2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp only [exprUnInl, Expr.cost, ih1 h.1, ih2 h.2.1, ih3 h.2.2]

@[simp] theorem exprUnInl_size {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) :
    (exprUnInl e h).size = e.size := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    rcases o with o₁ | o₂
    · exact congrArg (fun n => n + O₁.opSize o₁ + 1) (ih h.2)
    · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih => simp only [exprUnInl, Expr.size, ih h]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => simp only [exprUnInl, Expr.size, ih1 h.1, ih2 h.2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp only [exprUnInl, Expr.size, ih1 h.1, ih2 h.2.1, ih3 h.2.2]

theorem exprOps_exprUnInl {P : O₁.Op → Prop} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e)
    (hp : ExprOps (Sum.elim P (fun _ => False)) e) : ExprOps P (exprUnInl e h) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a ih =>
    rcases o with o₁ | o₂
    · exact ⟨hp.1, ih h.2 hp.2⟩
    · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih => exact ih h hp
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 h.1 hp.1, ih2 h.2 hp.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact ⟨ih1 h.1 hp.1, ih2 h.2.1 hp.2.1, ih3 h.2.2 hp.2.2⟩

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Project a `Comp (Ops.sum O₁ O₂)` whose ops all satisfy `IsInlOp` onto `Comp O₁`. -/
@[expose] def compUnInl : {Γ : List (Ty S)} → {t : Ty S} →
    (c : Comp (Ops.sum O₁ O₂) I Γ t) → CompOps IsInlOp c → Comp O₁ I Γ t
  | _, _, .ret e, h => .ret (exprUnInl e h)
  | _, _, .sample s e, h => .sample s (exprUnInl e h)
  | _, _, .query g e, h => .query g (exprUnInl e h)
  | _, _, .bind c k, h => .bind (compUnInl c h.1) (compUnInl k h.2)
  | _, _, .ite b c d, h => .ite (exprUnInl b h.1) (compUnInl c h.2.1) (compUnInl d h.2.2)
  | _, _, .caseOpt e n s, h => .caseOpt (exprUnInl e h.1) (compUnInl n h.2.1) (compUnInl s h.2.2)
  | _, _, .caseSum e l r, h => .caseSum (exprUnInl e h.1) (compUnInl l h.2.1) (compUnInl r h.2.2)
  | _, _, .iter n e body, h => .iter n (exprUnInl e h.1) (compUnInl body h.2)
  | _, _, .findM K l p, h => .findM K (exprUnInl l h.1) (compUnInl p h.2)
  | _, _, .anyM K l p, h => .anyM K (exprUnInl l h.1) (compUnInl p h.2)
  | _, _, .mapM K l f, h => .mapM K (exprUnInl l h.1) (compUnInl f h.2)
  | _, _, .consumeFirstM K l p mk, h =>
    .consumeFirstM K (exprUnInl l h.1) (compUnInl p h.2.1) (exprUnInl mk h.2.2)
  | _, _, .foldM K l z f, h =>
    .foldM K (exprUnInl l h.1) (exprUnInl z h.2.1) (compUnInl f h.2.2)

@[simp] theorem compUnInl_eval : ∀ {Γ : List (Ty S)} {t : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c) (ρ : Env Γ),
    (compUnInl c h).eval ρ = c.eval ρ
  | _, _, .ret e, h, ρ => by simp only [compUnInl, Comp.eval, exprUnInl_eval e h ρ]
  | _, _, .sample _ e, h, ρ => by simp only [compUnInl, Comp.eval, exprUnInl_eval e h ρ]
  | _, _, .query _ e, h, ρ => by
    dsimp only [compUnInl, Comp.eval]
    rw [exprUnInl_eval e h ρ]
  | _, _, .bind c k, h, ρ => by
    simp only [compUnInl, Comp.eval, compUnInl_eval c h.1 ρ]
    exact bind_congr fun x => compUnInl_eval k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
    simp only [compUnInl, Comp.eval, exprUnInl_eval b h.1 ρ]
    cases b.eval ρ <;> [exact compUnInl_eval d h.2.2 ρ; exact compUnInl_eval c h.2.1 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
    simp only [compUnInl, Comp.eval, exprUnInl_eval e h.1 ρ]
    cases e.eval ρ with
    | none => exact compUnInl_eval n h.2.1 ρ
    | some x => exact compUnInl_eval s h.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
    simp only [compUnInl, Comp.eval, exprUnInl_eval e h.1 ρ]
    cases e.eval ρ with
    | inl x => exact compUnInl_eval l h.2.1 (.cons x ρ)
    | inr y => exact compUnInl_eval r h.2.2 (.cons y ρ)
  | _, _, .iter _ e body, h, ρ => by
    simp only [compUnInl, Comp.eval, exprUnInl_eval e h.1 ρ]
    congr 1; funext a; exact compUnInl_eval body h.2 (.cons a ρ)
  | _, _, .findM _ l p, h, ρ => by
    simp only [compUnInl, Comp.eval, exprUnInl_eval l h.1 ρ]
    congr 1; funext x; exact compUnInl_eval p h.2 (.cons x ρ)
  | _, _, .anyM _ l p, h, ρ => by
    simp only [compUnInl, Comp.eval, exprUnInl_eval l h.1 ρ]
    congr 1; funext x; exact compUnInl_eval p h.2 (.cons x ρ)
  | _, _, .mapM _ l f, h, ρ => by
    simp only [compUnInl, Comp.eval, exprUnInl_eval l h.1 ρ]
    congr 1; funext x; exact compUnInl_eval f h.2 (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, h, ρ => by
    simp only [compUnInl, Comp.eval, exprUnInl_eval l h.1 ρ]
    have hp : (fun x => (compUnInl p h.2.1).eval (.cons x ρ)) = fun x => p.eval (.cons x ρ) :=
      funext fun x => compUnInl_eval p h.2.1 (.cons x ρ)
    have hmk : (fun x => (exprUnInl mk h.2.2).eval (.cons x ρ)) = fun x => mk.eval (.cons x ρ) :=
      funext fun x => exprUnInl_eval mk h.2.2 (.cons x ρ)
    rw [hp, hmk]
  | _, _, .foldM _ l z f, h, ρ => by
    simp only [compUnInl, Comp.eval, exprUnInl_eval l h.1 ρ, exprUnInl_eval z h.2.1 ρ]
    congr 1; funext x acc; exact compUnInl_eval f h.2.2 (.cons x (.cons acc ρ))

theorem compUnInl_eval_fn {Γ : List (Ty S)} {t : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c) :
    (compUnInl c h).eval = c.eval :=
  funext (compUnInl_eval c h)

@[simp] theorem compUnInl_cost : ∀ {Γ : List (Ty S)} {t : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
    (compUnInl c h).cost = c.cost
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => by
    simp only [compUnInl, Comp.cost, exprUnInl_cost e h]
  | _, _, .bind c k, h => by
    simp only [compUnInl, Comp.cost, compUnInl_cost c h.1, compUnInl_cost k h.2]
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => by
    simp only [compUnInl, Comp.cost, exprUnInl_cost b h.1, compUnInl_cost c h.2.1,
      compUnInl_cost d h.2.2]
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => by
    simp only [compUnInl, Comp.cost, exprUnInl_cost e h.1, compUnInl_cost body h.2]
  | _, _, .consumeFirstM _ l p mk, h => by
    simp only [compUnInl, Comp.cost, exprUnInl_cost l h.1, compUnInl_cost p h.2.1,
      exprUnInl_cost mk h.2.2]
  | _, _, .foldM _ l z f, h => by
    simp only [compUnInl, Comp.cost, exprUnInl_cost l h.1, exprUnInl_cost z h.2.1,
      compUnInl_cost f h.2.2]

@[simp] theorem compUnInl_size : ∀ {Γ : List (Ty S)} {t : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
    (compUnInl c h).size = c.size
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => by
    simp only [compUnInl, Comp.size, exprUnInl_size e h]
  | _, _, .bind c k, h => by
    simp only [compUnInl, Comp.size, compUnInl_size c h.1, compUnInl_size k h.2]
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => by
    simp only [compUnInl, Comp.size, exprUnInl_size b h.1, compUnInl_size c h.2.1,
      compUnInl_size d h.2.2]
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => by
    simp only [compUnInl, Comp.size, exprUnInl_size e h.1, compUnInl_size body h.2]
  | _, _, .consumeFirstM _ l p mk, h => by
    simp only [compUnInl, Comp.size, exprUnInl_size l h.1, compUnInl_size p h.2.1,
      exprUnInl_size mk h.2.2]
  | _, _, .foldM _ l z f, h => by
    simp only [compUnInl, Comp.size, exprUnInl_size l h.1, exprUnInl_size z h.2.1,
      compUnInl_size f h.2.2]

@[simp] theorem compUnInl_queries (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
      (compUnInl c h).queries w ws = c.queries w ws
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, h => by
    simp only [compUnInl, Comp.queries, compUnInl_queries w ws c h.1, compUnInl_queries w ws k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
    simp only [compUnInl, Comp.queries, compUnInl_queries w ws c h.2.1,
      compUnInl_queries w ws d h.2.2]
  | _, _, .iter _ _ body, h | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h
  | _, _, .mapM _ _ body, h | _, _, .consumeFirstM _ _ body _, h | _, _, .foldM _ _ _ body, h => by
    simp only [compUnInl, Comp.queries, compUnInl_queries w ws body]

theorem compOps_compUnInl {P : O₁.Op → Prop} : ∀ {Γ : List (Ty S)} {t : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
    CompOps (Sum.elim P (fun _ => False)) c → CompOps P (compUnInl c h)
  | _, _, .ret e, h, hp | _, _, .sample _ e, h, hp | _, _, .query _ e, h, hp =>
    exprOps_exprUnInl e h hp
  | _, _, .bind c k, h, hp => ⟨compOps_compUnInl c h.1 hp.1, compOps_compUnInl k h.2 hp.2⟩
  | _, _, .ite b c d, h, hp | _, _, .caseOpt b c d, h, hp | _, _, .caseSum b c d, h, hp =>
    ⟨exprOps_exprUnInl b h.1 hp.1, compOps_compUnInl c h.2.1 hp.2.1,
      compOps_compUnInl d h.2.2 hp.2.2⟩
  | _, _, .iter _ e body, h, hp | _, _, .findM _ e body, h, hp | _, _, .anyM _ e body, h, hp
  | _, _, .mapM _ e body, h, hp =>
    ⟨exprOps_exprUnInl e h.1 hp.1, compOps_compUnInl body h.2 hp.2⟩
  | _, _, .consumeFirstM _ l p mk, h, hp =>
    ⟨exprOps_exprUnInl l h.1 hp.1, compOps_compUnInl p h.2.1 hp.2.1,
      exprOps_exprUnInl mk h.2.2 hp.2.2⟩
  | _, _, .foldM _ l z f, h, hp =>
    ⟨exprOps_exprUnInl l h.1 hp.1, exprOps_exprUnInl z h.2.1 hp.2.1,
      compOps_compUnInl f h.2.2 hp.2.2⟩

@[simp] theorem queriesIn_compUnInl {U : I.Tag → Prop} : ∀ {Γ : List (Ty S)} {t : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
    QueriesIn U (compUnInl c h) ↔ QueriesIn U c
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => Iff.rfl
  | _, _, .bind c k, h =>
    and_congr (queriesIn_compUnInl c h.1) (queriesIn_compUnInl k h.2)
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h =>
    and_congr (queriesIn_compUnInl c h.2.1) (queriesIn_compUnInl d h.2.2)
  | _, _, .iter _ _ body, h | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h
  | _, _, .mapM _ _ body, h =>
    queriesIn_compUnInl body h.2
  | _, _, .consumeFirstM _ _ p _, h =>
    queriesIn_compUnInl p h.2.1
  | _, _, .foldM _ _ _ f, h =>
    queriesIn_compUnInl f h.2.2

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

@[simp] theorem handlerImpl_compUnInl {σ : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I [σ, Cd.Q] (.prod Cd.R σ)) (h : CompOps IsInlOp c) :
    handlerImpl (C := Cd) (compUnInl c h) = handlerImpl (C := Cd) c := by
  funext q
  cases q with
  | inl _ => rfl
  | inr _ => simp only [handlerImpl, compUnInl_eval]

@[simp] theorem runFuel_compUnInl {σ : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I [σ, Cd.Q] (.prod Cd.R σ)) (h : CompOps IsInlOp c)
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    runFuel (C := Cd) (compUnInl c h) dflt oa = runFuel (C := Cd) c dflt oa := by
  unfold runFuel
  congr 1
  funext q k r f s
  cases q with
  | inl _ => rfl
  | inr _ =>
    cases f with
    | zero => rfl
    | succ _ => simp only [compUnInl_eval]

/-- Project a 1-stage `CostedReduction` from `Ops.sum O₁ O₂` onto `O₁`. -/
@[expose] def redUnInl (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (h : RedOps IsInlOp R) : CostedReduction O₁ I G Cd rIn aIn aOut out where
  σ := R.σ
  init := compUnInl R.init h.1
  handle := compUnInl R.handle h.2.1
  finish := compUnInl R.finish h.2.2

@[simp] theorem redUnInl_eval (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (h : RedOps IsInlOp R) (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) :
    (redUnInl R h).eval Adv x = R.eval Adv x := by
  cases R
  dsimp only [redUnInl, CostedReduction.eval, CostedReduction.impl]
  simp only [handlerImpl_compUnInl, compUnInl_eval]

@[simp] theorem redUnInl_totalCost (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (h : RedOps IsInlOp R) (q : ℕ) :
    (redUnInl R h).totalCost q = R.totalCost q := by
  simp [redUnInl, CostedReduction.totalCost]

@[simp] theorem redUnInl_size (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (h : RedOps IsInlOp R) :
    (redUnInl R h).size = R.size := by
  simp [redUnInl, CostedReduction.size]

@[simp] theorem redUnInl_totalQueries (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (h : RedOps IsInlOp R) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (redUnInl R h).totalQueries w ws q = R.totalQueries w ws q := by
  simp [redUnInl, CostedReduction.totalQueries]

theorem redOps_redUnInl {P : O₁.Op → Prop}
    (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out) (h : RedOps IsInlOp R)
    (hp : RedOps (Sum.elim P (fun _ => False)) R) :
    RedOps P (redUnInl R h) :=
  ⟨compOps_compUnInl R.init h.1 hp.1, compOps_compUnInl R.handle h.2.1 hp.2.1,
    compOps_compUnInl R.finish h.2.2 hp.2.2⟩

/-- Project a 2-stage `TwoStageCostedReduction` from `Ops.sum O₁ O₂` onto `O₁`. -/
@[expose] def red2UnInl
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) : TwoStageCostedReduction O₁ I G Cd rIn aIn aOut ch rIn2 out where
  σ := R.σ
  π := R.π
  init := compUnInl R.init h.1
  handlePre := compUnInl R.handlePre h.2.1
  chDone := compUnInl R.chDone h.2.2.1
  resume := compUnInl R.resume h.2.2.2.1
  handlePost := compUnInl R.handlePost h.2.2.2.2.1
  finish := compUnInl R.finish h.2.2.2.2.2

@[simp] theorem red2UnInl_run1
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    (red2UnInl R h).run1 dflt oa = R.run1 dflt oa := by
  cases R
  dsimp only [red2UnInl, TwoStageCostedReduction.run1]
  congr 1
  funext q k r f s
  cases q with
  | inl _ => rfl
  | inr _ =>
    cases f with
    | zero => rfl
    | succ _ =>
      dsimp
      rw [compUnInl_eval]
      refine bind_congr fun x => ?_
      rcases x with ⟨v, s'⟩ | ⟨c, p, s'⟩ <;> rfl

@[simp] theorem red2UnInl_eval1
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) :
    (red2UnInl R h).eval1 Adv x fuel dflt = R.eval1 Adv x fuel dflt := by
  have hr := red2UnInl_run1 R h dflt
  cases R
  dsimp only [red2UnInl, TwoStageCostedReduction.eval1] at hr ⊢
  rw [compUnInl_eval]
  refine bind_congr fun ⟨a, s⟩ => ?_
  dsimp
  rw [hr]
  refine bind_congr fun m => ?_
  cases m with
  | done b s' =>
    dsimp
    rw [compUnInl_eval]
  | paused _ _ _ _ _ => rfl

@[simp] theorem red2UnInl_eval2
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (y : rIn2.denote) (fuel : ℕ) (dflt : aOut.denote) :
    (red2UnInl R h).eval2 m y fuel dflt = R.eval2 m y fuel dflt := by
  cases R
  dsimp only [red2UnInl, TwoStageCostedReduction.eval2]
  cases m <;> simp only [compUnInl_eval, runFuel_compUnInl]

@[simp] theorem red2UnInl_totalCost
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) (q : ℕ) :
    (red2UnInl R h).totalCost q = R.totalCost q := by
  simp [red2UnInl, TwoStageCostedReduction.totalCost]

@[simp] theorem red2UnInl_size
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) :
    (red2UnInl R h).size = R.size := by
  simp [red2UnInl, TwoStageCostedReduction.size]

theorem red2Ops_red2UnInl {P : O₁.Op → Prop}
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) (hp : Red2Ops (Sum.elim P (fun _ => False)) R) :
    Red2Ops P (red2UnInl R h) :=
  ⟨compOps_compUnInl R.init h.1 hp.1, compOps_compUnInl R.handlePre h.2.1 hp.2.1,
    compOps_compUnInl R.chDone h.2.2.1 hp.2.2.1,
    compOps_compUnInl R.resume h.2.2.2.1 hp.2.2.2.1,
    compOps_compUnInl R.handlePost h.2.2.2.2.1 hp.2.2.2.2.1,
    compOps_compUnInl R.finish h.2.2.2.2.2 hp.2.2.2.2.2⟩

end UnInl

/-! ## 2. Double projection `atomicE2EOps → atomicPureOps` -/

section PureifyE2E

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

/-- Predicate stating an op of `atomicE2EOps ℓ P C K decT encT` is a pure op `.inl (.inl p)`. -/
@[expose] def IsPureE2EOp (o : (atomicE2EOps ℓ P C K decT encT).Op) : Prop :=
  match o with
  | Sum.inl (Sum.inl _) => True
  | _ => False

theorem isInl_of_isPureE2EOp {o : (atomicE2EOps ℓ P C K decT encT).Op}
    (h : IsPureE2EOp o) : IsInlOp o ∧ Sum.elim IsInlOp (fun _ => False) o := by
  match o, h with
  | Sum.inl (Sum.inl _), _ => exact ⟨rfl, rfl⟩

theorem exprOps_isInl_of_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e) :
    ExprOps IsInlOp e ∧ ExprOps (Sum.elim IsInlOp (fun _ => False)) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨trivial, trivial⟩
  | op o a ih =>
    exact ⟨⟨(isInl_of_isPureE2EOp h.1).1, (ih h.2).1⟩,
      ⟨(isInl_of_isPureE2EOp h.1).2, (ih h.2).2⟩⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 =>
    exact ⟨⟨(ih1 h.1).1, (ih2 h.2).1⟩, ⟨(ih1 h.1).2, (ih2 h.2).2⟩⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact ⟨⟨(ih1 h.1).1, (ih2 h.2.1).1, (ih3 h.2.2).1⟩,
      ⟨(ih1 h.1).2, (ih2 h.2.1).2, (ih3 h.2.2).2⟩⟩

theorem compOps_isInl_of_pure {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t) (h : CompOps IsPureE2EOp c) :
    CompOps IsInlOp c ∧ CompOps (Sum.elim IsInlOp (fun _ => False)) c := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_isInl_of_pure e h
  | bind _ _ ih1 ih2 => exact ⟨⟨(ih1 h.1).1, (ih2 h.2).1⟩, ⟨(ih1 h.1).2, (ih2 h.2).2⟩⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    exact ⟨⟨(exprOps_isInl_of_pure b h.1).1, (ih1 h.2.1).1, (ih2 h.2.2).1⟩,
      ⟨(exprOps_isInl_of_pure b h.1).2, (ih1 h.2.1).2, (ih2 h.2.2).2⟩⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    exact ⟨⟨(exprOps_isInl_of_pure e h.1).1, (ih h.2).1⟩,
      ⟨(exprOps_isInl_of_pure e h.1).2, (ih h.2).2⟩⟩
  | consumeFirstM _ l _ mk ih =>
    exact ⟨⟨(exprOps_isInl_of_pure l h.1).1, (ih h.2.1).1, (exprOps_isInl_of_pure mk h.2.2).1⟩,
      ⟨(exprOps_isInl_of_pure l h.1).2, (ih h.2.1).2, (exprOps_isInl_of_pure mk h.2.2).2⟩⟩
  | foldM _ l z _ ih =>
    exact ⟨⟨(exprOps_isInl_of_pure l h.1).1, (exprOps_isInl_of_pure z h.2.1).1, (ih h.2.2).1⟩,
      ⟨(exprOps_isInl_of_pure l h.1).2, (exprOps_isInl_of_pure z h.2.1).2, (ih h.2.2).2⟩⟩

variable {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}

/-- Project a 1-stage reduction over `atomicE2EOps` whose ops are all `IsPureE2EOp` onto
`atomicPureOps ℓ Pt`. -/
@[expose] def pureifyRed
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R) :
    CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out :=
  redUnInl
    (redUnInl R
      ⟨(compOps_isInl_of_pure R.init h.1).1, (compOps_isInl_of_pure R.handle h.2.1).1,
        (compOps_isInl_of_pure R.finish h.2.2).1⟩)
    (redOps_redUnInl R
      ⟨(compOps_isInl_of_pure R.init h.1).1, (compOps_isInl_of_pure R.handle h.2.1).1,
        (compOps_isInl_of_pure R.finish h.2.2).1⟩
      ⟨(compOps_isInl_of_pure R.init h.1).2, (compOps_isInl_of_pure R.handle h.2.1).2,
        (compOps_isInl_of_pure R.finish h.2.2).2⟩)

@[simp] theorem pureifyRed_eval
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R) (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) :
    (pureifyRed R h).eval Adv x = R.eval Adv x :=
  (redUnInl_eval _ _ Adv x).trans (redUnInl_eval R _ Adv x)

@[simp] theorem pureifyRed_totalCost
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R) (q : ℕ) :
    (pureifyRed R h).totalCost q = R.totalCost q :=
  (redUnInl_totalCost _ _ q).trans (redUnInl_totalCost R _ q)

@[simp] theorem pureifyRed_size
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R) :
    (pureifyRed R h).size = R.size :=
  (redUnInl_size _ _).trans (redUnInl_size R _)

theorem queriesIn_pureifyRed {U : I.Tag → Prop}
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R)
    (hI : QueriesIn U R.init) (hH : QueriesIn U R.handle) (hF : QueriesIn U R.finish) :
    QueriesIn U (pureifyRed R h).init ∧
      QueriesIn U (pureifyRed R h).handle ∧
      QueriesIn U (pureifyRed R h).finish :=
  ⟨(queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hI),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hH),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hF)⟩

/-- Project a 2-stage reduction over `atomicE2EOps` whose ops are all `IsPureE2EOp` onto
`atomicPureOps ℓ Pt`. -/
@[expose] def pureifyRed2
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut ch rIn2 out :=
  red2UnInl
    (red2UnInl R
      ⟨(compOps_isInl_of_pure R.init h.1).1, (compOps_isInl_of_pure R.handlePre h.2.1).1,
        (compOps_isInl_of_pure R.chDone h.2.2.1).1, (compOps_isInl_of_pure R.resume h.2.2.2.1).1,
        (compOps_isInl_of_pure R.handlePost h.2.2.2.2.1).1,
        (compOps_isInl_of_pure R.finish h.2.2.2.2.2).1⟩)
    (red2Ops_red2UnInl R
      ⟨(compOps_isInl_of_pure R.init h.1).1, (compOps_isInl_of_pure R.handlePre h.2.1).1,
        (compOps_isInl_of_pure R.chDone h.2.2.1).1, (compOps_isInl_of_pure R.resume h.2.2.2.1).1,
        (compOps_isInl_of_pure R.handlePost h.2.2.2.2.1).1,
        (compOps_isInl_of_pure R.finish h.2.2.2.2.2).1⟩
      ⟨(compOps_isInl_of_pure R.init h.1).2, (compOps_isInl_of_pure R.handlePre h.2.1).2,
        (compOps_isInl_of_pure R.chDone h.2.2.1).2, (compOps_isInl_of_pure R.resume h.2.2.2.1).2,
        (compOps_isInl_of_pure R.handlePost h.2.2.2.2.1).2,
        (compOps_isInl_of_pure R.finish h.2.2.2.2.2).2⟩)

@[simp] theorem pureifyRed2_eval1
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R) (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) :
    (pureifyRed2 R h).eval1 Adv x fuel dflt = R.eval1 Adv x fuel dflt :=
  (red2UnInl_eval1 _ _ Adv x fuel dflt).trans (red2UnInl_eval1 R _ Adv x fuel dflt)

@[simp] theorem pureifyRed2_eval2
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R) (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (y : rIn2.denote) (fuel : ℕ) (dflt : aOut.denote) :
    (pureifyRed2 R h).eval2 m y fuel dflt = R.eval2 m y fuel dflt :=
  (red2UnInl_eval2 (red2UnInl R _) _ m y fuel dflt).trans (red2UnInl_eval2 R _ m y fuel dflt)

@[simp] theorem pureifyRed2_totalCost
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R) (q : ℕ) :
    (pureifyRed2 R h).totalCost q = R.totalCost q :=
  (red2UnInl_totalCost _ _ q).trans (red2UnInl_totalCost R _ q)

@[simp] theorem pureifyRed2_size
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R) :
    (pureifyRed2 R h).size = R.size :=
  (red2UnInl_size _ _).trans (red2UnInl_size R _)

theorem queriesIn_pureifyRed2 {U : I.Tag → Prop}
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R)
    (hI : QueriesIn U R.init) (hP : QueriesIn U R.handlePre) (hC : QueriesIn U R.chDone)
    (hR : QueriesIn U R.resume) (hO : QueriesIn U R.handlePost) (hF : QueriesIn U R.finish) :
    QueriesIn U (pureifyRed2 R h).init ∧
      QueriesIn U (pureifyRed2 R h).handlePre ∧
      QueriesIn U (pureifyRed2 R h).chDone ∧
      QueriesIn U (pureifyRed2 R h).resume ∧
      QueriesIn U (pureifyRed2 R h).handlePost ∧
      QueriesIn U (pureifyRed2 R h).finish :=
  ⟨(queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hI),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hP),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hC),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hR),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hO),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hF)⟩

end PureifyE2E

/-! ## 3. Syntax-size bound `O.opSize o ≤ R.size` -/

section OpSizeLe

variable {S : Sig} {O : Ops S}

theorem exprOps_opSize_le : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Z : ℕ},
    e.size ≤ Z → ExprOps (fun o => O.opSize o ≤ Z) e
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .op o a, _, h => by
    simp only [Expr.size] at h
    exact ⟨by omega, exprOps_opSize_le a (by omega)⟩
  | _, _, .mulK _ a, _, h | _, _, .divK _ a, _, h | _, _, .modK _ a, _, h | _, _, .not a, _, h
  | _, _, .fst a, _, h | _, _, .snd a, _, h | _, _, .inl a, _, h | _, _, .inr a, _, h
  | _, _, .some a, _, h | _, _, .len a, _, h | _, _, .tconst a, _, h => by
    simp only [Expr.size] at h
    exact exprOps_opSize_le a (by omega)
  | _, _, .add a b, _, h | _, _, .sub a b, _, h | _, _, .lt a b, _, h | _, _, .eqN a b, _, h
  | _, _, .and a b, _, h | _, _, .pair a b, _, h | _, _, .cons a b, _, h | _, _, .take a b, _, h
  | _, _, .appendL _ a b, _, h | _, _, .findB _ a b, _, h | _, _, .anyB _ a b, _, h
  | _, _, .mapB _ a b, _, h | _, _, .tget a b, _, h | _, _, .letE a b, _, h => by
    simp only [Expr.size] at h
    exact ⟨exprOps_opSize_le a (by omega), exprOps_opSize_le b (by omega)⟩
  | _, _, .ite a b c, _, h | _, _, .caseOpt a b c, _, h | _, _, .caseSum a b c, _, h
  | _, _, .foldrB _ a b c, _, h | _, _, .tset a b c, _, h => by
    simp only [Expr.size] at h
    exact ⟨exprOps_opSize_le a (by omega), exprOps_opSize_le b (by omega),
      exprOps_opSize_le c (by omega)⟩

theorem compOps_opSize_le {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Z : ℕ},
      c.size ≤ Z → CompOps (fun o => O.opSize o ≤ Z) c
  | _, _, .ret e, _, h | _, _, .sample _ e, _, h | _, _, .query _ e, _, h => by
    simp only [Comp.size] at h
    exact exprOps_opSize_le e (by omega)
  | _, _, .bind c k, _, h => by
    simp only [Comp.size] at h
    exact ⟨compOps_opSize_le c (by omega), compOps_opSize_le k (by omega)⟩
  | _, _, .ite b c d, _, h | _, _, .caseOpt b c d, _, h | _, _, .caseSum b c d, _, h => by
    simp only [Comp.size] at h
    exact ⟨exprOps_opSize_le b (by omega), compOps_opSize_le c (by omega),
      compOps_opSize_le d (by omega)⟩
  | _, _, .iter _ e body, _, h | _, _, .findM _ e body, _, h | _, _, .anyM _ e body, _, h
  | _, _, .mapM _ e body, _, h => by
    simp only [Comp.size] at h
    exact ⟨exprOps_opSize_le e (by omega), compOps_opSize_le body (by omega)⟩
  | _, _, .consumeFirstM _ l p mk, _, h => by
    simp only [Comp.size] at h
    exact ⟨exprOps_opSize_le l (by omega), compOps_opSize_le p (by omega),
      exprOps_opSize_le mk (by omega)⟩
  | _, _, .foldM _ l z f, _, h => by
    simp only [Comp.size] at h
    exact ⟨exprOps_opSize_le l (by omega), exprOps_opSize_le z (by omega),
      compOps_opSize_le f (by omega)⟩

theorem redOps_opSize_le {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) {Z : ℕ} (h : R.size ≤ Z) :
    RedOps (fun o => O.opSize o ≤ Z) R := by
  simp only [CostedReduction.size] at h
  exact ⟨compOps_opSize_le R.init (by omega), compOps_opSize_le R.handle (by omega),
    compOps_opSize_le R.finish (by omega)⟩

theorem red2Ops_opSize_le {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) {Z : ℕ} (h : R.size ≤ Z) :
    Red2Ops (fun o => O.opSize o ≤ Z) R := by
  simp only [TwoStageCostedReduction.size] at h
  exact ⟨compOps_opSize_le R.init (by omega), compOps_opSize_le R.handlePre (by omega),
    compOps_opSize_le R.chDone (by omega), compOps_opSize_le R.resume (by omega),
    compOps_opSize_le R.handlePost (by omega), compOps_opSize_le R.finish (by omega)⟩

end OpSizeLe

/-! ## 4. Macro-free `atomicPureOps` table combiner (`CompMFTable` + `2^25` literals + `extraTbl`) -/

/-- Op-size / AST-size cap `2 * reductionSizeBudget` (`2 ^ 25 < 2 ^ 32`), covering
`reductionSizeBudget + 2 ^ 12 * bits costBudget` (`GRedBounded` / `GTwoStageBounded`) whenever
`w ≤ 192` and `RAMWidthOK w T n` holds with `ramTime costBudget q n ≤ T`. -/
@[expose] def compOpSizeCap : ℕ := 2 * reductionSizeBudget

theorem size_le_compOpSizeCap_of_ramWidthOK {w T n costBudget q sz : ℕ}
    (hw : w ≤ 192) (hW : RAMWidthOK w T n) (hT : ramTime costBudget q n ≤ T)
    (hsz : sz ≤ reductionSizeBudget + 2 ^ 12 * bits costBudget) :
    sz ≤ compOpSizeCap := by
  have hle : costBudget ≤ (T + n + 1) * (w + 1) := by
    have hc : costBudget ≤ ramTime costBudget q n := by
      simp only [ramTime, ramTimeK]
      omega
    have ht' : T + n + 1 ≤ (T + n + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hlog : Nat.log 2 costBudget ≤ Nat.log 2 ((T + n + 1) * (w + 1)) :=
    Nat.log_mono_right hle
  have hcap : reductionSizeBudget + 2 ^ 12 * 192 ≤ compOpSizeCap := by
    unfold compOpSizeCap reductionSizeBudget
    norm_num
  have hw' : Nat.log 2 costBudget + 1 ≤ 192 := by
    unfold RAMWidthOK at hW
    omega
  unfold bits at hsz
  have hm : 2 ^ 12 * (Nat.log 2 costBudget + 1) ≤ 2 ^ 12 * 192 :=
    Nat.mul_le_mul_left _ hw'
  omega

theorem size_le_compOpSizeCap_of_ramWidthOK_sq {w T n c costBudget q sz : ℕ}
    (hw : w ≤ 192) (hW : RAMWidthOK w T n) (hT : ramTime c q n ≤ T)
    (hSq : costBudget ≤ c * c)
    (hsz : sz ≤ reductionSizeBudget + 2 ^ 12 * bits costBudget) :
    sz ≤ compOpSizeCap := by
  have hle : c ≤ (T + n + 1) * (w + 1) := by
    have hc : c ≤ ramTime c q n := by
      simp only [ramTime, ramTimeK]
      omega
    have ht' : T + n + 1 ≤ (T + n + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hlogc : Nat.log 2 c + 1 ≤ 192 := by
    have hlog : Nat.log 2 c ≤ Nat.log 2 ((T + n + 1) * (w + 1)) := Nat.log_mono_right hle
    unfold RAMWidthOK at hW
    omega
  have hltc : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide) c
  have hltSq : costBudget < 2 ^ (2 * (Nat.log 2 c + 1)) := by
    have hmul : c * c < 2 ^ (Nat.log 2 c + 1) * 2 ^ (Nat.log 2 c + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hltc hltc
    rw [← Nat.pow_add, ← Nat.two_mul] at hmul
    exact lt_of_le_of_lt hSq hmul
  have hlogB : Nat.log 2 costBudget + 1 ≤ 384 := by
    by_cases hz : costBudget = 0
    · simp [hz]
    · have h1 : Nat.log 2 costBudget < 2 * (Nat.log 2 c + 1) :=
        (Nat.log_lt_iff_lt_pow (by decide) hz).mpr hltSq
      omega
  have hcap : reductionSizeBudget + 2 ^ 12 * 384 ≤ compOpSizeCap := by
    unfold compOpSizeCap reductionSizeBudget
    norm_num
  unfold bits at hsz
  have hm : 2 ^ 12 * (Nat.log 2 costBudget + 1) ≤ 2 ^ 12 * 384 :=
    Nat.mul_le_mul_left _ hlogB
  omega

section MacroFreePure

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

/-- Non-byte-literal pure operations not yet covered by `CompMFTable.compMFOpB` (`.pbytesLit` and
`.bytesLit` up to `compOpSizeCap = 2 ^ 25` are already covered unconditionally by
`atomicLitTbl`). Exactly 2 constructors of `AtomicPureOp` remain (`compUncoveredOp_eq_true_iff`),
both in `atomicFamily`. -/
@[expose] def compUncoveredOp : AtomicPureOp → Bool
  | .pbytesLit _ _ | .bytesLit _ _ => false
  | o => !compMFOpB o

/-- Exact 2-op characterization of `compUncoveredOp` after `CompMFTable` (`95/97` ops). -/
theorem compUncoveredOp_eq_true_iff (o : AtomicPureOp) :
    compUncoveredOp o = true ↔
      o = .spqrStateSplit ∨ o = .encodeSessionRecord := by
  cases o <;> simp [compUncoveredOp, compMFOpB]

/-- Proved macro-free base table: `compMFTbl` plus byte-string literals up to
`compOpSizeCap = 2 ^ 25`. -/
@[expose] def compBaseMFTbl (w : ℕ) : InlineTbl (atomicPureOps ℓ Pt) :=
  (compMFTbl ℓ Pt w).orElse (atomicLitTbl ℓ Pt w compOpSizeCap)

theorem compBaseMFTbl_OK (w B : ℕ) (hw : 64 ≤ w) :
    (compBaseMFTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  InlineTbl.orElse_OK (compMFTbl_OK ℓ Pt w B hw)
    (atomicLitTbl_OK ℓ Pt w compOpSizeCap B (by omega))

/-- Full macro-free `atomicPureOps` table extending `compBaseMFTbl` by `extraTbl` on
`compUncoveredOp`. -/
@[expose] def compFullTbl (w : ℕ) (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) :
    InlineTbl (atomicPureOps ℓ Pt) :=
  (compBaseMFTbl ℓ Pt w).orElse extraTbl

/-- Full macro-free `ExtCode (atomicPureOps ℓ Pt)` built from `compFullTbl`. -/
@[expose] def compFullEMF (w : ℕ) (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) :
    ExtCode (atomicPureOps ℓ Pt) :=
  inlineE (compFullTbl ℓ Pt w extraTbl)

theorem compFullTbl_covers_of_opSize_le_cap (w : ℕ) (hw : 64 ≤ w)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hExtra : ∀ o, compUncoveredOp o = true → extraTbl.Covers o)
    (o : AtomicPureOp) (hsz : (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) :
    (compFullTbl ℓ Pt w extraTbl).Covers o := by
  by_cases hMF : compMFOpB o = true
  · exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inl
      (compMFOpB_covers ℓ Pt w hw o hMF))))
  · cases o with
    | pbytesLit m v =>
      have hv : v.length ≤ compOpSizeCap := hsz
      have hv32 : v.length < 2 ^ 32 := by
        unfold compOpSizeCap reductionSizeBudget at hv; omega
      exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr
        (atomicLitTbl_covers_pbytesLit ℓ Pt w compOpSizeCap hw m v hv32 hv))))
    | bytesLit m v =>
      have hv : v.length ≤ compOpSizeCap := hsz
      have hv32 : v.length < 2 ^ 32 := by
        unfold compOpSizeCap reductionSizeBudget at hv; omega
      exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr
        (atomicLitTbl_covers_bytesLit ℓ Pt w compOpSizeCap hw m v hv32 hv))))
    | _ =>
      exact InlineTbl.orElse_covers (Or.inr (hExtra _ (by
        simp [compUncoveredOp, Bool.eq_false_iff.mpr hMF])))

theorem compFullTbl_covers_of_opSize_le (w : ℕ) (hw : 64 ≤ w)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hExtra : ∀ o, compUncoveredOp o = true → extraTbl.Covers o)
    (o : AtomicPureOp) (hsz : (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget) :
    (compFullTbl ℓ Pt w extraTbl).Covers o :=
  compFullTbl_covers_of_opSize_le_cap ℓ Pt w hw extraTbl hExtra o
    (le_trans hsz (by unfold compOpSizeCap; omega))

/-- **Macro-free `ExtOKOn` on all ops with `opSize ≤ compOpSizeCap` (`2 ^ 25`)**, for any macro
table `M` (in particular `RAMMacros.none`), from `extraTbl.OK` and coverage of `compUncoveredOp`. -/
theorem compFullEMF_extOKOn_cap (w B : ℕ) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) B)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) := by
  have h := inlineE_extOKOn (compFullTbl ℓ Pt w extraTbl) hB
    (InlineTbl.orElse_OK (compBaseMFTbl_OK ℓ Pt w B hw) hOK) (M := M)
  exact
    { findB_ok := h.findB_ok
      anyB_ok := h.anyB_ok
      mapB_ok := h.mapB_ok
      foldrB_ok := h.foldrB_ok
      op_ok := fun o a ga la ra Xa hsz ha =>
        h.op_ok o a ga la ra Xa
          (compFullTbl_covers_of_opSize_le_cap ℓ Pt w hw extraTbl hCov o hsz) ha }

/-- **Macro-free `ExtOKOn` on all ops with `opSize ≤ reductionSizeBudget` (`2 ^ 24`)**. -/
theorem compFullEMF_extOKOn (w B : ℕ) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) B)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) := by
  have h := compFullEMF_extOKOn_cap ℓ Pt w B hw hB M extraTbl hOK hCov
  exact
    { findB_ok := h.findB_ok
      anyB_ok := h.anyB_ok
      mapB_ok := h.mapB_ok
      foldrB_ok := h.foldrB_ok
      op_ok := fun o a ga la ra Xa hsz ha =>
        h.op_ok o a ga la ra Xa (le_trans hsz (by unfold compOpSizeCap; omega)) ha }

end MacroFreePure

end Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
