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

@[expose] def IsInlOp (o : (Ops.sum O₁ O₂).Op) : Prop := o.isLeft = true

@[expose] def exprUnInl : {Γ : List (Ty S)} → {t : Ty S} →
    (e : Expr (Ops.sum O₁ O₂) Γ t) → ExprOps IsInlOp e → Expr O₁ Γ t
  | _, _, .var v, _ => .var v
  | _, _, .unit, _ => .unit
  | _, _, .bool b, _ => .bool b
  | _, _, .nat n, _ => .nat n
  | _, _, .none, _ => .none
  | _, _, .nil, _ => .nil
  | _, _, .op o a, h => match o, h.1 with | .inl o₁, _ => .op o₁ (exprUnInl a h.2) | .inr _, ho => nomatch ho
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
  | _, _, .foldrB K l z f, h => .foldrB K (exprUnInl l h.1) (exprUnInl z h.2.1) (exprUnInl f h.2.2)
  | _, _, .tset m i a, h => .tset (exprUnInl m h.1) (exprUnInl i h.2.1) (exprUnInl a h.2.2)

@[simp] theorem exprUnInl_eval {Γ : List (Ty S)} {t : Ty S} :
    ∀ (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) (ρ : Env Γ),
      (exprUnInl e h).eval ρ = e.eval ρ
  | .var _, _, _ | .unit, _, _ | .bool _, _, _ | .nat _, _, _ | .none, _, _ | .nil, _, _ => rfl
  | .op (Sum.inl o₁) a, h, ρ => congrArg (O₁.eval o₁) (exprUnInl_eval a h.2 ρ)
  | .op (Sum.inr _) _, h, _ => nomatch h.1
  | .add a b, h, ρ | .sub a b, h, ρ | .lt a b, h, ρ | .eqN a b, h, ρ | .and a b, h, ρ
  | .pair a b, h, ρ | .cons a b, h, ρ | .take a b, h, ρ | .appendL _ a b, h, ρ | .tget a b, h, ρ => by
      dsimp only [exprUnInl, Expr.eval]; rw [exprUnInl_eval a h.1 ρ, exprUnInl_eval b h.2 ρ]
  | .mulK _ a, h, ρ | .divK _ a, h, ρ | .modK _ a, h, ρ | .not a, h, ρ | .fst a, h, ρ
  | .snd a, h, ρ | .inl a, h, ρ | .inr a, h, ρ | .some a, h, ρ | .len a, h, ρ | .tconst a, h, ρ => by
      dsimp only [exprUnInl, Expr.eval]; rw [exprUnInl_eval a h ρ]
  | .ite c a b, h, ρ => by
      dsimp only [exprUnInl, Expr.eval]; rw [exprUnInl_eval c h.1 ρ]; cases c.eval ρ
      · exact exprUnInl_eval b h.2.2 ρ
      · exact exprUnInl_eval a h.2.1 ρ
  | .caseOpt e n s, h, ρ => by
      dsimp only [exprUnInl, Expr.eval]; rw [exprUnInl_eval e h.1 ρ]; cases e.eval ρ
      · exact exprUnInl_eval n h.2.1 ρ
      · exact exprUnInl_eval s h.2.2 (.cons _ ρ)
  | .caseSum e l r, h, ρ => by
      dsimp only [exprUnInl, Expr.eval]; rw [exprUnInl_eval e h.1 ρ]; cases e.eval ρ
      · exact exprUnInl_eval l h.2.1 (.cons _ ρ)
      · exact exprUnInl_eval r h.2.2 (.cons _ ρ)
  | .letE e b, h, ρ => by
      dsimp only [exprUnInl, Expr.eval]; rw [exprUnInl_eval e h.1 ρ, exprUnInl_eval b h.2 (.cons _ ρ)]
  | .findB _ l p, h, ρ | .anyB _ l p, h, ρ | .mapB _ l p, h, ρ => by
      dsimp only [exprUnInl, Expr.eval]; rw [exprUnInl_eval l h.1 ρ]
      congr 1; funext x; exact exprUnInl_eval p h.2 (.cons x ρ)
  | .foldrB _ l z f, h, ρ => by
      dsimp only [exprUnInl, Expr.eval]; rw [exprUnInl_eval l h.1 ρ, exprUnInl_eval z h.2.1 ρ]
      congr 1; funext x a; exact exprUnInl_eval f h.2.2 (.cons x (.cons a ρ))
  | .tset m i a, h, ρ => by
      dsimp only [exprUnInl, Expr.eval]
      rw [exprUnInl_eval m h.1 ρ, exprUnInl_eval i h.2.1 ρ, exprUnInl_eval a h.2.2 ρ]

@[simp] theorem exprUnInl_cost {Γ : List (Ty S)} {t : Ty S} :
    ∀ (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e), (exprUnInl e h).cost = e.cost
  | .var _, _ | .unit, _ | .bool _, _ | .nat _, _ | .none, _ | .nil, _ => rfl
  | .op (Sum.inl o₁) a, h => congrArg (· + O₁.cost o₁) (exprUnInl_cost a h.2)
  | .op (Sum.inr _) _, h => nomatch h.1
  | .mulK _ a, h | .divK _ a, h | .modK _ a, h | .not a, h | .fst a, h | .snd a, h
  | .inl a, h | .inr a, h | .some a, h | .len a, h | .tconst a, h => by
      dsimp only [exprUnInl, Expr.cost]; rw [exprUnInl_cost a h]
  | .add a b, h | .sub a b, h | .lt a b, h | .eqN a b, h | .and a b, h | .pair a b, h
  | .cons a b, h | .take a b, h | .appendL _ a b, h | .findB _ a b, h | .anyB _ a b, h
  | .mapB _ a b, h | .tget a b, h | .letE a b, h => by
      dsimp only [exprUnInl, Expr.cost]; rw [exprUnInl_cost a h.1, exprUnInl_cost b h.2]
  | .ite a b c, h | .caseOpt a b c, h | .caseSum a b c, h | .foldrB _ a b c, h | .tset a b c, h => by
      dsimp only [exprUnInl, Expr.cost]
      rw [exprUnInl_cost a h.1, exprUnInl_cost b h.2.1, exprUnInl_cost c h.2.2]

@[simp] theorem exprUnInl_size {Γ : List (Ty S)} {t : Ty S} :
    ∀ (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e), (exprUnInl e h).size = e.size
  | .var _, _ | .unit, _ | .bool _, _ | .nat _, _ | .none, _ | .nil, _ => rfl
  | .op (Sum.inl o₁) a, h => congrArg (fun n => n + O₁.opSize o₁ + 1) (exprUnInl_size a h.2)
  | .op (Sum.inr _) _, h => nomatch h.1
  | .mulK _ a, h | .divK _ a, h | .modK _ a, h | .not a, h | .fst a, h | .snd a, h
  | .inl a, h | .inr a, h | .some a, h | .len a, h | .tconst a, h => by
      dsimp only [exprUnInl, Expr.size]; rw [exprUnInl_size a h]
  | .add a b, h | .sub a b, h | .lt a b, h | .eqN a b, h | .and a b, h | .pair a b, h
  | .cons a b, h | .take a b, h | .appendL _ a b, h | .findB _ a b, h | .anyB _ a b, h
  | .mapB _ a b, h | .tget a b, h | .letE a b, h => by
      dsimp only [exprUnInl, Expr.size]; rw [exprUnInl_size a h.1, exprUnInl_size b h.2]
  | .ite a b c, h | .caseOpt a b c, h | .caseSum a b c, h | .foldrB _ a b c, h | .tset a b c, h => by
      dsimp only [exprUnInl, Expr.size]
      rw [exprUnInl_size a h.1, exprUnInl_size b h.2.1, exprUnInl_size c h.2.2]

theorem exprOps_exprUnInl {P : O₁.Op → Prop} {Γ : List (Ty S)} {t : Ty S} :
    ∀ (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e),
      ExprOps (Sum.elim P (fun _ => False)) e → ExprOps P (exprUnInl e h)
  | .var _, _, _ | .unit, _, _ | .bool _, _, _ | .nat _, _, _ | .none, _, _ | .nil, _, _ => trivial
  | .op (Sum.inl _) a, h, hp => ⟨hp.1, exprOps_exprUnInl a h.2 hp.2⟩
  | .op (Sum.inr _) _, h, _ => nomatch h.1
  | .mulK _ a, h, hp | .divK _ a, h, hp | .modK _ a, h, hp | .not a, h, hp | .fst a, h, hp
  | .snd a, h, hp | .inl a, h, hp | .inr a, h, hp | .some a, h, hp | .len a, h, hp | .tconst a, h, hp =>
      exprOps_exprUnInl a h hp
  | .add a b, h, hp | .sub a b, h, hp | .lt a b, h, hp | .eqN a b, h, hp | .and a b, h, hp
  | .pair a b, h, hp | .cons a b, h, hp | .take a b, h, hp | .appendL _ a b, h, hp
  | .findB _ a b, h, hp | .anyB _ a b, h, hp | .mapB _ a b, h, hp | .tget a b, h, hp | .letE a b, h, hp =>
      ⟨exprOps_exprUnInl a h.1 hp.1, exprOps_exprUnInl b h.2 hp.2⟩
  | .ite a b c, h, hp | .caseOpt a b c, h, hp | .caseSum a b c, h, hp
  | .foldrB _ a b c, h, hp | .tset a b c, h, hp =>
      ⟨exprOps_exprUnInl a h.1 hp.1, exprOps_exprUnInl b h.2.1 hp.2.1, exprOps_exprUnInl c h.2.2 hp.2.2⟩

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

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
  | _, _, .ret e, h, ρ | _, _, .sample _ e, h, ρ | _, _, .query _ e, h, ρ => by
      dsimp only [compUnInl, Comp.eval]; rw [exprUnInl_eval e h ρ]
  | _, _, .bind c k, h, ρ => by
      dsimp only [compUnInl, Comp.eval]; rw [compUnInl_eval c h.1 ρ]
      exact bind_congr fun x => compUnInl_eval k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      dsimp only [compUnInl, Comp.eval]; rw [exprUnInl_eval b h.1 ρ]; cases b.eval ρ
      · exact compUnInl_eval d h.2.2 ρ
      · exact compUnInl_eval c h.2.1 ρ
  | _, _, .caseOpt e n s, h, ρ => by
      dsimp only [compUnInl, Comp.eval]; rw [exprUnInl_eval e h.1 ρ]; cases e.eval ρ
      · exact compUnInl_eval n h.2.1 ρ
      · exact compUnInl_eval s h.2.2 (.cons _ ρ)
  | _, _, .caseSum e l r, h, ρ => by
      dsimp only [compUnInl, Comp.eval]; rw [exprUnInl_eval e h.1 ρ]; cases e.eval ρ
      · exact compUnInl_eval l h.2.1 (.cons _ ρ)
      · exact compUnInl_eval r h.2.2 (.cons _ ρ)
  | _, _, .iter _ e body, h, ρ => by
      dsimp only [compUnInl, Comp.eval]; rw [exprUnInl_eval e h.1 ρ]
      congr 1; funext a; exact compUnInl_eval body h.2 (.cons a ρ)
  | _, _, .findM _ l p, h, ρ | _, _, .anyM _ l p, h, ρ | _, _, .mapM _ l p, h, ρ => by
      dsimp only [compUnInl, Comp.eval]; rw [exprUnInl_eval l h.1 ρ]
      congr 1; funext x; exact compUnInl_eval p h.2 (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, h, ρ => by
      dsimp only [compUnInl, Comp.eval]; rw [exprUnInl_eval l h.1 ρ]
      congr 1
      · funext x; exact compUnInl_eval p h.2.1 (.cons x ρ)
      · funext x; exact exprUnInl_eval mk h.2.2 (.cons x ρ)
  | _, _, .foldM _ l z f, h, ρ => by
      dsimp only [compUnInl, Comp.eval]; rw [exprUnInl_eval l h.1 ρ, exprUnInl_eval z h.2.1 ρ]
      congr 1; funext x a; exact compUnInl_eval f h.2.2 (.cons x (.cons a ρ))

@[simp] theorem compUnInl_cost {Γ : List (Ty S)} {t : Ty S} :
    ∀ (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c), (compUnInl c h).cost = c.cost
  | .ret e, h | .sample _ e, h | .query _ e, h => by
      dsimp only [compUnInl, Comp.cost]; rw [exprUnInl_cost e h]
  | .bind a b, h => by dsimp only [compUnInl, Comp.cost]; rw [compUnInl_cost a h.1, compUnInl_cost b h.2]
  | .ite a b c, h | .caseOpt a b c, h | .caseSum a b c, h => by
      dsimp only [compUnInl, Comp.cost]; rw [exprUnInl_cost a h.1, compUnInl_cost b h.2.1, compUnInl_cost c h.2.2]
  | .iter _ a b, h | .findM _ a b, h | .anyM _ a b, h | .mapM _ a b, h => by
      dsimp only [compUnInl, Comp.cost]; rw [exprUnInl_cost a h.1, compUnInl_cost b h.2]
  | .consumeFirstM _ a b c, h => by
      dsimp only [compUnInl, Comp.cost]; rw [exprUnInl_cost a h.1, compUnInl_cost b h.2.1, exprUnInl_cost c h.2.2]
  | .foldM _ a b c, h => by
      dsimp only [compUnInl, Comp.cost]; rw [exprUnInl_cost a h.1, exprUnInl_cost b h.2.1, compUnInl_cost c h.2.2]

@[simp] theorem compUnInl_size {Γ : List (Ty S)} {t : Ty S} :
    ∀ (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c), (compUnInl c h).size = c.size
  | .ret e, h | .sample _ e, h | .query _ e, h => by
      dsimp only [compUnInl, Comp.size]; rw [exprUnInl_size e h]
  | .bind a b, h => by dsimp only [compUnInl, Comp.size]; rw [compUnInl_size a h.1, compUnInl_size b h.2]
  | .ite a b c, h | .caseOpt a b c, h | .caseSum a b c, h => by
      dsimp only [compUnInl, Comp.size]; rw [exprUnInl_size a h.1, compUnInl_size b h.2.1, compUnInl_size c h.2.2]
  | .iter _ a b, h | .findM _ a b, h | .anyM _ a b, h | .mapM _ a b, h => by
      dsimp only [compUnInl, Comp.size]; rw [exprUnInl_size a h.1, compUnInl_size b h.2]
  | .consumeFirstM _ a b c, h => by
      dsimp only [compUnInl, Comp.size]; rw [exprUnInl_size a h.1, compUnInl_size b h.2.1, exprUnInl_size c h.2.2]
  | .foldM _ a b c, h => by
      dsimp only [compUnInl, Comp.size]; rw [exprUnInl_size a h.1, exprUnInl_size b h.2.1, compUnInl_size c h.2.2]

@[simp] theorem compUnInl_queries (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Γ : List (Ty S)} {t : Ty S} :
    ∀ (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
      (compUnInl c h).queries w ws = c.queries w ws
  | .ret _, _ | .sample _ _, _ | .query _ _, _ => rfl
  | .bind a b, h => by dsimp only [compUnInl, Comp.queries]; rw [compUnInl_queries w ws a h.1, compUnInl_queries w ws b h.2]
  | .ite _ b c, h | .caseOpt _ b c, h | .caseSum _ b c, h => by
      dsimp only [compUnInl, Comp.queries]; rw [compUnInl_queries w ws b h.2.1, compUnInl_queries w ws c h.2.2]
  | .iter _ _ b, h | .findM _ _ b, h | .anyM _ _ b, h | .mapM _ _ b, h => by
      dsimp only [compUnInl, Comp.queries]; rw [compUnInl_queries w ws b h.2]
  | .consumeFirstM _ _ b _, h => by dsimp only [compUnInl, Comp.queries]; rw [compUnInl_queries w ws b h.2.1]
  | .foldM _ _ _ c, h => by dsimp only [compUnInl, Comp.queries]; rw [compUnInl_queries w ws c h.2.2]

theorem compOps_compUnInl {P : O₁.Op → Prop} {Γ : List (Ty S)} {t : Ty S} :
    ∀ (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
      CompOps (Sum.elim P (fun _ => False)) c → CompOps P (compUnInl c h)
  | .ret e, h, hp | .sample _ e, h, hp | .query _ e, h, hp => exprOps_exprUnInl e h hp
  | .bind a b, h, hp => ⟨compOps_compUnInl a h.1 hp.1, compOps_compUnInl b h.2 hp.2⟩
  | .ite a b c, h, hp | .caseOpt a b c, h, hp | .caseSum a b c, h, hp =>
      ⟨exprOps_exprUnInl a h.1 hp.1, compOps_compUnInl b h.2.1 hp.2.1, compOps_compUnInl c h.2.2 hp.2.2⟩
  | .iter _ a b, h, hp | .findM _ a b, h, hp | .anyM _ a b, h, hp | .mapM _ a b, h, hp =>
      ⟨exprOps_exprUnInl a h.1 hp.1, compOps_compUnInl b h.2 hp.2⟩
  | .consumeFirstM _ a b c, h, hp =>
      ⟨exprOps_exprUnInl a h.1 hp.1, compOps_compUnInl b h.2.1 hp.2.1, exprOps_exprUnInl c h.2.2 hp.2.2⟩
  | .foldM _ a b c, h, hp =>
      ⟨exprOps_exprUnInl a h.1 hp.1, exprOps_exprUnInl b h.2.1 hp.2.1, compOps_compUnInl c h.2.2 hp.2.2⟩

@[simp] theorem queriesIn_compUnInl {U : I.Tag → Prop} {Γ : List (Ty S)} {t : Ty S} :
    ∀ (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
      QueriesIn U (compUnInl c h) ↔ QueriesIn U c
  | .ret _, _ | .sample _ _, _ | .query _ _, _ => Iff.rfl
  | .bind a b, h => and_congr (queriesIn_compUnInl a h.1) (queriesIn_compUnInl b h.2)
  | .ite _ b c, h | .caseOpt _ b c, h | .caseSum _ b c, h =>
      and_congr (queriesIn_compUnInl b h.2.1) (queriesIn_compUnInl c h.2.2)
  | .iter _ _ b, h | .findM _ _ b, h | .anyM _ _ b, h | .mapM _ _ b, h => queriesIn_compUnInl b h.2
  | .consumeFirstM _ _ b _, h => queriesIn_compUnInl b h.2.1
  | .foldM _ _ _ c, h => queriesIn_compUnInl c h.2.2

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

@[simp] theorem handlerImpl_compUnInl {σ : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I [σ, Cd.Q] (.prod Cd.R σ)) (h : CompOps IsInlOp c) :
    handlerImpl (C := Cd) (compUnInl c h) = handlerImpl (C := Cd) c := by
  apply QueryImpl.ext; intro q
  cases q with | inl _ => rfl | inr _ => simp only [handlerImpl, compUnInl_eval]

@[simp] theorem runFuel_compUnInl {σ : Ty S}
    (c : Comp (Ops.sum O₁ O₂) I [σ, Cd.Q] (.prod Cd.R σ)) (h : CompOps IsInlOp c)
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    runFuel (C := Cd) (compUnInl c h) dflt oa = runFuel (C := Cd) c dflt oa := by
  unfold runFuel; congr 1; funext q k r f s
  cases q with
  | inl _ => rfl
  | inr _ => cases f with | zero => rfl | succ _ => simp only [compUnInl_eval]

@[expose] def redUnInl (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (h : RedOps IsInlOp R) : CostedReduction O₁ I G Cd rIn aIn aOut out where
  σ := R.σ
  init := compUnInl R.init h.1
  handle := compUnInl R.handle h.2.1
  finish := compUnInl R.finish h.2.2

@[simp] theorem redUnInl_eval (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (h : RedOps IsInlOp R) (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) : (redUnInl R h).eval Adv x = R.eval Adv x := by
  cases R; dsimp only [redUnInl, CostedReduction.eval, CostedReduction.impl]
  simp only [handlerImpl_compUnInl, compUnInl_eval]

@[simp] theorem redUnInl_totalCost (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (h : RedOps IsInlOp R) (q : ℕ) : (redUnInl R h).totalCost q = R.totalCost q := by
  simp [redUnInl, CostedReduction.totalCost]

@[simp] theorem redUnInl_size (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (h : RedOps IsInlOp R) : (redUnInl R h).size = R.size := by
  simp only [redUnInl, CostedReduction.size, compUnInl_size]

theorem redOps_redUnInl {P : O₁.Op → Prop}
    (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out) (h : RedOps IsInlOp R)
    (hp : RedOps (Sum.elim P (fun _ => False)) R) : RedOps P (redUnInl R h) :=
  ⟨compOps_compUnInl R.init h.1 hp.1, compOps_compUnInl R.handle h.2.1 hp.2.1,
    compOps_compUnInl R.finish h.2.2 hp.2.2⟩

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
  cases R; dsimp only [red2UnInl, TwoStageCostedReduction.run1]; congr 1; funext q k r f s
  cases q with
  | inl _ => rfl
  | inr _ =>
    cases f with
    | zero => rfl
    | succ _ =>
      dsimp; rw [compUnInl_eval]
      exact bind_congr fun x => by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl

@[simp] theorem red2UnInl_eval1
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) :
    (red2UnInl R h).eval1 Adv x fuel dflt = R.eval1 Adv x fuel dflt := by
  have hr := red2UnInl_run1 R h dflt
  cases R; dsimp only [red2UnInl, TwoStageCostedReduction.eval1] at hr ⊢
  rw [compUnInl_eval]
  refine bind_congr fun ⟨_, _⟩ => ?_
  dsimp; rw [hr]; refine bind_congr fun m => ?_
  cases m with | done _ _ => dsimp; rw [compUnInl_eval] | paused _ _ _ _ _ => rfl

@[simp] theorem red2UnInl_eval2
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (y : rIn2.denote) (fuel : ℕ) (dflt : aOut.denote) :
    (red2UnInl R h).eval2 m y fuel dflt = R.eval2 m y fuel dflt := by
  cases R; dsimp only [red2UnInl, TwoStageCostedReduction.eval2]
  cases m <;> simp only [compUnInl_eval, runFuel_compUnInl]

@[simp] theorem red2UnInl_totalCost
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) (q : ℕ) : (red2UnInl R h).totalCost q = R.totalCost q := by
  simp [red2UnInl, TwoStageCostedReduction.totalCost]

@[simp] theorem red2UnInl_size
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) : (red2UnInl R h).size = R.size := by
  simp [red2UnInl, TwoStageCostedReduction.size]

theorem red2Ops_red2UnInl {P : O₁.Op → Prop}
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsInlOp R) (hp : Red2Ops (Sum.elim P (fun _ => False)) R) :
    Red2Ops P (red2UnInl R h) :=
  ⟨compOps_compUnInl R.init h.1 hp.1, compOps_compUnInl R.handlePre h.2.1 hp.2.1,
    compOps_compUnInl R.chDone h.2.2.1 hp.2.2.1, compOps_compUnInl R.resume h.2.2.2.1 hp.2.2.2.1,
    compOps_compUnInl R.handlePost h.2.2.2.2.1 hp.2.2.2.2.1,
    compOps_compUnInl R.finish h.2.2.2.2.2 hp.2.2.2.2.2⟩

end UnInl

/-! ## 2. Double projection `atomicE2EOps → atomicPureOps` -/

section PureifyE2E

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

@[expose] def IsPureE2EOp (o : (atomicE2EOps ℓ P C K decT encT).Op) : Prop :=
  match o with | .inl (.inl _) => True | _ => False

theorem isInl_of_isPureE2EOp {o : (atomicE2EOps ℓ P C K decT encT).Op}
    (h : IsPureE2EOp o) : IsInlOp o ∧ Sum.elim IsInlOp (fun _ => False) o := by
  match o, h with | .inl (.inl _), _ => exact ⟨rfl, rfl⟩

theorem exprOps_isInl_of_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e) :
    ExprOps IsInlOp e ∧ ExprOps (Sum.elim IsInlOp (fun _ => False)) e := by
  induction e with
  | op o _ ih => exact ⟨⟨(isInl_of_isPureE2EOp h.1).1, (ih h.2).1⟩, ⟨(isInl_of_isPureE2EOp h.1).2, (ih h.2).2⟩⟩
  | _ => simp_all [ExprOps]

theorem compOps_isInl_of_pure {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t) (h : CompOps IsPureE2EOp c) :
    CompOps IsInlOp c ∧ CompOps (Sum.elim IsInlOp (fun _ => False)) c := by
  induction c <;> simp_all [CompOps, exprOps_isInl_of_pure]

variable {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}

@[expose] def pureifyRed
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R) :
    CostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut out :=
  redUnInl
    (redUnInl R ⟨(compOps_isInl_of_pure R.init h.1).1, (compOps_isInl_of_pure R.handle h.2.1).1,
      (compOps_isInl_of_pure R.finish h.2.2).1⟩)
    (redOps_redUnInl R
      ⟨(compOps_isInl_of_pure R.init h.1).1, (compOps_isInl_of_pure R.handle h.2.1).1,
        (compOps_isInl_of_pure R.finish h.2.2).1⟩
      ⟨(compOps_isInl_of_pure R.init h.1).2, (compOps_isInl_of_pure R.handle h.2.1).2,
        (compOps_isInl_of_pure R.finish h.2.2).2⟩)

@[simp] theorem pureifyRed_eval
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R) (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) : (pureifyRed R h).eval Adv x = R.eval Adv x :=
  (redUnInl_eval _ _ Adv x).trans (redUnInl_eval R _ Adv x)

@[simp] theorem pureifyRed_totalCost
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R) (q : ℕ) : (pureifyRed R h).totalCost q = R.totalCost q :=
  (redUnInl_totalCost _ _ q).trans (redUnInl_totalCost R _ q)

@[simp] theorem pureifyRed_size
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R) : (pureifyRed R h).size = R.size :=
  (redUnInl_size _ _).trans (redUnInl_size R _)

theorem queriesIn_pureifyRed {U : I.Tag → Prop}
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : RedOps IsPureE2EOp R)
    (hI : QueriesIn U R.init) (hH : QueriesIn U R.handle) (hF : QueriesIn U R.finish) :
    QueriesIn U (pureifyRed R h).init ∧ QueriesIn U (pureifyRed R h).handle ∧
      QueriesIn U (pureifyRed R h).finish :=
  ⟨(queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hI),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hH),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 hF)⟩

@[expose] def pureifyRed2
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt) I G Cd rIn aIn aOut ch rIn2 out :=
  red2UnInl
    (red2UnInl R ⟨(compOps_isInl_of_pure R.init h.1).1, (compOps_isInl_of_pure R.handlePre h.2.1).1,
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
    (h : Red2Ops IsPureE2EOp R) (q : ℕ) : (pureifyRed2 R h).totalCost q = R.totalCost q :=
  (red2UnInl_totalCost _ _ q).trans (red2UnInl_totalCost R _ q)

@[simp] theorem pureifyRed2_size
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R) : (pureifyRed2 R h).size = R.size :=
  (red2UnInl_size _ _).trans (red2UnInl_size R _)

theorem queriesIn_pureifyRed2 {U : I.Tag → Prop}
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut ch rIn2 out)
    (h : Red2Ops IsPureE2EOp R)
    (hI : QueriesIn U R.init) (hP : QueriesIn U R.handlePre) (hC : QueriesIn U R.chDone)
    (hR : QueriesIn U R.resume) (hO : QueriesIn U R.handlePost) (hF : QueriesIn U R.finish) :
    QueriesIn U (pureifyRed2 R h).init ∧ QueriesIn U (pureifyRed2 R h).handlePre ∧
      QueriesIn U (pureifyRed2 R h).chDone ∧ QueriesIn U (pureifyRed2 R h).resume ∧
      QueriesIn U (pureifyRed2 R h).handlePost ∧ QueriesIn U (pureifyRed2 R h).finish :=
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

theorem exprOps_opSize_le {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Z : ℕ}
    (h : e.size ≤ Z) : ExprOps (fun o => O.opSize o ≤ Z) e := by
  induction e <;> simp only [Expr.size, ExprOps] at h ⊢ <;>
    repeat' first | constructor | omega | (apply_assumption; omega)

theorem compOps_opSize_le {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Z : ℕ}
    (h : c.size ≤ Z) : CompOps (fun o => O.opSize o ≤ Z) c := by
  induction c <;> simp only [Comp.size, CompOps] at h ⊢ <;>
    repeat' first | constructor | (apply exprOps_opSize_le; omega) | (apply_assumption; omega)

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

@[expose] def compOpSizeCap : ℕ := 2 * reductionSizeBudget

theorem size_le_compOpSizeCap_of_ramWidthOK_sq {w T n c costBudget q sz : ℕ}
    (hw : w ≤ 192) (hW : RAMWidthOK w T n) (hT : ramTime c q n ≤ T)
    (hSq : costBudget ≤ c * c)
    (hsz : sz ≤ reductionSizeBudget + 2 ^ 12 * bits costBudget) :
    sz ≤ compOpSizeCap := by
  have hle : c ≤ (T + n + 1) * (w + 1) := by
    have : c ≤ ramTime c q n := by simp only [ramTime, ramTimeK]; omega
    have := Nat.le_mul_of_pos_right (T + n + 1) (by omega : 0 < w + 1); omega
  have hlogc : Nat.log 2 c + 1 ≤ 192 := by
    have := Nat.log_mono_right (b := 2) hle; unfold RAMWidthOK at hW; omega
  have hltc : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide) c
  have hltSq : costBudget < 2 ^ (2 * (Nat.log 2 c + 1)) :=
    lt_of_le_of_lt hSq <| (Nat.mul_lt_mul_of_lt_of_lt hltc hltc).trans_eq (by rw [← Nat.pow_add, ← Nat.two_mul])
  have hlogB : Nat.log 2 costBudget + 1 ≤ 384 := by
    by_cases hz : costBudget = 0
    · simp [hz]
    · have := (Nat.log_lt_iff_lt_pow (by decide) hz).mpr hltSq; omega
  have : reductionSizeBudget + 2 ^ 12 * 384 ≤ compOpSizeCap := by
    unfold compOpSizeCap reductionSizeBudget; norm_num
  unfold bits at hsz; have := Nat.mul_le_mul_left (2 ^ 12) hlogB; omega

theorem size_le_compOpSizeCap_of_ramWidthOK {w T n costBudget q sz : ℕ}
    (hw : w ≤ 192) (hW : RAMWidthOK w T n) (hT : ramTime costBudget q n ≤ T)
    (hsz : sz ≤ reductionSizeBudget + 2 ^ 12 * bits costBudget) :
    sz ≤ compOpSizeCap :=
  size_le_compOpSizeCap_of_ramWidthOK_sq hw hW hT (Nat.le_mul_self _) hsz

section MacroFreePure

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

@[expose] def compUncoveredOp : AtomicPureOp → Bool
  | .pbytesLit _ _ | .bytesLit _ _ => false
  | o => !compMFOpB o

theorem compUncoveredOp_eq_true_iff (o : AtomicPureOp) :
    compUncoveredOp o = true ↔ o = .spqrStateSplit ∨ o = .encodeSessionRecord := by
  cases o <;> simp [compUncoveredOp, compMFOpB]

@[expose] def compBaseMFTbl (w : ℕ) : InlineTbl (atomicPureOps ℓ Pt) :=
  (compMFTbl ℓ Pt w).orElse (atomicLitTbl ℓ Pt w compOpSizeCap)

theorem compBaseMFTbl_OK (w B : ℕ) (hw : 64 ≤ w) :
    (compBaseMFTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  InlineTbl.orElse_OK (compMFTbl_OK ℓ Pt w B hw)
    (atomicLitTbl_OK ℓ Pt w compOpSizeCap B (by omega))

@[expose] def compFullTbl (w : ℕ) (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) :
    InlineTbl (atomicPureOps ℓ Pt) :=
  (compBaseMFTbl ℓ Pt w).orElse extraTbl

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
      have hv32 : v.length < 2 ^ 32 := by unfold compOpSizeCap reductionSizeBudget at hsz; exact Nat.lt_of_le_of_lt hsz (by norm_num)
      exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr
        (atomicLitTbl_covers_pbytesLit ℓ Pt w compOpSizeCap hw m v hv32 hsz))))
    | bytesLit m v =>
      have hv32 : v.length < 2 ^ 32 := by unfold compOpSizeCap reductionSizeBudget at hsz; exact Nat.lt_of_le_of_lt hsz (by norm_num)
      exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr
        (atomicLitTbl_covers_bytesLit ℓ Pt w compOpSizeCap hw m v hv32 hsz))))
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

theorem compFullEMF_extOKOn_cap (w B : ℕ) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) B)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) := by
  have h := inlineE_extOKOn (compFullTbl ℓ Pt w extraTbl) hB
    (InlineTbl.orElse_OK (compBaseMFTbl_OK ℓ Pt w B hw) hOK) (M := M)
  exact ⟨h.findB_ok, h.anyB_ok, h.mapB_ok, h.foldrB_ok, fun o a ga la ra Xa hsz ha =>
    h.op_ok o a ga la ra Xa (compFullTbl_covers_of_opSize_le_cap ℓ Pt w hw extraTbl hCov o hsz) ha⟩

theorem compFullEMF_extOKOn (w B : ℕ) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOK : extraTbl.OK w (@sEnc (atomicSig ℓ Pt) _) B)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) := by
  have h := compFullEMF_extOKOn_cap ℓ Pt w B hw hB M extraTbl hOK hCov
  exact ⟨h.findB_ok, h.anyB_ok, h.mapB_ok, h.foldrB_ok, fun o a ga la ra Xa hsz ha =>
    h.op_ok o a ga la ra Xa (le_trans hsz (by unfold compOpSizeCap; omega)) ha⟩

end MacroFreePure

end Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
