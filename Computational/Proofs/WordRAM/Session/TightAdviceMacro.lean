/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase  -- proof-setup: allow-public-import compilePureExpr / compilePureComp / PureMacroBundle appear in exported transfers
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import compilePureAuxExpr / compilePureAuxComp / PureAuxBundle appear in exported transfers
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import substExpr / substNoQueryComp / substQueryComp appear in exported transfers
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import dynExtOps / elimDynExpr / elimDynComp / PureOpLift appear in exported transfers
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import inlOpsE / inlOpsC / dropSamplePtC / isSamplePt / noSamp appear in exported transfers
public import Computational.Proofs.WordRAM.Session.TightAdviceCore  -- proof-setup: allow-public-import liftExprLen / liftCompLen / tightExprLen / dynOpLen appear in exported theorems

/-!
# Compositional Macro & AST-Transform Transfers for `liftCompLen` (`TightAdviceMacro`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Provides zero-expansion compositional bounds transferring `liftExprLen`, `liftCompLen`, `compOpW`,
and `compLitW` across all macro and AST transforms used by the 34 Session reductions:

1. Structural invariance & monotonicity (`qFree_renameM`, `liftExprLen_renameM`,
   `liftCompLen_renameM`, `liftExprLen_mono`, `liftCompLen_mono`, `liftExprLen_letE`).
2. `macroExprLen` / `macroCompLen` and exact-macro transfers for `compilePureExpr` /
   `compilePureComp` (`S2` `fs`) and `compilePureAuxExpr` / `compilePureAuxComp` (`Fig8` /
   `OuterDF`), keeping the exact `qFree`-aware `liftExprLen` inside every macro body.
3. Exact `qFree`-preserving transfers through `elimDynExpr` / `elimDynComp` (`dynOpQTbl`).
4. Exact transfers through `Fig8Compile.inlOpsE` / `inlOpsC`, `dropSamplePtC`, and `Comp.inlR`.
5. Transfers through `substExpr` / `substNoQueryComp` / `substQueryComp` (`compileFsMultiAtomic`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (AtomicPureOp Comp Expr Iface Ops Sig Ty Var atomicSig)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed qFree withOpQ)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp envFst2 envId1
  exprWk1 liftEnv1 liftEnv2 liftEnvFold liftEnvFst liftEnvMk3 liftEnvPred2 substExpr
  substNoQueryComp substQueryComp)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW exprLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift botVar dynExtOps elimDynComp
  elimDynExpr)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtSamp inlOpsC
  inlOpsE isSamplePt noSamp withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compLitW_renameM' compOpW_renameM
  dynOpLen exprLitW_renameM exprOpW_renameM liftCompLen liftExprLen liftExprLen_of_qFree
  tightExprLen tightExprLen_mono tightExprLen_renameM)

namespace Computational.Proofs.WordRAM.Session.TightAdviceMacro

/-! ## §1. Structural Invariance & Monotonicity of `qFree`, `liftExprLen`, `liftCompLen` -/

section Structural

@[simp] theorem qFree_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (Expr.renameM ρ e) = qFree tbl e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ρ, .op o a => by dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl ρ a]
  | _, _, _, ρ, .mulK _ a | _, _, _, ρ, .divK _ a | _, _, _, ρ, .modK _ a
  | _, _, _, ρ, .not a | _, _, _, ρ, .fst a | _, _, _, ρ, .snd a | _, _, _, ρ, .inl a
  | _, _, _, ρ, .inr a | _, _, _, ρ, .some a | _, _, _, ρ, .len a | _, _, _, ρ, .tconst a =>
      qFree_renameM tbl ρ a
  | _, _, _, ρ, .add a b | _, _, _, ρ, .sub a b | _, _, _, ρ, .lt a b | _, _, _, ρ, .eqN a b
  | _, _, _, ρ, .and a b | _, _, _, ρ, .pair a b | _, _, _, ρ, .cons a b | _, _, _, ρ, .take a b
  | _, _, _, ρ, .appendL _ a b | _, _, _, ρ, .tget a b => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl ρ a, qFree_renameM tbl ρ b]
  | _, _, _, ρ, .letE a b | _, _, _, ρ, .findB _ a b | _, _, _, ρ, .anyB _ a b
  | _, _, _, ρ, .mapB _ a b => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl ρ a, qFree_renameM tbl _ b]
  | _, _, _, ρ, .ite a b c | _, _, _, ρ, .tset a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ρ a, qFree_renameM tbl ρ b, qFree_renameM tbl ρ c]
  | _, _, _, ρ, .caseOpt a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ρ a, qFree_renameM tbl ρ b, qFree_renameM tbl _ c]
  | _, _, _, ρ, .caseSum a b c | _, _, _, ρ, .foldrB _ a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ρ a, qFree_renameM tbl _ b, qFree_renameM tbl _ c]

@[simp] theorem liftExprLen_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    liftExprLen tbl opL qL_op (Expr.renameM ρ e) = liftExprLen tbl opL qL_op e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
    cases hq : qFree tbl (.op o a) with
    | true =>
      have hq' : qFree tbl (Expr.renameM ρ (.op o a)) = true := (qFree_renameM tbl ρ _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' : qFree tbl (Expr.renameM ρ (.op o a)) = false := (qFree_renameM tbl ρ _).trans hq
      dsimp only [Expr.renameM] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rw [iha ρ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (Expr.renameM ρ _) = true := (qFree_renameM tbl ρ _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' : qFree tbl (Expr.renameM ρ _) = false := (qFree_renameM tbl ρ _).trans hq
      dsimp only [Expr.renameM] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha ρ]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (Expr.renameM ρ _) = true := (qFree_renameM tbl ρ _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' : qFree tbl (Expr.renameM ρ _) = false := (qFree_renameM tbl ρ _).trans hq
      dsimp only [Expr.renameM] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha ρ, ihb ρ]
  | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (Expr.renameM ρ _) = true := (qFree_renameM tbl ρ _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' : qFree tbl (Expr.renameM ρ _) = false := (qFree_renameM tbl ρ _).trans hq
      dsimp only [Expr.renameM] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha ρ, ihb _]
  | ite a b c iha ihb ihc | tset a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (Expr.renameM ρ _) = true := (qFree_renameM tbl ρ _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' : qFree tbl (Expr.renameM ρ _) = false := (qFree_renameM tbl ρ _).trans hq
      dsimp only [Expr.renameM] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha ρ, ihb ρ, ihc ρ]
  | caseOpt a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (Expr.renameM ρ _) = true := (qFree_renameM tbl ρ _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' : qFree tbl (Expr.renameM ρ _) = false := (qFree_renameM tbl ρ _).trans hq
      dsimp only [Expr.renameM] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha ρ, ihb ρ, ihc _]
  | caseSum a b c iha ihb ihc | foldrB _ a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (Expr.renameM ρ _) = true := (qFree_renameM tbl ρ _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq, tightExprLen_renameM]
    | false =>
      have hq' : qFree tbl (Expr.renameM ρ _) = false := (qFree_renameM tbl ρ _).trans hq
      dsimp only [Expr.renameM] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha ρ, ihb _, ihc _]

@[simp] theorem liftCompLen_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL sL qL (Comp.renameM ρ c) =
        liftCompLen I E tbl stbl opL sL qL c
  | _, _, _, ρ, .ret e => liftExprLen_renameM tbl opL _ ρ e
  | _, _, _, ρ, .bind c k => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftCompLen_renameM I E tbl stbl opL sL qL ρ c,
        liftCompLen_renameM I E tbl stbl opL sL qL _ k]
  | _, _, _, ρ, .ite b c d => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM, qFree_renameM, liftCompLen_renameM I E tbl stbl opL sL qL ρ c,
        liftCompLen_renameM I E tbl stbl opL sL qL ρ d]
  | _, _, _, ρ, .caseOpt b c d => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM, qFree_renameM, liftCompLen_renameM I E tbl stbl opL sL qL ρ c,
        liftCompLen_renameM I E tbl stbl opL sL qL _ d]
  | _, _, _, ρ, .caseSum b c d => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM, qFree_renameM, liftCompLen_renameM I E tbl stbl opL sL qL _ c,
        liftCompLen_renameM I E tbl stbl opL sL qL _ d]
  | _, _, _, ρ, .sample _ e | _, _, _, ρ, .query _ e => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM, qFree_renameM]
  | _, _, _, ρ, .iter _ e b | _, _, _, ρ, .findM _ e b | _, _, _, ρ, .anyM _ e b
  | _, _, _, ρ, .mapM _ e b => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM, qFree_renameM, liftCompLen_renameM I E tbl stbl opL sL qL _ b]
  | _, _, _, ρ, .consumeFirstM _ l p mk => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM, liftExprLen_renameM, qFree_renameM, qFree_renameM,
        liftCompLen_renameM I E tbl stbl opL sL qL _ p]
  | _, _, _, ρ, .foldM _ l z f => by
      dsimp only [Comp.renameM, liftCompLen]
      rw [liftExprLen_renameM, liftExprLen_renameM, qFree_renameM, qFree_renameM,
        liftCompLen_renameM I E tbl stbl opL sL qL _ f]

theorem liftExprLen_mono {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {opL₁ opL₂ : O.Op → ℕ}
    {qL₁ qL₂ : {o : O.Op // (tbl o).isSome = true} → ℕ}
    (hop : ∀ o, opL₁ o ≤ opL₂ o) (hq : ∀ g, qL₁ g ≤ qL₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      liftExprLen tbl opL₁ qL₁ e ≤ liftExprLen tbl opL₂ qL₂ e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => by
      dsimp only [liftExprLen]
      split_ifs with hqf htbl
      · exact tightExprLen_mono hop (.op o a)
      · have := liftExprLen_mono tbl hop hq a; have := hq ⟨o, htbl⟩; omega
      · have := liftExprLen_mono tbl hop hq a; have := hop o; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [liftExprLen]
      split_ifs
      · exact tightExprLen_mono hop _
      · have := liftExprLen_mono tbl hop hq a; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftExprLen]
      split_ifs
      · exact tightExprLen_mono hop _
      · have := liftExprLen_mono tbl hop hq a; have := liftExprLen_mono tbl hop hq b; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftExprLen]
      split_ifs
      · exact tightExprLen_mono hop _
      · have := liftExprLen_mono tbl hop hq a
        have := liftExprLen_mono tbl hop hq b
        have := liftExprLen_mono tbl hop hq c; omega

theorem liftCompLen_mono {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {opL₁ opL₂ : O.Op → ℕ} {sL₁ sL₂ : ℕ}
    {qL₁ qL₂ : (withOpQ I E tbl stbl).Tag → ℕ}
    (hop : ∀ o, opL₁ o ≤ opL₂ o) (hs : sL₁ ≤ sL₂) (hq : ∀ g, qL₁ g ≤ qL₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL₁ sL₁ qL₁ c ≤ liftCompLen I E tbl stbl opL₂ sL₂ qL₂ c
  | _, _, .ret e => liftExprLen_mono tbl hop (fun g => hq (.inl g)) e
  | _, _, .bind c k => by
      have := liftCompLen_mono I E tbl stbl hop hs hq c
      have := liftCompLen_mono I E tbl stbl hop hs hq k
      dsimp only [liftCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) b
      have := liftCompLen_mono I E tbl stbl hop hs hq c
      have := liftCompLen_mono I E tbl stbl hop hs hq d
      dsimp only [liftCompLen]; omega
  | _, _, .sample s e => by
      have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) e
      dsimp only [liftCompLen]
      by_cases hst : (stbl s).isSome = true
      · have := hq (.inr (.inl ⟨s, hst⟩))
        simp only [hst, ↓reduceDIte]; omega
      · have hns : (stbl s).isSome = false := Bool.eq_false_iff.mpr hst
        simp only [hns, Bool.false_eq_true, ↓reduceDIte]; omega
  | _, _, .query g e => by
      have := liftExprLen_mono tbl hop (fun g' => hq (.inl g')) e
      have := hq (.inr (.inr g))
      dsimp only [liftCompLen]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) e
      have := liftCompLen_mono I E tbl stbl hop hs hq b
      dsimp only [liftCompLen]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) l
      have := liftCompLen_mono I E tbl stbl hop hs hq p
      have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) mk
      dsimp only [liftCompLen]; omega
  | _, _, .foldM _ l z f => by
      have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) l
      have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) z
      have := liftCompLen_mono I E tbl stbl hop hs hq f
      dsimp only [liftCompLen]; omega

theorem liftExprLen_letE {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {u t : Ty S} (x : Expr O Γ u) (b : Expr O (u :: Γ) t) :
    liftExprLen tbl opL qL_op (.letE x b) =
      liftExprLen tbl opL qL_op x + liftExprLen tbl opL qL_op b + 6 := by
  conv_lhs => dsimp only [liftExprLen]
  cases hx : qFree tbl x <;> cases hb : qFree tbl b <;>
    simp [qFree, hx, hb, liftExprLen_of_qFree, tightExprLen]

end Structural

/-! ## §2. `macroExprLen` / `macroCompLen` & Pure / PureAux Macro Transfers -/

section MacroLen

/-- Pure recursive upper bound on `liftExprLen` across macro-compiled expressions, charging `opW o`
for each `.op o` occurrence and the `liftExprLen` `else`-branch constant on outer AST nodes. -/
@[expose] def macroExprLen {S : Sig} {O : Ops S} (opW : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ => 6
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => 4
  | _, _, .nil => 11
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b =>
      macroExprLen opW a + macroExprLen opW b + 34
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a =>
      macroExprLen opW a + 20
  | _, _, .lt a b => macroExprLen opW a + macroExprLen opW b + 35
  | _, _, .eqN a b => macroExprLen opW a + macroExprLen opW b + 39
  | _, _, .ite c a b => macroExprLen opW c + macroExprLen opW a + macroExprLen opW b + 18
  | _, _, .pair a b => macroExprLen opW a + macroExprLen opW b + 42
  | _, _, .fst a | _, _, .snd a => macroExprLen opW a + 21
  | _, _, .inl a | _, _, .inr a | _, _, .some a => macroExprLen opW a + 28
  | _, _, .caseOpt e n s => macroExprLen opW e + macroExprLen opW n + macroExprLen opW s + 33
  | _, _, .caseSum e l r => macroExprLen opW e + macroExprLen opW l + macroExprLen opW r + 51
  | _, _, .letE x b => macroExprLen opW x + macroExprLen opW b + 6
  | _, _, .op o a => macroExprLen opW a + opW o
  | _, _, .cons x l => macroExprLen opW x + macroExprLen opW l + 52
  | _, _, .len l => macroExprLen opW l + 17
  | _, _, .take n l => macroExprLen opW n + macroExprLen opW l + 43
  | _, _, .appendL _ a b => macroExprLen opW a + macroExprLen opW b + 61
  | _, _, .findB _ l q => macroExprLen opW l + macroExprLen opW q + 59
  | _, _, .anyB _ l q => macroExprLen opW l + macroExprLen opW q + 59
  | _, _, .mapB _ l f => macroExprLen opW l + macroExprLen opW f + 64
  | _, _, .foldrB _ l z f => macroExprLen opW l + macroExprLen opW z + macroExprLen opW f + 181
  | _, _, .tconst a => macroExprLen opW a + 25
  | _, _, .tget m i => macroExprLen opW m + macroExprLen opW i + 50
  | _, _, .tset m i a => macroExprLen opW m + macroExprLen opW i + macroExprLen opW a + 88

/-- Pure recursive upper bound on `liftCompLen` across macro-compiled computations. -/
@[expose] def macroCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => macroExprLen opW e
  | _, _, .bind c k => macroCompLen opW sW qW c + macroCompLen opW sW qW k + 6
  | _, _, .ite b c d =>
      macroExprLen opW b + macroCompLen opW sW qW c + macroCompLen opW sW qW d + 18
  | _, _, .caseOpt e n s =>
      macroExprLen opW e + macroCompLen opW sW qW n + macroCompLen opW sW qW s + 33
  | _, _, .caseSum e l r =>
      macroExprLen opW e + macroCompLen opW sW qW l + macroCompLen opW sW qW r + 51
  | _, _, .sample s e => macroExprLen opW e + sW s
  | _, _, .query g e => macroExprLen opW e + qW g
  | _, _, .iter _ e b => macroExprLen opW e + macroCompLen opW sW qW b + 40
  | _, _, .findM _ l p => macroExprLen opW l + macroCompLen opW sW qW p + 59
  | _, _, .anyM _ l p => macroExprLen opW l + macroCompLen opW sW qW p + 59
  | _, _, .mapM _ l f => macroExprLen opW l + macroCompLen opW sW qW f + 64
  | _, _, .consumeFirstM _ l p mk =>
      macroExprLen opW l + macroCompLen opW sW qW p + macroExprLen opW mk + 406
  | _, _, .foldM _ l z f =>
      macroExprLen opW l + macroExprLen opW z + macroCompLen opW sW qW f + 71

theorem macroExprLen_mono {S : Sig} {O : Ops S} {opW₁ opW₂ : O.Op → ℕ}
    (h : ∀ o, opW₁ o ≤ opW₂ o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      macroExprLen opW₁ e ≤ macroExprLen opW₂ e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => Nat.add_le_add (macroExprLen_mono h a) (h o)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by have := macroExprLen_mono h a; dsimp only [macroExprLen]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have := macroExprLen_mono h a; have := macroExprLen_mono h b
      dsimp only [macroExprLen]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have := macroExprLen_mono h a; have := macroExprLen_mono h b; have := macroExprLen_mono h c
      dsimp only [macroExprLen]; omega

theorem macroCompLen_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {opW₁ opW₂ : O.Op → ℕ} {sW₁ sW₂ : I.smp.Samp → ℕ} {qW₁ qW₂ : I.Tag → ℕ}
    (hop : ∀ o, opW₁ o ≤ opW₂ o) (hs : ∀ s, sW₁ s ≤ sW₂ s) (hq : ∀ g, qW₁ g ≤ qW₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      macroCompLen opW₁ sW₁ qW₁ c ≤ macroCompLen opW₂ sW₂ qW₂ c
  | _, _, .ret e => macroExprLen_mono hop e
  | _, _, .bind c k => by
      have := macroCompLen_mono hop hs hq c; have := macroCompLen_mono hop hs hq k
      dsimp only [macroCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := macroExprLen_mono hop b
      have := macroCompLen_mono hop hs hq c; have := macroCompLen_mono hop hs hq d
      dsimp only [macroCompLen]; omega
  | _, _, .sample s e => Nat.add_le_add (macroExprLen_mono hop e) (hs s)
  | _, _, .query g e => Nat.add_le_add (macroExprLen_mono hop e) (hq g)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := macroExprLen_mono hop e; have := macroCompLen_mono hop hs hq b
      dsimp only [macroCompLen]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have := macroExprLen_mono hop l; have := macroCompLen_mono hop hs hq p
      have := macroExprLen_mono hop mk; dsimp only [macroCompLen]; omega
  | _, _, .foldM _ l z f => by
      have := macroExprLen_mono hop l; have := macroExprLen_mono hop z
      have := macroCompLen_mono hop hs hq f; dsimp only [macroCompLen]; omega

@[simp] theorem macroExprLen_renameM {S : Sig} {O : Ops S} (opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      macroExprLen opW (Expr.renameM ρ e) = macroExprLen opW e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ρ, .op _ a | _, _, _, ρ, .mulK _ a | _, _, _, ρ, .divK _ a | _, _, _, ρ, .modK _ a
  | _, _, _, ρ, .not a | _, _, _, ρ, .fst a | _, _, _, ρ, .snd a | _, _, _, ρ, .inl a
  | _, _, _, ρ, .inr a | _, _, _, ρ, .some a | _, _, _, ρ, .len a | _, _, _, ρ, .tconst a => by
      dsimp only [Expr.renameM, macroExprLen]; rw [macroExprLen_renameM opW ρ a]
  | _, _, _, ρ, .add a b | _, _, _, ρ, .sub a b | _, _, _, ρ, .lt a b | _, _, _, ρ, .eqN a b
  | _, _, _, ρ, .and a b | _, _, _, ρ, .pair a b | _, _, _, ρ, .cons a b | _, _, _, ρ, .take a b
  | _, _, _, ρ, .appendL _ a b | _, _, _, ρ, .tget a b => by
      dsimp only [Expr.renameM, macroExprLen]
      rw [macroExprLen_renameM opW ρ a, macroExprLen_renameM opW ρ b]
  | _, _, _, ρ, .letE a b | _, _, _, ρ, .findB _ a b | _, _, _, ρ, .anyB _ a b
  | _, _, _, ρ, .mapB _ a b => by
      dsimp only [Expr.renameM, macroExprLen]
      rw [macroExprLen_renameM opW ρ a, macroExprLen_renameM opW _ b]
  | _, _, _, ρ, .ite a b c | _, _, _, ρ, .tset a b c => by
      dsimp only [Expr.renameM, macroExprLen]
      rw [macroExprLen_renameM opW ρ a, macroExprLen_renameM opW ρ b, macroExprLen_renameM opW ρ c]
  | _, _, _, ρ, .caseOpt a b c => by
      dsimp only [Expr.renameM, macroExprLen]
      rw [macroExprLen_renameM opW ρ a, macroExprLen_renameM opW ρ b, macroExprLen_renameM opW _ c]
  | _, _, _, ρ, .caseSum a b c | _, _, _, ρ, .foldrB _ a b c => by
      dsimp only [Expr.renameM, macroExprLen]
      rw [macroExprLen_renameM opW ρ a, macroExprLen_renameM opW _ b, macroExprLen_renameM opW _ c]

@[simp] theorem macroCompLen_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      macroCompLen opW sW qW (Comp.renameM ρ c) = macroCompLen opW sW qW c
  | _, _, _, ρ, .ret e | _, _, _, ρ, .sample _ e | _, _, _, ρ, .query _ e => by
      dsimp only [Comp.renameM, macroCompLen]; rw [macroExprLen_renameM]
  | _, _, _, ρ, .bind c k => by
      dsimp only [Comp.renameM, macroCompLen]
      rw [macroCompLen_renameM opW sW qW ρ c, macroCompLen_renameM opW sW qW _ k]
  | _, _, _, ρ, .ite b c d => by
      dsimp only [Comp.renameM, macroCompLen]
      rw [macroExprLen_renameM, macroCompLen_renameM opW sW qW ρ c,
        macroCompLen_renameM opW sW qW ρ d]
  | _, _, _, ρ, .caseOpt b c d => by
      dsimp only [Comp.renameM, macroCompLen]
      rw [macroExprLen_renameM, macroCompLen_renameM opW sW qW ρ c,
        macroCompLen_renameM opW sW qW _ d]
  | _, _, _, ρ, .caseSum b c d => by
      dsimp only [Comp.renameM, macroCompLen]
      rw [macroExprLen_renameM, macroCompLen_renameM opW sW qW _ c,
        macroCompLen_renameM opW sW qW _ d]
  | _, _, _, ρ, .iter _ e b | _, _, _, ρ, .findM _ e b | _, _, _, ρ, .anyM _ e b
  | _, _, _, ρ, .mapM _ e b => by
      dsimp only [Comp.renameM, macroCompLen]
      rw [macroExprLen_renameM, macroCompLen_renameM opW sW qW _ b]
  | _, _, _, ρ, .consumeFirstM _ l p mk => by
      dsimp only [Comp.renameM, macroCompLen]
      rw [macroExprLen_renameM, macroExprLen_renameM, macroCompLen_renameM opW sW qW _ p]
  | _, _, _, ρ, .foldM _ l z f => by
      dsimp only [Comp.renameM, macroCompLen]
      rw [macroExprLen_renameM, macroExprLen_renameM, macroCompLen_renameM opW sW qW _ f]

private theorem liftExprLen_unary_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ) {Γ : List (Ty S)} {t u : Ty S}
    (a : Expr O Γ t) (f : Expr O Γ t → Expr O Γ u) (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂)
    (hqf : qFree tbl (f a) = qFree tbl a)
    (hTrue : qFree tbl a = true → tightExprLen opL (f a) = tightExprLen opL a + k₁)
    (hFalse : qFree tbl a = false →
      liftExprLen tbl opL qL_op (f a) = liftExprLen tbl opL qL_op a + k₂) :
    liftExprLen tbl opL qL_op (f a) ≤ liftExprLen tbl opL qL_op a + k₂ := by
  cases ha : qFree tbl a with
  | true =>
    have h1 := liftExprLen_of_qFree tbl opL qL_op (f a) (hqf.trans ha)
    have h2 := liftExprLen_of_qFree tbl opL qL_op a ha
    have h3 := hTrue ha
    omega
  | false => rw [hFalse ha]

private theorem liftExprLen_binary_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ₁ Γ₂ Γ : List (Ty S)} {t₁ t₂ u : Ty S}
    (a : Expr O Γ₁ t₁) (b : Expr O Γ₂ t₂) (e : Expr O Γ u) (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂)
    (hqf : qFree tbl e = (qFree tbl a && qFree tbl b))
    (hTrue : qFree tbl a = true → qFree tbl b = true →
      tightExprLen opL e = tightExprLen opL a + tightExprLen opL b + k₁)
    (hFalse : qFree tbl e = false →
      liftExprLen tbl opL qL_op e =
        liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + k₂) :
    liftExprLen tbl opL qL_op e ≤
      liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + k₂ := by
  cases ha : qFree tbl a <;> cases hb : qFree tbl b
  · rw [hFalse (by rw [hqf, ha, hb]; rfl)]
  · rw [hFalse (by rw [hqf, ha, hb]; rfl)]
  · rw [hFalse (by rw [hqf, ha, hb]; rfl)]
  · have h1 := liftExprLen_of_qFree tbl opL qL_op e (by rw [hqf, ha, hb]; rfl)
    have h2 := liftExprLen_of_qFree tbl opL qL_op a ha
    have h3 := liftExprLen_of_qFree tbl opL qL_op b hb
    have h4 := hTrue ha hb
    omega

private theorem liftExprLen_ternary_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ₁ Γ₂ Γ₃ Γ : List (Ty S)} {t₁ t₂ t₃ u : Ty S}
    (a : Expr O Γ₁ t₁) (b : Expr O Γ₂ t₂) (c : Expr O Γ₃ t₃) (e : Expr O Γ u)
    (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂)
    (hqf : qFree tbl e = (qFree tbl a && qFree tbl b && qFree tbl c))
    (hTrue : qFree tbl a = true → qFree tbl b = true → qFree tbl c = true →
      tightExprLen opL e = tightExprLen opL a + tightExprLen opL b + tightExprLen opL c + k₁)
    (hFalse : qFree tbl e = false →
      liftExprLen tbl opL qL_op e =
        liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b +
          liftExprLen tbl opL qL_op c + k₂) :
    liftExprLen tbl opL qL_op e ≤
      liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b +
        liftExprLen tbl opL qL_op c + k₂ := by
  cases ha : qFree tbl a <;> cases hb : qFree tbl b <;> cases hc : qFree tbl c
  · rw [hFalse (by rw [hqf, ha, hb, hc]; rfl)]
  · rw [hFalse (by rw [hqf, ha, hb, hc]; rfl)]
  · rw [hFalse (by rw [hqf, ha, hb, hc]; rfl)]
  · rw [hFalse (by rw [hqf, ha, hb, hc]; rfl)]
  · rw [hFalse (by rw [hqf, ha, hb, hc]; rfl)]
  · rw [hFalse (by rw [hqf, ha, hb, hc]; rfl)]
  · rw [hFalse (by rw [hqf, ha, hb, hc]; rfl)]
  · have h1 := liftExprLen_of_qFree tbl opL qL_op e (by rw [hqf, ha, hb, hc]; rfl)
    have h2 := liftExprLen_of_qFree tbl opL qL_op a ha
    have h3 := liftExprLen_of_qFree tbl opL qL_op b hb
    have h4 := liftExprLen_of_qFree tbl opL qL_op c hc
    have h5 := hTrue ha hb hc
    omega

theorem liftExprLen_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T') (opL : O₂.Op → ℕ)
    (qL_op : {o : O₂.Op // (tbl o).isSome = true} → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      liftExprLen tbl opL qL_op (compilePureExpr M e) ≤
        macroExprLen (fun o => liftExprLen tbl opL qL_op (M.opMacro o) + 6) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => by
      have iha := liftExprLen_compilePureExpr_le M tbl opL qL_op a
      dsimp only [compilePureExpr, macroExprLen, Expr.wkTop1]
      rw [liftExprLen_letE, liftExprLen_renameM]
      omega
  | _, _, .mulK k a =>
      (liftExprLen_unary_le tbl opL qL_op _ (.mulK k) 8 20 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 20)
  | _, _, .divK k a =>
      (liftExprLen_unary_le tbl opL qL_op _ (.divK k) 8 20 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 20)
  | _, _, .modK k a =>
      (liftExprLen_unary_le tbl opL qL_op _ (.modK k) 8 20 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 20)
  | _, _, .not a =>
      (liftExprLen_unary_le tbl opL qL_op _ .not 8 20 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 20)
  | _, _, .fst a =>
      (liftExprLen_unary_le tbl opL qL_op _ .fst 9 21 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 21)
  | _, _, .snd a =>
      (liftExprLen_unary_le tbl opL qL_op _ .snd 9 21 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 21)
  | _, _, .inl a =>
      (liftExprLen_unary_le tbl opL qL_op _ .inl 16 28 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 28)
  | _, _, .inr a =>
      (liftExprLen_unary_le tbl opL qL_op _ .inr 16 28 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 28)
  | _, _, .some a =>
      (liftExprLen_unary_le tbl opL qL_op _ .some 16 28 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 28)
  | _, _, .len a =>
      (liftExprLen_unary_le tbl opL qL_op _ .len 5 17 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 17)
  | _, _, .tconst a =>
      (liftExprLen_unary_le tbl opL qL_op _ .tconst 13 25 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureExpr_le M tbl opL qL_op a) 25)
  | _, _, .add a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.add _ _) 10 34 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .sub a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.sub _ _) 10 34 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .and a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.and _ _) 10 34 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .lt a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.lt _ _) 11 35 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .eqN a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.eqN _ _) 15 39 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .pair a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.pair _ _) 18 42 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .cons a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.cons _ _) 28 52 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .take a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.take _ _) 19 43 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .appendL K a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.appendL K _ _) 37 61 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .findB K a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.findB K _ _) 49 59 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .anyB K a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.anyB K _ _) 52 59 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .mapB K a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.mapB K _ _) 52 64 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .tget a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.tget _ _) 26 50 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .letE a b => by
      dsimp only [compilePureExpr, macroExprLen]
      rw [liftExprLen_letE]
      have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
      have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
      omega
  | _, _, .ite a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.ite _ _ _) 6 18 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)
  | _, _, .caseOpt a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.caseOpt _ _ _) 21 33 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)
  | _, _, .caseSum a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.caseSum _ _ _) 39 51 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)
  | _, _, .foldrB K a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.foldrB K _ _ _) 38 181 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)
  | _, _, .tset a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.tset _ _ _) 52 88 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)

theorem liftCompLen_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    (stbl : SampQTbl I₂ T') (opL : O₂.Op → ℕ) (sL : ℕ)
    (qL : (withOpQ I₂ E tbl stbl).Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      liftCompLen I₂ E tbl stbl opL sL qL (compilePureComp M c) ≤
        macroCompLen
          (fun o => liftExprLen tbl opL (fun g => qL (.inl g)) (M.opMacro o) + 6)
          (fun s => liftCompLen I₂ E tbl stbl opL sL qL (M.sampMacro s) + 6)
          (fun g => liftCompLen I₂ E tbl stbl opL sL qL (M.queryMacro g) + 6) c
  | _, _, .ret e => liftExprLen_compilePureExpr_le M tbl opL _ e
  | _, _, .bind c k => by
      have := liftCompLen_compilePureComp_le M E tbl stbl opL sL qL c
      have := liftCompLen_compilePureComp_le M E tbl stbl opL sL qL k
      dsimp only [compilePureComp, liftCompLen, macroCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) b
      have := liftCompLen_compilePureComp_le M E tbl stbl opL sL qL c
      have := liftCompLen_compilePureComp_le M E tbl stbl opL sL qL d
      dsimp only [compilePureComp, liftCompLen, macroCompLen]
      split_ifs <;> omega
  | _, _, .sample s e => by
      have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) e
      dsimp only [compilePureComp, liftCompLen, macroCompLen, compWkTop1]
      rw [liftCompLen_renameM]; omega
  | _, _, .query g e => by
      have := liftExprLen_compilePureExpr_le M tbl opL (fun g' => qL (.inl g')) e
      dsimp only [compilePureComp, liftCompLen, macroCompLen, compWkTop1]
      rw [liftCompLen_renameM]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) e
      have := liftCompLen_compilePureComp_le M E tbl stbl opL sL qL b
      dsimp only [compilePureComp, liftCompLen, macroCompLen]
      split_ifs <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) l
      have := liftCompLen_compilePureComp_le M E tbl stbl opL sL qL p
      have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) mk
      dsimp only [compilePureComp, liftCompLen, macroCompLen]
      split_ifs <;> omega
  | _, _, .foldM _ l z f => by
      have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) l
      have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) z
      have := liftCompLen_compilePureComp_le M E tbl stbl opL sL qL f
      dsimp only [compilePureComp, liftCompLen, macroCompLen]
      split_ifs <;> omega

theorem liftExprLen_compilePureAuxExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (tbl : OpQTbl O₂ T') (opL : O₂.Op → ℕ)
    (qL_op : {o : O₂.Op // (tbl o).isSome = true} → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      liftExprLen tbl opL qL_op (compilePureAuxExpr M e) ≤
        macroExprLen (fun o => liftExprLen tbl opL qL_op (M.opMacro o) + 6) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => by
      have iha := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
      dsimp only [compilePureAuxExpr, macroExprLen, callPureMacroAux]
      rw [liftExprLen_letE, liftExprLen_renameM]
      omega
  | _, _, .mulK k a =>
      (liftExprLen_unary_le tbl opL qL_op _ (.mulK k) 8 20 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 20)
  | _, _, .divK k a =>
      (liftExprLen_unary_le tbl opL qL_op _ (.divK k) 8 20 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 20)
  | _, _, .modK k a =>
      (liftExprLen_unary_le tbl opL qL_op _ (.modK k) 8 20 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 20)
  | _, _, .not a =>
      (liftExprLen_unary_le tbl opL qL_op _ .not 8 20 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 20)
  | _, _, .fst a =>
      (liftExprLen_unary_le tbl opL qL_op _ .fst 9 21 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 21)
  | _, _, .snd a =>
      (liftExprLen_unary_le tbl opL qL_op _ .snd 9 21 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 21)
  | _, _, .inl a =>
      (liftExprLen_unary_le tbl opL qL_op _ .inl 16 28 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 28)
  | _, _, .inr a =>
      (liftExprLen_unary_le tbl opL qL_op _ .inr 16 28 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 28)
  | _, _, .some a =>
      (liftExprLen_unary_le tbl opL qL_op _ .some 16 28 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 28)
  | _, _, .len a =>
      (liftExprLen_unary_le tbl opL qL_op _ .len 5 17 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 17)
  | _, _, .tconst a =>
      (liftExprLen_unary_le tbl opL qL_op _ .tconst 13 25 (by omega) rfl (fun _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [qFree, h])).trans
        (Nat.add_le_add_right (liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a) 25)
  | _, _, .add a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.add _ _) 10 34 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .sub a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.sub _ _) 10 34 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .and a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.and _ _) 10 34 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .lt a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.lt _ _) 11 35 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .eqN a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.eqN _ _) 15 39 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .pair a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.pair _ _) 18 42 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .cons a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.cons _ _) 28 52 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .take a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.take _ _) 19 43 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .appendL K a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.appendL K _ _) 37 61 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .findB K a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.findB K _ _) 49 59 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .anyB K a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.anyB K _ _) 52 59 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .mapB K a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.mapB K _ _) 52 64 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .tget a b =>
      (liftExprLen_binary_le tbl opL qL_op _ _ (.tget _ _) 26 50 (by omega) rfl (fun _ _ => rfl)
        (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            dsimp only [macroExprLen]; omega)
  | _, _, .letE a b => by
      dsimp only [compilePureAuxExpr, macroExprLen]
      rw [liftExprLen_letE]
      have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
      have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
      omega
  | _, _, .ite a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.ite _ _ _) 6 18 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)
  | _, _, .caseOpt a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.caseOpt _ _ _) 21 33 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)
  | _, _, .caseSum a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.caseSum _ _ _) 39 51 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)
  | _, _, .foldrB K a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.foldrB K _ _ _) 38 181 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)
  | _, _, .tset a b c =>
      (liftExprLen_ternary_le tbl opL qL_op _ _ _ (.tset _ _ _) 52 88 (by omega) rfl
        (fun _ _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])).trans
        (by have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op a
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op b
            have := liftExprLen_compilePureAuxExpr_le M tbl opL qL_op c
            dsimp only [macroExprLen]; omega)

theorem liftCompLen_compilePureAuxComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    (stbl : SampQTbl I₂ T') (opL : O₂.Op → ℕ) (sL : ℕ)
    (qL : (withOpQ I₂ E tbl stbl).Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      liftCompLen I₂ E tbl stbl opL sL qL (compilePureAuxComp M c) ≤
        macroCompLen
          (fun o => liftExprLen tbl opL (fun g => qL (.inl g)) (M.opMacro o) + 6)
          (fun s => liftCompLen I₂ E tbl stbl opL sL qL (M.sampMacro s) + 6)
          (fun g => liftCompLen I₂ E tbl stbl opL sL qL (M.queryMacro g) + 6) c
  | _, _, .ret e => liftExprLen_compilePureAuxExpr_le M tbl opL _ e
  | _, _, .bind c k => by
      have := liftCompLen_compilePureAuxComp_le M E tbl stbl opL sL qL c
      have := liftCompLen_compilePureAuxComp_le M E tbl stbl opL sL qL k
      dsimp only [compilePureAuxComp, liftCompLen, macroCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) b
      have := liftCompLen_compilePureAuxComp_le M E tbl stbl opL sL qL c
      have := liftCompLen_compilePureAuxComp_le M E tbl stbl opL sL qL d
      dsimp only [compilePureAuxComp, liftCompLen, macroCompLen]
      split_ifs <;> omega
  | _, _, .sample s e => by
      have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) e
      dsimp only [compilePureAuxComp, liftCompLen, macroCompLen, callMacroAux]
      rw [liftCompLen_renameM]; omega
  | _, _, .query g e => by
      have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g' => qL (.inl g')) e
      dsimp only [compilePureAuxComp, liftCompLen, macroCompLen, callMacroAux]
      rw [liftCompLen_renameM]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) e
      have := liftCompLen_compilePureAuxComp_le M E tbl stbl opL sL qL b
      dsimp only [compilePureAuxComp, liftCompLen, macroCompLen]
      split_ifs <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) l
      have := liftCompLen_compilePureAuxComp_le M E tbl stbl opL sL qL p
      have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) mk
      dsimp only [compilePureAuxComp, liftCompLen, macroCompLen]
      split_ifs <;> omega
  | _, _, .foldM _ l z f => by
      have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) l
      have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) z
      have := liftCompLen_compilePureAuxComp_le M E tbl stbl opL sL qL f
      dsimp only [compilePureAuxComp, liftCompLen, macroCompLen]
      split_ifs <;> omega

end MacroLen

/-! ## §3. Exact `qFree`-Preserving Transfers through `elimDynExpr` / `elimDynComp` -/

section ElimDynLift

/-- Lift an `OpQTbl O T'` onto `dynExtOps O` (leaving `DynIdOp` untabled). -/
@[expose] def dynOpQTbl {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι' : Type}
    {T' : OracleSpec ι'} (tbl : OpQTbl O T') : OpQTbl (dynExtOps O) T'
  | .inl o => (tbl o).map fun io =>
      { q := io.q, raw := io.raw, dec := io.dec,
        post := Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE io.post }
  | .inr _ => none

private theorem dynOpQTbl_isSome_inl {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') (o : O.Op) :
    (dynOpQTbl tbl (.inl o)).isSome = (tbl o).isSome := by
  dsimp only [dynOpQTbl]; cases tbl o <;> rfl

theorem qFree_elimDynExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) :
    qFree tbl (elimDynExpr L e) = qFree (dynOpQTbl tbl) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | @op Γ' o a iha =>
    cases o with
    | inl o =>
      dsimp only [elimDynExpr, qFree]
      rw [dynOpQTbl_isSome_inl, iha]
    | inr o =>
      cases o with
      | idKey isB =>
        cases isB <;>
          (dsimp only [elimDynExpr, qFree, dynOpQTbl]
           simp only [Bool.false_eq_true, ↓reduceIte, qFree, Bool.and_true, Bool.true_and,
             Option.isSome_none, Bool.not_false]
           exact iha)
      | lIds66 odd =>
        let vIds : Expr O (.unit :: (Γ' ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ'))
        let s1 := if odd then Expr.fst vIds else Expr.snd vIds
        let s2 := if odd then Expr.snd vIds else Expr.fst vIds
        have hbody : qFree tbl (L.mkPure (.bytesCat 33 33)
            (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) = true := by
          rw [L.qFree_mkPure tbl hPure]
          dsimp only [qFree]
          rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure]
          cases odd <;> rfl
        change (qFree tbl (elimDynExpr L a) && qFree tbl (L.mkPure (.bytesCat 33 33)
            (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2)))) =
          (!(dynOpQTbl tbl (Sum.inr (.lIds66 odd))).isSome && qFree (dynOpQTbl tbl) a)
        rw [hbody, iha]
        simp [dynOpQTbl]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha
  | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha => exact iha
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
      dsimp only [elimDynExpr, qFree]; rw [iha, ihb]
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      dsimp only [elimDynExpr, qFree]; rw [iha, ihb, ihc]

/-- Pull back a tabled-op query length function from `tbl` to `dynOpQTbl tbl`. -/
@[expose] def dynOpQL {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι' : Type}
    {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ) :
    {o : (dynExtOps O).Op // (dynOpQTbl tbl o).isSome = true} → ℕ
  | ⟨.inl o, h⟩ => qL_op ⟨o, by rw [← dynOpQTbl_isSome_inl tbl o]; exact h⟩
  | ⟨.inr _, h⟩ => nomatch h

theorem liftExprLen_elimDynExpr_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (opL : O.Op → ℕ) (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hSer : ∀ {Δ} (e : Expr O Δ _), tightExprLen opL (L.mkPure .idKeySerialize e) ≤ tightExprLen opL e + 94)
    (hCat : ∀ {Δ} (e : Expr O Δ _), tightExprLen opL (L.mkPure (.bytesCat 33 33) e) ≤ tightExprLen opL e + 94)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) :
    liftExprLen tbl opL qL_op (elimDynExpr L e) ≤
      liftExprLen (dynOpQTbl tbl) (dynOpLen opL) (dynOpQL tbl qL_op) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | @op Γ' o a iha =>
    cases hq : qFree (dynOpQTbl tbl) (.op o a) with
    | true =>
      have hq' : qFree tbl (elimDynExpr L (.op o a)) = true := (qFree_elimDynExpr L tbl hPure _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact Computational.Proofs.WordRAM.Session.TightAdviceCore.tightExprLen_elimDynExpr_le
        L opL hSer hCat (.op o a)
    | false =>
      have hq' : qFree tbl (elimDynExpr L (.op o a)) = false := (qFree_elimDynExpr L tbl hPure _).trans hq
      cases o with
      | inl o =>
        dsimp only [elimDynExpr] at hq' ⊢; dsimp only [liftExprLen]
        simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]
        by_cases his : (tbl o).isSome = true
        · have his' : (dynOpQTbl tbl (Sum.inl o)).isSome = true := by
            rw [dynOpQTbl_isSome_inl]; exact his
          simp only [his, his', ↓reduceDIte, dynOpQL]; omega
        · have hnot : (tbl o).isSome = false := Bool.eq_false_iff.mpr his
          have hnot' : (dynOpQTbl tbl (Sum.inl o)).isSome = false := by
            rw [dynOpQTbl_isSome_inl]; exact hnot
          simp only [hnot, hnot', Bool.false_eq_true, ↓reduceDIte, dynOpLen]; omega
      | inr o =>
        cases o with
        | idKey isB =>
          let vIds : Expr O (.unit :: (Γ' ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ'))
          dsimp only [elimDynExpr]
          rw [liftExprLen_letE]
          have hqf : qFree tbl (if isB then Expr.snd vIds else Expr.fst vIds) = true := by
            cases isB <;> rfl
          rw [liftExprLen_of_qFree tbl opL qL_op _ hqf]
          have hbody : tightExprLen opL (if isB then Expr.snd vIds else Expr.fst vIds) = 15 := by
            cases isB <;> rfl
          rw [hbody]
          conv_rhs => dsimp only [liftExprLen]
          simp only [hq, Bool.false_eq_true, ↓reduceIte, dynOpQTbl, Option.isSome_none, ↓reduceDIte,
            dynOpLen]
          omega
        | lIds66 odd =>
          let vIds : Expr O (.unit :: (Γ' ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ'))
          let s1 := if odd then Expr.fst vIds else Expr.snd vIds
          let s2 := if odd then Expr.snd vIds else Expr.fst vIds
          have hs1 := hSer s1
          have hs2 := hSer s2
          have hc := hCat (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))
          have hbodyQ : qFree tbl (L.mkPure (.bytesCat 33 33)
              (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) = true := by
            rw [L.qFree_mkPure tbl hPure]; dsimp only [qFree]
            rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure]; cases odd <;> rfl
          have hbodyL : tightExprLen opL (L.mkPure (.bytesCat 33 33)
              (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) ≤ 330 := by
            cases odd <;>
              (dsimp only [s1, s2, vIds, tightExprLen] at hs1 hs2 hc ⊢
               simp only [Bool.false_eq_true, ↓reduceIte, tightExprLen] at hs1 hs2 hc ⊢; omega)
          have hlet : liftExprLen tbl opL qL_op (elimDynExpr L (.op (Sum.inr (.lIds66 odd)) a)) =
              liftExprLen tbl opL qL_op (elimDynExpr L a) +
                liftExprLen tbl opL qL_op (L.mkPure (.bytesCat 33 33)
                  (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) + 6 :=
            liftExprLen_letE tbl opL qL_op (elimDynExpr L a) _
          rw [hlet, liftExprLen_of_qFree tbl opL qL_op _ hbodyQ]
          conv_rhs => dsimp only [liftExprLen]
          simp only [hq, Bool.false_eq_true, ↓reduceIte, dynOpQTbl, Option.isSome_none, ↓reduceDIte,
            dynOpLen]
          omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    cases hq : qFree (dynOpQTbl tbl) _ with
    | true =>
      have hq' : qFree tbl (elimDynExpr L _) = true := (qFree_elimDynExpr L tbl hPure _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact Computational.Proofs.WordRAM.Session.TightAdviceCore.tightExprLen_elimDynExpr_le
        L opL hSer hCat _
    | false =>
      have hq' : qFree tbl (elimDynExpr L _) = false := (qFree_elimDynExpr L tbl hPure _).trans hq
      dsimp only [elimDynExpr] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
    cases hq : qFree (dynOpQTbl tbl) _ with
    | true =>
      have hq' : qFree tbl (elimDynExpr L _) = true := (qFree_elimDynExpr L tbl hPure _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact Computational.Proofs.WordRAM.Session.TightAdviceCore.tightExprLen_elimDynExpr_le
        L opL hSer hCat _
    | false =>
      have hq' : qFree tbl (elimDynExpr L _) = false := (qFree_elimDynExpr L tbl hPure _).trans hq
      dsimp only [elimDynExpr] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
    cases hq : qFree (dynOpQTbl tbl) _ with
    | true =>
      have hq' : qFree tbl (elimDynExpr L _) = true := (qFree_elimDynExpr L tbl hPure _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact Computational.Proofs.WordRAM.Session.TightAdviceCore.tightExprLen_elimDynExpr_le
        L opL hSer hCat _
    | false =>
      have hq' : qFree tbl (elimDynExpr L _) = false := (qFree_elimDynExpr L tbl hPure _).trans hq
      dsimp only [elimDynExpr] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega

/-- Pull back a `withOpQ` query-length function from `tbl` to `dynOpQTbl tbl`. -/
@[expose] def dynTagQL {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (qL : (withOpQ I E tbl stbl).Tag → ℕ) :
    (withOpQ I E (dynOpQTbl tbl) stbl).Tag → ℕ
  | .inl g => dynOpQL tbl (fun o => qL (.inl o)) g
  | .inr g => qL (.inr g)

theorem liftCompLen_elimDynComp_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ)
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hSer : ∀ {Δ} (e : Expr O Δ _), tightExprLen opL (L.mkPure .idKeySerialize e) ≤ tightExprLen opL e + 94)
    (hCat : ∀ {Δ} (e : Expr O Δ _), tightExprLen opL (L.mkPure (.bytesCat 33 33) e) ≤ tightExprLen opL e + 94) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t),
      liftCompLen I E tbl stbl opL sL qL (elimDynComp L c) ≤
        liftCompLen I E (dynOpQTbl tbl) stbl (dynOpLen opL) sL (dynTagQL I E tbl stbl qL) c
  | _, _, .ret e => liftExprLen_elimDynExpr_le L tbl opL _ hPure hSer hCat e
  | _, _, .bind c k => by
      have := liftCompLen_elimDynComp_le L I E tbl stbl opL sL qL hPure hSer hCat c
      have := liftCompLen_elimDynComp_le L I E tbl stbl opL sL qL hPure hSer hCat k
      dsimp only [elimDynComp, liftCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := liftExprLen_elimDynExpr_le L tbl opL (fun g => qL (.inl g)) hPure hSer hCat b
      have hc := liftCompLen_elimDynComp_le L I E tbl stbl opL sL qL hPure hSer hCat c
      have hd := liftCompLen_elimDynComp_le L I E tbl stbl opL sL qL hPure hSer hCat d
      have hfn : (fun g => dynTagQL I E tbl stbl qL (.inl g)) =
          dynOpQL tbl (fun g => qL (.inl g)) := rfl
      dsimp only [elimDynComp, liftCompLen]
      rw [hfn, qFree_elimDynExpr L tbl hPure b]; omega
  | _, _, .sample s e => by
      have := liftExprLen_elimDynExpr_le L tbl opL (fun g => qL (.inl g)) hPure hSer hCat e
      dsimp only [elimDynComp, liftCompLen]
      simp only [qFree_elimDynExpr L tbl hPure e]
      by_cases hst : (stbl s).isSome = true
      · simp only [hst, ↓reduceDIte, dynTagQL]
        change liftExprLen tbl opL (fun g => qL (.inl g)) (elimDynExpr L e) +
            qL (.inr (.inl ⟨s, hst⟩)) + _ ≤
          liftExprLen (dynOpQTbl tbl) (dynOpLen opL) (dynOpQL tbl (fun g => qL (.inl g))) e +
            qL (.inr (.inl ⟨s, hst⟩)) + _
        omega
      · have hns : (stbl s).isSome = false := Bool.eq_false_iff.mpr hst
        simp only [hns, Bool.false_eq_true, ↓reduceDIte]
        change liftExprLen tbl opL (fun g => qL (.inl g)) (elimDynExpr L e) + sL + _ ≤
          liftExprLen (dynOpQTbl tbl) (dynOpLen opL) (dynOpQL tbl (fun g => qL (.inl g))) e + sL + _
        omega
  | _, _, .query g e => by
      have he := liftExprLen_elimDynExpr_le L tbl opL (fun g' => qL (.inl g')) hPure hSer hCat e
      have hfn : (fun g' => dynTagQL I E tbl stbl qL (.inl g')) =
          dynOpQL tbl (fun g' => qL (.inl g')) := rfl
      dsimp only [elimDynComp, liftCompLen]
      rw [hfn, qFree_elimDynExpr L tbl hPure e]
      dsimp only [dynTagQL]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := liftExprLen_elimDynExpr_le L tbl opL (fun g => qL (.inl g)) hPure hSer hCat e
      have hb := liftCompLen_elimDynComp_le L I E tbl stbl opL sL qL hPure hSer hCat b
      have hfn : (fun g => dynTagQL I E tbl stbl qL (.inl g)) =
          dynOpQL tbl (fun g => qL (.inl g)) := rfl
      dsimp only [elimDynComp, liftCompLen]
      rw [hfn, qFree_elimDynExpr L tbl hPure e]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := liftExprLen_elimDynExpr_le L tbl opL (fun g => qL (.inl g)) hPure hSer hCat l
      have hp := liftCompLen_elimDynComp_le L I E tbl stbl opL sL qL hPure hSer hCat p
      have hmk := liftExprLen_elimDynExpr_le L tbl opL (fun g => qL (.inl g)) hPure hSer hCat mk
      have hfn : (fun g => dynTagQL I E tbl stbl qL (.inl g)) =
          dynOpQL tbl (fun g => qL (.inl g)) := rfl
      dsimp only [elimDynComp, liftCompLen]
      rw [hfn, qFree_elimDynExpr L tbl hPure l, qFree_elimDynExpr L tbl hPure mk]; omega
  | _, _, .foldM _ l z f => by
      have hl := liftExprLen_elimDynExpr_le L tbl opL (fun g => qL (.inl g)) hPure hSer hCat l
      have hz := liftExprLen_elimDynExpr_le L tbl opL (fun g => qL (.inl g)) hPure hSer hCat z
      have hf := liftCompLen_elimDynComp_le L I E tbl stbl opL sL qL hPure hSer hCat f
      have hfn : (fun g => dynTagQL I E tbl stbl qL (.inl g)) =
          dynOpQL tbl (fun g => qL (.inl g)) := rfl
      dsimp only [elimDynComp, liftCompLen]
      rw [hfn, qFree_elimDynExpr L tbl hPure l, qFree_elimDynExpr L tbl hPure z]; omega

end ElimDynLift

/-! ## §4. Exact Transfers through `inlOpsE`/`inlOpsC`, `dropSamplePtC`, and `Comp.inlR` -/

section InlAndDrop

theorem qFree_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl₁ : OpQTbl O₁ T') (tbl₂ : OpQTbl (Ops.sum O₁ O₂) T')
    (hEq : ∀ o : O₁.Op, (tbl₂ (.inl o)).isSome = (tbl₁ o).isSome) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      qFree tbl₂ (inlOpsE (O₂ := O₂) e) = qFree tbl₁ e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [inlOpsE, qFree]
      have ih := qFree_inlOpsE tbl₁ tbl₂ hEq a
      rw [hEq o]
      exact congrArg (fun x => !(tbl₁ o).isSome && x) ih
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree_inlOpsE tbl₁ tbl₂ hEq a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [inlOpsE, qFree]
      rw [qFree_inlOpsE tbl₁ tbl₂ hEq a, qFree_inlOpsE tbl₁ tbl₂ hEq b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [inlOpsE, qFree]
      rw [qFree_inlOpsE tbl₁ tbl₂ hEq a, qFree_inlOpsE tbl₁ tbl₂ hEq b,
        qFree_inlOpsE tbl₁ tbl₂ hEq c]

theorem liftExprLen_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl₁ : OpQTbl O₁ T') (tbl₂ : OpQTbl (Ops.sum O₁ O₂) T')
    (hEq : ∀ o : O₁.Op, (tbl₂ (.inl o)).isSome = (tbl₁ o).isSome)
    (opL : (Ops.sum O₁ O₂).Op → ℕ)
    (qL₁ : {o : O₁.Op // (tbl₁ o).isSome = true} → ℕ)
    (qL₂ : {o : (Ops.sum O₁ O₂).Op // (tbl₂ o).isSome = true} → ℕ)
    (hqL : ∀ o (h₁ : (tbl₁ o).isSome = true) (h₂ : (tbl₂ (.inl o)).isSome = true),
      qL₂ ⟨.inl o, h₂⟩ = qL₁ ⟨o, h₁⟩)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) :
    liftExprLen tbl₂ opL qL₂ (inlOpsE (O₂ := O₂) e) =
      liftExprLen tbl₁ (fun o => opL (.inl o)) qL₁ e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
    cases hq : qFree tbl₁ (.op o a) with
    | true =>
      have hq' : qFree tbl₂ (inlOpsE (O₂ := O₂) (.op o a)) = true := (qFree_inlOpsE tbl₁ tbl₂ hEq _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq,
        TightAdviceCore.tightExprLen_inlOpsE]
    | false =>
      have hq' : qFree tbl₂ (inlOpsE (O₂ := O₂) (.op o a)) = false := (qFree_inlOpsE tbl₁ tbl₂ hEq _).trans hq
      dsimp only [inlOpsE] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]
      by_cases h₁ : (tbl₁ o).isSome = true
      · have h₂ : (tbl₂ (.inl o)).isSome = true := (hEq o).trans h₁
        simp only [h₁, h₂, ↓reduceDIte]
        rw [hqL o h₁ h₂]
        exact congrArg (fun x => x + qL₁ ⟨o, h₁⟩ + 24) iha
      · have h₁' : (tbl₁ o).isSome = false := Bool.eq_false_iff.mpr h₁
        have h₂' : (tbl₂ (.inl o)).isSome = false := (hEq o).trans h₁'
        simp only [h₁', h₂', Bool.false_eq_true, ↓reduceDIte]
        exact congrArg (fun x => x + opL (Sum.inl o) + 12) iha
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    cases hq : qFree tbl₁ _ with
    | true =>
      have hq' : qFree tbl₂ (inlOpsE (O₂ := O₂) _) = true := (qFree_inlOpsE tbl₁ tbl₂ hEq _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq,
        TightAdviceCore.tightExprLen_inlOpsE]
    | false =>
      have hq' : qFree tbl₂ (inlOpsE (O₂ := O₂) _) = false := (qFree_inlOpsE tbl₁ tbl₂ hEq _).trans hq
      dsimp only [inlOpsE] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
    cases hq : qFree tbl₁ _ with
    | true =>
      have hq' : qFree tbl₂ (inlOpsE (O₂ := O₂) _) = true := (qFree_inlOpsE tbl₁ tbl₂ hEq _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq,
        TightAdviceCore.tightExprLen_inlOpsE]
    | false =>
      have hq' : qFree tbl₂ (inlOpsE (O₂ := O₂) _) = false := (qFree_inlOpsE tbl₁ tbl₂ hEq _).trans hq
      dsimp only [inlOpsE] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha, ihb]
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
    cases hq : qFree tbl₁ _ with
    | true =>
      have hq' : qFree tbl₂ (inlOpsE (O₂ := O₂) _) = true := (qFree_inlOpsE tbl₁ tbl₂ hEq _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq,
        TightAdviceCore.tightExprLen_inlOpsE]
    | false =>
      have hq' : qFree tbl₂ (inlOpsE (O₂ := O₂) _) = false := (qFree_inlOpsE tbl₁ tbl₂ hEq _).trans hq
      dsimp only [inlOpsE] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte, iha, ihb, ihc]

theorem liftCompLen_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl₁ : OpQTbl O₁ T') (tbl₂ : OpQTbl (Ops.sum O₁ O₂) T')
    (stbl : SampQTbl I T')
    (hEq : ∀ o : O₁.Op, (tbl₂ (.inl o)).isSome = (tbl₁ o).isSome)
    (opL : (Ops.sum O₁ O₂).Op → ℕ) (sL : ℕ)
    (qL₁ : (withOpQ I E tbl₁ stbl).Tag → ℕ)
    (qL₂ : (withOpQ I E tbl₂ stbl).Tag → ℕ)
    (hqOp : ∀ o (h₁ : (tbl₁ o).isSome = true) (h₂ : (tbl₂ (.inl o)).isSome = true),
      qL₂ (.inl ⟨.inl o, h₂⟩) = qL₁ (.inl ⟨o, h₁⟩))
    (hqR : ∀ g, qL₂ (.inr g) = qL₁ (.inr g)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      liftCompLen I E tbl₂ stbl opL sL qL₂ (inlOpsC (O₂ := O₂) c) =
        liftCompLen I E tbl₁ stbl (fun o => opL (.inl o)) sL qL₁ c
  | _, _, .ret e =>
      liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g)) (fun g => qL₂ (.inl g)) hqOp e
  | _, _, .bind c k => by
      dsimp only [inlOpsC, liftCompLen]
      rw [liftCompLen_inlOpsC I E tbl₁ tbl₂ stbl hEq opL sL qL₁ qL₂ hqOp hqR c,
        liftCompLen_inlOpsC I E tbl₁ tbl₂ stbl hEq opL sL qL₁ qL₂ hqOp hqR k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [inlOpsC, liftCompLen]
      simp only [
        liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g)) (fun g => qL₂ (.inl g)) hqOp b,
        qFree_inlOpsE tbl₁ tbl₂ hEq b,
        liftCompLen_inlOpsC I E tbl₁ tbl₂ stbl hEq opL sL qL₁ qL₂ hqOp hqR c,
        liftCompLen_inlOpsC I E tbl₁ tbl₂ stbl hEq opL sL qL₁ qL₂ hqOp hqR d]
  | _, _, .sample s e => by
      dsimp only [inlOpsC, liftCompLen]
      simp only [
        liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g)) (fun g => qL₂ (.inl g)) hqOp e,
        qFree_inlOpsE tbl₁ tbl₂ hEq e]
      by_cases hst : (stbl s).isSome = true
      · simp only [hst, ↓reduceDIte, hqR]
      · have hns : (stbl s).isSome = false := Bool.eq_false_iff.mpr hst
        simp only [hns, Bool.false_eq_true, ↓reduceDIte]
  | _, _, .query g e => by
      dsimp only [inlOpsC, liftCompLen]
      simp only [
        liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g)) (fun g => qL₂ (.inl g)) hqOp e,
        qFree_inlOpsE tbl₁ tbl₂ hEq e, hqR]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [inlOpsC, liftCompLen]
      simp only [
        liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g)) (fun g => qL₂ (.inl g)) hqOp e,
        qFree_inlOpsE tbl₁ tbl₂ hEq e,
        liftCompLen_inlOpsC I E tbl₁ tbl₂ stbl hEq opL sL qL₁ qL₂ hqOp hqR b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [inlOpsC, liftCompLen]
      simp only [
        liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g)) (fun g => qL₂ (.inl g)) hqOp l,
        qFree_inlOpsE tbl₁ tbl₂ hEq l,
        liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g)) (fun g => qL₂ (.inl g)) hqOp mk,
        qFree_inlOpsE tbl₁ tbl₂ hEq mk,
        liftCompLen_inlOpsC I E tbl₁ tbl₂ stbl hEq opL sL qL₁ qL₂ hqOp hqR p]
  | _, _, .foldM _ l z f => by
      dsimp only [inlOpsC, liftCompLen]
      simp only [
        liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g)) (fun g => qL₂ (.inl g)) hqOp l,
        qFree_inlOpsE tbl₁ tbl₂ hEq l,
        liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g)) (fun g => qL₂ (.inl g)) hqOp z,
        qFree_inlOpsE tbl₁ tbl₂ hEq z,
        liftCompLen_inlOpsC I E tbl₁ tbl₂ stbl hEq opL sL qL₁ qL₂ hqOp hqR f]

theorem liftCompLen_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (J : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stblA : SampQTbl (withAtomicSmp J) T') (stblB : SampQTbl (withBaseSmp J) T')
    (hStA : ∀ s, (!isSamplePt s) = true → (stblA s).isSome = false)
    (hStB : ∀ s, (stblB s).isSome = false)
    (opL : O.Op → ℕ) (sL : ℕ)
    (qLA : (withOpQ (withAtomicSmp J) E tbl stblA).Tag → ℕ)
    (qLB : (withOpQ (withBaseSmp J) E tbl stblB).Tag → ℕ)
    (hqOp : ∀ o, qLB (.inl o) = qLA (.inl o))
    (hqJ : ∀ g, qLB (.inr (.inr g)) = qLA (.inr (.inr g))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      liftCompLen (withBaseSmp J) E tbl stblB opL sL qLB (dropSamplePtC c h) =
        liftCompLen (withAtomicSmp J) E tbl stblA opL sL qLA c
  | _, _, .ret e, _ => by
      dsimp only [dropSamplePtC, liftCompLen]
      have hfn : (fun g => qLB (.inl g)) = (fun g => qLA (.inl g)) := funext hqOp
      rw [hfn]
  | _, _, .bind c k, h => by
      dsimp only [dropSamplePtC, liftCompLen]
      rw [liftCompLen_dropSamplePtC J E tbl stblA stblB hStA hStB opL sL qLA qLB hqOp hqJ c _,
        liftCompLen_dropSamplePtC J E tbl stblA stblB hStA hStB opL sL qLA qLB hqOp hqJ k _]
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => by
      dsimp only [dropSamplePtC, liftCompLen]
      have hfn : (fun g => qLB (.inl g)) = (fun g => qLA (.inl g)) := funext hqOp
      rw [hfn,
        liftCompLen_dropSamplePtC J E tbl stblA stblB hStA hStB opL sL qLA qLB hqOp hqJ c _,
        liftCompLen_dropSamplePtC J E tbl stblA stblB hStA hStB opL sL qLA qLB hqOp hqJ d _]
  | _, _, .sample s e, h => by
      have hfn : (fun g => qLB (.inl g)) = (fun g => qLA (.inl g)) := funext hqOp
      have hA := hStA s h
      rcases s with _ | _ | (_ | _ | _ | _)
      · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]
        simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
      · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]
        simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
      · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]
        simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
      · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]
        simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
      · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]
        simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
      · exact nomatch h
  | _, _, .query g e, _ => by
      dsimp only [dropSamplePtC, liftCompLen]
      have hfn : (fun g' => qLB (.inl g')) = (fun g' => qLA (.inl g')) := funext hqOp
      rw [hfn, hqJ g]
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h
  | _, _, .mapM _ e b, h => by
      dsimp only [dropSamplePtC, liftCompLen]
      have hfn : (fun g => qLB (.inl g)) = (fun g => qLA (.inl g)) := funext hqOp
      have ih := liftCompLen_dropSamplePtC J E tbl stblA stblB hStA hStB opL sL qLA qLB hqOp hqJ b h
      rw [ih, hfn]
  | _, _, .consumeFirstM _ l p mk, h => by
      dsimp only [dropSamplePtC, liftCompLen]
      have hfn : (fun g => qLB (.inl g)) = (fun g => qLA (.inl g)) := funext hqOp
      have ih := liftCompLen_dropSamplePtC J E tbl stblA stblB hStA hStB opL sL qLA qLB hqOp hqJ p h
      rw [ih, hfn]
  | _, _, .foldM _ l z f, h => by
      dsimp only [dropSamplePtC, liftCompLen]
      have hfn : (fun g => qLB (.inl g)) = (fun g => qLA (.inl g)) := funext hqOp
      have ih := liftCompLen_dropSamplePtC J E tbl stblA stblB hStA hStB opL sL qLA qLB hqOp hqJ f h
      rw [ih, hfn]

theorem liftCompLen_inlR {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (Rt : RestQ S T')
    (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ)
    (qL_R : (Iface.addRest (withOpQ I E tbl stbl) Rt).Tag → ℕ)
    (hq : ∀ g, qL_R (.inl g) = qL g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O (withOpQ I E tbl stbl) Γ t),
      TightAdviceCore.tightCompLen opL sL qL_R (Comp.inlR (withOpQ I E tbl stbl) Rt c) =
        TightAdviceCore.tightCompLen opL sL qL c := by
  intro Γ t c
  rw [TightAdviceCore.tightCompLen_inlR]
  have hfn : (fun g => qL_R (.inl g)) = qL := funext hq
  rw [hfn]

end InlAndDrop

/-! ## §5. Transfers through `substExpr`, `substNoQueryComp`, and `substQueryComp` -/

section SubstQuery

/-- Count of variable leaf occurrences in an `Expr`. -/
@[expose] def exprVarCount {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ => 1
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprVarCount a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprVarCount a + exprVarCount b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprVarCount a + exprVarCount b + exprVarCount c

/-- Count of variable leaf occurrences in a `Comp`. -/
@[expose] def compVarCount {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprVarCount e
  | _, _, .bind c k => compVarCount c + compVarCount k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprVarCount b + compVarCount c + compVarCount d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      exprVarCount e + compVarCount b
  | _, _, .consumeFirstM _ l p mk => exprVarCount l + compVarCount p + exprVarCount mk
  | _, _, .foldM _ l z f => exprVarCount l + exprVarCount z + compVarCount f

/-- Count of monadic `Comp` constructors (excluding `Expr` nodes). -/
@[expose] def compCtrlNodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => 1
  | _, _, .bind c k => compCtrlNodes c + compCtrlNodes k + 1
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      compCtrlNodes c + compCtrlNodes d + 1
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compCtrlNodes b + 1

/-- Weighted sum over all `.query g` sites in a `Comp`. -/
@[expose] def compQWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : I.Tag → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ => 0
  | _, _, .query g _ => w g
  | _, _, .bind c k => compQWeight w c + compQWeight w k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      compQWeight w c + compQWeight w d
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQWeight w b

/-- Weighted sum over `.sample s` and `.query g` sites in a `Comp` (for `compCtrlNodes` /
`compVarCount` / `compQWeight` across `compilePureAuxComp`). -/
@[expose] def compSQWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ => 0
  | _, _, .sample s _ => sW s
  | _, _, .query g _ => qW g
  | _, _, .bind c k => compSQWeight sW qW c + compSQWeight sW qW k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      compSQWeight sW qW c + compSQWeight sW qW d
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSQWeight sW qW b

@[simp] theorem exprVarCount_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprVarCount (Expr.renameM ρ e) = exprVarCount e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ρ, .op _ a | _, _, _, ρ, .mulK _ a | _, _, _, ρ, .divK _ a | _, _, _, ρ, .modK _ a
  | _, _, _, ρ, .not a | _, _, _, ρ, .fst a | _, _, _, ρ, .snd a | _, _, _, ρ, .inl a
  | _, _, _, ρ, .inr a | _, _, _, ρ, .some a | _, _, _, ρ, .len a | _, _, _, ρ, .tconst a =>
      exprVarCount_renameM ρ a
  | _, _, _, ρ, .add a b | _, _, _, ρ, .sub a b | _, _, _, ρ, .lt a b | _, _, _, ρ, .eqN a b
  | _, _, _, ρ, .and a b | _, _, _, ρ, .pair a b | _, _, _, ρ, .cons a b | _, _, _, ρ, .take a b
  | _, _, _, ρ, .appendL _ a b | _, _, _, ρ, .tget a b => by
      dsimp only [Expr.renameM, exprVarCount]; rw [exprVarCount_renameM ρ a, exprVarCount_renameM ρ b]
  | _, _, _, ρ, .letE a b | _, _, _, ρ, .findB _ a b | _, _, _, ρ, .anyB _ a b
  | _, _, _, ρ, .mapB _ a b => by
      dsimp only [Expr.renameM, exprVarCount]; rw [exprVarCount_renameM ρ a, exprVarCount_renameM _ b]
  | _, _, _, ρ, .ite a b c | _, _, _, ρ, .tset a b c => by
      dsimp only [Expr.renameM, exprVarCount]
      rw [exprVarCount_renameM ρ a, exprVarCount_renameM ρ b, exprVarCount_renameM ρ c]
  | _, _, _, ρ, .caseOpt a b c => by
      dsimp only [Expr.renameM, exprVarCount]
      rw [exprVarCount_renameM ρ a, exprVarCount_renameM ρ b, exprVarCount_renameM _ c]
  | _, _, _, ρ, .caseSum a b c | _, _, _, ρ, .foldrB _ a b c => by
      dsimp only [Expr.renameM, exprVarCount]
      rw [exprVarCount_renameM ρ a, exprVarCount_renameM _ b, exprVarCount_renameM _ c]

@[simp] theorem compVarCount_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compVarCount (Comp.renameM ρ c) = compVarCount c
  | _, _, _, ρ, .ret e | _, _, _, ρ, .sample _ e | _, _, _, ρ, .query _ e => exprVarCount_renameM ρ e
  | _, _, _, ρ, .bind c k => by
      dsimp only [Comp.renameM, compVarCount]; rw [compVarCount_renameM ρ c, compVarCount_renameM _ k]
  | _, _, _, ρ, .ite b c d => by
      dsimp only [Comp.renameM, compVarCount]
      rw [exprVarCount_renameM, compVarCount_renameM ρ c, compVarCount_renameM ρ d]
  | _, _, _, ρ, .caseOpt b c d => by
      dsimp only [Comp.renameM, compVarCount]
      rw [exprVarCount_renameM, compVarCount_renameM ρ c, compVarCount_renameM _ d]
  | _, _, _, ρ, .caseSum b c d => by
      dsimp only [Comp.renameM, compVarCount]
      rw [exprVarCount_renameM, compVarCount_renameM _ c, compVarCount_renameM _ d]
  | _, _, _, ρ, .iter _ e b | _, _, _, ρ, .findM _ e b | _, _, _, ρ, .anyM _ e b
  | _, _, _, ρ, .mapM _ e b => by
      dsimp only [Comp.renameM, compVarCount]; rw [exprVarCount_renameM, compVarCount_renameM _ b]
  | _, _, _, ρ, .consumeFirstM _ l p mk => by
      dsimp only [Comp.renameM, compVarCount]
      rw [exprVarCount_renameM, exprVarCount_renameM, compVarCount_renameM _ p]
  | _, _, _, ρ, .foldM _ l z f => by
      dsimp only [Comp.renameM, compVarCount]
      rw [exprVarCount_renameM, exprVarCount_renameM, compVarCount_renameM _ f]

@[simp] theorem compCtrlNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compCtrlNodes (Comp.renameM ρ c) = compCtrlNodes c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k => by
      dsimp only [Comp.renameM, compCtrlNodes]
      rw [compCtrlNodes_renameM ρ c, compCtrlNodes_renameM _ k]
  | _, _, _, ρ, .ite _ c d => by
      dsimp only [Comp.renameM, compCtrlNodes]
      rw [compCtrlNodes_renameM ρ c, compCtrlNodes_renameM ρ d]
  | _, _, _, ρ, .caseOpt _ c d => by
      dsimp only [Comp.renameM, compCtrlNodes]
      rw [compCtrlNodes_renameM ρ c, compCtrlNodes_renameM _ d]
  | _, _, _, ρ, .caseSum _ c d => by
      dsimp only [Comp.renameM, compCtrlNodes]
      rw [compCtrlNodes_renameM _ c, compCtrlNodes_renameM _ d]
  | _, _, _, ρ, .iter _ _ b | _, _, _, ρ, .findM _ _ b | _, _, _, ρ, .anyM _ _ b
  | _, _, _, ρ, .mapM _ _ b | _, _, _, ρ, .consumeFirstM _ _ b _ | _, _, _, ρ, .foldM _ _ _ b => by
      dsimp only [Comp.renameM, compCtrlNodes]; rw [compCtrlNodes_renameM _ b]

@[simp] theorem compQWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compQWeight w (Comp.renameM ρ c) = compQWeight w c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k => by
      dsimp only [Comp.renameM, compQWeight]; rw [compQWeight_renameM w ρ c, compQWeight_renameM w _ k]
  | _, _, _, ρ, .ite _ c d => by
      dsimp only [Comp.renameM, compQWeight]; rw [compQWeight_renameM w ρ c, compQWeight_renameM w ρ d]
  | _, _, _, ρ, .caseOpt _ c d => by
      dsimp only [Comp.renameM, compQWeight]; rw [compQWeight_renameM w ρ c, compQWeight_renameM w _ d]
  | _, _, _, ρ, .caseSum _ c d => by
      dsimp only [Comp.renameM, compQWeight]; rw [compQWeight_renameM w _ c, compQWeight_renameM w _ d]
  | _, _, _, ρ, .iter _ _ b | _, _, _, ρ, .findM _ _ b | _, _, _, ρ, .anyM _ _ b
  | _, _, _, ρ, .mapM _ _ b | _, _, _, ρ, .consumeFirstM _ _ b _ | _, _, _, ρ, .foldM _ _ _ b => by
      dsimp only [Comp.renameM, compQWeight]; rw [compQWeight_renameM w _ b]

theorem exprVarCount_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprVarCount (compilePureAuxExpr M e) =
        exprVarCount e + exprOpW (fun o => exprVarCount (M.opMacro o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [compilePureAuxExpr, exprVarCount, exprOpW, callPureMacroAux]
      rw [exprVarCount_renameM, exprVarCount_compilePureAuxExpr M a]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprVarCount_compilePureAuxExpr M a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [compilePureAuxExpr, exprVarCount, exprOpW]
      rw [exprVarCount_compilePureAuxExpr M a, exprVarCount_compilePureAuxExpr M b]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [compilePureAuxExpr, exprVarCount, exprOpW]
      rw [exprVarCount_compilePureAuxExpr M a, exprVarCount_compilePureAuxExpr M b,
        exprVarCount_compilePureAuxExpr M c]; omega

theorem compVarCount_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compVarCount (compilePureAuxComp M c) =
        compVarCount c + compOpW (fun o => exprVarCount (M.opMacro o)) c +
          compSQWeight (fun s => compVarCount (M.sampMacro s))
            (fun g => compVarCount (M.queryMacro g)) c
  | _, _, .ret e => by
      dsimp only [compilePureAuxComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureAuxExpr]; omega
  | _, _, .sample s e => by
      dsimp only [compilePureAuxComp, compVarCount, compOpW, compSQWeight, callMacroAux]
      rw [compVarCount_renameM, exprVarCount_compilePureAuxExpr]
  | _, _, .query g e => by
      dsimp only [compilePureAuxComp, compVarCount, compOpW, compSQWeight, callMacroAux]
      rw [compVarCount_renameM, exprVarCount_compilePureAuxExpr]
  | _, _, .bind c k => by
      dsimp only [compilePureAuxComp, compVarCount, compOpW, compSQWeight]
      rw [compVarCount_compilePureAuxComp M c, compVarCount_compilePureAuxComp M k]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compilePureAuxComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureAuxExpr, compVarCount_compilePureAuxComp M c,
        compVarCount_compilePureAuxComp M d]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compilePureAuxComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureAuxExpr, compVarCount_compilePureAuxComp M b]; omega
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compilePureAuxComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureAuxExpr, compVarCount_compilePureAuxComp M p,
        exprVarCount_compilePureAuxExpr]; omega
  | _, _, .foldM _ l z f => by
      dsimp only [compilePureAuxComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureAuxExpr, exprVarCount_compilePureAuxExpr,
        compVarCount_compilePureAuxComp M f]; omega

theorem compCtrlNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compCtrlNodes (compilePureAuxComp M c) =
        compCtrlNodes c +
          compSQWeight (fun s => compCtrlNodes (M.sampMacro s) + 1)
            (fun g => compCtrlNodes (M.queryMacro g) + 1) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureAuxComp, compCtrlNodes, compSQWeight, callMacroAux]
      rw [compCtrlNodes_renameM]; omega
  | _, _, .query g _ => by
      dsimp only [compilePureAuxComp, compCtrlNodes, compSQWeight, callMacroAux]
      rw [compCtrlNodes_renameM]; omega
  | _, _, .bind c k => by
      dsimp only [compilePureAuxComp, compCtrlNodes, compSQWeight]
      rw [compCtrlNodes_compilePureAuxComp M c, compCtrlNodes_compilePureAuxComp M k]; omega
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [compilePureAuxComp, compCtrlNodes, compSQWeight]
      rw [compCtrlNodes_compilePureAuxComp M c, compCtrlNodes_compilePureAuxComp M d]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureAuxComp, compCtrlNodes, compSQWeight]
      rw [compCtrlNodes_compilePureAuxComp M b]; omega

theorem compQWeight_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (w : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureAuxComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight, callMacroAux]
      rw [compQWeight_renameM]; omega
  | _, _, .query g _ => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight, callMacroAux]
      rw [compQWeight_renameM]; omega
  | _, _, .bind c k => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureAuxComp M w c, compQWeight_compilePureAuxComp M w k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureAuxComp M w c, compQWeight_compilePureAuxComp M w d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureAuxComp M w b]

/-- An environment map for `substExpr` maps every variable to a small pure (`qFree`, `len ≤ 15`,
zero-op, zero-lit) expression. Preserved by all 6 `liftEnv*` combinators. -/
@[expose] def SmallEnvMap {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ) {Γ Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) : Prop :=
  ∀ ⦃u⦄ (v : Var Γ u),
    qFree tbl (envMap v) = true ∧ tightExprLen opL (envMap v) ≤ 15 ∧
      exprOpW opW (envMap v) = 0 ∧ exprLitW (envMap v) = 0

theorem smallEnvMap_envId1 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ) {a : Ty S} :
    SmallEnvMap tbl opL opW (envId1 (O := O) (a := a)) := by
  intro u v
  cases v with
  | zero => exact ⟨rfl, by change 6 ≤ 15; omega, rfl, rfl⟩
  | succ v => nomatch v

theorem smallEnvMap_envFst2 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ) {a b r : Ty S} :
    SmallEnvMap tbl opL opW (envFst2 (O := O) (a := a) (b := b) (r := r)) := by
  intro u v
  cases v with
  | zero => exact ⟨rfl, by change 15 ≤ 15; omega, rfl, rfl⟩
  | succ v =>
    cases v with
    | zero => exact ⟨rfl, by change 6 ≤ 15; omega, rfl, rfl⟩
    | succ v => nomatch v

private theorem smallEnvMap_exprWk1 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl O T'} {opL opW : O.Op → ℕ} {a t : Ty S} {Δ : List (Ty S)} {e : Expr O Δ t}
    (h : qFree tbl e = true ∧ tightExprLen opL e ≤ 15 ∧ exprOpW opW e = 0 ∧ exprLitW e = 0) :
    qFree tbl (exprWk1 (a := a) e) = true ∧ tightExprLen opL (exprWk1 (a := a) e) ≤ 15 ∧
      exprOpW opW (exprWk1 (a := a) e) = 0 ∧ exprLitW (exprWk1 (a := a) e) = 0 := by
  dsimp only [exprWk1]
  rw [qFree_renameM, tightExprLen_renameM, exprOpW_renameM, exprLitW_renameM]
  exact h

theorem smallEnvMap_liftEnv1 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl O T'} {opL opW : O.Op → ℕ} {a : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : SmallEnvMap tbl opL opW envMap) :
    SmallEnvMap tbl opL opW (liftEnv1 (a := a) envMap) := by
  intro u v; cases v with
  | zero => exact ⟨rfl, by change 6 ≤ 15; omega, rfl, rfl⟩
  | succ w => exact smallEnvMap_exprWk1 (h w)

theorem smallEnvMap_liftEnv2 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl O T'} {opL opW : O.Op → ℕ} {a b : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : SmallEnvMap tbl opL opW envMap) :
    SmallEnvMap tbl opL opW (liftEnv2 (a := a) (b := b) envMap) := by
  intro u v; cases v with
  | zero => exact ⟨rfl, by change 6 ≤ 15; omega, rfl, rfl⟩
  | succ v => cases v with
    | zero => exact ⟨rfl, by change 6 ≤ 15; omega, rfl, rfl⟩
    | succ w => exact smallEnvMap_exprWk1 (smallEnvMap_exprWk1 (h w))

theorem smallEnvMap_liftEnvFst {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl O T'} {opL opW : O.Op → ℕ} {a rStTy : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : SmallEnvMap tbl opL opW envMap) :
    SmallEnvMap tbl opL opW (liftEnvFst (a := a) (rStTy := rStTy) envMap) := by
  intro u v; cases v with
  | zero => exact ⟨rfl, by change 15 ≤ 15; omega, rfl, rfl⟩
  | succ w => exact smallEnvMap_exprWk1 (h w)

theorem smallEnvMap_liftEnvFold {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl O T'} {opL opW : O.Op → ℕ} {a b rStTy : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : SmallEnvMap tbl opL opW envMap) :
    SmallEnvMap tbl opL opW (liftEnvFold (a := a) (b := b) (rStTy := rStTy) envMap) := by
  intro u v; cases v with
  | zero => exact ⟨rfl, by change 6 ≤ 15; omega, rfl, rfl⟩
  | succ v => cases v with
    | zero => exact ⟨rfl, by change 15 ≤ 15; omega, rfl, rfl⟩
    | succ w => exact smallEnvMap_exprWk1 (smallEnvMap_exprWk1 (h w))

theorem smallEnvMap_liftEnvPred2 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl O T'} {opL opW : O.Op → ℕ} {a x : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : SmallEnvMap tbl opL opW envMap) :
    SmallEnvMap tbl opL opW (liftEnvPred2 (a := a) (x := x) envMap) := by
  intro u v; cases v with
  | zero => exact ⟨rfl, by change 6 ≤ 15; omega, rfl, rfl⟩
  | succ w => exact smallEnvMap_exprWk1 (smallEnvMap_exprWk1 (h w))

theorem smallEnvMap_liftEnvMk3 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl O T'} {opL opW : O.Op → ℕ} {a y x : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : SmallEnvMap tbl opL opW envMap) :
    SmallEnvMap tbl opL opW (liftEnvMk3 (a := a) (y := y) (x := x) envMap) := by
  intro u v; cases v with
  | zero => exact ⟨rfl, by change 6 ≤ 15; omega, rfl, rfl⟩
  | succ w => exact smallEnvMap_exprWk1 (smallEnvMap_exprWk1 (smallEnvMap_exprWk1 (h w)))

theorem qFree_substExpr {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {opL opW : O.Op → ℕ} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (e : Expr O Γ t) →
      qFree tbl (substExpr envMap e) = qFree tbl e
  | _, _, _, _, h, .var v => (h v).1
  | _, _, _, _, _, .unit | _, _, _, _, _, .bool _ | _, _, _, _, _, .nat _
  | _, _, _, _, _, .none | _, _, _, _, _, .nil => rfl
  | _, _, _, _, h, .op _ a => by dsimp only [substExpr, qFree]; rw [qFree_substExpr tbl h a]
  | _, _, _, _, h, .mulK _ a | _, _, _, _, h, .divK _ a | _, _, _, _, h, .modK _ a
  | _, _, _, _, h, .not a | _, _, _, _, h, .fst a | _, _, _, _, h, .snd a | _, _, _, _, h, .inl a
  | _, _, _, _, h, .inr a | _, _, _, _, h, .some a | _, _, _, _, h, .len a
  | _, _, _, _, h, .tconst a => qFree_substExpr tbl h a
  | _, _, _, _, h, .add a b | _, _, _, _, h, .sub a b | _, _, _, _, h, .lt a b
  | _, _, _, _, h, .eqN a b | _, _, _, _, h, .and a b | _, _, _, _, h, .pair a b
  | _, _, _, _, h, .cons a b | _, _, _, _, h, .take a b | _, _, _, _, h, .appendL _ a b
  | _, _, _, _, h, .tget a b => by
      dsimp only [substExpr, qFree]; rw [qFree_substExpr tbl h a, qFree_substExpr tbl h b]
  | _, _, _, _, h, .letE a b | _, _, _, _, h, .findB _ a b | _, _, _, _, h, .anyB _ a b
  | _, _, _, _, h, .mapB _ a b => by
      dsimp only [substExpr, qFree]
      rw [qFree_substExpr tbl h a, qFree_substExpr tbl (smallEnvMap_liftEnv1 h) b]
  | _, _, _, _, h, .ite a b c | _, _, _, _, h, .tset a b c => by
      dsimp only [substExpr, qFree]
      rw [qFree_substExpr tbl h a, qFree_substExpr tbl h b, qFree_substExpr tbl h c]
  | _, _, _, _, h, .caseOpt a b c => by
      dsimp only [substExpr, qFree]
      rw [qFree_substExpr tbl h a, qFree_substExpr tbl h b,
        qFree_substExpr tbl (smallEnvMap_liftEnv1 h) c]
  | _, _, _, _, h, .caseSum a b c => by
      dsimp only [substExpr, qFree]
      rw [qFree_substExpr tbl h a, qFree_substExpr tbl (smallEnvMap_liftEnv1 h) b,
        qFree_substExpr tbl (smallEnvMap_liftEnv1 h) c]
  | _, _, _, _, h, .foldrB _ a b c => by
      dsimp only [substExpr, qFree]
      rw [qFree_substExpr tbl h a, qFree_substExpr tbl h b,
        qFree_substExpr tbl (smallEnvMap_liftEnv2 h) c]

theorem tightExprLen_substExpr_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (e : Expr O Γ t) →
      tightExprLen opL (substExpr envMap e) ≤ tightExprLen opL e + 9 * exprVarCount e
  | _, _, _, _, h, .var v => by
      have := (h v).2.1; dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | _, _, _, _, _, .unit | _, _, _, _, _, .bool _ | _, _, _, _, _, .nat _
  | _, _, _, _, _, .none | _, _, _, _, _, .nil => le_rfl
  | _, _, _, _, h, .op _ a | _, _, _, _, h, .mulK _ a | _, _, _, _, h, .divK _ a
  | _, _, _, _, h, .modK _ a | _, _, _, _, h, .not a | _, _, _, _, h, .fst a
  | _, _, _, _, h, .snd a | _, _, _, _, h, .inl a | _, _, _, _, h, .inr a
  | _, _, _, _, h, .some a | _, _, _, _, h, .len a | _, _, _, _, h, .tconst a => by
      have := tightExprLen_substExpr_le tbl opL opW h a
      dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | _, _, _, _, h, .add a b | _, _, _, _, h, .sub a b | _, _, _, _, h, .lt a b
  | _, _, _, _, h, .eqN a b | _, _, _, _, h, .and a b | _, _, _, _, h, .pair a b
  | _, _, _, _, h, .cons a b | _, _, _, _, h, .take a b | _, _, _, _, h, .appendL _ a b
  | _, _, _, _, h, .tget a b => by
      have := tightExprLen_substExpr_le tbl opL opW h a
      have := tightExprLen_substExpr_le tbl opL opW h b
      dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | _, _, _, _, h, .letE a b | _, _, _, _, h, .findB _ a b | _, _, _, _, h, .anyB _ a b
  | _, _, _, _, h, .mapB _ a b => by
      have := tightExprLen_substExpr_le tbl opL opW h a
      have := tightExprLen_substExpr_le tbl opL opW (smallEnvMap_liftEnv1 h) b
      dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | _, _, _, _, h, .ite a b c | _, _, _, _, h, .tset a b c => by
      have := tightExprLen_substExpr_le tbl opL opW h a
      have := tightExprLen_substExpr_le tbl opL opW h b
      have := tightExprLen_substExpr_le tbl opL opW h c
      dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | _, _, _, _, h, .caseOpt a b c => by
      have := tightExprLen_substExpr_le tbl opL opW h a
      have := tightExprLen_substExpr_le tbl opL opW h b
      have := tightExprLen_substExpr_le tbl opL opW (smallEnvMap_liftEnv1 h) c
      dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | _, _, _, _, h, .caseSum a b c => by
      have := tightExprLen_substExpr_le tbl opL opW h a
      have := tightExprLen_substExpr_le tbl opL opW (smallEnvMap_liftEnv1 h) b
      have := tightExprLen_substExpr_le tbl opL opW (smallEnvMap_liftEnv1 h) c
      dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | _, _, _, _, h, .foldrB _ a b c => by
      have := tightExprLen_substExpr_le tbl opL opW h a
      have := tightExprLen_substExpr_le tbl opL opW h b
      have := tightExprLen_substExpr_le tbl opL opW (smallEnvMap_liftEnv2 h) c
      dsimp only [substExpr, tightExprLen, exprVarCount]; omega

theorem liftExprLen_substExpr_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : SmallEnvMap tbl opL opW envMap) (e : Expr O Γ t) :
    liftExprLen tbl opL qL_op (substExpr envMap e) ≤
      liftExprLen tbl opL qL_op e + 9 * exprVarCount e := by
  induction e generalizing Δ with
  | var v =>
    dsimp only [substExpr]
    rw [liftExprLen_of_qFree _ _ _ _ (h v).1, liftExprLen_of_qFree _ _ _ _ rfl]
    have := (h v).2.1; dsimp only [tightExprLen, exprVarCount]; omega
  | unit | bool _ | nat _ | none | nil => exact Nat.le_add_right _ _
  | op o a iha =>
    cases hq : qFree tbl (.op o a) with
    | true =>
      have hq' : qFree tbl (substExpr envMap (.op o a)) = true := (qFree_substExpr tbl h _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_substExpr_le tbl opL opW h (.op o a)
    | false =>
      have hq' : qFree tbl (substExpr envMap (.op o a)) = false := (qFree_substExpr tbl h _).trans hq
      have := iha h
      dsimp only [substExpr] at hq' ⊢; dsimp only [liftExprLen, exprVarCount]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (substExpr envMap _) = true := (qFree_substExpr tbl h _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_substExpr_le tbl opL opW h _
    | false =>
      have hq' : qFree tbl (substExpr envMap _) = false := (qFree_substExpr tbl h _).trans hq
      have := iha h
      dsimp only [substExpr] at hq' ⊢; dsimp only [liftExprLen, exprVarCount]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (substExpr envMap _) = true := (qFree_substExpr tbl h _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_substExpr_le tbl opL opW h _
    | false =>
      have hq' : qFree tbl (substExpr envMap _) = false := (qFree_substExpr tbl h _).trans hq
      have := iha h; have := ihb h
      dsimp only [substExpr] at hq' ⊢; dsimp only [liftExprLen, exprVarCount]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega
  | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (substExpr envMap _) = true := (qFree_substExpr tbl h _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_substExpr_le tbl opL opW h _
    | false =>
      have hq' : qFree tbl (substExpr envMap _) = false := (qFree_substExpr tbl h _).trans hq
      have := iha h; have := ihb (smallEnvMap_liftEnv1 h)
      dsimp only [substExpr] at hq' ⊢; dsimp only [liftExprLen, exprVarCount]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega
  | ite a b c iha ihb ihc | tset a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (substExpr envMap _) = true := (qFree_substExpr tbl h _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_substExpr_le tbl opL opW h _
    | false =>
      have hq' : qFree tbl (substExpr envMap _) = false := (qFree_substExpr tbl h _).trans hq
      have := iha h; have := ihb h; have := ihc h
      dsimp only [substExpr] at hq' ⊢; dsimp only [liftExprLen, exprVarCount]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega
  | caseOpt a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (substExpr envMap _) = true := (qFree_substExpr tbl h _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_substExpr_le tbl opL opW h _
    | false =>
      have hq' : qFree tbl (substExpr envMap _) = false := (qFree_substExpr tbl h _).trans hq
      have := iha h; have := ihb h; have := ihc (smallEnvMap_liftEnv1 h)
      dsimp only [substExpr] at hq' ⊢; dsimp only [liftExprLen, exprVarCount]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega
  | caseSum a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (substExpr envMap _) = true := (qFree_substExpr tbl h _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_substExpr_le tbl opL opW h _
    | false =>
      have hq' : qFree tbl (substExpr envMap _) = false := (qFree_substExpr tbl h _).trans hq
      have := iha h; have := ihb (smallEnvMap_liftEnv1 h); have := ihc (smallEnvMap_liftEnv1 h)
      dsimp only [substExpr] at hq' ⊢; dsimp only [liftExprLen, exprVarCount]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega
  | foldrB _ a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      have hq' : qFree tbl (substExpr envMap _) = true := (qFree_substExpr tbl h _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_substExpr_le tbl opL opW h _
    | false =>
      have hq' : qFree tbl (substExpr envMap _) = false := (qFree_substExpr tbl h _).trans hq
      have := iha h; have := ihb h; have := ihc (smallEnvMap_liftEnv2 h)
      dsimp only [substExpr] at hq' ⊢; dsimp only [liftExprLen, exprVarCount]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]; omega

theorem exprOpW_substExpr_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (e : Expr O Γ t) →
      exprOpW opW (substExpr envMap e) = exprOpW opW e
  | _, _, _, _, h, .var v => (h v).2.2.1
  | _, _, _, _, _, .unit | _, _, _, _, _, .bool _ | _, _, _, _, _, .nat _
  | _, _, _, _, _, .none | _, _, _, _, _, .nil => rfl
  | _, _, _, _, h, .op _ a => by dsimp only [substExpr, exprOpW]; rw [exprOpW_substExpr_eq tbl opL opW h a]
  | _, _, _, _, h, .mulK _ a | _, _, _, _, h, .divK _ a | _, _, _, _, h, .modK _ a
  | _, _, _, _, h, .not a | _, _, _, _, h, .fst a | _, _, _, _, h, .snd a | _, _, _, _, h, .inl a
  | _, _, _, _, h, .inr a | _, _, _, _, h, .some a | _, _, _, _, h, .len a
  | _, _, _, _, h, .tconst a => exprOpW_substExpr_eq tbl opL opW h a
  | _, _, _, _, h, .add a b | _, _, _, _, h, .sub a b | _, _, _, _, h, .lt a b
  | _, _, _, _, h, .eqN a b | _, _, _, _, h, .and a b | _, _, _, _, h, .pair a b
  | _, _, _, _, h, .cons a b | _, _, _, _, h, .take a b | _, _, _, _, h, .appendL _ a b
  | _, _, _, _, h, .tget a b => by
      dsimp only [substExpr, exprOpW]
      rw [exprOpW_substExpr_eq tbl opL opW h a, exprOpW_substExpr_eq tbl opL opW h b]
  | _, _, _, _, h, .letE a b | _, _, _, _, h, .findB _ a b | _, _, _, _, h, .anyB _ a b
  | _, _, _, _, h, .mapB _ a b => by
      dsimp only [substExpr, exprOpW]
      rw [exprOpW_substExpr_eq tbl opL opW h a,
        exprOpW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 h) b]
  | _, _, _, _, h, .ite a b c | _, _, _, _, h, .tset a b c => by
      dsimp only [substExpr, exprOpW]
      rw [exprOpW_substExpr_eq tbl opL opW h a, exprOpW_substExpr_eq tbl opL opW h b,
        exprOpW_substExpr_eq tbl opL opW h c]
  | _, _, _, _, h, .caseOpt a b c => by
      dsimp only [substExpr, exprOpW]
      rw [exprOpW_substExpr_eq tbl opL opW h a, exprOpW_substExpr_eq tbl opL opW h b,
        exprOpW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 h) c]
  | _, _, _, _, h, .caseSum a b c => by
      dsimp only [substExpr, exprOpW]
      rw [exprOpW_substExpr_eq tbl opL opW h a,
        exprOpW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 h) b,
        exprOpW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 h) c]
  | _, _, _, _, h, .foldrB _ a b c => by
      dsimp only [substExpr, exprOpW]
      rw [exprOpW_substExpr_eq tbl opL opW h a, exprOpW_substExpr_eq tbl opL opW h b,
        exprOpW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv2 h) c]

theorem exprLitW_substExpr_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (e : Expr O Γ t) →
      exprLitW (substExpr envMap e) = exprLitW e
  | _, _, _, _, h, .var v => (h v).2.2.2
  | _, _, _, _, _, .unit | _, _, _, _, _, .bool _ | _, _, _, _, _, .nat _
  | _, _, _, _, _, .none | _, _, _, _, _, .nil => rfl
  | _, _, _, _, h, .mulK _ a | _, _, _, _, h, .divK _ a | _, _, _, _, h, .modK _ a => by
      dsimp only [substExpr, exprLitW]; rw [exprLitW_substExpr_eq tbl opL opW h a]
  | _, _, _, _, h, .op _ a | _, _, _, _, h, .not a | _, _, _, _, h, .fst a
  | _, _, _, _, h, .snd a | _, _, _, _, h, .inl a | _, _, _, _, h, .inr a | _, _, _, _, h, .some a
  | _, _, _, _, h, .len a | _, _, _, _, h, .tconst a => exprLitW_substExpr_eq tbl opL opW h a
  | _, _, _, _, h, .add a b | _, _, _, _, h, .sub a b | _, _, _, _, h, .lt a b
  | _, _, _, _, h, .eqN a b | _, _, _, _, h, .and a b | _, _, _, _, h, .pair a b
  | _, _, _, _, h, .cons a b | _, _, _, _, h, .take a b | _, _, _, _, h, .appendL _ a b
  | _, _, _, _, h, .tget a b => by
      dsimp only [substExpr, exprLitW]
      rw [exprLitW_substExpr_eq tbl opL opW h a, exprLitW_substExpr_eq tbl opL opW h b]
  | _, _, _, _, h, .letE a b | _, _, _, _, h, .findB _ a b | _, _, _, _, h, .anyB _ a b
  | _, _, _, _, h, .mapB _ a b => by
      dsimp only [substExpr, exprLitW]
      rw [exprLitW_substExpr_eq tbl opL opW h a,
        exprLitW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 h) b]
  | _, _, _, _, h, .ite a b c | _, _, _, _, h, .tset a b c => by
      dsimp only [substExpr, exprLitW]
      rw [exprLitW_substExpr_eq tbl opL opW h a, exprLitW_substExpr_eq tbl opL opW h b,
        exprLitW_substExpr_eq tbl opL opW h c]
  | _, _, _, _, h, .caseOpt a b c => by
      dsimp only [substExpr, exprLitW]
      rw [exprLitW_substExpr_eq tbl opL opW h a, exprLitW_substExpr_eq tbl opL opW h b,
        exprLitW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 h) c]
  | _, _, _, _, h, .caseSum a b c => by
      dsimp only [substExpr, exprLitW]
      rw [exprLitW_substExpr_eq tbl opL opW h a,
        exprLitW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 h) b,
        exprLitW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 h) c]
  | _, _, _, _, h, .foldrB _ a b c => by
      dsimp only [substExpr, exprLitW]
      rw [exprLitW_substExpr_eq tbl opL opW h a, exprLitW_substExpr_eq tbl opL opW h b,
        exprLitW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv2 h) c]

private theorem liftExprLen_pair_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (a : Expr O Γ t₁) (b : Expr O Γ t₂) :
    liftExprLen tbl opL qL_op (.pair a b) ≤
      liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 42 :=
  liftExprLen_binary_le tbl opL qL_op a b (.pair a b) 18 42 (by omega) rfl (fun _ _ => rfl)
    (fun h => by dsimp only [liftExprLen]; simp [h])

theorem liftCompLen_substNoQueryComp_le {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (E₁ : TEmbed T₁ T') (E₂ : TEmbed T₂ T') (tbl : OpQTbl O T')
    (stbl₁ : SampQTbl I₁ T') (stbl₂ : SampQTbl I₂ T')
    (hSt1 : ∀ s, (stbl₁ s).isSome = false)
    (opL opW : O.Op → ℕ) (sL : ℕ)
    (qL₁ : (withOpQ I₁ E₁ tbl stbl₁).Tag → ℕ) (qL₂ : (withOpQ I₂ E₂ tbl stbl₂).Tag → ℕ)
    (hqOp : ∀ o, qL₂ (.inl o) = qL₁ (.inl o))
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (mapSamp s e) ≤
        liftExprLen tbl opL (fun g => qL₂ (.inl g)) e + sL + if qFree tbl e then 0 else 12) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (c : Comp O I₁ Γ t) →
      (h0 : c.queries (fun _ => 1) (fun _ => 0) = 0) →
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (substNoQueryComp mapSamp envMap c h0) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c + 9 * compVarCount c + 12 * compCtrlNodes c := by
  intro Γ Δ t envMap hEnv c h0
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
    rw [hfn]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e; omega
  | bind c k ihc ihk =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have h1 := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have h2 := ihk (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega)
    omega
  | ite b c d ihc ihd =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
    rw [hfn, qFree_substExpr tbl hEnv b]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihd hEnv (by simp [Comp.queries] at h0; omega); omega
  | caseOpt b c d ihc ihd =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
    rw [hfn, qFree_substExpr tbl hEnv b]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | caseSum b c d ihc ihd =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
    rw [hfn, qFree_substExpr tbl hEnv b]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | sample s e =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
    have hms := hMapSamp s (substExpr envMap e)
    rw [hfn, qFree_substExpr tbl hEnv e] at hms
    simp only [hSt1 s, Bool.false_eq_true, ↓reduceDIte]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e; omega
  | query _ _ => exfalso; simp [Comp.queries] at h0
  | iter n e body ih =>
    cases n with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv e]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
      rw [liftExprLen_of_qFree tbl opL (fun g => qL₁ (.inl g)) (.var .zero) rfl]
      dsimp only [tightExprLen]; omega
    | succ n =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv e]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | foldM K l z f ih =>
    cases K with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv l, qFree_substExpr tbl hEnv z]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
      rw [liftExprLen_of_qFree tbl opL (fun g => qL₁ (.inl g)) (.var (.succ .zero)) rfl]
      dsimp only [tightExprLen]; omega
    | succ K =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv l, qFree_substExpr tbl hEnv z]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
      have := ih (smallEnvMap_liftEnv2 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | findM K l p ih =>
    cases K with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv l]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      rw [liftExprLen_of_qFree tbl opL (fun g => qL₁ (.inl g)) (.bool false) rfl]
      dsimp only [tightExprLen]; omega
    | succ K =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv l]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | anyM K l p ih =>
    cases K with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv l]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      rw [liftExprLen_of_qFree tbl opL (fun g => qL₁ (.inl g)) (.bool false) rfl]
      dsimp only [tightExprLen]; omega
    | succ K =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv l]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | mapM K l f ih =>
    cases K with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      rw [liftExprLen_of_qFree tbl opL (fun g => qL₂ (.inl g)) .nil rfl]
      dsimp only [tightExprLen]; omega
    | succ K =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv l]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | consumeFirstM K l p mk ih =>
    cases K with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      rw [liftExprLen_of_qFree tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil) rfl]
      dsimp only [tightExprLen]; split_ifs <;> omega
    | succ K =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
      rw [hfn, qFree_substExpr tbl hEnv l, qFree_substExpr tbl (smallEnvMap_liftEnv1 hEnv) mk]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) (smallEnvMap_liftEnv1 hEnv) mk
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega

theorem liftCompLen_substQueryComp_le {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    {rStTy : Ty S}
    (E₁ : TEmbed T₁ T') (E₂ : TEmbed T₂ T') (tbl : OpQTbl O T')
    (stbl₁ : SampQTbl I₁ T') (stbl₂ : SampQTbl I₂ T')
    (hSt1 : ∀ s, (stbl₁ s).isSome = false)
    (opL opW : O.Op → ℕ) (sL : ℕ)
    (qL₁ : (withOpQ I₁ E₁ tbl stbl₁).Tag → ℕ) (qL₂ : (withOpQ I₂ E₂ tbl stbl₂).Tag → ℕ)
    (hqOp : ∀ o, qL₂ (.inl o) = qL₁ (.inl o))
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (mapSamp s e) ≤
        liftExprLen tbl opL (fun g => qL₂ (.inl g)) e + sL + if qFree tbl e then 0 else 12)
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hqImpl : ∀ g, liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (qImpl g) ≤ qL₁ (.inr (.inr g)))
    (rCap : ℕ) (hr15 : 15 ≤ rCap) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
      {rExpr : Expr O Δ rStTy},
      SmallEnvMap tbl opL opW envMap →
      liftExprLen tbl opL (fun g => qL₂ (.inl g)) rExpr ≤ rCap →
      (c : Comp O I₁ Γ t) →
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂
        (substQueryComp mapSamp qImpl envMap rExpr c) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c + 9 * compVarCount c +
          (900 + rCap) * compCtrlNodes c := by
  intro Γ Δ t envMap rExpr hEnv hrL c
  have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    rw [hfn] at hp hrL ⊢
    omega
  | bind c k ihc ihk =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have h1 := ihc hEnv hrL
    have h2 := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have : (900 + rCap) * (compCtrlNodes c + compCtrlNodes k + 1) =
        (900 + rCap) * compCtrlNodes c + (900 + rCap) * compCtrlNodes k + (900 + rCap) := by ring
    omega
  | ite b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc hEnv hrL
    have h2 := ihd hEnv hrL
    have : (900 + rCap) * (compCtrlNodes c + compCtrlNodes d + 1) =
        (900 + rCap) * compCtrlNodes c + (900 + rCap) * compCtrlNodes d + (900 + rCap) := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]
    omega
  | caseOpt b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc hEnv hrL
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have : (900 + rCap) * (compCtrlNodes c + compCtrlNodes d + 1) =
        (900 + rCap) * compCtrlNodes c + (900 + rCap) * compCtrlNodes d + (900 + rCap) := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]
    omega
  | caseSum b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have : (900 + rCap) * (compCtrlNodes c + compCtrlNodes d + 1) =
        (900 + rCap) * compCtrlNodes c + (900 + rCap) * compCtrlNodes d + (900 + rCap) := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]
    omega
  | sample s e =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have hms := hMapSamp s (substExpr envMap e)
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := I₁.smp.sTy s) rExpr) ≤ rCap := by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
    have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := I₁.smp.sTy s) rExpr)
    have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (I₁.smp.sTy s :: Δ) _) = 6 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    simp only [hSt1 s, Bool.false_eq_true, ↓reduceDIte, hfn, qFree_substExpr tbl hEnv e] at *
    omega
  | query g e =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes, callBinaryComp]
    rw [liftCompLen_renameM]
    have hp := liftExprLen_pair_le tbl opL (fun g' => qL₂ (.inl g')) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g' => qL₁ (.inl g')) hEnv e
    have hq := hqImpl g
    have h1 : liftExprLen tbl opL (fun g' => qL₂ (.inl g')) (.snd (.var .zero) : Expr O (.prod (I₁.dom g) rStTy :: Δ) _) = 15 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    have h2 : liftExprLen tbl opL (fun g' => qL₂ (.inl g')) (.fst (.var (.succ .zero)) : Expr O (rStTy :: .prod (I₁.dom g) rStTy :: Δ) _) = 15 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    rw [hfn] at hp hrL h1 h2 ⊢
    omega
  | iter n e body ih =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have h1 := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have : (900 + rCap) * (compCtrlNodes body + 1) =
        (900 + rCap) * compCtrlNodes body + (900 + rCap) := by ring
    rw [hfn] at hp hrL ⊢
    split_ifs <;> omega
  | foldM K l z f ih =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
    have hz := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
    have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap z) rExpr
    have h1 := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero)))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have : (900 + rCap) * (compCtrlNodes f + 1) =
        (900 + rCap) * compCtrlNodes f + (900 + rCap) := by ring
    rw [hfn] at hp hrL ⊢
    split_ifs <;> omega
  | @findM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
      have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) = 4 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have : (900 + rCap) * (compCtrlNodes p + 1) =
          (900 + rCap) * compCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.findM (K + 1) l p) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := .opt tElem) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := .opt tElem) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (.opt tElem :: Δ) (.opt tElem)) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have : (900 + rCap) * (compCtrlNodes p + 1) =
            (900 + rCap) * compCtrlNodes p + (900 + rCap) := by ring
        have : 12 * compCtrlNodes p ≤ (900 + rCap) * compCtrlNodes p :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
        let accTy := Ty.prod (.opt tElem) rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) = 4 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) (.opt tElem)) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) (.opt tElem)) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var (.succ (.succ .zero)) : Expr O (tElem :: tElem :: accTy :: Δ) accTy) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g))
            (.pair (.ite (.fst (.var .zero)) (.some (.var (.succ .zero))) .none) (.snd (.var .zero)) :
              Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) = 80 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have : (900 + rCap) * (compCtrlNodes p + 1) =
            (900 + rCap) * compCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL hn
        rw [hq0, hc1, hc2, hc3, hfn]
        split_ifs <;> omega
  | @anyM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
      have hb : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) = 4 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have : (900 + rCap) * (compCtrlNodes p + 1) =
          (900 + rCap) * compCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.anyM (K + 1) l p) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := .bool) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := .bool) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (.bool :: Δ) .bool) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have : (900 + rCap) * (compCtrlNodes p + 1) =
            (900 + rCap) * compCtrlNodes p + (900 + rCap) := by ring
        have : 12 * compCtrlNodes p ≤ (900 + rCap) * compCtrlNodes p :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
        let accTy := Ty.prod .bool rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hb : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) = 4 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) .bool) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) .bool) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var (.succ .zero) : Expr O (tElem :: accTy :: Δ) accTy) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have : (900 + rCap) * (compCtrlNodes p + 1) =
            (900 + rCap) * compCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL hb
        rw [hq0, hc1, hc2, hfn]
        split_ifs <;> omega
  | @mapM Γ' tElem uElem K l f ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
      have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) = 11 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have : (900 + rCap) * (compCtrlNodes f + 1) =
          (900 + rCap) * compCtrlNodes f + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.mapM (K + 1) l f) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := uElem.list) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := uElem.list) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (uElem.list :: Δ) uElem.list) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have : (900 + rCap) * (compCtrlNodes f + 1) =
            (900 + rCap) * compCtrlNodes f + (900 + rCap) := by ring
        have : 12 * compCtrlNodes f ≤ (900 + rCap) * compCtrlNodes f :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
        let accTy := Ty.prod uElem.list rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) = 11 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hn2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O (accTy :: Δ) uElem.list) = 11 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g))
            (.pair (.cons (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)) :
              Expr O (.prod uElem rStTy :: tElem :: accTy :: Δ) accTy) = 91 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var .zero) : Expr O (accTy :: Δ) uElem.list) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.cons (.var .zero) (.var (.succ .zero)) : Expr O (uElem :: uElem.list :: accTy :: Δ) uElem.list) = 40 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc4 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.var .zero) (.snd (.var (.succ .zero))) : Expr O (uElem.list :: accTy :: Δ) accTy) = 39 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hqf2 : (qFree tbl (.fst (.var .zero) : Expr O (accTy :: Δ) uElem.list) && qFree tbl (.nil : Expr O (accTy :: Δ) uElem.list)) = true := rfl
        have : (900 + rCap) * (compCtrlNodes f + 1) =
            (900 + rCap) * compCtrlNodes f + (900 + rCap) := by ring
        rw [hfn] at hp hrL hn
        rw [hc1, hc2, hc3, hc4, hn2, hqf2, hfn]
        split_ifs <;> omega
  | @consumeFirstM Γ' tElem K l p mk ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) rExpr
      have h0 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) = 33 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have : (900 + rCap) * (compCtrlNodes p + 1) =
          (900 + rCap) * compCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.consumeFirstM (K + 1) l p mk) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := .prod .bool tElem.list) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := .prod .bool tElem.list) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (.prod .bool tElem.list :: Δ) (.prod .bool tElem.list)) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have : (900 + rCap) * (compCtrlNodes p + 1) =
            (900 + rCap) * compCtrlNodes p + (900 + rCap) := by ring
        have : 12 * compCtrlNodes p ≤ (900 + rCap) * compCtrlNodes p :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        let innerTy := Ty.prod .bool tElem.list
        let accTy := Ty.prod innerTy rStTy
        have hmk := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g))
          (smallEnvMap_liftEnvMk3 (y := .prod .bool rStTy) (x := accTy) hEnv) mk
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ innerTy) rExpr
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have h0 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ innerTy) = 33 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.fst (.var (.succ .zero))) : Expr O (tElem :: accTy :: Δ) .bool) = true := rfl
        have hq1 : qFree tbl (.fst (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool) = true := rfl
        have hqf2 : (qFree tbl (.snd (.fst (.var .zero)) : Expr O (accTy :: Δ) tElem.list) && qFree tbl (.nil : Expr O (accTy :: Δ) tElem.list)) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.fst (.var (.succ .zero))) : Expr O (tElem :: accTy :: Δ) .bool) = 24 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.pair (.bool true) (.cons (.var .zero) (.snd (.fst (.var (.succ .zero)))))) (.snd (.var (.succ .zero))) : Expr O (tElem :: accTy :: Δ) accTy) = 113 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc4 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.pair (.bool false) (.cons (.var (.succ .zero)) (.snd (.fst (.var (.succ (.succ .zero))))))) (.snd (.var .zero)) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) = 113 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc5 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.snd (.fst (.var .zero)) : Expr O (accTy :: Δ) tElem.list) = 24 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc6 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O (accTy :: Δ) tElem.list) = 11 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc7 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.cons (.var .zero) (.var (.succ .zero)) : Expr O (tElem :: tElem.list :: accTy :: Δ) tElem.list) = 40 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc8 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero)) (.snd (.var (.succ .zero))) : Expr O (tElem.list :: accTy :: Δ) accTy) = 81 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hmkP : liftExprLen tbl opL (fun g => qL₂ (.inl g))
            (.pair (.pair (.bool true) (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
              (.snd (.fst (.var (.succ (.succ .zero))))))) (.snd (.var .zero)) :
              Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) ≤
            liftExprLen tbl opL (fun g => qL₂ (.inl g)) (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk) + 185 := by
          have ha := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g))
            (.pair (.bool true) (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
              (.snd (.fst (.var (.succ (.succ .zero)))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) innerTy)
            (.snd (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy)
          have hb := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.bool true : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool)
            (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk) (.snd (.fst (.var (.succ (.succ .zero))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list)
          have hc := liftExprLen_binary_le tbl opL (fun g => qL₂ (.inl g))
            (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk) (.snd (.fst (.var (.succ (.succ .zero)))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list)
            (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk) (.snd (.fst (.var (.succ (.succ .zero))))))
            28 52 (by omega) rfl (fun _ _ => rfl) (fun h => by dsimp only [liftExprLen]; simp [h])
          have hd1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.bool true : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool) = 4 := by
            rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
          have hd2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.snd (.fst (.var (.succ (.succ .zero)))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list) = 24 := by
            rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
          have hd3 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.snd (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy) = 15 := by
            rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
          omega
        have : (900 + rCap) * (compCtrlNodes p + 1) =
            (900 + rCap) * compCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL h0 hmkP
        rw [hq0, hq1, hqf2, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hfn]
        split_ifs <;> omega

theorem compOpW_substNoQueryComp_le {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      compOpW opW (mapSamp s e) ≤ exprOpW opW e) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (c : Comp O I₁ Γ t) →
      (h0 : c.queries (fun _ => 1) (fun _ => 0) = 0) →
      compOpW opW (substNoQueryComp mapSamp envMap c h0) ≤ compOpW opW c := by
  intro Γ Δ t envMap hEnv c h0
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substNoQueryComp, compOpW]; rw [exprOpW_substExpr_eq tbl opL opW hEnv e]
  | bind _ _ ihc ihk =>
    dsimp only [substNoQueryComp, compOpW]
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihk (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | ite b _ _ ihc ihd =>
    dsimp only [substNoQueryComp, compOpW]; rw [exprOpW_substExpr_eq tbl opL opW hEnv b]
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihd hEnv (by simp [Comp.queries] at h0; omega); omega
  | caseOpt b _ _ ihc ihd =>
    dsimp only [substNoQueryComp, compOpW]; rw [exprOpW_substExpr_eq tbl opL opW hEnv b]
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | caseSum b _ _ ihc ihd =>
    dsimp only [substNoQueryComp, compOpW]; rw [exprOpW_substExpr_eq tbl opL opW hEnv b]
    have := ihc (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | sample s e =>
    dsimp only [substNoQueryComp, compOpW]
    exact (hMapSamp s (substExpr envMap e)).trans (le_of_eq (exprOpW_substExpr_eq tbl opL opW hEnv e))
  | query _ _ => exfalso; simp [Comp.queries] at h0
  | iter n e _ ih =>
    cases n <;> dsimp only [substNoQueryComp, compOpW, exprOpW] <;>
      rw [exprOpW_substExpr_eq tbl opL opW hEnv e]
    · omega
    · have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | foldM K l z _ ih =>
    cases K <;> dsimp only [substNoQueryComp, compOpW, exprOpW] <;>
      rw [exprOpW_substExpr_eq tbl opL opW hEnv l, exprOpW_substExpr_eq tbl opL opW hEnv z]
    · omega
    · have := ih (smallEnvMap_liftEnv2 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | findM K l _ ih | anyM K l _ ih =>
    cases K <;> dsimp only [substNoQueryComp, compOpW, exprOpW] <;>
      rw [exprOpW_substExpr_eq tbl opL opW hEnv l]
    · omega
    · have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | mapM K l _ ih =>
    cases K <;> dsimp only [substNoQueryComp, compOpW, exprOpW]
    · omega
    · rw [exprOpW_substExpr_eq tbl opL opW hEnv l]
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | consumeFirstM K l _ mk ih =>
    cases K <;> dsimp only [substNoQueryComp, compOpW, exprOpW]
    · omega
    · rw [exprOpW_substExpr_eq tbl opL opW hEnv l,
        exprOpW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 hEnv) mk]
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega

theorem compOpW_substQueryComp_le {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      compOpW opW (mapSamp s e) ≤ exprOpW opW e)
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)) (rW : ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
      {rExpr : Expr O Δ rStTy},
      SmallEnvMap tbl opL opW envMap → exprOpW opW rExpr ≤ rW → (c : Comp O I₁ Γ t) →
      compOpW opW (substQueryComp mapSamp qImpl envMap rExpr c) ≤
        compOpW opW c + compQWeight (fun g => compOpW opW (qImpl g)) c + compCtrlNodes c * rW := by
  intro Γ Δ t envMap rExpr hEnv hrW c
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv e]; omega
  | bind c k ihc ihk =>
    dsimp only [substQueryComp, compOpW, compQWeight, compCtrlNodes]
    have h1 := ihc hEnv hrW
    have h2 := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (Nat.zero_le _)
    have : (compCtrlNodes c + compCtrlNodes k + 1) * rW =
        compCtrlNodes c * rW + compCtrlNodes k * rW + rW := by ring
    omega
  | ite b c d ihc ihd =>
    dsimp only [substQueryComp, compOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv b]
    have h1 := ihc hEnv hrW; have h2 := ihd hEnv hrW
    have : (compCtrlNodes c + compCtrlNodes d + 1) * rW =
        compCtrlNodes c * rW + compCtrlNodes d * rW + rW := by ring
    omega
  | caseOpt b c d ihc ihd =>
    dsimp only [substQueryComp, compOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv b]
    have h1 := ihc hEnv hrW
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW)
    have : (compCtrlNodes c + compCtrlNodes d + 1) * rW =
        compCtrlNodes c * rW + compCtrlNodes d * rW + rW := by ring
    omega
  | caseSum b c d ihc ihd =>
    dsimp only [substQueryComp, compOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv b]
    have h1 := ihc (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW)
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW)
    have : (compCtrlNodes c + compCtrlNodes d + 1) * rW =
        compCtrlNodes c * rW + compCtrlNodes d * rW + rW := by ring
    omega
  | sample s e =>
    dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
    have hms := hMapSamp s (substExpr envMap e)
    rw [exprOpW_substExpr_eq tbl opL opW hEnv e] at hms
    have hwk : exprOpW opW (exprWk1 (a := I₁.smp.sTy s) rExpr) ≤ rW := by
      dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW
    omega
  | query g e =>
    dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes, callBinaryComp]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv e, compOpW_renameM]; omega
  | iter _ e body ih =>
    dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv e]
    have h1 := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (Nat.zero_le _)
    have : (compCtrlNodes body + 1) * rW = compCtrlNodes body * rW + rW := by ring
    omega
  | foldM _ l z f ih =>
    dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv l, exprOpW_substExpr_eq tbl opL opW hEnv z]
    have h1 := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
    have : (compCtrlNodes f + 1) * rW = compCtrlNodes f * rW + rW := by ring
    omega
  | @findM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
      have : (compCtrlNodes p + 1) * rW = compCtrlNodes p * rW + rW := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        have hnq := compOpW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.findM (K + 1) l p) hc0
        have hwk : exprOpW opW (exprWk1 (a := .opt tElem) rExpr) ≤ rW := by
          dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW
        have : (compCtrlNodes p + 1) * rW = compCtrlNodes p * rW + rW := by ring
        dsimp only [compOpW] at hnq; omega
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        rw [exprOpW_substExpr_eq tbl opL opW hEnv l]
        let accTy := Ty.prod (.opt tElem) rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (Nat.zero_le _)
        have : (compCtrlNodes p + 1) * rW = compCtrlNodes p * rW + rW := by ring
        omega
  | @anyM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
      have : (compCtrlNodes p + 1) * rW = compCtrlNodes p * rW + rW := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        have hnq := compOpW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.anyM (K + 1) l p) hc0
        have hwk : exprOpW opW (exprWk1 (a := .bool) rExpr) ≤ rW := by
          dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW
        have : (compCtrlNodes p + 1) * rW = compCtrlNodes p * rW + rW := by ring
        dsimp only [compOpW] at hnq; omega
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        rw [exprOpW_substExpr_eq tbl opL opW hEnv l]
        let accTy := Ty.prod .bool rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (Nat.zero_le _)
        have : (compCtrlNodes p + 1) * rW = compCtrlNodes p * rW + rW := by ring
        omega
  | @mapM Γ' tElem uElem K l f ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
      have : (compCtrlNodes f + 1) * rW = compCtrlNodes f * rW + rW := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        have hnq := compOpW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.mapM (K + 1) l f) hc0
        have hwk : exprOpW opW (exprWk1 (a := uElem.list) rExpr) ≤ rW := by
          dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW
        have : (compCtrlNodes f + 1) * rW = compCtrlNodes f * rW + rW := by ring
        dsimp only [compOpW] at hnq; omega
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        rw [exprOpW_substExpr_eq tbl opL opW hEnv l]
        let accTy := Ty.prod uElem.list rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (Nat.zero_le _)
        have : (compCtrlNodes f + 1) * rW = compCtrlNodes f * rW + rW := by ring
        omega
  | @consumeFirstM Γ' tElem K l p mk ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
      have : (compCtrlNodes p + 1) * rW = compCtrlNodes p * rW + rW := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        have hnq := compOpW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.consumeFirstM (K + 1) l p mk) hc0
        have hwk : exprOpW opW (exprWk1 (a := .prod .bool tElem.list) rExpr) ≤ rW := by
          dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW
        have : (compCtrlNodes p + 1) * rW = compCtrlNodes p * rW + rW := by ring
        dsimp only [compOpW] at hnq; omega
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        let accTy := Ty.prod (.prod .bool tElem.list) rStTy
        rw [exprOpW_substExpr_eq tbl opL opW hEnv l,
          exprOpW_substExpr_eq tbl opL opW (smallEnvMap_liftEnvMk3 (y := .prod .bool rStTy) (x := accTy) hEnv) mk]
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (Nat.zero_le _)
        have : (compCtrlNodes p + 1) * rW = compCtrlNodes p * rW + rW := by ring
        omega

theorem compLitW_substNoQueryComp_le {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      compLitW (mapSamp s e) ≤ exprLitW e) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (c : Comp O I₁ Γ t) →
      (h0 : c.queries (fun _ => 1) (fun _ => 0) = 0) →
      compLitW (substNoQueryComp mapSamp envMap c h0) ≤ compLitW c := by
  intro Γ Δ t envMap hEnv c h0
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substNoQueryComp, compLitW]; rw [exprLitW_substExpr_eq tbl opL opW hEnv e]
  | bind _ _ ihc ihk =>
    dsimp only [substNoQueryComp, compLitW]
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihk (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | ite b _ _ ihc ihd =>
    dsimp only [substNoQueryComp, compLitW]; rw [exprLitW_substExpr_eq tbl opL opW hEnv b]
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihd hEnv (by simp [Comp.queries] at h0; omega); omega
  | caseOpt b _ _ ihc ihd =>
    dsimp only [substNoQueryComp, compLitW]; rw [exprLitW_substExpr_eq tbl opL opW hEnv b]
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | caseSum b _ _ ihc ihd =>
    dsimp only [substNoQueryComp, compLitW]; rw [exprLitW_substExpr_eq tbl opL opW hEnv b]
    have := ihc (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | sample s e =>
    dsimp only [substNoQueryComp, compLitW]
    exact (hMapSamp s (substExpr envMap e)).trans (le_of_eq (exprLitW_substExpr_eq tbl opL opW hEnv e))
  | query _ _ => exfalso; simp [Comp.queries] at h0
  | iter n e _ ih =>
    cases n <;> dsimp only [substNoQueryComp, compLitW, exprLitW] <;>
      rw [exprLitW_substExpr_eq tbl opL opW hEnv e]
    · omega
    · have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | foldM K l z _ ih =>
    cases K <;> dsimp only [substNoQueryComp, compLitW, exprLitW] <;>
      rw [exprLitW_substExpr_eq tbl opL opW hEnv l, exprLitW_substExpr_eq tbl opL opW hEnv z]
    · omega
    · have := ih (smallEnvMap_liftEnv2 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | findM K l _ ih | anyM K l _ ih =>
    cases K <;> dsimp only [substNoQueryComp, compLitW, exprLitW] <;>
      rw [exprLitW_substExpr_eq tbl opL opW hEnv l]
    · omega
    · have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | mapM K l _ ih =>
    cases K <;> dsimp only [substNoQueryComp, compLitW, exprLitW]
    · omega
    · rw [exprLitW_substExpr_eq tbl opL opW hEnv l]
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | consumeFirstM K l _ mk ih =>
    cases K <;> dsimp only [substNoQueryComp, compLitW, exprLitW]
    · omega
    · rw [exprLitW_substExpr_eq tbl opL opW hEnv l,
        exprLitW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 hEnv) mk]
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega

theorem compLitW_substQueryComp_le {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      compLitW (mapSamp s e) ≤ exprLitW e)
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)) (rLit : ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
      {rExpr : Expr O Δ rStTy},
      SmallEnvMap tbl opL opW envMap → exprLitW rExpr ≤ rLit → (c : Comp O I₁ Γ t) →
      compLitW (substQueryComp mapSamp qImpl envMap rExpr c) ≤
        2 * compLitW c + compQWeight (fun g => compLitW (qImpl g)) c + compCtrlNodes c * rLit := by
  intro Γ Δ t envMap rExpr hEnv hrL c
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv e]; omega
  | bind c k ihc ihk =>
    dsimp only [substQueryComp, compLitW, compQWeight, compCtrlNodes]
    have h1 := ihc hEnv hrL
    have h2 := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (Nat.zero_le _)
    have : (compCtrlNodes c + compCtrlNodes k + 1) * rLit =
        compCtrlNodes c * rLit + compCtrlNodes k * rLit + rLit := by ring
    omega
  | ite b c d ihc ihd =>
    dsimp only [substQueryComp, compLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv b]
    have h1 := ihc hEnv hrL; have h2 := ihd hEnv hrL
    have : (compCtrlNodes c + compCtrlNodes d + 1) * rLit =
        compCtrlNodes c * rLit + compCtrlNodes d * rLit + rLit := by ring
    omega
  | caseOpt b c d ihc ihd =>
    dsimp only [substQueryComp, compLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv b]
    have h1 := ihc hEnv hrL
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL)
    have : (compCtrlNodes c + compCtrlNodes d + 1) * rLit =
        compCtrlNodes c * rLit + compCtrlNodes d * rLit + rLit := by ring
    omega
  | caseSum b c d ihc ihd =>
    dsimp only [substQueryComp, compLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv b]
    have h1 := ihc (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL)
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL)
    have : (compCtrlNodes c + compCtrlNodes d + 1) * rLit =
        compCtrlNodes c * rLit + compCtrlNodes d * rLit + rLit := by ring
    omega
  | sample s e =>
    dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
    have hms := hMapSamp s (substExpr envMap e)
    rw [exprLitW_substExpr_eq tbl opL opW hEnv e] at hms
    have hwk : exprLitW (exprWk1 (a := I₁.smp.sTy s) rExpr) ≤ rLit := by
      dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL
    omega
  | query g e =>
    dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes, callBinaryComp]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv e, compLitW_renameM']; omega
  | iter _ e body ih =>
    dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv e]
    have h1 := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (Nat.zero_le _)
    have : (compCtrlNodes body + 1) * rLit = compCtrlNodes body * rLit + rLit := by ring
    omega
  | foldM _ l z f ih =>
    dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv l, exprLitW_substExpr_eq tbl opL opW hEnv z]
    have h1 := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
    have : (compCtrlNodes f + 1) * rLit = compCtrlNodes f * rLit + rLit := by ring
    omega
  | @findM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
      have : (compCtrlNodes p + 1) * rLit = compCtrlNodes p * rLit + rLit := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        have hnq := compLitW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.findM (K + 1) l p) hc0
        have hwk : exprLitW (exprWk1 (a := .opt tElem) rExpr) ≤ rLit := by
          dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL
        have : (compCtrlNodes p + 1) * rLit = compCtrlNodes p * rLit + rLit := by ring
        dsimp only [compLitW] at hnq; omega
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        rw [exprLitW_substExpr_eq tbl opL opW hEnv l]
        let accTy := Ty.prod (.opt tElem) rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (Nat.zero_le _)
        have : (compCtrlNodes p + 1) * rLit = compCtrlNodes p * rLit + rLit := by ring
        omega
  | @anyM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
      have : (compCtrlNodes p + 1) * rLit = compCtrlNodes p * rLit + rLit := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        have hnq := compLitW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.anyM (K + 1) l p) hc0
        have hwk : exprLitW (exprWk1 (a := .bool) rExpr) ≤ rLit := by
          dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL
        have : (compCtrlNodes p + 1) * rLit = compCtrlNodes p * rLit + rLit := by ring
        dsimp only [compLitW] at hnq; omega
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        rw [exprLitW_substExpr_eq tbl opL opW hEnv l]
        let accTy := Ty.prod .bool rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (Nat.zero_le _)
        have : (compCtrlNodes p + 1) * rLit = compCtrlNodes p * rLit + rLit := by ring
        omega
  | @mapM Γ' tElem uElem K l f ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
      have : (compCtrlNodes f + 1) * rLit = compCtrlNodes f * rLit + rLit := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        have hnq := compLitW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.mapM (K + 1) l f) hc0
        have hwk : exprLitW (exprWk1 (a := uElem.list) rExpr) ≤ rLit := by
          dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL
        have : (compCtrlNodes f + 1) * rLit = compCtrlNodes f * rLit + rLit := by ring
        dsimp only [compLitW] at hnq; omega
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        rw [exprLitW_substExpr_eq tbl opL opW hEnv l]
        let accTy := Ty.prod uElem.list rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (Nat.zero_le _)
        have : (compCtrlNodes f + 1) * rLit = compCtrlNodes f * rLit + rLit := by ring
        omega
  | @consumeFirstM Γ' tElem K l p mk ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
      have : (compCtrlNodes p + 1) * rLit = compCtrlNodes p * rLit + rLit := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        have hnq := compLitW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.consumeFirstM (K + 1) l p mk) hc0
        have hwk : exprLitW (exprWk1 (a := .prod .bool tElem.list) rExpr) ≤ rLit := by
          dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL
        have : (compCtrlNodes p + 1) * rLit = compCtrlNodes p * rLit + rLit := by ring
        dsimp only [compLitW] at hnq; omega
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        let accTy := Ty.prod (.prod .bool tElem.list) rStTy
        rw [exprLitW_substExpr_eq tbl opL opW hEnv l,
          exprLitW_substExpr_eq tbl opL opW (smallEnvMap_liftEnvMk3 (y := .prod .bool rStTy) (x := accTy) hEnv) mk]
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (Nat.zero_le _)
        have : (compCtrlNodes p + 1) * rLit = compCtrlNodes p * rLit + rLit := by ring
        omega

end SubstQuery

end Computational.Proofs.WordRAM.Session.TightAdviceMacro
