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
      qFree tbl (Expr.renameM ρ e) = qFree tbl e := by
  intro _ Δ _ ρ e; induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

@[simp] theorem liftExprLen_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    liftExprLen tbl opL qL_op (Expr.renameM ρ e) = liftExprLen tbl opL qL_op e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ =>
    conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    rw [qFree_renameM]
    split_ifs
    · exact tightExprLen_renameM opL ρ _
    · dsimp only [Expr.renameM]; (try split_ifs) <;> simp only [*]

@[simp] theorem liftCompLen_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL sL qL (Comp.renameM ρ c) =
        liftCompLen I E tbl stbl opL sL qL c := by
  intro _ Δ _ ρ c
  induction c generalizing Δ <;> simp only [Comp.renameM, liftCompLen, liftExprLen_renameM, qFree_renameM, *]

theorem liftExprLen_mono {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {opL₁ opL₂ : O.Op → ℕ}
    {qL₁ qL₂ : {o : O.Op // (tbl o).isSome = true} → ℕ}
    (hop : ∀ o, opL₁ o ≤ opL₂ o) (hq : ∀ g, qL₁ g ≤ qL₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      liftExprLen tbl opL₁ qL₁ e ≤ liftExprLen tbl opL₂ qL₂ e := by
  intro _ _ e
  induction e <;> (
    dsimp only [liftExprLen]
    split_ifs <;> first
      | exact tightExprLen_mono hop _
      | ((try have := hq ⟨_, ‹_›⟩); (try have := hop ‹_›); omega))

theorem liftCompLen_mono {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {opL₁ opL₂ : O.Op → ℕ} {sL₁ sL₂ : ℕ}
    {qL₁ qL₂ : (withOpQ I E tbl stbl).Tag → ℕ}
    (hop : ∀ o, opL₁ o ≤ opL₂ o) (hs : sL₁ ≤ sL₂) (hq : ∀ g, qL₁ g ≤ qL₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL₁ sL₁ qL₁ c ≤ liftCompLen I E tbl stbl opL₂ sL₂ qL₂ c := by
  intro _ _ c
  induction c with
  | sample s e =>
    have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) e
    dsimp only [liftCompLen]
    by_cases h : (stbl s).isSome = true
    · have := hq (.inr (.inl ⟨s, h⟩)); simp only [h, ↓reduceDIte]; omega
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceDIte]; omega
  | query g e =>
    have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) e
    have := hq (.inr (.inr g)); dsimp only [liftCompLen]; omega
  | consumeFirstM _ l _ mk =>
    have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) l
    have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) mk
    dsimp only [liftCompLen]; omega
  | foldM _ l z =>
    have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) l
    have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) z
    dsimp only [liftCompLen]; omega
  | _ =>
    dsimp only [liftCompLen]
    try have := liftExprLen_mono tbl hop (fun g => hq (.inl g)) ‹Expr _ _ _›
    omega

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
      macroExprLen opW₁ e ≤ macroExprLen opW₂ e := by
  intro _ _ e; induction e <;> (dsimp only [macroExprLen]; (try have := h ‹_›); omega)

theorem macroCompLen_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {opW₁ opW₂ : O.Op → ℕ} {sW₁ sW₂ : I.smp.Samp → ℕ} {qW₁ qW₂ : I.Tag → ℕ}
    (hop : ∀ o, opW₁ o ≤ opW₂ o) (hs : ∀ s, sW₁ s ≤ sW₂ s) (hq : ∀ g, qW₁ g ≤ qW₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      macroCompLen opW₁ sW₁ qW₁ c ≤ macroCompLen opW₂ sW₂ qW₂ c := by
  intro _ _ c
  induction c with
  | sample s e =>
    have := macroExprLen_mono hop e; have := hs s; dsimp only [macroCompLen]; omega
  | query g e =>
    have := macroExprLen_mono hop e; have := hq g; dsimp only [macroCompLen]; omega
  | consumeFirstM _ l _ mk =>
    have := macroExprLen_mono hop l; have := macroExprLen_mono hop mk; dsimp only [macroCompLen]; omega
  | foldM _ l z =>
    have := macroExprLen_mono hop l; have := macroExprLen_mono hop z; dsimp only [macroCompLen]; omega
  | _ =>
    dsimp only [macroCompLen]; (try have := macroExprLen_mono hop ‹Expr _ _ _›); omega

@[simp] theorem macroExprLen_renameM {S : Sig} {O : Ops S} (opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      macroExprLen opW (Expr.renameM ρ e) = macroExprLen opW e := by
  intro _ Δ _ ρ e; induction e generalizing Δ <;> simp only [Expr.renameM, macroExprLen, *]

@[simp] theorem macroCompLen_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      macroCompLen opW sW qW (Comp.renameM ρ c) = macroCompLen opW sW qW c := by
  intro _ Δ _ ρ c
  induction c generalizing Δ <;> simp only [Comp.renameM, macroCompLen, macroExprLen_renameM, *]

theorem liftExprLen_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T') (opL : O₂.Op → ℕ)
    (qL_op : {o : O₂.Op // (tbl o).isSome = true} → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      liftExprLen tbl opL qL_op (compilePureExpr M e) ≤
        macroExprLen (fun o => liftExprLen tbl opL qL_op (M.opMacro o) + 6) e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a iha =>
    dsimp only [compilePureExpr, macroExprLen, Expr.wkTop1]
    rw [liftExprLen_letE, liftExprLen_renameM]; omega
  | letE a b iha ihb => dsimp only [compilePureExpr, macroExprLen]; rw [liftExprLen_letE]; omega
  | _ =>
    dsimp only [compilePureExpr, macroExprLen]
    conv_lhs => unfold liftExprLen
    split_ifs with hq
    · simp only [qFree, Bool.and_eq_true] at hq
      simp only [tightExprLen]
      simp_all only [liftExprLen_of_qFree]; omega
    · dsimp only [ReductionDsl.MacroLift.mapTy]; omega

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
          (fun g => liftCompLen I₂ E tbl stbl opL sL qL (M.queryMacro g) + 6) c := by
  intro _ _ c
  induction c with
  | consumeFirstM _ l _ mk =>
    have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) l
    have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) mk
    dsimp only [compilePureComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | foldM _ l z =>
    have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) l
    have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) z
    dsimp only [compilePureComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | _ =>
    dsimp only [compilePureComp, liftCompLen, macroCompLen, compWkTop1]
    try rw [liftCompLen_renameM]
    try have := liftExprLen_compilePureExpr_le M tbl opL (fun g => qL (.inl g)) ‹Expr _ _ _›
    (try split_ifs) <;> omega

theorem liftExprLen_compilePureAuxExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (tbl : OpQTbl O₂ T') (opL : O₂.Op → ℕ)
    (qL_op : {o : O₂.Op // (tbl o).isSome = true} → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      liftExprLen tbl opL qL_op (compilePureAuxExpr M e) ≤
        macroExprLen (fun o => liftExprLen tbl opL qL_op (M.opMacro o) + 6) e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a iha =>
    dsimp only [compilePureAuxExpr, macroExprLen, callPureMacroAux]
    rw [liftExprLen_letE, liftExprLen_renameM]; omega
  | letE a b iha ihb => dsimp only [compilePureAuxExpr, macroExprLen]; rw [liftExprLen_letE]; omega
  | _ =>
    dsimp only [compilePureAuxExpr, macroExprLen]
    conv_lhs => unfold liftExprLen
    split_ifs with hq
    · simp only [qFree, Bool.and_eq_true] at hq
      simp only [tightExprLen]
      simp_all only [liftExprLen_of_qFree]; omega
    · dsimp only [ReductionDsl.MacroLift.mapTy]; omega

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
          (fun g => liftCompLen I₂ E tbl stbl opL sL qL (M.queryMacro g) + 6) c := by
  intro _ _ c
  induction c with
  | consumeFirstM _ l _ mk =>
    have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) l
    have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) mk
    dsimp only [compilePureAuxComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | foldM _ l z =>
    have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) l
    have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) z
    dsimp only [compilePureAuxComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | _ =>
    dsimp only [compilePureAuxComp, liftCompLen, macroCompLen, callMacroAux]
    try rw [liftCompLen_renameM]
    try have := liftExprLen_compilePureAuxExpr_le M tbl opL (fun g => qL (.inl g)) ‹Expr _ _ _›
    (try split_ifs) <;> omega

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
  | @op Γ' o a iha =>
    rcases o with o | ⟨isB⟩ | ⟨odd⟩
    · dsimp only [elimDynExpr, qFree]; rw [dynOpQTbl_isSome_inl, iha]
    · cases isB <;> (dsimp only [elimDynExpr, qFree, dynOpQTbl]; simp only [Bool.false_eq_true, ↓reduceIte, qFree, Bool.and_true, Bool.true_and, Option.isSome_none, Bool.not_false]; exact iha)
    · let vIds : Expr O (.unit :: (Γ' ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ'))
      let s1 := if odd then Expr.fst vIds else Expr.snd vIds
      let s2 := if odd then Expr.snd vIds else Expr.fst vIds
      have hbody : qFree tbl (L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) = true := by
        rw [L.qFree_mkPure tbl hPure]; dsimp only [qFree]; rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure]; cases odd <;> rfl
      change (qFree tbl (elimDynExpr L a) && qFree tbl (L.mkPure (.bytesCat 33 33)
        (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2)))) = (!(dynOpQTbl tbl (Sum.inr (.lIds66 odd))).isSome && qFree (dynOpQTbl tbl) a)
      rw [hbody, iha]; simp [dynOpQTbl]
  | _ => simp only [elimDynExpr, qFree, *]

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
  | @op Γ' o a iha =>
    cases hq : qFree (dynOpQTbl tbl) (.op o a) with
    | true =>
      have hq' := (qFree_elimDynExpr L tbl hPure (.op o a)).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact TightAdviceCore.tightExprLen_elimDynExpr_le L opL hSer hCat (.op o a)
    | false =>
      have hq' := (qFree_elimDynExpr L tbl hPure (.op o a)).trans hq
      rcases o with o | ⟨isB⟩ | ⟨odd⟩
      · dsimp only [elimDynExpr] at hq' ⊢; dsimp only [liftExprLen]
        simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]
        by_cases his : (tbl o).isSome = true
        · have his' : (dynOpQTbl tbl (.inl o)).isSome = true := by rw [dynOpQTbl_isSome_inl]; exact his
          simp only [his, his', ↓reduceDIte, dynOpQL]; omega
        · have hnot : (tbl o).isSome = false := Bool.eq_false_iff.mpr his
          have hnot' : (dynOpQTbl tbl (.inl o)).isSome = false := by rw [dynOpQTbl_isSome_inl]; exact hnot
          simp only [hnot, hnot', Bool.false_eq_true, ↓reduceDIte, dynOpLen]; omega
      · let vIds : Expr O (.unit :: (Γ' ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ'))
        dsimp only [elimDynExpr]; rw [liftExprLen_letE]
        have hqf : qFree tbl (if isB then Expr.snd vIds else Expr.fst vIds) = true := by cases isB <;> rfl
        have hbody : tightExprLen opL (if isB then Expr.snd vIds else Expr.fst vIds) = 15 := by cases isB <;> rfl
        rw [liftExprLen_of_qFree tbl opL qL_op _ hqf, hbody]
        conv_rhs => dsimp only [liftExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte, dynOpQTbl, Option.isSome_none, ↓reduceDIte, dynOpLen]; omega
      · let vIds : Expr O (.unit :: (Γ' ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ'))
        let s1 := if odd then Expr.fst vIds else Expr.snd vIds
        let s2 := if odd then Expr.snd vIds else Expr.fst vIds
        have hs1 := hSer s1; have hs2 := hSer s2
        have hc := hCat (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))
        have hbodyQ : qFree tbl (L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) = true := by
          rw [L.qFree_mkPure tbl hPure]; dsimp only [qFree]; rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure]; cases odd <;> rfl
        have hbodyL : tightExprLen opL (L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) ≤ 330 := by
          cases odd <;> (dsimp only [s1, s2, vIds, tightExprLen] at hs1 hs2 hc ⊢; simp only [Bool.false_eq_true, ↓reduceIte, tightExprLen] at hs1 hs2 hc ⊢; omega)
        have hlet : liftExprLen tbl opL qL_op (elimDynExpr L (.op (Sum.inr (.lIds66 odd)) a)) =
            liftExprLen tbl opL qL_op (elimDynExpr L a) + liftExprLen tbl opL qL_op (L.mkPure (.bytesCat 33 33)
              (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) + 6 :=
          liftExprLen_letE tbl opL qL_op (elimDynExpr L a) _
        rw [hlet, liftExprLen_of_qFree tbl opL qL_op _ hbodyQ]
        conv_rhs => dsimp only [liftExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte, dynOpQTbl, Option.isSome_none, ↓reduceDIte, dynOpLen]; omega
  | _ =>
    cases hq : qFree (dynOpQTbl tbl) _ with
    | true =>
      have hq' := (qFree_elimDynExpr L tbl hPure _).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq]
      exact TightAdviceCore.tightExprLen_elimDynExpr_le L opL hSer hCat _
    | false =>
      have hq' := (qFree_elimDynExpr L tbl hPure _).trans hq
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
        liftCompLen I E (dynOpQTbl tbl) stbl (dynOpLen opL) sL (dynTagQL I E tbl stbl qL) c := by
  intro _ _ c
  have hfn : (fun g => dynTagQL I E tbl stbl qL (.inl g)) = dynOpQL tbl (fun g => qL (.inl g)) := rfl
  have hE := fun {Γ' t'} (e : Expr (dynExtOps O) Γ' t') =>
    liftExprLen_elimDynExpr_le L tbl opL (fun g => qL (.inl g)) hPure hSer hCat e
  induction c with
  | ret e => have := hE e; dsimp only [elimDynComp, liftCompLen]; rw [hfn]; omega
  | query _ e =>
    have := hE e; dsimp only [elimDynComp, liftCompLen]
    rw [hfn, qFree_elimDynExpr L tbl hPure]; dsimp only [dynTagQL]; omega
  | sample s e =>
    have := hE e; dsimp only [elimDynComp, liftCompLen]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte]; rw [hfn, qFree_elimDynExpr L tbl hPure]; dsimp only [dynTagQL]; omega
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceDIte]
      rw [hfn, qFree_elimDynExpr L tbl hPure]; omega
  | bind _ _ ih1 ih2 => dsimp only [elimDynComp, liftCompLen]; omega
  | ite e _ _ _ _ | caseOpt e _ _ _ _ | caseSum e _ _ _ _
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
    have := hE e; dsimp only [elimDynComp, liftCompLen]
    simp only [hfn, qFree_elimDynExpr L tbl hPure]; omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := hE l; have := hE mk; dsimp only [elimDynComp, liftCompLen]
    simp only [hfn, qFree_elimDynExpr L tbl hPure]; omega

end ElimDynLift

/-! ## §4. Exact Transfers through `inlOpsE`/`inlOpsC`, `dropSamplePtC`, and `Comp.inlR` -/

section InlAndDrop

theorem qFree_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl₁ : OpQTbl O₁ T') (tbl₂ : OpQTbl (Ops.sum O₁ O₂) T')
    (hEq : ∀ o : O₁.Op, (tbl₂ (.inl o)).isSome = (tbl₁ o).isSome) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      qFree tbl₂ (inlOpsE (O₂ := O₂) e) = qFree tbl₁ e := by
  intro _ _ e
  induction e with
  | op o _ ih => dsimp only [inlOpsE, qFree]; rw [hEq o]; exact congrArg _ ih
  | _ => simp_all only [inlOpsE, qFree]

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
      have hq' := (qFree_inlOpsE tbl₁ tbl₂ hEq (.op o a)).trans hq
      rw [liftExprLen_of_qFree _ _ _ _ hq', liftExprLen_of_qFree _ _ _ _ hq, TightAdviceCore.tightExprLen_inlOpsE]
    | false =>
      have hq' := (qFree_inlOpsE tbl₁ tbl₂ hEq (.op o a)).trans hq
      dsimp only [inlOpsE] at hq' ⊢; dsimp only [liftExprLen]
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]
      by_cases h₁ : (tbl₁ o).isSome = true
      · have h₂ : (tbl₂ (.inl o)).isSome = true := (hEq o).trans h₁
        simp only [h₁, h₂, ↓reduceDIte, hqL o h₁ h₂]; exact congrArg (fun x => x + _ + 24) iha
      · have h₁' : (tbl₁ o).isSome = false := Bool.eq_false_iff.mpr h₁
        have h₂' : (tbl₂ (.inl o)).isSome = false := (hEq o).trans h₁'
        simp only [h₁', h₂', Bool.false_eq_true, ↓reduceDIte]; exact congrArg (fun x => x + _ + 12) iha
  | _ =>
    conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    rw [qFree_inlOpsE tbl₁ tbl₂ hEq]
    split_ifs
    · exact TightAdviceCore.tightExprLen_inlOpsE _ _
    · dsimp only [inlOpsE]; simp only [*]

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
        liftCompLen I E tbl₁ stbl (fun o => opL (.inl o)) sL qL₁ c := by
  intro _ _ c
  induction c with
  | sample _ _ | query _ _ =>
    simp only [inlOpsC, liftCompLen, liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g))
      (fun g => qL₂ (.inl g)) hqOp, qFree_inlOpsE tbl₁ tbl₂ hEq, hqR]
  | _ =>
    simp only [inlOpsC, liftCompLen, liftExprLen_inlOpsE tbl₁ tbl₂ hEq opL (fun g => qL₁ (.inl g))
      (fun g => qL₂ (.inl g)) hqOp, qFree_inlOpsE tbl₁ tbl₂ hEq, *]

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
        liftCompLen (withAtomicSmp J) E tbl stblA opL sL qLA c := by
  intro _ _ c h
  have hfn : (fun g => qLB (.inl g)) = (fun g => qLA (.inl g)) := funext hqOp
  induction c with
  | ret _ | query _ _ =>
    dsimp only [dropSamplePtC, liftCompLen]; simp only [hfn, hqJ]
  | sample s e =>
    have hA := hStA s h
    rcases s with _ | _ | (_ | _ | _ | _)
    · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]; simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
    · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]; simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
    · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]; simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
    · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]; simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
    · dsimp only [dropSamplePtC, dropSamplePtSamp, liftCompLen]; simp only [hA, hStB, Bool.false_eq_true, ↓reduceDIte, hfn]
    · exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [dropSamplePtC, liftCompLen]; simp only [hfn, ih1 h1, ih2 h2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [dropSamplePtC, liftCompLen]; simp only [hfn, ih h]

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
      exprVarCount (Expr.renameM ρ e) = exprVarCount e := by
  intro _ Δ _ ρ e; induction e generalizing Δ <;> simp only [Expr.renameM, exprVarCount, *]

@[simp] theorem compVarCount_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compVarCount (Comp.renameM ρ c) = compVarCount c := by
  intro _ Δ _ ρ c; induction c generalizing Δ <;> simp only [Comp.renameM, compVarCount, exprVarCount_renameM, *]

@[simp] theorem compCtrlNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compCtrlNodes (Comp.renameM ρ c) = compCtrlNodes c := by
  intro _ Δ _ ρ c; induction c generalizing Δ <;> simp only [Comp.renameM, compCtrlNodes, *]

@[simp] theorem compQWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compQWeight w (Comp.renameM ρ c) = compQWeight w c := by
  intro _ Δ _ ρ c; induction c generalizing Δ <;> simp only [Comp.renameM, compQWeight, *]

theorem exprVarCount_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprVarCount (compilePureAuxExpr M e) =
        exprVarCount e + exprOpW (fun o => exprVarCount (M.opMacro o)) e := by
  intro _ _ e; induction e <;> simp only [compilePureAuxExpr, exprVarCount, exprOpW, callPureMacroAux, exprVarCount_renameM, *] <;> omega

theorem compVarCount_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compVarCount (compilePureAuxComp M c) =
        compVarCount c + compOpW (fun o => exprVarCount (M.opMacro o)) c +
          compSQWeight (fun s => compVarCount (M.sampMacro s))
            (fun g => compVarCount (M.queryMacro g)) c := by
  intro _ _ c
  induction c <;> simp only [compilePureAuxComp, compVarCount, compOpW, compSQWeight, callMacroAux,
    compVarCount_renameM, exprVarCount_compilePureAuxExpr, *] <;> omega

theorem compCtrlNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compCtrlNodes (compilePureAuxComp M c) =
        compCtrlNodes c +
          compSQWeight (fun s => compCtrlNodes (M.sampMacro s) + 1)
            (fun g => compCtrlNodes (M.queryMacro g) + 1) c := by
  intro _ _ c
  induction c <;> simp only [compilePureAuxComp, compCtrlNodes, compSQWeight, callMacroAux,
    compCtrlNodes_renameM, *] <;> omega

theorem compQWeight_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (w : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureAuxComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c := by
  intro _ _ c
  induction c <;> simp only [compilePureAuxComp, compQWeight, compSQWeight, callMacroAux,
    compQWeight_renameM, *] <;> omega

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
      qFree tbl (substExpr envMap e) = qFree tbl e := by
  intro _ Δ _ envMap h e
  induction e generalizing Δ with
  | var v => exact (h v).1
  | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    dsimp only [substExpr, qFree]; rw [iha h]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    dsimp only [substExpr, qFree]; rw [iha h, ihb h]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    dsimp only [substExpr, qFree]; rw [iha h, ihb (smallEnvMap_liftEnv1 h)]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    dsimp only [substExpr, qFree]; rw [iha h, ihb h, ihc h]
  | caseOpt _ _ _ iha ihb ihc =>
    dsimp only [substExpr, qFree]; rw [iha h, ihb h, ihc (smallEnvMap_liftEnv1 h)]
  | caseSum _ _ _ iha ihb ihc =>
    dsimp only [substExpr, qFree]; rw [iha h, ihb (smallEnvMap_liftEnv1 h), ihc (smallEnvMap_liftEnv1 h)]
  | foldrB _ _ _ _ iha ihb ihc =>
    dsimp only [substExpr, qFree]; rw [iha h, ihb h, ihc (smallEnvMap_liftEnv2 h)]

theorem tightExprLen_substExpr_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (e : Expr O Γ t) →
      tightExprLen opL (substExpr envMap e) ≤ tightExprLen opL e + 9 * exprVarCount e := by
  intro _ Δ _ envMap h e
  induction e generalizing Δ with
  | var v => have := (h v).2.1; dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | unit | bool _ | nat _ | none | nil => exact Nat.le_add_right _ _
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    have := iha h; dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    have := iha h; have := ihb h; dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    have := iha h; have := ihb (smallEnvMap_liftEnv1 h); dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    have := iha h; have := ihb h; have := ihc h; dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | caseOpt _ _ _ iha ihb ihc =>
    have := iha h; have := ihb h; have := ihc (smallEnvMap_liftEnv1 h)
    dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | caseSum _ _ _ iha ihb ihc =>
    have := iha h; have := ihb (smallEnvMap_liftEnv1 h); have := ihc (smallEnvMap_liftEnv1 h)
    dsimp only [substExpr, tightExprLen, exprVarCount]; omega
  | foldrB _ _ _ _ iha ihb ihc =>
    have := iha h; have := ihb h; have := ihc (smallEnvMap_liftEnv2 h)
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
  | op _ _ iha =>
    conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    rw [qFree_substExpr tbl h]
    split_ifs with hqf
    · exact tightExprLen_substExpr_le tbl opL opW h _
    · dsimp only [substExpr, exprVarCount]; have := iha h; split_ifs <;> omega
  | _ =>
    conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    rw [qFree_substExpr tbl h]
    split_ifs with hqf
    · exact tightExprLen_substExpr_le tbl opL opW h _
    · clear hqf; dsimp only [substExpr, exprVarCount]
      first
        | (rename_i iha ihb ihc; first
            | (have := iha h; have := ihb h; have := ihc h; omega)
            | (have := iha h; have := ihb h; have := ihc (smallEnvMap_liftEnv1 h); omega)
            | (have := iha h; have := ihb (smallEnvMap_liftEnv1 h); have := ihc (smallEnvMap_liftEnv1 h); omega)
            | (have := iha h; have := ihb h; have := ihc (smallEnvMap_liftEnv2 h); omega))
        | (rename_i iha ihb; first
            | (have := iha h; have := ihb h; omega)
            | (have := iha h; have := ihb (smallEnvMap_liftEnv1 h); omega))
        | (rename_i iha; have := iha h; omega)

theorem exprOpW_substExpr_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (e : Expr O Γ t) →
      exprOpW opW (substExpr envMap e) = exprOpW opW e := by
  intro _ Δ _ envMap h e
  induction e generalizing Δ with
  | var v => exact (h v).2.2.1
  | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    dsimp only [substExpr, exprOpW]; rw [iha h]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    dsimp only [substExpr, exprOpW]; rw [iha h, ihb h]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    dsimp only [substExpr, exprOpW]; rw [iha h, ihb (smallEnvMap_liftEnv1 h)]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    dsimp only [substExpr, exprOpW]; rw [iha h, ihb h, ihc h]
  | caseOpt _ _ _ iha ihb ihc =>
    dsimp only [substExpr, exprOpW]; rw [iha h, ihb h, ihc (smallEnvMap_liftEnv1 h)]
  | caseSum _ _ _ iha ihb ihc =>
    dsimp only [substExpr, exprOpW]; rw [iha h, ihb (smallEnvMap_liftEnv1 h), ihc (smallEnvMap_liftEnv1 h)]
  | foldrB _ _ _ _ iha ihb ihc =>
    dsimp only [substExpr, exprOpW]; rw [iha h, ihb h, ihc (smallEnvMap_liftEnv2 h)]

theorem exprLitW_substExpr_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → (e : Expr O Γ t) →
      exprLitW (substExpr envMap e) = exprLitW e := by
  intro _ Δ _ envMap h e
  induction e generalizing Δ with
  | var v => exact (h v).2.2.2
  | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    dsimp only [substExpr, exprLitW]; rw [iha h]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    dsimp only [substExpr, exprLitW]; rw [iha h, ihb h]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    dsimp only [substExpr, exprLitW]; rw [iha h, ihb (smallEnvMap_liftEnv1 h)]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    dsimp only [substExpr, exprLitW]; rw [iha h, ihb h, ihc h]
  | caseOpt _ _ _ iha ihb ihc =>
    dsimp only [substExpr, exprLitW]; rw [iha h, ihb h, ihc (smallEnvMap_liftEnv1 h)]
  | caseSum _ _ _ iha ihb ihc =>
    dsimp only [substExpr, exprLitW]; rw [iha h, ihb (smallEnvMap_liftEnv1 h), ihc (smallEnvMap_liftEnv1 h)]
  | foldrB _ _ _ _ iha ihb ihc =>
    dsimp only [substExpr, exprLitW]; rw [iha h, ihb h, ihc (smallEnvMap_liftEnv2 h)]

private theorem liftExprLen_pair_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (a : Expr O Γ t₁) (b : Expr O Γ t₂) :
    liftExprLen tbl opL qL_op (.pair a b) ≤
      liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 42 := by
  cases h : qFree tbl (.pair a b) with
  | false =>
    conv_lhs => unfold liftExprLen
    simp only [h, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  | true =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ ha, liftExprLen_of_qFree _ _ _ _ hb]
    dsimp only [tightExprLen]; omega

private theorem liftExprLen_cons_le {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ t) (l : Expr O Γ t.list) :
    liftExprLen tbl opL qL_op (.cons x l) ≤
      liftExprLen tbl opL qL_op x + liftExprLen tbl opL qL_op l + 52 := by
  cases h : qFree tbl (.cons x l) with
  | false =>
    conv_lhs => unfold liftExprLen
    simp only [h, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  | true =>
    obtain ⟨hx, hl⟩ := Bool.and_eq_true_iff.mp h
    rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ hx, liftExprLen_of_qFree _ _ _ _ hl]
    dsimp only [tightExprLen]; omega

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
  have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    rw [hfn]; have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e; omega
  | sample s e =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hms := hMapSamp s (substExpr envMap e)
    rw [hfn, qFree_substExpr tbl hEnv e] at hms
    simp only [hSt1 s, Bool.false_eq_true, ↓reduceDIte]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e; omega
  | query _ _ => exfalso; simp [Comp.queries] at h0
  | bind _ _ ihc ihk =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihk (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | ite b _ _ ihc ihd =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    rw [hfn, qFree_substExpr tbl hEnv b]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihd hEnv (by simp [Comp.queries] at h0; omega); omega
  | caseOpt b _ _ ihc ihd =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    rw [hfn, qFree_substExpr tbl hEnv b]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc hEnv (by simp [Comp.queries] at h0; omega)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | caseSum b _ _ ihc ihd =>
    dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    rw [hfn, qFree_substExpr tbl hEnv b]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | iter n e _ ih =>
    cases n with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
      rw [hfn, qFree_substExpr tbl hEnv e, liftExprLen_of_qFree _ _ _ (.var .zero) rfl]
      dsimp only [tightExprLen]; omega
    | succ _ =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      rw [hfn, qFree_substExpr tbl hEnv e]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | findM n e _ ih | anyM n e _ ih =>
    cases n with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
      rw [hfn, qFree_substExpr tbl hEnv e, liftExprLen_of_qFree _ _ _ (.bool false) rfl]
      dsimp only [tightExprLen]; omega
    | succ _ =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      rw [hfn, qFree_substExpr tbl hEnv e]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | mapM n e _ ih =>
    cases n with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      rw [hfn, liftExprLen_of_qFree _ _ _ .nil rfl]; dsimp only [tightExprLen]; omega
    | succ _ =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      rw [hfn, qFree_substExpr tbl hEnv e]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
      have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | foldM K l z _ ih =>
    cases K with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
      rw [hfn, qFree_substExpr tbl hEnv l, qFree_substExpr tbl hEnv z,
        liftExprLen_of_qFree _ _ _ (.var (.succ .zero)) rfl]
      dsimp only [tightExprLen]; omega
    | succ _ =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      rw [hfn, qFree_substExpr tbl hEnv l, qFree_substExpr tbl hEnv z]
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
      have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
      have := ih (smallEnvMap_liftEnv2 hEnv) (by simp [Comp.queries] at h0; omega); omega
  | consumeFirstM K l _ mk ih =>
    cases K with
    | zero =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      rw [hfn, liftExprLen_of_qFree _ _ _ _ rfl]; dsimp only [tightExprLen]; split_ifs <;> omega
    | succ _ =>
      dsimp only [substNoQueryComp, liftCompLen, compVarCount, compCtrlNodes]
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
  have hNoQ : ∀ {Γ' Δ' : List (Ty S)} {t' : Ty S} {em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u}
      {rE : Expr O Δ' rStTy} (hE : SmallEnvMap tbl opL opW em)
      (hR : liftExprLen tbl opL (fun g => qL₂ (.inl g)) rE ≤ rCap)
      (c' : Comp O I₁ Γ' t') (hc0 : c'.queries (fun _ => 1) (fun _ => 0) = 0),
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂
        (.bind (substNoQueryComp mapSamp em c' hc0) (.ret (.pair (.var .zero) (exprWk1 rE)))) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c' + 9 * compVarCount c' +
          (900 + rCap) * compCtrlNodes c' := by
    intro Γ' Δ' t' em rE hE hR c' hc0
    have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
      qL₁ qL₂ hqOp mapSamp hMapSamp hE c' hc0
    have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (t' :: Δ') t') (exprWk1 rE)
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := t') rE) ≤ rCap := by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hR
    have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (t' :: Δ') t') = 6 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    have h12 : 12 * compCtrlNodes c' ≤ (900 + rCap) * compCtrlNodes c' := Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ compCtrlNodes c' := by cases c' <;> dsimp only [compCtrlNodes] <;> omega
    have hmul : 900 + rCap ≤ (900 + rCap) * compCtrlNodes c' := Nat.le_mul_of_pos_right _ hpos
    have h12' : 12 * compCtrlNodes c' + (54 + rCap) ≤ (900 + rCap) * compCtrlNodes c' := by
      have : 12 * compCtrlNodes c' + (888 + rCap) * compCtrlNodes c' = (900 + rCap) * compCtrlNodes c' := by
        ring
      have : 54 + rCap ≤ (888 + rCap) * compCtrlNodes c' :=
        (by omega : 54 + rCap ≤ 888 + rCap).trans (Nat.le_mul_of_pos_right _ hpos)
      omega
    dsimp only [liftCompLen] at *; omega
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    rw [hfn] at hp hrL ⊢; omega
  | bind c k ihc ihk =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have := ihc hEnv hrL
    have := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    simp only [Nat.mul_add, Nat.mul_one]; omega
  | ite b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc hEnv hrL; have := ihd hEnv hrL
    rw [hfn, qFree_substExpr tbl hEnv b]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | caseOpt b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc hEnv hrL
    have := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    rw [hfn, qFree_substExpr tbl hEnv b]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | caseSum b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    rw [hfn, qFree_substExpr tbl hEnv b]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | sample s e =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have hms := hMapSamp s (substExpr envMap e)
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := I₁.smp.sTy s) rExpr) ≤ rCap := by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
    have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := I₁.smp.sTy s) rExpr)
    rw [liftExprLen_of_qFree _ _ _ (.var .zero) rfl] at hp
    simp only [hSt1 s, Bool.false_eq_true, ↓reduceDIte, hfn, qFree_substExpr tbl hEnv e, tightExprLen] at *; omega
  | query g e =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes, callBinaryComp]
    rw [liftCompLen_renameM]
    have hp := liftExprLen_pair_le tbl opL (fun g' => qL₂ (.inl g')) (substExpr envMap e) rExpr
    have := liftExprLen_substExpr_le tbl opL opW (fun g' => qL₁ (.inl g')) hEnv e
    have := hqImpl g
    rw [liftExprLen_of_qFree _ _ _ (.snd (.var .zero)) rfl,
      liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl]
    dsimp only [tightExprLen]; rw [hfn] at hp hrL ⊢; omega
  | iter _ e body ih =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    rw [hfn] at hp hrL ⊢; simp only [Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
  | foldM _ l z f ih =>
    dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
    have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap z) rExpr
    have := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero))) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    rw [hfn] at hp hrL ⊢; simp only [Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
  | @findM _ tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
      rw [liftExprLen_of_qFree _ _ _ .none rfl] at hp
      dsimp only [tightExprLen] at hp; simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.findM (K + 1) l p) hc0
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
        let accTy := Ty.prod (.opt tElem) rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ .none rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl,
          liftExprLen_of_qFree _ _ _ (.var (.succ (.succ .zero))) rfl]
        simp only [liftExprLen_of_qFree, qFree, tightExprLen, Bool.and_true, Bool.true_and, ↓reduceIte,
          Nat.mul_add, Nat.mul_one] at hp ⊢
        split_ifs <;> omega
  | @anyM _ tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
      rw [liftExprLen_of_qFree _ _ _ (.bool false) rfl] at hp
      dsimp only [tightExprLen] at hp; simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.anyM (K + 1) l p) hc0
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
        let accTy := Ty.prod .bool rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ (.bool false) rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl,
          liftExprLen_of_qFree _ _ _ (.var (.succ .zero)) rfl]
        simp only [qFree, tightExprLen, Bool.true_and, ↓reduceIte, Nat.mul_add, Nat.mul_one] at hp ⊢
        split_ifs <;> omega
  | @mapM _ tElem uElem K l f ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
      rw [liftExprLen_of_qFree _ _ _ .nil rfl] at hp
      dsimp only [tightExprLen] at hp; simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.mapM (K + 1) l f) hc0
      · dsimp only [liftCompLen, compVarCount, compCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
        let accTy := Ty.prod uElem.list rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ .nil rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var .zero)) rfl,
          liftExprLen_of_qFree _ _ _ .nil rfl]
        simp only [liftExprLen_of_qFree, qFree, tightExprLen, Bool.and_true, Bool.true_and, ↓reduceIte,
          Nat.mul_add, Nat.mul_one] at hp ⊢
        split_ifs <;> omega
  | @consumeFirstM _ tElem K l p mk ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compVarCount, compCtrlNodes]
      have hp := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) rExpr
      rw [liftExprLen_of_qFree _ _ _ (.pair (.bool false) .nil) rfl] at hp
      dsimp only [tightExprLen] at hp; simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.consumeFirstM (K + 1) l p mk) hc0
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
        let mk' := substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk
        let tailE : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list := .snd (.fst (.var (.succ (.succ .zero))))
        let stE : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy := .snd (.var .zero)
        have hmkP := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool true) (.cons mk' tailE)) stE
        have hmkP2 := liftExprLen_pair_le tbl opL (fun g => qL₂ (.inl g)) (.bool true) (.cons mk' tailE)
        have hmkC := liftExprLen_cons_le tbl opL (fun g => qL₂ (.inl g)) mk' tailE
        rw [hfn] at hp hrL hmkP hmkP2 hmkC ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hmk hp hrL hmkP hmkP2 hmkC ⊢
        rw [liftExprLen_of_qFree _ _ _ stE rfl] at hmkP
        rw [liftExprLen_of_qFree _ _ _ (.bool true) rfl] at hmkP2
        rw [liftExprLen_of_qFree _ _ _ tailE rfl] at hmkC
        rw [liftExprLen_of_qFree _ _ _ (.fst (.fst (.var (.succ .zero)))) rfl,
          liftExprLen_of_qFree _ _ _ (.fst (.var .zero)) rfl,
          liftExprLen_of_qFree _ _ _ (.snd (.fst (.var .zero))) rfl,
          liftExprLen_of_qFree _ _ _ .nil rfl]
        simp only [liftExprLen_of_qFree, qFree, tightExprLen, Bool.and_true, Bool.true_and, ↓reduceIte,
          Nat.mul_add, Nat.mul_one, mk', tailE, stE] at hp hmkP hmkP2 hmkC ⊢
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
  | ret e => dsimp only [substNoQueryComp, compOpW]; rw [exprOpW_substExpr_eq tbl opL opW hEnv e]
  | sample s e =>
    dsimp only [substNoQueryComp, compOpW]
    exact (hMapSamp s (substExpr envMap e)).trans (le_of_eq (exprOpW_substExpr_eq tbl opL opW hEnv e))
  | query _ _ => exfalso; simp [Comp.queries] at h0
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
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    cases n <;> (
      dsimp only [substNoQueryComp, compOpW, exprOpW]
      try rw [exprOpW_substExpr_eq tbl opL opW hEnv e]
      try have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega)
      omega)
  | foldM K l z _ ih =>
    cases K <;> (
      dsimp only [substNoQueryComp, compOpW, exprOpW]
      rw [exprOpW_substExpr_eq tbl opL opW hEnv l, exprOpW_substExpr_eq tbl opL opW hEnv z]
      try have := ih (smallEnvMap_liftEnv2 hEnv) (by simp [Comp.queries] at h0; omega)
      omega)
  | consumeFirstM K l _ mk ih =>
    cases K <;> (
      dsimp only [substNoQueryComp, compOpW, exprOpW]
      try rw [exprOpW_substExpr_eq tbl opL opW hEnv l, exprOpW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 hEnv) mk]
      try have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega)
      omega)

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
  | bind _ _ ihc ihk =>
    dsimp only [substQueryComp, compOpW, compQWeight, compCtrlNodes]
    have := ihc hEnv hrW
    have := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (Nat.zero_le _)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | ite b _ _ ihc ihd =>
    dsimp only [substQueryComp, compOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv b]
    have := ihc hEnv hrW; have := ihd hEnv hrW; simp only [Nat.add_mul, Nat.one_mul]; omega
  | caseOpt b _ _ ihc ihd =>
    dsimp only [substQueryComp, compOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv b]
    have := ihc hEnv hrW
    have := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | caseSum b _ _ ihc ihd =>
    dsimp only [substQueryComp, compOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv b]
    have := ihc (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [exprOpW_renameM]; exact hrW)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | sample s e =>
    dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes, exprWk1]
    have hms := hMapSamp s (substExpr envMap e)
    rw [exprOpW_substExpr_eq tbl opL opW hEnv e] at hms; rw [exprOpW_renameM]; omega
  | query g e =>
    dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes, callBinaryComp]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv e, compOpW_renameM]; omega
  | iter _ e _ ih =>
    dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv e]
    have := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (Nat.zero_le _)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | foldM _ l z _ ih =>
    dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]
    rw [exprOpW_substExpr_eq tbl opL opW hEnv l, exprOpW_substExpr_eq tbl opL opW hEnv z]
    have := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | @findM _ tElem K l _ ih =>
    cases K with
    | zero => dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · have hnq := compOpW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv _ hc0
        dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes, exprWk1] at hnq ⊢
        rw [exprOpW_renameM]; simp only [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        rw [exprOpW_substExpr_eq tbl opL opW hEnv l]
        have := ih (smallEnvMap_liftEnvPred2 (x := .prod (.opt tElem) rStTy) hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
        simp only [Nat.add_mul, Nat.one_mul]; omega
  | @anyM _ tElem K l _ ih =>
    cases K with
    | zero => dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · have hnq := compOpW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv _ hc0
        dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes, exprWk1] at hnq ⊢
        rw [exprOpW_renameM]; simp only [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        rw [exprOpW_substExpr_eq tbl opL opW hEnv l]
        have := ih (smallEnvMap_liftEnvPred2 (x := .prod .bool rStTy) hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
        simp only [Nat.add_mul, Nat.one_mul]; omega
  | @mapM _ tElem uElem K l _ ih =>
    cases K with
    | zero => dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · have hnq := compOpW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv _ hc0
        dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes, exprWk1] at hnq ⊢
        rw [exprOpW_renameM]; simp only [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        rw [exprOpW_substExpr_eq tbl opL opW hEnv l]
        have := ih (smallEnvMap_liftEnvPred2 (x := .prod uElem.list rStTy) hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
        simp only [Nat.add_mul, Nat.one_mul]; omega
  | @consumeFirstM _ tElem K l p mk ih =>
    cases K with
    | zero => dsimp only [substQueryComp, compOpW, exprOpW, compQWeight, compCtrlNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · have hnq := compOpW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.consumeFirstM (K + 1) l p mk) hc0
        dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes, exprWk1] at hnq ⊢
        rw [exprOpW_renameM]; simp only [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [compOpW, exprOpW, compQWeight, compCtrlNodes]
        let accTy := Ty.prod (.prod .bool tElem.list) rStTy
        rw [exprOpW_substExpr_eq tbl opL opW hEnv l,
          exprOpW_substExpr_eq tbl opL opW (smallEnvMap_liftEnvMk3 (y := .prod .bool rStTy) (x := accTy) hEnv) mk]
        have := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy)) (Nat.zero_le _)
        simp only [Nat.add_mul, Nat.one_mul]; omega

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
  | ret e => dsimp only [substNoQueryComp, compLitW]; rw [exprLitW_substExpr_eq tbl opL opW hEnv e]
  | sample s e =>
    dsimp only [substNoQueryComp, compLitW]
    exact (hMapSamp s (substExpr envMap e)).trans (le_of_eq (exprLitW_substExpr_eq tbl opL opW hEnv e))
  | query _ _ => exfalso; simp [Comp.queries] at h0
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
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    cases n <;> (
      dsimp only [substNoQueryComp, compLitW, exprLitW]
      try rw [exprLitW_substExpr_eq tbl opL opW hEnv e]
      try have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega)
      omega)
  | foldM K l z _ ih =>
    cases K <;> (
      dsimp only [substNoQueryComp, compLitW, exprLitW]
      rw [exprLitW_substExpr_eq tbl opL opW hEnv l, exprLitW_substExpr_eq tbl opL opW hEnv z]
      try have := ih (smallEnvMap_liftEnv2 hEnv) (by simp [Comp.queries] at h0; omega)
      omega)
  | consumeFirstM K l _ mk ih =>
    cases K <;> (
      dsimp only [substNoQueryComp, compLitW, exprLitW]
      try rw [exprLitW_substExpr_eq tbl opL opW hEnv l, exprLitW_substExpr_eq tbl opL opW (smallEnvMap_liftEnv1 hEnv) mk]
      try have := ih (smallEnvMap_liftEnv1 hEnv) (by simp [Comp.queries] at h0; omega)
      omega)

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
  | bind _ _ ihc ihk =>
    dsimp only [substQueryComp, compLitW, compQWeight, compCtrlNodes]
    have := ihc hEnv hrL
    have := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (Nat.zero_le _)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | ite b _ _ ihc ihd =>
    dsimp only [substQueryComp, compLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv b]
    have := ihc hEnv hrL; have := ihd hEnv hrL; simp only [Nat.add_mul, Nat.one_mul]; omega
  | caseOpt b _ _ ihc ihd =>
    dsimp only [substQueryComp, compLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv b]
    have := ihc hEnv hrL
    have := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | caseSum b _ _ ihc ihd =>
    dsimp only [substQueryComp, compLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv b]
    have := ihc (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [exprLitW_renameM]; exact hrL)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | sample s e =>
    dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes, exprWk1]
    have hms := hMapSamp s (substExpr envMap e)
    rw [exprLitW_substExpr_eq tbl opL opW hEnv e] at hms; rw [exprLitW_renameM]; omega
  | query g e =>
    dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes, callBinaryComp]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv e, compLitW_renameM']; omega
  | iter _ e _ ih =>
    dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv e]
    have := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (Nat.zero_le _)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | foldM _ l z _ ih =>
    dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]
    rw [exprLitW_substExpr_eq tbl opL opW hEnv l, exprLitW_substExpr_eq tbl opL opW hEnv z]
    have := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
    simp only [Nat.add_mul, Nat.one_mul]; omega
  | @findM _ tElem K l _ ih =>
    cases K with
    | zero => dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · have hnq := compLitW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv _ hc0
        dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes, exprWk1] at hnq ⊢
        rw [exprLitW_renameM]; simp only [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        rw [exprLitW_substExpr_eq tbl opL opW hEnv l]
        have := ih (smallEnvMap_liftEnvPred2 (x := .prod (.opt tElem) rStTy) hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
        simp only [Nat.add_mul, Nat.one_mul]; omega
  | @anyM _ tElem K l _ ih =>
    cases K with
    | zero => dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · have hnq := compLitW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv _ hc0
        dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes, exprWk1] at hnq ⊢
        rw [exprLitW_renameM]; simp only [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        rw [exprLitW_substExpr_eq tbl opL opW hEnv l]
        have := ih (smallEnvMap_liftEnvPred2 (x := .prod .bool rStTy) hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
        simp only [Nat.add_mul, Nat.one_mul]; omega
  | @mapM _ tElem uElem K l _ ih =>
    cases K with
    | zero => dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · have hnq := compLitW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv _ hc0
        dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes, exprWk1] at hnq ⊢
        rw [exprLitW_renameM]; simp only [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        rw [exprLitW_substExpr_eq tbl opL opW hEnv l]
        have := ih (smallEnvMap_liftEnvPred2 (x := .prod uElem.list rStTy) hEnv) (rExpr := .snd (.var (.succ .zero))) (Nat.zero_le _)
        simp only [Nat.add_mul, Nat.one_mul]; omega
  | @consumeFirstM _ tElem K l p mk ih =>
    cases K with
    | zero => dsimp only [substQueryComp, compLitW, exprLitW, compQWeight, compCtrlNodes]; simp only [Nat.add_mul, Nat.one_mul]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · have hnq := compLitW_substNoQueryComp_le tbl opL opW mapSamp hMapSamp hEnv (.consumeFirstM (K + 1) l p mk) hc0
        dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes, exprWk1] at hnq ⊢
        rw [exprLitW_renameM]; simp only [Nat.add_mul, Nat.one_mul]; omega
      · dsimp only [compLitW, exprLitW, compQWeight, compCtrlNodes]
        let accTy := Ty.prod (.prod .bool tElem.list) rStTy
        rw [exprLitW_substExpr_eq tbl opL opW hEnv l,
          exprLitW_substExpr_eq tbl opL opW (smallEnvMap_liftEnvMk3 (y := .prod .bool rStTy) (x := accTy) hEnv) mk]
        have := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy)) (Nat.zero_le _)
        simp only [Nat.add_mul, Nat.one_mul]; omega

end SubstQuery

end Computational.Proofs.WordRAM.Session.TightAdviceMacro
