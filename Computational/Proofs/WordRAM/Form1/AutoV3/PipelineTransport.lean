/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
-- proof-setup: allow-public-import (`IsInlOp`, `exprUnInl`, `compUnInl` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
-- proof-setup: allow-public-import (`costAtS` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.GenOKCAt
-- proof-setup: allow-public-import (`SimpleComp`, `NoSamples` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
-- proof-setup: allow-public-import (`AstCostSpec`, `astExprM`, `astCompM` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
-- proof-setup: allow-public-import (`WireQDom` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CanonQueries
-- proof-setup: allow-public-import (`compQFit` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (`SiteD`, `dynX` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.DynSites
-- proof-setup: allow-public-import (`compLitW`, `compNodes` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CodeSize
-- proof-setup: allow-public-import (`compOpW` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
-- proof-setup: allow-public-import (`Iface.addRest` in exported signatures)
public import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn

/-!
# Generic 5-Stage Lowering Pipeline Transport (`Form1/AutoV3/PipelineTransport`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL signature, operator
table, and interface.

Unifies static metric preservation and dynamic 4-in-1 semantic transport across the full 5-stage
lowering pipeline (`mapComp` → `reSampC` → `liftC` → `Comp.inlR` → `compUnInl`):

1. **§1. Cast, `gsupp`, & monotonicity primitives** (`castCompCtx_eq_self`, `valFitsW_castDen`,
   `mem_gsupp_pure_iff`, `mem_gsupp_bind_iff`, `gsupp_query_iff`, `exprOps_mono`, `compOps_mono`).
2. **§2. Universal static metric preservation across all 5 stages**:
   * `NoSamples`, `SimpleComp`, `.queries`, `astExprM` / `astCompM` (covering `compSize`,
     `compNodes`, `compLitW`, `compOpW`, `tightCompLen` simultaneously), `Comp.cost`, `Comp.size`,
     `pureEval?`, and `costAtS`.
3. **§3. Generic `SimplePipeline` 4-in-1 semantic transport**:
   * Packages any 5-stage pure-left lowering pipeline (`mapComp` → `reSampC` → `liftC` →
     `Comp.inlR` → `compUnInl`) and proves exact equivalence of `exprFitsW`, `exprWork`, `gsupp`,
     `compFitsW`, `compQFit`, `WireQDom`, `dynX`, `astCompM`, `SimpleComp`, `.queries`, `.cost`,
     `.size`, and `costAtS` once and for all.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var bits)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (IfaceHom OpsHom castComp castCompCtx castDen
  castDen_symm_castDen castExpr castExpr_cost castExpr_eval mapComp mapComp_cost mapComp_pureEval?
  mapComp_queries mapComp_size mapEnv mapExpr mapExpr_cost mapExpr_eval mapTy toVal)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_reSampC
  astExprM astExprM_reSamp)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (NoSamples SimpleComp inlR_simple_queries
  liftC_simple_queries liftE_eq_ret_of_exprOps qFree_of_exprOps reSampC_simple_queries)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW ansGuard compSize
  exprFitsW exprSize gsupp opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI size_reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl compUnInl_cost
  compUnInl_size exprUnInl exprUnInl_eval)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)

/-! ## §1. Cast, `gsupp`, & Monotonicity Primitives -/

section Primitives

theorem castCompCtx_eq_self {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (hΓ : Γ = Γ) (ht : t = t) (c : Comp O I Γ t) :
    castCompCtx hΓ ht c = c := by
  have e1 : hΓ = rfl := Subsingleton.elim _ _
  have e2 : ht = rfl := Subsingleton.elim _ _
  rw [e1, e2]; rfl

theorem castDen_symm_cancel {S : Sig} {t₁ t₂ : Ty S} (h : t₁ = t₂) (y : t₂.denote) :
    castDen h (castDen h.symm y) = y := by
  cases h; rfl

theorem valFitsW_castDen {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t₁ t₂ : Ty S} (ht : t₁ = t₂) (x : t₁.denote) :
    ValFitsW w enc t₂ (castDen ht x) ↔ ValFitsW w enc t₁ x := by
  cases ht; exact Iff.rfl

theorem exprOps_castExpr_iff {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps P (castExpr ht e) ↔ ExprOps P e := by
  cases ht; exact Iff.rfl

theorem exprOps_mono {S : Sig} {O : Ops S} {P Q : O.Op → Prop} (hPQ : ∀ o, P o → Q o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e → ExprOps Q e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_mono hPQ a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_mono hPQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h =>
      ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h =>
      ⟨exprOps_mono hPQ a h.1, exprOps_mono hPQ b h.2.1, exprOps_mono hPQ c h.2.2⟩

theorem compOps_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {P Q : O.Op → Prop} (hPQ : ∀ o, P o → Q o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps P c → CompOps Q c
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_mono hPQ e h
  | _, _, .bind c k, h => ⟨compOps_mono hPQ c h.1, compOps_mono hPQ k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_mono hPQ b h.1, compOps_mono hPQ c h.2.1, compOps_mono hPQ d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_mono hPQ e h.1, compOps_mono hPQ b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_mono hPQ l h.1, compOps_mono hPQ p h.2.1, exprOps_mono hPQ mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_mono hPQ l h.1, exprOps_mono hPQ z h.2.1, compOps_mono hPQ f h.2.2⟩

theorem exprUnInl_castExpr {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (ht : t₁ = t₂) (e : Expr (Ops.sum O₁ O₂) Γ t₁) (h : ExprOps IsInlOp (castExpr ht e)) :
    exprUnInl (castExpr ht e) h =
      castExpr ht (exprUnInl e ((exprOps_castExpr_iff ht e).1 h)) := by
  cases ht; rfl

theorem compUnInl_congr {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} {c₁ c₂ : Comp (Ops.sum O₁ O₂) I Γ t} (hc : c₁ = c₂)
    (h₁ : CompOps IsInlOp c₁) (h₂ : CompOps IsInlOp c₂) :
    compUnInl c₁ h₁ = compUnInl c₂ h₂ := by
  subst hc; rfl

theorem exprFitsW_castExpr_iff {S : Sig} {O : Ops S} {w : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (ht : t₁ = t₂) (e : Expr O Γ t₁) (ρ : Env Γ) :
    exprFitsW w enc (castExpr ht e) ρ ↔ exprFitsW w enc e ρ := by
  cases ht; exact Iff.rfl

theorem exprWork_castExpr {S : Sig} {O : Ops S} (opX : (o : O.Op) → (O.dom o).denote → Nat)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (e : Expr O Γ t₁) (ρ : Env Γ) :
    exprWork opX (castExpr ht e) ρ = exprWork opX e ρ := by
  cases ht; rfl

theorem astExprM_castExpr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sp : AstCostSpec S O I) {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (ht : t₁ = t₂) (e : Expr O Γ t₁) :
    astExprM sp (castExpr ht e) = astExprM sp e := by
  cases ht; rfl

theorem astCompM_castComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sp : AstCostSpec S O I) {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (ht : t₁ = t₂) (c : Comp O I Γ t₁) :
    astCompM sp (castComp ht c) = astCompM sp c := by
  cases ht; rfl

theorem simpleComp_castComp_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (c : Comp O I Γ t₁) :
    SimpleComp (castComp ht c) ↔ SimpleComp c := by
  cases ht; exact Iff.rfl

theorem noSamples_castComp_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (c : Comp O I Γ t₁) :
    NoSamples (castComp ht c) ↔ NoSamples c := by
  cases ht; exact Iff.rfl

theorem costAtS_castComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    costAtS (castComp ht c) ρ = costAtS c ρ := by
  cases ht; rfl

theorem wireEval_castComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    wireEval (castComp ht c) ρ = castDen ht <$> wireEval c ρ := by
  cases ht; exact (id_map _).symm

theorem mem_gsupp_castDen_map_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {t₁ t₂ : Ty S} (ht : t₁ = t₂)
    (oa : OracleComp (unifSpec + wireSpec I) t₁.denote) (y : t₂.denote) :
    y ∈ gsupp I A (castDen ht <$> oa) ↔ castDen ht.symm y ∈ gsupp I A oa := by
  cases ht; change y ∈ gsupp I A (id <$> oa) ↔ y ∈ gsupp I A oa; rw [id_map]

theorem compFitsW_castComp_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    compFitsW w enc A (castComp ht c) ρ ↔ compFitsW w enc A c ρ := by
  cases ht; exact Iff.rfl

theorem compQFit_castComp_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    compQFit A Q (castComp ht c) ρ ↔ compQFit A Q c ρ := by
  cases ht; exact Iff.rfl

theorem wireQDom_castDen_map_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {t₁ t₂ : Ty S} (ht : t₁ = t₂) (oa : OracleComp (unifSpec + wireSpec I) t₁.denote) :
    WireQDom I A Q (castDen ht <$> oa) ↔ WireQDom I A Q oa := by
  cases ht; change WireQDom I A Q (id <$> oa) ↔ WireQDom I A Q oa; rw [id_map]

theorem dynX_castComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (ht : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    dynX A W (castComp ht c) ρ = dynX A W c ρ := by
  cases ht; rfl

theorem mem_gsupp_pure_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α : Type} (a y : α) :
    y ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) ↔ y = a :=
  ⟨mem_gsupp_pure, fun h => by subst h; simp [gsupp]⟩

theorem mem_gsupp_bind_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (f : α → OracleComp (unifSpec + wireSpec I) β) (y : β) :
    y ∈ gsupp I A (oa >>= f) ↔ ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (f x) := by
  constructor
  · exact mem_gsupp_bind
  · rintro ⟨x, hx, hy⟩
    simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hx hy ⊢
    rw [mem_support_bind_iff]
    exact ⟨some x, hx, hy⟩

theorem gsupp_query_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote) :
    y ∈ gsupp I A (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩)) ↔ A g x y := by
  classical
  constructor
  · exact fun hy => gsupp_query_inr_subset A g x hy
  · intro hA
    show (some y : Option ((unifSpec + wireSpec I).Range (.inr ⟨g, x⟩))) ∈
      support (simulateQ (ansGuard I A)
        (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩))).run
    rw [simulateQ_HasQuery_query]
    simp only [ansGuard, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
      Option.elim_some, mem_support_bind_iff]
    let yR : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) := y
    have hmem : yR ∈ support
        (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩)) :
          OracleComp (unifSpec + wireSpec I) ((unifSpec + wireSpec I).Range (.inr ⟨g, x⟩))) := by
      rw [support_liftM]; exact ⟨yR, rfl⟩
    refine ⟨yR, hmem, ?_⟩
    rw [ite_eq_left hA]
    change (some y : Option (wireSpec I ⟨g, x⟩)) ∈ support (pure (some y))
    rw [support_pure]; exact Set.mem_singleton _

private theorem list_foldr_map_hom {α₁ α₂ β₁ β₂ : Type} (g : α₁ → α₂) (h : β₁ → β₂)
    (f₁ : α₁ → β₁ → β₁) (f₂ : α₂ → β₂ → β₂)
    (hf : ∀ x acc, f₂ (g x) (h acc) = h (f₁ x acc)) (z : β₁) :
    ∀ xs : List α₁, (xs.map g).foldr f₂ (h z) = h (xs.foldr f₁ z)
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.foldr_cons, list_foldr_map_hom g h f₁ f₂ hf z xs, hf]

private theorem foldrX_map_hom {α₁ α₂ β₁ β₂ : Type} (p : α₁ → α₂) (q : β₁ → β₂)
    (f₁ : α₁ → β₁ → β₁) (f₂ : α₂ → β₂ → β₂)
    (hf : ∀ x acc, f₂ (p x) (q acc) = q (f₁ x acc))
    (g₁ : α₁ → β₁ → Nat) (g₂ : α₂ → β₂ → Nat)
    (hg : ∀ x acc, g₂ (p x) (q acc) = g₁ x acc) :
    ∀ (xs : List α₁) (z : β₁), foldrX f₂ g₂ (xs.map p) (q z) = foldrX f₁ g₁ xs z
  | [], _ => rfl
  | x :: xs, z => by
      simp only [List.map_cons, foldrX, list_foldr_map_hom p q f₁ f₂ hf z xs, hg,
        foldrX_map_hom p q f₁ f₂ hf g₁ g₂ hg xs z]

private theorem option_elim_map_eq {α β γ : Type} {x : Option β} {y : Option α} {f : α → β}
    (h : x = y.map f) (n : γ) (s : β → γ) :
    Option.elim x n s = Option.elim y n (fun a => s (f a)) := by
  subst h; cases y <;> rfl

private theorem sum_elim_map_eq {α₁ α₂ β₁ β₂ γ : Type} {x : β₁ ⊕ β₂} {y : α₁ ⊕ α₂}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} (h : x = Sum.map f₁ f₂ y) (l : β₁ → γ) (r : β₂ → γ) :
    Sum.elim l r x = Sum.elim (fun a => l (f₁ a)) (fun b => r (f₂ b)) y := by
  subst h; cases y <;> rfl

end Primitives

/-! ## §2. Universal 5-Stage Preservation of `NoSamples`, `SimpleComp`, `astCompM`, `cost`, `size`, & `costAtS` -/

section StaticPreservation

theorem noSamples_mapComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      NoSamples c → NoSamples (mapComp H HI c)
  | _, _, .ret _, _ => trivial
  | _, _, .query _ _, _ => (noSamples_castComp_iff _ _).2 trivial
  | _, _, .sample _ _, h => nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨noSamples_mapComp H HI c h.1, noSamples_mapComp H HI k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      noSamples_mapComp H HI b h

theorem noSamples_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), NoSamples c → NoSamples (reSampC f c)
  | _, _, .ret _, _ | _, _, .query _ _, _ => trivial
  | _, _, .sample _ _, h => nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨noSamples_reSampC f c h.1, noSamples_reSampC f k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      noSamples_reSampC f b h

theorem noSamples_liftC_of_untabled {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (stbl : SampQTbl I To) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      NoSamples c → CompOps (fun o => tbl o = none) c → NoSamples (liftC I Emb tbl stbl c)
  | _, _, .ret e, _, ho => by
      simp only [liftC, liftE_eq_ret_of_exprOps Emb tbl stbl e ho]; trivial
  | _, _, .query _ e, _, ho => by
      simp only [liftC, qFree_of_exprOps tbl e ho, ↓reduceIte]; trivial
  | _, _, .sample _ _, h, _ => nomatch h
  | _, _, .bind c k, h, ho =>
      ⟨noSamples_liftC_of_untabled I Emb tbl stbl c h.1 ho.1,
       noSamples_liftC_of_untabled I Emb tbl stbl k h.2 ho.2⟩
  | _, _, .ite b c d, h, ho | _, _, .caseOpt b c d, h, ho | _, _, .caseSum b c d, h, ho => by
      simp only [liftC, qFree_of_exprOps tbl b ho.1, ↓reduceIte]
      exact ⟨noSamples_liftC_of_untabled I Emb tbl stbl c h.1 ho.2.1,
             noSamples_liftC_of_untabled I Emb tbl stbl d h.2 ho.2.2⟩
  | _, _, .iter _ e b, h, ho | _, _, .findM _ e b, h, ho | _, _, .anyM _ e b, h, ho
  | _, _, .mapM _ e b, h, ho => by
      simp only [liftC, qFree_of_exprOps tbl e ho.1, ↓reduceIte]
      exact noSamples_liftC_of_untabled I Emb tbl stbl b h ho.2
  | _, _, .consumeFirstM _ l p mk, h, ho => by
      simp only [liftC, qFree_of_exprOps tbl l ho.1, qFree_of_exprOps tbl mk ho.2.2,
        Bool.and_self, ↓reduceIte]
      exact noSamples_liftC_of_untabled I Emb tbl stbl p h ho.2.1
  | _, _, .foldM _ l z f, h, ho => by
      simp only [liftC, qFree_of_exprOps tbl l ho.1, qFree_of_exprOps tbl z ho.2.1,
        Bool.and_self, ↓reduceIte]
      exact noSamples_liftC_of_untabled I Emb tbl stbl f h ho.2.2

theorem noSamples_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), NoSamples c → NoSamples (Comp.inlR I Rt c)
  | _, _, .ret _, _ | _, _, .query _ _, _ => trivial
  | _, _, .sample _ _, h => nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨noSamples_inlR I Rt c h.1, noSamples_inlR I Rt k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      noSamples_inlR I Rt b h

theorem noSamples_compUnInl {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t) (ho : CompOps IsInlOp c),
      NoSamples c → NoSamples (compUnInl c ho)
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => trivial
  | _, _, .sample _ _, _, h => nomatch h
  | _, _, .bind c k, ho, h => ⟨noSamples_compUnInl c ho.1 h.1, noSamples_compUnInl k ho.2 h.2⟩
  | _, _, .ite _ c d, ho, h | _, _, .caseOpt _ c d, ho, h | _, _, .caseSum _ c d, ho, h =>
      ⟨noSamples_compUnInl c ho.2.1 h.1, noSamples_compUnInl d ho.2.2 h.2⟩
  | _, _, .iter _ _ b, ho, h | _, _, .findM _ _ b, ho, h | _, _, .anyM _ _ b, ho, h
  | _, _, .mapM _ _ b, ho, h => noSamples_compUnInl b ho.2 h
  | _, _, .consumeFirstM _ _ b _, ho, h => noSamples_compUnInl b ho.2.1 h
  | _, _, .foldM _ _ _ b, ho, h => noSamples_compUnInl b ho.2.2 h

theorem mapComp_simple_queries {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t), SimpleComp c →
      SimpleComp (mapComp H HI c) ∧
      (mapComp H HI c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _, _ => ⟨trivial, rfl⟩
  | _, _, .query _ _, _ => ⟨(simpleComp_castComp_iff _ _).2 trivial, by simp [mapComp, Comp.queries]⟩
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      obtain ⟨sc, qc⟩ := mapComp_simple_queries H HI c h.1
      obtain ⟨sk, qk⟩ := mapComp_simple_queries H HI k h.2
      exact ⟨⟨sc, sk⟩, by simp only [mapComp, Comp.queries, qc, qk]⟩
  | _, _, .sample _ _, h | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h | _, _, .anyM _ _ _, h
  | _, _, .mapM _ _ _, h | _, _, .consumeFirstM _ _ _ _, h | _, _, .foldM _ _ _ _, h => nomatch h

theorem compUnInl_simple_queries {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t) (ho : CompOps IsInlOp c),
      SimpleComp c →
      SimpleComp (compUnInl c ho) ∧
      (compUnInl c ho).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => ⟨trivial, rfl⟩
  | _, _, .bind c k, ho, h => by
      obtain ⟨sc, qc⟩ := compUnInl_simple_queries c ho.1 h.1
      obtain ⟨sk, qk⟩ := compUnInl_simple_queries k ho.2 h.2
      exact ⟨⟨sc, sk⟩, by simp only [compUnInl, Comp.queries, qc, qk]⟩
  | _, _, .ite _ c d, ho, h | _, _, .caseOpt _ c d, ho, h | _, _, .caseSum _ c d, ho, h => by
      obtain ⟨sc, qc⟩ := compUnInl_simple_queries c ho.2.1 h.1
      obtain ⟨sd, qd⟩ := compUnInl_simple_queries d ho.2.2 h.2
      exact ⟨⟨sc, sd⟩, by simp only [compUnInl, Comp.queries, qc, qd]⟩
  | _, _, .sample _ _, _, h | _, _, .iter _ _ _, _, h | _, _, .findM _ _ _, _, h
  | _, _, .anyM _ _ _, _, h | _, _, .mapM _ _ _, _, h | _, _, .consumeFirstM _ _ _ _, _, h
  | _, _, .foldM _ _ _ _, _, h => nomatch h

/-! ### §2a. Universal Additive AST Metric (`AstCostSpec`) Preservation Across All 5 Stages -/

@[expose] def pullSpecHom {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (sp : AstCostSpec S₂ O₂ I₂) : AstCostSpec S₁ O₁ I₁ :=
  { sp with
    cOp := fun o => sp.cOp (H.fOp o)
    cSample := fun s => sp.cSample (HI.fSamp s)
    cQuery := fun g => sp.cQuery (HI.fTag g) }

@[expose] def pullSpecWithOpQ {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (stbl : SampQTbl I To)
    (sp : AstCostSpec S O (withOpQ I Emb tbl stbl)) : AstCostSpec S O I :=
  { sp with cSample := fun _ => 0, cQuery := fun g => sp.cQuery (.inr (.inr g)) }

@[expose] def pullSpecInlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (sp : AstCostSpec S O (Iface.addRest I Rt)) :
    AstCostSpec S O I :=
  { sp with cQuery := fun g => sp.cQuery (.inl g) }

@[expose] def pullSpecInlOp {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sp : AstCostSpec S O₁ I) : AstCostSpec S (Ops.sum O₁ O₂) I :=
  { sp with cOp := fun o => match o with | .inl o₁ => sp.cOp o₁ | .inr _ => 0 }

theorem astExprM_mapExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (sp : AstCostSpec S₂ O₂ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      astExprM sp (mapExpr H e) = astExprM (pullSpecHom H HI sp) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [mapExpr]; rw [astExprM_castExpr]; dsimp only [astExprM]
      rw [astExprM_castExpr, astExprM_mapExpr H HI sp a]; rfl
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [mapExpr, astExprM]; rw [astExprM_mapExpr H HI sp a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [mapExpr, astExprM]
      rw [astExprM_mapExpr H HI sp a, astExprM_mapExpr H HI sp b]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [mapExpr, astExprM]
      rw [astExprM_mapExpr H HI sp c, astExprM_mapExpr H HI sp a, astExprM_mapExpr H HI sp b]; rfl

theorem astCompM_mapComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (sp : AstCostSpec S₂ O₂ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      astCompM sp (mapComp H HI c) = astCompM (pullSpecHom H HI sp) c
  | _, _, .ret e => by dsimp only [mapComp, astCompM]; rw [astExprM_mapExpr H HI sp e]; rfl
  | _, _, .bind c k => by
      dsimp only [mapComp, astCompM]
      rw [astCompM_mapComp H HI sp c, astCompM_mapComp H HI sp k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [mapComp, astCompM]
      rw [astExprM_mapExpr H HI sp b, astCompM_mapComp H HI sp c, astCompM_mapComp H HI sp d]; rfl
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [mapComp]; rw [astCompM_castComp]; dsimp only [astCompM]
      rw [astExprM_castExpr, astExprM_mapExpr H HI sp e]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [mapComp, astCompM]
      rw [astExprM_mapExpr H HI sp e, astCompM_mapComp H HI sp b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [mapComp, astCompM]
      rw [astExprM_mapExpr H HI sp l, astCompM_mapComp H HI sp p, astExprM_mapExpr H HI sp mk]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [mapComp, astCompM]
      rw [astExprM_mapExpr H HI sp l, astExprM_mapExpr H HI sp z, astCompM_mapComp H HI sp f]; rfl

theorem astExprM_pullWithOpQ {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (stbl : SampQTbl I To) (sp : AstCostSpec S O (withOpQ I Emb tbl stbl)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM sp e = astExprM (pullSpecWithOpQ I Emb tbl stbl sp) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [astExprM]; rw [astExprM_pullWithOpQ I Emb tbl stbl sp a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM]
      rw [astExprM_pullWithOpQ I Emb tbl stbl sp a, astExprM_pullWithOpQ I Emb tbl stbl sp b]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM]
      rw [astExprM_pullWithOpQ I Emb tbl stbl sp c, astExprM_pullWithOpQ I Emb tbl stbl sp a,
        astExprM_pullWithOpQ I Emb tbl stbl sp b]; rfl

theorem astCompM_liftC_of_untabled_noSamples {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (stbl : SampQTbl I To) (sp : AstCostSpec S O (withOpQ I Emb tbl stbl)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      NoSamples c → CompOps (fun o => tbl o = none) c →
      astCompM sp (liftC I Emb tbl stbl c) = astCompM (pullSpecWithOpQ I Emb tbl stbl sp) c
  | _, _, .ret e, _, ho => by
      simp only [liftC, liftE_eq_ret_of_exprOps Emb tbl stbl e ho, astCompM]
      rw [astExprM_pullWithOpQ I Emb tbl stbl sp e]; rfl
  | _, _, .query _ e, _, ho => by
      simp only [liftC, qFree_of_exprOps tbl e ho, ↓reduceIte, astCompM]
      exact congrArg (sp.cQuery _ + ·) (astExprM_pullWithOpQ I Emb tbl stbl sp e)
  | _, _, .sample _ _, h, _ => nomatch h
  | _, _, .bind c k, h, ho => by
      dsimp only [liftC, astCompM]
      rw [astCompM_liftC_of_untabled_noSamples I Emb tbl stbl sp c h.1 ho.1,
        astCompM_liftC_of_untabled_noSamples I Emb tbl stbl sp k h.2 ho.2]; rfl
  | _, _, .ite b c d, h, ho | _, _, .caseOpt b c d, h, ho | _, _, .caseSum b c d, h, ho => by
      simp only [liftC, qFree_of_exprOps tbl b ho.1, ↓reduceIte, astCompM]
      rw [astExprM_pullWithOpQ I Emb tbl stbl sp b,
        astCompM_liftC_of_untabled_noSamples I Emb tbl stbl sp c h.1 ho.2.1,
        astCompM_liftC_of_untabled_noSamples I Emb tbl stbl sp d h.2 ho.2.2]; rfl
  | _, _, .iter _ e b, h, ho | _, _, .findM _ e b, h, ho | _, _, .anyM _ e b, h, ho
  | _, _, .mapM _ e b, h, ho => by
      simp only [liftC, qFree_of_exprOps tbl e ho.1, ↓reduceIte, astCompM]
      rw [astExprM_pullWithOpQ I Emb tbl stbl sp e,
        astCompM_liftC_of_untabled_noSamples I Emb tbl stbl sp b h ho.2]; rfl
  | _, _, .consumeFirstM _ l p mk, h, ho => by
      simp only [liftC, qFree_of_exprOps tbl l ho.1, qFree_of_exprOps tbl mk ho.2.2,
        Bool.and_self, ↓reduceIte, astCompM]
      rw [astExprM_pullWithOpQ I Emb tbl stbl sp l,
        astCompM_liftC_of_untabled_noSamples I Emb tbl stbl sp p h ho.2.1,
        astExprM_pullWithOpQ I Emb tbl stbl sp mk]; rfl
  | _, _, .foldM _ l z f, h, ho => by
      simp only [liftC, qFree_of_exprOps tbl l ho.1, qFree_of_exprOps tbl z ho.2.1,
        Bool.and_self, ↓reduceIte, astCompM]
      rw [astExprM_pullWithOpQ I Emb tbl stbl sp l,
        astExprM_pullWithOpQ I Emb tbl stbl sp z,
        astCompM_liftC_of_untabled_noSamples I Emb tbl stbl sp f h ho.2.2]; rfl

theorem astExprM_pullInlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (sp : AstCostSpec S O (Iface.addRest I Rt)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM sp e = astExprM (pullSpecInlR I Rt sp) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [astExprM]; rw [astExprM_pullInlR I Rt sp a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM]; rw [astExprM_pullInlR I Rt sp a, astExprM_pullInlR I Rt sp b]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM]
      rw [astExprM_pullInlR I Rt sp c, astExprM_pullInlR I Rt sp a, astExprM_pullInlR I Rt sp b]; rfl

theorem astCompM_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (sp : AstCostSpec S O (Iface.addRest I Rt)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM sp (Comp.inlR I Rt c) = astCompM (pullSpecInlR I Rt sp) c
  | _, _, .ret e => by
      dsimp only [Comp.inlR, astCompM]
      exact congrArg (sp.cRet + ·) (astExprM_pullInlR I Rt sp e)
  | _, _, .sample _ e => by
      dsimp only [Comp.inlR, astCompM]
      exact congrArg (sp.cSample _ + ·) (astExprM_pullInlR I Rt sp e)
  | _, _, .query _ e => by
      dsimp only [Comp.inlR, astCompM]
      exact congrArg (sp.cQuery _ + ·) (astExprM_pullInlR I Rt sp e)
  | _, _, .bind c k => by
      dsimp only [Comp.inlR, astCompM]
      rw [astCompM_inlR I Rt sp c, astCompM_inlR I Rt sp k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [Comp.inlR, astCompM]
      rw [astExprM_pullInlR I Rt sp b, astCompM_inlR I Rt sp c, astCompM_inlR I Rt sp d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [Comp.inlR, astCompM]
      rw [astExprM_pullInlR I Rt sp e, astCompM_inlR I Rt sp b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [Comp.inlR, astCompM]
      rw [astExprM_pullInlR I Rt sp l, astCompM_inlR I Rt sp p, astExprM_pullInlR I Rt sp mk]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [Comp.inlR, astCompM]
      rw [astExprM_pullInlR I Rt sp l, astExprM_pullInlR I Rt sp z, astCompM_inlR I Rt sp f]; rfl

theorem astExprM_exprUnInl {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sp : AstCostSpec S O₁ I) {Γ : List (Ty S)} {t : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ t)
    (ho : ExprOps IsInlOp e) :
    astExprM sp (exprUnInl e ho) = astExprM (pullSpecInlOp (O₂ := O₂) sp) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      rcases o with o₁ | o₂
      · dsimp only [exprUnInl, astExprM]
        exact congrArg (sp.cOp o₁ + ·) (iha ho.2)
      · exact nomatch ho.1
  | not _ iha | fst _ iha | snd _ iha | inl _ iha | inr _ iha | some _ iha | len _ iha
  | tconst _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha =>
      dsimp only [exprUnInl, astExprM]; rw [iha ho]; rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      dsimp only [exprUnInl, astExprM]; rw [iha ho.1, ihb ho.2]; rfl
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb | foldrB _ _ _ _ ihc iha ihb =>
      dsimp only [exprUnInl, astExprM]; rw [ihc ho.1, iha ho.2.1, ihb ho.2.2]; rfl

theorem astCompM_compUnInl {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sp : AstCostSpec S O₁ I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t) (ho : CompOps IsInlOp c),
      astCompM sp (compUnInl c ho) = astCompM (pullSpecInlOp (O₂ := O₂) sp) c
  | _, _, .ret e, ho | _, _, .sample _ e, ho | _, _, .query _ e, ho => by
      dsimp only [compUnInl, astCompM]; rw [astExprM_exprUnInl sp e ho]; rfl
  | _, _, .bind c k, ho => by
      dsimp only [compUnInl, astCompM]
      rw [astCompM_compUnInl sp c ho.1, astCompM_compUnInl sp k ho.2]; rfl
  | _, _, .ite b c d, ho | _, _, .caseOpt b c d, ho | _, _, .caseSum b c d, ho => by
      dsimp only [compUnInl, astCompM]
      rw [astExprM_exprUnInl sp b ho.1, astCompM_compUnInl sp c ho.2.1,
        astCompM_compUnInl sp d ho.2.2]; rfl
  | _, _, .iter _ e b, ho | _, _, .findM _ e b, ho | _, _, .anyM _ e b, ho
  | _, _, .mapM _ e b, ho => by
      dsimp only [compUnInl, astCompM]
      rw [astExprM_exprUnInl sp e ho.1, astCompM_compUnInl sp b ho.2]; rfl
  | _, _, .consumeFirstM _ l p mk, ho => by
      dsimp only [compUnInl, astCompM]
      rw [astExprM_exprUnInl sp l ho.1, astCompM_compUnInl sp p ho.2.1,
        astExprM_exprUnInl sp mk ho.2.2]; rfl
  | _, _, .foldM _ l z f, ho => by
      dsimp only [compUnInl, astCompM]
      rw [astExprM_exprUnInl sp l ho.1, astExprM_exprUnInl sp z ho.2.1,
        astCompM_compUnInl sp f ho.2.2]; rfl

private theorem astExprM_with_op_sample_query {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} (sp : AstCostSpec S O I)
    (fOp : O.Op → Nat) (fSamp : I.smp.Samp → Nat) (fQ : I.Tag → Nat)
    (hOp : ∀ o, P o → fOp o = sp.cOp o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e →
      astExprM { sp with cOp := fOp, cSample := fSamp, cQuery := fQ } e = astExprM sp e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, he => by
      dsimp only [astExprM]
      rw [hOp o he.1, astExprM_with_op_sample_query sp fOp fSamp fQ hOp a he.2]
  | _, _, .not a, he | _, _, .fst a, he | _, _, .snd a, he | _, _, .inl a, he
  | _, _, .inr a, he | _, _, .some a, he | _, _, .len a, he | _, _, .tconst a, he
  | _, _, .mulK _ a, he | _, _, .divK _ a, he | _, _, .modK _ a, he => by
      dsimp only [astExprM]
      rw [astExprM_with_op_sample_query sp fOp fSamp fQ hOp a he]
  | _, _, .add a b, he | _, _, .sub a b, he | _, _, .lt a b, he | _, _, .eqN a b, he
  | _, _, .and a b, he | _, _, .pair a b, he | _, _, .cons a b, he | _, _, .take a b, he
  | _, _, .tget a b, he | _, _, .letE a b, he | _, _, .appendL _ a b, he
  | _, _, .findB _ a b, he | _, _, .anyB _ a b, he | _, _, .mapB _ a b, he => by
      dsimp only [astExprM]
      rw [astExprM_with_op_sample_query sp fOp fSamp fQ hOp a he.1,
        astExprM_with_op_sample_query sp fOp fSamp fQ hOp b he.2]
  | _, _, .ite c a b, he | _, _, .caseOpt c a b, he | _, _, .caseSum c a b, he
  | _, _, .tset c a b, he | _, _, .foldrB _ c a b, he => by
      dsimp only [astExprM]
      rw [astExprM_with_op_sample_query sp fOp fSamp fQ hOp c he.1,
        astExprM_with_op_sample_query sp fOp fSamp fQ hOp a he.2.1,
        astExprM_with_op_sample_query sp fOp fSamp fQ hOp b he.2.2]

private theorem astCompM_with_op_sample_query {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} (sp : AstCostSpec S O I)
    (fOp : O.Op → Nat) (fSamp : I.smp.Samp → Nat) (fQ : I.Tag → Nat)
    (hOp : ∀ o, P o → fOp o = sp.cOp o) (hQ : ∀ g, fQ g = sp.cQuery g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), NoSamples c → CompOps P c →
      astCompM { sp with cOp := fOp, cSample := fSamp, cQuery := fQ } c = astCompM sp c
  | _, _, .ret e, _, ho => by
      dsimp only [astCompM]
      rw [astExprM_with_op_sample_query sp fOp fSamp fQ hOp e ho]
  | _, _, .sample _ _, hns, _ => nomatch hns
  | _, _, .query g e, _, ho => by
      dsimp only [astCompM]
      rw [hQ g, astExprM_with_op_sample_query sp fOp fSamp fQ hOp e ho]
  | _, _, .bind c k, hns, ho => by
      dsimp only [astCompM]
      rw [astCompM_with_op_sample_query sp fOp fSamp fQ hOp hQ c hns.1 ho.1,
        astCompM_with_op_sample_query sp fOp fSamp fQ hOp hQ k hns.2 ho.2]
  | _, _, .ite b c d, hns, ho | _, _, .caseOpt b c d, hns, ho | _, _, .caseSum b c d, hns, ho => by
      dsimp only [astCompM]
      rw [astExprM_with_op_sample_query sp fOp fSamp fQ hOp b ho.1,
        astCompM_with_op_sample_query sp fOp fSamp fQ hOp hQ c hns.1 ho.2.1,
        astCompM_with_op_sample_query sp fOp fSamp fQ hOp hQ d hns.2 ho.2.2]
  | _, _, .iter _ e b, hns, ho | _, _, .findM _ e b, hns, ho | _, _, .anyM _ e b, hns, ho
  | _, _, .mapM _ e b, hns, ho => by
      dsimp only [astCompM]
      rw [astExprM_with_op_sample_query sp fOp fSamp fQ hOp e ho.1,
        astCompM_with_op_sample_query sp fOp fSamp fQ hOp hQ b hns ho.2]
  | _, _, .consumeFirstM _ l p mk, hns, ho => by
      dsimp only [astCompM]
      rw [astExprM_with_op_sample_query sp fOp fSamp fQ hOp l ho.1,
        astCompM_with_op_sample_query sp fOp fSamp fQ hOp hQ p hns ho.2.1,
        astExprM_with_op_sample_query sp fOp fSamp fQ hOp mk ho.2.2]
  | _, _, .foldM _ l z f, hns, ho => by
      dsimp only [astCompM]
      rw [astExprM_with_op_sample_query sp fOp fSamp fQ hOp l ho.1,
        astExprM_with_op_sample_query sp fOp fSamp fQ hOp z ho.2.1,
        astCompM_with_op_sample_query sp fOp fSamp fQ hOp hQ f hns ho.2.2]

theorem astCompM_congr_noSamples_ops {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} {sp₁ sp₂ : AstCostSpec S O I}
    (hRest : sp₁ = { sp₂ with cOp := sp₁.cOp, cSample := sp₁.cSample, cQuery := sp₁.cQuery })
    (hOp : ∀ o, P o → sp₁.cOp o = sp₂.cOp o) (hQ : ∀ g, sp₁.cQuery g = sp₂.cQuery g)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hns : NoSamples c) (ho : CompOps P c) :
    astCompM sp₁ c = astCompM sp₂ c := by
  rw [hRest]
  exact astCompM_with_op_sample_query sp₂ sp₁.cOp sp₁.cSample sp₁.cQuery hOp hQ c hns ho

/-! ### §2b. Standard `AstCostSpec` Instances (`compSize`, `compNodes`, `compOpW`, `compLitW`) -/

@[expose] def compSizeSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := fun n => 1 + bits n; cOp := fun _ => 1
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cNone := 1; cNil := 1
  cMulK := fun k => 1 + bits k; cDivK := fun k => 1 + bits k; cModK := fun k => 1 + bits k
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1; cTake := 1
  cTget := 1; cLetE := 1
  cAppendL := fun k => 1 + bits k; cFindB := fun k => 1 + bits k; cAnyB := fun k => 1 + bits k
  cMapB := fun k => 1 + bits k; cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 1
  cFoldrB := fun k => 1 + bits k
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := fun _ => 1; cQuery := fun _ => 1
  cIter := fun k => 1 + bits k; cFindM := fun k => 1 + bits k; cAnyM := fun k => 1 + bits k
  cMapM := fun k => 1 + bits k; cConsumeFirstM := fun k => 1 + bits k; cFoldM := fun k => 1 + bits k

theorem astExprM_compSizeSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (compSizeSpec (O := O) I) e = exprSize e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [astExprM, exprSize]; rw [astExprM_compSizeSpec I a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM, exprSize]
      rw [astExprM_compSizeSpec I a, astExprM_compSizeSpec I b]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM, exprSize]
      rw [astExprM_compSizeSpec I c, astExprM_compSizeSpec I a, astExprM_compSizeSpec I b]; rfl

theorem astCompM_compSizeSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (compSizeSpec (O := O) I) c = compSize c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [astCompM, compSize]; rw [astExprM_compSizeSpec I e]; rfl
  | _, _, .bind c k => by
      dsimp only [astCompM, compSize]
      rw [astCompM_compSizeSpec I c, astCompM_compSizeSpec I k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [astCompM, compSize]
      rw [astExprM_compSizeSpec I b, astCompM_compSizeSpec I c, astCompM_compSizeSpec I d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [astCompM, compSize]
      rw [astExprM_compSizeSpec I e, astCompM_compSizeSpec I b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [astCompM, compSize]
      rw [astExprM_compSizeSpec I l, astCompM_compSizeSpec I p, astExprM_compSizeSpec I mk]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [astCompM, compSize]
      rw [astExprM_compSizeSpec I l, astExprM_compSizeSpec I z, astCompM_compSizeSpec I f]; rfl

@[expose] def compNodesSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := fun _ => 1; cOp := fun _ => 1
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cNone := 1; cNil := 1; cMulK := fun _ => 1; cDivK := fun _ => 1; cModK := fun _ => 1
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1; cTake := 1
  cTget := 1; cLetE := 1; cAppendL := fun _ => 1; cFindB := fun _ => 1; cAnyB := fun _ => 1
  cMapB := fun _ => 1; cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 1; cFoldrB := fun _ => 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := fun _ => 1; cQuery := fun _ => 1
  cIter := fun _ => 1; cFindM := fun _ => 1; cAnyM := fun _ => 1; cMapM := fun _ => 1
  cConsumeFirstM := fun _ => 1; cFoldM := fun _ => 1

theorem astExprM_compNodesSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (compNodesSpec (O := O) I) e = exprNodes e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [astExprM, exprNodes]; rw [astExprM_compNodesSpec I a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM, exprNodes]
      rw [astExprM_compNodesSpec I a, astExprM_compNodesSpec I b]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM, exprNodes]
      rw [astExprM_compNodesSpec I c, astExprM_compNodesSpec I a, astExprM_compNodesSpec I b]; rfl

theorem astCompM_compNodesSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (compNodesSpec (O := O) I) c = compNodes c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [astCompM, compNodes]; rw [astExprM_compNodesSpec I e]; rfl
  | _, _, .bind c k => by
      dsimp only [astCompM, compNodes]
      rw [astCompM_compNodesSpec I c, astCompM_compNodesSpec I k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [astCompM, compNodes]
      rw [astExprM_compNodesSpec I b, astCompM_compNodesSpec I c, astCompM_compNodesSpec I d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [astCompM, compNodes]
      rw [astExprM_compNodesSpec I e, astCompM_compNodesSpec I b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [astCompM, compNodes]
      rw [astExprM_compNodesSpec I l, astCompM_compNodesSpec I p, astExprM_compNodesSpec I mk]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [astCompM, compNodes]
      rw [astExprM_compNodesSpec I l, astExprM_compNodesSpec I z, astCompM_compNodesSpec I f]; rfl

@[expose] def compOpWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) : AstCostSpec S O I where
  cOp := opW

theorem astExprM_compOpWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (compOpWSpec I opW) e = exprOpW opW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [astExprM, exprOpW]; rw [astExprM_compOpWSpec I opW a]; rfl
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [astExprM, exprOpW]; rw [astExprM_compOpWSpec I opW a]; exact Nat.zero_add _
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM, exprOpW]
      rw [astExprM_compOpWSpec I opW a, astExprM_compOpWSpec I opW b]
      exact congrArg (· + exprOpW opW b) (Nat.zero_add _)
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM, exprOpW]
      rw [astExprM_compOpWSpec I opW c, astExprM_compOpWSpec I opW a, astExprM_compOpWSpec I opW b]
      exact congrArg (· + exprOpW opW a + exprOpW opW b) (Nat.zero_add _)

theorem astCompM_compOpWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (compOpWSpec I opW) c = compOpW opW c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [astCompM, compOpW]; rw [astExprM_compOpWSpec I opW e]; exact Nat.zero_add _
  | _, _, .bind c k => by
      dsimp only [astCompM, compOpW]
      rw [astCompM_compOpWSpec I opW c, astCompM_compOpWSpec I opW k]
      exact congrArg (· + compOpW opW k) (Nat.zero_add _)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [astCompM, compOpW]
      rw [astExprM_compOpWSpec I opW b, astCompM_compOpWSpec I opW c, astCompM_compOpWSpec I opW d]
      exact congrArg (· + compOpW opW c + compOpW opW d) (Nat.zero_add _)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [astCompM, compOpW]
      rw [astExprM_compOpWSpec I opW e, astCompM_compOpWSpec I opW b]
      exact congrArg (· + compOpW opW b) (Nat.zero_add _)
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [astCompM, compOpW]
      rw [astExprM_compOpWSpec I opW l, astCompM_compOpWSpec I opW p, astExprM_compOpWSpec I opW mk]
      exact congrArg (· + compOpW opW p + exprOpW opW mk) (Nat.zero_add _)
  | _, _, .foldM _ l z f => by
      dsimp only [astCompM, compOpW]
      rw [astExprM_compOpWSpec I opW l, astExprM_compOpWSpec I opW z, astCompM_compOpWSpec I opW f]
      exact congrArg (· + exprOpW opW z + compOpW opW f) (Nat.zero_add _)

@[expose] def compLitWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cNat := fun k => 2 * bits k + 2; cMulK := fun k => 2 * bits k + 2
  cDivK := fun k => 2 * bits k + 2; cModK := fun k => 2 * bits k + 2
  cAppendL := fun k => 2 * bits k + 2; cFindB := fun k => 2 * bits k + 2
  cAnyB := fun k => 2 * bits k + 2; cMapB := fun k => 2 * bits k + 2
  cFoldrB := fun k => 2 * bits k + 2
  cIter := fun k => 2 * bits k + 2; cFindM := fun k => 2 * bits k + 2
  cAnyM := fun k => 2 * bits k + 2; cMapM := fun k => 2 * bits k + 2
  cConsumeFirstM := fun k => 2 * bits k + 2; cFoldM := fun k => 2 * bits k + 2

theorem astExprM_compLitWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (compLitWSpec (O := O) I) e = exprLitW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [astExprM, exprLitW]; rw [astExprM_compLitWSpec I a]; rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      dsimp only [astExprM, exprLitW]; rw [astExprM_compLitWSpec I a]; exact Nat.zero_add _
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM, exprLitW]
      rw [astExprM_compLitWSpec I a, astExprM_compLitWSpec I b]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b => by
      dsimp only [astExprM, exprLitW]
      rw [astExprM_compLitWSpec I a, astExprM_compLitWSpec I b]
      exact congrArg (· + exprLitW b) (Nat.zero_add _)
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM, exprLitW]
      rw [astExprM_compLitWSpec I c, astExprM_compLitWSpec I a, astExprM_compLitWSpec I b]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b => by
      dsimp only [astExprM, exprLitW]
      rw [astExprM_compLitWSpec I c, astExprM_compLitWSpec I a, astExprM_compLitWSpec I b]
      exact congrArg (· + exprLitW a + exprLitW b) (Nat.zero_add _)

theorem astCompM_compLitWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (compLitWSpec (O := O) I) c = compLitW c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [astCompM, compLitW]; rw [astExprM_compLitWSpec I e]; exact Nat.zero_add _
  | _, _, .bind c k => by
      dsimp only [astCompM, compLitW]
      rw [astCompM_compLitWSpec I c, astCompM_compLitWSpec I k]
      exact congrArg (· + compLitW k) (Nat.zero_add _)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [astCompM, compLitW]
      rw [astExprM_compLitWSpec I b, astCompM_compLitWSpec I c, astCompM_compLitWSpec I d]
      exact congrArg (· + compLitW c + compLitW d) (Nat.zero_add _)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [astCompM, compLitW]
      rw [astExprM_compLitWSpec I e, astCompM_compLitWSpec I b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [astCompM, compLitW]
      rw [astExprM_compLitWSpec I l, astCompM_compLitWSpec I p, astExprM_compLitWSpec I mk]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [astCompM, compLitW]
      rw [astExprM_compLitWSpec I l, astExprM_compLitWSpec I z, astCompM_compLitWSpec I f]; rfl

/-! ### §2c. `Comp.cost`, `Comp.size`, `pureEval?`, & `costAtS` Preservation Across All 5 Stages -/

theorem mapComp_costAtS {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ) :
    costAtS (mapComp H HI c) (mapEnv H.fSort H.toDen ρ) = costAtS c ρ := by
  induction c with
  | ret e => simp only [mapComp, costAtS, mapExpr_cost H e]
  | bind c k ihc ihk =>
      simp only [mapComp, costAtS, mapComp_pureEval? H HI c ρ, mapComp_cost H HI k, ihc ρ]
      cases c.pureEval? ρ with
      | none => rfl
      | some x => exact congrArg (fun m => costAtS c ρ + m + 1) (ihk (.cons x ρ))
  | ite b c d ihc ihd =>
      simp only [mapComp, costAtS, mapExpr_eval H b ρ, mapExpr_cost H b]
      change b.cost + (if b.eval ρ then _ else _) + 1 = _
      split_ifs <;> [rw [ihc ρ]; rw [ihd ρ]]
  | caseOpt e n s ihn ihs =>
      simp only [mapComp, costAtS, mapExpr_eval H e ρ, mapExpr_cost H e]
      cases e.eval ρ with
      | none => exact congrArg (fun m => e.cost + m + 1) (ihn ρ)
      | some x => exact congrArg (fun m => e.cost + m + 1) (ihs (.cons x ρ))
  | caseSum e l r ihl ihr =>
      simp only [mapComp, costAtS, mapExpr_eval H e ρ, mapExpr_cost H e]
      cases e.eval ρ with
      | inl x => exact congrArg (fun m => e.cost + m + 1) (ihl (.cons x ρ))
      | inr y => exact congrArg (fun m => e.cost + m + 1) (ihr (.cons y ρ))
  | sample _ e =>
      simp only [mapComp, costAtS_castComp, costAtS, Comp.cost, castExpr_cost, mapExpr_cost H e,
        HI.sCost_eq]
  | query _ e =>
      simp only [mapComp, costAtS_castComp, costAtS, Comp.cost, castExpr_cost, mapExpr_cost H e,
        HI.qCost_eq]
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      simp only [mapComp, costAtS, Comp.cost, mapExpr_cost H e, mapComp_cost H HI]
  | consumeFirstM _ l _ mk _ =>
      simp only [mapComp, costAtS, Comp.cost, mapExpr_cost H l, mapExpr_cost H mk, mapComp_cost H HI]
  | foldM _ l z _ _ =>
      simp only [mapComp, costAtS, Comp.cost, mapExpr_cost H l, mapExpr_cost H z, mapComp_cost H HI]

theorem reSampC_pureEval?_of_noSamples {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), NoSamples c → ∀ (ρ : Env Γ),
      (reSampC f c).pureEval? ρ = c.pureEval? ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .sample _ _, h, _ => nomatch h
  | _, _, .bind c k, h, ρ => by
      dsimp only [reSampC, Comp.pureEval?]
      rw [reSampC_pureEval?_of_noSamples f c h.1 ρ]
      cases c.pureEval? ρ <;> [rfl; exact reSampC_pureEval?_of_noSamples f k h.2 _]
  | _, _, .ite b c d, h, ρ => by
      dsimp only [reSampC, Comp.pureEval?]
      cases b.eval ρ <;> [exact reSampC_pureEval?_of_noSamples f d h.2 ρ; exact reSampC_pureEval?_of_noSamples f c h.1 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      dsimp only [reSampC, Comp.pureEval?]
      cases e.eval ρ <;> [exact reSampC_pureEval?_of_noSamples f n h.1 ρ; exact reSampC_pureEval?_of_noSamples f s h.2 _]
  | _, _, .caseSum e l r, h, ρ => by
      dsimp only [reSampC, Comp.pureEval?]
      cases e.eval ρ <;> [exact reSampC_pureEval?_of_noSamples f l h.1 _; exact reSampC_pureEval?_of_noSamples f r h.2 _]
  | _, _, .iter _ _ _, _, _ | _, _, .findM _ _ _, _, _ | _, _, .anyM _ _ _, _, _
  | _, _, .mapM _ _ _, _, _ | _, _, .consumeFirstM _ _ _ _, _, _
  | _, _, .foldM _ _ _ _, _, _ => rfl

theorem reSampC_costAtS_of_noSamples {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), NoSamples c → ∀ (ρ : Env Γ),
      costAtS (reSampC f c) ρ = costAtS c ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .sample _ _, h, _ => nomatch h
  | _, _, .bind c k, h, ρ => by
      dsimp only [reSampC, costAtS]
      rw [reSampC_pureEval?_of_noSamples f c h.1 ρ, reSampC_costAtS_of_noSamples f c h.1 ρ,
        cost_reSampC f k]
      cases c.pureEval? ρ <;> [rfl; (dsimp only; rw [reSampC_costAtS_of_noSamples f k h.2 _])]
  | _, _, .ite b c d, h, ρ => by
      dsimp only [reSampC, costAtS]
      cases b.eval ρ <;> simp [reSampC_costAtS_of_noSamples f c h.1 ρ, reSampC_costAtS_of_noSamples f d h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      dsimp only [reSampC, costAtS]
      cases e.eval ρ <;> dsimp only <;>
        [rw [reSampC_costAtS_of_noSamples f n h.1 ρ]; rw [reSampC_costAtS_of_noSamples f s h.2 _]]
  | _, _, .caseSum e l r, h, ρ => by
      dsimp only [reSampC, costAtS]
      cases e.eval ρ <;> dsimp only <;>
        [rw [reSampC_costAtS_of_noSamples f l h.1 _]; rw [reSampC_costAtS_of_noSamples f r h.2 _]]
  | _, _, .iter _ _ b, _, _ | _, _, .findM _ _ b, _, _ | _, _, .anyM _ _ b, _, _
  | _, _, .mapM _ _ b, _, _ | _, _, .consumeFirstM _ _ b _, _, _
  | _, _, .foldM _ _ _ b, _, _ => by
      simp only [reSampC, costAtS, Comp.cost, cost_reSampC f b]

theorem liftC_metrics_of_untabled_noSamples {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (stbl : SampQTbl I To) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      NoSamples c → CompOps (fun o => tbl o = none) c →
      (liftC I Emb tbl stbl c).cost = c.cost ∧
      (liftC I Emb tbl stbl c).size = c.size ∧
      (∀ ρ, (liftC I Emb tbl stbl c).pureEval? ρ = c.pureEval? ρ) ∧
      (∀ ρ, costAtS (liftC I Emb tbl stbl c) ρ = costAtS c ρ)
  | _, _, .ret e, _, ho => by
      simp only [liftC, liftE_eq_ret_of_exprOps Emb tbl stbl e ho]
      exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | _, _, .query _ e, _, ho => by
      simp only [liftC, qFree_of_exprOps tbl e ho, ↓reduceIte]
      exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | _, _, .sample _ _, h, _ => nomatch h
  | _, _, .bind c k, h, ho => by
      obtain ⟨cc, sc, pc, ac⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl c h.1 ho.1
      obtain ⟨ck, sk, pk, ak⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl k h.2 ho.2
      exact ⟨by simp [liftC, Comp.cost, cc, ck], by simp [liftC, Comp.size, sc, sk],
        fun ρ => by dsimp only [liftC, Comp.pureEval?]; rw [pc ρ]; cases c.pureEval? ρ <;> [rfl; exact pk _],
        fun ρ => by dsimp only [liftC, costAtS]; rw [pc ρ, ac ρ, ck]; cases c.pureEval? ρ <;> [rfl; (dsimp only; rw [ak _])]⟩
  | _, _, .ite b c d, h, ho => by
      have hq := qFree_of_exprOps tbl b ho.1
      obtain ⟨cc, sc, pc, ac⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl c h.1 ho.2.1
      obtain ⟨cd, sd, pd, ad⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl d h.2 ho.2.2
      exact ⟨by simp [liftC, hq, Comp.cost, cc, cd], by simp [liftC, hq, Comp.size, sc, sd],
        fun ρ => by simp only [liftC, hq, ↓reduceIte, Comp.pureEval?]; cases b.eval ρ <;> simp [pc, pd],
        fun ρ => by simp only [liftC, hq, ↓reduceIte, costAtS]; cases b.eval ρ <;> simp [ac, ad]⟩
  | _, _, .caseOpt e n s, h, ho => by
      have hq := qFree_of_exprOps tbl e ho.1
      obtain ⟨cn, sn, pn, an⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl n h.1 ho.2.1
      obtain ⟨cs, ss, ps, as_⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl s h.2 ho.2.2
      exact ⟨by simp [liftC, hq, Comp.cost, cn, cs], by simp [liftC, hq, Comp.size, sn, ss],
        fun ρ => by simp only [liftC, hq, ↓reduceIte, Comp.pureEval?]; cases e.eval ρ <;> [exact pn ρ; exact ps _],
        fun ρ => by simp only [liftC, hq, ↓reduceIte, costAtS]; cases e.eval ρ <;> dsimp only <;> [rw [an ρ]; rw [as_ _]]⟩
  | _, _, .caseSum e l r, h, ho => by
      have hq := qFree_of_exprOps tbl e ho.1
      obtain ⟨cl, sl, pl, al⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl l h.1 ho.2.1
      obtain ⟨cr, sr, pr, ar⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl r h.2 ho.2.2
      exact ⟨by simp [liftC, hq, Comp.cost, cl, cr], by simp [liftC, hq, Comp.size, sl, sr],
        fun ρ => by simp only [liftC, hq, ↓reduceIte, Comp.pureEval?]; cases e.eval ρ <;> [exact pl _; exact pr _],
        fun ρ => by simp only [liftC, hq, ↓reduceIte, costAtS]; cases e.eval ρ <;> dsimp only <;> [rw [al _]; rw [ar _]]⟩
  | _, _, .iter _ e b, h, ho | _, _, .findM _ e b, h, ho | _, _, .anyM _ e b, h, ho
  | _, _, .mapM _ e b, h, ho => by
      have hq := qFree_of_exprOps tbl e ho.1
      obtain ⟨cb, sb, _, _⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl b h ho.2
      exact ⟨by simp [liftC, hq, Comp.cost, cb], by simp [liftC, hq, Comp.size, sb],
        fun _ => by simp [liftC, hq, Comp.pureEval?],
        fun _ => by simp [liftC, hq, costAtS, Comp.cost, cb]⟩
  | _, _, .consumeFirstM _ l p mk, h, ho => by
      have hql := qFree_of_exprOps tbl l ho.1
      have hqm := qFree_of_exprOps tbl mk ho.2.2
      obtain ⟨cp, sp, _, _⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl p h ho.2.1
      exact ⟨by simp [liftC, hql, hqm, Comp.cost, cp], by simp [liftC, hql, hqm, Comp.size, sp],
        fun _ => by simp [liftC, hql, hqm, Comp.pureEval?],
        fun _ => by simp [liftC, hql, hqm, costAtS, Comp.cost, cp]⟩
  | _, _, .foldM _ l z f, h, ho => by
      have hql := qFree_of_exprOps tbl l ho.1
      have hqz := qFree_of_exprOps tbl z ho.2.1
      obtain ⟨cf, sf, _, _⟩ := liftC_metrics_of_untabled_noSamples I Emb tbl stbl f h ho.2.2
      exact ⟨by simp [liftC, hql, hqz, Comp.cost, cf], by simp [liftC, hql, hqz, Comp.size, sf],
        fun _ => by simp [liftC, hql, hqz, Comp.pureEval?],
        fun _ => by simp [liftC, hql, hqz, costAtS, Comp.cost, cf]⟩

theorem inlR_metrics {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      (Comp.inlR I Rt c).cost = c.cost ∧
      (Comp.inlR I Rt c).size = c.size ∧
      (∀ ρ, (Comp.inlR I Rt c).pureEval? ρ = c.pureEval? ρ) ∧
      (∀ ρ, costAtS (Comp.inlR I Rt c) ρ = costAtS c ρ)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | _, _, .bind c k => by
      obtain ⟨cc, sc, pc, ac⟩ := inlR_metrics I Rt c
      obtain ⟨ck, sk, pk, ak⟩ := inlR_metrics I Rt k
      exact ⟨by simp [Comp.inlR, Comp.cost, cc, ck], by simp [Comp.inlR, Comp.size, sc, sk],
        fun ρ => by dsimp only [Comp.inlR, Comp.pureEval?]; rw [pc ρ]; cases c.pureEval? ρ <;> [rfl; exact pk _],
        fun ρ => by dsimp only [Comp.inlR, costAtS]; rw [pc ρ, ac ρ, ck]; cases c.pureEval? ρ <;> [rfl; (dsimp only; rw [ak _])]⟩
  | _, _, .ite b c d => by
      obtain ⟨cc, sc, pc, ac⟩ := inlR_metrics I Rt c
      obtain ⟨cd, sd, pd, ad⟩ := inlR_metrics I Rt d
      exact ⟨by simp [Comp.inlR, Comp.cost, cc, cd], by simp [Comp.inlR, Comp.size, sc, sd],
        fun ρ => by dsimp only [Comp.inlR, Comp.pureEval?]; cases b.eval ρ <;> simp [pc, pd],
        fun ρ => by dsimp only [Comp.inlR, costAtS]; cases b.eval ρ <;> simp [ac, ad]⟩
  | _, _, .caseOpt e n s => by
      obtain ⟨cn, sn, pn, an⟩ := inlR_metrics I Rt n
      obtain ⟨cs, ss, ps, as_⟩ := inlR_metrics I Rt s
      exact ⟨by simp [Comp.inlR, Comp.cost, cn, cs], by simp [Comp.inlR, Comp.size, sn, ss],
        fun ρ => by dsimp only [Comp.inlR, Comp.pureEval?]; cases e.eval ρ <;> [exact pn ρ; exact ps _],
        fun ρ => by dsimp only [Comp.inlR, costAtS]; cases e.eval ρ <;> dsimp only <;> [rw [an ρ]; rw [as_ _]]⟩
  | _, _, .caseSum e l r => by
      obtain ⟨cl, sl, pl, al⟩ := inlR_metrics I Rt l
      obtain ⟨cr, sr, pr, ar⟩ := inlR_metrics I Rt r
      exact ⟨by simp [Comp.inlR, Comp.cost, cl, cr], by simp [Comp.inlR, Comp.size, sl, sr],
        fun ρ => by dsimp only [Comp.inlR, Comp.pureEval?]; cases e.eval ρ <;> [exact pl _; exact pr _],
        fun ρ => by dsimp only [Comp.inlR, costAtS]; cases e.eval ρ <;> dsimp only <;> [rw [al _]; rw [ar _]]⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      obtain ⟨cb, sb, _, _⟩ := inlR_metrics I Rt b
      exact ⟨by simp [Comp.inlR, Comp.cost, cb], by simp [Comp.inlR, Comp.size, sb],
        fun _ => rfl, fun _ => by simp [Comp.inlR, costAtS, Comp.cost, cb]⟩

theorem compUnInl_pureEval? {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t) (ho : CompOps IsInlOp c)
      (ρ : Env Γ), (compUnInl c ho).pureEval? ρ = c.pureEval? ρ
  | _, _, .ret e, ho, ρ => by simp only [compUnInl, Comp.pureEval?, exprUnInl_eval e ho ρ]
  | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ | _, _, .iter _ _ _, _, _
  | _, _, .findM _ _ _, _, _ | _, _, .anyM _ _ _, _, _ | _, _, .mapM _ _ _, _, _
  | _, _, .consumeFirstM _ _ _ _, _, _ | _, _, .foldM _ _ _ _, _, _ => rfl
  | _, _, .bind c k, ho, ρ => by
      dsimp only [compUnInl, Comp.pureEval?]
      rw [compUnInl_pureEval? c ho.1 ρ]
      cases c.pureEval? ρ <;> [rfl; exact compUnInl_pureEval? k ho.2 _]
  | _, _, .ite b c d, ho, ρ => by
      dsimp only [compUnInl, Comp.pureEval?]; rw [exprUnInl_eval b ho.1 ρ]
      cases b.eval ρ <;> [exact compUnInl_pureEval? d ho.2.2 ρ; exact compUnInl_pureEval? c ho.2.1 ρ]
  | _, _, .caseOpt e n s, ho, ρ => by
      dsimp only [compUnInl, Comp.pureEval?]; rw [exprUnInl_eval e ho.1 ρ]
      cases e.eval ρ <;> [exact compUnInl_pureEval? n ho.2.1 ρ; exact compUnInl_pureEval? s ho.2.2 _]
  | _, _, .caseSum e l r, ho, ρ => by
      dsimp only [compUnInl, Comp.pureEval?]; rw [exprUnInl_eval e ho.1 ρ]
      cases e.eval ρ <;> [exact compUnInl_pureEval? l ho.2.1 _; exact compUnInl_pureEval? r ho.2.2 _]

theorem compUnInl_costAtS {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t) (ho : CompOps IsInlOp c)
      (ρ : Env Γ), costAtS (compUnInl c ho) ρ = costAtS c ρ
  | _, _, .ret e, ho, _ => by
      dsimp only [compUnInl, costAtS, Comp.cost]
      rw [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e ho]
  | _, _, .sample _ e, ho, _ | _, _, .query _ e, ho, _ => by
      dsimp only [compUnInl, costAtS, Comp.cost]
      rw [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e ho]
  | _, _, .bind c k, ho, ρ => by
      dsimp only [compUnInl, costAtS]
      rw [compUnInl_pureEval? c ho.1 ρ, compUnInl_costAtS c ho.1 ρ, compUnInl_cost k ho.2]
      cases c.pureEval? ρ <;> [rfl; (dsimp only; rw [compUnInl_costAtS k ho.2 _])]
  | _, _, .ite b c d, ho, ρ => by
      dsimp only [compUnInl, costAtS]
      rw [exprUnInl_eval b ho.1 ρ,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost b ho.1]
      cases b.eval ρ <;> simp [compUnInl_costAtS c ho.2.1 ρ, compUnInl_costAtS d ho.2.2 ρ]
  | _, _, .caseOpt e n s, ho, ρ => by
      dsimp only [compUnInl, costAtS]
      rw [exprUnInl_eval e ho.1 ρ,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e ho.1]
      cases e.eval ρ <;> dsimp only <;> [rw [compUnInl_costAtS n ho.2.1 ρ]; rw [compUnInl_costAtS s ho.2.2 _]]
  | _, _, .caseSum e l r, ho, ρ => by
      dsimp only [compUnInl, costAtS]
      rw [exprUnInl_eval e ho.1 ρ,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e ho.1]
      cases e.eval ρ <;> dsimp only <;> [rw [compUnInl_costAtS l ho.2.1 _]; rw [compUnInl_costAtS r ho.2.2 _]]
  | _, _, .iter _ e b, ho, _ | _, _, .findM _ e b, ho, _ | _, _, .anyM _ e b, ho, _
  | _, _, .mapM _ e b, ho, _ => by
      dsimp only [compUnInl, costAtS, Comp.cost]
      rw [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e ho.1,
        compUnInl_cost b ho.2]
  | _, _, .consumeFirstM _ l p mk, ho, _ => by
      dsimp only [compUnInl, costAtS, Comp.cost]
      rw [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost l ho.1,
        compUnInl_cost p ho.2.1,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost mk ho.2.2]
  | _, _, .foldM _ l z f, ho, _ => by
      dsimp only [compUnInl, costAtS, Comp.cost]
      rw [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost l ho.1,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost z ho.2.1,
        compUnInl_cost f ho.2.2]

end StaticPreservation

/-! ## §3. Generic 5-Stage `SimplePipeline` 4-in-1 Semantic & Metric Transport -/

section SimplePipeline

/-- A generic 5-stage lowering pipeline (`mapComp` → `reSampC` → `liftC` → `Comp.inlR` →
`compUnInl`) from a high-level Reduction-DSL `(S₁, O₁, I₁)` into a pure-op compiled interface
`(S₂, O₂, IComp)`. Proves all static metrics and all 4 dynamic `compile_sim` semantics
(`gsupp`, `compFitsW`, `compQFit`/`WireQDom`, `dynX`) once and for all. -/
structure SimplePipeline where
  S₁ : Sig
  S₂ : Sig
  O₁ : Ops S₁
  O₂ : Ops S₂
  O₃ : Ops S₂
  ι : Type
  T : OracleSpec ι
  ι' : Type
  To : OracleSpec ι'
  I₁ : Iface S₁ T
  I₂ : Iface S₂ T
  H : OpsHom S₁ S₂ O₁ (Ops.sum O₂ O₃)
  HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen
  PLeft : O₁.Op → Prop
  fLeftOp : (o : O₁.Op) → PLeft o → O₂.Op
  hLeftOp : ∀ o (ho : PLeft o), H.fOp o = Sum.inl (fLeftOp o ho)
  ofDen : (b : S₁.Base) → S₂.den (H.fSort b) → S₁.den b
  ofDen_toDen : ∀ b x, ofDen b (H.toDen b x) = x
  toDen_ofDen : ∀ b y, H.toDen b (ofDen b y) = y
  fS : SampFn I₂
  Emb : TEmbed T To
  tbl : OpQTbl (Ops.sum O₂ O₃) To
  stbl : SampQTbl (reSampI I₂ fS) To
  Rt : RestQ S₂ To
  hTblNone : ∀ o, IsInlOp o → tbl o = none
  hPostInl : ∀ {Γ : List (Ty S₂)} {t : Ty S₂} (c : Comp (Ops.sum O₂ O₃) I₂ Γ t),
    CompOps IsInlOp
      (Comp.inlR (withOpQ (reSampI I₂ fS) Emb tbl stbl) Rt
        (liftC (reSampI I₂ fS) Emb tbl stbl (reSampC fS c)))

namespace SimplePipeline

variable (P : SimplePipeline)
include P

/-- Compiled target interface of the 5-stage pipeline. -/
abbrev IComp : Iface P.S₂ P.To :=
  Iface.addRest (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt

@[expose] def toCompTag (g : P.I₁.Tag) : P.IComp.Tag :=
  .inl (.inr (.inr (P.HI.fTag g)))

theorem toCompTag_dom_eq (g : P.I₁.Tag) :
    mapTy P.H.fSort (P.I₁.dom g) = P.IComp.dom (P.toCompTag g) :=
  P.HI.qDom_eq g

theorem toCompTag_cod_eq (g : P.I₁.Tag) :
    mapTy P.H.fSort (P.I₁.cod g) = P.IComp.cod (P.toCompTag g) :=
  P.HI.qCod_eq g

@[expose] def ofVal : (t : Ty P.S₁) → (mapTy P.H.fSort t).denote → t.denote
  | .base b, y => P.ofDen b y
  | .unit, y => y | .bool, y => y | .nat, y => y
  | .opt t, y => y.map (ofVal t)
  | .prod t u, y => (ofVal t y.1, ofVal u y.2)
  | .sum t u, y => Sum.map (ofVal t) (ofVal u) y
  | .list t, y => y.map (ofVal t)
  | .tbl t, m => fun i => ofVal t (m i)

theorem ofVal_toVal : ∀ (t : Ty P.S₁) (x : t.denote),
    P.ofVal t (toVal P.H.fSort P.H.toDen t x) = x
  | .base b, x => P.ofDen_toDen b x
  | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, x => by cases x with | none => rfl | some a => exact congrArg some (ofVal_toVal t a)
  | .prod t u, ⟨a, b⟩ => Prod.ext (ofVal_toVal t a) (ofVal_toVal u b)
  | .sum t u, x => by
      cases x with
      | inl a => exact congrArg Sum.inl (ofVal_toVal t a)
      | inr b => exact congrArg Sum.inr (ofVal_toVal u b)
  | .list t, xs => by
      induction xs with
      | nil => rfl
      | cons a rest ih => exact congrArg₂ List.cons (ofVal_toVal t a) ih
  | .tbl t, m => funext fun i => ofVal_toVal t (m i)

theorem toVal_ofVal : ∀ (t : Ty P.S₁) (y : (mapTy P.H.fSort t).denote),
    toVal P.H.fSort P.H.toDen t (P.ofVal t y) = y
  | .base b, y => P.toDen_ofDen b y
  | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, y => by cases y with | none => rfl | some a => exact congrArg some (toVal_ofVal t a)
  | .prod t u, ⟨a, b⟩ => Prod.ext (toVal_ofVal t a) (toVal_ofVal u b)
  | .sum t u, y => by
      cases y with
      | inl a => exact congrArg Sum.inl (toVal_ofVal t a)
      | inr b => exact congrArg Sum.inr (toVal_ofVal u b)
  | .list t, xs => by
      induction xs with
      | nil => rfl
      | cons a rest ih => exact congrArg₂ List.cons (toVal_ofVal t a) ih
  | .tbl t, m => funext fun i => toVal_ofVal t (m i)

theorem mapExpr_isInlOp :
    ∀ {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (e : Expr P.O₁ Γ t),
      ExprOps P.PLeft e → ExprOps IsInlOp (mapExpr P.H e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, he => by
      dsimp only [mapExpr]
      refine (exprOps_castExpr_iff _ _).2 ⟨?_, (exprOps_castExpr_iff _ _).2 (mapExpr_isInlOp a he.2)⟩
      rw [P.hLeftOp o he.1]; rfl
  | _, _, .mulK _ a, he | _, _, .divK _ a, he | _, _, .modK _ a, he | _, _, .not a, he
  | _, _, .fst a, he | _, _, .snd a, he | _, _, .inl a, he | _, _, .inr a, he
  | _, _, .some a, he | _, _, .len a, he | _, _, .tconst a, he => mapExpr_isInlOp a he
  | _, _, .add a b, he | _, _, .sub a b, he | _, _, .lt a b, he | _, _, .eqN a b, he
  | _, _, .and a b, he | _, _, .pair a b, he | _, _, .cons a b, he | _, _, .take a b, he
  | _, _, .appendL _ a b, he | _, _, .findB _ a b, he | _, _, .anyB _ a b, he
  | _, _, .mapB _ a b, he | _, _, .tget a b, he | _, _, .letE a b, he =>
      ⟨mapExpr_isInlOp a he.1, mapExpr_isInlOp b he.2⟩
  | _, _, .ite a b c, he | _, _, .caseOpt a b c, he | _, _, .caseSum a b c, he
  | _, _, .foldrB _ a b c, he | _, _, .tset a b c, he =>
      ⟨mapExpr_isInlOp a he.1, mapExpr_isInlOp b he.2.1, mapExpr_isInlOp c he.2.2⟩

@[expose] def liftExpr {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (e : Expr P.O₁ Γ t)
    (he : ExprOps P.PLeft e) :
    Expr P.O₂ (Γ.map (mapTy P.H.fSort)) (mapTy P.H.fSort t) :=
  exprUnInl (mapExpr P.H e) (P.mapExpr_isInlOp e he)

theorem liftExpr_eval {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (e : Expr P.O₁ Γ t)
    (he : ExprOps P.PLeft e) (ρ : Env Γ) :
    (P.liftExpr e he).eval (mapEnv P.H.fSort P.H.toDen ρ) = toVal P.H.fSort P.H.toDen t (e.eval ρ) :=
  (exprUnInl_eval _ _ _).trans (mapExpr_eval P.H e ρ)

@[expose] def liftMidComp {Γ : List (Ty P.S₂)} {t : Ty P.S₂} (c : Comp (Ops.sum P.O₂ P.O₃) P.I₂ Γ t) :
    Comp P.O₂ P.IComp Γ t :=
  compUnInl
    (Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
      (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl (reSampC P.fS c)))
    (P.hPostInl c)

@[expose] def liftComp {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t) :
    Comp P.O₂ P.IComp (Γ.map (mapTy P.H.fSort)) (mapTy P.H.fSort t) :=
  P.liftMidComp (mapComp P.H P.HI c)

private theorem qFree_of_isInl {Γ : List (Ty P.S₂)} {t : Ty P.S₂}
    (e : Expr (Ops.sum P.O₂ P.O₃) Γ t) (he : ExprOps IsInlOp e) :
    qFree P.tbl e = true :=
  qFree_of_exprOps P.tbl e (exprOps_mono P.hTblNone e he)

theorem liftMidComp_castComp {Γ : List (Ty P.S₂)} {t₁ t₂ : Ty P.S₂} (ht : t₁ = t₂)
    (c : Comp (Ops.sum P.O₂ P.O₃) P.I₂ Γ t₁) :
    P.liftMidComp (castComp ht c) = castComp ht (P.liftMidComp c) := by
  cases ht; rfl

theorem liftComp_ret {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (e : Expr P.O₁ Γ t)
    (he : ExprOps P.PLeft e) :
    P.liftComp (.ret e) = .ret (P.liftExpr e he) := by
  have heInl := P.mapExpr_isInlOp e he
  have hstep :
      Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
        (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl (reSampC P.fS (.ret (mapExpr P.H e)))) =
      (.ret (mapExpr P.H e) : Comp (Ops.sum P.O₂ P.O₃) P.IComp _ _) := by
    dsimp only [reSampC, liftC]
    rw [liftE_eq_ret_of_exprOps P.Emb P.tbl P.stbl (mapExpr P.H e) (exprOps_mono P.hTblNone _ heInl)]
    rfl
  exact compUnInl_congr hstep (P.hPostInl (.ret (mapExpr P.H e))) heInl

theorem liftComp_bind {Γ : List (Ty P.S₁)} {u t : Ty P.S₁}
    (c : Comp P.O₁ P.I₁ Γ u) (k : Comp P.O₁ P.I₁ (u :: Γ) t) :
    P.liftComp (.bind c k) = .bind (P.liftComp c) (P.liftComp k) := rfl

theorem liftComp_ite {Γ : List (Ty P.S₁)} {t : Ty P.S₁}
    (b : Expr P.O₁ Γ .bool) (hb : ExprOps P.PLeft b) (c d : Comp P.O₁ P.I₁ Γ t) :
    P.liftComp (.ite b c d) = .ite (P.liftExpr b hb) (P.liftComp c) (P.liftComp d) := by
  have hbInl := P.mapExpr_isInlOp b hb
  have hq := P.qFree_of_isInl (mapExpr P.H b) hbInl
  have hstep :
      Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
        (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl
          (reSampC P.fS (mapComp P.H P.HI (.ite b c d)))) =
      .ite (mapExpr P.H b)
        (Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
          (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl (reSampC P.fS (mapComp P.H P.HI c))))
        (Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
          (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl (reSampC P.fS (mapComp P.H P.HI d)))) := by
    dsimp only [mapComp, reSampC, liftC]; simp only [hq, ↓reduceIte]; rfl
  exact compUnInl_congr hstep (P.hPostInl _)
    ⟨hbInl, P.hPostInl (mapComp P.H P.HI c), P.hPostInl (mapComp P.H P.HI d)⟩

theorem liftComp_caseOpt {Γ : List (Ty P.S₁)} {u t : Ty P.S₁}
    (e : Expr P.O₁ Γ (.opt u)) (he : ExprOps P.PLeft e)
    (n : Comp P.O₁ P.I₁ Γ t) (s : Comp P.O₁ P.I₁ (u :: Γ) t) :
    P.liftComp (.caseOpt e n s) = .caseOpt (P.liftExpr e he) (P.liftComp n) (P.liftComp s) := by
  have heInl := P.mapExpr_isInlOp e he
  have hq := P.qFree_of_isInl (mapExpr P.H e) heInl
  have hstep :
      Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
        (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl
          (reSampC P.fS (mapComp P.H P.HI (.caseOpt e n s)))) =
      .caseOpt (mapExpr P.H e)
        (Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
          (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl (reSampC P.fS (mapComp P.H P.HI n))))
        (Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
          (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl (reSampC P.fS (mapComp P.H P.HI s)))) := by
    dsimp only [mapComp, reSampC, liftC]; simp only [hq, ↓reduceIte]; rfl
  exact compUnInl_congr hstep (P.hPostInl _)
    ⟨heInl, P.hPostInl (mapComp P.H P.HI n), P.hPostInl (mapComp P.H P.HI s)⟩

theorem liftComp_caseSum {Γ : List (Ty P.S₁)} {u₁ u₂ t : Ty P.S₁}
    (e : Expr P.O₁ Γ (.sum u₁ u₂)) (he : ExprOps P.PLeft e)
    (l : Comp P.O₁ P.I₁ (u₁ :: Γ) t) (r : Comp P.O₁ P.I₁ (u₂ :: Γ) t) :
    P.liftComp (.caseSum e l r) = .caseSum (P.liftExpr e he) (P.liftComp l) (P.liftComp r) := by
  have heInl := P.mapExpr_isInlOp e he
  have hq := P.qFree_of_isInl (mapExpr P.H e) heInl
  have hstep :
      Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
        (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl
          (reSampC P.fS (mapComp P.H P.HI (.caseSum e l r)))) =
      .caseSum (mapExpr P.H e)
        (Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
          (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl (reSampC P.fS (mapComp P.H P.HI l))))
        (Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
          (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl (reSampC P.fS (mapComp P.H P.HI r)))) := by
    dsimp only [mapComp, reSampC, liftC]; simp only [hq, ↓reduceIte]; rfl
  exact compUnInl_congr hstep (P.hPostInl _)
    ⟨heInl, P.hPostInl (mapComp P.H P.HI l), P.hPostInl (mapComp P.H P.HI r)⟩

theorem liftComp_query {Γ : List (Ty P.S₁)} (g : P.I₁.Tag) (e : Expr P.O₁ Γ (P.I₁.dom g))
    (he : ExprOps P.PLeft e) :
    P.liftComp (.query g e) =
      castComp (P.toCompTag_cod_eq g).symm
        (Comp.query (I := P.IComp) (P.toCompTag g)
          (castExpr (P.toCompTag_dom_eq g) (P.liftExpr e he))) := by
  change P.liftMidComp (castComp (P.HI.qCod_eq g).symm
    (.query (P.HI.fTag g) (castExpr (P.HI.qDom_eq g) (mapExpr P.H e)))) = _
  rw [P.liftMidComp_castComp]
  refine congrArg (castComp _) ?_
  have heInl : ExprOps IsInlOp (castExpr (P.HI.qDom_eq g) (mapExpr P.H e)) :=
    (exprOps_castExpr_iff _ _).2 (P.mapExpr_isInlOp e he)
  have hq := P.qFree_of_isInl _ heInl
  have hstep :
      Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
        (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl
          (reSampC P.fS (.query (P.HI.fTag g) (castExpr (P.HI.qDom_eq g) (mapExpr P.H e))))) =
      Comp.query (I := P.IComp) (P.toCompTag g) (castExpr (P.HI.qDom_eq g) (mapExpr P.H e)) := by
    dsimp only [reSampC, liftC, toCompTag]
    exact congrArg (Comp.inlR _ _) (ite_eq_left hq)
  exact (compUnInl_congr hstep (P.hPostInl _) heInl).trans
    (congrArg (Comp.query (P.toCompTag g)) (exprUnInl_castExpr _ _ _))

@[expose] def pullAns (A : AnsPred P.IComp) : AnsPred P.I₁ :=
  fun g x y =>
    A (P.toCompTag g)
      (castDen (P.toCompTag_dom_eq g) (toVal P.H.fSort P.H.toDen _ x))
      (castDen (P.toCompTag_cod_eq g) (toVal P.H.fSort P.H.toDen _ y))

@[expose] def pullQDom (Q : ∀ g : P.IComp.Tag, (P.IComp.dom g).denote → Prop) :
    ∀ g : P.I₁.Tag, (P.I₁.dom g).denote → Prop :=
  fun g x => Q (P.toCompTag g) (castDen (P.toCompTag_dom_eq g) (toVal P.H.fSort P.H.toDen _ x))

@[expose] def pullSiteD (W : SiteD P.O₂ P.IComp)
    (opW₁ : (o : P.O₁.Op) → (P.O₁.dom o).denote → Nat)
    (smpW₁ : (s : P.I₁.smp.Samp) → (P.I₁.smp.sDom s).denote → Nat := fun _ _ => 6) :
    SiteD P.O₁ P.I₁ where
  f := opW₁
  s := smpW₁
  q := fun g x =>
    W.q (P.toCompTag g) (castDen (P.toCompTag_dom_eq g) (toVal P.H.fSort P.H.toDen _ x))

theorem valFitsW_toVal_iff {w : Nat}
    {enc₁ : (b : P.S₁.Base) → P.S₁.den b → List Bool}
    {enc₂ : (b : P.S₂.Base) → P.S₂.den b → List Bool}
    (hEnc : ∀ b x, enc₂ (P.H.fSort b) (P.H.toDen b x) = enc₁ b x) :
    ∀ (t : Ty P.S₁) (x : t.denote),
      ValFitsW w enc₂ (mapTy P.H.fSort t) (toVal P.H.fSort P.H.toDen t x) ↔
      ValFitsW w enc₁ t x
  | .base b, x => by dsimp only [ValFitsW, toVal]; rw [hEnc b x]
  | .unit, _ | .bool, _ | .nat, _ => Iff.rfl
  | .opt t, x => by
      cases x with | none => exact Iff.rfl | some a => exact valFitsW_toVal_iff hEnc t a
  | .prod t u, ⟨a, b⟩ =>
      and_congr (valFitsW_toVal_iff hEnc t a) (valFitsW_toVal_iff hEnc u b)
  | .sum t u, x => by
      cases x with
      | inl a => exact valFitsW_toVal_iff hEnc t a
      | inr b => exact valFitsW_toVal_iff hEnc u b
  | .list t, xs => by
      dsimp only [ValFitsW, toVal]; rw [List.length_map, List.forall_mem_map]
      exact and_congr_right fun _ => forall_congr' fun a =>
        imp_congr_right fun _ => valFitsW_toVal_iff hEnc t a
  | .tbl t, m => by
      dsimp only [ValFitsW, toVal]
      exact forall_congr' fun i => imp_congr_right fun _ => valFitsW_toVal_iff hEnc t (m i)

private theorem exprUnInl_cast_op_aux {Γ' : List (Ty P.S₂)} {tDom tCod : Ty P.S₂}
    (o' : (Ops.sum P.O₂ P.O₃).Op) (p₂ : P.O₂.Op) (hf : o' = Sum.inl p₂)
    (hd : tDom = (Ops.sum P.O₂ P.O₃).dom o') (hc : (Ops.sum P.O₂ P.O₃).cod o' = tCod)
    (hDom : tDom = P.O₂.dom p₂) (hCod : tCod = P.O₂.cod p₂)
    (x : Expr (Ops.sum P.O₂ P.O₃) Γ' tDom)
    (hpr : ExprOps IsInlOp (castExpr hc (.op o' (castExpr hd x))))
    (hx : ExprOps IsInlOp x) :
    exprUnInl (castExpr hc (.op o' (castExpr hd x))) hpr =
      castExpr hCod.symm (.op p₂ (castExpr hDom (exprUnInl x hx))) := by
  subst hf
  have hd0 : hd = hDom := Subsingleton.elim _ _
  have hc0 : hc = hCod.symm := Subsingleton.elim _ _
  subst hd0; subst hc0
  erw [exprUnInl_castExpr]; dsimp only [exprUnInl]; erw [exprUnInl_castExpr]; rfl

theorem leftOp_dom_eq (o : P.O₁.Op) (ho : P.PLeft o) :
    mapTy P.H.fSort (P.O₁.dom o) = P.O₂.dom (P.fLeftOp o ho) := by
  have h := P.H.dom_eq o; rw [P.hLeftOp o ho] at h; exact h

theorem leftOp_cod_eq (o : P.O₁.Op) (ho : P.PLeft o) :
    mapTy P.H.fSort (P.O₁.cod o) = P.O₂.cod (P.fLeftOp o ho) := by
  have h := P.H.cod_eq o; rw [P.hLeftOp o ho] at h; exact h

private theorem liftExpr_op {Γ : List (Ty P.S₁)} (o : P.O₁.Op) (a : Expr P.O₁ Γ (P.O₁.dom o))
    (he : ExprOps P.PLeft (.op o a)) :
    P.liftExpr (.op o a) he =
      castExpr (P.leftOp_cod_eq o he.1).symm
        (.op (P.fLeftOp o he.1)
          (castExpr (P.leftOp_dom_eq o he.1) (P.liftExpr a he.2))) :=
  P.exprUnInl_cast_op_aux (P.H.fOp o) (P.fLeftOp o he.1) (P.hLeftOp o he.1)
    (P.H.dom_eq o) (P.H.cod_eq o).symm
    (P.leftOp_dom_eq o he.1) (P.leftOp_cod_eq o he.1)
    (mapExpr P.H a) (P.mapExpr_isInlOp (.op o a) he) (P.mapExpr_isInlOp a he.2)

theorem exprFitsW_liftExpr_iff {w : Nat}
    {enc₁ : (b : P.S₁.Base) → P.S₁.den b → List Bool}
    {enc₂ : (b : P.S₂.Base) → P.S₂.den b → List Bool}
    (hEnc : ∀ b x, enc₂ (P.H.fSort b) (P.H.toDen b x) = enc₁ b x)
    (hIoW : ∀ (o : P.O₁.Op) (ho : P.PLeft o) (x : (P.O₁.dom o).denote),
      P.O₂.ioW (P.fLeftOp o ho)
        (castDen (P.leftOp_dom_eq o ho) (toVal P.H.fSort P.H.toDen _ x)) = P.O₁.ioW o x)
    {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (e : Expr P.O₁ Γ t) (he : ExprOps P.PLeft e) (ρ : Env Γ) :
    exprFitsW w enc₂ (P.liftExpr e he) (mapEnv P.H.fSort P.H.toDen ρ) ↔
    exprFitsW w enc₁ e ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | add a b iha ihb =>
      have ha : (P.liftExpr a he.1).eval _ = a.eval ρ := P.liftExpr_eval a he.1 ρ
      have hb : (P.liftExpr b he.2).eval _ = b.eval ρ := P.liftExpr_eval b he.2 ρ
      change (exprFitsW w enc₂ (P.liftExpr a he.1) _ ∧ exprFitsW w enc₂ (P.liftExpr b he.2) _ ∧
        Fits w ((P.liftExpr a he.1).eval _ + (P.liftExpr b he.2).eval _)) ↔ _
      rw [ha, hb]; exact and_congr (iha he.1 ρ) (and_congr (ihb he.2 ρ) Iff.rfl)
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb =>
      exact and_congr (iha he.1 ρ) (ihb he.2 ρ)
  | mulK k a iha =>
      have ha : (P.liftExpr a he).eval _ = a.eval ρ := P.liftExpr_eval a he ρ
      change (Fits w k ∧ exprFitsW w enc₂ (P.liftExpr a he) _ ∧
        Fits w (k * (P.liftExpr a he).eval _)) ↔ _
      rw [ha]; exact and_congr_right fun _ => and_congr (iha he ρ) Iff.rfl
  | divK _ _ iha | modK _ _ iha => exact and_congr_right fun _ => iha he ρ
  | not _ iha | fst _ iha | snd _ iha | inl _ iha | inr _ iha | some _ iha
  | len _ iha | tconst _ iha => exact iha he ρ
  | ite c a b ihc iha ihb =>
      have hc : (P.liftExpr c he.1).eval _ = c.eval ρ := P.liftExpr_eval c he.1 ρ
      change (exprFitsW w enc₂ (P.liftExpr c he.1) _ ∧
        (if (P.liftExpr c he.1).eval _ then exprFitsW w enc₂ (P.liftExpr a he.2.1) _
         else exprFitsW w enc₂ (P.liftExpr b he.2.2) _)) ↔ _
      rw [hc]; refine and_congr (ihc he.1 ρ) ?_
      cases c.eval ρ <;> [exact ihb he.2.2 ρ; exact iha he.2.1 ρ]
  | caseOpt e n s ihe ihn ihs =>
      have hev := P.liftExpr_eval e he.1 ρ
      dsimp only [liftExpr, mapExpr, exprUnInl, exprFitsW]
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (exprUnInl (mapExpr P.H e) (P.mapExpr_isInlOp e he.1)).eval
              (mapEnv P.H.fSort P.H.toDen ρ) = none := hev.trans (by rw [h2]; rfl)
          rw [h1]; exact and_congr (ihe he.1 ρ) (ihn he.2.1 ρ)
      | some x =>
          have h1 : (exprUnInl (mapExpr P.H e) (P.mapExpr_isInlOp e he.1)).eval
              (mapEnv P.H.fSort P.H.toDen ρ) = some (toVal P.H.fSort P.H.toDen _ x) :=
            hev.trans (by rw [h2]; rfl)
          rw [h1]; exact and_congr (ihe he.1 ρ) (ihs he.2.2 (.cons x ρ))
  | caseSum e l r ihe ihl ihr =>
      have hev := P.liftExpr_eval e he.1 ρ
      dsimp only [liftExpr, mapExpr, exprUnInl, exprFitsW]
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (exprUnInl (mapExpr P.H e) (P.mapExpr_isInlOp e he.1)).eval
              (mapEnv P.H.fSort P.H.toDen ρ) = .inl (toVal P.H.fSort P.H.toDen _ x) :=
            hev.trans (by rw [h2]; rfl)
          rw [h1]; exact and_congr (ihe he.1 ρ) (ihl he.2.1 (.cons x ρ))
      | inr y =>
          have h1 : (exprUnInl (mapExpr P.H e) (P.mapExpr_isInlOp e he.1)).eval
              (mapEnv P.H.fSort P.H.toDen ρ) = .inr (toVal P.H.fSort P.H.toDen _ y) :=
            hev.trans (by rw [h2]; rfl)
          rw [h1]; exact and_congr (ihe he.1 ρ) (ihr he.2.2 (.cons y ρ))
  | letE a b iha ihb =>
      have ha := P.liftExpr_eval a he.1 ρ
      change (exprFitsW w enc₂ (P.liftExpr a he.1) _ ∧
        exprFitsW w enc₂ (P.liftExpr b he.2) (.cons ((P.liftExpr a he.1).eval _) _)) ↔ _
      rw [ha]; exact and_congr (iha he.1 ρ) (ihb he.2 (.cons (a.eval ρ) ρ))
  | op o a iha =>
      let p₂ := P.fLeftOp o he.1
      let x' := castDen (P.leftOp_dom_eq o he.1) (toVal P.H.fSort P.H.toDen _ (a.eval ρ))
      have ha : (castExpr (P.leftOp_dom_eq o he.1) (P.liftExpr a he.2)).eval
          (mapEnv P.H.fSort P.H.toDen ρ) = x' := by
        rw [castExpr_eval, P.liftExpr_eval a he.2 ρ]
      erw [P.liftExpr_op o a he, exprFitsW_castExpr_iff]
      dsimp only [exprFitsW]; erw [exprFitsW_castExpr_iff, ha]
      have hEvalEq : P.O₂.eval p₂ x' =
          castDen (P.leftOp_cod_eq o he.1) (toVal P.H.fSort P.H.toDen _ (P.O₁.eval o (a.eval ρ))) := by
        have hEv := P.H.eval_eq o (a.eval ρ)
        generalize P.H.dom_eq o = hd at hEv
        generalize P.H.cod_eq o = hc at hEv
        revert hd hc hEv; rw [P.hLeftOp o he.1]; intro hd hc hEv
        have hd0 : hd = P.leftOp_dom_eq o he.1 := Subsingleton.elim _ _
        have hc0 : hc = P.leftOp_cod_eq o he.1 := Subsingleton.elim _ _
        subst hd0; subst hc0; exact hEv
      have h2 : ValFitsW w enc₂ (P.O₂.cod p₂) (P.O₂.eval p₂ x') ↔
          ValFitsW w enc₁ (P.O₁.cod o) (P.O₁.eval o (a.eval ρ)) :=
        (iff_of_eq (congrArg (ValFitsW w enc₂ (P.O₂.cod p₂)) hEvalEq)).trans
          ((valFitsW_castDen _ _).trans (P.valFitsW_toVal_iff hEnc _ _))
      have h3 : Fits w (opFitsK * w * (P.O₂.ioW p₂ x' + 1)) ↔
          Fits w (opFitsK * w * (P.O₁.ioW o (a.eval ρ) + 1)) :=
        iff_of_eq (congrArg (fun k => Fits w (opFitsK * w * (k + 1))) (hIoW o he.1 (a.eval ρ)))
      exact and_congr (iha he.2 ρ) (and_congr h2 h3)
  | cons x l ihx ihl =>
      have hl : (P.liftExpr l he.2).eval _ = (l.eval ρ).map (toVal P.H.fSort P.H.toDen _) :=
        P.liftExpr_eval l he.2 ρ
      change (exprFitsW w enc₂ (P.liftExpr x he.1) _ ∧ exprFitsW w enc₂ (P.liftExpr l he.2) _ ∧
        Fits w (((P.liftExpr l he.2).eval _).length + 1)) ↔ _
      rw [hl, List.length_map]; exact and_congr (ihx he.1 ρ) (and_congr (ihl he.2 ρ) Iff.rfl)
  | appendL _ _ _ iha ihb => exact and_congr_right fun _ => and_congr (iha he.1 ρ) (ihb he.2 ρ)
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      have hl : (P.liftExpr l he.1).eval _ = (l.eval ρ).map (toVal P.H.fSort P.H.toDen _) :=
        P.liftExpr_eval l he.1 ρ
      change (Fits w K ∧ exprFitsW w enc₂ (P.liftExpr l he.1) _ ∧
        ∀ y ∈ ((P.liftExpr l he.1).eval _).take K, exprFitsW w enc₂ (P.liftExpr p he.2) (.cons y _)) ↔ _
      rw [hl, ← List.map_take, List.forall_mem_map]
      exact and_congr_right fun _ => and_congr (ihl he.1 ρ)
        (forall_congr' fun x => imp_congr_right fun _ => ihp he.2 (.cons x ρ))
  | @foldrB _ u_el t_acc K l z f ihl ihz ihf =>
      let ρ' := mapEnv P.H.fSort P.H.toDen ρ
      have hl : (P.liftExpr l he.1).eval ρ' = (l.eval ρ).map (toVal P.H.fSort P.H.toDen u_el) :=
        P.liftExpr_eval l he.1 ρ
      have hz : (P.liftExpr z he.2.1).eval ρ' = toVal P.H.fSort P.H.toDen t_acc (z.eval ρ) :=
        P.liftExpr_eval z he.2.1 ρ
      change (Fits w K ∧ exprFitsW w enc₂ (P.liftExpr l he.1) ρ' ∧
        exprFitsW w enc₂ (P.liftExpr z he.2.1) ρ' ∧ _) ↔ _
      erw [hl, hz, ← List.map_take]
      refine and_congr_right fun _ => and_congr (ihl he.1 ρ) (and_congr (ihz he.2.1 ρ) ?_)
      have hFold : ∀ (xs : List u_el.denote),
          (xs.map (toVal P.H.fSort P.H.toDen u_el)).foldr
            (fun y acc => (P.liftExpr f he.2.2).eval (.cons y (.cons acc ρ')))
            (toVal P.H.fSort P.H.toDen t_acc (z.eval ρ)) =
          toVal P.H.fSort P.H.toDen t_acc
            (xs.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) (z.eval ρ)) :=
        list_foldr_map_hom (toVal P.H.fSort P.H.toDen u_el) (toVal P.H.fSort P.H.toDen t_acc)
          (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun y acc => (P.liftExpr f he.2.2).eval (.cons y (.cons acc ρ')))
          (fun x acc => P.liftExpr_eval f he.2.2 (.cons x (.cons acc ρ))) (z.eval ρ)
      constructor
      · intro h j x hxj
        have hyj : (((l.eval ρ).take K).map (toVal P.H.fSort P.H.toDen u_el))[j]? =
            some (toVal P.H.fSort P.H.toDen u_el x) := by rw [List.getElem?_map, hxj]; rfl
        have hj := h j (toVal P.H.fSort P.H.toDen u_el x) hyj
        erw [← List.map_drop, hFold] at hj; exact (ihf he.2.2 (.cons x (.cons _ ρ))).1 hj
      · intro h j y hyj
        rw [List.getElem?_map, Option.map_eq_some_iff] at hyj
        obtain ⟨x, hxj, rfl⟩ := hyj
        erw [← List.map_drop, hFold]; exact (ihf he.2.2 (.cons x (.cons _ ρ))).2 (h j x hxj)
  | tset _ _ _ ihm ihi iha => exact and_congr (ihm he.1 ρ) (and_congr (ihi he.2.1 ρ) (iha he.2.2 ρ))

theorem exprWork_liftExpr_eq
    (opW₁ : (o : P.O₁.Op) → (P.O₁.dom o).denote → Nat)
    (opW₂ : (o : P.O₂.Op) → (P.O₂.dom o).denote → Nat)
    (hOpW : ∀ (o : P.O₁.Op) (ho : P.PLeft o) (x : (P.O₁.dom o).denote),
      opW₂ (P.fLeftOp o ho)
        (castDen (P.leftOp_dom_eq o ho) (toVal P.H.fSort P.H.toDen _ x)) = opW₁ o x)
    {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (e : Expr P.O₁ Γ t) (he : ExprOps P.PLeft e) (ρ : Env Γ) :
    exprWork opW₂ (P.liftExpr e he) (mapEnv P.H.fSort P.H.toDen ρ) = exprWork opW₁ e ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      have ha := P.liftExpr_eval a he.2 ρ
      erw [P.liftExpr_op o a he, exprWork_castExpr]; dsimp only [exprWork]
      erw [exprWork_castExpr, castExpr_eval, iha he.2 ρ, ha]
      exact congrArg (exprWork opW₁ a ρ + ·) (hOpW o he.1 (a.eval ρ))
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => exact iha he ρ
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => exact congrArg₂ (· + ·) (iha he.1 ρ) (ihb he.2 ρ)
  | letE a b iha ihb =>
      have ha := P.liftExpr_eval a he.1 ρ
      change exprWork opW₂ (P.liftExpr a he.1) _ +
          exprWork opW₂ (P.liftExpr b he.2) (.cons ((P.liftExpr a he.1).eval _) _) = _
      rw [ha]; exact congrArg₂ (· + ·) (iha he.1 ρ) (ihb he.2 (.cons (a.eval ρ) ρ))
  | ite _ _ _ ihc iha ihb =>
      exact congrArg₂ (· + ·) (ihc he.1 ρ) (congrArg₂ max (iha he.2.1 ρ) (ihb he.2.2 ρ))
  | caseOpt e n s ihe ihn ihs =>
      have hev := P.liftExpr_eval e he.1 ρ
      change exprWork opW₂ (P.liftExpr e he.1) _ +
          Option.elim ((P.liftExpr e he.1).eval _) (exprWork opW₂ (P.liftExpr n he.2.1) _)
            (fun y => exprWork opW₂ (P.liftExpr s he.2.2) (.cons y _)) = _
      refine congrArg₂ (· + ·) (ihe he.1 ρ) ((option_elim_map_eq hev _ _).trans ?_)
      cases e.eval ρ with
      | none => exact ihn he.2.1 ρ | some x => exact ihs he.2.2 (.cons x ρ)
  | caseSum e l r ihe ihl ihr =>
      have hev := P.liftExpr_eval e he.1 ρ
      change exprWork opW₂ (P.liftExpr e he.1) _ +
          Sum.elim (fun y => exprWork opW₂ (P.liftExpr l he.2.1) (.cons y _))
            (fun y => exprWork opW₂ (P.liftExpr r he.2.2) (.cons y _))
            ((P.liftExpr e he.1).eval _) = _
      refine congrArg₂ (· + ·) (ihe he.1 ρ) ((sum_elim_map_eq hev _ _).trans ?_)
      cases e.eval ρ with
      | inl x => exact ihl he.2.1 (.cons x ρ) | inr x => exact ihr he.2.2 (.cons x ρ)
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      have hl : (P.liftExpr l he.1).eval _ = (l.eval ρ).map (toVal P.H.fSort P.H.toDen _) :=
        P.liftExpr_eval l he.1 ρ
      change exprWork opW₂ (P.liftExpr l he.1) _ +
          Computational.Proofs.ReductionDsl.CostAlg.Work.loopX K ((P.liftExpr l he.1).eval _)
            (fun y => exprWork opW₂ (P.liftExpr p he.2) (.cons y _)) = _
      refine congrArg₂ (· + ·) (ihl he.1 ρ) ?_
      dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.loopX]
      rw [hl, ← List.map_take, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun x _ => ihp he.2 (.cons x ρ))
  | @foldrB _ u_el t_acc K l z f ihl ihz ihf =>
      let ρ' := mapEnv P.H.fSort P.H.toDen ρ
      have hl : (P.liftExpr l he.1).eval ρ' = (l.eval ρ).map (toVal P.H.fSort P.H.toDen u_el) :=
        P.liftExpr_eval l he.1 ρ
      have hz : (P.liftExpr z he.2.1).eval ρ' = toVal P.H.fSort P.H.toDen t_acc (z.eval ρ) :=
        P.liftExpr_eval z he.2.1 ρ
      change exprWork opW₂ (P.liftExpr l he.1) ρ' + exprWork opW₂ (P.liftExpr z he.2.1) ρ' +
          foldrX (fun y acc => (P.liftExpr f he.2.2).eval (.cons y (.cons acc ρ')))
            (fun y acc => exprWork opW₂ (P.liftExpr f he.2.2) (.cons y (.cons acc ρ')))
            (((P.liftExpr l he.1).eval ρ').take K) ((P.liftExpr z he.2.1).eval ρ') = _
      rw [hl, hz, ← List.map_take]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (ihl he.1 ρ) (ihz he.2.1 ρ))
        (foldrX_map_hom (toVal P.H.fSort P.H.toDen u_el) (toVal P.H.fSort P.H.toDen t_acc)
          (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun y acc => (P.liftExpr f he.2.2).eval (.cons y (.cons acc ρ')))
          (fun x acc => P.liftExpr_eval f he.2.2 (.cons x (.cons acc ρ)))
          (fun x acc => exprWork opW₁ f (.cons x (.cons acc ρ)))
          (fun y acc => exprWork opW₂ (P.liftExpr f he.2.2) (.cons y (.cons acc ρ')))
          (fun x acc => ihf he.2.2 (.cons x (.cons acc ρ)))
          ((l.eval ρ).take K) (z.eval ρ))
  | tset _ _ _ ihm ihi iha =>
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (ihm he.1 ρ) (ihi he.2.1 ρ)) (iha he.2.2 ρ)

theorem gsupp_liftComp_iff (A : AnsPred P.IComp) :
    ∀ {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t),
      SimpleComp c → CompOps P.PLeft c → ∀ (ρ : Env Γ) (y' : (mapTy P.H.fSort t).denote),
      y' ∈ gsupp P.IComp A (wireEval (P.liftComp c) (mapEnv P.H.fSort P.H.toDen ρ)) ↔
      ∃ y ∈ gsupp P.I₁ (P.pullAns A) (wireEval c ρ), y' = toVal P.H.fSort P.H.toDen t y
  | _, _, .ret e, _, hc, ρ, y' => by
      rw [P.liftComp_ret e hc]; dsimp only [wireEval]
      rw [mem_gsupp_pure_iff, P.liftExpr_eval e hc ρ]
      exact ⟨fun h => ⟨e.eval ρ, (mem_gsupp_pure_iff _ _).2 rfl, h⟩,
        fun ⟨y, hy, h⟩ => h.trans (congrArg _ ((mem_gsupp_pure_iff _ _).1 hy))⟩
  | _, _, .query g e, _, hc, ρ, y' => by
      erw [P.liftComp_query g e hc, wireEval_castComp, mem_gsupp_castDen_map_iff]
      dsimp only [wireEval]
      erw [gsupp_query_iff, castExpr_eval, P.liftExpr_eval e hc ρ]
      have hInv : ∀ z, castDen (P.toCompTag_cod_eq g).symm.symm z =
          castDen (P.toCompTag_cod_eq g) z := fun _ => rfl
      erw [hInv]
      constructor
      · intro hy'
        refine ⟨P.ofVal _ y', ?_, (P.toVal_ofVal _ y').symm⟩
        erw [gsupp_query_iff]; dsimp only [pullAns]; erw [P.toVal_ofVal]; exact hy'
      · rintro ⟨y, hy, rfl⟩; erw [gsupp_query_iff] at hy; exact hy
  | _, _, .bind c k, hs, hc, ρ, y' => by
      rw [P.liftComp_bind]; dsimp only [wireEval]; simp only [mem_gsupp_bind_iff]
      constructor
      · rintro ⟨x', hx', hy'⟩
        obtain ⟨x, hx, rfl⟩ := (gsupp_liftComp_iff A c hs.1 hc.1 ρ x').1 hx'
        obtain ⟨y, hy, rfl⟩ := (gsupp_liftComp_iff A k hs.2 hc.2 (.cons x ρ) y').1 hy'
        exact ⟨y, ⟨x, hx, hy⟩, rfl⟩
      · rintro ⟨y, ⟨x, hx, hy⟩, rfl⟩
        exact ⟨toVal P.H.fSort P.H.toDen _ x,
          (gsupp_liftComp_iff A c hs.1 hc.1 ρ _).2 ⟨x, hx, rfl⟩,
          (gsupp_liftComp_iff A k hs.2 hc.2 (.cons x ρ) _).2 ⟨y, hy, rfl⟩⟩
  | _, _, .ite b c d, hs, hc, ρ, y' => by
      rw [P.liftComp_ite b hc.1]
      have hb : (P.liftExpr b hc.1).eval _ = b.eval ρ := P.liftExpr_eval b hc.1 ρ
      dsimp only [wireEval]; rw [hb]
      cases b.eval ρ <;>
        [exact gsupp_liftComp_iff A d hs.2 hc.2.2 ρ y';
         exact gsupp_liftComp_iff A c hs.1 hc.2.1 ρ y']
  | _, _, .caseOpt e n s, hs, hc, ρ, y' => by
      rw [P.liftComp_caseOpt e hc.1]; have hev := P.liftExpr_eval e hc.1 ρ
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) = none := by
            rw [hev, h2]; rfl
          simp only [wireEval, h1, h2]; exact gsupp_liftComp_iff A n hs.1 hc.2.1 ρ y'
      | some x =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) =
              some (toVal P.H.fSort P.H.toDen _ x) := by rw [hev, h2]; rfl
          simp only [wireEval, h1, h2]; exact gsupp_liftComp_iff A s hs.2 hc.2.2 (.cons x ρ) y'
  | _, _, .caseSum e l r, hs, hc, ρ, y' => by
      rw [P.liftComp_caseSum e hc.1]; have hev := P.liftExpr_eval e hc.1 ρ
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) =
              .inl (toVal P.H.fSort P.H.toDen _ x) := by rw [hev, h2]; rfl
          simp only [wireEval, h1, h2]; exact gsupp_liftComp_iff A l hs.1 hc.2.1 (.cons x ρ) y'
      | inr x =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) =
              .inr (toVal P.H.fSort P.H.toDen _ x) := by rw [hev, h2]; rfl
          simp only [wireEval, h1, h2]; exact gsupp_liftComp_iff A r hs.2 hc.2.2 (.cons x ρ) y'
  | _, _, .sample _ _, hs, _, _, _ | _, _, .iter _ _ _, hs, _, _, _
  | _, _, .findM _ _ _, hs, _, _, _ | _, _, .anyM _ _ _, hs, _, _, _
  | _, _, .mapM _ _ _, hs, _, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _, _
  | _, _, .foldM _ _ _ _, hs, _, _, _ => nomatch hs

theorem compFitsW_liftComp_iff {w : Nat}
    {enc₁ : (b : P.S₁.Base) → P.S₁.den b → List Bool}
    {enc₂ : (b : P.S₂.Base) → P.S₂.den b → List Bool}
    (hEnc : ∀ b x, enc₂ (P.H.fSort b) (P.H.toDen b x) = enc₁ b x)
    (hIoW : ∀ (o : P.O₁.Op) (ho : P.PLeft o) (x : (P.O₁.dom o).denote),
      P.O₂.ioW (P.fLeftOp o ho)
        (castDen (P.leftOp_dom_eq o ho) (toVal P.H.fSort P.H.toDen _ x)) = P.O₁.ioW o x)
    (A : AnsPred P.IComp) :
    ∀ {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t),
      SimpleComp c → CompOps P.PLeft c → ∀ (ρ : Env Γ),
      compFitsW w enc₂ A (P.liftComp c) (mapEnv P.H.fSort P.H.toDen ρ) ↔
      compFitsW w enc₁ (P.pullAns A) c ρ
  | _, _, .ret e, _, hc, ρ => by
      rw [P.liftComp_ret e hc]; exact P.exprFitsW_liftExpr_iff hEnc hIoW e hc ρ
  | _, _, .query g e, _, hc, ρ => by
      erw [P.liftComp_query g e hc, compFitsW_castComp_iff]; dsimp only [compFitsW]
      erw [exprFitsW_castExpr_iff, P.exprFitsW_liftExpr_iff hEnc hIoW e hc ρ,
        castExpr_eval, P.liftExpr_eval e hc ρ]
      refine and_congr_right fun _ => ?_
      let hCod := P.toCompTag_cod_eq g
      constructor
      · intro h y hy
        exact (P.valFitsW_toVal_iff hEnc _ y).1 ((valFitsW_castDen hCod _).1 (h _ hy))
      · intro h y' hy'
        have hy : P.pullAns A g (e.eval ρ) (P.ofVal _ (castDen hCod.symm y')) := by
          dsimp only [pullAns]; erw [P.toVal_ofVal, castDen_symm_cancel hCod y']; exact hy'
        have hv := (valFitsW_castDen hCod _).2 ((P.valFitsW_toVal_iff hEnc _ _).2 (h _ hy))
        erw [P.toVal_ofVal, castDen_symm_cancel hCod y'] at hv; exact hv
  | _, _, .bind c k, hs, hc, ρ => by
      have ih1 := compFitsW_liftComp_iff (w := w) hEnc hIoW A c hs.1 hc.1 ρ
      have hgs := P.gsupp_liftComp_iff A c hs.1 hc.1 ρ
      rw [P.liftComp_bind]; dsimp only [compFitsW]
      refine and_congr ih1 ?_
      constructor
      · intro h x hx
        obtain ⟨hxV, hkF⟩ := h (toVal P.H.fSort P.H.toDen _ x) ((hgs _).2 ⟨x, hx, rfl⟩)
        exact ⟨(P.valFitsW_toVal_iff hEnc _ x).1 hxV,
          (compFitsW_liftComp_iff (w := w) hEnc hIoW A k hs.2 hc.2 (.cons x ρ)).1 hkF⟩
      · intro h x' hx'
        obtain ⟨x, hx, rfl⟩ := (hgs x').1 hx'
        obtain ⟨hxV, hkF⟩ := h x hx
        exact ⟨(P.valFitsW_toVal_iff hEnc _ x).2 hxV,
          (compFitsW_liftComp_iff (w := w) hEnc hIoW A k hs.2 hc.2 (.cons x ρ)).2 hkF⟩
  | _, _, .ite b c d, hs, hc, ρ => by
      rw [P.liftComp_ite b hc.1]
      have hb := P.liftExpr_eval b hc.1 ρ
      have hbf := P.exprFitsW_liftExpr_iff (w := w) hEnc hIoW b hc.1 ρ
      cases h2 : b.eval ρ with
      | false =>
          have h1 : (P.liftExpr b hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) = false := by
            rw [hb, h2]; rfl
          simp only [compFitsW, h1, h2, Bool.false_eq_true, ↓reduceIte]
          exact and_congr hbf (compFitsW_liftComp_iff (w := w) hEnc hIoW A d hs.2 hc.2.2 ρ)
      | true =>
          have h1 : (P.liftExpr b hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) = true := by
            rw [hb, h2]; rfl
          simp only [compFitsW, h1, h2, ↓reduceIte]
          exact and_congr hbf (compFitsW_liftComp_iff (w := w) hEnc hIoW A c hs.1 hc.2.1 ρ)
  | _, _, .caseOpt e n s, hs, hc, ρ => by
      rw [P.liftComp_caseOpt e hc.1]
      have hev := P.liftExpr_eval e hc.1 ρ
      have hef := P.exprFitsW_liftExpr_iff (w := w) hEnc hIoW e hc.1 ρ
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) = none := by
            rw [hev, h2]; rfl
          simp only [compFitsW, h1, h2]
          exact and_congr hef (compFitsW_liftComp_iff (w := w) hEnc hIoW A n hs.1 hc.2.1 ρ)
      | some x =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) =
              some (toVal P.H.fSort P.H.toDen _ x) := by rw [hev, h2]; rfl
          simp only [compFitsW, h1, h2]
          exact and_congr hef (compFitsW_liftComp_iff (w := w) hEnc hIoW A s hs.2 hc.2.2 (.cons x ρ))
  | _, _, .caseSum e l r, hs, hc, ρ => by
      rw [P.liftComp_caseSum e hc.1]
      have hev := P.liftExpr_eval e hc.1 ρ
      have hef := P.exprFitsW_liftExpr_iff (w := w) hEnc hIoW e hc.1 ρ
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) =
              .inl (toVal P.H.fSort P.H.toDen _ x) := by rw [hev, h2]; rfl
          simp only [compFitsW, h1, h2]
          exact and_congr hef (compFitsW_liftComp_iff (w := w) hEnc hIoW A l hs.1 hc.2.1 (.cons x ρ))
      | inr x =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) =
              .inr (toVal P.H.fSort P.H.toDen _ x) := by rw [hev, h2]; rfl
          simp only [compFitsW, h1, h2]
          exact and_congr hef (compFitsW_liftComp_iff (w := w) hEnc hIoW A r hs.2 hc.2.2 (.cons x ρ))
  | _, _, .sample _ _, hs, _, _ | _, _, .iter _ _ _, hs, _, _
  | _, _, .findM _ _ _, hs, _, _ | _, _, .anyM _ _ _, hs, _, _
  | _, _, .mapM _ _ _, hs, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _
  | _, _, .foldM _ _ _ _, hs, _, _ => nomatch hs

theorem compQFit_liftComp_iff (A : AnsPred P.IComp)
    (Q : ∀ g : P.IComp.Tag, (P.IComp.dom g).denote → Prop) :
    ∀ {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t),
      SimpleComp c → CompOps P.PLeft c → ∀ (ρ : Env Γ),
      compQFit A Q (P.liftComp c) (mapEnv P.H.fSort P.H.toDen ρ) ↔
      compQFit (P.pullAns A) (P.pullQDom Q) c ρ
  | _, _, .ret e, _, hc, ρ => by rw [P.liftComp_ret e hc]; exact Iff.rfl
  | _, _, .query g e, _, hc, ρ => by
      erw [P.liftComp_query g e hc, compQFit_castComp_iff]; dsimp only [compQFit]
      erw [castExpr_eval, P.liftExpr_eval e hc ρ]; exact Iff.rfl
  | _, _, .bind c k, hs, hc, ρ => by
      have ih1 := compQFit_liftComp_iff A Q c hs.1 hc.1 ρ
      have hgs := P.gsupp_liftComp_iff A c hs.1 hc.1 ρ
      rw [P.liftComp_bind]; dsimp only [compQFit]
      refine and_congr ih1 ?_
      constructor
      · intro h x hx
        exact (compQFit_liftComp_iff A Q k hs.2 hc.2 (.cons x ρ)).1
          (h _ ((hgs _).2 ⟨x, hx, rfl⟩))
      · intro h x' hx'
        obtain ⟨x, hx, rfl⟩ := (hgs x').1 hx'
        exact (compQFit_liftComp_iff A Q k hs.2 hc.2 (.cons x ρ)).2 (h x hx)
  | _, _, .ite b c d, hs, hc, ρ => by
      rw [P.liftComp_ite b hc.1]
      have hb : (P.liftExpr b hc.1).eval _ = b.eval ρ := P.liftExpr_eval b hc.1 ρ
      dsimp only [compQFit]; rw [hb]
      cases b.eval ρ <;>
        [exact compQFit_liftComp_iff A Q d hs.2 hc.2.2 ρ;
         exact compQFit_liftComp_iff A Q c hs.1 hc.2.1 ρ]
  | _, _, .caseOpt e n s, hs, hc, ρ => by
      rw [P.liftComp_caseOpt e hc.1]; have hev := P.liftExpr_eval e hc.1 ρ
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) = none := by
            rw [hev, h2]; rfl
          simp only [compQFit, h1, h2]; exact compQFit_liftComp_iff A Q n hs.1 hc.2.1 ρ
      | some x =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) =
              some (toVal P.H.fSort P.H.toDen _ x) := by rw [hev, h2]; rfl
          simp only [compQFit, h1, h2]; exact compQFit_liftComp_iff A Q s hs.2 hc.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, hs, hc, ρ => by
      rw [P.liftComp_caseSum e hc.1]; have hev := P.liftExpr_eval e hc.1 ρ
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) =
              .inl (toVal P.H.fSort P.H.toDen _ x) := by rw [hev, h2]; rfl
          simp only [compQFit, h1, h2]; exact compQFit_liftComp_iff A Q l hs.1 hc.2.1 (.cons x ρ)
      | inr x =>
          have h1 : (P.liftExpr e hc.1).eval (mapEnv P.H.fSort P.H.toDen ρ) =
              .inr (toVal P.H.fSort P.H.toDen _ x) := by rw [hev, h2]; rfl
          simp only [compQFit, h1, h2]; exact compQFit_liftComp_iff A Q r hs.2 hc.2.2 (.cons x ρ)
  | _, _, .sample _ _, hs, _, _ | _, _, .iter _ _ _, hs, _, _
  | _, _, .findM _ _ _, hs, _, _ | _, _, .anyM _ _ _, hs, _, _
  | _, _, .mapM _ _ _, hs, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _
  | _, _, .foldM _ _ _ _, hs, _, _ => nomatch hs

theorem wireQDom_liftComp_of_compQFit (A : AnsPred P.IComp)
    (Q : ∀ g : P.IComp.Tag, (P.IComp.dom g).denote → Prop)
    {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t)
    (hs : SimpleComp c) (hc : CompOps P.PLeft c) (ρ : Env Γ)
    (hq : compQFit (P.pullAns A) (P.pullQDom Q) c ρ) :
    WireQDom P.IComp A Q (wireEval (P.liftComp c) (mapEnv P.H.fSort P.H.toDen ρ)) :=
  Computational.Proofs.WordRAM.Compile.CanonQueries.wireQDom_of_compQFit P.IComp _ _
    ((P.compQFit_liftComp_iff A Q c hs hc ρ).2 hq)

theorem dynX_liftComp_eq (A : AnsPred P.IComp) (W : SiteD P.O₂ P.IComp)
    (opW₁ : (o : P.O₁.Op) → (P.O₁.dom o).denote → Nat)
    (hOpW : ∀ (o : P.O₁.Op) (ho : P.PLeft o) (x : (P.O₁.dom o).denote),
      W.f (P.fLeftOp o ho)
        (castDen (P.leftOp_dom_eq o ho) (toVal P.H.fSort P.H.toDen _ x)) = opW₁ o x) :
    ∀ {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t),
      SimpleComp c → CompOps P.PLeft c → ∀ (ρ : Env Γ)
      (smpW₁ : (s : P.I₁.smp.Samp) → (P.I₁.smp.sDom s).denote → Nat := fun _ _ => 6),
      dynX A W (P.liftComp c) (mapEnv P.H.fSort P.H.toDen ρ) =
      dynX (P.pullAns A) (P.pullSiteD W opW₁ smpW₁) c ρ
  | _, _, .ret e, _, hc, ρ, _ => by
      rw [P.liftComp_ret e hc]; exact P.exprWork_liftExpr_eq opW₁ W.f hOpW e hc ρ
  | _, _, .query g e, _, hc, ρ, _ => by
      erw [P.liftComp_query g e hc, dynX_castComp]; dsimp only [dynX, pullSiteD]
      erw [exprWork_castExpr, P.exprWork_liftExpr_eq opW₁ W.f hOpW e hc ρ,
        castExpr_eval, P.liftExpr_eval e hc ρ]
  | _, _, .bind c k, hs, hc, ρ, smpW₁ => by
      have ih1 := dynX_liftComp_eq A W opW₁ hOpW c hs.1 hc.1 ρ smpW₁
      have hgs := P.gsupp_liftComp_iff A c hs.1 hc.1 ρ
      rw [P.liftComp_bind]; dsimp only [dynX]
      refine congrArg₂ (· + ·) ih1 (congrArg sSup ?_)
      ext v; simp only [Set.mem_image]
      constructor
      · rintro ⟨x', hx', rfl⟩
        obtain ⟨x, hx, rfl⟩ := (hgs x').1 hx'
        exact ⟨x, hx, (dynX_liftComp_eq A W opW₁ hOpW k hs.2 hc.2 (.cons x ρ) smpW₁).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨toVal P.H.fSort P.H.toDen _ x, (hgs _).2 ⟨x, hx, rfl⟩,
          dynX_liftComp_eq A W opW₁ hOpW k hs.2 hc.2 (.cons x ρ) smpW₁⟩
  | _, _, .ite b c d, hs, hc, ρ, smpW₁ => by
      rw [P.liftComp_ite b hc.1]
      have hb : (P.liftExpr b hc.1).eval _ = b.eval ρ := P.liftExpr_eval b hc.1 ρ
      have hbw := P.exprWork_liftExpr_eq opW₁ W.f hOpW b hc.1 ρ
      dsimp only [dynX, pullSiteD]; rw [hb, hbw]
      refine congrArg (exprWork opW₁ b ρ + ·) ?_
      cases b.eval ρ <;>
        [exact dynX_liftComp_eq A W opW₁ hOpW d hs.2 hc.2.2 ρ smpW₁;
         exact dynX_liftComp_eq A W opW₁ hOpW c hs.1 hc.2.1 ρ smpW₁]
  | _, _, .caseOpt e n s, hs, hc, ρ, smpW₁ => by
      rw [P.liftComp_caseOpt e hc.1]
      have he := P.liftExpr_eval e hc.1 ρ
      have hew := P.exprWork_liftExpr_eq opW₁ W.f hOpW e hc.1 ρ
      dsimp only [dynX, pullSiteD]
      refine congrArg₂ (· + ·) hew ((option_elim_map_eq he _ _).trans ?_)
      cases e.eval ρ with
      | none => exact dynX_liftComp_eq A W opW₁ hOpW n hs.1 hc.2.1 ρ smpW₁
      | some x => exact dynX_liftComp_eq A W opW₁ hOpW s hs.2 hc.2.2 (.cons x ρ) smpW₁
  | _, _, .caseSum e l r, hs, hc, ρ, smpW₁ => by
      rw [P.liftComp_caseSum e hc.1]
      have he := P.liftExpr_eval e hc.1 ρ
      have hew := P.exprWork_liftExpr_eq opW₁ W.f hOpW e hc.1 ρ
      dsimp only [dynX, pullSiteD]
      refine congrArg₂ (· + ·) hew ((sum_elim_map_eq he _ _).trans ?_)
      cases e.eval ρ with
      | inl x => exact dynX_liftComp_eq A W opW₁ hOpW l hs.1 hc.2.1 (.cons x ρ) smpW₁
      | inr x => exact dynX_liftComp_eq A W opW₁ hOpW r hs.2 hc.2.2 (.cons x ρ) smpW₁
  | _, _, .sample _ _, hs, _, _, _ | _, _, .iter _ _ _, hs, _, _, _
  | _, _, .findM _ _ _, hs, _, _, _ | _, _, .anyM _ _ _, hs, _, _, _
  | _, _, .mapM _ _ _, hs, _, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _, _
  | _, _, .foldM _ _ _ _, hs, _, _, _ => nomatch hs

theorem liftMidComp_all_static {Γ : List (Ty P.S₂)} {t : Ty P.S₂}
    (c : Comp (Ops.sum P.O₂ P.O₃) P.I₂ Γ t)
    (hNs : NoSamples c) (hInl : CompOps IsInlOp c) :
    NoSamples (P.liftMidComp c) ∧
    (P.liftMidComp c).cost = c.cost ∧
    (P.liftMidComp c).size = c.size ∧
    (∀ ρ, costAtS (P.liftMidComp c) ρ = costAtS c ρ) ∧
    (∀ sp : AstCostSpec P.S₂ P.O₂ P.IComp,
      astCompM sp (P.liftMidComp c) =
        astCompM (pullSpecWithOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl
          (pullSpecInlR _ P.Rt (pullSpecInlOp (O₂ := P.O₃) sp))) (reSampC P.fS c)) := by
  have hReInl : CompOps IsInlOp (reSampC P.fS c) :=
    (Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC P.fS IsInlOp c).2 hInl
  have hReTbl : CompOps (fun o => P.tbl o = none) (reSampC P.fS c) :=
    compOps_mono P.hTblNone (reSampC P.fS c) hReInl
  have hReNs : NoSamples (reSampC P.fS c) := noSamples_reSampC P.fS c hNs
  have hLiftNs := noSamples_liftC_of_untabled (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl
    (reSampC P.fS c) hReNs hReTbl
  have hInlNs := noSamples_inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt _ hLiftNs
  obtain ⟨lc, ls, _, la⟩ := liftC_metrics_of_untabled_noSamples (reSampI P.I₂ P.fS) P.Emb P.tbl
    P.stbl (reSampC P.fS c) hReNs hReTbl
  obtain ⟨ic, is_, _, ia⟩ := inlR_metrics (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt _
  refine ⟨noSamples_compUnInl _ (P.hPostInl c) hInlNs,
    (compUnInl_cost _ _).trans (ic.trans (lc.trans (cost_reSampC P.fS c))),
    (compUnInl_size _ _).trans (is_.trans (ls.trans (size_reSampC P.fS c))),
    fun ρ => (compUnInl_costAtS _ _ ρ).trans ((ia ρ).trans ((la ρ).trans
      (reSampC_costAtS_of_noSamples P.fS c hNs ρ))),
    fun sp => ?_⟩
  rw [liftMidComp, astCompM_compUnInl, astCompM_inlR,
    astCompM_liftC_of_untabled_noSamples _ _ _ _ _ _ hReNs hReTbl]

theorem liftMidComp_simple_queries {Γ : List (Ty P.S₂)} {t : Ty P.S₂}
    (c : Comp (Ops.sum P.O₂ P.O₃) P.I₂ Γ t) (hS : SimpleComp c) (hInl : CompOps IsInlOp c) :
    SimpleComp (P.liftMidComp c) ∧
    (P.liftMidComp c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  have hReInl : CompOps IsInlOp (reSampC P.fS c) :=
    (Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC P.fS IsInlOp c).2 hInl
  have hReTbl : CompOps (fun o => P.tbl o = none) (reSampC P.fS c) :=
    compOps_mono P.hTblNone (reSampC P.fS c) hReInl
  obtain ⟨s1, q1⟩ := reSampC_simple_queries (f := P.fS) c hS
  obtain ⟨s2, q2⟩ := liftC_simple_queries P.Emb P.tbl P.stbl (reSampC P.fS c) s1 hReTbl
  obtain ⟨s3, q3⟩ := inlR_simple_queries (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt _ s2
  obtain ⟨s4, q4⟩ := compUnInl_simple_queries _ (P.hPostInl c) s3
  exact ⟨s4, q4.trans (q3.trans (q2.trans q1))⟩

end SimplePipeline

end SimplePipeline

end Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
