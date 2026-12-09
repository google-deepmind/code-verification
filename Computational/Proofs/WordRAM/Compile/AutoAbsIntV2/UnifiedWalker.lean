/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
-- proof-setup: allow-public-import (`AutoOKRel`, `AutoOKRelAcc`, `AutoExprOKRel` in rules & tactics)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (`PipeBundle` unwrapping in `auto_comp_v2` & `auto_static_v2`)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe
-- proof-setup: allow-public-import (`AstTactic` delegation in `auto_static_v2`)
public import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unified Proof-Producing `MetaM` Abstract-Interpretation & Static Walker (`Compile/AutoAbsIntV2/UnifiedWalker`)

Untrusted proof automation (`std3` axioms only — zero `native_decide`, zero `bv_decide`, zero
`unsafe`, zero `maxHeartbeats 0`).

Provides three unified proof-producing tactics fixing all Wave 2 blockers:

1. **`auto_expr_v2`**: complete 32+-constructor `ReductionDsl.Expr` walker (`AutoExprOKRel` and
   legacy `AutoExprOK`) with explicit `@`-argument prefix emission, `(op, absVal)` memoization
   cache, `RelOpHooks` / `OpAbsHooks` support, tag-based dead-branch pruning (`BoolAbs`/`OptTag`/
   `SumTag`), join-free checking mode, `Expr.renameM`, and `noGrowNatB` fast path.
2. **`auto_comp_v2`**: complete 13-constructor `ReductionDsl.Comp` walker (`AutoOKRel`,
   `AutoOKRelAcc`, and legacy `AutoOK` / `AutoOKAcc`) with:
   - transparent `PipeBundle.liftComp` unwrapping (zero manual `liftSessReC_*` boilerplate),
   - full loop coverage (`iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`, `foldM`),
   - general `.bind c k` (via `autoOKRelAcc_bind_val`) plus fused `ret`/`query`/`sample` binds,
   - path-sensitive `.lt (proj var) (.nat k)` refinement and relational path-condition threading,
   - `(op, absVal)`, `(tag, absVal)`, and `(samp, absVal)` memoization caches,
   - large-constant-safe arithmetic leaf solver (`solveArithV2`: normalizes `0 + a`/`a + 0`, uses
     `norm_num` for `2^k`/closed numerals and `linarith` for `≥ 10^9`, NEVER invokes `omega` on
     `≥ 10^9`),
   - clean **residual subgoal mode** (`residual`, plus optional `rel:=...`) so domain-specific
     `RelInv` / `Post` leaves are returned cleanly to the user instead of failing the walker.
3. **`auto_static_v2`**: transparent `PipeBundle`-unwrapping static AST bound prover for
   `astCompM`, `astExprM`, `compNodes`, `compOpW`, `compLitW`, `compLen`, `cDepth`,
   `Comp.queries`, and `(advQuerySitesAux, advHaltSitesAux)` site counts.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker

open Lean Meta Elab Tactic
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks
  OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astExprM)
open Computational.Proofs.WordRAM.Compile.Auto.AstTactic (runAutoAst)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer (PathProj extractPathVar)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe (CompSiteBound ExtLenDom
  PipeBundle compLitWSpec compNodesSpec compOpWSpec hSitesSpec qSitesSpec)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel AutoOKRel
  AutoOKRelAcc PostTrue RelOpHooks RelTrue autoExprOK_of_rel autoExprRel_add autoExprRel_and
  autoExprRel_anyB autoExprRel_appendL_le autoExprRel_bool autoExprRel_caseOpt_bot
  autoExprRel_caseOpt_check autoExprRel_caseOpt_join autoExprRel_caseOpt_none
  autoExprRel_caseOpt_some autoExprRel_caseSum_bot autoExprRel_caseSum_check
  autoExprRel_caseSum_inl autoExprRel_caseSum_inr autoExprRel_caseSum_join autoExprRel_cons_le
  autoExprRel_divK autoExprRel_eqN autoExprRel_findB autoExprRel_foldrB_inv autoExprRel_fst
  autoExprRel_inl autoExprRel_inl_check autoExprRel_inr autoExprRel_inr_check
  autoExprRel_ite_bot autoExprRel_ite_join autoExprRel_ite_simple autoExprRel_len
  autoExprRel_letE autoExprRel_lt autoExprRel_mapB autoExprRel_modK autoExprRel_mulK
  autoExprRel_nat autoExprRel_nil autoExprRel_none autoExprRel_none_check autoExprRel_not
  autoExprRel_op_hook autoExprRel_op_relHook autoExprRel_pair autoExprRel_pair_rel
  autoExprRel_renameM autoExprRel_snd autoExprRel_some autoExprRel_some_check autoExprRel_sub
  autoExprRel_take autoExprRel_tconst autoExprRel_tget autoExprRel_tset_le autoExprRel_unit
  autoExprRel_var autoOKAcc_of_rel autoOKRelAcc_anyM_acc autoOKRelAcc_bind_query_acc
  autoOKRelAcc_bind_ret_acc autoOKRelAcc_bind_sample_acc autoOKRelAcc_bind_val
  autoOKRelAcc_caseOpt_acc autoOKRelAcc_caseOpt_bot autoOKRelAcc_caseOpt_none_acc
  autoOKRelAcc_caseOpt_some_acc autoOKRelAcc_caseSum_acc autoOKRelAcc_caseSum_bot
  autoOKRelAcc_caseSum_inl_acc autoOKRelAcc_caseSum_inr_acc autoOKRelAcc_consumeFirstM_acc
  autoOKRelAcc_findM_acc autoOKRelAcc_foldM_const_acc autoOKRelAcc_ite_acc autoOKRelAcc_ite_bot
  autoOKRelAcc_ite_ff_acc autoOKRelAcc_ite_lt_nat_extract autoOKRelAcc_ite_tt_acc
  autoOKRelAcc_iter_const_acc autoOKRelAcc_mapM_acc autoOKRelAcc_query_acc autoOKRelAcc_renameM
  autoOKRelAcc_ret autoOKRelAcc_ret_pair_check autoOKRelAcc_sample_acc autoOKRel_of_acc
  autoOK_of_rel le_of_add_zero_le le_of_zero_add_le le_of_zero_add_zero_le)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth eDepth)

/-! ## §1. Walker Cut Lemmas & Static `PipeBundle` Transport Cuts -/

/-- Drop the head binding of an environment (used to thread `RelInv` across `letE`/`bind`/loops). -/
@[expose] def envTl {S : Sig} {t : Ty S} {Γ : List (Ty S)} : Env (t :: Γ) → Env Γ
  | .cons _ ρ => ρ

/-- Extract the head value of an extended environment (`ρ.get .zero`, avoiding implicit `Var.zero`
synthesis issues during `MetaM` predicate synthesis). -/
@[expose] def envHd {S : Sig} {t : Ty S} {Γ : List (Ty S)} (ρ : Env (t :: Γ)) : t.denote :=
  ρ.get .zero

section CutLemmas

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {opW : (o : O.Op) → (O.dom o).denote → Nat}

theorem autoExprRel_var_zero {Γ : List (Ty S)} {t : Ty S} {a : AbsVal B t}
    {ε : AbsEnv B Γ} {R : Env (t :: Γ) → Prop} :
    AutoExprOKRel w enc B opW (.cons a ε) R (.var .zero) a PostTrue 0 :=
  autoExprRel_var .zero

theorem autoExprRel_var_succ {Γ : List (Ty S)} {u t : Ty S} {a : AbsVal B u}
    {ε : AbsEnv B Γ} {R : Env (u :: Γ) → Prop} {v : Var Γ t} {U : AbsVal B t}
    {P : Env Γ → t.denote → Prop} {wv : Nat}
    (h : AutoExprOKRel w enc B opW ε (fun _ => True) (.var v) U P wv) :
    AutoExprOKRel w enc B opW (.cons a ε) R (.var (.succ v)) U PostTrue wv := fun ρ hF hρ _ => by
  cases ρ with
  | cons x ρ' =>
      obtain ⟨_, sv, _, hwv⟩ := h ρ' hF.2 hρ.2 trivial
      exact ⟨trivial, sv, trivial, hwv⟩

theorem autoExprRel_weaken_out {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ t} {U₁ U₂ : AbsVal B t} {P₁ P₂ : Env Γ → t.denote → Prop} {w₁ w₂ : Nat}
    (h : AutoExprOKRel w enc B opW ε R e U₁ P₁ w₁)
    (hle : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t U₁ (e.eval ρ) → P₁ ρ (e.eval ρ) → P₂ ρ (e.eval ρ))
    (hw : w₁ ≤ w₂) :
    AutoExprOKRel w enc B opW ε R e U₂ P₂ w₂ := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := h ρ hF hρ hR
  exact ⟨fe, AbsVal.sat_mono B w t U₁ U₂ _ hle se, hP ρ hF hρ hR se pe, Nat.le_trans hwe hw⟩

theorem autoExprRel_pair_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ t} {b : Expr O Γ u} {Ua : AbsVal B t} {Ub : AbsVal B u}
    {Pa : Env Γ → t.denote → Prop} {Pb : Env Γ → u.denote → Prop}
    {P : Env Γ → (t.denote × u.denote) → Prop} {wa wb wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a Ua Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b Ub Pb wb)
    (hP : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t Ua (a.eval ρ) → Pa ρ (a.eval ρ) →
      AbsVal.Sat B w u Ub (b.eval ρ) → Pb ρ (b.eval ρ) →
      P ρ (a.eval ρ, b.eval ρ))
    (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.pair a b) (Ua, Ub) P wOut :=
  autoExprRel_pair_rel ha hb hP hw

theorem autoOKRelAcc_weaken_out {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U₁ U₂ : AbsVal B t} {P₁ P₂ : Env Γ → t.denote → Prop}
    {used cap₁ cap₂ : Nat}
    (h : AutoOKRelAcc w enc B A Q W ε R c U₁ P₁ used cap₁)
    (hle : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t U₁ y → P₁ ρ y → P₂ ρ y)
    (hcap : cap₁ ≤ cap₂) :
    AutoOKRelAcc w enc B A Q W ε R c U₂ P₂ used cap₂ :=
  h.weaken (AbsEnv.le_refl B ε) (fun _ _ _ hR => hR) hle hP (Nat.le_refl used) hcap

/-! ### Identity-Environment `PipeBundle` Unwrapping Helper -/

private theorem eq_rec_symm_rec {α : Type _} {F : α → Type _} {a b : α}
    (h : a = b) (x : F a) : x = h.symm ▸ (h ▸ x) := by
  subst h; rfl

private theorem envFitsW_cast {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ₁ Γ₂ : List (Ty S)} (h : Γ₁ = Γ₂) {ρ : Env Γ₁} (hF : EnvFitsW w enc ρ) :
    EnvFitsW w enc (h ▸ ρ) := by
  subst h; exact hF

private theorem absEnv_sat_cast {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {base : BaseAbs S enc} {Γ₁ Γ₂ : List (Ty S)} (h : Γ₁ = Γ₂)
    {Δ : AbsEnv base Γ₁} {ρ : Env Γ₁} (hS : AbsEnv.Sat base w Δ ρ) :
    AbsEnv.Sat base w (h ▸ Δ) (h ▸ ρ) := by
  subst h; exact hS

private theorem pred_cast_symm {α : Type _} {F : α → Type _} {a b : α}
    (h : a = b) (P : F a → Prop) {x : F a} (hx : P x) : P (h.symm ▸ (h ▸ x)) := by
  subst h; exact hx

private theorem absVal_sat_cast_symm {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {base : BaseAbs S enc} {t₁ t₂ : Ty S} (h : t₁ = t₂)
    {res : AbsVal base t₁} {y : t₂.denote} (hS : AbsVal.Sat base w t₂ (h ▸ res) y) :
    AbsVal.Sat base w t₁ res (h.symm ▸ y) := by
  subst h; exact hS

private theorem compQFit_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      Computational.Proofs.WordRAM.Compile.CompileSim.compQFit A Q₁ c ρ →
      Computational.Proofs.WordRAM.Compile.CompileSim.compQFit A Q₂ c ρ
  | _, _, .ret _, _, h | _, _, .sample _ _, _, h => h
  | _, _, .query _ _, _, h => hQ _ _ h
  | _, _, .bind c k, ρ, h => by
      dsimp only [Computational.Proofs.WordRAM.Compile.CompileSim.compQFit] at h ⊢
      exact ⟨compQFit_mono hQ c ρ h.1, fun x hx => compQFit_mono hQ k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [Computational.Proofs.WordRAM.Compile.CompileSim.compQFit] at h ⊢
      split_ifs at h ⊢
      · exact compQFit_mono hQ c ρ h
      · exact compQFit_mono hQ d ρ h
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [Computational.Proofs.WordRAM.Compile.CompileSim.compQFit] at h ⊢
      cases hv : e.eval ρ with
      | none => rw [hv] at h; exact compQFit_mono hQ n ρ h
      | some x => rw [hv] at h; exact compQFit_mono hQ s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [Computational.Proofs.WordRAM.Compile.CompileSim.compQFit] at h ⊢
      cases hv : e.eval ρ with
      | inl x => rw [hv] at h; exact compQFit_mono hQ l (.cons x ρ) h
      | inr y => rw [hv] at h; exact compQFit_mono hQ r (.cons y ρ) h
  | _, _, .iter _ _ b, ρ, h => fun k hk a ha => compQFit_mono hQ b (.cons a ρ) (h k hk a ha)
  | _, _, .findM _ _ b, ρ, h | _, _, .anyM _ _ b, ρ, h
  | _, _, .mapM _ _ b, ρ, h | _, _, .consumeFirstM _ _ b _, ρ, h =>
      fun x hx => compQFit_mono hQ b (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ f, ρ, h =>
      fun k hk x hx a ha => compQFit_mono hQ f (.cons x (.cons a ρ)) (h k hk x hx a ha)

theorem autoOKRelAcc_of_idPipe {S₁ : Sig} {O₁ O₂ : Ops S₁} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S₁ T₁} {I₂ : Iface S₁ T₂}
    (P : PipeBundle S₁ S₁ O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    (hCtx : P.mapCtx Γ = Γ) (hTy : P.mapTy t = t)
    (hEnv : ∀ ρ : Env Γ, P.mapEnv ρ = hCtx.symm ▸ ρ)
    (hVal : ∀ y : t.denote, P.mapVal t y = hTy.symm ▸ y)
    {w : Nat} {enc : (b : S₁.Base) → S₁.den b → List Bool} (hEnc : P.EncRel w enc enc)
    {base : BaseAbs S₁ enc} {A₂ : AnsPred I₂} {Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop}
    {W₂ : SiteD O₂ I₂}
    (hFitQ : ∀ g x, P.pullQDom Q₂ g x → P.fitQ w enc enc g x)
    {Δ : AbsEnv base (P.mapCtx Γ)} {RelInv : Env (P.mapCtx Γ) → Prop}
    {c : Comp O₁ I₁ Γ t} (hp : P.Pre c) {res : AbsVal base (P.mapTy t)}
    {Post : Env (P.mapCtx Γ) → (P.mapTy t).denote → Prop} {acc cap : Nat}
    (hAuto : AutoOKRelAcc w enc base (P.pullAns A₂) (P.pullQDom Q₂) (P.pullSiteD W₂)
      (hCtx ▸ Δ) (fun ρ => RelInv (hCtx.symm ▸ ρ)) c
      (hTy ▸ res) (fun ρ y => Post (hCtx.symm ▸ ρ) (hTy.symm ▸ y)) acc cap) :
    AutoOKRelAcc w enc base A₂ Q₂ W₂ Δ RelInv (P.liftComp c hp) res Post acc cap := by
  have hAuto' : AutoOKRelAcc w enc base (P.pullAns A₂)
      (fun g x => P.pullQDom Q₂ g x ∧ P.fitQ w enc enc g x) (P.pullSiteD W₂)
      (hCtx ▸ Δ) (fun ρ => RelInv (hCtx.symm ▸ ρ)) c
      (hTy ▸ res) (fun ρ y => Post (hCtx.symm ▸ ρ) (hTy.symm ▸ y)) acc cap := fun ρ hF hS hR => by
    obtain ⟨h1, h2, h3, h4⟩ := hAuto ρ hF hS hR
    exact ⟨h1, h2, compQFit_mono (fun g x h => ⟨h, hFitQ g x h⟩) c ρ h3, h4⟩
  have hP1 : ∀ ρ₂ : Env (P.mapCtx Γ), EnvFitsW w enc ρ₂ → AbsEnv.Sat base w Δ ρ₂ → RelInv ρ₂ →
      ∃ ρ₁ : Env Γ, ρ₂ = P.mapEnv ρ₁ ∧ EnvFitsW w enc ρ₁ ∧
        AbsEnv.Sat base w (hCtx ▸ Δ) ρ₁ ∧ RelInv (hCtx.symm ▸ ρ₁) := by
    intro ρ₂ hF₂ hS₂ hR₂
    refine ⟨hCtx ▸ ρ₂, ?_, envFitsW_cast hCtx hF₂, absEnv_sat_cast hCtx hS₂,
      pred_cast_symm hCtx RelInv hR₂⟩
    rw [hEnv]
    exact eq_rec_symm_rec hCtx ρ₂
  have hV1 : ∀ (ρ₁ : Env Γ) (y₁ : t.denote),
      AbsVal.Sat base w t (hTy ▸ res) y₁ → Post (hCtx.symm ▸ ρ₁) (hTy.symm ▸ y₁) →
      AbsVal.Sat base w (P.mapTy t) res (P.mapVal t y₁) ∧ Post (P.mapEnv ρ₁) (P.mapVal t y₁) := by
    intro ρ₁ y₁ hS hP
    rw [hEnv, hVal]
    exact ⟨absVal_sat_cast_symm hTy hS, hP⟩
  exact P.autoOKRelAcc_of_source hEnc hp hP1 hV1 hAuto'

/-! ### Static `PipeBundle` Transitivity Cuts (for `auto_static_v2`) -/

section StaticCuts

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
  {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₂}

theorem astCompM_pipe_le_of_source (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    (sp₂ : AstCostSpec S₂ O₂ I₂) {Γ : List (Ty S₁)} {t : Ty S₁}
    (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : Nat}
    (h : astCompM (P.pullAst sp₂) c ≤ B) :
    astCompM sp₂ (P.liftComp c hp) ≤ B :=
  (P.astCompM_transport sp₂ c hp).trans h

theorem compNodes_pipe_le_of_source (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : Nat}
    (h : astCompM (P.pullAst (compNodesSpec (S := S₂) (O := O₂) (I := I₂))) c ≤ B) :
    compNodes (P.liftComp c hp) ≤ B :=
  P.compNodes_transport c hp h

theorem compOpW_pipe_le_of_source (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → Nat)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : Nat}
    (h : astCompM (P.pullAst (compOpWSpec (S := S₂) (O := O₂) (I := I₂) opW₂)) c ≤ B) :
    compOpW opW₂ (P.liftComp c hp) ≤ B :=
  P.compOpW_transport opW₂ c hp h

theorem compLitW_pipe_le_of_source (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : Nat}
    (h : astCompM (P.pullAst (compLitWSpec (S := S₂) (O := O₂) (I := I₂))) c ≤ B) :
    compLitW (P.liftComp c hp) ≤ B :=
  P.compLitW_transport c hp h

theorem compLen_pipe_le_of_source {P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂}
    {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂} {sp₂ : AstCostSpec S₂ O₂ I₂}
    (hDom : ExtLenDom E₂ EC₂ sp₂) {Γ : List (Ty S₁)} {t : Ty S₁}
    {c : Comp O₁ I₁ Γ t} {hp : P.Pre c} {B : Nat}
    (h : astCompM (P.pullAst sp₂) c ≤ B) :
    compLen E₂ EC₂ (P.liftComp c hp) ≤ B :=
  P.compLen_transport hDom c hp h

theorem cDepth_pipe_le_of_source (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : Nat}
    (h : P.depthMul * cDepth c + P.depthAdd ≤ B) :
    cDepth (P.liftComp c hp) ≤ B :=
  (P.cDepth_transport c hp).trans h

theorem queries_pipe_le_of_source (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    (wt₂ : I₂.Tag → Nat) (ws₂ : I₂.smp.Samp → Nat)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : Nat}
    (h : c.queries (P.pullQWt wt₂ ws₂) (P.pullSWt wt₂ ws₂) ≤ B) :
    (P.liftComp c hp).queries wt₂ ws₂ ≤ B :=
  (P.queries_transport wt₂ ws₂ c hp).trans h

theorem compNodes_le_of_astCompM {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {B : Nat}
    (h : astCompM (compNodesSpec (S := S) (O := O) (I := I)) c ≤ B) :
    compNodes c ≤ B := by
  rwa [← LoweringPipe.astCompM_compNodesSpec (S := S) (O := O) (I := I) c]

theorem compOpW_le_of_astCompM (opW : O.Op → Nat) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) {B : Nat}
    (h : astCompM (compOpWSpec (S := S) (O := O) (I := I) opW) c ≤ B) :
    compOpW opW c ≤ B := by
  rwa [← LoweringPipe.astCompM_compOpWSpec (S := S) (O := O) (I := I) opW c]

theorem compLitW_le_of_astCompM {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {B : Nat}
    (h : astCompM (compLitWSpec (S := S) (O := O) (I := I)) c ≤ B) :
    compLitW c ≤ B := by
  rwa [← LoweringPipe.astCompM_compLitWSpec (S := S) (O := O) (I := I) c]

theorem phase_qSites_pipe_le_of_source {P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂}
    {w : Nat} {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂} {spQ spH : AstCostSpec S₂ O₂ I₂}
    (hSB : CompSiteBound w E₂ EC₂ spQ spH) {pc : PhaseCode}
    {Γ : List (Ty S₁)} {t : Ty S₁} {c : Comp O₁ I₁ Γ t} {hp : P.Pre c} {B : Nat}
    (h : LoweringPipe.countQuery pc.pre + astCompM (P.pullAst spQ) c +
        LoweringPipe.countQuery pc.suf ≤ B) :
    (advQuerySitesAux 0 (compilePhase w E₂ EC₂ pc (P.liftComp c hp))).length ≤ B :=
  P.phase_qSites_transport hSB pc c hp h

theorem phase_hSites_pipe_le_of_source {P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂}
    {w : Nat} {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂} {spQ spH : AstCostSpec S₂ O₂ I₂}
    (hSB : CompSiteBound w E₂ EC₂ spQ spH) {pc : PhaseCode}
    {Γ : List (Ty S₁)} {t : Ty S₁} {c : Comp O₁ I₁ Γ t} {hp : P.Pre c} {B : Nat}
    (h : LoweringPipe.countHalt pc.pre + astCompM (P.pullAst spH) c +
        LoweringPipe.countHalt pc.suf + 1 ≤ B) :
    (advHaltSitesAux 0 (compilePhase w E₂ EC₂ pc (P.liftComp c hp))).length ≤ B :=
  P.phase_hSites_transport hSB pc c hp h

end StaticCuts

end CutLemmas

/-! ## §2. `WalkerCtx`, `WalkerState`, Memoization Caches, & Explicit `@`-Arg Emission -/

/-- Registered modular helper lemmas indexed by AST head constant name. -/
structure HelperTableV2 where
  stopHeads : NameSet := {}
  entries : Array (Option Name × Expr) := #[]

/-- Cached `(op, absArg)` evaluation results for `OpAbsHooks` (eliminates duplicate hook `dsimp`
and cap/fit checking across branches and loops). -/
structure OpMemoEntry where
  out : Expr
  io : Expr
  ow : Expr
  hOut : Expr
  hIo : Expr
  hWork : Expr

/-- Cached `(tag, absArg)` evaluation results for `IfAbsHooks` queries. -/
structure QueryMemoEntry where
  out : Expr
  qw : Expr
  hOut : Expr
  hWork : Expr

/-- Cached `(samp, absArg)` evaluation results for `IfAbsHooks` samplers. -/
structure SampMemoEntry where
  out : Expr
  sw : Expr
  hOut : Expr
  hWork : Expr

/-- Immutable configuration for a `UnifiedWalker` invocation. -/
structure WalkerCtx where
  H : Expr
  hH : Expr
  isRelOp : Bool := false
  G? : Option Expr := none
  hS? : Option Expr := none
  hQ? : Option Expr := none
  hooksTac? : Option Syntax := none
  joinTac? : Option Syntax := none
  baseTac? : Option Syntax := none
  leafTac? : Option Syntax := none
  relTac? : Option Syntax := none
  residual : Bool := false
  helpers : HelperTableV2 := {}

/-- Mutable state threaded through `UnifiedWalker` (memo caches + leaf queues). -/
structure WalkerState where
  opMemo : Std.HashMap (Expr × Expr) OpMemoEntry := {}
  queryMemo : Std.HashMap (Expr × Expr) QueryMemoEntry := {}
  sampMemo : Std.HashMap (Expr × Expr) SampMemoEntry := {}
  leaves : Array MVarId := #[]
  relLeaves : Array MVarId := #[]
  residualGoals : Array MVarId := #[]

abbrev WalkM := ReaderT WalkerCtx (StateRefT WalkerState TacticM)

meta instance : MonadBacktrack (Tactic.SavedState × WalkerState) WalkM where
  saveState := do
    let ts ← Tactic.saveState
    let ws ← get
    return (ts, ws)
  restoreState s := do
    s.1.restore
    set s.2

/-- Push a standard arithmetic / `AbsVal.Le` / `Fits` leaf goal. -/
meta def pushLeaf (g : MVarId) : WalkM Unit :=
  modify fun st => { st with leaves := st.leaves.push g }

/-- Push a relational `RelInv` / `Post` leaf goal. -/
meta def pushRelLeaf (g : MVarId) : WalkM Unit :=
  modify fun st => { st with relLeaves := st.relLeaves.push g }

/-- Explicit `@`-argument rule application: supplies the leading domain parameters directly via
`mkConst` + `mkAppN`, preventing `propagateExpectedType` / `whnf` blowup on `AbsVal` / `SiteD`. -/
meta def applyRuleExplicit (g : MVarId) (ruleName : Name) (prefixArgs : Array Expr) :
    MetaM (List MVarId) := do
  g.withContext do
    let c ← mkConstWithFreshMVarLevels ruleName
    let fn := mkAppN c prefixArgs
    g.apply fn { newGoals := .nonDependentOnly }

/-- Peel outer `∀`, `let`, `have` (`letFun`), and `mdata` wrappers WITHOUT unfolding target predicates. -/
meta partial def peelBindersNoUnfold (e : Expr) : Expr :=
  let e := e.consumeMData
  match e with
  | .forallE _ _ body _ => peelBindersNoUnfold body
  | .letE _ _ _ body _ => peelBindersNoUnfold body
  | _ =>
      if e.getAppFn.consumeMData.isConstOf ``letFun && e.getAppArgs.size == 4 then
        match e.getAppArgs[3]!.consumeMData with
        | .lam _ _ body _ => peelBindersNoUnfold body
        | _ => e
      else e

/-- Extract AST head constant from a helper lemma (`AutoExprOKRel`/`AutoOKRel`/`AutoOKRelAcc`/legacy). -/
meta def helperAstHeadV2 (lem : Expr) : MetaM (Option Name) := do
  let ty ← instantiateMVars (← inferType lem)
  let body := peelBindersNoUnfold ty
  let fn := body.getAppFn.consumeMData
  let args := body.getAppArgs
  if fn.isConstOf ``AutoExprOKRel && args.size ≥ 4 then
    return args[args.size - 4]!.consumeMData.getAppFn.consumeMData.constName?
  else if fn.isConstOf ``AutoOKRel && args.size ≥ 4 then
    return args[args.size - 4]!.consumeMData.getAppFn.consumeMData.constName?
  else if fn.isConstOf ``AutoOKRelAcc && args.size ≥ 5 then
    return args[args.size - 5]!.consumeMData.getAppFn.consumeMData.constName?
  else if (fn.isConstOf ``AutoExprOK || fn.isConstOf ``AutoOK) && args.size ≥ 3 then
    return args[args.size - 3]!.consumeMData.getAppFn.consumeMData.constName?
  else if fn.isConstOf ``AutoOKAcc && args.size ≥ 4 then
    return args[args.size - 4]!.consumeMData.getAppFn.consumeMData.constName?
  else
    return none

/-- Build a `HelperTableV2` from `lemmas:=[...]` terms. -/
meta def buildHelperTableV2 (g : MVarId) (terms : Array Term) : TacticM HelperTableV2 := do
  g.withContext do
    let mut stopHeads : NameSet := {}
    let mut entries : Array (Option Name × Expr) := #[]
    for t in terms do
      let e ← elabTerm t none
      let hd ← helperAstHeadV2 e
      match hd with
      | some n => stopHeads := stopHeads.insert n
      | none =>
          let ty ← instantiateMVars (← inferType e)
          throwError "auto_v2: could not extract AST head from helper `{t}` of type{indentD ty}"
      entries := entries.push (hd, e)
    return { stopHeads, entries }

/-- Unfold definitions at head until a constructor or a registered stop-head (including
`PipeBundle.liftComp` and `Comp.renameM` / `Expr.renameM`) is reached. -/
meta partial def unfoldToCtorStopV2 (stopHeads : NameSet) (e : Expr) (fuel : Nat := 32) :
    MetaM Expr := do
  let mut cur ← whnfCore (e.cleanupAnnotations)
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    if let some n := cur.getAppFn.constName? then
      if stopHeads.contains n || n == ``PipeBundle.liftComp ||
          n == ``ReductionDsl.Expr.renameM || n == ``ReductionDsl.Comp.renameM then
        return cur
      if let some (.ctorInfo _) := (← getEnv).find? n then
        return cur
    match ← unfoldDefinition? cur with
    | some next => cur ← whnfCore (next.cleanupAnnotations)
    | none => return cur
  return cur

/-! ## §3. Large-Constant-Safe Arithmetic Solver (`solveArithV2`) & Leaf Solvers -/

/-- Extract a concrete `Nat` literal value if present. -/
meta def natLitValV2? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.nat? then some n
  else if e.isAppOf ``Nat.zero then some 0
  else if e.isAppOf ``OfNat.ofNat && e.getAppArgs.size ≥ 2 then
    e.getAppArgs[1]!.cleanupAnnotations.nat?
  else none

/-- Check whether `e` is syntactically the `Nat` literal `0`. -/
meta def isNatZeroV2 (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  return natLitValV2? e == some 0

/-- Detect any `Nat` literal `≥ 10^9` or `2 ^ k` with `k ≥ 30` inside `e` so `omega` is NEVER
called on large constants (preventing Peano / simplex blowups!). -/
meta partial def hasLargeNatLit (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  match natLitValV2? e with
  | some n => n ≥ 1000000000
  | none =>
      if e.isAppOf ``HPow.hPow && e.getAppArgs.size == 6 then
        let exp := e.getAppArgs[5]!
        match natLitValV2? exp with
        | some k => k ≥ 30
        | none => hasLargeNatLit e.getAppArgs[4]! || hasLargeNatLit exp
      else if e.isAppOf ``Nat.pow && e.getAppArgs.size == 2 then
        let exp := e.getAppArgs[1]!
        match natLitValV2? exp with
        | some k => k ≥ 30
        | none => hasLargeNatLit e.getAppArgs[0]! || hasLargeNatLit exp
      else
        match e with
        | .app f a => hasLargeNatLit f || hasLargeNatLit a
        | .lam _ t b _ => hasLargeNatLit t || hasLargeNatLit b
        | .forallE _ t b _ => hasLargeNatLit t || hasLargeNatLit b
        | .letE _ t v b _ => hasLargeNatLit t || hasLargeNatLit v || hasLargeNatLit b
        | .mdata _ b => hasLargeNatLit b
        | _ => false

/-- Check whether `e` contains only closed arithmetic literals/operators (`+`, `*`, `-`, `^`,
`min`, `max`, `/`, `%`, `Fits`, `<`, `≤`, `=`) with no free variables. -/
meta partial def isClosedArithExpr (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.hasFVar || e.hasMVar then false
  else if (natLitValV2? e).isSome then true
  else
    let fn := e.getAppFn.constName?
    let args := e.getAppArgs
    match fn with
    | some ``Fits => args.size == 2 && isClosedArithExpr args[0]! && isClosedArithExpr args[1]!
    | some ``LE.le | some ``LT.lt =>
        args.size == 4 && isClosedArithExpr args[2]! && isClosedArithExpr args[3]!
    | some ``HAdd.hAdd | some ``HMul.hMul | some ``HSub.hSub | some ``HDiv.hDiv
    | some ``HMod.hMod | some ``HPow.hPow =>
        args.size == 6 && isClosedArithExpr args[4]! && isClosedArithExpr args[5]!
    | some ``Max.max | some ``Min.min =>
        args.size == 4 && isClosedArithExpr args[2]! && isClosedArithExpr args[3]!
    | some ``Nat.add | some ``Nat.mul | some ``Nat.sub | some ``Nat.pow =>
        args.size == 2 && isClosedArithExpr args[0]! && isClosedArithExpr args[1]!
    | some ``Computational.Proofs.WordRAM.Compile.Interface.opFitsK => true
    | _ => false

/-- Split `a + b` (`HAdd.hAdd` or `Nat.add`). -/
meta def splitNatAddV2 (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOf ``HAdd.hAdd && e.getAppArgs.size == 6 then
    some (e.getAppArgs[4]!, e.getAppArgs[5]!)
  else if e.isAppOf ``Nat.add && e.getAppArgs.size == 2 then
    some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  else none

/-- Fast head-filtered assumption check (safe on `Fits w <huge>` with zero Peano unfolding). -/
meta def tryAssumptionHeadV2 (g : MVarId) : MetaM Bool := do
  g.withContext do
    let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let gHead := gTy.getAppFn.constName?
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let rawTy := ldecl.type.cleanupAnnotations
      if rawTy.getAppFn.constName? == gHead || rawTy.isMVar then
        let hTy := (← instantiateMVars rawTy).cleanupAnnotations
        if hTy.getAppFn.constName? == gHead && hTy == gTy then
          g.assign ldecl.toExpr
          return true
    if gHead.isSome && gHead != some ``Fits then
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let hTy := (← instantiateMVars ldecl.type).cleanupAnnotations
        if hTy.getAppFn.constName? == gHead then
          let saved ← saveState
          if ← withTransparency .reducible (isDefEq hTy gTy) then
            g.assign ldecl.toExpr
            return true
          restoreState saved
    return false

/-- Strip `0 +` / `+ 0` from the LHS of `a + b ≤ rhs`, returning `(g', simplifiedLhs, rhs)`. -/
meta def stripZeroAddLhsV2 (g : MVarId) : MetaM (Option (MVarId × Expr × Expr)) := do
  if ← g.isAssigned then return none
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``LE.le && ty.getAppArgs.size == 4 do return none
  let lhs := ty.getAppArgs[2]!.cleanupAnnotations
  let rhs := ty.getAppArgs[3]!.cleanupAnnotations
  let some (a, b) := splitNatAddV2 lhs | return some (g, lhs, rhs)
  let za ← isNatZeroV2 a
  let zb ← isNatZeroV2 b
  if za && zb then
    if rhs.isMVar then
      let [g'] ← g.applyConst ``le_of_zero_add_le | return some (g, lhs, rhs)
      return some (g', b, rhs)
    else
      let _ ← g.applyConst ``le_of_zero_add_zero_le
      return none
  else if za then
    let [g'] ← g.applyConst ``le_of_zero_add_le | return some (g, lhs, rhs)
    return some (g', b, rhs)
  else if zb then
    let [g'] ← g.applyConst ``le_of_add_zero_le | return some (g, lhs, rhs)
    return some (g', a, rhs)
  else
    return some (g, lhs, rhs)

/-- Normalize `a + b ≤ rhs` (assigning metavariable `rhs` or pushing simplified goal to `leaves`). -/
meta def solveSumWorkV2 (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  match ← stripZeroAddLhsV2 g with
  | none => return
  | some (g', lhs, rhs) =>
      let lhs ← g'.withContext do instantiateMVars lhs
      let rhs ← g'.withContext do instantiateMVars rhs
      if rhs.isMVar then
        rhs.mvarId!.assign lhs
        let _ ← g'.applyConst ``Nat.le_refl
      else if ← isNatZeroV2 lhs then
        let _ ← g'.applyConst ``Nat.zero_le
      else if lhs == rhs then
        let _ ← g'.applyConst ``Nat.le_refl
      else
        pushLeaf g'

/-- Normalize two branch work bounds `lhsA ≤ rhs` and `lhsB ≤ rhs`. -/
meta def solveBranchWorkV2 (gwa gwb : MVarId) : WalkM Unit := do
  let ra ← stripZeroAddLhsV2 gwa
  let rb ← stripZeroAddLhsV2 gwb
  match ra, rb with
  | none, none => return
  | some (ga, a, rhs), none =>
      if rhs.isMVar then
        rhs.mvarId!.assign a
        let _ ← ga.applyConst ``Nat.le_refl
      else
        solveSumWorkV2 ga
  | none, some (gb, b, rhs) =>
      if rhs.isMVar then
        rhs.mvarId!.assign b
        let _ ← gb.applyConst ``Nat.le_refl
      else
        solveSumWorkV2 gb
  | some (ga, a, rhs), some (gb, b, _) =>
      let a ← ga.withContext do instantiateMVars a
      let b ← gb.withContext do instantiateMVars b
      let rhs ← ga.withContext do instantiateMVars rhs
      if rhs.isMVar then
        if ← isNatZeroV2 a then
          rhs.mvarId!.assign b
          let _ ← ga.applyConst ``Nat.zero_le
          let _ ← gb.applyConst ``Nat.le_refl
        else if ← isNatZeroV2 b then
          rhs.mvarId!.assign a
          let _ ← ga.applyConst ``Nat.le_refl
          let _ ← gb.applyConst ``Nat.zero_le
        else if a == b then
          rhs.mvarId!.assign a
          let _ ← ga.applyConst ``Nat.le_refl
          let _ ← gb.applyConst ``Nat.le_refl
        else
          let maxE ← ga.withContext do mkAppM ``Max.max #[a, b]
          rhs.mvarId!.assign maxE
          let _ ← ga.applyConst ``Nat.le_max_left
          let _ ← gb.applyConst ``Nat.le_max_right
      else
        solveSumWorkV2 ga
        solveSumWorkV2 gb

/-- Normalize a 3-way work sum `a + b + c ≤ rhs` (or `wl + wz + k * wf ≤ rhs`). -/
meta def solveSum3WorkV2 (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``LE.le && ty.getAppArgs.size == 4 do
    pushLeaf g; return
  let lhs := ty.getAppArgs[2]!.cleanupAnnotations
  let rhs := ty.getAppArgs[3]!.cleanupAnnotations
  if rhs.isMVar then
    if let some (ab, c) := splitNatAddV2 lhs then
      if let some (a, b) := splitNatAddV2 ab then
        if (← isNatZeroV2 a) && (← isNatZeroV2 b) && (← isNatZeroV2 c) then
          rhs.mvarId!.assign (mkNatLit 0)
          let _ ← g.applyConst ``Nat.le_refl
          return
    rhs.mvarId!.assign lhs
    let _ ← g.applyConst ``Nat.le_refl
  else
    pushLeaf g

/-- **Large-constant-safe arithmetic leaf solver (`solveArithV2`)**:
1. Normalizes `0 + a` / `a + 0` / `0 * a` / `a * 0`,
2. Tries `Nat.le_refl`, `Nat.zero_le`, `Nat.min_le_left/right`, and `tryAssumptionHeadV2`,
3. On `Fits w x` or closed numeral bounds (including `2^k` and `≥ 10^9`), runs `norm_num`,
4. On symbolic linear inequalities with `≥ 10^9` literals, runs `linarith` (NEVER `omega`!),
5. On small symbolic inequalities (`< 10^9`), tries `linarith` then `omega`. -/
meta partial def solveArithV2 (g : MVarId) : TacticM Bool := do
  if ← g.isAssigned then return true
  if ← tryAssumptionHeadV2 g then return true
  let saved0 ← Tactic.saveState
  -- Normalize `NatAbs`/join projections and zero additions/multiplications in place
  setGoals [g]
  try
    evalTactic (← `(tactic| dsimp only [
      Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsEnv.refineNatLt,
      Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsVal.refineNatLt,
      NatAbs.cap, AbsVal.join, AbsVal.bot, NatAbs.join, NatAbs.sub, NatAbs.addMul]))
  catch _ => pure ()
  try
    evalTactic (← `(tactic| simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.mul_zero]))
  catch _ => pure ()
  let gs ← getGoals
  if gs.isEmpty then return true
  let g1 := gs.head!
  let ty ← g1.withContext do instantiateMVars (← g1.getType)
  let ty := ty.cleanupAnnotations
  -- Try fast structural checks
  if ty.isAppOf ``LE.le && ty.getAppArgs.size == 4 then
    let lhs := ty.getAppArgs[2]!.cleanupAnnotations
    let rhs := ty.getAppArgs[3]!.cleanupAnnotations
    if lhs == rhs || (natLitValV2? lhs == natLitValV2? rhs && (natLitValV2? lhs).isSome) then
      let _ ← g1.applyConst ``Nat.le_refl; return true
    if ← isNatZeroV2 lhs then
      let _ ← g1.applyConst ``Nat.zero_le; return true
    if lhs.isAppOf ``Min.min && lhs.getAppArgs.size == 4 then
      if lhs.getAppArgs[2]! == rhs then let _ ← g1.applyConst ``Nat.min_le_left; return true
      if lhs.getAppArgs[3]! == rhs then let _ ← g1.applyConst ``Nat.min_le_right; return true
    if lhs.isAppOf ``Max.max && lhs.getAppArgs.size == 4 then
      let savedM ← Tactic.saveState
      let okM ← try
        let [gA, gB] ← g1.applyConst ``max_le | pure false
        pure ((← solveArithV2 gA) && (← solveArithV2 gB))
      catch _ => pure false
      if okM then return true
      savedM.restore
    if rhs.isAppOf ``Max.max && rhs.getAppArgs.size == 4 then
      let savedM ← Tactic.saveState
      let okL ← try
        let [gL] ← g1.applyConst ``le_max_of_le_left | pure false
        solveArithV2 gL
      catch _ => pure false
      if okL then return true
      savedM.restore
      let okR ← try
        let [gR] ← g1.applyConst ``le_max_of_le_right | pure false
        solveArithV2 gR
      catch _ => pure false
      if okR then return true
      savedM.restore
  -- Try `norm_num` for `Fits` and closed arithmetic (fast GMP, handles `2^64` / `2^192` / `≥ 10^9`!)
  if ty.isAppOf ``Fits || isClosedArithExpr ty then
    let savedN ← Tactic.saveState
    let okN ← try
      let gN ←
        if ty.isAppOf ``Fits && ty.getAppArgs.size == 2 then
          let wArg := ty.getAppArgs[0]!
          let xArg := ty.getAppArgs[1]!
          if !xArg.hasFVar && !xArg.hasMVar then
            let xW ← g1.withContext do whnf xArg
            g1.change (mkApp2 ty.getAppFn wArg xW)
          else pure g1
        else if (ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt) && ty.getAppArgs.size == 4 then
          let lArg := ty.getAppArgs[2]!
          let rArg := ty.getAppArgs[3]!
          if !lArg.hasFVar && !lArg.hasMVar && !rArg.hasFVar && !rArg.hasMVar &&
              !lArg.containsConst (· == ``HPow.hPow) && !rArg.containsConst (· == ``HPow.hPow) then
            let lW ← g1.withContext do whnf lArg
            let rW ← g1.withContext do whnf rArg
            g1.change (mkAppN ty.getAppFn #[ty.getAppArgs[0]!, ty.getAppArgs[1]!, lW, rW])
          else pure g1
        else pure g1
      setGoals [gN]
      if ty.isAppOf ``Fits then
        evalTactic (← `(tactic| unfold Fits; norm_num))
      else
        evalTactic (← `(tactic| norm_num))
      pure (← getGoals).isEmpty
    catch _ => pure false
    if okN then return true
    savedN.restore
  -- Try `linarith` (safe on large constants `≥ 10^9`!)
  let savedL ← Tactic.saveState
  let okL ← try
    setGoals [g1]
    if ty.isAppOf ``Fits then
      evalTactic (← `(tactic| unfold Fits; linarith))
    else
      evalTactic (← `(tactic| linarith))
    pure (← getGoals).isEmpty
  catch _ => pure false
  if okL then return true
  savedL.restore
  -- Only call `omega` when NO large constants `≥ 10^9` appear!
  let hasLarge := hasLargeNatLit ty
  if !hasLarge && !ty.isAppOf ``Fits then
    let savedO ← Tactic.saveState
    let okO ← try
      setGoals [g1]
      evalTactic (← `(tactic| omega))
      pure (← getGoals).isEmpty
    catch _ => pure false
    if okO then return true
    savedO.restore
  saved0.restore
  return false

/-- Unfold definitions at head of a condition goal without unfolding logical/arithmetic heads
(`Fits`, `LE.le`, `LT.lt`, `And`, `Or`, `Eq`, `True`). -/
meta partial def whnfStopPred (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  let mut cur ← whnfCore (e.cleanupAnnotations)
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    match cur.getAppFn.constName? with
    | some ``Fits | some ``LE.le | some ``LT.lt | some ``And | some ``Or
    | some ``Eq | some ``True | some ``False => return cur
    | _ =>
        match ← unfoldDefinition? cur with
        | some next => cur ← whnfCore (next.cleanupAnnotations)
        | none => return cur
  return cur

/-- Structural decomposition of `AbsVal.Le`, `AbsVal.Caps`, `NatAbs.Le`, `BoolAbs.Le`, `OptTag.Le`,
`SumTag.Le`, `max_le`, `And`, `Or`, `Eq`, `True`, plus `solveArithV2` and user `leaf:=...`.
Returns ALL unsolved residual subgoals (never dropping secondary goals under `+residual`). -/
meta partial def solveAbsLeafV2 (ctx : WalkerCtx) (g : MVarId) : TacticM (Array MVarId) := do
  if ← g.isAssigned then return #[]
  if ← tryAssumptionHeadV2 g then return #[]
  let runLeaf (gLeaf : MVarId) : TacticM (Array MVarId) := do
    if ← solveArithV2 gLeaf then return #[]
    match ctx.leafTac? with
    | some tac =>
        setGoals [gLeaf]
        try
          evalTactic tac
          let rem ← getGoals
          if rem.isEmpty then return #[]
          if ctx.residual then return rem.toArray
          throwError "auto_v2: leaf tactic left {rem.length} unsolved goal(s); first:{indentD (MessageData.ofGoal rem.head!)}"
        catch ex =>
          if ctx.residual then return #[gLeaf]
          throw ex
    | none =>
        if ctx.residual then return #[gLeaf]
        throwError "auto_v2: unhandled leaf goal (supply `leaf:= ...` or `+residual`):{indentD (MessageData.ofGoal gLeaf)}"
  let drainSubgoals (gs : List MVarId) (origTy : Expr) : TacticM (Array MVarId) := do
    if gs.isEmpty then return #[]
    if gs.length == 1 then
      let g' := gs.head!
      let ty' ← g'.withContext do instantiateMVars (← g'.getType)
      if ty' != origTy then return ← solveAbsLeafV2 ctx g'
      return ← runLeaf g'
    let mut out : Array MVarId := #[]
    for g' in gs do
      out := out ++ (← solveAbsLeafV2 ctx g')
    return out
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if ty.isAppOf ``True then
    g.assign (mkConst ``True.intro); return #[]
  -- Auto-reduce hook condition leaves (`OpAbsHooks.opCond`, `IfAbsHooks.qDomCond`, `IfAbsHooks.smpCond`)
  if ty.isAppOf ``OpAbsHooks.opCond || ty.isAppOf ``IfAbsHooks.qDomCond ||
      ty.isAppOf ``IfAbsHooks.smpCond then
    let tyW ← g.withContext do whnfStopPred ty
    if tyW != ty then
      let g' ← g.change tyW
      return ← solveAbsLeafV2 ctx g'
  if let some (eqTy, a, b) := ty.eq? then
    if a == b || (eqTy.isConstOf ``Bool && (← g.withContext (isDefEq a b))) ||
        (← g.withContext (withTransparency .reducible (isDefEq a b))) then
      g.refl; return #[]
  if let .forallE _ dom body _ := ty then
    if !body.hasLooseBVars then
      if let some (_, a, b) := dom.cleanupAnnotations.eq? then
        let aW ← g.withContext do whnf a
        let bW ← g.withContext do whnf b
        if (aW.isAppOf ``Bool.false && bW.isAppOf ``Bool.true) ||
            (aW.isAppOf ``Bool.true && bW.isAppOf ``Bool.false) then
          let (_, g1) ← g.intro1
          g1.contradiction; return #[]
      if let some (_, a, b) := body.cleanupAnnotations.eq? then
        if a == b || (← g.withContext (withTransparency .reducible (isDefEq a b))) then
          let (_, g1) ← g.intro1
          g1.refl; return #[]
  if ty.isAppOf ``And then
    let [g1, g2] ← g.applyConst ``And.intro | return #[]
    let r1 ← solveAbsLeafV2 ctx g1
    let r2 ← solveAbsLeafV2 ctx g2
    return r1 ++ r2
  if ty.isAppOf ``Or && ty.getAppArgs.size == 2 then
    let saved ← Tactic.saveState
    let okL ← try
      let [g1] ← g.applyConst ``Or.inl | pure false
      let r1 ← solveAbsLeafV2 ctx g1
      pure (r1.isEmpty && (← g1.isAssigned) && (← getMVars (mkMVar g1)).isEmpty)
    catch _ => pure false
    if okL then return #[]
    saved.restore
    let okR ← try
      let [g2] ← g.applyConst ``Or.inr | pure false
      let r2 ← solveAbsLeafV2 ctx g2
      pure (r2.isEmpty && (← g2.isAssigned) && (← getMVars (mkMVar g2)).isEmpty)
    catch _ => pure false
    if okR then return #[]
    saved.restore
    return ← runLeaf g
  if ty.isAppOf ``AbsVal.Le then
    let args := ty.getAppArgs
    if args.size ≥ 2 && (args[args.size - 2]! == args[args.size - 1]! ||
        (← g.withContext (withTransparency .reducible (isDefEq args[args.size - 2]! args[args.size - 1]!)))) then
      let _ ← g.applyConst ``AbsVal.le_refl
      return #[]
    setGoals [g]
    try
      evalTactic (← `(tactic| dsimp only [AbsVal.Le, AbsVal.bot, NatAbs.Le, NatAbs.join,
        BoolAbs.Le, BoolAbs.bot, BoolAbs.ofBool, BoolAbs.and, BoolAbs.not, BoolAbs.join,
        OptTag.Le, OptTag.bot, OptTag.join, SumTag.Le, SumTag.bot, SumTag.join]))
    catch _ => pure ()
    if let some d := ctx.baseTac? then
      try evalTactic d catch _ => pure ()
    return ← drainSubgoals (← getGoals) ty
  if ty.isAppOf ``AbsVal.Caps then
    setGoals [g]
    try
      evalTactic (← `(tactic| dsimp only [AbsVal.Caps, AbsVal.bot, NatAbs.join,
        BoolAbs.bot, BoolAbs.ofBool, BoolAbs.and, BoolAbs.not, BoolAbs.join,
        OptTag.bot, OptTag.join, SumTag.bot, SumTag.join]))
    catch _ => pure ()
    if let some d := ctx.baseTac? then
      try evalTactic d catch _ => pure ()
    return ← drainSubgoals (← getGoals) ty
  if ty.isAppOf ``NatAbs.Le || ty.isAppOf ``BoolAbs.Le || ty.isAppOf ``OptTag.Le || ty.isAppOf ``SumTag.Le then
    setGoals [g]
    try
      evalTactic (← `(tactic| dsimp only [NatAbs.Le, NatAbs.join,
        BoolAbs.Le, BoolAbs.bot, BoolAbs.ofBool, BoolAbs.and, BoolAbs.not, BoolAbs.join,
        OptTag.Le, OptTag.bot, OptTag.join, SumTag.Le, SumTag.bot, SumTag.join]))
    catch _ => pure ()
    let gs ← getGoals
    if gs.isEmpty then return #[]
    if gs.length == 1 then
      let g' := gs.head!
      let ty' ← g'.withContext do instantiateMVars (← g'.getType)
      if ty' != ty then return ← solveAbsLeafV2 ctx g'
    else
      return ← drainSubgoals gs ty
  if ty.isAppOf ``LE.le && ty.getAppArgs.size == 4 then
    let lhs := ty.getAppArgs[2]!.cleanupAnnotations
    if lhs.isAppOf ``Max.max && lhs.getAppArgs.size == 4 then
      let [g1, g2] ← g.applyConst ``max_le | return ← runLeaf g
      let r1 ← solveAbsLeafV2 ctx g1
      let r2 ← solveAbsLeafV2 ctx g2
      return r1 ++ r2
    let leTy := ty.getAppArgs[0]!.cleanupAnnotations
    if !leTy.isConstOf ``Nat || lhs.containsConst (· == ``AbsVal.bot) ||
        ty.getAppArgs[3]!.containsConst (· == ``AbsVal.bot) ||
        lhs.containsConst (· == ``AbsVal.join) ||
        ty.getAppArgs[3]!.containsConst (· == ``AbsVal.join) then
      setGoals [g]
      try evalTactic (← `(tactic| dsimp only [AbsVal, AbsVal.bot, AbsVal.join])) catch _ => pure ()
      if let some d := ctx.baseTac? then
        try evalTactic d catch _ => pure ()
      let gs ← getGoals
      if gs.isEmpty then return #[]
      if gs.length == 1 then
        let g' := gs.head!
        let ty' ← g'.withContext do instantiateMVars (← g'.getType)
        if ty' != ty then return ← solveAbsLeafV2 ctx g'
      else
        return ← drainSubgoals gs ty
  runLeaf g

/-- Check whether a predicate `R : Env Γ → Prop` is trivially `RelTrue` / `fun _ => True`. -/
meta partial def isTrivRel (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.isAppOf ``RelTrue || e.isConstOf ``True then true
  else match e with
  | .lam _ _ body _ => isTrivRel body
  | _ => false

/-- Check whether a postcondition `P : Env Γ → t.denote → Prop` is trivially `PostTrue`. -/
meta partial def isTrivPost (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.isAppOf ``PostTrue || e.isConstOf ``True then true
  else match e with
  | .lam _ _ body _ => isTrivPost body
  | _ => false

/-- Try closing a relational leaf `∀ ..., ... → target` automatically if trivial (`True`,
`PostTrue`, `RelTrue`, exact assumption, `relTac?`, or arithmetic); otherwise return `some g'`
for clean residual subgoal mode. -/
meta partial def solveRelLeafV2 (ctx : WalkerCtx) (g : MVarId) : TacticM (Array MVarId) := do
  if ← g.isAssigned then return #[]
  let (_, g1) ← g.intros
  let ty ← g1.withContext do instantiateMVars (← g1.getType)
  let ty := ty.cleanupAnnotations
  if ty.isAppOf ``True || ty.isAppOf ``PostTrue || ty.isAppOf ``RelTrue then
    g1.assign (mkConst ``True.intro); return #[]
  if ty.isAppOf ``RelOpHooks.opRelPre then
    let tyW ← g1.withContext do whnfStopPred ty
    if tyW.isAppOf ``True then
      g1.assign (mkConst ``True.intro); return #[]
    if tyW != ty then
      let g1' ← g1.change tyW
      return ← solveRelLeafV2 ctx g1'
  if ← tryAssumptionHeadV2 g1 then return #[]
  -- Try quick `dsimp only [PostTrue, RelTrue, envHd, envTl, Env.get, Expr.eval, Ty.denote] at *`
  -- (beta-reduces `R ρ` and unfolds `Ty.denote` so `omega`/`linarith` see relational constraints!)
  setGoals [g1]
  try
    evalTactic (← `(tactic| dsimp only [PostTrue, RelTrue, envHd, envTl, Env.get, Expr.eval,
      Ty.denote, Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.PathProj.eval] at *))
  catch _ => pure ()
  let gs ← getGoals
  if gs.isEmpty then return #[]
  let g2 := gs.head!
  let ty2 ← g2.withContext do instantiateMVars (← g2.getType)
  if ty2.cleanupAnnotations.isAppOf ``True then
    g2.assign (mkConst ``True.intro); return #[]
  if ← tryAssumptionHeadV2 g2 then return #[]
  if let some relTac := ctx.relTac? then
    let saved ← Tactic.saveState
    let ok ← try
      setGoals [g2]
      evalTactic relTac
      pure (← getGoals).isEmpty
    catch _ => pure false
    if ok then return #[]
    saved.restore
  if ← solveArithV2 g2 then return #[]
  if ctx.residual then
    return #[g2]
  throwError "auto_v2: unsolved relational leaf (supply `rel:= ...` or `residual`):{indentD (MessageData.ofGoal g2)}"

/-- Close an equality goal `lhs = ?rhs` using optional `hooksTac?`/`joinTac?` and `rfl`. -/
meta def solveEqByDsimpV2 (dsimpTac? : Option Syntax) (gEq : MVarId) : TacticM Unit := do
  if ← gEq.isAssigned then return
  setGoals [gEq]
  if let some tac := dsimpTac? then
    try evalTactic tac catch _ => pure ()
  let gs ← getGoals
  if gs.isEmpty then return
  let g1 := gs.head!
  if ← g1.isAssigned then return
  let ty ← g1.withContext do instantiateMVars (← g1.getType)
  let some (_, lhs, rhs) := ty.eq? |
    throwError "auto_v2: expected equality goal for hook/join reduction, got{indentD (MessageData.ofGoal g1)}"
  if rhs.isMVar then
    let lhs' ← if dsimpTac?.isNone then g1.withContext (whnf lhs) else pure lhs
    rhs.mvarId!.assign lhs'
  g1.refl

/-- Apply optional `dsimp` tactic to a goal. -/
meta def dsimpGoalWithV2 (dsimpTac? : Option Syntax) (g : MVarId) : TacticM (Option MVarId) := do
  if ← g.isAssigned then return none
  if let some tac := dsimpTac? then
    setGoals [g]
    try evalTactic tac catch _ => pure ()
    let gs ← getGoals
    if gs.isEmpty then return none
    return some gs.head!
  return some g

/-- Close a trivial relational forwarding goal `∀ ..., ... → ?R' ...` by instantiating `?R'` to
`RelTrue` (when `keepPath == false`) OR to the exact path-refined invariant (when `keepPath == true`)
so `auto_comp_v2` threads branch/bind facts automatically! -/
meta def closeTrivRelImp (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let (fvars, g1) ← g.intros
  let ty ← g1.withContext do instantiateMVars (← g1.getType)
  let fn := ty.cleanupAnnotations.getAppFn
  if fn.isMVar then
    -- Instantiate `?R' := fun _ => True`
    let mTy ← g1.withContext do inferType fn
    let mTy ← g1.withContext do whnf mTy
    if let .forallE nm dom _ bi := mTy then
      fn.mvarId!.assign (Expr.lam nm dom (mkConst ``True) bi)
      g1.assign (mkConst ``True.intro)
      return
  let ty' ← g1.withContext do instantiateMVars (← g1.getType)
  if ty'.cleanupAnnotations.isAppOf ``True then
    g1.assign (mkConst ``True.intro); return
  if ← tryAssumptionHeadV2 g1 then return
  let _ := fvars
  throwError "auto_v2: could not auto-close relational forwarding goal:{indentD (MessageData.ofGoal g1)}"

/-- Instantiate a relational branch/bind target metavariable `?R' : Env Γ' → Prop` to `pred`
and close the implication goal `g` by intro + `And.intro` / `assumption`! -/
meta def closePathRelImp (g : MVarId) (targetPred? : Option Expr) : WalkM Unit := do
  if ← g.isAssigned then return
  let (fvars, g1) ← g.intros
  let ty ← g1.withContext do instantiateMVars (← g1.getType)
  let fn := ty.cleanupAnnotations.getAppFn
  if fn.isMVar then
    match targetPred? with
    | some pred =>
        fn.mvarId!.assign pred
        let ty2 ← g1.withContext do instantiateMVars (← g1.getType)
        -- Reduce head beta of `(fun ρ => ...) arg`
        let tyBeta ← g1.withContext do whnfCore ty2
        let g2 ← g1.change tyBeta
        let savedRel ← Tactic.saveState
        setGoals [g2]
        let ok ← try
          evalTactic (← `(tactic|
            (try dsimp only [envHd, envTl, Env.get, RelTrue, PostTrue]);
            repeat (first | exact trivial | rfl | assumption | refine ⟨?_, ?_⟩)))
          pure (← getGoals).isEmpty
        catch _ => pure false
        if ok then return
        savedRel.restore
        pushRelLeaf g2
        return
    | none =>
        closeTrivRelImp g
        return
  let _ := fvars
  pushRelLeaf g

/-! ## §4. Tag Inspection, Helper Dispatch, & Complete 32+-`Expr` Walker -/

meta partial def inspectBoolTagV2 (e : Expr) : MetaM (Option Name) := do
  let e ← instantiateMVars e
  let e ← whnfCore e.cleanupAnnotations
  match e.getAppFn.constName? with
  | some ``BoolAbs.bot => return some ``BoolAbs.bot
  | some ``BoolAbs.tt => return some ``BoolAbs.tt
  | some ``BoolAbs.ff => return some ``BoolAbs.ff
  | some ``BoolAbs.top => return some ``BoolAbs.top
  | some ``BoolAbs.ofBool =>
      let b ← whnfCore e.getAppArgs.back!
      if b.isAppOf ``Bool.true then return some ``BoolAbs.tt
      if b.isAppOf ``Bool.false then return some ``BoolAbs.ff
      return none
  | _ =>
      match ← unfoldDefinition? e with
      | some e' => inspectBoolTagV2 e'
      | none => return none

meta partial def inspectTagCtorV2 (e : Expr) (fuel : Nat := 16) : MetaM (Option Name) := do
  let mut cur ← whnfCore (← instantiateMVars e).cleanupAnnotations
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    if let some n := cur.getAppFn.constName? then
      if let some (.ctorInfo _) := (← getEnv).find? n then
        return some n
    match ← unfoldDefinition? cur with
    | some next => cur ← whnfCore next.cleanupAnnotations
    | none => return cur.getAppFn.constName?
  return cur.getAppFn.constName?

meta def inspectPairFirstTagV2 (e : Expr) : MetaM (Option Name) := do
  let e ← instantiateMVars e
  let e ← unfoldToCtorStopV2 {} e 16
  if e.isAppOf ``Prod.mk && e.getAppArgs.size ≥ 4 then
    inspectTagCtorV2 e.getAppArgs[2]!
  else
    return none

meta partial def isPathVarExprV2 (e : Expr) : MetaM Bool := do
  let e ← unfoldToCtorStopV2 {} e 16
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.var => return true
  | some ``ReductionDsl.Expr.fst | some ``ReductionDsl.Expr.snd =>
      isPathVarExprV2 e.getAppArgs.back!
  | _ => return false

meta def assignExactV2 (g : MVarId) (val : Expr) : MetaM Unit := do
  let ok ← g.withContext do isDefEq (← g.getType) (← inferType val)
  unless ok do
    throwError "auto_v2: cannot unify goal{indentD (MessageData.ofGoal g)}with{indentD (← g.withContext do inferType val)}"
  g.assign val

/-- Try applying a matching helper lemma from `ctx.helpers` to `g`. -/
meta def tryHelperOnV2 (astHead : Option Name) (g : MVarId) : WalkM (Option (Array MVarId)) := do
  let ctx ← read
  let some hd := astHead | return none
  unless ctx.helpers.stopHeads.contains hd do return none
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let tyC := ty.cleanupAnnotations
  for (h?, lem) in ctx.helpers.entries do
    if h? == some hd then
      let saved ← saveState
      try
        let gs ← g.apply lem { newGoals := .nonDependentOnly }
        return some gs.toArray
      catch _ =>
        restoreState saved
      if tyC.isAppOf ``AutoExprOKRel && tyC.getAppArgs.size == 14 then
        let saved2 ← saveState
        try
          let [ge, gLe, gP, gW] ← applyRuleExplicit g ``autoExprRel_weaken_out tyC.getAppArgs[:6] |
            throwError "weaken"
          let gs ← ge.apply lem { newGoals := .nonDependentOnly }
          pushLeaf gLe
          pushRelLeaf gP
          solveSumWorkV2 gW
          return some gs.toArray
        catch _ =>
          restoreState saved2
      if tyC.isAppOf ``AutoOKRelAcc && tyC.getAppArgs.size == 20 then
        let saved3 ← saveState
        try
          let [gc, gLe, gP, gCap] ← applyRuleExplicit g ``autoOKRelAcc_weaken_out tyC.getAppArgs[:11] |
            throwError "weaken"
          let gs ← gc.apply lem { newGoals := .nonDependentOnly }
          pushLeaf gLe
          pushRelLeaf gP
          solveSumWorkV2 gCap
          return some gs.toArray
        catch _ =>
          restoreState saved3
  return none

/-- Unfold `raw` until a constructor/renameM/liftComp or a registered helper lemma applies. -/
meta def unfoldOrApplyHelperV2 (g : MVarId) (raw : Expr) (fuel : Nat := 32) :
    WalkM (Sum (Array MVarId) Expr) := do
  let ctx ← read
  let mut cur ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads raw
  for _ in [:fuel] do
    let hd := cur.getAppFn.constName?
    if let some gs ← tryHelperOnV2 hd g then
      return .inl gs
    match hd with
    | some n =>
        if ctx.helpers.stopHeads.contains n then
          match ← g.withContext (unfoldDefinition? cur) with
          | some next =>
              cur ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads next
          | none =>
              throwError "auto_v2: helper for `{n}` failed and `{n}` cannot be unfolded in{indentD (MessageData.ofGoal g)}"
        else
          return .inr cur
    | none => return .inr cur
  throwError "auto_v2: exceeded unfold fuel resolving `{cur.getAppFn}` in{indentD (MessageData.ofGoal g)}"

meta def assignEqMemo (g : MVarId) (targetVal proofVal : Expr) : MetaM Unit := do
  let ty ← g.withContext do instantiateMVars (← g.getType)
  if let some (_, _, rhs) := ty.eq? then
    if rhs.isMVar then rhs.mvarId!.assign targetVal
  assignExactV2 g proofVal

/-- Memoized hook reduction for `Expr.op o e`: caches `(o, absVal)` → `(out, io, ow, hOut, hIo, hWork)`
so repeated operator calls avoid redundant `dsimp` and typeclass elaboration! -/
meta def solveOpHookMemo (oExpr aExpr : Expr) (gOut gIo gWork : MVarId) : WalkM Unit := do
  let ctx ← read
  let oKey ← gOut.withContext do instantiateMVars oExpr
  let aKey ← gOut.withContext do instantiateMVars aExpr
  let key := (oKey.cleanupAnnotations, aKey.cleanupAnnotations)
  if let some entry := (← get).opMemo.get? key then
    let saved ← saveState
    let ok ← try
      assignEqMemo gOut entry.out entry.hOut
      assignEqMemo gIo entry.io entry.hIo
      assignEqMemo gWork entry.ow entry.hWork
      pure true
    catch _ => pure false
    if ok then return
    restoreState saved
  solveEqByDsimpV2 ctx.hooksTac? gOut
  solveEqByDsimpV2 ctx.hooksTac? gIo
  solveEqByDsimpV2 ctx.hooksTac? gWork
  let hOut ← instantiateMVars (mkMVar gOut)
  let hIo ← instantiateMVars (mkMVar gIo)
  let hWork ← instantiateMVars (mkMVar gWork)
  let outTy ← gOut.withContext do instantiateMVars (← gOut.getType)
  let ioTy ← gIo.withContext do instantiateMVars (← gIo.getType)
  let wTy ← gWork.withContext do instantiateMVars (← gWork.getType)
  if let (some (_, _, out), some (_, _, io), some (_, _, ow)) := (outTy.eq?, ioTy.eq?, wTy.eq?) then
    modify fun st =>
      { st with opMemo := st.opMemo.insert key { out, io, ow, hOut, hIo, hWork } }

/-- Memoized query hook reduction for `(g, absVal)`. -/
meta def solveQueryHookMemo (tagExpr aExpr : Expr) (gOut gWork : MVarId) : WalkM Unit := do
  let ctx ← read
  let k1 ← gOut.withContext do instantiateMVars tagExpr
  let k2 ← gOut.withContext do instantiateMVars aExpr
  let key := (k1.cleanupAnnotations, k2.cleanupAnnotations)
  if let some entry := (← get).queryMemo.get? key then
    let saved ← saveState
    let ok ← try
      assignEqMemo gOut entry.out entry.hOut
      assignEqMemo gWork entry.qw entry.hWork
      pure true
    catch _ => pure false
    if ok then return
    restoreState saved
  solveEqByDsimpV2 ctx.hooksTac? gOut
  solveEqByDsimpV2 ctx.hooksTac? gWork
  let hOut ← instantiateMVars (mkMVar gOut)
  let hWork ← instantiateMVars (mkMVar gWork)
  let outTy ← gOut.withContext do instantiateMVars (← gOut.getType)
  let wTy ← gWork.withContext do instantiateMVars (← gWork.getType)
  if let (some (_, _, out), some (_, _, qw)) := (outTy.eq?, wTy.eq?) then
    modify fun st =>
      { st with queryMemo := st.queryMemo.insert key { out, qw, hOut, hWork } }

/-- Memoized sampler hook reduction for `(s, absVal)`. -/
meta def solveSampHookMemo (sExpr aExpr : Expr) (gOut gWork : MVarId) : WalkM Unit := do
  let ctx ← read
  let k1 ← gOut.withContext do instantiateMVars sExpr
  let k2 ← gOut.withContext do instantiateMVars aExpr
  let key := (k1.cleanupAnnotations, k2.cleanupAnnotations)
  if let some entry := (← get).sampMemo.get? key then
    let saved ← saveState
    let ok ← try
      assignEqMemo gOut entry.out entry.hOut
      assignEqMemo gWork entry.sw entry.hWork
      pure true
    catch _ => pure false
    if ok then return
    restoreState saved
  solveEqByDsimpV2 ctx.hooksTac? gOut
  solveEqByDsimpV2 ctx.hooksTac? gWork
  let hOut ← instantiateMVars (mkMVar gOut)
  let hWork ← instantiateMVars (mkMVar gWork)
  let outTy ← gOut.withContext do instantiateMVars (← gOut.getType)
  let wTy ← gWork.withContext do instantiateMVars (← gWork.getType)
  if let (some (_, _, out), some (_, _, sw)) := (outTy.eq?, wTy.eq?) then
    modify fun st =>
      { st with sampMemo := st.sampMemo.insert key { out, sw, hOut, hWork } }

/-- Build `fun ρ : Env Γ => rEnv ρ ∧ scrE.eval ρ = none` for a `caseOpt` `none` branch. -/
meta def mkOptNonePred (gBr : MVarId) (ctxList rEnv scrE : Expr) : MetaM Expr :=
  gBr.withContext do
    let envTy ← mkAppM ``Env #[ctxList]
    withLocalDeclD `ρ envTy fun ρ => do
      let eEv ← mkAppM ``Expr.eval #[scrE, ρ]
      let eTy ← whnf (← inferType eEv)
      let someElemTy := eTy.getAppArgs[0]!
      let noneE ← mkAppOptM ``Option.none #[some someElemTy]
      let eqN ← mkEq eEv noneE
      mkLambdaFVars #[ρ] (← mkAppM ``And #[mkApp rEnv ρ, eqN])

/-- Build `fun ρ' : Env (t :: Γ) => rEnv (envTl ρ') ∧ scrE.eval (envTl ρ') = some (envHd ρ')`
for a `caseOpt` `some` branch (`ctxIdx = 6` for `AutoExprOKRel`, `11` for `AutoOKRelAcc`). -/
meta def mkOptSomePred (gBr : MVarId) (ctxIdx : Nat) (rEnv scrE : Expr) : MetaM Expr :=
  gBr.withContext do
    let t' ← instantiateMVars (← gBr.getType)
    let envNextTy ← mkAppM ``Env #[t'.cleanupAnnotations.getAppArgs[ctxIdx]!]
    withLocalDeclD `ρ' envNextTy fun ρ' => do
      let tl ← mkAppM ``envTl #[ρ']
      let v0 ← mkAppM ``envHd #[ρ']
      let eEv ← mkAppM ``Expr.eval #[scrE, tl]
      let someV ← mkAppM ``Option.some #[v0]
      let eqS ← mkEq eEv someV
      mkLambdaFVars #[ρ'] (← mkAppM ``And #[mkApp rEnv tl, eqS])

/-- Build `fun ρ' : Env (t :: Γ) => rEnv (envTl ρ') ∧ scrE.eval (envTl ρ') = Sum.inl (envHd ρ')`
for a `caseSum` `inl` branch (`ctxIdx = 6` for `AutoExprOKRel`, `11` for `AutoOKRelAcc`). -/
meta def mkSumInlPred (gBr : MVarId) (ctxIdx : Nat) (rEnv scrE : Expr) : MetaM Expr :=
  gBr.withContext do
    let t' ← instantiateMVars (← gBr.getType)
    let envNextTy ← mkAppM ``Env #[t'.cleanupAnnotations.getAppArgs[ctxIdx]!]
    withLocalDeclD `ρ' envNextTy fun ρ' => do
      let tl ← mkAppM ``envTl #[ρ']
      let v0 ← mkAppM ``envHd #[ρ']
      let eEv ← mkAppM ``Expr.eval #[scrE, tl]
      let eTy ← whnf (← inferType eEv)
      let inlV ← mkAppOptM ``Sum.inl #[some eTy.getAppArgs[0]!, some eTy.getAppArgs[1]!, some v0]
      let eqL ← mkEq eEv inlV
      mkLambdaFVars #[ρ'] (← mkAppM ``And #[mkApp rEnv tl, eqL])

/-- Build `fun ρ' : Env (u :: Γ) => rEnv (envTl ρ') ∧ scrE.eval (envTl ρ') = Sum.inr (envHd ρ')`
for a `caseSum` `inr` branch (`ctxIdx = 6` for `AutoExprOKRel`, `11` for `AutoOKRelAcc`). -/
meta def mkSumInrPred (gBr : MVarId) (ctxIdx : Nat) (rEnv scrE : Expr) : MetaM Expr :=
  gBr.withContext do
    let t' ← instantiateMVars (← gBr.getType)
    let envNextTy ← mkAppM ``Env #[t'.cleanupAnnotations.getAppArgs[ctxIdx]!]
    withLocalDeclD `ρ' envNextTy fun ρ' => do
      let tl ← mkAppM ``envTl #[ρ']
      let v0 ← mkAppM ``envHd #[ρ']
      let eEv ← mkAppM ``Expr.eval #[scrE, tl]
      let eTy ← whnf (← inferType eEv)
      let inrV ← mkAppOptM ``Sum.inr #[some eTy.getAppArgs[0]!, some eTy.getAppArgs[1]!, some v0]
      let eqR ← mkEq eEv inrV
      mkLambdaFVars #[ρ'] (← mkAppM ``And #[mkApp rEnv tl, eqR])

mutual

/-- Synthesize a scrutinee `AutoExprOKRel` subgoal `(scrMVar, scrU, scrW)` from an `AutoExprOKRel` goal. -/
meta partial def synthExprScrV2 (g : MVarId) (tyArgs : Array Expr) (scrTy scr : Expr) :
    WalkM (Expr × Expr × Expr) := do
  let scrU ← g.withContext do
    mkFreshExprMVar (some (mkApp4 (mkConst ``AbsVal) tyArgs[0]! tyArgs[3]! tyArgs[4]! scrTy))
  let envTy ← g.withContext do mkAppM ``Env #[tyArgs[6]!]
  let valTy ← g.withContext do mkAppM ``Ty.denote #[scrTy]
  let postTy := Expr.forallE `_ envTy (Expr.forallE `_ valTy (mkSort .zero) .default) .default
  let scrP ← g.withContext do mkFreshExprMVar (some postTy)
  let scrW ← g.withContext do mkFreshExprMVar (some (mkConst ``Nat))
  let scrGoalTy := mkAppN (mkConst ``AutoExprOKRel [])
    #[tyArgs[0]!, tyArgs[1]!, tyArgs[2]!, tyArgs[3]!, tyArgs[4]!, tyArgs[5]!,
      tyArgs[6]!, scrTy, tyArgs[8]!, tyArgs[9]!, scr, scrU, scrP, scrW]
  let scrMVar ← g.withContext do mkFreshExprSyntheticOpaqueMVar scrGoalTy
  stepExprRelSynth scrMVar.mvarId!
  return (scrMVar, scrU, scrW)

/-- Bottom-up `AutoExprOKRel w enc B opW ε R e ?U ?P ?w` synthesizer covering ALL 32+
`ReductionDsl.Expr` constructors + `Expr.renameM` + `(op, absVal)` memoization! -/
meta partial def stepExprRelSynth (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHeadV2 g then return
  let ctx ← read
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``AutoExprOKRel && ty.getAppArgs.size == 14 do
    throwError "auto_expr_v2: expected `AutoExprOKRel` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let pfx := args[:6].toArray
  let eRaw := args[10]!
  let e ← match ← unfoldOrApplyHelperV2 g eRaw with
    | .inl gs =>
        for g' in gs do
          let ty' ← g'.withContext do instantiateMVars (← g'.getType)
          let tyC := ty'.cleanupAnnotations
          if tyC.isAppOf ``AutoExprOKRel && tyC.getAppArgs.size == 14 then
            if tyC.getAppArgs[11]!.isMVar then stepExprRelSynth g' else stepExprRelCheck g'
          else
            pushLeaf g'
        return
    | .inr e => pure e
  let applyRule (nm : Name) : MetaM (List MVarId) := applyRuleExplicit g nm pfx
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.var =>
      let v ← g.withContext do unfoldToCtorStopV2 {} e.getAppArgs.back!
      match v.getAppFn.constName? with
      | some ``ReductionDsl.Var.zero =>
          let saved ← saveState
          try
            let _ ← applyRule ``autoExprRel_var_zero
          catch _ =>
            restoreState saved
            let _ ← applyRule ``autoExprRel_var
      | some ``ReductionDsl.Var.succ =>
          let saved ← saveState
          try
            let [g'] ← applyRule ``autoExprRel_var_succ | throwError "var.succ"
            stepExprRelSynth g'
          catch _ =>
            restoreState saved
            let _ ← applyRule ``autoExprRel_var
      | _ => let _ ← applyRule ``autoExprRel_var
  | some ``ReductionDsl.Expr.unit => let _ ← applyRule ``autoExprRel_unit
  | some ``ReductionDsl.Expr.bool => let _ ← applyRule ``autoExprRel_bool
  | some ``ReductionDsl.Expr.nat =>
      let [gf] ← applyRule ``autoExprRel_nat | throwError "auto_expr_v2: nat"
      pushLeaf gf
  | some ``ReductionDsl.Expr.not =>
      let [ge] ← applyRule ``autoExprRel_not | throwError "auto_expr_v2: not"
      stepExprRelSynth ge
  | some ``ReductionDsl.Expr.and =>
      let [ga, gb, gw] ← applyRule ``autoExprRel_and | throwError "auto_expr_v2: and"
      stepExprRelSynth ga; stepExprRelSynth gb; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.add =>
      let [ga, gb, gf, gw] ← applyRule ``autoExprRel_add | throwError "auto_expr_v2: add"
      stepExprRelSynth ga; stepExprRelSynth gb; pushLeaf gf; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.sub =>
      let [ga, gb, gw] ← applyRule ``autoExprRel_sub | throwError "auto_expr_v2: sub"
      stepExprRelSynth ga; stepExprRelSynth gb; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.mulK =>
      let [gk, ga, gf, gw] ← applyRule ``autoExprRel_mulK | throwError "auto_expr_v2: mulK"
      pushLeaf gk; stepExprRelSynth ga; pushLeaf gf; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.divK =>
      let [gk, ga, gw] ← applyRule ``autoExprRel_divK | throwError "auto_expr_v2: divK"
      pushLeaf gk; stepExprRelSynth ga; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.modK =>
      let [gk, ga, gw] ← applyRule ``autoExprRel_modK | throwError "auto_expr_v2: modK"
      pushLeaf gk; stepExprRelSynth ga; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.lt =>
      let [ga, gb, gw] ← applyRule ``autoExprRel_lt | throwError "auto_expr_v2: lt"
      stepExprRelSynth ga; stepExprRelSynth gb; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.eqN =>
      let [ga, gb, gw] ← applyRule ``autoExprRel_eqN | throwError "auto_expr_v2: eqN"
      stepExprRelSynth ga; stepExprRelSynth gb; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.pair =>
      let [ga, gb, gw] ← applyRule ``autoExprRel_pair | throwError "auto_expr_v2: pair"
      stepExprRelSynth ga; stepExprRelSynth gb; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.fst =>
      let [gp] ← applyRule ``autoExprRel_fst | throwError "auto_expr_v2: fst"
      stepExprRelSynth gp
  | some ``ReductionDsl.Expr.snd =>
      let [gp] ← applyRule ``autoExprRel_snd | throwError "auto_expr_v2: snd"
      stepExprRelSynth gp
  | some ``ReductionDsl.Expr.none => let _ ← applyRule ``autoExprRel_none
  | some ``ReductionDsl.Expr.some =>
      let [ge] ← applyRule ``autoExprRel_some | throwError "auto_expr_v2: some"
      stepExprRelSynth ge
  | some ``ReductionDsl.Expr.inl =>
      let [ge] ← applyRule ``autoExprRel_inl | throwError "auto_expr_v2: inl"
      stepExprRelSynth ge
  | some ``ReductionDsl.Expr.inr =>
      let [ge] ← applyRule ``autoExprRel_inr | throwError "auto_expr_v2: inr"
      stepExprRelSynth ge
  | some ``ReductionDsl.Expr.nil => let _ ← applyRule ``autoExprRel_nil
  | some ``ReductionDsl.Expr.len =>
      let [gl] ← applyRule ``autoExprRel_len | throwError "auto_expr_v2: len"
      stepExprRelSynth gl
  | some ``ReductionDsl.Expr.take =>
      let [gn, gl, gw] ← applyRule ``autoExprRel_take | throwError "auto_expr_v2: take"
      stepExprRelSynth gn; stepExprRelSynth gl; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.cons =>
      let [gx, gl, gLe, gL, gw] ← applyRule ``autoExprRel_cons_le | throwError "auto_expr_v2: cons"
      stepExprRelSynth gx; stepExprRelSynth gl
      pushLeaf gLe; pushLeaf gL; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.appendL =>
      let [gK, ga, gb, gLa, gLb, gw] ← applyRule ``autoExprRel_appendL_le |
        throwError "auto_expr_v2: appendL"
      pushLeaf gK; stepExprRelSynth ga; stepExprRelSynth gb
      -- Unify `U` with `ab` when `aa == ab` or assign `U` to `AbsVal.join`?
      let tyLb ← gLb.withContext do instantiateMVars (← gLb.getType)
      let tyLa ← gLa.withContext do instantiateMVars (← gLa.getType)
      let uVar := tyLa.cleanupAnnotations.getAppArgs.back!
      if uVar.isMVar then
        let aa := tyLa.cleanupAnnotations.getAppArgs[tyLa.cleanupAnnotations.getAppArgs.size - 2]!
        let ab := tyLb.cleanupAnnotations.getAppArgs[tyLb.cleanupAnnotations.getAppArgs.size - 2]!
        if aa == ab then
          uVar.mvarId!.assign aa
        else
          let jE ← gLa.withContext do
            mkApp4 (mkConst ``AbsVal.join) args[0]! args[3]! args[4]!
              tyLa.cleanupAnnotations.getAppArgs[tyLa.cleanupAnnotations.getAppArgs.size - 3]!
              |> fun f => pure (mkApp2 f aa ab)
          uVar.mvarId!.assign jE
      pushLeaf gLa; pushLeaf gLb; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.tconst =>
      let [ge] ← applyRule ``autoExprRel_tconst | throwError "auto_expr_v2: tconst"
      stepExprRelSynth ge
  | some ``ReductionDsl.Expr.tget =>
      let [gm, gi, gw] ← applyRule ``autoExprRel_tget | throwError "auto_expr_v2: tget"
      stepExprRelSynth gm; stepExprRelSynth gi; solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.tset =>
      let [gm, gi, gv, gLe, gw] ← applyRule ``autoExprRel_tset_le | throwError "auto_expr_v2: tset"
      stepExprRelSynth gm; stepExprRelSynth gi; stepExprRelSynth gv
      pushLeaf gLe; solveSum3WorkV2 gw
  | some ``ReductionDsl.Expr.letE =>
      let [gx, gRb, gb, gw] ← applyRule ``autoExprRel_letE | throwError "auto_expr_v2: letE"
      stepExprRelSynth gx
      let rEnv := args[9]!
      if isTrivRel rEnv then
        closeTrivRelImp gRb
      else
        -- Thread `R (envTl ρ')`
        let envNextTy ← gb.withContext do
          let t' ← instantiateMVars (← gb.getType)
          mkAppM ``Env #[t'.cleanupAnnotations.getAppArgs[6]!]
        let tlPred ← gb.withContext do
          withLocalDeclD `ρ' envNextTy fun ρ' => do
            let tl ← mkAppM ``envTl #[ρ']
            mkLambdaFVars #[ρ'] (mkApp rEnv tl)
        closePathRelImp gRb (some tlPred)
      stepExprRelSynth gb
      solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.anyB =>
      let [gK, gl, gp, gw] ← applyRule ``autoExprRel_anyB | throwError "auto_expr_v2: anyB"
      pushLeaf gK; stepExprRelSynth gl; stepExprRelSynth gp; solveSum3WorkV2 gw
  | some ``ReductionDsl.Expr.findB =>
      let [gK, gl, gp, gw] ← applyRule ``autoExprRel_findB | throwError "auto_expr_v2: findB"
      pushLeaf gK; stepExprRelSynth gl; stepExprRelSynth gp; solveSum3WorkV2 gw
  | some ``ReductionDsl.Expr.mapB =>
      let [gK, gl, gf, gw] ← applyRule ``autoExprRel_mapB | throwError "auto_expr_v2: mapB"
      pushLeaf gK; stepExprRelSynth gl; stepExprRelSynth gf; solveSum3WorkV2 gw
  | some ``ReductionDsl.Expr.foldrB =>
      let [gK, gl, gz, gzLe, gzInv, gf, gw] ← applyRule ``autoExprRel_foldrB_inv |
        throwError "auto_expr_v2: foldrB"
      pushLeaf gK; stepExprRelSynth gl; stepExprRelSynth gz
      -- Default abstract invariant `U := az` when `?U` is still a metavariable
      let tyZLe ← gzLe.withContext do instantiateMVars (← gzLe.getType)
      let zArgs := tyZLe.cleanupAnnotations.getAppArgs
      if zArgs.size ≥ 2 && zArgs[zArgs.size - 1]!.isMVar then
        zArgs[zArgs.size - 1]!.mvarId!.assign zArgs[zArgs.size - 2]!
      pushLeaf gzLe
      -- Default relational loop invariant `RInv := PostTrue` in synth mode
      let tyZInv ← gzInv.withContext do instantiateMVars (← gzInv.getType)
      let invBody := peelBindersNoUnfold tyZInv
      if invBody.getAppFn.isMVar then
        let mTy ← gzInv.withContext do inferType invBody.getAppFn
        let mTy' ← gzInv.withContext do whnf mTy
        if let .forallE n1 d1 b1 bi1 := mTy' then
          if let .forallE n2 d2 _ bi2 := b1 then
            invBody.getAppFn.mvarId!.assign
              (Expr.lam n1 d1 (Expr.lam n2 d2 (mkConst ``True) bi2) bi1)
      pushRelLeaf gzInv
      stepExprRelCheck gf
      solveSum3WorkV2 gw
  | some ``ReductionDsl.Expr.op =>
      let oExpr := e.getAppArgs[e.getAppArgs.size - 2]!
      if ctx.isRelOp then
        let fn ← g.withContext do
          pure (mkAppN (← mkConstWithFreshMVarLevels ``autoExprRel_op_relHook) (pfx ++ #[ctx.H, ctx.hH]))
        let savedOp ← saveState
        let applied? ← try
          let gs ← g.withContext (g.apply fn { newGoals := .nonDependentOnly })
          pure (some gs)
        catch _ =>
          restoreState savedOp
          pure none
        match applied? with
        | some [ge, gCond, gPre, gOut, gIo, gWork, gCap, gFit, gw] =>
            stepExprRelSynth ge
            let aExpr ← ge.withContext do
              let tyE ← instantiateMVars (← ge.getType)
              pure tyE.cleanupAnnotations.getAppArgs[11]!
            solveOpHookMemo oExpr aExpr gOut gIo gWork
            if let some gCond' ← dsimpGoalWithV2 ctx.hooksTac? gCond then pushLeaf gCond'
            pushRelLeaf gPre
            if let some gCap' ← dsimpGoalWithV2 ctx.hooksTac? gCap then pushLeaf gCap'
            pushLeaf gFit
            solveSumWorkV2 gw
        | _ =>
            restoreState savedOp
            let [gInner, gLe, gP, gW] ← applyRule ``autoExprRel_weaken_out |
              throwError "auto_expr_v2: op (RelOpHooks)"
            stepExprRelSynth gInner
            let tyLe ← gLe.withContext do instantiateMVars (← gLe.getType)
            let leArgs := tyLe.cleanupAnnotations.getAppArgs
            if leArgs.size ≥ 2 && leArgs[leArgs.size - 1]!.isMVar then
              leArgs[leArgs.size - 1]!.mvarId!.assign leArgs[leArgs.size - 2]!
            pushLeaf gLe
            let tyP ← gP.withContext do instantiateMVars (← gP.getType)
            let pBody := peelBindersNoUnfold tyP
            if pBody.getAppFn.isMVar then
              let mTy ← gP.withContext do whnf (← inferType pBody.getAppFn)
              if let .forallE n1 d1 b1 bi1 := mTy then
                let b1W ← gP.withContext do whnf b1
                if let .forallE n2 d2 _ bi2 := b1W then
                  pBody.getAppFn.mvarId!.assign
                    (Expr.lam n1 d1 (Expr.lam n2 d2 (mkConst ``True) bi2) bi1)
            pushRelLeaf gP
            solveSumWorkV2 gW
      else
        let fn ← g.withContext do
          pure (mkAppN (← mkConstWithFreshMVarLevels ``autoExprRel_op_hook) (pfx ++ #[ctx.H, ctx.hH]))
        let [ge, gCond, gOut, gIo, gWork, gCap, gFit, gw] ←
          g.withContext (g.apply fn { newGoals := .nonDependentOnly }) |
          throwError "auto_expr_v2: op (OpAbsHooks)"
        stepExprRelSynth ge
        let aExpr ← ge.withContext do
          let tyE ← instantiateMVars (← ge.getType)
          pure tyE.cleanupAnnotations.getAppArgs[11]!
        solveOpHookMemo oExpr aExpr gOut gIo gWork
        if let some gCond' ← dsimpGoalWithV2 ctx.hooksTac? gCond then pushLeaf gCond'
        if let some gCap' ← dsimpGoalWithV2 ctx.hooksTac? gCap then pushLeaf gCap'
        pushLeaf gFit
        solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.ite =>
      let [gc, ga, gb, gEq, gwa, gwb] ← applyRule ``autoExprRel_ite_join |
        throwError "auto_expr_v2: ite"
      stepExprRelSynth gc; stepExprRelSynth ga; stepExprRelSynth gb
      solveEqByDsimpV2 ctx.joinTac? gEq
      solveBranchWorkV2 gwa gwb
  | some ``ReductionDsl.Expr.caseOpt =>
      let eArgs := e.getAppArgs
      let scrE := eArgs[eArgs.size - 3]!
      let optTy := mkApp2 (mkConst ``Ty.opt) args[0]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, _) ← synthExprScrV2 g args optTy scrE
      let rEnv := args[9]!
      match ← g.withContext (inspectPairFirstTagV2 scrU) with
      | some ``OptTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExprRel_caseOpt_bot #[scrMVar]
          g.assign pf
      | some ``OptTag.none =>
          let [ge, gn, gw] ← applyRule ``autoExprRel_caseOpt_none |
            throwError "auto_expr_v2: caseOpt.none"
          assignExactV2 ge scrMVar; stepExprRelSynth gn; solveSumWorkV2 gw
      | some ``OptTag.some =>
          let [ge, gRs, gs, gw] ← applyRule ``autoExprRel_caseOpt_some |
            throwError "auto_expr_v2: caseOpt.some"
          assignExactV2 ge scrMVar
          if isTrivRel rEnv then closeTrivRelImp gRs
          else closePathRelImp gRs (some (← mkOptSomePred gs 6 rEnv scrE))
          stepExprRelSynth gs; solveSumWorkV2 gw
      | _ =>
          let [ge, gn, gs, gEq, gwn, gws] ← applyRule ``autoExprRel_caseOpt_join |
            throwError "auto_expr_v2: caseOpt"
          assignExactV2 ge scrMVar; stepExprRelSynth gn; stepExprRelSynth gs
          solveEqByDsimpV2 ctx.joinTac? gEq; solveBranchWorkV2 gwn gws
  | some ``ReductionDsl.Expr.caseSum =>
      let eArgs := e.getAppArgs
      let scrE := eArgs[eArgs.size - 3]!
      let sumTy := mkApp3 (mkConst ``Ty.sum) args[0]! eArgs[eArgs.size - 6]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, _) ← synthExprScrV2 g args sumTy scrE
      let rEnv := args[9]!
      match ← g.withContext (inspectPairFirstTagV2 scrU) with
      | some ``SumTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExprRel_caseSum_bot #[scrMVar]
          g.assign pf
      | some ``SumTag.inl =>
          let [ge, gRl, gl, gw] ← applyRule ``autoExprRel_caseSum_inl |
            throwError "auto_expr_v2: caseSum.inl"
          assignExactV2 ge scrMVar
          if isTrivRel rEnv then closeTrivRelImp gRl
          else closePathRelImp gRl (some (← mkSumInlPred gl 6 rEnv scrE))
          stepExprRelSynth gl; solveSumWorkV2 gw
      | some ``SumTag.inr =>
          let [ge, gRr, gr, gw] ← applyRule ``autoExprRel_caseSum_inr |
            throwError "auto_expr_v2: caseSum.inr"
          assignExactV2 ge scrMVar
          if isTrivRel rEnv then closeTrivRelImp gRr
          else closePathRelImp gRr (some (← mkSumInrPred gr 6 rEnv scrE))
          stepExprRelSynth gr; solveSumWorkV2 gw
      | _ =>
          let [ge, gl, gr, gEq, gwl, gwr] ← applyRule ``autoExprRel_caseSum_join |
            throwError "auto_expr_v2: caseSum"
          assignExactV2 ge scrMVar; stepExprRelSynth gl; stepExprRelSynth gr
          solveEqByDsimpV2 ctx.joinTac? gEq; solveBranchWorkV2 gwl gwr
  | some ``ReductionDsl.Expr.renameM =>
      let [gXi, gR, gP, ge] ← applyRule ``autoExprRel_renameM |
        throwError "auto_expr_v2: renameM"
      pushLeaf gXi; pushRelLeaf gR; pushRelLeaf gP; stepExprRelSynth ge
  | _ =>
      throwError "auto_expr_v2: unsupported Expr head `{e.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-- Top-down checking mode for `AutoExprOKRel w enc B opW ε R e U P wCap`: checks branches
directly against `(U, P)` with ZERO `AbsVal.join`! -/
meta partial def stepExprRelCheck (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHeadV2 g then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``AutoExprOKRel && ty.getAppArgs.size == 14 do
    throwError "auto_expr_v2: expected `AutoExprOKRel` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let pfx := args[:6].toArray
  let eRaw := args[10]!
  let uRaw := args[11]!
  let postRaw := args[12]!
  let wCap := args[13]!
  let e ← match ← unfoldOrApplyHelperV2 g eRaw with
    | .inl gs =>
        for g' in gs do
          let ty' ← g'.withContext do instantiateMVars (← g'.getType)
          let tyC := ty'.cleanupAnnotations
          if tyC.isAppOf ``AutoExprOKRel && tyC.getAppArgs.size == 14 then
            if tyC.getAppArgs[11]!.isMVar then stepExprRelSynth g' else stepExprRelCheck g'
          else
            pushLeaf g'
        return
    | .inr e => pure e
  let applyRule (nm : Name) : MetaM (List MVarId) := applyRuleExplicit g nm pfx
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.letE =>
      let [gx, gRb, gb, gw] ← applyRule ``autoExprRel_letE | throwError "auto_expr_v2 check: letE"
      stepExprRelSynth gx
      let rEnv := args[9]!
      if isTrivRel rEnv && isTrivPost postRaw then
        closeTrivRelImp gRb
      else
        let envNextTy ← gb.withContext do
          let t' ← instantiateMVars (← gb.getType)
          mkAppM ``Env #[t'.cleanupAnnotations.getAppArgs[6]!]
        let xExpr := e.getAppArgs[e.getAppArgs.size - 2]!
        let pred ← gb.withContext do
          withLocalDeclD `ρ' envNextTy fun ρ' => do
            let tl ← mkAppM ``envTl #[ρ']
            let rTl := mkApp rEnv tl
            let v0 ← mkAppM ``envHd #[ρ']
            let xEv ← mkAppM ``Expr.eval #[xExpr, tl]
            let eqE ← mkEq v0 xEv
            let conj ← mkAppM ``And #[rTl, eqE]
            mkLambdaFVars #[ρ'] conj
        closePathRelImp gRb (some pred)
      let tyW ← gw.withContext do instantiateMVars (← gw.getType)
      if let some (wx, wb) := splitNatAddV2 tyW.getAppArgs[2]! then
        if !wCap.isMVar && wb.isMVar && (← isNatZeroV2 wx) then wb.mvarId!.assign wCap
      stepExprRelCheck gb
      solveSumWorkV2 gw
  | some ``ReductionDsl.Expr.ite =>
      let [gc, ga, gb, gwa, gwb] ← applyRule ``autoExprRel_ite_simple |
        throwError "auto_expr_v2 check: ite"
      stepExprRelSynth gc
      let tyWa ← gwa.withContext do instantiateMVars (← gwa.getType)
      let tyWb ← gwb.withContext do instantiateMVars (← gwb.getType)
      if let (some (wc, wa), some (_, wb)) :=
          (splitNatAddV2 tyWa.getAppArgs[2]!, splitNatAddV2 tyWb.getAppArgs[2]!) then
        if !wCap.isMVar && (← isNatZeroV2 wc) then
          if wa.isMVar then wa.mvarId!.assign wCap
          if wb.isMVar then wb.mvarId!.assign wCap
      stepExprRelCheck ga; stepExprRelCheck gb; solveBranchWorkV2 gwa gwb
  | some ``ReductionDsl.Expr.caseOpt =>
      let eArgs := e.getAppArgs
      let scrE := eArgs[eArgs.size - 3]!
      let optTy := mkApp2 (mkConst ``Ty.opt) args[0]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, scrW) ← synthExprScrV2 g args optTy scrE
      let rEnv := args[9]!
      let keepRel := !(isTrivRel rEnv && isTrivPost postRaw)
      match ← g.withContext (inspectPairFirstTagV2 scrU) with
      | some ``OptTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExprRel_caseOpt_bot #[scrMVar]
          g.assign pf
      | some ``OptTag.none =>
          let [ge, gn, gw] ← applyRule ``autoExprRel_caseOpt_none |
            throwError "auto_expr_v2 check: caseOpt.none"
          assignExactV2 ge scrMVar
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, wn) := splitNatAddV2 tyW.getAppArgs[2]! then
            if !wCap.isMVar && wn.isMVar && (← isNatZeroV2 scrW) then wn.mvarId!.assign wCap
          stepExprRelCheck gn; solveSumWorkV2 gw
      | some ``OptTag.some =>
          let [ge, gRs, gs, gw] ← applyRule ``autoExprRel_caseOpt_some |
            throwError "auto_expr_v2 check: caseOpt.some"
          assignExactV2 ge scrMVar
          if !keepRel then closeTrivRelImp gRs
          else closePathRelImp gRs (some (← mkOptSomePred gs 6 rEnv scrE))
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, ws) := splitNatAddV2 tyW.getAppArgs[2]! then
            if !wCap.isMVar && ws.isMVar && (← isNatZeroV2 scrW) then ws.mvarId!.assign wCap
          stepExprRelCheck gs; solveSumWorkV2 gw
      | _ =>
          let [ge, gRn, gRs, gn, gs, gwn, gws] ← applyRule ``autoExprRel_caseOpt_check |
            throwError "auto_expr_v2 check: caseOpt"
          assignExactV2 ge scrMVar
          if !keepRel then
            closeTrivRelImp gRn; closeTrivRelImp gRs
          else
            closePathRelImp gRn (some (← mkOptNonePred gn args[6]! rEnv scrE))
            closePathRelImp gRs (some (← mkOptSomePred gs 6 rEnv scrE))
          let tyWn ← gwn.withContext do instantiateMVars (← gwn.getType)
          let tyWs ← gws.withContext do instantiateMVars (← gws.getType)
          if let (some (_, wn), some (_, ws)) :=
              (splitNatAddV2 tyWn.getAppArgs[2]!, splitNatAddV2 tyWs.getAppArgs[2]!) then
            if !wCap.isMVar && (← isNatZeroV2 scrW) then
              if wn.isMVar then wn.mvarId!.assign wCap
              if ws.isMVar then ws.mvarId!.assign wCap
          stepExprRelCheck gn; stepExprRelCheck gs; solveBranchWorkV2 gwn gws
  | some ``ReductionDsl.Expr.caseSum =>
      let eArgs := e.getAppArgs
      let scrE := eArgs[eArgs.size - 3]!
      let sumTy := mkApp3 (mkConst ``Ty.sum) args[0]! eArgs[eArgs.size - 6]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, scrW) ← synthExprScrV2 g args sumTy scrE
      let rEnv := args[9]!
      let keepRel := !(isTrivRel rEnv && isTrivPost postRaw)
      match ← g.withContext (inspectPairFirstTagV2 scrU) with
      | some ``SumTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExprRel_caseSum_bot #[scrMVar]
          g.assign pf
      | some ``SumTag.inl =>
          let [ge, gRl, gl, gw] ← applyRule ``autoExprRel_caseSum_inl |
            throwError "auto_expr_v2 check: caseSum.inl"
          assignExactV2 ge scrMVar
          if !keepRel then closeTrivRelImp gRl
          else closePathRelImp gRl (some (← mkSumInlPred gl 6 rEnv scrE))
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, wl) := splitNatAddV2 tyW.getAppArgs[2]! then
            if !wCap.isMVar && wl.isMVar && (← isNatZeroV2 scrW) then wl.mvarId!.assign wCap
          stepExprRelCheck gl; solveSumWorkV2 gw
      | some ``SumTag.inr =>
          let [ge, gRr, gr, gw] ← applyRule ``autoExprRel_caseSum_inr |
            throwError "auto_expr_v2 check: caseSum.inr"
          assignExactV2 ge scrMVar
          if !keepRel then closeTrivRelImp gRr
          else closePathRelImp gRr (some (← mkSumInrPred gr 6 rEnv scrE))
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, wr) := splitNatAddV2 tyW.getAppArgs[2]! then
            if !wCap.isMVar && wr.isMVar && (← isNatZeroV2 scrW) then wr.mvarId!.assign wCap
          stepExprRelCheck gr; solveSumWorkV2 gw
      | _ =>
          let [ge, gRl, gRr, gl, gr, gwl, gwr] ← applyRule ``autoExprRel_caseSum_check |
            throwError "auto_expr_v2 check: caseSum"
          assignExactV2 ge scrMVar
          if !keepRel then
            closeTrivRelImp gRl; closeTrivRelImp gRr
          else
            closePathRelImp gRl (some (← mkSumInlPred gl 6 rEnv scrE))
            closePathRelImp gRr (some (← mkSumInrPred gr 6 rEnv scrE))
          let tyWl ← gwl.withContext do instantiateMVars (← gwl.getType)
          let tyWr ← gwr.withContext do instantiateMVars (← gwr.getType)
          if let (some (_, wl), some (_, wr)) :=
              (splitNatAddV2 tyWl.getAppArgs[2]!, splitNatAddV2 tyWr.getAppArgs[2]!) then
            if !wCap.isMVar && (← isNatZeroV2 scrW) then
              if wl.isMVar then wl.mvarId!.assign wCap
              if wr.isMVar then wr.mvarId!.assign wCap
          stepExprRelCheck gl; stepExprRelCheck gr; solveBranchWorkV2 gwl gwr
  | some ``ReductionDsl.Expr.pair =>
      let u ← g.withContext do unfoldToCtorStopV2 {} uRaw 8
      if u.isAppOf ``Prod.mk then
        let [ga, gb, gP, gw] ← applyRule ``autoExprRel_pair_check |
          throwError "auto_expr_v2 check: pair"
        stepExprRelCheck ga; stepExprRelCheck gb
        pushRelLeaf gP
        solveSumWorkV2 gw
      else
        let [ge, gLe, gP, gW] ← applyRule ``autoExprRel_weaken_out |
          throwError "auto_expr_v2 check: weaken"
        stepExprRelSynth ge; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | some ``ReductionDsl.Expr.none =>
      let u ← g.withContext do unfoldToCtorStopV2 {} uRaw 8
      if u.isAppOf ``Prod.mk && isTrivPost postRaw then
        if wCap.isMVar then wCap.mvarId!.assign (mkNatLit 0)
        let [gTag] ← applyRule ``autoExprRel_none_check | throwError "auto_expr_v2 check: none"
        pushLeaf gTag
      else
        let [ge, gLe, gP, gW] ← applyRule ``autoExprRel_weaken_out |
          throwError "auto_expr_v2 check: weaken"
        stepExprRelSynth ge; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | some ``ReductionDsl.Expr.some =>
      let u ← g.withContext do unfoldToCtorStopV2 {} uRaw 8
      if u.isAppOf ``Prod.mk && isTrivPost postRaw then
        let [ge, gTag] ← applyRule ``autoExprRel_some_check | throwError "auto_expr_v2 check: some"
        stepExprRelCheck ge; pushLeaf gTag
      else
        let [ge, gLe, gP, gW] ← applyRule ``autoExprRel_weaken_out |
          throwError "auto_expr_v2 check: weaken"
        stepExprRelSynth ge; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | some ``ReductionDsl.Expr.inl =>
      let u ← g.withContext do unfoldToCtorStopV2 {} uRaw 8
      if u.isAppOf ``Prod.mk && isTrivPost postRaw then
        let [ge, gTag] ← applyRule ``autoExprRel_inl_check | throwError "auto_expr_v2 check: inl"
        stepExprRelCheck ge; pushLeaf gTag
      else
        let [ge, gLe, gP, gW] ← applyRule ``autoExprRel_weaken_out |
          throwError "auto_expr_v2 check: weaken"
        stepExprRelSynth ge; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | some ``ReductionDsl.Expr.inr =>
      let u ← g.withContext do unfoldToCtorStopV2 {} uRaw 8
      if u.isAppOf ``Prod.mk && isTrivPost postRaw then
        let [ge, gTag] ← applyRule ``autoExprRel_inr_check | throwError "auto_expr_v2 check: inr"
        stepExprRelCheck ge; pushLeaf gTag
      else
        let [ge, gLe, gP, gW] ← applyRule ``autoExprRel_weaken_out |
          throwError "auto_expr_v2 check: weaken"
        stepExprRelSynth ge; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | _ =>
      let [ge, gLe, gP, gW] ← applyRule ``autoExprRel_weaken_out |
        throwError "auto_expr_v2 check: weaken"
      stepExprRelSynth ge; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW

end

/-! ## §5. Complete 13-`Comp` Relational Walker + Transparent `PipeBundle` Unwrapping -/

/-- Synthesize a scrutinee `AutoExprOKRel` subgoal from an `AutoOKRelAcc` goal. -/
meta def synthCompScrV2 (g : MVarId) (tyArgs : Array Expr) (scrTy scr : Expr) :
    WalkM (Expr × Expr) := do
  let sE := tyArgs[0]!
  let opWE ← g.withContext do mkProjection tyArgs[10]! `f
  let scrU ← g.withContext do
    mkFreshExprMVar (some (mkApp4 (mkConst ``AbsVal) sE tyArgs[6]! tyArgs[7]! scrTy))
  let envTy ← g.withContext do mkAppM ``Env #[tyArgs[11]!]
  let valTy ← g.withContext do mkAppM ``Ty.denote #[scrTy]
  let postTy := Expr.forallE `_ envTy (Expr.forallE `_ valTy (mkSort .zero) .default) .default
  let scrP ← g.withContext do mkFreshExprMVar (some postTy)
  let scrW ← g.withContext do mkFreshExprMVar (some (mkConst ``Nat))
  let scrGoalTy := mkAppN (mkConst ``AutoExprOKRel [])
    #[sE, tyArgs[1]!, tyArgs[5]!, tyArgs[6]!, tyArgs[7]!, opWE,
      tyArgs[11]!, scrTy, tyArgs[13]!, tyArgs[14]!, scr, scrU, scrP, scrW]
  let scrMVar ← g.withContext do mkFreshExprSyntheticOpaqueMVar scrGoalTy
  stepExprRelSynth scrMVar.mvarId!
  return (scrMVar, scrU)

/-- Recursively discharge `PipeBundle.EncRel` / `PipeBundle.fitQ` side goals across arbitrarily
composed `PipeBundle.comp` chains using `whnf` (`True`, `Eq`, `And`, `Exists`, `∀`). -/
meta partial def solvePipeSideGoal (g : MVarId) (fuel : Nat := 16) : MetaM Bool := do
  if ← g.isAssigned then return true
  if fuel == 0 then return false
  let ty ← g.withContext do whnf (← instantiateMVars (← g.getType))
  if ty.isForall then
    let (_, g1) ← g.intro1
    return ← solvePipeSideGoal g1 (fuel - 1)
  if ty.isAppOf ``True then
    g.assign (mkConst ``True.intro); return true
  if ty.isAppOf ``Eq then
    try g.refl; return true catch _ => return false
  if ty.isAppOf ``And then
    let [g1, g2] ← g.applyConst ``And.intro | return false
    let ok1 ← solvePipeSideGoal g1 (fuel - 1)
    let ok2 ← solvePipeSideGoal g2 (fuel - 1)
    return ok1 && ok2
  if ty.isAppOf ``Exists then
    let gs ← g.applyConst ``Exists.intro { newGoals := .nonDependentOnly }
    if let [gBody] := gs then
      return ← solvePipeSideGoal gBody (fuel - 1)
    return false
  return false

/-- Try transparent `PipeBundle.liftComp` unwrapping on `AutoOKRelAcc` (when `P.mapCtx = id` and
`P.mapTy = id`, automatically discharges `hPullEnv`/`hVal` via `autoOKRelAcc_of_idPipe`; otherwise
falls back to `PipeBundle.autoOKRelAcc_of_source` pushing `hPullEnv`/`hVal` to `relLeaves`). -/
meta def tryUnwrapPipeComp (g : MVarId) (c : Expr) : WalkM (Option MVarId) := do
  unless c.isAppOf ``PipeBundle.liftComp do return none
  let cArgs := c.getAppArgs
  -- `PipeBundle.liftComp` args: `[S₁, S₂, O₁, O₂, ι₁, T₁, I₁, ι₂, T₂, I₂, self, Γ, t, cSrc, hp]`
  unless cArgs.size ≥ 15 do return none
  let pipeE := cArgs[10]!
  let hpE := cArgs[14]!
  let saved ← saveState
  -- Fast path: identity-context / identity-type pipes (`reSampPipe`, `liftCUntabledPipe`,
  -- `dropSamplePtPipe`, `inlRPipe`, `mapQueryPipe`, `canonAuthPrimPipe`, `canonAuthSigDdhPipe`,
  -- and any `PipeBundle.comp` chain of them!)
  let idRes? : Option MVarId ← try
    let fn ← g.withContext do mkAppM ``autoOKRelAcc_of_idPipe #[pipeE]
    let gs ← g.apply fn { newGoals := .all }
    let mut gAuto? : Option MVarId := none
    for sg in gs do
      if ← sg.isAssigned then continue
      let sTy ← sg.withContext do instantiateMVars (← sg.getType)
      if sTy.cleanupAnnotations.isAppOf ``AutoOKRelAcc then
        gAuto? := some sg
      else
        let ok ← sg.withContext do solvePipeSideGoal sg
        if !ok then
          let sTyW ← sg.withContext do whnf sTy
          if sTyW.isAppOf ``Eq then throwError "non-id pipe"
          pushLeaf sg
    pure gAuto?
  catch _ => pure none
  match idRes? with
  | some gAuto => return some gAuto
  | none =>
      restoreState saved
      -- General path: `PipeBundle.autoOKRelAcc_of_source`
      try
        let fn ← g.withContext do
          mkAppOptM ``PipeBundle.autoOKRelAcc_of_source
            #[none, none, none, none, none, none, none, none, none, none, some pipeE,
              none, none, none, none, none, none, none, none, none, none, none, none,
              none, none, none, none, some hpE]
        let [gEnc, gPull, gVal, gAuto] ← g.apply fn { newGoals := .nonDependentOnly } |
          return none
        pushLeaf gEnc; pushRelLeaf gPull; pushRelLeaf gVal
        return some gAuto
      catch _ =>
        restoreState saved
        return none

/-- Complete 13-constructor relational computation walker (`AutoOKRelAcc w enc B A Q W ε R c U P used cap`)
with transparent `PipeBundle` unwrapping, general `bind`, loops, path refinement, memoization, and
relational invariant threading! -/
meta partial def stepCompRelAcc (g : MVarId) : WalkM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHeadV2 g then return
  let ctx ← read
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``AutoOKRelAcc && ty.getAppArgs.size == 20 do
    throwError "auto_comp_v2: expected `AutoOKRelAcc` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let pfx := args[:11].toArray
  let rEnv := args[14]!
  let cRaw := args[15]!
  let uRaw := args[16]!
  let postRaw := args[17]!
  let hasRel := !(isTrivRel rEnv && isTrivPost postRaw)
  let c ← match ← unfoldOrApplyHelperV2 g cRaw with
    | .inl gs =>
        for g' in gs do
          let ty' ← g'.withContext do instantiateMVars (← g'.getType)
          let tyC := ty'.cleanupAnnotations
          if tyC.isAppOf ``AutoOKRelAcc then stepCompRelAcc g'
          else if tyC.isAppOf ``AutoExprOKRel then stepExprRelCheck g'
          else pushLeaf g'
        return
    | .inr c => pure c
  -- Transparent `PipeBundle.liftComp` unwrapping!
  if let some gSrc ← tryUnwrapPipeComp g c then
    stepCompRelAcc gSrc
    return
  let applyRule (nm : Name) : MetaM (List MVarId) := applyRuleExplicit g nm pfx
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.ret =>
      let eRaw := c.getAppArgs.back!
      let e ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads eRaw
      if e.getAppFn.constName? == some ``ReductionDsl.Expr.pair &&
          uRaw.cleanupAnnotations.isAppOf ``Prod.mk then
        let [g1, g2, gP, gPair, gW] ← applyRule ``autoOKRelAcc_ret_pair_check |
          throwError "auto_comp_v2: ret pair"
        stepExprRelCheck g1; stepExprRelCheck g2
        pushRelLeaf gP; solveSumWorkV2 gPair; solveSumWorkV2 gW
      else
        let [ge, gLe, gP, gW] ← applyRule ``autoOKRelAcc_ret |
          throwError "auto_comp_v2: ret"
        stepExprRelSynth ge; pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | some ``ReductionDsl.Comp.query =>
      let (some gHook, some hQHook) := (ctx.G?, ctx.hQ?) |
        throwError "auto_comp_v2: missing interface hooks `(G, hQ)` for `.query`"
      let tagExpr := c.getAppArgs[c.getAppArgs.size - 2]!
      let fn ← g.withContext do
        pure (mkAppN (← mkConstWithFreshMVarLevels ``autoOKRelAcc_query_acc) (pfx ++ #[gHook, hQHook]))
      let [ge, gDom, gOut, gWork, gCap, gLe, gP, gW] ←
        g.withContext (g.apply fn { newGoals := .nonDependentOnly }) |
        throwError "auto_comp_v2: query"
      stepExprRelSynth ge
      let aExpr ← ge.withContext do
        let tyE ← instantiateMVars (← ge.getType)
        pure tyE.cleanupAnnotations.getAppArgs[11]!
      solveQueryHookMemo tagExpr aExpr gOut gWork
      if let some gDom' ← dsimpGoalWithV2 ctx.hooksTac? gDom then pushLeaf gDom'
      if let some gCap' ← dsimpGoalWithV2 ctx.hooksTac? gCap then pushLeaf gCap'
      pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | some ``ReductionDsl.Comp.sample =>
      let (some gHook, some hSHook) := (ctx.G?, ctx.hS?) |
        throwError "auto_comp_v2: missing interface hooks `(G, hS)` for `.sample`"
      let sExpr := c.getAppArgs[c.getAppArgs.size - 2]!
      let fn ← g.withContext do
        pure (mkAppN (← mkConstWithFreshMVarLevels ``autoOKRelAcc_sample_acc) (pfx ++ #[gHook, hSHook]))
      let [ge, gCond, gOut, gWork, gCap, gLe, gP, gW] ←
        g.withContext (g.apply fn { newGoals := .nonDependentOnly }) |
        throwError "auto_comp_v2: sample"
      stepExprRelSynth ge
      let aExpr ← ge.withContext do
        let tyE ← instantiateMVars (← ge.getType)
        pure tyE.cleanupAnnotations.getAppArgs[11]!
      solveSampHookMemo sExpr aExpr gOut gWork
      if let some gCond' ← dsimpGoalWithV2 ctx.hooksTac? gCond then pushLeaf gCond'
      if let some gCap' ← dsimpGoalWithV2 ctx.hooksTac? gCap then pushLeaf gCap'
      pushLeaf gLe; pushRelLeaf gP; solveSumWorkV2 gW
  | some ``ReductionDsl.Comp.bind =>
      let cArgs := c.getAppArgs
      let lhsRaw := cArgs[cArgs.size - 2]!
      let lhs ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads lhsRaw
      match lhs.getAppFn.constName? with
      | some ``ReductionDsl.Comp.ret =>
          let [ge, gRk, gUsed, gk] ← applyRule ``autoOKRelAcc_bind_ret_acc |
            throwError "auto_comp_v2: bind ret"
          stepExprRelSynth ge
          if !hasRel then
            closeTrivRelImp gRk
          else
            let envNextTy ← gk.withContext do
              let t' ← instantiateMVars (← gk.getType)
              mkAppM ``Env #[t'.cleanupAnnotations.getAppArgs[11]!]
            let eExpr := lhs.getAppArgs.back!
            let pred ← gk.withContext do
              withLocalDeclD `ρ' envNextTy fun ρ' => do
                let tl ← mkAppM ``envTl #[ρ']
                let rTl := mkApp rEnv tl
                let v0 ← mkAppM ``envHd #[ρ']
                let eEv ← mkAppM ``Expr.eval #[eExpr, tl]
                let eqE ← mkEq v0 eEv
                let conj ← mkAppM ``And #[rTl, eqE]
                mkLambdaFVars #[ρ'] conj
            closePathRelImp gRk (some pred)
          solveSumWorkV2 gUsed
          stepCompRelAcc gk
      | some ``ReductionDsl.Comp.query =>
          let (some gHook, some hQHook) := (ctx.G?, ctx.hQ?) |
            throwError "auto_comp_v2: missing interface hooks `(G, hQ)` for `.bind (.query ...)`"
          let tagExpr := lhs.getAppArgs[lhs.getAppArgs.size - 2]!
          let fn ← g.withContext do
            pure (mkAppN (← mkConstWithFreshMVarLevels ``autoOKRelAcc_bind_query_acc)
              (pfx ++ #[gHook, hQHook]))
          let [ge, gDom, gOut, gWork, gCap, gRk, gUsed, gCapLe, gk] ←
            g.withContext (g.apply fn { newGoals := .nonDependentOnly }) |
            throwError "auto_comp_v2: bind query"
          stepExprRelSynth ge
          let aExpr ← ge.withContext do
            let tyE ← instantiateMVars (← ge.getType)
            pure tyE.cleanupAnnotations.getAppArgs[11]!
          solveQueryHookMemo tagExpr aExpr gOut gWork
          if let some gDom' ← dsimpGoalWithV2 ctx.hooksTac? gDom then pushLeaf gDom'
          if let some gCap' ← dsimpGoalWithV2 ctx.hooksTac? gCap then pushLeaf gCap'
          if !hasRel then
            closeTrivRelImp gRk
          else
            let envNextTy ← gk.withContext do
              let t' ← instantiateMVars (← gk.getType)
              mkAppM ``Env #[t'.cleanupAnnotations.getAppArgs[11]!]
            let argE := lhs.getAppArgs.back!
            let pred ← gk.withContext do
              withLocalDeclD `ρ' envNextTy fun ρ' => do
                let tl ← mkAppM ``envTl #[ρ']
                let rTl := mkApp rEnv tl
                let v0 ← mkAppM ``envHd #[ρ']
                let eEv ← mkAppM ``Expr.eval #[argE, tl]
                let ansE := mkApp3 args[8]! tagExpr eEv v0
                let conj ← mkAppM ``And #[rTl, ansE]
                mkLambdaFVars #[ρ'] conj
            closePathRelImp gRk (some pred)
          solveSumWorkV2 gUsed
          pushLeaf gCapLe
          stepCompRelAcc gk
      | some ``ReductionDsl.Comp.sample =>
          let (some gHook, some hSHook) := (ctx.G?, ctx.hS?) |
            throwError "auto_comp_v2: missing interface hooks `(G, hS)` for `.bind (.sample ...)`"
          let sExpr := lhs.getAppArgs[lhs.getAppArgs.size - 2]!
          let fn ← g.withContext do
            pure (mkAppN (← mkConstWithFreshMVarLevels ``autoOKRelAcc_bind_sample_acc)
              (pfx ++ #[gHook, hSHook]))
          let [ge, gCond, gOut, gWork, gCap, gRk, gUsed, gCapLe, gk] ←
            g.withContext (g.apply fn { newGoals := .nonDependentOnly }) |
            throwError "auto_comp_v2: bind sample"
          stepExprRelSynth ge
          let aExpr ← ge.withContext do
            let tyE ← instantiateMVars (← ge.getType)
            pure tyE.cleanupAnnotations.getAppArgs[11]!
          solveSampHookMemo sExpr aExpr gOut gWork
          if let some gCond' ← dsimpGoalWithV2 ctx.hooksTac? gCond then pushLeaf gCond'
          if let some gCap' ← dsimpGoalWithV2 ctx.hooksTac? gCap then pushLeaf gCap'
          if !hasRel then
            closeTrivRelImp gRk
          else
            let envNextTy ← gk.withContext do
              let t' ← instantiateMVars (← gk.getType)
              mkAppM ``Env #[t'.cleanupAnnotations.getAppArgs[11]!]
            let pred ← gk.withContext do
              withLocalDeclD `ρ' envNextTy fun ρ' => do
                let tl ← mkAppM ``envTl #[ρ']
                mkLambdaFVars #[ρ'] (mkApp rEnv tl)
            closePathRelImp gRk (some pred)
          solveSumWorkV2 gUsed
          pushLeaf gCapLe
          stepCompRelAcc gk
      | _ =>
          -- **General `.bind c k`** via `autoOKRelAcc_bind_val` (zero `AbsVal.Caps` required!)
          let [hc, gRk, gUsed, gCapLe, gk] ← applyRule ``autoOKRelAcc_bind_val |
            throwError "auto_comp_v2: general bind"
          -- Convert `AutoOKRel` subgoal `hc` to `AutoOKRelAcc` with `used := 0` and synthesize `Ua, wc`!
          let [hcAcc] ← applyRuleExplicit hc ``autoOKRel_of_acc pfx |
            throwError "auto_comp_v2: general bind autoOKRel_of_acc"
          -- Set intermediate `Pc := PostTrue` if it's a metavariable so `hcAcc` stays crisp
          let tyHc ← hcAcc.withContext do instantiateMVars (← hcAcc.getType)
          let hcP := tyHc.cleanupAnnotations.getAppArgs[17]!
          if hcP.isMVar then
            let mTy ← hcAcc.withContext do whnf (← inferType hcP)
            if let .forallE n1 d1 b1 bi1 := mTy then
              if let .forallE n2 d2 _ bi2 := b1 then
                hcP.mvarId!.assign (Expr.lam n1 d1 (Expr.lam n2 d2 (mkConst ``True) bi2) bi1)
          stepCompRelAcc hcAcc
          if !hasRel then
            closeTrivRelImp gRk
          else
            let envNextTy ← gk.withContext do
              let t' ← instantiateMVars (← gk.getType)
              mkAppM ``Env #[t'.cleanupAnnotations.getAppArgs[11]!]
            let pred ← gk.withContext do
              withLocalDeclD `ρ' envNextTy fun ρ' => do
                let tl ← mkAppM ``envTl #[ρ']
                let rTl := mkApp rEnv tl
                let v0 ← mkAppM ``envHd #[ρ']
                let wEv ← mkAppM ``wireEval #[lhsRaw, tl]
                let gsE ← mkAppM ``gsupp #[args[4]!, args[8]!, wEv]
                let memE ← mkAppM ``Membership.mem #[gsE, v0]
                let conj ← mkAppM ``And #[rTl, memE]
                mkLambdaFVars #[ρ'] conj
            closePathRelImp gRk (some pred)
          solveSumWorkV2 gUsed
          pushLeaf gCapLe
          stepCompRelAcc gk
  | some ``ReductionDsl.Comp.ite =>
      let cArgs := c.getAppArgs
      let bRaw := cArgs[cArgs.size - 3]!
      let b ← g.withContext do unfoldToCtorStopV2 ctx.helpers.stopHeads bRaw
      let mut didRefine := false
      if b.getAppFn.constName? == some ``ReductionDsl.Expr.lt then
        let ltArgs := b.getAppArgs
        let lhs := ltArgs[ltArgs.size - 2]!
        let rhs ← g.withContext do unfoldToCtorStopV2 {} ltArgs[ltArgs.size - 1]!
        if rhs.getAppFn.constName? == some ``ReductionDsl.Expr.nat &&
            (← g.withContext (isPathVarExprV2 lhs)) then
          let saved ← Tactic.saveState
          let extracted? ← try
            let [gHex, gLhs, gFk, gRc, gRd, gUsed, gc, gd] ←
              applyRule ``autoOKRelAcc_ite_lt_nat_extract | pure none
            setGoals [gHex]
            evalTactic (← `(tactic| (try dsimp only [extractPathVar,
              Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.PathProj.compFst,
              Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.PathProj.compSnd]); try rfl))
            if (← gHex.isAssigned) && (← getMVars (mkMVar gHex)).isEmpty then
              pure (some (gLhs, gFk, gRc, gRd, gUsed, gc, gd))
            else pure none
          catch _ => pure none
          match extracted? with
          | none => saved.restore
          | some (gLhs, gFk, gRc, gRd, gUsed, gc, gd) =>
              stepExprRelSynth gLhs
              pushLeaf gFk
              if !hasRel then
                closeTrivRelImp gRc; closeTrivRelImp gRd
              else
                let mkLtBranchPred (gBr : MVarId) : MetaM Expr :=
                  gBr.withContext do
                    let tBr ← instantiateMVars (← gBr.getType)
                    forallTelescope tBr fun xs _ => do
                      let ρ := xs[0]!
                      let rρ := mkApp rEnv ρ
                      if xs.size ≥ 5 then
                        let condTy ← inferType xs[4]!
                        mkLambdaFVars #[ρ] (← mkAppM ``And #[rρ, condTy])
                      else
                        mkLambdaFVars #[ρ] rρ
                let pRc ← mkLtBranchPred gRc
                let pRd ← mkLtBranchPred gRd
                closePathRelImp gRc (some pRc)
                closePathRelImp gRd (some pRd)
              solveSumWorkV2 gUsed
              let gc' ← do
                setGoals [gc]
                evalTactic (← `(tactic|
                  (try dsimp only [
                    Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsEnv.refineNatLt]);
                  (try dsimp only [
                    Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsVal.refineNatLt])))
                getMainGoal
              stepCompRelAcc gc'
              stepCompRelAcc gd
              didRefine := true
      if !didRefine then
        let boolTy := mkApp (mkConst ``Ty.bool) args[0]!
        let (bMVar, btMVar) ← synthCompScrV2 g args boolTy bRaw
        match ← g.withContext (inspectBoolTagV2 btMVar) with
        | some ``BoolAbs.bot =>
            let pf ← g.withContext do mkAppM ``autoOKRelAcc_ite_bot #[bMVar]
            g.assign pf
        | some ``BoolAbs.tt =>
            let [gb, gRc, gUsed, gc] ← applyRule ``autoOKRelAcc_ite_tt_acc |
              throwError "auto_comp_v2: ite.tt"
            assignExactV2 gb bMVar
            if !hasRel then closeTrivRelImp gRc
            else
              let envTy ← gc.withContext do mkAppM ``Env #[args[11]!]
              let pred ← gc.withContext do
                withLocalDeclD `ρ envTy fun ρ => do
                  let bEv ← mkAppM ``Expr.eval #[bRaw, ρ]
                  let eqT ← mkEq bEv (mkConst ``Bool.true)
                  mkLambdaFVars #[ρ] (← mkAppM ``And #[mkApp rEnv ρ, eqT])
              closePathRelImp gRc (some pred)
            solveSumWorkV2 gUsed; stepCompRelAcc gc
        | some ``BoolAbs.ff =>
            let [gb, gRd, gUsed, gd] ← applyRule ``autoOKRelAcc_ite_ff_acc |
              throwError "auto_comp_v2: ite.ff"
            assignExactV2 gb bMVar
            if !hasRel then closeTrivRelImp gRd
            else
              let envTy ← gd.withContext do mkAppM ``Env #[args[11]!]
              let pred ← gd.withContext do
                withLocalDeclD `ρ envTy fun ρ => do
                  let bEv ← mkAppM ``Expr.eval #[bRaw, ρ]
                  let eqF ← mkEq bEv (mkConst ``Bool.false)
                  mkLambdaFVars #[ρ] (← mkAppM ``And #[mkApp rEnv ρ, eqF])
              closePathRelImp gRd (some pred)
            solveSumWorkV2 gUsed; stepCompRelAcc gd
        | _ =>
            let [gb, gRc, gRd, gUsed, gc, gd] ← applyRule ``autoOKRelAcc_ite_acc |
              throwError "auto_comp_v2: ite"
            assignExactV2 gb bMVar
            if !hasRel then
              closeTrivRelImp gRc; closeTrivRelImp gRd
            else
              let envTy ← gc.withContext do mkAppM ``Env #[args[11]!]
              let predT ← gc.withContext do
                withLocalDeclD `ρ envTy fun ρ => do
                  let bEv ← mkAppM ``Expr.eval #[bRaw, ρ]
                  let eqT ← mkEq bEv (mkConst ``Bool.true)
                  mkLambdaFVars #[ρ] (← mkAppM ``And #[mkApp rEnv ρ, eqT])
              let predF ← gd.withContext do
                withLocalDeclD `ρ envTy fun ρ => do
                  let bEv ← mkAppM ``Expr.eval #[bRaw, ρ]
                  let eqF ← mkEq bEv (mkConst ``Bool.false)
                  mkLambdaFVars #[ρ] (← mkAppM ``And #[mkApp rEnv ρ, eqF])
              closePathRelImp gRc (some predT)
              closePathRelImp gRd (some predF)
            solveSumWorkV2 gUsed; stepCompRelAcc gc; stepCompRelAcc gd
  | some ``ReductionDsl.Comp.caseOpt =>
      let cArgs := c.getAppArgs
      let scrE := cArgs[cArgs.size - 3]!
      let optTy := mkApp2 (mkConst ``Ty.opt) args[0]! cArgs[cArgs.size - 5]!
      let (scrMVar, scrU) ← synthCompScrV2 g args optTy scrE
      match ← g.withContext (inspectPairFirstTagV2 scrU) with
      | some ``OptTag.bot =>
          let pf ← g.withContext do mkAppM ``autoOKRelAcc_caseOpt_bot #[scrMVar]
          g.assign pf
      | some ``OptTag.none =>
          let [ge, gRn, gUsed, gn] ← applyRule ``autoOKRelAcc_caseOpt_none_acc |
            throwError "auto_comp_v2: caseOpt.none"
          assignExactV2 ge scrMVar
          if !hasRel then closeTrivRelImp gRn
          else closePathRelImp gRn (some (← mkOptNonePred gn args[11]! rEnv scrE))
          solveSumWorkV2 gUsed; stepCompRelAcc gn
      | some ``OptTag.some =>
          let [ge, gRs, gUsed, gs] ← applyRule ``autoOKRelAcc_caseOpt_some_acc |
            throwError "auto_comp_v2: caseOpt.some"
          assignExactV2 ge scrMVar
          if !hasRel then closeTrivRelImp gRs
          else closePathRelImp gRs (some (← mkOptSomePred gs 11 rEnv scrE))
          solveSumWorkV2 gUsed; stepCompRelAcc gs
      | _ =>
          let [ge, gRn, gRs, gUsed, gn, gs] ← applyRule ``autoOKRelAcc_caseOpt_acc |
            throwError "auto_comp_v2: caseOpt"
          assignExactV2 ge scrMVar
          if !hasRel then
            closeTrivRelImp gRn; closeTrivRelImp gRs
          else
            closePathRelImp gRn (some (← mkOptNonePred gn args[11]! rEnv scrE))
            closePathRelImp gRs (some (← mkOptSomePred gs 11 rEnv scrE))
          solveSumWorkV2 gUsed; stepCompRelAcc gn; stepCompRelAcc gs
  | some ``ReductionDsl.Comp.caseSum =>
      let cArgs := c.getAppArgs
      let scrE := cArgs[cArgs.size - 3]!
      let sumTy := mkApp3 (mkConst ``Ty.sum) args[0]! cArgs[cArgs.size - 6]! cArgs[cArgs.size - 5]!
      let (scrMVar, scrU) ← synthCompScrV2 g args sumTy scrE
      match ← g.withContext (inspectPairFirstTagV2 scrU) with
      | some ``SumTag.bot =>
          let pf ← g.withContext do mkAppM ``autoOKRelAcc_caseSum_bot #[scrMVar]
          g.assign pf
      | some ``SumTag.inl =>
          let [ge, gRl, gUsed, gl] ← applyRule ``autoOKRelAcc_caseSum_inl_acc |
            throwError "auto_comp_v2: caseSum.inl"
          assignExactV2 ge scrMVar
          if !hasRel then closeTrivRelImp gRl
          else closePathRelImp gRl (some (← mkSumInlPred gl 11 rEnv scrE))
          solveSumWorkV2 gUsed; stepCompRelAcc gl
      | some ``SumTag.inr =>
          let [ge, gRr, gUsed, gr] ← applyRule ``autoOKRelAcc_caseSum_inr_acc |
            throwError "auto_comp_v2: caseSum.inr"
          assignExactV2 ge scrMVar
          if !hasRel then closeTrivRelImp gRr
          else closePathRelImp gRr (some (← mkSumInrPred gr 11 rEnv scrE))
          solveSumWorkV2 gUsed; stepCompRelAcc gr
      | _ =>
          let [ge, gRl, gRr, gUsed, gl, gr] ← applyRule ``autoOKRelAcc_caseSum_acc |
            throwError "auto_comp_v2: caseSum"
          assignExactV2 ge scrMVar
          if !hasRel then
            closeTrivRelImp gRl; closeTrivRelImp gRr
          else
            closePathRelImp gRl (some (← mkSumInlPred gl 11 rEnv scrE))
            closePathRelImp gRr (some (← mkSumInrPred gr 11 rEnv scrE))
          solveSumWorkV2 gUsed; stepCompRelAcc gl; stepCompRelAcc gr
  | some ``ReductionDsl.Comp.iter =>
      let [gN, ge, gInit, gRInit, gBody, gOut, gPOut, gW] ←
        applyRule ``autoOKRelAcc_iter_const_acc | throwError "auto_comp_v2: iter"
      pushLeaf gN
      stepExprRelSynth ge
      -- Assign `Inv := U` (if `U` concrete) or `Inv := ae` (if `U` mvar)
      let tyOut ← gOut.withContext do instantiateMVars (← gOut.getType)
      let outArgs := tyOut.cleanupAnnotations.getAppArgs
      if outArgs.size ≥ 2 && outArgs[outArgs.size - 2]!.isMVar then
        if !uRaw.isMVar then
          outArgs[outArgs.size - 2]!.mvarId!.assign uRaw
        else
          let tyInit ← gInit.withContext do instantiateMVars (← gInit.getType)
          let iArgs := tyInit.cleanupAnnotations.getAppArgs
          outArgs[outArgs.size - 2]!.mvarId!.assign iArgs[iArgs.size - 2]!
      -- Assign `RInv := postRaw` (directly using the target postcondition as the loop invariant!)
      let tyRInit ← gRInit.withContext do instantiateMVars (← gRInit.getType)
      let rInvFn := (peelBindersNoUnfold tyRInit).getAppFn
      if rInvFn.isMVar then rInvFn.mvarId!.assign postRaw
      pushLeaf gInit; pushRelLeaf gRInit
      let [gBodyAcc] ← applyRuleExplicit gBody ``autoOKRel_of_acc pfx |
        throwError "auto_comp_v2: iter body autoOKRel_of_acc"
      stepCompRelAcc gBodyAcc
      pushLeaf gOut; pushRelLeaf gPOut; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.findM =>
      let [gK, gl, gp, gOut, gP, gW] ← applyRule ``autoOKRelAcc_findM_acc |
        throwError "auto_comp_v2: findM"
      pushLeaf gK; stepExprRelSynth gl
      let [gpAcc] ← applyRuleExplicit gp ``autoOKRel_of_acc pfx |
        throwError "auto_comp_v2: findM pred"
      let tyP ← gpAcc.withContext do instantiateMVars (← gpAcc.getType)
      if tyP.cleanupAnnotations.getAppArgs[17]!.isMVar then
        let mTy ← gpAcc.withContext do whnf (← inferType tyP.cleanupAnnotations.getAppArgs[17]!)
        if let .forallE n1 d1 (.forallE n2 d2 _ bi2) bi1 := mTy then
          tyP.cleanupAnnotations.getAppArgs[17]!.mvarId!.assign
            (Expr.lam n1 d1 (Expr.lam n2 d2 (mkConst ``True) bi2) bi1)
      stepCompRelAcc gpAcc
      pushLeaf gOut; pushRelLeaf gP; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.anyM =>
      let [gK, gl, gp, gOut, gP, gW] ← applyRule ``autoOKRelAcc_anyM_acc |
        throwError "auto_comp_v2: anyM"
      pushLeaf gK; stepExprRelSynth gl
      let [gpAcc] ← applyRuleExplicit gp ``autoOKRel_of_acc pfx |
        throwError "auto_comp_v2: anyM pred"
      let tyP ← gpAcc.withContext do instantiateMVars (← gpAcc.getType)
      if tyP.cleanupAnnotations.getAppArgs[17]!.isMVar then
        let mTy ← gpAcc.withContext do whnf (← inferType tyP.cleanupAnnotations.getAppArgs[17]!)
        if let .forallE n1 d1 (.forallE n2 d2 _ bi2) bi1 := mTy then
          tyP.cleanupAnnotations.getAppArgs[17]!.mvarId!.assign
            (Expr.lam n1 d1 (Expr.lam n2 d2 (mkConst ``True) bi2) bi1)
      stepCompRelAcc gpAcc
      pushLeaf gOut; pushRelLeaf gP; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.mapM =>
      let [gK, gl, gf, gOut, gP, gW] ← applyRule ``autoOKRelAcc_mapM_acc |
        throwError "auto_comp_v2: mapM"
      pushLeaf gK; stepExprRelSynth gl
      let [gfAcc] ← applyRuleExplicit gf ``autoOKRel_of_acc pfx |
        throwError "auto_comp_v2: mapM body"
      let tyF ← gfAcc.withContext do instantiateMVars (← gfAcc.getType)
      if tyF.cleanupAnnotations.getAppArgs[17]!.isMVar then
        let mTy ← gfAcc.withContext do whnf (← inferType tyF.cleanupAnnotations.getAppArgs[17]!)
        if let .forallE n1 d1 (.forallE n2 d2 _ bi2) bi1 := mTy then
          tyF.cleanupAnnotations.getAppArgs[17]!.mvarId!.assign
            (Expr.lam n1 d1 (Expr.lam n2 d2 (mkConst ``True) bi2) bi1)
      stepCompRelAcc gfAcc
      pushLeaf gOut; pushRelLeaf gP; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.consumeFirstM =>
      let [gK, gl, gp, gmk, gLeMk, gOut, gP, gW] ←
        applyRule ``autoOKRelAcc_consumeFirstM_acc | throwError "auto_comp_v2: consumeFirstM"
      pushLeaf gK; stepExprRelSynth gl
      let [gpAcc] ← applyRuleExplicit gp ``autoOKRel_of_acc pfx |
        throwError "auto_comp_v2: consumeFirstM pred"
      let tyP ← gpAcc.withContext do instantiateMVars (← gpAcc.getType)
      if tyP.cleanupAnnotations.getAppArgs[17]!.isMVar then
        let mTy ← gpAcc.withContext do whnf (← inferType tyP.cleanupAnnotations.getAppArgs[17]!)
        if let .forallE n1 d1 (.forallE n2 d2 _ bi2) bi1 := mTy then
          tyP.cleanupAnnotations.getAppArgs[17]!.mvarId!.assign
            (Expr.lam n1 d1 (Expr.lam n2 d2 (mkConst ``True) bi2) bi1)
      stepCompRelAcc gpAcc
      stepExprRelSynth gmk
      pushLeaf gLeMk; pushLeaf gOut; pushRelLeaf gP; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.foldM =>
      let [gK, gl, gz, gzLe, gRz, gf, gOut, gPOut, gW] ←
        applyRule ``autoOKRelAcc_foldM_const_acc | throwError "auto_comp_v2: foldM"
      pushLeaf gK; stepExprRelSynth gl; stepExprRelSynth gz
      let tyOut ← gOut.withContext do instantiateMVars (← gOut.getType)
      let outArgs := tyOut.cleanupAnnotations.getAppArgs
      if outArgs.size ≥ 2 && outArgs[outArgs.size - 2]!.isMVar then
        if !uRaw.isMVar then
          outArgs[outArgs.size - 2]!.mvarId!.assign uRaw
        else
          let tyZ ← gzLe.withContext do instantiateMVars (← gzLe.getType)
          let zArgs := tyZ.cleanupAnnotations.getAppArgs
          outArgs[outArgs.size - 2]!.mvarId!.assign zArgs[zArgs.size - 2]!
      let tyRz ← gRz.withContext do instantiateMVars (← gRz.getType)
      let rInvFn := (peelBindersNoUnfold tyRz).getAppFn
      if rInvFn.isMVar then rInvFn.mvarId!.assign postRaw
      pushLeaf gzLe; pushRelLeaf gRz
      let [gfAcc] ← applyRuleExplicit gf ``autoOKRel_of_acc pfx |
        throwError "auto_comp_v2: foldM body"
      stepCompRelAcc gfAcc
      pushLeaf gOut; pushRelLeaf gPOut; solveSum3WorkV2 gW
  | some ``ReductionDsl.Comp.renameM =>
      let [gXi, gR, gP, gc] ← applyRule ``autoOKRelAcc_renameM |
        throwError "auto_comp_v2: renameM"
      pushLeaf gXi; pushRelLeaf gR; pushRelLeaf gP; stepCompRelAcc gc
  | _ =>
      throwError "auto_comp_v2: unsupported Comp head `{c.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-! ## §6. Transparent `PipeBundle`-Unwrapping Static Metric Tactic (`auto_static_v2`) -/

/-- Unwrap any `PipeBundle.liftComp` layers on static metric goals (`astCompM`, `compNodes`,
`compOpW`, `compLitW`, `compLen`, `cDepth`, `Comp.queries`, `advQuerySitesAux`, `advHaltSitesAux`)
and discharge via `AstTactic.runAutoAst` or `solveArithV2`. -/
meta partial def runAutoStaticV2 (hOpt : Option Expr) : TacticM Unit := do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOfArity ``LE.le 4 do
    runAutoAst hOpt; return
  let lhs := ty.getAppArgs[2]!.cleanupAnnotations
  -- 1. `astCompM sp (P.liftComp c hp) ≤ B`
  if lhs.isAppOf ``astCompM && lhs.getAppArgs.size ≥ 9 then
    let cArg := lhs.getAppArgs.back!.cleanupAnnotations
    if cArg.isAppOf ``PipeBundle.liftComp then
      let [g'] ← g.applyConst ``astCompM_pipe_le_of_source { newGoals := .nonDependentOnly } |
        throwError "auto_static_v2: astCompM_pipe_le_of_source"
      setGoals [g']
      runAutoStaticV2 hOpt; return
    runAutoAst hOpt; return
  -- 2. `astExprM` / `astExprQF` / `astCompQF`
  if lhs.isAppOf ``astExprM then
    runAutoAst hOpt; return
  -- 3. `compNodes c ≤ B`
  if lhs.isAppOf ``compNodes then
    let cArg := lhs.getAppArgs.back!.cleanupAnnotations
    if cArg.isAppOf ``PipeBundle.liftComp then
      let [g'] ← g.applyConst ``compNodes_pipe_le_of_source { newGoals := .nonDependentOnly } |
        throwError "auto_static_v2: compNodes_pipe_le_of_source"
      setGoals [g']
      runAutoStaticV2 hOpt; return
    let [g'] ← g.applyConst ``compNodes_le_of_astCompM { newGoals := .nonDependentOnly } |
      throwError "auto_static_v2: compNodes_le_of_astCompM"
    setGoals [g']
    runAutoAst hOpt; return
  -- 4. `compOpW opW c ≤ B`
  if lhs.isAppOf ``compOpW then
    let cArg := lhs.getAppArgs.back!.cleanupAnnotations
    if cArg.isAppOf ``PipeBundle.liftComp then
      let [g'] ← g.applyConst ``compOpW_pipe_le_of_source { newGoals := .nonDependentOnly } |
        throwError "auto_static_v2: compOpW_pipe_le_of_source"
      setGoals [g']
      runAutoStaticV2 hOpt; return
    let [g'] ← g.applyConst ``compOpW_le_of_astCompM { newGoals := .nonDependentOnly } |
      throwError "auto_static_v2: compOpW_le_of_astCompM"
    setGoals [g']
    runAutoAst hOpt; return
  -- 5. `compLitW c ≤ B`
  if lhs.isAppOf ``compLitW then
    let cArg := lhs.getAppArgs.back!.cleanupAnnotations
    if cArg.isAppOf ``PipeBundle.liftComp then
      let [g'] ← g.applyConst ``compLitW_pipe_le_of_source { newGoals := .nonDependentOnly } |
        throwError "auto_static_v2: compLitW_pipe_le_of_source"
      setGoals [g']
      runAutoStaticV2 hOpt; return
    let [g'] ← g.applyConst ``compLitW_le_of_astCompM { newGoals := .nonDependentOnly } |
      throwError "auto_static_v2: compLitW_le_of_astCompM"
    setGoals [g']
    runAutoAst hOpt; return
  -- 6. `compLen E EC (P.liftComp c hp) ≤ B` (using optional `[hDom]` hypothesis)
  if lhs.isAppOf ``compLen then
    let cArg := lhs.getAppArgs.back!.cleanupAnnotations
    if let some hDom := hOpt then
      if cArg.isAppOf ``PipeBundle.liftComp then
        let [gDom, g'] ← g.applyConst ``compLen_pipe_le_of_source { newGoals := .nonDependentOnly } |
          throwError "auto_static_v2: compLen_pipe_le_of_source"
        assignExactV2 gDom hDom
        setGoals [g']
        runAutoStaticV2 none; return
      else
        let [g1, g2] ← g.applyConst ``Nat.le_trans { newGoals := .nonDependentOnly } |
          throwError "auto_static_v2: compLen Nat.le_trans"
        let [gDom] ← g1.applyConst ``LoweringPipe.compLen_le_astCompM { newGoals := .nonDependentOnly } |
          throwError "auto_static_v2: compLen_le_astCompM"
        assignExactV2 gDom hDom
        setGoals [g2]
        runAutoAst none; return
  -- 7. `cDepth (P.liftComp c hp) ≤ B` or plain `cDepth c ≤ B`
  if lhs.isAppOf ``cDepth then
    let cArg := lhs.getAppArgs.back!.cleanupAnnotations
    let gWork ←
      if cArg.isAppOf ``PipeBundle.liftComp then
        let [g'] ← g.applyConst ``cDepth_pipe_le_of_source { newGoals := .nonDependentOnly } |
          throwError "auto_static_v2: cDepth_pipe_le_of_source"
        pure g'
      else
        pure g
    let tyW ← gWork.withContext do instantiateMVars (← gWork.getType)
    let argsW := tyW.cleanupAnnotations.getAppArgs
    let gRed ← if tyW.cleanupAnnotations.isAppOfArity ``LE.le 4 then do
      let lhsRed ← gWork.withContext do whnf argsW[2]!
      let rhsRed ← gWork.withContext do whnf argsW[3]!
      gWork.change (mkAppN tyW.cleanupAnnotations.getAppFn #[argsW[0]!, argsW[1]!, lhsRed, rhsRed])
    else pure gWork
    if ← solveArithV2 gRed then setGoals []; return
    throwError "auto_static_v2: could not close `cDepth` bound:{indentD (MessageData.ofGoal gRed)}"
  -- 8. `Comp.queries wt ws (P.liftComp c hp) ≤ B` or plain `Comp.queries`
  if lhs.isAppOf ``Comp.queries then
    let cArg := lhs.getAppArgs[lhs.getAppArgs.size - 3]!.cleanupAnnotations
    if cArg.isAppOf ``PipeBundle.liftComp then
      let [g'] ← g.applyConst ``queries_pipe_le_of_source { newGoals := .nonDependentOnly } |
        throwError "auto_static_v2: queries_pipe_le_of_source"
      setGoals [g']
      runAutoStaticV2 hOpt; return
    let tyW ← g.withContext do instantiateMVars (← g.getType)
    let argsW := tyW.cleanupAnnotations.getAppArgs
    let gRed ← if tyW.cleanupAnnotations.isAppOfArity ``LE.le 4 then do
      let lhsRed ← g.withContext do whnf argsW[2]!
      let rhsRed ← g.withContext do whnf argsW[3]!
      g.change (mkAppN tyW.cleanupAnnotations.getAppFn #[argsW[0]!, argsW[1]!, lhsRed, rhsRed])
    else pure g
    if ← solveArithV2 gRed then setGoals []; return
    throwError "auto_static_v2: could not close `Comp.queries` bound:{indentD (MessageData.ofGoal gRed)}"
  -- 9. `(advQuerySitesAux 0 (compilePhase ...)).length ≤ B` & `(advHaltSitesAux ...).length ≤ B`
  if lhs.isAppOf ``List.length && lhs.getAppArgs.size ≥ 2 then
    let inner := lhs.getAppArgs[1]!.cleanupAnnotations
    if let some hSB := hOpt then
      if inner.isAppOf ``advQuerySitesAux then
        let saved ← Tactic.saveState
        try
          let [gSB, g'] ← g.applyConst ``phase_qSites_pipe_le_of_source { newGoals := .nonDependentOnly } |
            throwError "qSites"
          assignExactV2 gSB hSB
          setGoals [g']
          runAutoAst none; return
        catch _ => saved.restore
      if inner.isAppOf ``advHaltSitesAux then
        let saved ← Tactic.saveState
        try
          let [gSB, g'] ← g.applyConst ``phase_hSites_pipe_le_of_source { newGoals := .nonDependentOnly } |
            throwError "hSites"
          assignExactV2 gSB hSB
          setGoals [g']
          runAutoAst none; return
        catch _ => saved.restore
  -- Default fallback: delegate to `AstTactic.runAutoAst` or `solveArithV2`
  let saved ← Tactic.saveState
  try
    runAutoAst hOpt
  catch _ =>
    saved.restore
    if ← solveArithV2 g then setGoals []; return
    throwError "auto_static_v2: could not discharge static bound:{indentD (MessageData.ofGoal g)}"

/-! ## §7. User-Facing Tactic Commands (`auto_expr_v2`, `auto_comp_v2`, `auto_static_v2`) -/

declare_syntax_cat autoV2HooksArg
syntax "hooks:=" tacticSeq : autoV2HooksArg
declare_syntax_cat autoV2JoinArg
syntax "join:=" tacticSeq : autoV2JoinArg
declare_syntax_cat autoV2BaseArg
syntax "base:=" tacticSeq : autoV2BaseArg
declare_syntax_cat autoV2LemmasArg
syntax "lemmas:=[" term,* "]" : autoV2LemmasArg
declare_syntax_cat autoV2LeafArg
syntax "leaf:=" tacticSeq : autoV2LeafArg
declare_syntax_cat autoV2RelArg
syntax "rel:=" tacticSeq : autoV2RelArg
declare_syntax_cat autoV2ResidualArg
syntax "+residual" : autoV2ResidualArg

/-- Drain standard and relational leaf queues, returning clean residual subgoals if `residual`
is enabled. -/
meta def finishWalker (ctx : WalkerCtx) (st : WalkerState) (gRoot : MVarId) : TacticM Unit := do
  let mut remGoals : Array MVarId := #[]
  for leaf in st.leaves do
    let rs ← solveAbsLeafV2 ctx leaf
    remGoals := remGoals ++ rs
  for rLeaf in st.relLeaves do
    let rs ← solveRelLeafV2 ctx rLeaf
    remGoals := remGoals ++ rs
  if ctx.residual then
    setGoals remGoals.toList
  else
    unless remGoals.isEmpty do
      throwError "auto_v2: {remGoals.size} unsolved goal(s); first:{indentD (MessageData.ofGoal remGoals[0]!)}"
    let leftover ← getMVars (mkMVar gRoot)
    if !leftover.isEmpty then
      throwError "auto_v2: {leftover.size} unassigned metavariable(s); first:{indentD (MessageData.ofGoal leftover[0]!)}"
    setGoals []

/-- If `e` is an unassigned metavariable of type `Env Γ → t.denote → Prop`, instantiate it to
`fun _ _ => True` (used when lifting legacy `AutoExprOK`/`AutoOK`/`AutoOKAcc` goals). -/
meta def assignTrivPostMVar (g : MVarId) (e : Expr) : MetaM Unit := do
  let e ← instantiateMVars e
  if e.isMVar then
    let mTy ← g.withContext do whnf (← inferType e)
    if let .forallE n1 d1 b1 bi1 := mTy then
      let b1W ← g.withContext do whnf b1
      if let .forallE n2 d2 _ bi2 := b1W then
        e.mvarId!.assign (Expr.lam n1 d1 (Expr.lam n2 d2 (mkConst ``True) bi2) bi1)

/-- Unified 32+-`Expr` relational proof-producing walker for `AutoExprOKRel` and legacy `AutoExprOK`. -/
elab (name := autoExprV2Tac)
    "auto_expr_v2 " H:term:max hH:term:max
    hArg:optional(autoV2HooksArg) jArg:optional(autoV2JoinArg)
    bArg:optional(autoV2BaseArg) lArg:optional(autoV2LemmasArg)
    leafArg:optional(autoV2LeafArg) relArg:optional(autoV2RelArg)
    resArg:optional(autoV2ResidualArg) : tactic => do
  let g0 ← getMainGoal
  let ty0 ← g0.withContext do instantiateMVars (← g0.getType)
  let gWork ←
    if ty0.cleanupAnnotations.isAppOf ``AutoExprOK then
      let [gR] ← g0.applyConst ``autoExprOK_of_rel { newGoals := .nonDependentOnly } |
        throwError "auto_expr_v2: failed to lift `AutoExprOK` to `AutoExprOKRel`"
      let tyR ← gR.withContext do instantiateMVars (← gR.getType)
      if tyR.cleanupAnnotations.isAppOf ``AutoExprOKRel && tyR.cleanupAnnotations.getAppArgs.size == 14 then
        assignTrivPostMVar gR tyR.cleanupAnnotations.getAppArgs[12]!
      pure gR
    else
      pure g0
  let (hExpr, hHExpr, isRelOp) ← gWork.withContext do
    let hE ← elabTerm H none
    let hHE ← elabTerm hH none
    let hTy ← instantiateMVars (← inferType hE)
    pure (hE, hHE, hTy.cleanupAnnotations.isAppOf ``RelOpHooks)
  let lemTerms : Array Term := match lArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let helpers ← buildHelperTableV2 gWork lemTerms
  let ctx : WalkerCtx :=
    { H := hExpr
      hH := hHExpr
      isRelOp := isRelOp
      hooksTac? := hArg.map (fun s => s.raw.getArg 1)
      joinTac? := jArg.map (fun s => s.raw.getArg 1)
      baseTac? := bArg.map (fun s => s.raw.getArg 1)
      leafTac? := leafArg.map (fun s => s.raw.getArg 1)
      relTac? := relArg.map (fun s => s.raw.getArg 1)
      residual := resArg.isSome
      helpers := helpers }
  let (_, st) ← (stepExprRelCheck gWork |>.run ctx).run {}
  finishWalker ctx st g0

/-- Unified 13-`Comp` relational, `PipeBundle`-unwrapping proof-producing walker for `AutoOKRel`,
`AutoOKRelAcc`, and legacy `AutoOK` / `AutoOKAcc`. -/
elab (name := autoCompV2Tac)
    "auto_comp_v2 " H:term:max G:term:max hH:term:max hS:term:max hQ:term:max
    hArg:optional(autoV2HooksArg) jArg:optional(autoV2JoinArg)
    bArg:optional(autoV2BaseArg) lArg:optional(autoV2LemmasArg)
    leafArg:optional(autoV2LeafArg) relArg:optional(autoV2RelArg)
    resArg:optional(autoV2ResidualArg) : tactic => do
  let g0 ← getMainGoal
  let g0 ← do
    let tyRaw ← g0.withContext do instantiateMVars (← g0.getType)
    if tyRaw.cleanupAnnotations.isLet then
      let tyZ ← g0.withContext do zetaReduce tyRaw
      g0.change tyZ
    else pure g0
  let ty0 ← g0.withContext do instantiateMVars (← g0.getType)
  let tyC := ty0.cleanupAnnotations
  let gAcc ←
    if tyC.isAppOf ``AutoOKRelAcc then
      pure g0
    else if tyC.isAppOf ``AutoOKRel then
      let [gA] ← g0.applyConst ``autoOKRel_of_acc { newGoals := .nonDependentOnly } |
        throwError "auto_comp_v2: failed to lift `AutoOKRel` to `AutoOKRelAcc`"
      pure gA
    else if tyC.isAppOf ``AutoOKAcc then
      let [gA] ← g0.applyConst ``autoOKAcc_of_rel { newGoals := .nonDependentOnly } |
        throwError "auto_comp_v2: failed to lift `AutoOKAcc` to `AutoOKRelAcc`"
      let tyA ← gA.withContext do instantiateMVars (← gA.getType)
      if tyA.cleanupAnnotations.isAppOf ``AutoOKRelAcc && tyA.cleanupAnnotations.getAppArgs.size == 20 then
        assignTrivPostMVar gA tyA.cleanupAnnotations.getAppArgs[17]!
      pure gA
    else if tyC.isAppOf ``AutoOK then
      let [gR] ← g0.applyConst ``autoOK_of_rel { newGoals := .nonDependentOnly } |
        throwError "auto_comp_v2: failed to lift `AutoOK` to `AutoOKRel`"
      let [gA] ← gR.applyConst ``autoOKRel_of_acc { newGoals := .nonDependentOnly } |
        throwError "auto_comp_v2: failed to lift `AutoOKRel` to `AutoOKRelAcc`"
      let tyA ← gA.withContext do instantiateMVars (← gA.getType)
      if tyA.cleanupAnnotations.isAppOf ``AutoOKRelAcc && tyA.cleanupAnnotations.getAppArgs.size == 20 then
        assignTrivPostMVar gA tyA.cleanupAnnotations.getAppArgs[17]!
      pure gA
    else
      throwError "auto_comp_v2: expected `AutoOKRel`/`AutoOKRelAcc`/`AutoOK`/`AutoOKAcc`, got{indentD (MessageData.ofGoal g0)}"
  let (hExpr, gExpr, hHExpr, hSExpr, hQExpr, isRelOp) ← gAcc.withContext do
    let hE ← elabTerm H none
    let gE ← elabTerm G none
    let hHE ← elabTerm hH none
    let hSE ← elabTerm hS none
    let hQE ← elabTerm hQ none
    let hTy ← instantiateMVars (← inferType hE)
    pure (hE, gE, hHE, hSE, hQE, hTy.cleanupAnnotations.isAppOf ``RelOpHooks)
  let lemTerms : Array Term := match lArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let helpers ← buildHelperTableV2 gAcc lemTerms
  let ctx : WalkerCtx :=
    { H := hExpr
      hH := hHExpr
      isRelOp := isRelOp
      G? := some gExpr
      hS? := some hSExpr
      hQ? := some hQExpr
      hooksTac? := hArg.map (fun s => s.raw.getArg 1)
      joinTac? := jArg.map (fun s => s.raw.getArg 1)
      baseTac? := bArg.map (fun s => s.raw.getArg 1)
      leafTac? := leafArg.map (fun s => s.raw.getArg 1)
      relTac? := relArg.map (fun s => s.raw.getArg 1)
      residual := resArg.isSome
      helpers := helpers }
  let (_, st) ← (stepCompRelAcc gAcc |>.run ctx).run {}
  finishWalker ctx st g0

/-- Transparent `PipeBundle`-unwrapping static AST bound prover (`astCompM`, `astExprM`,
`compNodes`, `compOpW`, `compLitW`, `compLen`, `cDepth`, `Comp.queries`, `(qSites, hSites)`). -/
syntax (name := autoStaticV2Tac) "auto_static_v2" (ppSpace "[" term "]")? : tactic

elab_rules : tactic
  | `(tactic| auto_static_v2) => runAutoStaticV2 none
  | `(tactic| auto_static_v2 [$h:term]) => do
      let hExpr ← elabTerm h none
      runAutoStaticV2 (some hExpr)

end Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
