/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG

/-!
# Shared Rename, `costAtS`, AVL Cost, `canonAuthPTagQuery`, & Query-Bound Lemmas (`AutoPqCanonMiscRen`)

**Not trusted.** Untrusted proof module (`Computational/Proofs/`, `std3` axioms only).

Deduplicates shared proof machinery across the `PqCanonAuth*`, `PqCanonKi*`, and `CanonKi*`
proof stacks:
1. Context reindexing (`envReindex`), `exprRename`/`compRename` preservation of `Expr.eval`,
   `exprWork`, `wireEval`, `dynX`, `reSampC`, `canonAuthPTagQuery`, `canonAuthPrimC`, and
   `costAtS`;
2. Zero-state witnesses (`canZero`, `zeroVal`) and `costAtS` lower bounds for `shadowArmC`,
   `avlSearchB192C`, `avlSearchPair32C`, `avlInsertAtPathC`, `roShadowStepC`, and
   `roFixedShadowArmC` (parametric in the atomic interface);
3. Unified exact additive cost bound `cost_canonAuthPTagQuery_overhead` for `canonAuthPTagQuery`,
   plus `pureEval?_canonAuthPTagQuery`;
4. Generic `gsupp_mono_ans`, `compQFit_of_queriesIn`, and `isQueryBoundP_simulateQ_of_step`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen

open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicPureOp B Comp Env Expr Iface Ops PB Sig Ty Var
  atomicPureOps bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag PTag msgKeysT pqAuthPrimIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface compRename compRename_cost
  exprRename exprRename_cost exprRename_eval liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlCountE avlHeightCap avlInsertAtPathC avlKvE avlMkE avlPathItemTy avlRebalanceStepE
  avlSearchB192C avlSearchPair32C avlShapeE avlTy joinHeightE maxNatE mkShapeNodeE nodeHeightE
  orBoolE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  authFixedShadowStTy fixedHasWonE roAvlTy roFixedShadowArmC roListAtomicTy roShadowStepC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  compRename_pureEval?)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_eq_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths PBT canonAuthPTag
  canonAuthPTagQuery canonAuthPrimC castPB castPB_cost k_add_pnatSub mapQueryComp pnatSub
  widenAeadDom widenDmkDom widenPBE widenSigDom widenSpqrRecvDom)

/-! ## 1. Context Reindexing & `exprRename` / `compRename` Preservation -/

@[expose] def envReindex {S : Sig} :
    ∀ {Γ Δ : List (Ty S)}, (∀ {a : Ty S}, Var Γ a → Var Δ a) → Env Δ → Env Γ
  | [], _, _, _ => .nil
  | _ :: _, _, ξ, ρ => .cons (ρ.get (ξ .zero)) (envReindex (fun v => ξ (.succ v)) ρ)

theorem envReindex_get {S : Sig} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ {a : Ty S}, Var Γ a → Var Δ a) (ρ : Env Δ)
      {a : Ty S} (v : Var Γ a), (envReindex ξ ρ).get v = ρ.get (ξ v)
  | _ :: _, _, _, _, _, .zero => rfl
  | _ :: _, _, ξ, ρ, _, .succ v => envReindex_get (fun w => ξ (.succ w)) ρ v

theorem envReindex_ext {S : Sig} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ {a : Ty S}, Var Γ a → Var Δ a) {b : Ty S}
      (x : b.denote) (ρ : Env Δ),
      envReindex (fun v => (ξ v).succ) (.cons x ρ) = envReindex ξ ρ
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, ξ, _, x, ρ =>
      congrArg (Env.cons _) (envReindex_ext (fun v => ξ (.succ v)) x ρ)

theorem envReindex_liftRen {S : Sig} {Γ Δ : List (Ty S)} {b : Ty S}
    (ξ : ∀ {a : Ty S}, Var Γ a → Var Δ a) (x : b.denote) (ρ : Env Δ) :
    envReindex (liftRen ξ) (.cons x ρ) = .cons x (envReindex ξ ρ) :=
  congrArg (Env.cons x) (envReindex_ext ξ x ρ)

theorem exprRename_eval_reindex {S : Sig} {O : Ops S}
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (e : Expr O Γ t) (ρ : Env Δ) :
    (exprRename ξ e).eval ρ = e.eval (envReindex ξ ρ) :=
  exprRename_eval e ξ (envReindex ξ ρ) ρ (fun v => (envReindex_get ξ ρ v).symm)

theorem exprWork_exprRename {S : Sig} {O : Ops S}
    (opX : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (e : Expr O Γ t) (ρ : Env Δ),
      exprWork opX (exprRename ξ e) ρ = exprWork opX e (envReindex ξ ρ)
  | _, _, _, _, .var _, _ | _, _, _, _, .unit, _ | _, _, _, _, .bool _, _
  | _, _, _, _, .nat _, _ | _, _, _, _, .none, _ | _, _, _, _, .nil, _ => rfl
  | _, _, _, ξ, .add a b, ρ | _, _, _, ξ, .sub a b, ρ | _, _, _, ξ, .lt a b, ρ
  | _, _, _, ξ, .eqN a b, ρ | _, _, _, ξ, .and a b, ρ | _, _, _, ξ, .pair a b, ρ
  | _, _, _, ξ, .cons a b, ρ | _, _, _, ξ, .take a b, ρ | _, _, _, ξ, .appendL _ a b, ρ
  | _, _, _, ξ, .tget a b, ρ => by
      simp only [exprRename, exprWork, exprWork_exprRename opX ξ a ρ, exprWork_exprRename opX ξ b ρ]
  | _, _, _, ξ, .mulK _ a, ρ | _, _, _, ξ, .divK _ a, ρ | _, _, _, ξ, .modK _ a, ρ
  | _, _, _, ξ, .not a, ρ | _, _, _, ξ, .fst a, ρ | _, _, _, ξ, .snd a, ρ
  | _, _, _, ξ, .inl a, ρ | _, _, _, ξ, .inr a, ρ | _, _, _, ξ, .some a, ρ
  | _, _, _, ξ, .len a, ρ | _, _, _, ξ, .tconst a, ρ =>
      exprWork_exprRename opX ξ a ρ
  | _, _, _, ξ, .ite c a b, ρ => by
      simp only [exprRename, exprWork, exprWork_exprRename opX ξ c ρ, exprWork_exprRename opX ξ a ρ,
        exprWork_exprRename opX ξ b ρ]
  | _, _, _, ξ, .op o a, ρ => by
      simp only [exprRename, exprWork, exprWork_exprRename opX ξ a ρ, exprRename_eval_reindex ξ a ρ]
  | _, _, _, ξ, .caseOpt e n s, ρ => by
      simp only [exprRename, exprWork, exprWork_exprRename opX ξ e ρ, exprRename_eval_reindex ξ e ρ]
      cases e.eval (envReindex ξ ρ) with
      | none => simp only [Option.elim_none, exprWork_exprRename opX ξ n ρ]
      | some v =>
          simp only [Option.elim_some]
          exact congrArg _ ((exprWork_exprRename opX (liftRen ξ) s (.cons v ρ)).trans
            (by rw [envReindex_liftRen]))
  | _, _, _, ξ, .caseSum e l r, ρ => by
      simp only [exprRename, exprWork, exprWork_exprRename opX ξ e ρ, exprRename_eval_reindex ξ e ρ]
      cases e.eval (envReindex ξ ρ) with
      | inl v =>
          simp only [Sum.elim_inl]
          exact congrArg _ ((exprWork_exprRename opX (liftRen ξ) l (.cons v ρ)).trans
            (by rw [envReindex_liftRen]))
      | inr v =>
          simp only [Sum.elim_inr]
          exact congrArg _ ((exprWork_exprRename opX (liftRen ξ) r (.cons v ρ)).trans
            (by rw [envReindex_liftRen]))
  | _, _, _, ξ, .letE x b, ρ => by
      simp only [exprRename, exprWork, exprWork_exprRename opX ξ x ρ, exprRename_eval_reindex ξ x ρ]
      exact congrArg _ ((exprWork_exprRename opX (liftRen ξ) b (.cons _ ρ)).trans
        (by rw [envReindex_liftRen]))
  | _, _, _, ξ, .findB K l q, ρ | _, _, _, ξ, .anyB K l q, ρ | _, _, _, ξ, .mapB K l q, ρ => by
      simp only [exprRename, exprWork, exprWork_exprRename opX ξ l ρ, exprRename_eval_reindex ξ l ρ]
      congr 2; funext x
      exact (exprWork_exprRename opX (liftRen ξ) q (.cons x ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .foldrB K l z f, ρ => by
      simp only [exprRename, exprWork, exprWork_exprRename opX ξ l ρ, exprWork_exprRename opX ξ z ρ,
        exprRename_eval_reindex ξ l ρ, exprRename_eval_reindex ξ z ρ]
      congr 1
      have hf1 : (fun x acc => (exprRename (liftRen (liftRen ξ)) f).eval
          (.cons x (.cons acc ρ))) =
          (fun x acc => f.eval (.cons x (.cons acc (envReindex ξ ρ)))) := by
        funext x acc
        exact (exprRename_eval_reindex (liftRen (liftRen ξ)) f (.cons x (.cons acc ρ))).trans
          (by rw [envReindex_liftRen, envReindex_liftRen])
      have hf2 : (fun x acc => exprWork opX (exprRename (liftRen (liftRen ξ)) f)
          (.cons x (.cons acc ρ))) =
          (fun x acc => exprWork opX f (.cons x (.cons acc (envReindex ξ ρ)))) := by
        funext x acc
        exact (exprWork_exprRename opX (liftRen (liftRen ξ)) f (.cons x (.cons acc ρ))).trans
          (by rw [envReindex_liftRen, envReindex_liftRen])
      rw [hf1, hf2]
  | _, _, _, ξ, .tset m i a, ρ => by
      simp only [exprRename, exprWork, exprWork_exprRename opX ξ m ρ, exprWork_exprRename opX ξ i ρ,
        exprWork_exprRename opX ξ a ρ]

theorem wireEval_compRename {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (c : Comp O I Γ t) (ρ : Env Δ),
      wireEval (compRename ξ c) ρ = wireEval c (envReindex ξ ρ)
  | _, _, _, ξ, .ret e, ρ => by simp only [compRename, wireEval, exprRename_eval_reindex ξ e ρ]
  | _, _, _, ξ, .sample s e, ρ => by simp only [compRename, wireEval, exprRename_eval_reindex ξ e ρ]
  | _, _, _, ξ, .query g e, ρ => by
      simp only [compRename, wireEval]; rw [exprRename_eval_reindex ξ e ρ]
  | _, _, _, ξ, .bind c k, ρ => by
      simp only [compRename, wireEval, wireEval_compRename ξ c ρ]
      congr 1; funext x
      exact (wireEval_compRename (liftRen ξ) k (.cons x ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .ite b c d, ρ => by
      simp only [compRename, wireEval, exprRename_eval_reindex ξ b ρ]
      split_ifs <;> [exact wireEval_compRename ξ c ρ; exact wireEval_compRename ξ d ρ]
  | _, _, _, ξ, .caseOpt e n s, ρ => by
      simp only [compRename, wireEval, exprRename_eval_reindex ξ e ρ]
      cases e.eval (envReindex ξ ρ) with
      | none => exact wireEval_compRename ξ n ρ
      | some v => exact (wireEval_compRename (liftRen ξ) s (.cons v ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .caseSum e l r, ρ => by
      simp only [compRename, wireEval, exprRename_eval_reindex ξ e ρ]
      cases e.eval (envReindex ξ ρ) with
      | inl v => exact (wireEval_compRename (liftRen ξ) l (.cons v ρ)).trans (by rw [envReindex_liftRen])
      | inr v => exact (wireEval_compRename (liftRen ξ) r (.cons v ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .iter n e body, ρ => by
      simp only [compRename, wireEval, exprRename_eval_reindex ξ e ρ]
      congr 1; funext x
      exact (wireEval_compRename (liftRen ξ) body (.cons x ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .findM K l p, ρ => by
      simp only [compRename, wireEval, exprRename_eval_reindex ξ l ρ]
      congr 1; funext x
      exact (wireEval_compRename (liftRen ξ) p (.cons x ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .anyM K l p, ρ => by
      simp only [compRename, wireEval, exprRename_eval_reindex ξ l ρ]
      congr 1; funext x
      exact (wireEval_compRename (liftRen ξ) p (.cons x ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .mapM K l f, ρ => by
      simp only [compRename, wireEval, exprRename_eval_reindex ξ l ρ]
      congr 1; funext x
      exact (wireEval_compRename (liftRen ξ) f (.cons x ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .consumeFirstM K l p mk, ρ => by
      simp only [compRename, wireEval, exprRename_eval_reindex ξ l ρ]
      congr 1
      · funext x; exact (wireEval_compRename (liftRen ξ) p (.cons x ρ)).trans (by rw [envReindex_liftRen])
      · funext x; exact (exprRename_eval_reindex (liftRen ξ) mk (.cons x ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .foldM K l z f, ρ => by
      simp only [compRename, wireEval, exprRename_eval_reindex ξ l ρ, exprRename_eval_reindex ξ z ρ]
      congr 1; funext x acc
      exact (wireEval_compRename (liftRen (liftRen ξ)) f (.cons x (.cons acc ρ))).trans
        (by rw [envReindex_liftRen, envReindex_liftRen])

theorem dynX_compRename {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (c : Comp O I Γ t) (ρ : Env Δ),
      dynX A W (compRename ξ c) ρ = dynX A W c (envReindex ξ ρ)
  | _, _, _, ξ, .ret e, ρ => exprWork_exprRename W.f ξ e ρ
  | _, _, _, ξ, .sample s e, ρ => by
      simp only [compRename, dynX, exprWork_exprRename W.f ξ e ρ, exprRename_eval_reindex ξ e ρ]
  | _, _, _, ξ, .query g e, ρ => by
      simp only [compRename, dynX, exprWork_exprRename W.f ξ e ρ, exprRename_eval_reindex ξ e ρ]
  | _, _, _, ξ, .bind c k, ρ => by
      simp only [compRename, dynX, dynX_compRename A W ξ c ρ, wireEval_compRename ξ c ρ]
      congr 2; ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, ((dynX_compRename A W (liftRen ξ) k (.cons x ρ)).trans
          (by rw [envReindex_liftRen])).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (dynX_compRename A W (liftRen ξ) k (.cons x ρ)).trans
          (by rw [envReindex_liftRen])⟩
  | _, _, _, ξ, .ite b c d, ρ => by
      simp only [compRename, dynX, exprWork_exprRename W.f ξ b ρ, exprRename_eval_reindex ξ b ρ]
      split_ifs <;> [exact congrArg _ (dynX_compRename A W ξ c ρ);
        exact congrArg _ (dynX_compRename A W ξ d ρ)]
  | _, _, _, ξ, .caseOpt e n s, ρ => by
      simp only [compRename, dynX, exprWork_exprRename W.f ξ e ρ, exprRename_eval_reindex ξ e ρ]
      cases e.eval (envReindex ξ ρ) with
      | none => simp only [Option.elim_none, dynX_compRename A W ξ n ρ]
      | some v =>
          simp only [Option.elim_some]
          exact congrArg _ ((dynX_compRename A W (liftRen ξ) s (.cons v ρ)).trans
            (by rw [envReindex_liftRen]))
  | _, _, _, ξ, .caseSum e l r, ρ => by
      simp only [compRename, dynX, exprWork_exprRename W.f ξ e ρ, exprRename_eval_reindex ξ e ρ]
      cases e.eval (envReindex ξ ρ) with
      | inl v =>
          simp only [Sum.elim_inl]
          exact congrArg _ ((dynX_compRename A W (liftRen ξ) l (.cons v ρ)).trans
            (by rw [envReindex_liftRen]))
      | inr v =>
          simp only [Sum.elim_inr]
          exact congrArg _ ((dynX_compRename A W (liftRen ξ) r (.cons v ρ)).trans
            (by rw [envReindex_liftRen]))
  | _, _, _, ξ, .iter n e body, ρ => by
      simp only [compRename, dynX, exprWork_exprRename W.f ξ e ρ, exprRename_eval_reindex ξ e ρ]
      have hbody : (fun a => wireEval (compRename (liftRen ξ) body) (.cons a ρ)) =
          (fun a => wireEval body (.cons a (envReindex ξ ρ))) := by
        funext a; exact (wireEval_compRename (liftRen ξ) body (.cons a ρ)).trans (by rw [envReindex_liftRen])
      have hd : ∀ a, dynX A W (compRename (liftRen ξ) body) (.cons a ρ) =
          dynX A W body (.cons a (envReindex ξ ρ)) := fun a =>
        (dynX_compRename A W (liftRen ξ) body (.cons a ρ)).trans (by rw [envReindex_liftRen])
      simp only [hbody, hd]
  | _, _, _, ξ, .findM K l p, ρ | _, _, _, ξ, .anyM K l p, ρ | _, _, _, ξ, .mapM K l p, ρ => by
      simp only [compRename, dynX, exprWork_exprRename W.f ξ l ρ, exprRename_eval_reindex ξ l ρ]
      congr 2; funext x
      exact (dynX_compRename A W (liftRen ξ) p (.cons x ρ)).trans (by rw [envReindex_liftRen])
  | _, _, _, ξ, .consumeFirstM K l p mk, ρ => by
      simp only [compRename, dynX, exprWork_exprRename W.f ξ l ρ, exprRename_eval_reindex ξ l ρ]
      congr 2; funext x
      rw [(dynX_compRename A W (liftRen ξ) p (.cons x ρ)).trans (by rw [envReindex_liftRen]),
        (exprWork_exprRename W.f (liftRen ξ) mk (.cons x ρ)).trans (by rw [envReindex_liftRen])]
  | _, _, _, ξ, .foldM K l z f, ρ => by
      simp only [compRename, dynX, exprWork_exprRename W.f ξ l ρ, exprWork_exprRename W.f ξ z ρ,
        exprRename_eval_reindex ξ l ρ, exprRename_eval_reindex ξ z ρ]
      have hf : (fun x acc => wireEval (compRename (liftRen (liftRen ξ)) f)
          (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval f (.cons x (.cons acc (envReindex ξ ρ)))) := by
        funext x acc
        exact (wireEval_compRename (liftRen (liftRen ξ)) f (.cons x (.cons acc ρ))).trans
          (by rw [envReindex_liftRen, envReindex_liftRen])
      have hd : ∀ x acc, dynX A W (compRename (liftRen (liftRen ξ)) f) (.cons x (.cons acc ρ)) =
          dynX A W f (.cons x (.cons acc (envReindex ξ ρ))) := fun x acc =>
        (dynX_compRename A W (liftRen (liftRen ξ)) f (.cons x (.cons acc ρ))).trans
          (by rw [envReindex_liftRen, envReindex_liftRen])
      simp only [hf, hd]

theorem reSampC_compRename_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    reSampC f (compRename ξ c) = compRename ξ (reSampC f c) := by
  induction c generalizing Δ <;> simp [reSampC, compRename, *] <;> rfl

theorem castPB_exprRename {Γ Δ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (ξ : ∀ {t}, Var Γ t → Var Δ t) (e : Expr pqAtomicOps Γ (PB a)) :
    exprRename ξ (castPB h e) = castPB h (exprRename ξ e) := by
  subst h; rfl

theorem widenPBE_exprRename {Γ Δ : List (Ty pqAtomicSig)} (k M : ℕ+)
    (ξ : ∀ {t}, Var Γ t → Var Δ t) (e : Expr pqAtomicOps Γ (PB k)) :
    exprRename ξ (widenPBE k M e) = widenPBE k M (exprRename ξ e) := by
  unfold widenPBE
  split_ifs with h hlt
  · exact castPB_exprRename h ξ e
  · rw [castPB_exprRename]; rfl
  · rfl

theorem widenSigDom_exprRename {Γ Δ : List (Ty pqAtomicSig)} (m M : ℕ+)
    (ξ : ∀ {t}, Var Γ t → Var Δ t)
    (e : Expr pqAtomicOps Γ (.prod (PB 32) (.prod (PB m) (PB 64)))) :
    exprRename ξ (widenSigDom m M e) = widenSigDom m M (exprRename ξ e) := by
  unfold widenSigDom
  split_ifs with h
  · subst h; rfl
  · simp only [exprRename, widenPBE_exprRename]; rfl

theorem widenSpqrRecvDom_exprRename {Γ Δ : List (Ty pqAtomicSig)} (c M : ℕ+)
    (ξ : ∀ {t}, Var Γ t → Var Δ t) (e : Expr pqAtomicOps Γ (.prod (PB 32) (PB c))) :
    exprRename ξ (widenSpqrRecvDom c M e) = widenSpqrRecvDom c M (exprRename ξ e) := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · subst h; rfl
  · simp only [exprRename, widenPBE_exprRename]; rfl

theorem widenDmkDom_exprRename {Γ Δ : List (Ty pqAtomicSig)} (s M : ℕ+)
    (ξ : ∀ {t}, Var Γ t → Var Δ t) (e : Expr pqAtomicOps Γ (.prod (PB 32) (.opt (PB s)))) :
    exprRename ξ (widenDmkDom s M e) = widenDmkDom s M (exprRename ξ e) := by
  unfold widenDmkDom
  split_ifs with h
  · subst h; rfl
  · simp only [exprRename, widenPBE_exprRename]; rfl

theorem widenAeadDom_exprRename {Γ Δ : List (Ty pqAtomicSig)} (a b A B : ℕ+)
    (ξ : ∀ {t}, Var Γ t → Var Δ t)
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PB a) (PB b)))) :
    exprRename ξ (widenAeadDom a b A B e) = widenAeadDom a b A B (exprRename ξ e) := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [exprRename, widenPBE_exprRename]; rfl

theorem canonAuthPTagQuery_compRename (W : CanonWidths) {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Γ t → Var Δ t) (g : AuthPTag) (e : Expr pqAtomicOps Γ g.dom) :
    compRename ξ
      (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) =
    canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g
      (exprRename ξ e) := by
  rcases g with g | g
  · cases g with
    | sigSign m | sigVerify m => simp only [canonAuthPTagQuery, compRename, widenSigDom_exprRename]
    | hkdfDerive96 m => simp only [canonAuthPTagQuery, compRename, widenPBE_exprRename]
    | _ => rfl
  · cases g with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | deriveMsgKeys s => simp only [canonAuthPTagQuery, compRename, widenDmkDom_exprRename]
    | spqrInitSend p c =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · simp only [compRename, exprRename, widenPBE_exprRename]; rfl
    | spqrInitRecv p c =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hp
        · subst hp; simp only [compRename, widenSpqrRecvDom_exprRename]
        · simp only [compRename, exprRename, widenSpqrRecvDom_exprRename, widenPBE_exprRename]; rfl
    | aeadEnc a m c =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hc
        · subst hc; dsimp only [compRename]; rw [widenAeadDom_exprRename]
        · dsimp only [compRename, exprRename, liftRen]
          rw [widenAeadDom_exprRename, widenPBE_exprRename]; dsimp only [exprRename, liftRen]; rfl
    | aeadDec a c m =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hm
        · subst hm; dsimp only [compRename]; rw [widenAeadDom_exprRename]
        · dsimp only [compRename, exprRename, liftRen]
          rw [widenAeadDom_exprRename, widenPBE_exprRename]; dsimp only [exprRename, liftRen]; rfl

theorem canonAuthPrimC_compRename (W : CanonWidths) {Γ Δ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    canonAuthPrimC W (compRename ξ c) = compRename ξ (canonAuthPrimC W c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query g e => exact (canonAuthPTagQuery_compRename W ξ g e).symm
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, canonAuthPrimC, mapQueryComp] at ih1 ih2 ⊢
      rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, canonAuthPrimC, mapQueryComp] at ih ⊢
      rw [ih]

/-! ## 2. `costAtS` Renaming, Zero Witnesses, & AVL / RO-Shadow Lower Bounds -/

theorem liftRen_get {S : Sig} {Γ Δ : List (Ty S)} {u : Ty S}
    {ξ : ∀ {a}, Var Γ a → Var Δ a} {ρ : Env Γ} {ρ' : Env Δ} (x : u.denote)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    ∀ {a} (v : Var (u :: Γ) a), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hρ v

theorem compRename_costAtS {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (vr : Var Γ a), ρ'.get (ξ vr) = ρ.get vr) :
    costAtS (compRename ξ c) ρ' = costAtS c ρ := by
  induction c generalizing Δ with
  | ret e => simp [compRename, costAtS, exprRename_cost]
  | bind c k ihc ihk =>
    simp only [compRename, costAtS, compRename_pureEval? ξ c ρ ρ' hρ, ihc ξ ρ ρ' hρ]
    cases c.pureEval? ρ with
    | none => simp [compRename_cost]
    | some x => simp [ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get x hρ)]
  | ite b c d ihc ihd =>
    simp only [compRename, costAtS, exprRename_cost, exprRename_eval b ξ ρ ρ' hρ]
    cases b.eval ρ <;> simp [ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n0 s0 ihn ihs =>
    simp only [compRename, costAtS, exprRename_cost, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => simp [ihn ξ ρ ρ' hρ]
    | some x => simp [ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get x hρ)]
  | caseSum e l0 r0 ihl ihr =>
    simp only [compRename, costAtS, exprRename_cost, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => simp [ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get x hρ)]
    | inr y => simp [ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (liftRen_get y hρ)]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    simp [compRename, costAtS, Comp.cost, exprRename_cost, compRename_cost]

@[expose] def canZero : Ty pqAtomicSig → Bool
  | .unit | .bool | .nat | .opt _ | .list _ => true
  | .base (.pbytes _) | .base (.bytes _) => true
  | .base _ => false
  | .prod a b => canZero a && canZero b
  | .sum a _ => canZero a
  | .tbl a => canZero a

@[expose] def zeroVal : (t : Ty pqAtomicSig) → canZero t = true → t.denote
  | .unit, _ => ()
  | .bool, _ => false
  | .nat, _ => 0
  | .opt _, _ => none
  | .list _, _ => []
  | .base (.pbytes _), _ => []
  | .base (.bytes _), _ => []
  | .base .pu32, h | .base .u8, h | .base .u32, h | .base .u64, h
  | .base .bv128, h | .base .bv256, h | .base .bv512, h | .base (.fin _), h
  | .base .pk, h | .base .idKey, h | .base .plain, h | .base .pt, h
  | .base .ghostSt, h | .base .binSt, h => by cases h
  | .prod a b, h =>
      (zeroVal a (Bool.and_eq_true_iff.mp h).1, zeroVal b (Bool.and_eq_true_iff.mp h).2)
  | .sum a _, h => .inl (zeroVal a h)
  | .tbl a, h => fun _ => zeroVal a h

theorem costAtS_bind_ge_left {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O₀ I Γ a) (k : Comp O₀ I (a :: Γ) b) (ρ : Env Γ) :
    costAtS c ρ ≤ costAtS (.bind c k) ρ := by
  dsimp only [costAtS]; omega

theorem costAtS_bind_none_eq {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O₀ I Γ a) (k : Comp O₀ I (a :: Γ) b) (ρ : Env Γ)
    (hc : c.pureEval? ρ = none) :
    costAtS (.bind c k) ρ = costAtS c ρ + k.cost + 1 := by
  dsimp only [costAtS]; rw [hc]

theorem costAtS_bind_ret_ge {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O₀ Γ a) (k : Comp O₀ I (a :: Γ) b) (ρ : Env Γ) :
    costAtS k (.cons (e.eval ρ) ρ) ≤ costAtS (.bind (.ret e) k) ρ := by
  simp only [costAtS, Comp.pureEval?]; omega

theorem costAtS_caseSum_inl {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (e : Expr O₀ Γ (.sum a b)) (l : Comp O₀ I (a :: Γ) t) (r : Comp O₀ I (b :: Γ) t)
    (ρ : Env Γ) (x : a.denote) (he : e.eval ρ = .inl x) :
    costAtS (.caseSum e l r) ρ = e.cost + costAtS l (.cons x ρ) + 1 := by
  simp only [costAtS, he]

theorem costAtS_caseSum_inr {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (e : Expr O₀ Γ (.sum a b)) (l : Comp O₀ I (a :: Γ) t) (r : Comp O₀ I (b :: Γ) t)
    (ρ : Env Γ) (y : b.denote) (he : e.eval ρ = .inr y) :
    costAtS (.caseSum e l r) ρ = e.cost + costAtS r (.cons y ρ) + 1 := by
  simp only [costAtS, he]

theorem shadowArmC_costAtS_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (x : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    costAtS arm (.cons x (.cons st.1 ρ)) ≤ costAtS (shadowArmC arm) (.cons x (.cons st ρ)) := by
  have hD : DispatchesToS (shadowArmC arm) (.cons x (.cons st ρ)) _ _ _ :=
    DispatchesToS.bind_pure rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  refine le_of_eq (compRename_costAtS _ arm (.cons x (.cons st.1 ρ)) _ ?_).symm
  intro u vr
  cases vr with
  | zero => rfl
  | succ vr => cases vr with | zero => rfl | succ _ => rfl

theorem iter_costAtS_ge_mul {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (m c : ℕ) (initE : Expr pqAtomicOps Γ t) (body : Comp pqAtomicOps I (t :: Γ) t) (ρ : Env Γ)
    (hc : c ≤ body.cost + 1) :
    m * c ≤ costAtS (.iter m initE body) ρ := by
  have h : costAtS (.iter m initE body) ρ = initE.cost + m * (body.cost + 1) + 1 := rfl
  have hm := Nat.mul_le_mul_left m hc
  rw [h]; omega

theorem avlSearchB192C_costAtS_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (B 192) V))
    (keyE : Expr pqAtomicOps Γ (B 192)) (ρ : Env Γ) :
    1108 * bits cap ≤ costAtS (I := I) (avlSearchB192C cap tblE keyE) ρ ∧
    (avlSearchB192C (I := I) cap tblE keyE).pureEval? ρ = none := by
  refine ⟨?_, rfl⟩
  have hD : DispatchesToS (avlSearchB192C (I := I) cap tblE keyE) ρ _ _ _ :=
    DispatchesToS.bind_pure rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
  have h2 : 1108 * bits cap = avlHeightCap cap * 554 := by dsimp only [avlHeightCap]; omega
  rw [h2]
  refine iter_costAtS_ge_mul (avlHeightCap cap) 554 _ _ _ ?_
  have hb0 : bits 0 = 1 := rfl
  have h192 : (192 : ℕ+).val = 192 := rfl
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost, hb0, h192]
  norm_num [Nat.max_def]

theorem avlSearchB192C_cost_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (B 192) V))
    (keyE : Expr pqAtomicOps Γ (B 192)) :
    1108 * bits cap ≤ (avlSearchB192C (I := I) cap tblE keyE).cost := by
  have h2 : 1108 * bits cap = avlHeightCap cap * 554 := by dsimp only [avlHeightCap]; omega
  have hb0 : bits 0 = 1 := rfl
  have h192 : (192 : ℕ+).val = 192 := rfl
  simp only [avlSearchB192C, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost, hb0, h192]
  norm_num [Nat.max_def]
  omega

theorem avlSearchPair32C_cost_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (B 32) (B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (B 32) (B 32))) :
    768 * bits cap ≤ (avlSearchPair32C (I := I) cap tblE keyE).cost := by
  have h2 : 768 * bits cap = avlHeightCap cap * 384 := by dsimp only [avlHeightCap]; omega
  have hb0 : bits 0 = 1 := rfl
  have h32 : (32 : ℕ+).val = 32 := rfl
  simp only [avlSearchPair32C, orBoolE, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost, hb0, h32]
  norm_num [Nat.max_def]
  omega

theorem avlInsertAtPathC_cost_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V))
    (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) :
    3312 * bits cap ≤ (avlInsertAtPathC (I := I) cap tblE pathE keyE valE).cost := by
  have hb0 : bits 0 = 1 := rfl
  have hb1 : bits 1 = 1 := rfl
  simp only [avlInsertAtPathC, avlHeightCap, avlRebalanceStepE,
    avlCountE, avlKvE, avlShapeE, avlMkE, maxNatE, nodeHeightE, mkShapeNodeE, joinHeightE,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, hb0, hb1]
  norm_num [Nat.max_def]
  omega

theorem roShadowStepC_costAtS_ge {ι : Type} {T : OracleSpec ι}
    (ai : AtomicIface T) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    4420 * bits cap ≤ costAtS (roShadowStepC ai cap roListE tblE secE) ρ := by
  have hD : DispatchesToS (roShadowStepC ai cap roListE tblE secE) ρ _ _ _ :=
    DispatchesToS.bind_pure rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD]
  refine le_trans ?_ (Nat.le_add_right _ _)
  obtain ⟨hSrch, hNone⟩ := avlSearchB192C_costAtS_ge (I := ai.toIface) cap
    (.fst (.snd .v0)) (.snd (.snd (.snd .v0))) _
  rw [costAtS_bind_none_eq _ _ _ hNone]
  have hadd : ∀ a b, 1108 * bits cap ≤ a → 3312 * bits cap ≤ b → 4420 * bits cap ≤ a + b + 1 :=
    fun _ _ _ _ => by omega
  refine hadd _ _ hSrch ?_
  dsimp only [Comp.cost]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_max_left _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  exact le_trans (avlInsertAtPathC_cost_ge cap _ _ _ _) (Nat.le_add_right _ _)

theorem roFixedShadowArmC_costAtS_ge {ι : Type} {T : OracleSpec ι}
    (ai : AtomicIface T) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    (hWon : (fixedHasWonE (.fst (.fst .v0))).eval (.cons (fsE.eval ρ, secE.eval ρ) ρ) = false) :
    4420 * bits cap ≤ costAtS (roFixedShadowArmC ai cap fsE secE) ρ := by
  have hD : DispatchesToS (roFixedShadowArmC ai cap fsE secE) ρ _ _ _ :=
    DispatchesToS.bind_pure rfl <| DispatchesToS.ite_false hWon (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD]
  refine le_trans ?_ (Nat.le_add_right _ _)
  exact le_trans (roShadowStepC_costAtS_ge ai cap _ _ _ _) (costAtS_bind_ge_left _ _ _)

/-! ## 3. Unified Exact Additive Cost Bound & `pureEval?` for `canonAuthPTagQuery` -/

theorem pnatSub_val (M k : ℕ+) (hlt : k.val < M.val) :
    (pnatSub M k hlt).val = M.val - k.val := by
  have h : k.val + (pnatSub M k hlt).val = M.val :=
    congrArg Subtype.val (k_add_pnatSub hlt)
  omega

/-- Exact upper bound on the additive cost overhead of `widenPBE k M e`. -/
@[expose] def widenPBEOverhead (k M : ℕ+) : ℕ :=
  if k = M then 0
  else if k.val < M.val then M.val + 1
  else k.val + M.val + 1

theorem cost_widenPBE_overhead (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) :
    (widenPBE k M e).cost ≤ e.cost + widenPBEOverhead k M := by
  unfold widenPBE widenPBEOverhead
  split_ifs with h hlt
  · rw [castPB_cost]; omega
  · rw [castPB_cost]; simp only [Expr.cost, AtomicPureOp.cost, pnatSub_val]; omega
  · simp only [Expr.cost, AtomicPureOp.cost]; omega

/-- Per-tag additive cost overhead of `canonAuthPTagQuery W`. -/
@[expose] def canonAuthPTagOverhead (W : CanonWidths) : AuthPTag → ℕ
  | .inl (.sigSign m) | .inl (.sigVerify m) =>
      if m = W.sig then 0 else widenPBEOverhead m W.sig + 20
  | .inl (.hkdfDerive96 m) => widenPBEOverhead m W.hkdf
  | .inl _ => 0
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => 0
  | .inr (.deriveMsgKeys s) =>
      if s = W.dmk then 0 else widenPBEOverhead s W.dmk + 20
  | .inr (.spqrInitSend p c) =>
      if p = W.spqrP ∧ c = W.spqrC then 0
      else widenPBEOverhead W.spqrP p + widenPBEOverhead W.spqrC c + 25
  | .inr (.spqrInitRecv p c) =>
      (if c = W.spqrRecvC then 0 else widenPBEOverhead c W.spqrRecvC + 15) +
      (if p = W.spqrP then 0 else widenPBEOverhead W.spqrP p + 20)
  | .inr (.aeadEnc a m c) =>
      (if a = W.encA ∧ m = W.encM then 0
       else widenPBEOverhead a W.encA + widenPBEOverhead m W.encM + 25) +
      (if c = W.encC then 0 else widenPBEOverhead W.encC c + 10)
  | .inr (.aeadDec a c m) =>
      (if a = W.decA ∧ c = W.decC then 0
       else widenPBEOverhead a W.decA + widenPBEOverhead c W.decC + 25) +
      (if m = W.decM then 0 else widenPBEOverhead W.decM m + 15)

private theorem cost_widenAeadDom_overhead (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) :
    (widenAeadDom a b A B e).cost ≤
      e.cost + (if a = A ∧ b = B then 0 else widenPBEOverhead a A + widenPBEOverhead b B + 25) := by
  by_cases h : a = A ∧ b = B
  · obtain ⟨rfl, rfl⟩ := h; simp only [widenAeadDom, and_self, ↓reduceDIte, ↓reduceIte]; omega
  · have h1 := cost_widenPBE_overhead a A (.fst (.snd (.var .zero)) :
      Expr pqAtomicOps ((.prod msgKeysT (.prod (PBT a) (PBT b))) :: Γ) (PBT a))
    have h2 := cost_widenPBE_overhead b B (.snd (.snd (.var .zero)) :
      Expr pqAtomicOps ((.prod msgKeysT (.prod (PBT a) (PBT b))) :: Γ) (PBT b))
    simp only [widenAeadDom, h, ↓reduceDIte, ↓reduceIte, Expr.cost] at h1 h2 ⊢; omega

/-- Unified exact additive cost bound for `canonAuthPTagQuery W` (handles both `AuthPTagInRange`
multiplicative bounds and `AuthPTagMax 32768` non-canonical additive bounds in one proof). -/
theorem cost_canonAuthPTagQuery_overhead {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery W inj t e).cost ≤
      e.cost + (canonAuthPTag W t).qCost + canonAuthPTagOverhead W t := by
  rcases t with t | t
  · cases t with
    | sigSign m | sigVerify m =>
        dsimp only [AuthPTag.dom, PTag.dom] at e
        dsimp only [canonAuthPTagQuery, canonAuthPTagOverhead, canonAuthPTag]; rw [hinj]
        by_cases h : m = W.sig
        · subst h; simp only [widenSigDom, ↓reduceDIte, ↓reduceIte]; omega
        · have hw := cost_widenPBE_overhead m W.sig (.fst (.snd (.var .zero)) :
            Expr pqAtomicOps ((.prod (PBT 32) (.prod (PBT m) (PBT 64))) :: Γ) (PBT m))
          simp only [widenSigDom, h, ↓reduceDIte, ↓reduceIte, Expr.cost] at hw ⊢; omega
    | hkdfDerive96 m =>
        dsimp only [AuthPTag.dom, PTag.dom] at e
        dsimp only [canonAuthPTagQuery, canonAuthPTagOverhead, canonAuthPTag]; rw [hinj]
        have hw := cost_widenPBE_overhead m W.hkdf e; omega
    | _ => simp only [canonAuthPTagQuery, canonAuthPTagOverhead, canonAuthPTag, hinj]; omega
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
        simp only [canonAuthPTagQuery, canonAuthPTagOverhead, canonAuthPTag, hinj]; omega
    | deriveMsgKeys s =>
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        dsimp only [canonAuthPTagQuery, canonAuthPTagOverhead, canonAuthPTag]; rw [hinj]
        by_cases h : s = W.dmk
        · subst h; simp only [widenDmkDom, ↓reduceDIte, ↓reduceIte]; omega
        · have hw := cost_widenPBE_overhead s W.dmk (.var .zero :
            Expr pqAtomicOps (PBT s :: (.prod (PBT 32) (.opt (PBT s))) :: Γ) (PBT s))
          simp only [widenDmkDom, h, ↓reduceDIte, ↓reduceIte, Expr.cost] at hw ⊢; omega
    | spqrInitSend p c =>
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        dsimp only [canonAuthPTagQuery, canonAuthPTagOverhead, canonAuthPTag]
        by_cases h : p = W.spqrP ∧ c = W.spqrC
        · obtain ⟨rfl, rfl⟩ := h
          simp only [and_self, ↓reduceDIte, ↓reduceIte, hinj]; omega
        · have h1 := cost_widenPBE_overhead W.spqrP p (.fst (.var .zero) :
            Expr pqAtomicOps
              ((.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) ::
               (.opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) :: Γ)
              (PBT W.spqrP))
          have h2 := cost_widenPBE_overhead W.spqrC c (.snd (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) ::
               (.opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) :: Γ)
              (PBT W.spqrC))
          simp only [h, ↓reduceDIte, ↓reduceIte, Comp.cost, hinj, Expr.cost] at h1 h2 ⊢; omega
    | spqrInitRecv p c =>
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        dsimp only [canonAuthPTagQuery, canonAuthPTagOverhead, canonAuthPTag]
        have hd : (widenSpqrRecvDom c W.spqrRecvC e).cost ≤
            e.cost + (if c = W.spqrRecvC then 0 else widenPBEOverhead c W.spqrRecvC + 15) := by
          by_cases hc : c = W.spqrRecvC
          · subst hc; simp only [widenSpqrRecvDom, ↓reduceDIte, ↓reduceIte]; omega
          · have hw := cost_widenPBE_overhead c W.spqrRecvC (.snd (.var .zero) :
              Expr pqAtomicOps ((.prod (PBT 32) (PBT c)) :: Γ) (PBT c))
            simp only [widenSpqrRecvDom, hc, ↓reduceDIte, ↓reduceIte, Expr.cost] at hw ⊢; omega
        by_cases hp : p = W.spqrP
        · subst hp; simp only [↓reduceDIte, ↓reduceIte, hinj]; omega
        · have h1 := cost_widenPBE_overhead W.spqrP p (.fst (.var .zero) :
            Expr pqAtomicOps
              ((.prod (PBT W.spqrP) (.opt (PBT 32))) ::
               (.opt (.prod (PBT W.spqrP) (.opt (PBT 32)))) :: Γ) (PBT W.spqrP))
          simp only [hp, ↓reduceDIte, ↓reduceIte, Comp.cost, hinj, Expr.cost] at h1 ⊢; omega
    | aeadEnc a m c =>
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        dsimp only [canonAuthPTagQuery, canonAuthPTagOverhead, canonAuthPTag]
        have hd := cost_widenAeadDom_overhead a m W.encA W.encM e
        by_cases hc : c = W.encC
        · subst hc; simp only [↓reduceDIte, ↓reduceIte, hinj]; omega
        · have h1 := cost_widenPBE_overhead W.encC c (.var .zero :
            Expr pqAtomicOps (PBT W.encC :: Γ) (PBT W.encC))
          simp only [hc, ↓reduceDIte, ↓reduceIte, Comp.cost, hinj, Expr.cost] at h1 ⊢; omega
    | aeadDec a c m =>
        dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
        dsimp only [canonAuthPTagQuery, canonAuthPTagOverhead, canonAuthPTag]
        have hd := cost_widenAeadDom_overhead a c W.decA W.decC e
        by_cases hm : m = W.decM
        · subst hm; simp only [↓reduceDIte, ↓reduceIte, hinj]; omega
        · have h1 := cost_widenPBE_overhead W.decM m (.var .zero :
            Expr pqAtomicOps (PBT W.decM :: (.opt (PBT W.decM)) :: Γ) (PBT W.decM))
          simp only [hm, ↓reduceDIte, ↓reduceIte, Comp.cost, hinj, Expr.cost] at h1 ⊢; omega

theorem pureEval?_canonAuthPTagQuery {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e ρ, (inj t e).pureEval? ρ = none)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    (canonAuthPTagQuery W inj t e).pureEval? ρ = none := by
  rcases t with t | t
  · cases t <;> exact hinj _ _ ρ
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact hinj _ _ ρ
    | spqrInitSend _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hinj _ _ ρ
        · simp only [Comp.pureEval?, hinj, Option.bind]
    | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · subst h; exact hinj _ _ ρ
        · simp only [Comp.pureEval?, hinj, Option.bind]

/-! ## 4. Generic `gsupp_mono_ans` & `compQFit_of_queriesIn` -/

theorem gsupp_mono_ans {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    gsupp I A₁ oa ⊆ gsupp I A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro v hv
      have hveq : v = a := by
        simpa only [gsupp, Set.mem_ofPred_eq, simulateQ_pure, OptionT.run_pure,
          support_pure, Set.mem_singleton_iff, Option.some.injEq] using hv
      rw [hveq]; simp [gsupp]
  | query_bind t mx ih =>
      intro v hv
      rcases t with n | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
          mem_support_bind_iff] at hv ⊢
        obtain ⟨u, h1, h2⟩ := hv
        exact ⟨u, h1, ih u h2⟩
      · have hv' : v ∈ gsupp I A₁ ((liftM (query (spec := wireSpec I) ⟨g, x⟩)) >>= mx) := hv
        simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
          mem_support_bind_iff] at hv' ⊢
        rcases hv' with ⟨_ | u, hu, hvu⟩
        · simp at hvu
        · refine ⟨some u, ?_, ih u hvu⟩
          exact mem_gsupp_query A₂ g x u (hImp g x u (gsupp_query_inr_subset A₁ g x hu))

theorem compQFit_of_queriesIn {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {U : I.Tag → Prop} (A : AnsPred I) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (cm : Comp O I Γ t),
      QueriesIn U cm → ∀ (ρ : Env Γ), compQFit A (fun g _ => U g) cm ρ
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, hU, _ => hU
  | _, _, .bind c k, hU, ρ =>
    ⟨compQFit_of_queriesIn A c hU.1 ρ, fun x _ => compQFit_of_queriesIn A k hU.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, hU, ρ => by
    simp only [compQFit]
    split <;> [exact compQFit_of_queriesIn A c hU.1 ρ; exact compQFit_of_queriesIn A d hU.2 ρ]
  | _, _, .caseOpt e n s, hU, ρ => by
    simp only [compQFit]
    cases e.eval ρ <;> [exact compQFit_of_queriesIn A n hU.1 ρ;
      exact compQFit_of_queriesIn A s hU.2 (.cons _ ρ)]
  | _, _, .caseSum e l r, hU, ρ => by
    simp only [compQFit]
    cases e.eval ρ <;> [exact compQFit_of_queriesIn A l hU.1 (.cons _ ρ);
      exact compQFit_of_queriesIn A r hU.2 (.cons _ ρ)]
  | _, _, .iter _ _ body, hb, ρ =>
    fun _ _ a _ => compQFit_of_queriesIn A body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ =>
    fun x _ => compQFit_of_queriesIn A p hp (.cons x ρ)
  | _, _, .anyM _ _ p, hp, ρ =>
    fun x _ => compQFit_of_queriesIn A p hp (.cons x ρ)
  | _, _, .mapM _ _ f, hf, ρ =>
    fun x _ => compQFit_of_queriesIn A f hf (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, hp, ρ =>
    fun x _ => compQFit_of_queriesIn A p hp (.cons x ρ)
  | _, _, .foldM _ _ _ f, hf, ρ =>
    fun _ _ x _ acc _ => compQFit_of_queriesIn A f hf (.cons x (.cons acc ρ))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
