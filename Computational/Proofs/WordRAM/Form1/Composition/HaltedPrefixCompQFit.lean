/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (compQFit in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (adapterBaseMP / X25519Pt in witness statements)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
-- proof-setup: allow-public-import (haltedPurePrefixRed2Guarded in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
-- proof-setup: allow-public-import (prefixNoSessQDom / prefixStage2QDom in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase

/-!
# Stage-1 & Stage-2 `compQFit` Closers for `#67` (`HaltedPrefixCompQFit`)

Untrusted, proofs only (`Computational/Proofs/`, standard Lean kernel foundations, zero option
raises). Establishes wire-query domain `compQFit` across all 6 phases of both
`Rp := haltedPurePrefixRed2Sat` and `Rp' := haltedPurePrefixRed2Guarded`:

1. **Stage-1 `compQFit` (`prefixNoSessQDom`)**: `haltedPrefix_stage1_compQFit` and
   `haltedPrefixGuarded_stage1_compQFit` on `init`, `handlePre`, and `chDone` (for all `A` and `k`).
2. **Stage-2 `compQFit` (`prefixStage2QDom`)**: `haltedPrefix_stage2_compQFit` and
   `haltedPrefixGuarded_stage2_compQFit` on `resume`, `handlePost` (under `|enc t| ≤ nIO`), and
   `finish` (for all `A` and `k`).
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open MainSecurity (BitCodec RAMWordWindow)
open SignalPqxdh (HandshakeHdr Primitives QueryBudget Setup)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (E2EPureOp boolToParty e2eOps e2ePartneredInnerBytes e2eSig
  partyToBool)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open ReductionDsl (Comp Env Expr Iface Ops Sig TwoStageCostedReduction Ty Var atomicE2EOps
  atomicPureOps atomicSig e2eSessionTargetIface liftRen prefixCtxT smQT smQenc)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftEnv liftTy
  liftTy_denote_eq liftVal liftVal_heq wk1Comp wk1Ren)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl SampQTbl TEmbed guardQ liftC
  liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CanonQueries (compQFit_of_queriesIn)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (prefixNoSessQDom
  prefixStage2QDom)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (liftC_renameM
  qFree_castExpr queriesIn_isLeft_liftE reSampC_renameM renComp_eq_renameM wireEval_compUnInl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  liftPureRed2 prefixLiftIface prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl exprUnInl_eval)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionToQ)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compQFit_inlR_iff
  compQFit_lift1_wk1 compQFit_lift1_wk3 compQFit_lift2_wk2 compQFit_renameM_iff compQFit_wk1)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr lift1Comp liftE2EExpr
  liftE2EExpr_eval liftSessionComp liftSessionTag)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedTy
  prefixHandlePostHalted prefixHandlePreHalted_queries prefixKiStepHaltedC_queries prefixRedHalted)

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit

section CompQFitStage2

/-! ### §1. Generic `compQFit` Transport Across `compUnInl`, `liftE`, and `liftC` -/

private theorem compQFit_mono {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I)
    {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop} (hQ : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ c ρ → compQFit A Q₂ c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_mono A hQ c ρ h.1, fun x hx => compQFit_mono A hQ k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [compQFit] at h ⊢; split_ifs at h ⊢
      · exact compQFit_mono A hQ c ρ h
      · exact compQFit_mono A hQ d ρ h
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢; cases he : e.eval ρ with
      | none => rw [he] at h; exact compQFit_mono A hQ n ρ h
      | some x => rw [he] at h; exact compQFit_mono A hQ s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢; cases he : e.eval ρ with
      | inl x => rw [he] at h; exact compQFit_mono A hQ l (.cons x ρ) h
      | inr y => rw [he] at h; exact compQFit_mono A hQ r (.cons y ρ) h
  | _, _, .iter _ _ body, ρ, h =>
      fun j hj a ha => compQFit_mono A hQ body (.cons a ρ) (h j hj a ha)
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h
  | _, _, .mapM _ _ p, ρ, h | _, _, .consumeFirstM _ _ p _, ρ, h =>
      fun x hx => compQFit_mono A hQ p (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ f, ρ, h =>
      fun j hj x hx acc hacc => compQFit_mono A hQ f (.cons x (.cons acc ρ)) (h j hj x hx acc hacc)

private theorem compQFit_compUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp c) (ρ : Env Γ),
      compQFit A Q (compUnInl c h) ρ ↔ compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => Iff.rfl
  | _, _, .query _ e, h, ρ => by simp only [compUnInl, compQFit, exprUnInl_eval e h ρ]
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, compQFit, wireEval_compUnInl c h.1 ρ, compQFit_compUnInl A Q c h.1 ρ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        compQFit_compUnInl A Q k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval b h.1 ρ]
      cases b.eval ρ <;>
        simp [compQFit_compUnInl A Q c h.2.1 ρ, compQFit_compUnInl A Q d h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval e h.1 ρ]
      cases e.eval ρ with
      | none => exact compQFit_compUnInl A Q n h.2.1 ρ
      | some x => exact compQFit_compUnInl A Q s h.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval e h.1 ρ]
      cases e.eval ρ with
      | inl x => exact compQFit_compUnInl A Q l h.2.1 (.cons x ρ)
      | inr y => exact compQFit_compUnInl A Q r h.2.2 (.cons y ρ)
  | _, _, .iter _ e body, h, ρ => by
      have hb : (fun a => wireEval (compUnInl body h.2) (.cons a ρ)) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_compUnInl body h.2 (.cons a ρ)
      simp only [compUnInl, compQFit, exprUnInl_eval e h.1 ρ, hb]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        compQFit_compUnInl A Q body h.2 (.cons a ρ)
  | _, _, .findM _ l p, h, ρ | _, _, .anyM _ l p, h, ρ
  | _, _, .mapM _ l p, h, ρ | _, _, .consumeFirstM _ l p _, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval l h.1 ρ]
      exact forall₂_congr fun x _ => compQFit_compUnInl A Q _ _ (.cons x ρ)
  | _, _, .foldM _ l z f, h, ρ => by
      have hf : (fun x acc => wireEval (compUnInl f h.2.2) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_compUnInl f h.2.2 (.cons x (.cons acc ρ))
      simp only [compUnInl, compQFit, exprUnInl_eval l h.1 ρ, exprUnInl_eval z h.2.1 ρ, hf]
      exact forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall₂_congr fun acc _ => compQFit_compUnInl A Q f h.2.2 (.cons x (.cons acc ρ))

private theorem liftE_of_qFree {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (hqf : qFree tbl e = true) :
    liftE I₀ E₀ tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
      have hno : (tbl o).isSome = false := by
        dsimp only [qFree] at hqf; simpa using (Bool.and_eq_true_iff.mp hqf).1
      dsimp only [liftE]; simp only [hno, Bool.false_eq_true, ↓reduceDIte, guardQ, hqf, ↓reduceIte]
  | _ => dsimp only [liftE]; simp only [guardQ, hqf, ↓reduceIte]

private theorem compQFit_liftE {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    (A : AnsPred (withOpQ I₀ E₀ tbl stbl))
    (Q : ∀ g : (withOpQ I₀ E₀ tbl stbl).Tag, ((withOpQ I₀ E₀ tbl stbl).dom g).denote → Prop)
    (hInl : ∀ g₀ x, Q (.inl g₀) x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) :
    compQFit A Q (liftE I₀ E₀ tbl stbl e) ρ :=
  compQFit_mono A (fun g x hg => by rcases g with g₀ | g₁; exact hInl g₀ x; exact Bool.noConfusion hg)
    _ ρ (compQFit_of_queriesIn (withOpQ I₀ E₀ tbl stbl) _ ρ (queriesIn_isLeft_liftE I₀ E₀ tbl stbl e))

private theorem compQFit_liftC_of_queries_zero {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    (hStbl : ∀ s, (stbl s).isSome = false)
    (A : AnsPred (withOpQ I₀ E₀ tbl stbl))
    (Q : ∀ g : (withOpQ I₀ E₀ tbl stbl).Tag, ((withOpQ I₀ E₀ tbl stbl).dom g).denote → Prop)
    (hInl : ∀ g₀ x, Q (.inl g₀) x) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I₀ Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      ∀ ρ : Env Γ, compQFit A Q (liftC I₀ E₀ tbl stbl c) ρ
  | _, _, .ret e, _, ρ => compQFit_liftE I₀ E₀ tbl stbl A Q hInl e ρ
  | _, _, .sample s e, _, ρ => by
      dsimp only [liftC]; simp only [hStbl s, Bool.false_eq_true, ↓reduceDIte]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte]; trivial
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨compQFit_liftE I₀ E₀ tbl stbl A Q hInl e ρ, fun _ _ => trivial⟩
  | _, _, .query _ _, hq, _ => by simp [Comp.queries] at hq
  | _, _, .bind c k, hq, ρ => by
      simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
      exact ⟨compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl c hq.1 ρ,
        fun x _ => compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl k hq.2 (.cons x ρ)⟩
  | _, _, .ite b c d, hq, ρ => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
      have hc := compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl c hq.1 ρ
      have hd := compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl d hq.2 ρ
      dsimp only [liftC, Comp.wk1]
      by_cases hqf : qFree tbl b = true
      · simp only [hqf, ↓reduceIte]; dsimp only [compQFit]; split_ifs <;> assumption
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftE I₀ E₀ tbl stbl A Q hInl b ρ, fun bv _ => ?_⟩
        cases bv
        · simp only [compQFit, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte]
          exact (compQFit_wk1 (a := .bool) A Q _ false ρ).2 hd
        · simp only [compQFit, Expr.eval, Env.get, ↓reduceIte]
          exact (compQFit_wk1 (a := .bool) A Q _ true ρ).2 hc
  | _, _, .caseOpt e n s, hq, ρ => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
      have hn := compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl n hq.1 ρ
      have hs := fun x => compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl s hq.2 (.cons x ρ)
      dsimp only [liftC, Comp.wk1]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte]; dsimp only [compQFit]
        cases e.eval ρ with | none => exact hn | some x => exact hs x
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftE I₀ E₀ tbl stbl A Q hInl e ρ, fun ev _ => ?_⟩
        dsimp only [compQFit, Expr.eval, Env.get]; cases ev with
        | none => exact (compQFit_wk1 A Q _ _ ρ).2 hn
        | some x => exact (compQFit_lift1_wk1 A Q _ x _ ρ).2 (hs x)
  | _, _, .caseSum e l r, hq, ρ => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
      have hl := fun x => compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl l hq.1 (.cons x ρ)
      have hr := fun y => compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl r hq.2 (.cons y ρ)
      dsimp only [liftC, Comp.wk1]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte]; dsimp only [compQFit]
        cases e.eval ρ with | inl x => exact hl x | inr y => exact hr y
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftE I₀ E₀ tbl stbl A Q hInl e ρ, fun ev _ => ?_⟩
        dsimp only [compQFit, Expr.eval, Env.get]; cases ev with
        | inl x => exact (compQFit_lift1_wk1 A Q _ x _ ρ).2 (hl x)
        | inr y => exact (compQFit_lift1_wk1 A Q _ y _ ρ).2 (hr y)
  | _, _, .iter m e body, hq, ρ => by
      dsimp only [Comp.queries] at hq
      have hbody : ∀ j < m, ∀ a, compQFit A Q (liftC I₀ E₀ tbl stbl body) (.cons a ρ) :=
        fun j hj a => compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl body
          ((Nat.mul_eq_zero.mp hq).resolve_left (by omega)) (.cons a ρ)
      dsimp only [liftC]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte]; exact fun j hj a _ => hbody j hj a
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨compQFit_liftE I₀ E₀ tbl stbl A Q hInl e ρ, fun ev _ j hj a _ =>
          (compQFit_lift1_wk1 A Q _ a ev ρ).2 (hbody j hj a)⟩
  | _, _, .findM K l p, hq, ρ | _, _, .anyM K l p, hq, ρ | _, _, .mapM K l p, hq, ρ => by
      dsimp only [Comp.queries] at hq
      have hp : K ≠ 0 → ∀ x, compQFit A Q (liftC I₀ E₀ tbl stbl p) (.cons x ρ) :=
        fun hK x => compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl p
          ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ)
      dsimp only [liftC]
      by_cases hqf : qFree tbl l = true
      · simp only [hqf, ↓reduceIte]; intro x hx; exact hp (by intro h0; subst h0; simp at hx) x
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftE I₀ E₀ tbl stbl A Q hInl l ρ, fun lv _ x hx => ?_⟩
        exact (compQFit_lift1_wk1 A Q _ x lv ρ).2 (hp (by intro h0; subst h0; simp at hx) x)
  | _, _, .consumeFirstM K l p mk, hq, ρ => by
      dsimp only [Comp.queries] at hq
      have hp : K ≠ 0 → ∀ x, compQFit A Q (liftC I₀ E₀ tbl stbl p) (.cons x ρ) :=
        fun hK x => compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl p
          ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ)
      dsimp only [liftC]
      by_cases hqf : (qFree tbl l && qFree tbl mk) = true
      · simp only [hqf, ↓reduceIte]; intro x hx; exact hp (by intro h0; subst h0; simp at hx) x
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨compQFit_liftE I₀ E₀ tbl stbl A Q hInl l ρ,
          fun lv _ => ⟨fun x _ => ⟨(compQFit_lift1_wk1 A Q _ x lv ρ).2
              (compQFit_liftE I₀ E₀ tbl stbl A Q hInl mk (.cons x ρ)), fun _ _ => trivial⟩,
            fun mps _ => ⟨fun xp hxp => ⟨trivial, fun xv _ =>
              (compQFit_lift1_wk3 A Q _ xv xp mps lv ρ).2
                (hp (by intro h0; subst h0; simp at hxp) xv)⟩, fun _ _ => trivial⟩⟩⟩
  | _, _, .foldM K l z f, hq, ρ => by
      dsimp only [Comp.queries] at hq
      have hf : ∀ j < K, ∀ x acc, compQFit A Q (liftC I₀ E₀ tbl stbl f) (.cons x (.cons acc ρ)) :=
        fun j hj x acc => compQFit_liftC_of_queries_zero I₀ E₀ tbl stbl hStbl A Q hInl f
          ((Nat.mul_eq_zero.mp hq).resolve_left (by omega)) (.cons x (.cons acc ρ))
      dsimp only [liftC, Comp.wk1]
      by_cases hqf : (qFree tbl l && qFree tbl z) = true
      · simp only [hqf, ↓reduceIte]; exact fun j hj x _ acc _ => hf j hj x acc
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨compQFit_liftE I₀ E₀ tbl stbl A Q hInl l ρ, fun lv _ =>
          ⟨(compQFit_wk1 A Q _ lv ρ).2 (compQFit_liftE I₀ E₀ tbl stbl A Q hInl z ρ),
            fun zv _ j hj x _ acc _ => (compQFit_lift2_wk2 A Q _ x acc zv lv ρ).2 (hf j hj x acc)⟩⟩

/-! ### §2. Prefix Lift Definitions & Query-Domain Helpers -/

/-- Lifted op-as-query expression over `prefixLiftIface ℓ Pt MP w hw0` (prior to `compUnInl`),
encapsulating `Comp.inlR _ _ (liftE ...)` so `SessG` and `prefixLiftIface` stay unified. -/
@[expose] def liftPrefixE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (prefixLiftIface ℓ Pt MP w hw0) Γ t :=
  Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
    (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e)

/-- Lifted op-as-query + resampled computation over `prefixLiftIface ℓ Pt MP w hw0` (prior to
`compUnInl`), encapsulating `Comp.inlR _ _ (liftC ... (reSampC ...))`. -/
@[expose] def liftPrefixC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (prefixLiftIface ℓ Pt MP w hw0) Γ t :=
  Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
    (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c))

private theorem prefixStage2QDom_inl_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (g : {o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op //
      (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true})
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inl g))).denote) :
    prefixStage2QDom ℓ Pt MP w nIO hw0 (.inl (.inl g)) x := by
  intro sq hEq
  have h1 : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl g)) x =
      .inl ((Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2ePrimBij ℓ Pt (SessG ℓ) MP
        (e2eSessionTargetIfaceR ℓ Pt w hw0)).toP (.inl g) x) := rfl
  rw [h1] at hEq; exact nomatch hEq

private theorem prefixNoSessQDom_inl_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (g : {o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op //
      (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true})
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inl g))).denote) :
    prefixNoSessQDom ℓ Pt MP w hw0 (.inl (.inl g)) x := by
  intro sq hEq
  have h1 : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl g)) x =
      .inl ((Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2ePrimBij ℓ Pt (SessG ℓ) MP
        (e2eSessionTargetIfaceR ℓ Pt w hw0)).toP (.inl g) x) := rfl
  rw [h1] at hEq; exact nomatch hEq

private theorem prefixStage2QDom_inl_inr_inr {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (gS : (e2eSessionTargetIface ℓ Pt).Tag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom gS).denote)
    (hlen : (BitCodec.encode (e2eSessionToQ ℓ Pt gS x)).length ≤ nIO) :
    prefixStage2QDom ℓ Pt MP w nIO hw0 (.inl (.inr (.inr gS))) x := by
  intro sq hEq
  have h1 : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inr (.inr gS))) x =
      .inr (e2eSessionToQ ℓ Pt gS x) := rfl
  rw [h1] at hEq; cases Sum.inr.inj hEq; exact hlen

private theorem compQFit_liftPrefixC_of_queries_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop)
    (hInl : ∀ g₀ x, Q (.inl (.inl g₀)) x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) (ρ : Env Γ) :
    compQFit A Q (liftPrefixC MP w hw0 c) ρ :=
  (compQFit_inlR_iff _ (e2eRest ℓ Pt (SessG ℓ)) A Q _ ρ).2
    (compQFit_liftC_of_queries_zero (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (fun _ => rfl)
      (fun g x y => A (.inl g) x y) (fun g x => Q (.inl g) x) hInl
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)
      ((Computational.Proofs.WordRAM.Compile.ReSamp.queries_reSampC
        (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c).trans hq) ρ)

/-! ### §3. Session-Query Encoding Length & `filterSmQueryE` Bounds -/

private theorem encode_bytes_len (bs : Bytes) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      have hb : (BitCodec.encode b).length = 8 := List.length_ofFn
      change (true :: (BitCodec.encode b ++ BitCodec.encode tl)).length = 9 * (tl.length + 1) + 1
      simp only [List.length_cons, List.length_append, hb, ih]; omega

private theorem encode_party_len (p : Party) : (BitCodec.encode p).length = 1 := by
  cases p <;> rfl

private theorem encode_sess_dl_len {ℓ : ℕ} (p : Party) (c : Bytes) :
    (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (p, c))) : (SessG ℓ).Domain)).length =
      3 + 1 + (9 * c.length + 1) := by
  change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length = _
  simp only [List.length_cons, List.length_append, encode_party_len, encode_bytes_len]; omega

private theorem encode_sess_ij_len {ℓ : ℕ} (p : Party) (c : Bytes) :
    (BitCodec.encode (Sum.inl (Sum.inr (p, c)) : (SessG ℓ).Domain)).length =
      2 + 1 + (9 * c.length + 1) := by
  change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length = _
  simp only [List.length_cons, List.length_append, encode_party_len, encode_bytes_len]; omega

private theorem encode_sess_le_bh {S : Setup} {ℓ : ℕ} (i : ℕ) (sq : (SessG ℓ).Domain) :
    (BitCodec.encode sq).length ≤
      (BitCodec.encode (Sum.inr (i, sq) : (BhG S ℓ).Domain)).length := by
  change (BitCodec.encode sq).length ≤
    (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length
  simp only [List.length_cons, List.length_append]; omega

private theorem partneredInnerBytes_len_le {bobAcc : Bool} {regIdA : BitVec 32}
    {hdr : HandshakeHdr} {c inner : Bytes}
    (h : e2ePartneredInnerBytes bobAcc regIdA hdr c = some inner) :
    inner.length ≤ c.length := by
  unfold e2ePartneredInnerBytes at h
  rcases hdec :
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eDecodePreKeyMsg c with
    _ | m
  · cases bobAcc <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
    · rw [hdec] at h; cases h
    · cases c with
      | nil => cases hdec; cases h
      | cons hd tl =>
          dsimp only at h; split_ifs at h <;> rw [hdec] at h
          · cases h; exact Nat.le_succ _
          · cases h
  · cases bobAcc <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
    · rw [hdec] at h; dsimp only at h; split_ifs at h; cases h; exact List.length_take_le _ _
    · cases c with
      | nil => rw [hdec] at h; dsimp only at h; split_ifs at h; cases h; exact List.length_take_le _ _
      | cons hd tl =>
          dsimp only at h; split_ifs at h
          · rw [hdec] at h; dsimp only at h; split_ifs at h; cases h; exact List.length_take_le _ _
          · rw [hdec] at h; dsimp only at h; split_ifs at h; cases h; exact List.length_take_le _ _

private theorem parsePreKeyWire_len_le (ℓ : ℕ) {c : Bytes} {parsed : _}
    (h : E2EPureOp.eval ℓ .parsePreKeyWire c = some parsed) :
    parsed.2.2.length ≤ c.length := by
  dsimp only [E2EPureOp.eval] at h
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact List.length_take_le _ _

private theorem filterSmQueryE_some_len_le {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (dE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (imE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.smQT)
    (ρ : Env Γ) {sq : (SessG ℓ).Domain}
    (hsq : sqE.eval ρ = CryptoVerification.E2E.Costed.smQenc sq)
    {qVal : CryptoVerification.E2E.Costed.smQT.denote}
    (hFilt : (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE
      (S := S) (Pt := Pt) dE imE sqE).eval ρ = some qVal) :
    ∃ sq' : (SessG ℓ).Domain,
      qVal = CryptoVerification.E2E.Costed.smQenc sq' ∧
      (BitCodec.encode sq').length ≤ (BitCodec.encode sq).length := by
  rcases sq with (((qTr | qCh) | ⟨pDl, cDl⟩) | ⟨pIj, cIj⟩) | qCr
  · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, Option.some.injEq] at hFilt
    exact ⟨.inl (.inl (.inl (.inl qTr))), hFilt.symm, le_rfl⟩
  · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, Option.some.injEq] at hFilt
    exact ⟨.inl (.inl (.inl (.inr qCh))), hFilt.symm, le_rfl⟩
  · have hDl : ∀ (bOut : Bool) (cOut : Bytes), cOut.length ≤ cDl.length →
        qVal = Sum.inr (Sum.inr (Sum.inl (bOut, cOut))) →
        ∃ sq' : (SessG ℓ).Domain, qVal = CryptoVerification.E2E.Costed.smQenc sq' ∧
          (BitCodec.encode sq').length ≤
            (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (pDl, cDl))) : (SessG ℓ).Domain)).length :=
      fun bOut cOut hle hq => ⟨.inl (.inl (.inr (boolToParty bOut, cOut))),
        hq.trans (by cases bOut <;> rfl), by rw [encode_sess_dl_len, encode_sess_dl_len]; omega⟩
    cases pDl
    · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.filterDeliverE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.mkDeliverSmQE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_isSomeE,
        Computational.Proofs.E2E.Dsl.TablesHonest.eval_e2ePureOp,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc,
        partyToBool, Bool.false_eq_true, ↓reduceIte] at hFilt
      split_ifs at hFilt; simp only [Option.some.injEq] at hFilt
      exact hDl false cDl le_rfl hFilt.symm
    · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.filterDeliverE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.mkDeliverSmQE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_optMapE,
        Computational.Proofs.E2E.Dsl.TablesHonest.eval_e2ePureOp,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc,
        partyToBool, ↓reduceIte] at hFilt
      split_ifs at hFilt
      · dsimp only [E2EPureOp.eval] at hFilt
        rcases Option.map_eq_some_iff.mp hFilt with ⟨inner, hInner, hqEq⟩
        exact hDl true inner (partneredInnerBytes_len_le hInner) hqEq.symm
      · rcases hP : E2EPureOp.eval ℓ .parsePreKeyWire cDl with _ | parsed
        · rw [hP] at hFilt; simp only [Option.some.injEq] at hFilt
          exact hDl true cDl le_rfl hFilt.symm
        · rw [hP] at hFilt; dsimp only at hFilt; split_ifs at hFilt
          simp only [Option.some.injEq] at hFilt
          exact hDl true parsed.2.2 (parsePreKeyWire_len_le ℓ hP) hFilt.symm
  · have hIj : ∀ (bOut : Bool) (cOut : Bytes), cOut.length ≤ cIj.length →
        qVal = Sum.inr (Sum.inr (Sum.inr (Sum.inl (bOut, cOut)))) →
        ∃ sq' : (SessG ℓ).Domain, qVal = CryptoVerification.E2E.Costed.smQenc sq' ∧
          (BitCodec.encode sq').length ≤
            (BitCodec.encode (Sum.inl (Sum.inr (pIj, cIj)) : (SessG ℓ).Domain)).length :=
      fun bOut cOut hle hq => ⟨.inl (.inr (boolToParty bOut, cOut)),
        hq.trans (by cases bOut <;> rfl), by rw [encode_sess_ij_len, encode_sess_ij_len]; omega⟩
    cases pIj
    · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.filterInjectE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.mkInjectSmQE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eval_isSomeE,
        Computational.Proofs.E2E.Dsl.TablesHonest.eval_e2ePureOp,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc,
        partyToBool, Bool.false_eq_true, ↓reduceIte] at hFilt
      split_ifs at hFilt; simp only [Option.some.injEq] at hFilt
      exact hIj false cIj le_rfl hFilt.symm
    · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.filterInjectE,
        Computational.Proofs.E2E.Dsl.StartAndExtSm.mkInjectSmQE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
        Computational.Proofs.E2E.Dsl.TablesHonest.eval_e2ePureOp,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc,
        partyToBool, ↓reduceIte] at hFilt
      split_ifs at hFilt
      rcases hP : E2EPureOp.eval ℓ .parsePreKeyWire cIj with _ | parsed
      · rw [hP] at hFilt; simp only [Option.some.injEq] at hFilt
        exact hIj true cIj le_rfl hFilt.symm
      · rw [hP] at hFilt; dsimp only at hFilt; split_ifs at hFilt
        simp only [Option.some.injEq] at hFilt
        exact hIj true parsed.2.2 (parsePreKeyWire_len_le ℓ hP) hFilt.symm
  · simp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, Option.some.injEq] at hFilt
    exact ⟨.inr qCr, hFilt.symm, le_rfl⟩

/-! ### §4. Pure `liftE2EExpr` `qFree` & `extSmStepHaltedC` Stage-2 `compQFit` -/

private theorem qFree_modelRawTbl_liftE2EExpr_of_pure {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : ExprOps (fun o => Sum.isLeft o = true) e) :
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) e) = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      rcases o with p | _
      · dsimp only [liftE2EExpr]; rw [qFree_castExpr]
        have hNone : (modelRawTbl ℓ Pt (SessG ℓ) MP
            (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp
              (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
              (.inl p))).isSome = false := rfl
        dsimp only [qFree]; rw [hNone, Bool.not_false, Bool.true_and, qFree_castExpr]
        exact ih hp.2
      · exact Bool.noConfusion hp.1
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih
  | some a ih | len a ih | tconst a ih =>
      simp only [liftE2EExpr, qFree, ih hp]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
      simp only [liftE2EExpr, qFree, iha hp.1, ihb hp.2, Bool.and_self]
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      simp only [liftE2EExpr, qFree, iha hp.1, ihb hp.2.1, ihc hp.2.2, Bool.and_self]

set_option linter.unusedSimpArgs false in
private theorem exprOps_isLeft_hdrEqE {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (h1E h2E : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.hdrT)
    (hh1 : ExprOps (fun o => Sum.isLeft o = true) h1E)
    (hh2 : ExprOps (fun o => Sum.isLeft o = true) h2E) :
    ExprOps (fun o => Sum.isLeft o = true)
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.hdrEqE h1E h2E) := by
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.hdrEqE
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.optPu32EqE
  simp [Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrIkA,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrEkA,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrSpkId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrOpkId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrPqId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrKemCt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    ExprOps, hh1, hh2]

set_option linter.unusedSimpArgs false in
private theorem exprOps_isLeft_filterSmQueryE {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (dE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (imE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.smQT)
    (hd : ExprOps (fun o => Sum.isLeft o = true) dE)
    (him : ExprOps (fun o => Sum.isLeft o = true) imE)
    (hsq : ExprOps (fun o => Sum.isLeft o = true) sqE) :
    ExprOps (fun o => Sum.isLeft o = true)
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE
        (S := S) (Pt := Pt) dE imE sqE) := by
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE
    Computational.Proofs.E2E.Dsl.StartAndExtSm.filterDeliverE
    Computational.Proofs.E2E.Dsl.StartAndExtSm.filterInjectE
  simp [Computational.Proofs.E2E.Dsl.StartAndExtSm.mkDeliverSmQE,
    Computational.Proofs.E2E.Dsl.StartAndExtSm.mkInjectSmQE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, ExprOps, hd, him, hsq]
  exact ⟨exprOps_isLeft_hdrEqE _ _ trivial trivial, exprOps_isLeft_hdrEqE _ _ trivial trivial⟩

private theorem unlift_liftTy_val {ℓ : ℕ} {Pt : Type} {a : Ty (e2eSig ℓ)}
    (v : (liftTy (Pt := Pt) a).denote) :
    ∃ v0 : a.denote, v = liftVal (Pt := Pt) v0 :=
  ⟨cast (liftTy_denote_eq (Pt := Pt) a) v,
    eq_of_heq ((liftVal_heq _).trans (cast_heq _ v)).symm⟩

section LiftCStage2Helpers
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
  (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))

private abbrev pA : AnsPred (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)) :=
  fun g x y => A (.inl g) x y

private abbrev pQ : ∀ g : (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)).Tag,
    ((withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)).dom g).denote → Prop :=
  fun g x => prefixStage2QDom ℓ Pt MP w nIO hw0 (.inl g) x

private abbrev liftCStage2 {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t) :=
  liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)

private theorem pQ_inl (g₀ : _) (x : _) : pQ MP w nIO hw0 (.inl g₀) x :=
  prefixStage2QDom_inl_inl MP w nIO hw0 g₀ x

private theorem compQFit_liftPrefixC_iff {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t) (ρ : Env Γ) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 c) ρ ↔
      compQFit (pA MP w hw0 A) (pQ MP w nIO hw0) (liftCStage2 MP w hw0 c) ρ :=
  compQFit_inlR_iff _ (e2eRest ℓ Pt (SessG ℓ)) A (prefixStage2QDom ℓ Pt MP w nIO hw0)
    (liftCStage2 MP w hw0 c) ρ

private theorem compQFit_liftCStage2_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (c d : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t) (ρ : Env Γ)
    (hc : compQFit (pA MP w hw0 A) (pQ MP w nIO hw0) (liftCStage2 MP w hw0 c) ρ)
    (hd : compQFit (pA MP w hw0 A) (pQ MP w nIO hw0) (liftCStage2 MP w hw0 d) ρ) :
    compQFit (pA MP w hw0 A) (pQ MP w nIO hw0) (liftCStage2 MP w hw0 (.ite b c d)) ρ := by
  dsimp only [liftCStage2, reSampC, liftC, Comp.wk1]
  by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = true
  · simp only [hqf, ↓reduceIte]; dsimp only [compQFit]; split_ifs <;> assumption
  · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨compQFit_liftE _ _ _ _ _ _ (pQ_inl MP w nIO hw0) b ρ, fun bv _ => ?_⟩
    cases bv
    · simp only [compQFit, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte]
      exact (compQFit_wk1 (a := .bool) _ _ _ false ρ).2 hd
    · simp only [compQFit, Expr.eval, Env.get, ↓reduceIte]
      exact (compQFit_wk1 (a := .bool) _ _ _ true ρ).2 hc

private theorem compQFit_liftCStage2_caseSum_inl {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (a :: Γ) t)
    (r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (b :: Γ) t)
    (ρ : Env Γ) {x : a.denote} (hEv : e.eval ρ = .inl x)
    (hl : compQFit (pA MP w hw0 A) (pQ MP w nIO hw0) (liftCStage2 MP w hw0 l) (.cons x ρ)) :
    compQFit (pA MP w hw0 A) (pQ MP w nIO hw0) (liftCStage2 MP w hw0 (.caseSum e l r)) ρ := by
  dsimp only [liftCStage2, reSampC, liftC]; simp only [hqf, ↓reduceIte]
  dsimp only [compQFit]; rw [hEv]; exact hl

private theorem compQFit_liftCStage2_caseSum_inr {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (l : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (a :: Γ) t)
    (r : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (b :: Γ) t)
    (ρ : Env Γ) {y : b.denote} (hEv : e.eval ρ = .inr y)
    (hr : compQFit (pA MP w hw0 A) (pQ MP w nIO hw0) (liftCStage2 MP w hw0 r) (.cons y ρ)) :
    compQFit (pA MP w hw0 A) (pQ MP w nIO hw0) (liftCStage2 MP w hw0 (.caseSum e l r)) ρ := by
  dsimp only [liftCStage2, reSampC, liftC]; simp only [hqf, ↓reduceIte]
  dsimp only [compQFit]; rw [hEv]; exact hr

private theorem compQFit_liftCStage2_queryVar0_bind_ret {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (gS : (e2eSessionTargetIface ℓ Pt).Tag)
    (eRet : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      ((e2eSessionTargetIface ℓ Pt).cod gS :: (e2eSessionTargetIface ℓ Pt).dom gS :: Γ) t)
    (x : ((e2eSessionTargetIface ℓ Pt).dom gS).denote) (ρ : Env Γ)
    (hlen : (BitCodec.encode (e2eSessionToQ ℓ Pt gS x)).length ≤ nIO) :
    compQFit (pA MP w hw0 A) (pQ MP w nIO hw0)
      (liftCStage2 MP w hw0 (.bind (.query gS (.var .zero)) (.ret eRet))) (.cons x ρ) :=
  ⟨prefixStage2QDom_inl_inr_inr MP w nIO hw0 gS x hlen,
    fun _ _ => compQFit_liftE _ _ _ _ _ _ (pQ_inl MP w nIO hw0) eRet _⟩

private theorem compQFit_forwardExtSmC {Γ : List (Ty (e2eSig ℓ))}
    (sqE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) sqE) = true)
    (ρ₀ : Env Γ) {sq' : (SessG ℓ).Domain}
    (hsq' : sqE.eval ρ₀ = CryptoVerification.E2E.Costed.smQenc sq')
    (hLen : (BitCodec.encode sq').length ≤ nIO) :
    compQFit (pA MP w hw0 A) (pQ MP w nIO hw0)
      (liftCStage2 MP w hw0
        (liftSessionComp (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSm.forwardExtSmC sqE)))
      (liftEnv (Pt := Pt) ρ₀) := by
  have hEval : (liftE2EExpr (Pt := Pt) sqE).eval (liftEnv (Pt := Pt) ρ₀) =
      liftVal (Pt := Pt) (CryptoVerification.E2E.Costed.smQenc sq') :=
    (liftE2EExpr_eval sqE ρ₀).trans (congrArg _ hsq')
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.forwardExtSmC
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseSumV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, liftSessionComp, castComp, castExpr,
    liftSessionTag]
  rcases sq' with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · exact compQFit_liftCStage2_caseSum_inl MP w nIO hw0 A _ hqf _ _ _ hEval
      (compQFit_liftCStage2_queryVar0_bind_ret MP w nIO hw0 A .tr _ _ _ (by cases p <;> cases r <;> exact hLen))
  · exact compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ hqf _ _ _ hEval
      (compQFit_liftCStage2_caseSum_inl MP w nIO hw0 A _ rfl _ _ _ rfl
        (compQFit_liftCStage2_queryVar0_bind_ret MP w nIO hw0 A .ch _ _ _ (by cases p <;> cases r <;> exact hLen)))
  · exact compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ hqf _ _ _ hEval
      (compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ rfl _ _ _ rfl
        (compQFit_liftCStage2_caseSum_inl MP w nIO hw0 A _ rfl _ _ _ rfl
          (compQFit_liftCStage2_queryVar0_bind_ret MP w nIO hw0 A .dl _ _ _ (by cases p <;> exact hLen))))
  · exact compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ hqf _ _ _ hEval
      (compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ rfl _ _ _ rfl
        (compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ rfl _ _ _ rfl
          (compQFit_liftCStage2_caseSum_inl MP w nIO hw0 A _ rfl _ _ _ rfl
            (compQFit_liftCStage2_queryVar0_bind_ret MP w nIO hw0 A .ij _ _ _ (by cases p <;> exact hLen)))))
  · exact compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ hqf _ _ _ hEval
      (compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ rfl _ _ _ rfl
        (compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ rfl _ _ _ rfl
          (compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ rfl _ _ _ rfl
            (compQFit_liftCStage2_queryVar0_bind_ret MP w nIO hw0 A .cr _ _ _ (by cases p <;> exact hLen)))))

/-- Opaque `e2eSig ℓ`-level predicate wrapping `compQFit` after `liftCStage2` so stepping through
`e2eSig ℓ` subprograms never normalizes `@[reducible] liftTy` on `e2eDrvStateTy S ℓ`. -/
private def SessQFit {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t) (ρ : Env Γ) : Prop :=
  compQFit (pA MP w hw0 A) (pQ MP w nIO hw0)
    (liftCStage2 MP w hw0 (liftSessionComp (Pt := Pt) c)) (liftEnv (Pt := Pt) ρ)

private theorem sessQFit_ret {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t} {ρ : Env Γ} :
    SessQFit MP w nIO hw0 A (.ret e) ρ :=
  compQFit_liftE _ _ _ _ _ _ (pQ_inl MP w nIO hw0) (liftE2EExpr (Pt := Pt) e) (liftEnv (Pt := Pt) ρ)

private theorem sessQFit_bind_ret_pure {Γ : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {k : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (a :: Γ) t} {ρ : Env Γ}
    (hp : ExprOps (fun o => Sum.isLeft o = true) e)
    (hk : SessQFit MP w nIO hw0 A k (.cons (e.eval ρ) ρ)) :
    SessQFit MP w nIO hw0 A (.bind (.ret e) k) ρ := by
  unfold SessQFit at hk ⊢
  change compQFit (pA MP w hw0 A) (pQ MP w nIO hw0)
    (.bind (liftE _ _ _ _ (liftE2EExpr (Pt := Pt) e)) (liftCStage2 MP w hw0 (liftSessionComp (Pt := Pt) k)))
    (liftEnv (Pt := Pt) ρ)
  rw [liftE_of_qFree _ _ _ _ _ (qFree_modelRawTbl_liftE2EExpr_of_pure MP e hp)]
  dsimp only [compQFit, wireEval, Comp.eval]
  refine ⟨trivial, fun v hv => ?_⟩; cases mem_gsupp_pure hv; rw [liftE2EExpr_eval]; exact hk

private theorem sessQFit_bind_ret_right {Γ : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ a}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) t} {ρ : Env Γ}
    (hc : SessQFit MP w nIO hw0 A c ρ) : SessQFit MP w nIO hw0 A (.bind c (.ret e)) ρ :=
  ⟨hc, fun _ _ => compQFit_liftE _ _ _ _ _ _ (pQ_inl MP w nIO hw0) (liftE2EExpr (Pt := Pt) e) _⟩

private theorem sessQFit_ite {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {b : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    {c d : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t} {ρ : Env Γ}
    (hc : SessQFit MP w nIO hw0 A c ρ) (hd : SessQFit MP w nIO hw0 A d ρ) :
    SessQFit MP w nIO hw0 A (.ite b c d) ρ :=
  compQFit_liftCStage2_ite MP w nIO hw0 A (liftE2EExpr (Pt := Pt) b)
    (liftSessionComp (Pt := Pt) c) (liftSessionComp (Pt := Pt) d) (liftEnv (Pt := Pt) ρ) hc hd

private theorem sessQFit_caseOpt_any {Γ : List (Ty (e2eSig ℓ))} {u t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt u)}
    {n : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t}
    {s : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (u :: Γ) t} {ρ : Env Γ}
    (hn : SessQFit MP w nIO hw0 A n ρ)
    (hs : ∀ x : u.denote, SessQFit MP w nIO hw0 A s (.cons x ρ)) :
    SessQFit MP w nIO hw0 A (.caseOpt e n s) ρ := by
  unfold SessQFit at hn hs ⊢
  dsimp only [liftSessionComp, liftCStage2, reSampC, liftC, Comp.wk1]
  by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) e) = true
  · simp only [hqf, ↓reduceIte]; dsimp only [compQFit]
    cases (liftE2EExpr (Pt := Pt) e).eval (liftEnv (Pt := Pt) ρ) with
    | none => exact hn
    | some vL => obtain ⟨v0, rfl⟩ := unlift_liftTy_val vL; exact hs v0
  · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨compQFit_liftE _ _ _ _ _ _ (pQ_inl MP w nIO hw0) _ _, fun ev _ => ?_⟩
    dsimp only [compQFit, Expr.eval, Env.get]; cases ev with
    | none => exact (compQFit_wk1 _ _ _ _ _).2 hn
    | some vL => obtain ⟨v0, rfl⟩ := unlift_liftTy_val vL; exact (compQFit_lift1_wk1 _ _ _ _ _ _).2 (hs v0)

private theorem sessQFit_caseOpt_pure {Γ : List (Ty (e2eSig ℓ))} {u t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt u)}
    {n : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t}
    {s : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) (u :: Γ) t} {ρ : Env Γ}
    (hp : ExprOps (fun o => Sum.isLeft o = true) e)
    (hn : SessQFit MP w nIO hw0 A n ρ)
    (hs : ∀ x : u.denote, e.eval ρ = some x → SessQFit MP w nIO hw0 A s (.cons x ρ)) :
    SessQFit MP w nIO hw0 A (.caseOpt e n s) ρ := by
  unfold SessQFit at hn hs ⊢
  dsimp only [liftSessionComp, liftCStage2, reSampC, liftC]
  simp only [qFree_modelRawTbl_liftE2EExpr_of_pure MP e hp, ↓reduceIte]
  dsimp only [compQFit]; rw [liftE2EExpr_eval]
  rcases hEv0 : e.eval ρ with _ | x0
  · exact hn
  · exact hs x0 hEv0

private theorem compQFit_lift1Comp_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (e2eSig ℓ)}
    (xE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (liftTy (Pt := Pt) a))
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) xE = true)
    (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) [a] b)
    (ρ : Env Γ) {x0 : a.denote} (hx0 : xE.eval ρ = liftVal (Pt := Pt) x0)
    (hc : SessQFit MP w nIO hw0 A c (.cons x0 .nil)) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (lift1Comp (Pt := Pt) xE c)) ρ := by
  rw [compQFit_liftPrefixC_iff]
  unfold SessQFit at hc; unfold lift1Comp
  change compQFit (pA MP w hw0 A) (pQ MP w nIO hw0)
    (.bind (liftE _ _ _ _ xE) (liftCStage2 MP w hw0 (wk1Comp (liftSessionComp (Pt := Pt) c)))) ρ
  rw [liftE_of_qFree _ _ _ _ _ hqf]
  dsimp only [compQFit, wireEval, Comp.eval]
  refine ⟨trivial, fun v hv => ?_⟩; cases mem_gsupp_pure hv; rw [hx0]
  have hLiftRen :
      liftCStage2 MP w hw0 (Comp.renameM (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v) (liftSessionComp (Pt := Pt) c)) =
      Comp.renameM (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v) (liftCStage2 MP w hw0 (liftSessionComp (Pt := Pt) c)) :=
    (congrArg (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))
      (reSampC_renameM (e2eSessionReSampFn ℓ Pt w hw0) (liftSessionComp (Pt := Pt) c)
        (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v) :
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
          (Comp.renameM (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v) (liftSessionComp (Pt := Pt) c)) :
          Comp _ (e2eSessionTargetIfaceR ℓ Pt w hw0) (liftTy (Pt := Pt) a :: Γ) (liftTy (Pt := Pt) b)) = _)).trans
      (liftC_renameM (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (liftSessionComp (Pt := Pt) c))
        (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v))
  unfold wk1Comp; rw [renComp_eq_renameM wk1Ren, hLiftRen]
  exact (compQFit_renameM_iff (pA MP w hw0 A) (pQ MP w nIO hw0) (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v) _
    (fun _ v => by cases v with | zero => rfl | succ w => nomatch w)).2 hc

private theorem sessQFit_forwardExtSmC {Γ : List (Ty (e2eSig ℓ))}
    (sqE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (hp : ExprOps (fun o => Sum.isLeft o = true) sqE) (ρ : Env Γ) {sq : (SessG ℓ).Domain}
    (hsq : sqE.eval ρ = CryptoVerification.E2E.Costed.smQenc sq)
    (hLen : (BitCodec.encode sq).length ≤ nIO) :
    SessQFit MP w nIO hw0 A (Computational.Proofs.E2E.Dsl.StartAndExtSm.forwardExtSmC sqE) ρ :=
  compQFit_forwardExtSmC MP w nIO hw0 A sqE (qFree_modelRawTbl_liftE2EExpr_of_pure MP sqE hp) ρ hsq hLen

end LiftCStage2Helpers

attribute [local irreducible] SessQFit

private theorem sessQFit_extSmStepC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qStart nCorr nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))
    (sqE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (hk : ExprOps (fun o => Sum.isLeft o = true) kE)
    (hσ : ExprOps (fun o => Sum.isLeft o = true) σE)
    (hsqp : ExprOps (fun o => Sum.isLeft o = true) sqE)
    (ρ : Env Γ) {sq : (SessG ℓ).Domain}
    (hsq : sqE.eval ρ = CryptoVerification.E2E.Costed.smQenc sq)
    (hLen : (BitCodec.encode sq).length ≤ nIO) :
    SessQFit MP w nIO hw0 A
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.extSmStepC qStart nCorr nPrins kE σE sqE) ρ := by
  apply sessQFit_bind_ret_pure MP w nIO hw0 A
  · exact ⟨hk, hσ, hsqp⟩
  · apply sessQFit_ite MP w nIO hw0 A (sessQFit_ret MP w nIO hw0 A)
    apply sessQFit_caseOpt_any MP w nIO hw0 A (sessQFit_ret MP w nIO hw0 A)
    intro d0
    apply sessQFit_caseOpt_any MP w nIO hw0 A (sessQFit_ret MP w nIO hw0 A)
    intro im0
    apply sessQFit_ite MP w nIO hw0 A (sessQFit_ret MP w nIO hw0 A)
    apply sessQFit_caseOpt_pure MP w nIO hw0 A
    · exact exprOps_isLeft_filterSmQueryE _ _ _ trivial trivial trivial
    · exact sessQFit_ret MP w nIO hw0 A
    · intro qVal0 hFilt0
      have hsq2 : (Expr.snd (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.snd (.var (.succ (.succ .zero))))).eval
          (.cons im0 (.cons d0 (.cons ((Expr.pair kE (.pair σE sqE)).eval ρ) ρ))) =
          CryptoVerification.E2E.Costed.smQenc sq := hsq
      obtain ⟨sq', hsq'Eq, hsq'Len⟩ := filterSmQueryE_some_len_le
        (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero))))) _ hsq2 hFilt0
      exact sessQFit_bind_ret_right MP w nIO hw0 A
        (sessQFit_forwardExtSmC MP w nIO hw0 A (.var .zero) (by dsimp [ExprOps]) _ hsq'Eq
          (hsq'Len.trans hLen))

private theorem compQFit_extSmStepHaltedC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b₀ : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (sqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (smQT (ℓ := ℓ) (Pt := Pt)))
    (hqfArg : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair kE (.pair σE sqE)) = true)
    (ρ : Env Γ) {sq : (SessG ℓ).Domain}
    (hsq : sqE.eval ρ = smQenc (ℓ := ℓ) (Pt := Pt) sq)
    (hLen : (BitCodec.encode sq).length ≤ nIO) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (extSmStepHaltedC b₀ qStart kE σE sqE)) ρ := by
  obtain ⟨σ0, hσ0⟩ := unlift_liftTy_val (a :=
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (σE.eval ρ)
  have hsqLift : liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.smQT)
      (CryptoVerification.E2E.Costed.smQenc sq) = smQenc (ℓ := ℓ) (Pt := Pt) sq :=
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.liftVal_smQenc_eq sq
  have hvEq : (Expr.pair kE (.pair σE sqE)).eval ρ =
      liftVal (Pt := Pt) (t := .prod .nat
        (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
          CryptoVerification.E2E.Costed.smQT))
        (kE.eval ρ, (σ0, CryptoVerification.E2E.Costed.smQenc sq)) := by
    dsimp only [Expr.eval]; rw [hσ0, hsq, ← hsqLift]; rfl
  exact compQFit_lift1Comp_pure
    (a := .prod .nat
      (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        CryptoVerification.E2E.Costed.smQT))
    MP w nIO hw0 A (.pair kE (.pair σE sqE)) hqfArg _ ρ hvEq
    (sessQFit_extSmStepC MP w nIO hw0 A qStart b₀.q_total b₀.q_total
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
      (by dsimp [Expr.v0, ExprOps]) (by dsimp [Expr.v0, ExprOps]) (by dsimp [Expr.v0, ExprOps])
      _ rfl hLen)

/-! ### §5. Reduction-Level Stage-1 & Stage-2 `compQFit` Theorems -/

private theorem compQFit_double_unInl {S₀ : Sig} {O₁ O₂ O₃ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum (Ops.sum O₁ O₂) O₃) I Γ t)
    (h₁ : CompOps IsInlOp c) (h₂ : CompOps IsInlOp (compUnInl c h₁)) (ρ : Env Γ)
    (h : compQFit A Q c ρ) :
    compQFit A Q (compUnInl (compUnInl c h₁) h₂) ρ :=
  (compQFit_compUnInl A Q _ h₂ ρ).2 ((compQFit_compUnInl A Q c h₁ ρ).2 h)

private def prefixSubsP {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :=
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 :=
    prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  { subs0 with
    promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
    promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
    promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
    promoteSlotKC_queries := fun _ {_} kE idxOptE σE w' =>
      subs0.promoteSlotKC_queries nInst kE idxOptE σE w' }

/-- Parametric Stage-2 `compQFit` proof over an opaque `subs : HaltedPrefixSubprograms ...` so
concrete subprogram ASTs are never unfolded during reduction-level unification. -/
private theorem compQFit_prefixRedHalted_stage2 {S : Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) {SessH : Type}
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (b_on : QueryBudget) (qStart qInst qep k0 : ℕ)
    (hExt : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
      (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ subs.drvTy)
      (sqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
        (smQT (ℓ := ℓ) (Pt := Pt))),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair kE (.pair σE sqE)) = true →
      ∀ (ρ : Env Γ) (sq : (SessG ℓ).Domain),
      sqE.eval ρ = smQenc (ℓ := ℓ) (Pt := Pt) sq →
      (BitCodec.encode sq).length ≤ nIO →
      compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
        (liftPrefixC MP w hw0 (subs.extSmStepC b_on qStart kE σE sqE)) ρ) :
    let Rp := liftPureRed2 MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixRedHalted subs b_on qStart qInst qep k0)))
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_dom₂ := prefixStage2QDom ℓ Pt MP w nIO hw0
    (∀ (s : Rp.σ.denote) (pv : Rp.π.denote) (y : Bool),
      compQFit A Q_dom₂ Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      (BitCodec.encode t).length ≤ nIO →
      compQFit A Q_dom₂ Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut y : Bool),
      compQFit A Q_dom₂ Rp.finish (.cons s (.cons bOut (.cons y .nil)))) := by
  intro Rp Cd Q_dom₂
  have hQ0 : ∀ {Γ t} (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      ∀ ρ, compQFit A Q_dom₂ (liftPrefixC MP w hw0 c) ρ :=
    fun c hq ρ => compQFit_liftPrefixC_of_queries_zero MP w hw0 A Q_dom₂
      (prefixStage2QDom_inl_inl MP w nIO hw0) c hq ρ
  refine ⟨fun s pv y => compQFit_double_unInl A Q_dom₂ _ _ _ _ (hQ0 _ rfl _),
    fun t s ht => compQFit_double_unInl A Q_dom₂ _ _ _ _ ?_,
    fun s bOut y => compQFit_double_unInl A Q_dom₂ _ _ _ _
      (hQ0 _ (subs.finishPrefixC_queries b_on qStart (.fst .v0) .v1 .v2 (fun _ => 1)) _)⟩
  let s0 : (drvHaltedTy subs).denote := s
  change compQFit A Q_dom₂
    (liftPrefixC MP w hw0 (prefixHandlePostHalted subs b_on qStart qInst qep k0))
    (.cons s0 (.cons (Cd.qenc t) .nil))
  rw [compQFit_liftPrefixC_iff]
  unfold prefixHandlePostHalted
  rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
  · refine compQFit_liftCStage2_caseSum_inl MP w nIO hw0 A _ rfl _ _ _ rfl
      (compQFit_liftCStage2_caseSum_inl MP w nIO hw0 A _ rfl _ _ _ rfl ?_)
    exact (compQFit_liftPrefixC_iff MP w nIO hw0 A _ _).1
      (hQ0 _ (prefixKiStepHaltedC_queries subs b_on _ _ (fun _ => 1)) _)
  · refine compQFit_liftCStage2_caseSum_inl MP w nIO hw0 A _ rfl _ _ _ rfl
      (compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ rfl _ _ _ rfl ?_)
    exact ⟨(compQFit_liftPrefixC_iff MP w nIO hw0 A _ _).1
        (hQ0 _ (subs.localStartHaltedC_queries b_on qStart false _ _ (fun _ => 1)) _),
      fun _ _ => compQFit_liftE _ _ _ _ _ _ (pQ_inl MP w nIO hw0) _ _⟩
  · refine compQFit_liftCStage2_caseSum_inr MP w nIO hw0 A _ rfl _ _ _ rfl
      (compQFit_liftCStage2_ite MP w nIO hw0 A _ _ _ _ ?_ ?_)
    · exact ⟨(compQFit_liftPrefixC_iff MP w nIO hw0 A _ _).1
          (hExt (.nat k0) (.fst .v1) (.snd .v0) rfl _ sq rfl ((encode_sess_le_bh i sq).trans ht)),
        fun _ _ => compQFit_liftE _ _ _ _ _ _ (pQ_inl MP w nIO hw0) _ _⟩
    · exact ⟨(compQFit_liftPrefixC_iff MP w nIO hw0 A _ _).1
          (hQ0 _ (subs.haltedStepLocalSmC_queries b_on qStart qInst qep _ _ _ (fun _ => 1)) _),
        fun _ _ => compQFit_liftE _ _ _ _ _ _ (pQ_inl MP w nIO hw0) _ _⟩

/-- Every Stage-2 phase (`Rp.resume`, `Rp.handlePost`, `Rp.finish`) of
`Rp = haltedPurePrefixRed2Sat` satisfies `compQFit A (prefixStage2QDom ...)` whenever
`(BitCodec.encode t).length ≤ nIO`. -/
theorem haltedPrefix_stage2_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) :
    let nIO := sessionIOBound ℓ qep n
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_dom₂ := prefixStage2QDom ℓ Pt MP w nIO (hwPos hWin)
    (∀ (s : Rp.σ.denote) (pv : Rp.π.denote) (y : Bool),
      compQFit A Q_dom₂ Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      (BitCodec.encode t).length ≤ nIO →
      compQFit A Q_dom₂ Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut y : Bool),
      compQFit A Q_dom₂ Rp.finish (.cons s (.cons bOut (.cons y .nil)))) := by
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  exact compQFit_prefixRedHalted_stage2 MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
    (prefixSubsP S ℓ MP b qStart) b_on qStart qInst qep (min k nInst)
    (fun kE σE sqE hqfArg ρ sq hsq hLen =>
      compQFit_extSmStepHaltedC MP w (sessionIOBound ℓ qep n) (hwPos hWin) A b_on nInst
        kE σE sqE hqfArg ρ hsq hLen)

private theorem compQFit_prefixRedHalted_stage1 {S : Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) {SessH : Type}
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (b_on : QueryBudget) (qStart qInst qep k0 : ℕ) :
    let Rp := liftPureRed2 MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixRedHalted subs b_on qStart qInst qep k0)))
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_dom₁ := prefixNoSessQDom ℓ Pt MP w hw0
    compQFit A Q_dom₁ Rp.init (.cons () .nil) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      compQFit A Q_dom₁ Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut : Bool),
      compQFit A Q_dom₁ Rp.chDone (.cons s (.cons bOut .nil))) := by
  intro Rp Cd Q_dom₁
  have hQ0 : ∀ {Γ t} (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      ∀ ρ, compQFit A Q_dom₁ (liftPrefixC MP w hw0 c) ρ :=
    fun c hq ρ => compQFit_liftPrefixC_of_queries_zero MP w hw0 A Q_dom₁
      (prefixNoSessQDom_inl_inl MP w hw0) c hq ρ
  exact ⟨compQFit_double_unInl A Q_dom₁ _ _ _ _ (hQ0 _ rfl _),
    fun t s => compQFit_double_unInl A Q_dom₁ _ _ _ _
      (hQ0 _ (prefixHandlePreHalted_queries subs b_on qStart qInst qep k0 (fun _ => 1)) _),
    fun s bOut => compQFit_double_unInl A Q_dom₁ _ _ _ _ (hQ0 _ rfl _)⟩

/-- Every Stage-1 phase (`Rp.init`, `Rp.handlePre`, `Rp.chDone`) of
`Rp = haltedPurePrefixRed2Sat` satisfies `compQFit A (prefixNoSessQDom ...)`. -/
theorem haltedPrefix_stage1_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) :
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_dom₁ := prefixNoSessQDom ℓ Pt MP w (hwPos hWin)
    compQFit A Q_dom₁ Rp.init (.cons () .nil) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      compQFit A Q_dom₁ Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut : Bool),
      compQFit A Q_dom₁ Rp.chDone (.cons s (.cons bOut .nil))) := by
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  exact compQFit_prefixRedHalted_stage1 MP w (hwPos hWin) A (prefixSubsP S ℓ MP b qStart)
    b_on qStart qInst qep (min k nInst)

/-- `For`-style Stage-1 `compQFit` predicate so `haltedPurePrefixRed2Guarded` never sits inside
`∀` binders during elaboration. -/
@[expose] def PrefixStage1CompQFitFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (R : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) : Prop :=
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let Q_dom₁ := prefixNoSessQDom ℓ Pt MP w hw0
  compQFit A Q_dom₁ R.init (.cons () .nil) ∧
  (∀ (t : (BhG S ℓ).Domain) (s : R.σ.denote),
    compQFit A Q_dom₁ R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ (s : R.σ.denote) (bOut : Bool),
    compQFit A Q_dom₁ R.chDone (.cons s (.cons bOut .nil)))

/-- `For`-style Stage-2 `compQFit` predicate so `haltedPurePrefixRed2Guarded` never sits inside
`∀` binders during elaboration. -/
@[expose] def PrefixStage2CompQFitFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (R : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool) : Prop :=
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let Q_dom₂ := prefixStage2QDom ℓ Pt MP w nIO hw0
  (∀ (s : R.σ.denote) (pv : R.π.denote) (y : Bool),
    compQFit A Q_dom₂ R.resume (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ (t : (BhG S ℓ).Domain) (s : R.σ.denote),
    (BitCodec.encode t).length ≤ nIO →
    compQFit A Q_dom₂ R.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ (s : R.σ.denote) (bOut y : Bool),
    compQFit A Q_dom₂ R.finish (.cons s (.cons bOut (.cons y .nil))))

private theorem compQFit_guardPurePrefixRed2_stage1 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h : PrefixStage1CompQFitFor S ℓ MP w hw0 A Rp) :
    PrefixStage1CompQFitFor S ℓ MP w hw0 A (guardPurePrefixRed2 S ℓ w Rp) := by
  refine ⟨h.1, fun t s => ?_, h.2.2⟩
  dsimp only [guardPurePrefixRed2, compQFit]; split; exact h.2.1 t s; trivial

private theorem compQFit_guardPurePrefixRed2_stage2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (h : PrefixStage2CompQFitFor S ℓ MP w nIO hw0 A Rp) :
    PrefixStage2CompQFitFor S ℓ MP w nIO hw0 A (guardPurePrefixRed2 S ℓ w Rp) := by
  refine ⟨h.1, fun t s ht => ?_, h.2.2⟩
  dsimp only [guardPurePrefixRed2, compQFit]; split; exact h.2.1 t s ht; trivial

/-- Every Stage-1 phase (`Rp'.init`, `Rp'.handlePre`, `Rp'.chDone`) of
`Rp' = haltedPurePrefixRed2Guarded` satisfies `compQFit A (prefixNoSessQDom ...)`. -/
theorem haltedPrefixGuarded_stage1_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) :
    PrefixStage1CompQFitFor S ℓ MP w (hwPos hWin) A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :=
  compQFit_guardPurePrefixRed2_stage1 S ℓ MP w (hwPos hWin) A
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
    (haltedPrefix_stage1_compQFit S ℓ MP qep w hWin b qStart qDR qInst k A)

/-- Every Stage-2 phase (`Rp'.resume`, `Rp'.handlePost`, `Rp'.finish`) of
`Rp' = haltedPurePrefixRed2Guarded` satisfies `compQFit A (prefixStage2QDom ...)` whenever
`(BitCodec.encode t).length ≤ nIO`. -/
theorem haltedPrefixGuarded_stage2_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) :
    PrefixStage2CompQFitFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :=
  compQFit_guardPurePrefixRed2_stage2 S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
    (haltedPrefix_stage2_compQFit S ℓ MP qep w n hWin b qStart qDR qInst k A)

end CompQFitStage2

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
