/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import emptyE2EIface, liftCompEmpty, renComp, spqrRecvAtomicC appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import wkTop1CompH appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto -- proof-setup: allow-public-import candFinishIterC, chainSeedIterC, knownSeedDecryptAtomicFastC, parseRecvAtomicC appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State -- proof-setup: allow-public-import ghostAcceptC, modifyChainAcceptC appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost -- proof-setup: allow-public-import callSub1C appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK -- proof-setup: allow-public-import SessOK, envHd, envTl appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import sessQueryMaxF8 appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC, liftSessReE appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.LeafAllWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shared `compQFit` / `liftSessReC` Combinators
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open _root_.ReductionDsl (B BV256 Comp Env Expr GhostStT Iface Ops PK PlainT Sig Ty U64 Var
  atomicSessionOps atomicSig fig8CtT liftRen)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface liftCompEmpty
  renComp spqrRecvAtomicC wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  knownSeedBAtomicFastC knownSeedDecryptAtomicFastC parseRecvAtomicC parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eraseFirstNatC ghostAcceptC
  modifyChainAcceptC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C wkTop1Comp)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij liftC qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI queriesIn_reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_ite_qFree liftSessReC_renameM liftSessReE
  liftSessReE_of_qFree)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift

theorem queriesIn_dropSamplePtC_qfit {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c → QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h)
  | _, _, .ret _, _, _ => trivial
  | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨queriesIn_dropSamplePtC_qfit U c h.1 hc.1, queriesIn_dropSamplePtC_qfit U k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨queriesIn_dropSamplePtC_qfit U c h.1 hc.1, queriesIn_dropSamplePtC_qfit U d h.2 hc.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc | _, _, .consumeFirstM _ _ body _, h, hc
  | _, _, .foldM _ _ _ body, h, hc => queriesIn_dropSamplePtC_qfit U body h hc

private theorem exprOps_true' {S : Sig} {O : Ops S} : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps (fun _ => True) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => trivial
  | _, _, .op _ a => ⟨trivial, exprOps_true' a⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOps_true' a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => ⟨exprOps_true' a, exprOps_true' b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => ⟨exprOps_true' a, exprOps_true' b, exprOps_true' c⟩

private theorem compOps_true' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps (fun _ => True) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_true' e
  | _, _, .bind c k => ⟨compOps_true' c, compOps_true' k⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ⟨exprOps_true' b, compOps_true' c, compOps_true' d⟩
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      ⟨exprOps_true' e, compOps_true' body⟩
  | _, _, .consumeFirstM _ l p mk => ⟨exprOps_true' l, compOps_true' p, exprOps_true' mk⟩
  | _, _, .foldM _ l z f => ⟨exprOps_true' l, exprOps_true' z, compOps_true' f⟩

/-- **`compQFit` across `liftSessReC` from a static challenger-tag set.** -/
theorem compQFit_liftSessReC_of_queriesIn {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w) (hI : WireBij W I) (n_out : ℕ)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (V : I.Tag → Prop) (hV : ∀ g, V g → ∀ x, (BitCodec.encode (hI.toQ g x)).length ≤ n_out)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (hc : QueriesIn (I := withAtomicSmp I) V c) (ρ : Env Γ) :
    compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI n_out)
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ := by
  let U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop := fun g =>
    match g with
    | .inr (.inr g₀) => V g₀
    | _ => True
  have hlift : QueriesIn (I := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) U
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) :=
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.queriesIn_liftC (U := U) (fun _ _ => trivial) c
      (Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono
        (Q := fun o => ∀ (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true), U (Sum.inl ⟨o, h⟩))
        (fun _ _ _ => trivial) c (compOps_true' c)) hc
  have hdrop := queriesIn_dropSamplePtC_qfit (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    U _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c) hlift
  have hq : QueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) U
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) :=
    (queriesIn_reSampC _ U _).mpr hdrop
  refine Computational.Proofs.WordRAM.Form1.LeafAllWalk.compQFit_mono A ?_ _ ρ
    (Computational.Proofs.WordRAM.Compile.CanonQueries.compQFit_of_queriesIn _ (A := A) _ ρ hq)
  rintro (g | g | g) x hx
  · trivial
  · trivial
  · exact hV g hx x


/-! ## Shared `compQFit` / `liftSessReC` Combinators -/

theorem env_liftRen {S : Sig} {Γ Δ : List (Ty S)} {a : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

structure CQF {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) : Prop where
  out : compQFit A Q c ρ

theorem compQFit_congr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} {c₁ c₂ : Comp O I Γ t} (h : c₁ = c₂) {ρ : Env Γ}
    (hq : compQFit A Q c₂ ρ) : compQFit A Q c₁ ρ :=
  h ▸ hq

theorem compQFit_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compQFit A Q (cm.renameM ξ) ρ' ↔ compQFit A Q cm ρ)
  | _, _, .ret _, _, _, _, _, _ => Iff.rfl
  | _, _, .sample _ _, _, _, _, _, _ => Iff.rfl
  | _, _, .query _ e, _, _, _, _, hξ => by
      dsimp only [Comp.renameM, compQFit]
      rw [Expr.renameM_eval e hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, wireEval_renameM c ξ ρ ρ' hξ, compQFit_renameM A Q c ξ ρ ρ' hξ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        compQFit_renameM A Q k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval b hξ]
      split_ifs
      · exact compQFit_renameM A Q c ξ ρ ρ' hξ
      · exact compQFit_renameM A Q d ξ ρ ρ' hξ
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | none => exact compQFit_renameM A Q n ξ ρ ρ' hξ
      | some x => exact compQFit_renameM A Q s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | inl x => exact compQFit_renameM A Q l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      | inr y => exact compQFit_renameM A Q r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hbW : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ, hbW]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        compQFit_renameM A Q body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .consumeFirstM _ l p _, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ]
      exact forall₂_congr fun x _ => compQFit_renameM A Q p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hfW : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hfW]
      exact forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall₂_congr fun acc _ =>
          compQFit_renameM A Q f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)

/-- Every `.query`-free `Comp` (`QueriesIn (fun _ => False) cm`) satisfies
`compQFit A (sessChalQDom hI N)` unconditionally after `liftSessReC`. -/
theorem liftSessReC_qfit_of_queriesIn_false {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (hno : QueriesIn (I := withAtomicSmp I) (fun _ => False) cm) (ρ : Env Γ) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 cm) ρ :=
  compQFit_liftSessReC_of_queriesIn C K Dh encPt encT decT lam hw0 hI N A (fun _ => False)
    (fun _ h => nomatch h) cm hno ρ

/-- Every lifted expression `liftSessReE … e` satisfies `compQFit` unconditionally at every `ρ`. -/
theorem liftSessReE_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) (ρ : Env Γ) : compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReE C K Dh encPt encT decT lam I hw0 e) ρ :=
  liftSessReC_qfit_of_queriesIn_false hI A (.ret e) trivial ρ

/-- Zero-unfolding transport of `QueriesIn (fun _ => False)` on an abstract `c` from
`fig8SmIfaceDF ℓ Pt` to `withAtomicSmp (fig8SmIfaceDF ℓ Pt)`. -/

theorem sessOK_qFree_with_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop} {B : ℕ}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a}
    (hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true)
    (h : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e) Q B) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e)
      (fun ρ v => Q ρ v ∧ v = e.eval ρ) B where
  fits := h.fits
  post ρ hp hρ v hv := by
    refine ⟨h.post ρ hp hρ v hv, ?_⟩
    have heq : liftSessReE C K Dh encPt encT decT lam I hw0 e = .ret e :=
      liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hqf
    rw [heq] at hv
    cases mem_gsupp_pure hv
    rfl
  dyn := h.dyn

theorem queriesIn_false_renComp {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι}
    {I0 : Iface S0 T} {Γ₁ : List (Ty S0)} {t : Ty S0} (c : Comp O0 I0 Γ₁ t) :
    ∀ {Γ₂ : List (Ty S0)} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u),
      QueriesIn (fun _ => False) c → QueriesIn (fun _ => False) (renComp f c) := by
  induction c with
  | ret _ | sample _ _ => intro _ _ _; exact trivial
  | query _ _ => intro _ _ h; exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro _ _ h; exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      intro _ _ h; exact ih _ h

theorem queriesIn_false_liftCompEmpty {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List _} {t : _} (c : Comp _ (emptyE2EIface I') Γ t),
      QueriesIn (fun _ => False)
        (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I' := I') c)
  | _, _, .ret _ => trivial
  | _, _, .sample s _ => s.elim
  | _, _, .query g _ => g.elim
  | _, _, .bind c k => ⟨queriesIn_false_liftCompEmpty c, queriesIn_false_liftCompEmpty k⟩
  | _, _, .ite _ c d => ⟨queriesIn_false_liftCompEmpty c, queriesIn_false_liftCompEmpty d⟩
  | _, _, .caseOpt _ n s => ⟨queriesIn_false_liftCompEmpty n, queriesIn_false_liftCompEmpty s⟩
  | _, _, .caseSum _ l r => ⟨queriesIn_false_liftCompEmpty l, queriesIn_false_liftCompEmpty r⟩
  | _, _, .iter _ _ body
  | _, _, .findM _ _ body
  | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _
  | _, _, .foldM _ _ _ body => queriesIn_false_liftCompEmpty body

theorem queriesIn_false_spqrRecvAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T) {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod (B 32) (B 32))) :
    QueriesIn (fun _ => False)
      (spqrRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' inpE) := by
  dsimp only [spqrRecvAtomicC, wk1Comp, QueriesIn]
  exact ⟨trivial, queriesIn_false_renComp _ _ (queriesIn_false_liftCompEmpty _)⟩

theorem queriesIn_false_parseRecvAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (pqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    (wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)) : QueriesIn (fun _ => False)
      (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' idA idB Bc qBE pqE wE) := by
  dsimp only [parseRecvAtomicC, parseRecvRawAtomicC, QueriesIn]
  exact ⟨trivial, trivial, trivial, trivial, queriesIn_false_spqrRecvAtomicC I' _, trivial⟩

theorem queriesIn_false_chainSeedIterC {ℓ Kc : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kd : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod BV256 .nat)) :
    QueriesIn (fun _ => False)
      (chainSeedIterC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' Kc kd) := by
  dsimp only [chainSeedIterC, QueriesIn]
  exact ⟨trivial, trivial⟩

theorem queriesIn_false_candFinishIterC {ℓ Kc : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T) {Γ : List (Ty (atomicSig ℓ Pt))}
    (candOptE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ _) : QueriesIn (fun _ => False)
      (candFinishIterC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' Kc candOptE) := by
  dsimp only [candFinishIterC, QueriesIn]
  exact ⟨trivial, trivial, queriesIn_false_chainSeedIterC I' _, trivial⟩

theorem queriesIn_false_knownSeedDecryptAtomicFastC {ℓ L Kc B_cap : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (snapsE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ _)
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (tE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat)
    (wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    (c'E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    QueriesIn (fun _ => False)
      (knownSeedDecryptAtomicFastC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L Kc B_cap I' snapsE qBE tE wE c'E) := by
  dsimp only [knownSeedDecryptAtomicFastC, knownSeedBAtomicFastC, QueriesIn]
  exact ⟨trivial, queriesIn_false_candFinishIterC I' _, trivial⟩


theorem queriesIn_false_ghostAcceptC {ℓ : ℕ} {Pt : Type}
    {O' : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (gE : Expr O' Γ (ghostChainT ℓ Pt)) (iE : Expr O' Γ .nat) :
    QueriesIn (fun _ => False) (ghostAcceptC I' gE iE) := by
  dsimp only [ghostAcceptC, eraseFirstNatC, QueriesIn]
  exact ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩

theorem queriesIn_false_modifyChainAcceptC {ℓ : ℕ} {Pt : Type}
    {O' : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    {Γ : List (Ty (atomicSig ℓ Pt))} (csE : Expr O' Γ (.list (ghostChainT ℓ Pt))) (ciE iE : Expr O' Γ .nat) :
    QueriesIn (fun _ => False) (modifyChainAcceptC I' csE ciE iE) := by
  dsimp only [modifyChainAcceptC, QueriesIn]
  exact ⟨trivial, queriesIn_false_ghostAcceptC I' _ _, trivial⟩


theorem dropSamplePtC_eq_loc {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp O (withAtomicSmp J) Γ t} (hc : c₁ = c₂)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by
  subst hc; rfl

theorem dropSamplePtC_renameM_loc {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, _, ξ, .bind c k, _, _ =>
      congrArg₂ Comp.bind (dropSamplePtC_renameM_loc ξ c _ _) (dropSamplePtC_renameM_loc (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, _, _ =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (dropSamplePtC_renameM_loc ξ c _ _) (dropSamplePtC_renameM_loc ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, _, _ =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ)) (dropSamplePtC_renameM_loc ξ n _ _)
        (dropSamplePtC_renameM_loc (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, _, _ =>
      congrArg₂ (Comp.caseSum (e.renameM ξ)) (dropSamplePtC_renameM_loc (liftRen ξ) l _ _)
        (dropSamplePtC_renameM_loc (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e body, _, _ =>
      congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_renameM_loc (liftRen ξ) body _ _)
  | _, _, _, ξ, .findM K l p, _, _ =>
      congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_renameM_loc (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, _, _ =>
      congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_renameM_loc (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, _, _ =>
      congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_renameM_loc (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, _, _ =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (dropSamplePtC_renameM_loc (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, _, _ =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (dropSamplePtC_renameM_loc (liftRen (liftRen ξ)) f _ _)

theorem noSamp_renameM_loc {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (bad : J.smp.Samp → Bool) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O J Γ t),
      noSamp bad (c.renameM ξ) = noSamp bad c
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k => by
      dsimp only [Comp.renameM, noSamp]
      rw [noSamp_renameM_loc bad ξ c, noSamp_renameM_loc bad (liftRen ξ) k]
  | _, _, _, ξ, .ite _ c d => by
      dsimp only [Comp.renameM, noSamp]
      rw [noSamp_renameM_loc bad ξ c, noSamp_renameM_loc bad ξ d]
  | _, _, _, ξ, .caseOpt _ n s => by
      dsimp only [Comp.renameM, noSamp]
      rw [noSamp_renameM_loc bad ξ n, noSamp_renameM_loc bad (liftRen ξ) s]
  | _, _, _, ξ, .caseSum _ l r => by
      dsimp only [Comp.renameM, noSamp]
      rw [noSamp_renameM_loc bad (liftRen ξ) l, noSamp_renameM_loc bad (liftRen ξ) r]
  | _, _, _, ξ, .iter _ _ body | _, _, _, ξ, .findM _ _ body | _, _, _, ξ, .anyM _ _ body
  | _, _, _, ξ, .mapM _ _ body | _, _, _, ξ, .consumeFirstM _ _ body _ =>
      noSamp_renameM_loc bad (liftRen ξ) body
  | _, _, _, ξ, .foldM _ _ _ f =>
      noSamp_renameM_loc bad (liftRen (liftRen ξ)) f

theorem reSampC_renameM_loc {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : (s : I.smp.Samp) → (I.smp.sDom s).denote → ProbComp (I.smp.sTy s).denote) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (reSampC_renameM_loc f ξ c) (reSampC_renameM_loc f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM_loc f ξ c) (reSampC_renameM_loc f ξ d)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ)) (reSampC_renameM_loc f ξ n) (reSampC_renameM_loc f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum (e.renameM ξ))
        (reSampC_renameM_loc f (liftRen ξ) l) (reSampC_renameM_loc f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e body =>
      congrArg (Comp.iter n (e.renameM ξ)) (reSampC_renameM_loc f (liftRen ξ) body)
  | _, _, _, ξ, .findM K l p =>
      congrArg (Comp.findM K (l.renameM ξ)) (reSampC_renameM_loc f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p =>
      congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_renameM_loc f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g =>
      congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_renameM_loc f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (reSampC_renameM_loc f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (reSampC_renameM_loc f (liftRen (liftRen ξ)) g)

theorem liftSessReC_bind_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ a}
    {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) t} {ρ : Env Γ}
    (hc : compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ)
    (hk : ∀ x ∈ gsupp (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      A (wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ),
      compQFit A
        (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) hI N)
        (liftSessReC C K Dh encPt encT decT lam I hw0 k) (.cons x ρ)) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.bind c k)) ρ :=
  compQFit_congr (liftSessReC_bind C K Dh encPt encT decT lam I hw0 c k) (And.intro hc hk)

theorem liftSessReC_bind_uncond_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ a}
    {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) t} {ρ : Env Γ}
    (hc : compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ)
    (hk : ∀ x : a.denote, compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 k) (.cons x ρ)) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.bind c k)) ρ :=
  liftSessReC_bind_qfit hI hc (fun x _ => hk x)

theorem liftSessReC_bind_sessOK_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Bc : ℕ}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ a}
    {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) t}
    (hc_ok : SessOK w (aEnc ℓ Pt) A WD P (liftSessReC C K Dh encPt encT decT lam I hw0 c) Qa Bc)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) (hc_qf : compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ)
    (hk : ∀ x : a.denote, Qa ρ x → ValFitsW w (aEnc ℓ Pt) a x → compQFit A
        (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) hI N)
        (liftSessReC C K Dh encPt encT decT lam I hw0 k) (.cons x ρ)) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.bind c k)) ρ :=
  liftSessReC_bind_qfit hI hc_qf fun x hx => hk x (hc_ok.post ρ hp hρ x hx) (hc_ok.valFitsW hp hρ hx)

theorem liftSessReC_ret_bind_qFree_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a}
    {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) t}
    (hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true) {ρ : Env Γ} (hk : compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 k) (.cons (e.eval ρ) ρ)) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.bind (.ret e) k)) ρ := by
  refine liftSessReC_bind_qfit hI (liftSessReE_qfit hI A e ρ) fun v hv => ?_
  have heq : liftSessReC C K Dh encPt encT decT lam I hw0 (.ret e) = .ret e :=
    liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hqf
  rw [heq] at hv
  cases mem_gsupp_pure hv
  exact hk

theorem liftSessReC_caseOpt_qFree_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a)}
    {n : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) t}
    (hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true) {ρ : Env Γ}
    (hn : e.eval ρ = none → compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 n) ρ)
    (hs : ∀ x, e.eval ρ = some x → compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 s) (.cons x ρ)) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) ρ := by
  refine compQFit_congr (liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam I hw0 e n s hqf) ?_
  dsimp only [compQFit]
  cases hx : e.eval ρ with
  | none => exact hn hx
  | some x => exact hs x hx

theorem liftSessReC_ite_qfit_uncond {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t} {ρ : Env Γ}
    (hc : compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ)
    (hd : compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 d) ρ) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) ρ := by
  let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI N
  by_cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) b = true
  · refine compQFit_congr (liftSessReC_ite_qFree C K Dh encPt encT decT lam I hw0 b c d hq) ?_
    dsimp only [compQFit]
    split_ifs
    · exact hc
    · exact hd
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) b = false :=
      Bool.eq_false_iff.mpr hq
    let ξ : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let lc : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c
    let ld : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) d
    have hnsc : noSamp (J := J0) isSamplePt (lc.renameM ξ) = true :=
      (noSamp_renameM_loc (J := J0) isSamplePt ξ lc).trans
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c)
    have hnsd : noSamp (J := J0) isSamplePt (ld.renameM ξ) = true :=
      (noSamp_renameM_loc (J := J0) isSamplePt ξ ld).trans
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) d)
    have heq : liftSessReC C K Dh encPt encT decT lam I hw0 (.ite b c d) =
        .bind (liftSessReE C K Dh encPt encT decT lam I hw0 b)
          (.ite (.var .zero) ((liftSessReC C K Dh encPt encT decT lam I hw0 c).renameM ξ)
            ((liftSessReC C K Dh encPt encT decT lam I hw0 d).renameM ξ)) := by
      dsimp only [liftSessReE, liftSessReC]
      have h1 := dropSamplePtC_eq_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (c₁ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.ite b c d))
        (c₂ := .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.ret b))
          (.ite (.var .zero) (lc.renameM ξ) (ld.renameM ξ)))
        (by dsimp only [lc, ld, liftC, Comp.wk1, ξ]; rw [hqf]; rfl)
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ite b c d))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ret b),
           Bool.and_eq_true_iff.mpr ⟨hnsc, hnsd⟩⟩)
      rw [h1]
      dsimp only [dropSamplePtC, reSampC]
      congr 1; congr 1
      · rw [dropSamplePtC_renameM_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
              ξ lc (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c) hnsc,
            reSampC_renameM_loc]
      · rw [dropSamplePtC_renameM_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
              ξ ld (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) d) hnsd,
            reSampC_renameM_loc]
    refine compQFit_congr heq (And.intro (liftSessReE_qfit hI A b ρ) fun v _ => ?_)
    dsimp only [compQFit]
    split_ifs
    · exact (compQFit_renameM A Qd _ ξ ρ (.cons v ρ) (fun _ _ => rfl)).mpr hc
    · exact (compQFit_renameM A Qd _ ξ ρ (.cons v ρ) (fun _ _ => rfl)).mpr hd

theorem liftSessReC_caseOpt_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a)}
    {n : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Be : ℕ}
    (he : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e)
      (fun ρ y => ∀ x, y = some x → Qa ρ x) Be)
    (hn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI N)
        (liftSessReC C K Dh encPt encT decT lam I hw0 n) ρ)
    (hs : ∀ ρ', P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ') → EnvFitsW w (aEnc ℓ Pt) ρ' →
      compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI N)
        (liftSessReC C K Dh encPt encT decT lam I hw0 s) ρ')
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) : compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) ρ := by
  let J := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
  let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI N
  have hpure : ∀ {α : Type} (v : α), v ∈ gsupp J A (pure v) := by
    intro α v
    simp only [gsupp, Set.mem_ofPred_eq, simulateQ_pure, OptionT.run_pure, support_pure, Set.mem_singleton_iff]
  by_cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true
  · refine compQFit_congr (liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam I hw0 e n s hq) ?_
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hq] at he
    have hev : ValFitsW w (aEnc ℓ Pt) (.opt a) (e.eval ρ) := he.valFitsW hp hρ (hpure (e.eval ρ))
    have hex : ∀ x, e.eval ρ = some x → Qa ρ x := he.post ρ hp hρ (e.eval ρ) (hpure (e.eval ρ))
    dsimp only [compQFit]
    cases hx : e.eval ρ with
    | none => exact hn ρ hp hρ
    | some x =>
        rw [hx] at hev
        exact hs (.cons x ρ) ⟨hp, hex x hx⟩ ⟨hev, hρ⟩
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = false :=
      Bool.eq_false_iff.mpr hq
    let ξ : ∀ ⦃u⦄, Var Γ u → Var (.opt a :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let ln : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) n
    let ls : Comp _ J0 (a :: Γ) t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) s
    have hnsn : noSamp (J := J0) isSamplePt (ln.renameM ξ) = true :=
      (noSamp_renameM_loc (J := J0) isSamplePt ξ ln).trans
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) n)
    have hnss : noSamp (J := J0) isSamplePt (ls.renameM (liftRen ξ)) = true :=
      (noSamp_renameM_loc (J := J0) isSamplePt (liftRen ξ) ls).trans
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) s)
    have heq : liftSessReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
        .bind (liftSessReE C K Dh encPt encT decT lam I hw0 e)
          (.caseOpt (.var .zero) ((liftSessReC C K Dh encPt encT decT lam I hw0 n).renameM ξ)
            ((liftSessReC C K Dh encPt encT decT lam I hw0 s).renameM (liftRen ξ))) := by
      dsimp only [liftSessReE, liftSessReC]
      have h1 := dropSamplePtC_eq_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (c₁ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.caseOpt e n s))
        (c₂ := .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.ret e))
          (.caseOpt (.var .zero) (ln.renameM ξ) (ls.renameM (liftRen ξ))))
        (by dsimp only [ln, ls, liftC, Comp.wk1, ξ]; rw [hqf]; rfl)
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.caseOpt e n s))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ret e),
           Bool.and_eq_true_iff.mpr ⟨hnsn, hnss⟩⟩)
      rw [h1]
      dsimp only [dropSamplePtC, reSampC]
      congr 1; congr 1
      · rw [dropSamplePtC_renameM_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
              ξ ln (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) n) hnsn,
            reSampC_renameM_loc]
      · rw [dropSamplePtC_renameM_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (liftRen ξ) ls
              (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) s) hnss,
            reSampC_renameM_loc]
    refine compQFit_congr heq (And.intro (liftSessReE_qfit hI A e ρ) fun opt hopt => ?_)
    have hv : ValFitsW w (aEnc ℓ Pt) (.opt a) opt := he.valFitsW hp hρ hopt
    have hqopt : ∀ x, opt = some x → Qa ρ x := he.post ρ hp hρ opt hopt
    dsimp only [compQFit]
    cases hscr : (Expr.var Var.zero : Expr _ _ _).eval (.cons opt ρ) with
    | none =>
        exact (compQFit_renameM A Qd _ ξ ρ (.cons opt ρ) (fun _ _ => rfl)).mpr (hn ρ hp hρ)
    | some x =>
        have hscrEq : opt = some x := hscr
        have hvx : ValFitsW w (aEnc ℓ Pt) a x := by rw [hscrEq] at hv; exact hv
        exact (compQFit_renameM A Qd _ (liftRen ξ) (.cons x ρ) (.cons x (.cons opt ρ))
          (fun _ v => by cases v <;> rfl)).mpr (hs (.cons x ρ) ⟨hp, hqopt x hscrEq⟩ ⟨hvx, hρ⟩)

theorem wkTop1CompH_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Pa : a.denote → Prop} {Barg : ℕ}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) [a] t}
    {argE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a} (harg : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReE C K Dh encPt encT decT lam I hw0 argE)
      (fun _ va => Pa va) Barg)
    (hc : ∀ ρ₀ : Env [a], Pa (envHd ρ₀) → EnvFitsW w (aEnc ℓ Pt) ρ₀ →
      compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI N)
        (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ₀)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) : compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.bind (.ret argE) (wkTop1CompH c))) ρ := by
  let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI N
  dsimp only [wkTop1CompH]
  refine compQFit_congr
    ((liftSessReC_bind C K Dh encPt encT decT lam I hw0 (.ret argE) _).trans
      (congrArg (Comp.bind (liftSessReE C K Dh encPt encT decT lam I hw0 argE))
        (liftSessReC_renameM C K Dh encPt encT decT lam I hw0 _ c)))
    (And.intro (liftSessReE_qfit hI A argE ρ) fun va hva => ?_)
  have hvaFit : ValFitsW w (aEnc ℓ Pt) a va := harg.valFitsW hp hρ hva
  have hvaPa : Pa va := harg.post ρ hp hρ va hva
  exact (compQFit_renameM A Qd _ _ (.cons va .nil) (.cons va ρ)
    (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr
    (hc (.cons va .nil) hvaPa ⟨hvaFit, trivial⟩)


/-- `compQFit` rule for `callSub1C c argE = .bind (.ret argE) (wkTop1Comp c)` backed by `SessOK` on
`argE`. -/
theorem callSub1C_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Pa : a.denote → Prop} {Barg : ℕ}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) [a] t}
    {argE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a} (harg : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReE C K Dh encPt encT decT lam I hw0 argE)
      (fun _ va => Pa va) Barg)
    (hc : ∀ ρ₀ : Env [a], Pa (envHd ρ₀) → EnvFitsW w (aEnc ℓ Pt) ρ₀ →
      compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI N)
        (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ₀)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) : compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (callSub1C c argE)) ρ := by
  let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI N
  dsimp only [callSub1C, wkTop1Comp]
  refine compQFit_congr
    ((liftSessReC_bind C K Dh encPt encT decT lam I hw0 (.ret argE) _).trans
      (congrArg (Comp.bind (liftSessReE C K Dh encPt encT decT lam I hw0 argE))
        (liftSessReC_renameM C K Dh encPt encT decT lam I hw0 _ c)))
    (And.intro (liftSessReE_qfit hI A argE ρ) fun va hva => ?_)
  have hvaFit : ValFitsW w (aEnc ℓ Pt) a va := harg.valFitsW hp hρ hva
  have hvaPa : Pa va := harg.post ρ hp hρ va hva
  exact (compQFit_renameM A Qd _ _ (.cons va .nil) (.cons va ρ)
    (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr
    (hc (.cons va .nil) hvaPa ⟨hvaFit, trivial⟩)

/-- `compQFit` rule for `callSub1C c argE = .bind (.ret argE) (wkTop1Comp c)` when
`qFree … argE = true` (requiring no `SessOK` on `argE`). -/
theorem callSub1C_qFree_qfit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) [a] t}
    {argE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a}
    (hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) argE = true)
    {ρ : Env Γ} {v : a.denote} (hv : argE.eval ρ = v)
    (hc : compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) (.cons v .nil)) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI N)
      (liftSessReC C K Dh encPt encT decT lam I hw0 (callSub1C c argE)) ρ := by
  let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI N
  dsimp only [callSub1C, wkTop1Comp]
  refine liftSessReC_ret_bind_qFree_qfit hI hqf ?_
  cases hv
  refine compQFit_congr (liftSessReC_renameM C K Dh encPt encT decT lam I hw0 _ c) ?_
  exact (compQFit_renameM A Qd _ _ (.cons (argE.eval ρ) .nil) (.cons (argE.eval ρ) ρ)
    (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr hc


theorem cap_dl_ij_of_wireLen {ℓ n W_cap : ℕ} (h9 : 9 * W_cap + 1 ≤ n) : 9 * W_cap + 1400 ≤ sessQueryMaxF8 ℓ n := by
  dsimp only [sessQueryMaxF8]
  have hc : (1400 : ℕ) ≤ 2 ^ 22 := by norm_num
  linarith


section QFitWalk

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}

theorem qfitW_bind {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) b} {ρ : Env Γ} (hF : compFitsW w enc A (.bind c k) ρ) (hc : compQFit A Q c ρ)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), ValFitsW w enc a x →
      compFitsW w enc A k (.cons x ρ) → compQFit A Q k (.cons x ρ)) :
    compQFit A Q (.bind c k) ρ :=
  ⟨hc, fun x hx => hk x hx (hF.2 x hx).1 (hF.2 x hx).2⟩

theorem qfitW_ite {Γ : List (Ty S)} {t : Ty S} {b : Expr O Γ .bool}
    {c d : Comp O I Γ t} {ρ : Env Γ} (hF : compFitsW w enc A (.ite b c d) ρ)
    (hc : b.eval ρ = true → compFitsW w enc A c ρ → compQFit A Q c ρ)
    (hd : b.eval ρ = false → compFitsW w enc A d ρ → compQFit A Q d ρ) : compQFit A Q (.ite b c d) ρ := by
  have h2 := hF.2
  revert h2
  unfold compQFit
  cases hb : b.eval ρ
  · intro h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact hd hb h2
  · intro h2; simp only [↓reduceIte] at h2 ⊢; exact hc hb h2

theorem qfitW_caseOpt {Γ : List (Ty S)} {a t : Ty S} {e : Expr O Γ (.opt a)}
    {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t} {ρ : Env Γ}
    (hE : EnvFitsW w enc ρ) (hF : compFitsW w enc A (.caseOpt e n s) ρ)
    (hn : e.eval ρ = none → compFitsW w enc A n ρ → compQFit A Q n ρ)
    (hs : ∀ x, e.eval ρ = some x → ValFitsW w enc a x →
      compFitsW w enc A s (.cons x ρ) → compQFit A Q s (.cons x ρ)) :
    compQFit A Q (.caseOpt e n s) ρ := by
  have hv := exprFitsW_val w enc e ρ hE hF.1
  have h2 := hF.2
  revert hv h2
  unfold compQFit
  cases hx : e.eval ρ with
  | none => intro _ h2; exact hn hx h2
  | some x => intro hv h2; exact hs x hx hv h2

end QFitWalk

/-! ## Query-freeness of the WireSnap `mkPubAtomicC` -/

theorem queriesIn_liftCompEmpty {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T} (U : I'.Tag → Prop)
    {Γ t} (c : Comp _ (emptyE2EIface I') Γ t) :
    QueriesIn U (liftCompEmpty (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I' := I') c) := by
  induction c with
  | ret _ => trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1, ih2⟩
  | sample s _ => exact s.elim
  | query g _ => exact g.elim
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => exact ih


end Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift
