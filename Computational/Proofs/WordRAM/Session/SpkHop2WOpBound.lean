/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import Hop2InlinePtEqTier1, v1SpkHaltedTier1, spkHopBudgetN, and compileSessCoinBase appear in exported #28 theorem statements
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import Hop2LiftCtx, Hop2CoinRuntimeBounds, mkHop2CoinParamsTight, and wOpSampNonPtEq appear in exported Hop-2 theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Session.AutoSessRestOps
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Mathlib.Tactic.Linarith

/-!
# Hop-2 PRG Native Simulation Instance (`#28 SESS-SPK-4`) & Shared Hop-2 Step Certificates (`Session/SpkHop2WOpBound`)

**Not trusted.** Discharges `Hop2InlinePtEqTier1.agree_hop2Prg` (`#28 SESS-SPK-4`) with zero
residual assumptions, and exports the mode-generic `hop2StepTrackC` / `hop2InitBodyTrackC`
`Hop2LiftCtx.OK` certificates and `wOpSampNonPtEq` query bounds reused by `SpkHop2PrfInst`
(`#29 SESS-SPK-5`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (isSomeE orE otherE pGet)
open CryptoVerification.E2E (Bytes spkHopBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicGroupOp AtomicUnifBase B BV256 BV512 Comp CostedReduction Expr GhostStT Iface
  Ops PK PtT Sig Ty Var atomicSamplers atomicSessionOps atomicSig coinOnlyIface
  extractPtPrfBaseIface extractPtPrfIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.SpkHop2WOpBound

open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drSendC drSendC_cost e2eSamIfNec512C)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAfterCorrAllowedE e2eCorrAllowedE
  e2eCorrOKE e2eEpMgmtE e2eGsB e2eGsEpoch e2eGsIdx e2eGsSt e2eGsTy e2eGsWin e2eInTransitE
  e2eInWindowE e2eRecordE e2eSafeChE e2eSafeInjE e2eSendOKE ratchetKeyAdmissibleE smRCorrE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  drReceiveAtomicC emptyE2EIface liftCompCoins liftCompEmpty liftExpr liftOpExpr liftPureOpExpr
  renComp renExpr sessGroupOp sessPureOp wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (chPreE2EC hop2HaltedStTy
  hop2InitBodyTrackC hop2InitPrfTrackC hop2SendAfterPreTrackC hop2StepTrackC hstBase sendPostE2EC
  trPreE2EC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT nextKemCandC
  sessionEmbed)
open Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs (exprAllOps)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode auxBad compCoinToPrf
  dlPostE2EE dlPreE2EE hasSenderChainE2EE hop2BadAtE2EE hop2DlArmC hop2IjArmC ijPostHop2E2EE
  ijPreE2EE needsDHE2EE prepHop2DHStateE2EE prfOracleMode prgCoinMode sCurveOp sGroupOp sPtDecOp
  sPureOp sendHalfRealE2EE stAux)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt qepClamp)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb liftSessBaseRed
  liftSessBaseRed_totalQueries liftSessCoinBaseRed liftSessCoinBaseRed_totalQueries ptStbl ptStblC
  sessTblC withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (wOpSampNonPtEq)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (compOpSampCount exprOpCount
  exprOpCount_eq_zero_of_qFree)

/-! ## §1. Linear `wOpSampNonPtEq` Primitive Query Bounds (`#28` & `#29`) -/

section WOpSampNonPtEqBounds

@[simp] private theorem exprOpCount_renExpr_local {S : Sig} {O : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} (tbl : OpQTbl O T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    exprOpCount tbl (renExpr f e) = exprOpCount tbl e := by
  induction e generalizing Γ₂ <;> simp [renExpr, exprOpCount, *]

@[simp] private theorem exprOpCount_wk1Expr_local {S : Sig} {O : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} (tbl : OpQTbl O T') {a b : Ty S} {Γ : List (Ty S)} (e : Expr O [a] b) :
    exprOpCount tbl (wk1Expr (Γ := Γ) e) = exprOpCount tbl e :=
  exprOpCount_renExpr_local tbl _ e

@[simp] private theorem compOpSampCount_renComp_local {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    compOpSampCount tbl stbl (renComp f c) = compOpSampCount tbl stbl c := by
  induction c generalizing Γ₂ <;> simp [renComp, compOpSampCount, exprOpCount_renExpr_local, *]

@[simp] private theorem compOpSampCount_wk1Comp_local {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {a b : Ty S} {Γ : List (Ty S)}
    (c : Comp O I [a] b) :
    compOpSampCount tbl stbl (wk1Comp (Γ := Γ) c) = compOpSampCount tbl stbl c :=
  compOpSampCount_renComp_local tbl stbl _ c

private def isE2EPureOp {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → Bool
  | .inl _ => true
  | .inr _ => false

private theorem spkHopBudgetN_ge (q qep ℓ : ℕ) : 12800000 * (q + 1) ≤ spkHopBudgetN q qep ℓ := by
  have hmfj : maxForwardJumps = 25000 := rfl
  unfold spkHopBudgetN; rw [hmfj]
  apply le_min
  · nlinarith
  · have h1 : 12800000 ≤ 64 * (ℓ + 512) + 64 * (Nat.log 2 (q + 1) + 1) +
        64 * (Nat.log 2 qep + 1) + 2 ^ 9 * 25000 := by omega
    have h2 := Nat.mul_le_mul_left (q + 1) h1
    omega

section Core

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private abbrev AOps := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-- Predicate identifying `.ptEq` (`oPtEq`) inside `atomicSessionOps`. -/
private def isPtEqOp : (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)).Op → Bool
  | .inl (.inl (.inr .ptEq)) => true
  | _ => false

/-- Filtered operator-query table dropping `.ptEq` (`oPtEq`), matching `wOpSampNonPtEq`. -/
private def tblNonPtEq {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T') :
    OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T' :=
  fun o => if isPtEqOp o then none else tbl o

private abbrev tblC := tblNonPtEq (sessTblC ℓ Pt C K Dh encPt encT decT lam)

private theorem wOpSampNonPtEq_inl_le {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T')
    (o : (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)).Op)
    (ho : (tbl o).isSome = true) :
    wOpSampNonPtEq I Emb tbl stbl (.inl ⟨o, ho⟩) ≤ if (tblNonPtEq tbl o).isSome then 1 else 0 := by
  by_cases hpt : isPtEqOp o = true
  · rcases o with ((((_ | (_ | _)) | o) | (_ | _)) | _)
    · exact Bool.noConfusion hpt
    · exact Bool.noConfusion hpt
    · exact Bool.noConfusion hpt
    · cases o <;> first | exact Bool.noConfusion hpt | exact Nat.zero_le _
    · exact Bool.noConfusion hpt
    · exact Bool.noConfusion hpt
    · exact Bool.noConfusion hpt
  · have hptF : isPtEqOp o = false := Bool.eq_false_iff.mpr hpt
    have hw1 : wOpSampNonPtEq I Emb tbl stbl (.inl ⟨o, ho⟩) ≤ 1 := by
      rcases o with ((((_ | (_ | _)) | o) | (_ | _)) | _)
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · cases o <;> dsimp only [wOpSampNonPtEq] <;> omega
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
    simpa only [tblNonPtEq, hptF, Bool.false_eq_true, ↓reduceIte, ho] using hw1

private theorem liftE_queries_wOpSampNonPtEq_le {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T') {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ t) :
    (liftE I Emb tbl stbl e).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) ≤
      exprOpCount (tblNonPtEq tbl) e := by
  induction e with
  | op o a iha =>
    by_cases h : (tbl o).isSome = true
    · have hw := wOpSampNonPtEq_inl_le I Emb tbl stbl o h
      simp only [liftE, h, ↓reduceDIte, Comp.queries, exprOpCount]; omega
    · have h' : (tblNonPtEq tbl o).isSome = false := by
        dsimp only [tblNonPtEq]; split_ifs <;> [rfl; exact Bool.eq_false_iff.mpr h]
      simp only [liftE, guardQ, h, h', ↓reduceDIte, Bool.false_eq_true, exprOpCount]
      split_ifs <;> simp only [Comp.queries] <;> omega
  | findB K _ _ _ ihp | anyB K _ _ _ ihp | mapB K _ _ _ ihp =>
    have hm := Nat.mul_le_mul_left K ihp
    simp only [liftE, guardQ, exprOpCount]; split_ifs <;> simp only [Comp.queries, Comp.renameM_queries] <;> omega
  | foldrB K _ _ _ _ _ ihf =>
    have hm := Nat.mul_le_mul_left K ihf
    simp only [liftE, guardQ, exprOpCount]; split_ifs <;> simp only [Comp.queries, Comp.wk2, Comp.renameM_queries] <;> omega
  | ite _ _ _ _ iha ihb | caseOpt _ _ _ _ iha ihb | caseSum _ _ _ _ iha ihb =>
    have hmx := max_le_max iha ihb
    simp only [liftE, guardQ, exprOpCount]; split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries] <;> omega
  | _ =>
    simp only [liftE, guardQ, exprOpCount]; try split_ifs
    all_goals simp only [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries] at *
    all_goals omega

private theorem liftC_queries_wOpSampNonPtEq_le {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T') {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) I Γ t) :
    (liftC I Emb tbl stbl c).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) ≤
      compOpSampCount (tblNonPtEq tbl) stbl c := by
  induction c with
  | ret e => exact liftE_queries_wOpSampNonPtEq_le I Emb tbl stbl e
  | bind _ _ _ _ => simp only [liftC, Comp.queries, compOpSampCount]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have hb := liftE_queries_wOpSampNonPtEq_le I Emb tbl stbl b
    have hmx := max_le_max ihc ihd
    simp only [liftC, compOpSampCount]; split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries] <;> omega
  | sample s e =>
    have he := liftE_queries_wOpSampNonPtEq_le I Emb tbl stbl e
    simp only [liftC, compOpSampCount]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]; simp only [hs, ↓reduceIte]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, wOpSampNonPtEq] <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hs)]; simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries] <;> omega
  | query _ e =>
    have he := liftE_queries_wOpSampNonPtEq_le I Emb tbl stbl e
    simp only [liftC, compOpSampCount]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, wOpSampNonPtEq] <;> omega
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    have he := liftE_queries_wOpSampNonPtEq_le I Emb tbl stbl e
    have hm := Nat.mul_le_mul_left n ih
    simp only [liftC, compOpSampCount]; split_ifs <;> simp only [Comp.queries, Comp.renameM_queries] <;> omega
  | consumeFirstM K l p mk ih =>
    have hl := liftE_queries_wOpSampNonPtEq_le I Emb tbl stbl l
    have hmk := liftE_queries_wOpSampNonPtEq_le I Emb tbl stbl mk
    have hmul := Nat.mul_le_mul_left K (show (liftE I Emb tbl stbl mk).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) +
        (liftC I Emb tbl stbl p).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) ≤
        compOpSampCount (tblNonPtEq tbl) stbl p + exprOpCount (tblNonPtEq tbl) mk by omega)
    rw [Nat.mul_add] at hmul
    have hm0 := Nat.mul_le_mul_left K (show (liftC I Emb tbl stbl p).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) ≤
        compOpSampCount (tblNonPtEq tbl) stbl p + exprOpCount (tblNonPtEq tbl) mk by omega)
    simp only [liftC, compOpSampCount]
    split_ifs <;> simp only [Comp.queries, Comp.renameM_queries, Nat.add_zero, Nat.zero_add] <;> omega
  | foldM K l z _ ih =>
    have hl := liftE_queries_wOpSampNonPtEq_le I Emb tbl stbl l
    have hz := liftE_queries_wOpSampNonPtEq_le I Emb tbl stbl z
    have hm := Nat.mul_le_mul_left K ih
    simp only [liftC, compOpSampCount]; split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries] <;> omega

private theorem liftC_ret_queries_zero {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T') {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ t)
    (hz : exprOpCount (tblNonPtEq tbl) e = 0) :
    (liftC I Emb tbl stbl (.ret e)).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero ((liftC_queries_wOpSampNonPtEq_le I Emb tbl stbl (.ret e)).trans
    (by simpa [compOpSampCount] using hz.le))

private theorem exprOpCount_le_cost {ι' : Type} {T' : OracleSpec ι'}
    (tbl' : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    {Γ'' : List (Ty (atomicSig ℓ Pt))} {t'' : Ty (atomicSig ℓ Pt)}
    (e : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ'' t'') :
    exprOpCount tbl' e ≤ e.cost := by
  induction e with
  | op o _ iha =>
    have hc := Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.atomicSessionOps_cost_pos o
    dsimp only [exprOpCount, Expr.cost, AOps]; split_ifs <;> omega
  | findB K _ p _ ihp | anyB K _ p _ ihp | mapB K _ p _ ihp =>
    have hm : K * exprOpCount tbl' p ≤ K * (p.cost + 1) := Nat.mul_le_mul_left K (by omega)
    dsimp only [exprOpCount, Expr.cost]; omega
  | foldrB K _ _ f _ _ ihf =>
    have hm : K * exprOpCount tbl' f ≤ K * (f.cost + 1) := Nat.mul_le_mul_left K (by omega)
    dsimp only [exprOpCount, Expr.cost]; omega
  | ite _ _ _ _ ha hb | caseOpt _ _ _ _ ha hb | caseSum _ _ _ _ ha hb =>
    have hmx := max_le_max ha hb; dsimp only [exprOpCount, Expr.cost]; omega
  | _ => dsimp only [exprOpCount, Expr.cost]; omega

private theorem compOpSampCount_le_cost {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface (atomicSig ℓ Pt) T}
    (tbl' : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T')
    (hSmp : ∀ s, (if (stbl s).isSome then 1 else 0) ≤ I.smp.sCost s)
    {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
    (c : Comp (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) I Γ' t') :
    compOpSampCount tbl' stbl c ≤ c.cost := by
  induction c with
  | ret e => exact Nat.le_succ_of_le (exprOpCount_le_cost tbl' e)
  | bind _ _ _ _ => dsimp only [compOpSampCount, Comp.cost]; omega
  | ite b _ _ hc hd | caseOpt b _ _ hc hd | caseSum b _ _ hc hd =>
    have hb := exprOpCount_le_cost tbl' b; have hmx := max_le_max hc hd
    dsimp only [compOpSampCount, Comp.cost]; omega
  | sample s e =>
    have he := exprOpCount_le_cost tbl' e; have hs := hSmp s
    dsimp only [compOpSampCount, Comp.cost]; omega
  | query _ e =>
    have he := exprOpCount_le_cost tbl' e; dsimp only [compOpSampCount, Comp.cost]; omega
  | iter n e body ih | findM n e body ih | anyM n e body ih | mapM n e body ih =>
    have he := exprOpCount_le_cost tbl' e
    have hm := Nat.mul_le_mul_left n (show compOpSampCount tbl' stbl body ≤ body.cost + 1 by omega)
    dsimp only [compOpSampCount, Comp.cost]; omega
  | consumeFirstM K l p mk ih =>
    have hl := exprOpCount_le_cost tbl' l; have hmk := exprOpCount_le_cost tbl' mk
    have hm := Nat.mul_le_mul_left K
      (show compOpSampCount tbl' stbl p + exprOpCount tbl' mk ≤ p.cost + mk.cost + 1 by omega)
    dsimp only [compOpSampCount, Comp.cost]; omega
  | foldM K l z f ih =>
    have hl := exprOpCount_le_cost tbl' l; have hz := exprOpCount_le_cost tbl' z
    have hm := Nat.mul_le_mul_left K (show compOpSampCount tbl' stbl f ≤ f.cost + 1 by omega)
    dsimp only [compOpSampCount, Comp.cost]; omega

private def isSessPureOrPtEqOp : (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)).Op → Bool
  | .inl (.inl (.inl (.inl _))) => true
  | .inl (.inl (.inr .ptEq)) => true
  | _ => false

private theorem qFree_tblNonPtEq_of_pureOrPtEq {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ t)
    (hp : exprAllOps isSessPureOrPtEqOp e = true) :
    qFree (tblNonPtEq (sessTblL ℓ Pt W C K Dh encPt encT decT lam)) e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha =>
    dsimp only [exprAllOps] at hp; rw [Bool.and_eq_true] at hp
    rcases o with ((((p | (_ | _)) | o) | (_ | (_ | _))) | _)
    · dsimp only [qFree, tblNonPtEq, sessTblL]; rw [iha hp.2]; rfl
    · exact nomatch hp.1
    · exact nomatch hp.1
    · cases o
      case ptEq => dsimp only [qFree, tblNonPtEq]; rw [iha hp.2]; rfl
      all_goals exact nomatch hp.1
    all_goals exact nomatch hp.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih hp
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
    dsimp only [exprAllOps] at hp; rw [Bool.and_eq_true] at hp
    dsimp only [qFree]; rw [iha hp.1, ihb hp.2]; rfl
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    dsimp only [exprAllOps] at hp; rw [Bool.and_eq_true, Bool.and_eq_true] at hp
    dsimp only [qFree]; rw [ihc hp.1.1, iha hp.1.2, ihb hp.2]; rfl

private theorem liftExpr_pureOrPtEq_of_e2ePure :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      exprAllOps isE2EPureOp e = true →
        exprAllOps isSessPureOrPtEqOp
          (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => fun _ => rfl
  | _, _, .op (Sum.inl p) a => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true] at h
    have ha := liftExpr_pureOrPtEq_of_e2ePure a h.2
    cases p <;> dsimp only [liftExpr, liftOpExpr, liftPureOpExpr, sessPureOp, exprAllOps] <;> exact ha
  | _, _, .op (Sum.inr _) _ => fun h => by dsimp only [exprAllOps] at h; exact nomatch h
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    fun h => liftExpr_pureOrPtEq_of_e2ePure a h
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true] at h
    dsimp only [liftExpr, exprAllOps]
    rw [liftExpr_pureOrPtEq_of_e2ePure a h.1, liftExpr_pureOrPtEq_of_e2ePure b h.2]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b => fun h => by
    dsimp only [exprAllOps] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [liftExpr, exprAllOps]
    rw [liftExpr_pureOrPtEq_of_e2ePure c h.1.1, liftExpr_pureOrPtEq_of_e2ePure a h.1.2,
      liftExpr_pureOrPtEq_of_e2ePure b h.2]; rfl

private theorem tblNonPtEq_isSome_eq :
    ∀ o, (tblNonPtEq (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) o).isSome =
      (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o).isSome := by
  rintro ((((p | (_ | _)) | o) | (_ | o)) | _) <;> try rfl
  · cases o <;> rfl
  · cases o <;> rfl

private theorem exprOpCount_eq_of_isSome_eq {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {tbl₁ : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T₁}
    {tbl₂ : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T₂}
    (hEq : ∀ o, (tbl₁ o).isSome = (tbl₂ o).isSome) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ t) :
    exprOpCount tbl₁ e = exprOpCount tbl₂ e := by
  induction e with
  | op o _ ih => simp only [exprOpCount, hEq, ih]
  | _ => simp only [exprOpCount, *]

private theorem exprOpCount_liftExpr_pure_eq_zero {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T'}
    (hopEq : ∀ o, (tblNonPtEq tbl o).isSome =
      (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o).isSome)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t) (hp : exprAllOps isE2EPureOp e = true) :
    exprOpCount (tblNonPtEq tbl) (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) e) = 0 := by
  rw [exprOpCount_eq_of_isSome_eq hopEq, ← exprOpCount_eq_of_isSome_eq (tblNonPtEq_isSome_eq (Pt := Pt))]
  exact exprOpCount_eq_zero_of_qFree _ _
    (qFree_tblNonPtEq_of_pureOrPtEq _ (liftExpr_pureOrPtEq_of_e2ePure e hp))

private theorem exprOpCount_sPureOp {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T'}
    (hopEq : ∀ o, (tblNonPtEq tbl o).isSome =
      (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o).isSome)
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : ReductionDsl.AtomicPureOp)
    (a : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (o.dom ℓ Pt)) :
    exprOpCount (tblNonPtEq tbl) (sPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = exprOpCount (tblNonPtEq tbl) a := by
  have h0 : (tblNonPtEq tbl (.inl (.inl (.inl (.inl o))))).isSome = false := hopEq _
  simp only [sPureOp, sessPureOp, exprOpCount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl

private theorem exprOpCount_sGroupOp_ptEq {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ (.prod PtT PtT)) :
    exprOpCount (tblNonPtEq tbl) (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .ptEq a) = exprOpCount (tblNonPtEq tbl) a := by
  have h0 : (tblNonPtEq tbl (.inl (.inl (.inr .ptEq)))).isSome = false := rfl
  simp only [sGroupOp, sessGroupOp, exprOpCount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl

private theorem exprOpCount_op_le_add_one {ι' : Type} {T' : OracleSpec ι'}
    (tbl' : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)).Op)
    (a : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ _) :
    exprOpCount tbl' (.op o a) ≤ exprOpCount tbl' a + 1 := by
  dsimp only [exprOpCount]; split_ifs <;> omega

private theorem hop2E2ELift_opSampCountNonPtEq_bounds {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (hopEq : ∀ o, (tblNonPtEq tbl o).isSome =
      (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o).isSome)
    (hℓ : ℓ < 10 ^ 6) :
    let tbl' := tblNonPtEq tbl
    exprOpCount tbl' (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) ≤ 20000 ∧
    exprOpCount tbl' (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) = 0 ∧
    exprOpCount tbl' (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) ≤ 3000 ∧
    exprOpCount tbl' (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) ≤ 20000 ∧
    exprOpCount tbl' (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) ≤ 40000 := by
  intro tbl'
  refine ⟨?_, exprOpCount_liftExpr_pure_eq_zero hopEq _ rfl, ?_, ?_, ?_⟩
  · refine (exprOpCount_le_cost tbl' _).trans ((Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr_cost
      (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _).trans ?_)
    have := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.cost_prepHop2DHStateE2EE
      (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT); omega
  · refine (exprOpCount_le_cost tbl' _).trans ((Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr_cost
      (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _).trans ?_)
    have := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.cost_sendHalfRealE2EE
      (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT); omega
  · refine (exprOpCount_le_cost tbl' _).trans ((Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr_cost
      (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _).trans ?_)
    have := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.cost_needsDHE2EE
      (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT); omega
  · refine (exprOpCount_le_cost tbl' _).trans ((Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.liftExpr_cost_exact
      (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _
      (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.noKemKeyGenExpr_hop2BadAtE2EE
        (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).trans ?_)
    have := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.cost_hop2BadAtE2EE
      (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT); omega

private theorem hop2Fin_queries_le {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T') :
    (liftC I Emb tbl stbl (Comp.ret (auxBad (stAux C K Dh encPt encT decT lam
        (hstBase C K Dh encPt encT decT lam .v0)) :
        Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
          [hop2HaltedStTy ℓ Pt, .bool] .bool))).queries
      (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) ≤ 10 := by
  refine (liftC_queries_wOpSampNonPtEq_le I Emb tbl stbl _).trans ?_
  dsimp only [compOpSampCount, auxBad, stAux, hstBase, exprOpCount, Expr.v0]; omega

section WithSample

variable [SampleableType Pt]

private theorem compOpSampCount_tblNonPtEq_le_cost {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
    (c : Comp (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (withAtomicSmp I) Γ' t') :
    compOpSampCount (tblNonPtEq (sessTblL ℓ Pt W C K Dh encPt encT decT lam)) (ptStbl ℓ Pt W I) c ≤ c.cost :=
  compOpSampCount_le_cost _ _ (fun s => by
    rcases s with _ | _ | (_ | _ | _ | _) <;>
      dsimp only [ptStbl, withAtomicSmp, atomicSamplers, ReductionDsl.unifSamplers, AtomicUnifBase.cost, Option.isSome] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega) c

private theorem compOpSampCount_tblNonPtEq_coin_le_cost {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
    (c : Comp (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (coinOnlyIface ℓ Pt) Γ' t') :
    compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (ptStblC ℓ Pt) c ≤ c.cost :=
  compOpSampCount_le_cost _ _ (fun s => by
    rcases s with _ | _ | (_ | _ | _ | _) <;>
      dsimp only [ptStblC, coinOnlyIface, atomicSamplers, ReductionDsl.unifSamplers, AtomicUnifBase.cost, Option.isSome] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega) c

private theorem compOpSampCount_compCoinToPrf_eq :
    ∀ {Γ t} (c : Comp (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (coinOnlyIface ℓ Pt) Γ t),
      compOpSampCount (tblNonPtEq (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam))
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) (compCoinToPrf c) =
      compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
        (ptStblC ℓ Pt) c := by
  have hsmp : ∀ s, (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt) s).isSome = (ptStblC ℓ Pt s).isSome := by
    rintro (_ | _ | (_ | _ | _ | _)) <;> rfl
  have hex := fun {Γ t} (e : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ t) =>
    exprOpCount_eq_of_isSome_eq (tblNonPtEq_isSome_eq (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e
  intro _ _ c
  induction c with
  | query q _ => exact Empty.elim q
  | sample _ _ => simp only [compCoinToPrf, compOpSampCount, hex, hsmp]
  | bind _ _ ih1 ih2 => simp only [compCoinToPrf, compOpSampCount, ih1, ih2]
  | _ => simp only [compCoinToPrf, compOpSampCount, *]; try simp only [hex]

private theorem drReceiveAtomicC_opSampCountNonPtEq_coin_le (hℓ : ℓ < 10 ^ 6) {Γ}
    (inpE : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ
      (.prod GhostStT (.prod (B 32) BV256))) :
    compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (ptStblC ℓ Pt)
      (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) inpE) ≤
      exprOpCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) inpE + 5360000 := by
  dsimp only [drReceiveAtomicC, compOpSampCount]; rw [compOpSampCount_wk1Comp_local]
  have h1 := compOpSampCount_tblNonPtEq_coin_le_cost
    (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt)
      (drReceiveC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface (coinOnlyIface ℓ Pt))
        (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)]) .v0))
  have h2 := Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs.drReceiveAtomicC_cost_exact
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (coinOnlyIface ℓ Pt) (Γ := [.prod GhostStT (.prod (B 32) BV256)]) .v0
  dsimp only [drReceiveAtomicC, Comp.cost, Expr.v0, Expr.cost] at h2
  rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp_cost] at h2
  have hdiv : ℓ / 32 + 1 ≤ 31251 := by omega
  dsimp only [Expr.v0] at h1 ⊢; omega

private theorem hop2SendAfterPreTrackC_opSampCountNonPtEq_le
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T')
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I)
    (hopEq : ∀ o, (tblNonPtEq tbl o).isSome =
      (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o).isSome)
    (hEmbedEq : ∀ {Γ t} (c : Comp (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (coinOnlyIface ℓ Pt) Γ t),
      compOpSampCount (tblNonPtEq tbl) stbl (M.embedCoin c) =
      compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (ptStblC ℓ Pt) c)
    (q : ℕ) (hℓ : ℓ < 10 ^ 6) (isChall : Bool) :
    compOpSampCount (tblNonPtEq tbl) stbl (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall) ≤ 1570000 := by
  let tC := tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  let stblC := ptStblC ℓ Pt
  let tbl' := tblNonPtEq tbl
  have hPureOp := fun {Γ} o a => exprOpCount_sPureOp hopEq (Γ := Γ) o a
  have hPureOpC := fun {Γ} o a => exprOpCount_sPureOp (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (fun _ => rfl) (Γ := Γ) o a
  have hEmbPureC : ∀ {Γ} (o : ReductionDsl.AtomicPureOp) (a : Expr _ Γ (o.dom ℓ Pt)),
      exprOpCount tC ((sessionEmbed ℓ Pt C K Dh encPt encT decT lam).pureE o a) = exprOpCount tC a := fun o a => by
    have h0 : (tC (.inl (.inl (.inl (.inl o))))).isSome = false := rfl
    simp only [exprOpCount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
  have hNextCand : ∀ {Γ}, compOpSampCount tC stblC
      (nextKemCandC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam) (I := coinOnlyIface ℓ Pt)
        (Γ := Ty.prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) ≤ 1150010 := fun {Γ} => by
    refine (compOpSampCount_tblNonPtEq_coin_le_cost _).trans ?_
    have hc0 := Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.nextKemCandC_cost_le
      (sessionEmbed ℓ Pt C K Dh encPt encT decT lam) (I := coinOnlyIface ℓ Pt)
      (Γ := Ty.prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
    dsimp only [Expr.cost, Expr.v0] at hc0 ⊢; omega
  have hSendPost : compOpSampCount tC stblC
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl (sendPostE2EC C K encT decT q isChall)) ≤ 400000 := by
    dsimp only [sendPostE2EC, liftCompCoins, compOpSampCount]
    let sendArg : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT)
        [.prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512))] _ :=
      .pair (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
    have hDrSnd : compOpSampCount tC stblC
        (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (coinOnlyIface ℓ Pt)) sendArg)) ≤ 399000 := by
      refine (compOpSampCount_tblNonPtEq_coin_le_cost _).trans ?_
      have hdiv : ℓ / 32 + 1 ≤ 31251 := by omega
      have h1' := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.liftCompCoins_cost_exact
        (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I' := coinOnlyIface ℓ Pt) rfl
        (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (coinOnlyIface ℓ Pt)) sendArg) (by
          dsimp only [drSendC, spqrDslHooks, Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPostE,
            Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE]
          cases CryptoVerification.E2E.serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A <;>
          cases CryptoVerification.E2E.serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B <;> rfl)
      have h2 := drSendC_cost (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (coinOnlyIface ℓ Pt)) sendArg
      dsimp only [sendArg, pGet, e2eGsSt, Expr.v0, Expr.cost] at h1' h2 ⊢; omega
    have hRecZ := exprOpCount_liftExpr_pure_eq_zero (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (fun _ => rfl)
      (Expr.pair (.snd .v0) (e2eRecordE q 3 (.fst .v1) (.fst (.snd .v1)) (.fst .v0)
          (.pair (.fst (.snd .v1)) (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1))) (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1))))
          (.fst (.snd (.snd .v1))) (.snd .v0) (.bool isChall)) :
        Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT)
          [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
           .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512))]
          (.prod (CryptoVerification.E2E.Costed.B 32) (e2eGsTy ℓ))) rfl
    dsimp only [tC, stblC, sendArg] at hDrSnd hRecZ ⊢; rw [hRecZ]; omega
  change compOpSampCount tbl' stbl (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall) ≤ 1570000
  auto_op_count [exprOpCount_wk1Expr_local, exprOpCount_renExpr_local,
    compOpSampCount_wk1Comp_local, compOpSampCount_renComp_local,
    hEmbedEq, hPureOp, hPureOpC, hEmbPureC, hNextCand, hSendPost]

set_option maxHeartbeats 400000 in
private theorem hop2DlArmC_opSampCountNonPtEq_le
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T')
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I)
    (hopEq : ∀ o, (tblNonPtEq tbl o).isSome =
      (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o).isSome)
    (hEmbedEq : ∀ {Γ t} (c : Comp (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (coinOnlyIface ℓ Pt) Γ t),
      compOpSampCount (tblNonPtEq tbl) stbl (M.embedCoin c) =
      compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (ptStblC ℓ Pt) c)
    (hStepC : ∀ {Γ} (c1E : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ BV256)
      (qE : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ PtT),
      compOpSampCount (tblNonPtEq tbl) stbl (M.stepC c1E qE) ≤ exprOpCount (tblNonPtEq tbl) c1E + exprOpCount (tblNonPtEq tbl) qE + 2)
    (q k : ℕ) (hℓ : ℓ < 10 ^ 6) :
    compOpSampCount (tblNonPtEq tbl) stbl (hop2DlArmC C K Dh encPt encT decT lam M q k) ≤ 5500000 := by
  let tbl' := tblNonPtEq tbl
  have hPureOp := fun {Γ} o a => exprOpCount_sPureOp hopEq (Γ := Γ) o a
  have hPureOpC := fun {Γ} o a => exprOpCount_sPureOp (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (fun _ => rfl) (Γ := Γ) o a
  have hPtEqOp := fun {Γ} a => exprOpCount_sGroupOp_ptEq tbl (Γ := Γ) a
  have hGrp1 : ∀ {Γ} (o : AtomicGroupOp) (a : Expr _ Γ (o.dom ℓ Pt)),
      exprOpCount tbl' (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) ≤ exprOpCount tbl' a + 1 :=
    fun _ _ => exprOpCount_op_le_add_one tbl' _ _
  have hCrv1 : ∀ {Γ} (o : ReductionDsl.AtomicCurveCheckOp) (a : Expr _ Γ _),
      exprOpCount tbl' (sCurveOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) ≤ exprOpCount tbl' a + 1 :=
    fun _ _ => exprOpCount_op_le_add_one tbl' _ _
  have hDec1 : ∀ {Γ} (a : Expr _ Γ PK),
      exprOpCount tbl' (sPtDecOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) a) ≤ exprOpCount tbl' a + 1 :=
    fun _ => exprOpCount_op_le_add_one tbl' _ _
  obtain ⟨hPrepDH, hHasSc, hSendReal, hNeedsDH, hBadAt⟩ := hop2E2ELift_opSampCountNonPtEq_bounds tbl hopEq hℓ
  have hDrRecvC := fun {Γ} inpE => drReceiveAtomicC_opSampCountNonPtEq_coin_le
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ (Γ := Γ) inpE
  have hDlPre := exprOpCount_liftExpr_pure_eq_zero hopEq (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) rfl
  have hDlPost := exprOpCount_liftExpr_pure_eq_zero hopEq (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) rfl
  change compOpSampCount tbl' stbl (hop2DlArmC C K Dh encPt encT decT lam M q k) ≤ 5500000
  auto_op_count [exprOpCount_wk1Expr_local, exprOpCount_renExpr_local,
    compOpSampCount_wk1Comp_local, compOpSampCount_renComp_local,
    hEmbedEq, hStepC, hPureOp, hPureOpC, hPtEqOp, hGrp1, hCrv1, hDec1,
    hDrRecvC, hPrepDH, hHasSc, hSendReal, hNeedsDH, hBadAt, hDlPre, hDlPost]

set_option maxHeartbeats 400000 in
private theorem hop2IjArmC_opSampCountNonPtEq_le
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T')
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I)
    (hopEq : ∀ o, (tblNonPtEq tbl o).isSome =
      (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o).isSome)
    (hEmbedEq : ∀ {Γ t} (c : Comp (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (coinOnlyIface ℓ Pt) Γ t),
      compOpSampCount (tblNonPtEq tbl) stbl (M.embedCoin c) =
      compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (ptStblC ℓ Pt) c)
    (hStepC : ∀ {Γ} (c1E : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ BV256)
      (qE : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ PtT),
      compOpSampCount (tblNonPtEq tbl) stbl (M.stepC c1E qE) ≤ exprOpCount (tblNonPtEq tbl) c1E + exprOpCount (tblNonPtEq tbl) qE + 2)
    (q qep k : ℕ) (hℓ : ℓ < 10 ^ 6) :
    compOpSampCount (tblNonPtEq tbl) stbl (hop2IjArmC C K Dh encPt encT decT lam M q qep k) ≤ 6600000 := by
  let tbl' := tblNonPtEq tbl
  have hPureOp := fun {Γ} o a => exprOpCount_sPureOp hopEq (Γ := Γ) o a
  have hPureOpC := fun {Γ} o a => exprOpCount_sPureOp (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (fun _ => rfl) (Γ := Γ) o a
  have hPtEqOp := fun {Γ} a => exprOpCount_sGroupOp_ptEq tbl (Γ := Γ) a
  have hGrp1 : ∀ {Γ} (o : AtomicGroupOp) (a : Expr _ Γ (o.dom ℓ Pt)),
      exprOpCount tbl' (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) ≤ exprOpCount tbl' a + 1 :=
    fun _ _ => exprOpCount_op_le_add_one tbl' _ _
  have hCrv1 : ∀ {Γ} (o : ReductionDsl.AtomicCurveCheckOp) (a : Expr _ Γ _),
      exprOpCount tbl' (sCurveOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) ≤ exprOpCount tbl' a + 1 :=
    fun _ _ => exprOpCount_op_le_add_one tbl' _ _
  have hDec1 : ∀ {Γ} (a : Expr _ Γ PK),
      exprOpCount tbl' (sPtDecOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) a) ≤ exprOpCount tbl' a + 1 :=
    fun _ => exprOpCount_op_le_add_one tbl' _ _
  obtain ⟨hPrepDH, hHasSc, hSendReal, hNeedsDH, hBadAt⟩ := hop2E2ELift_opSampCountNonPtEq_bounds tbl hopEq hℓ
  have hDrRecvC := fun {Γ} inpE => drReceiveAtomicC_opSampCountNonPtEq_coin_le
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ (Γ := Γ) inpE
  have hIjPost := exprOpCount_liftExpr_pure_eq_zero hopEq (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep) rfl
  have hIjPre : exprOpCount tbl'
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))) ≤ 1050000 := by
    have hTrZ := exprOpCount_liftExpr_pure_eq_zero hopEq (e2eInTransitE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) q (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
      (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))) rfl
    have hSafeZ := exprOpCount_liftExpr_pure_eq_zero hopEq (e2eSafeInjE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (2 + 1)
      (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))]) (.fst .v0)) rfl
    have hRka : exprOpCount tbl'
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (ratchetKeyAdmissibleE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
            (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))]) (.snd (.snd .v0)))) ≤ 1050000 := by
      refine (exprOpCount_le_cost tbl' _).trans ((Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr_cost
        (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _).trans ?_)
      rw [Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_ratchetKeyAdmissibleE]
      dsimp only [Expr.cost, Expr.v0]; omega
    dsimp only [otherE, Expr.v0] at hTrZ hSafeZ hRka
    dsimp only [ijPreE2EE, orE, isSomeE, otherE, pGet, e2eGsSt, e2eGsWin, smRRecvE, liftExpr, exprOpCount, Expr.v0, tbl'] at hRka ⊢
    rw [hTrZ, hSafeZ]; omega
  change compOpSampCount tbl' stbl (hop2IjArmC C K Dh encPt encT decT lam M q qep k) ≤ 6600000
  auto_op_count [exprOpCount_wk1Expr_local, exprOpCount_renExpr_local,
    compOpSampCount_wk1Comp_local, compOpSampCount_renComp_local,
    hEmbedEq, hStepC, hPureOp, hPureOpC, hPtEqOp, hGrp1, hCrv1, hDec1,
    hDrRecvC, hPrepDH, hHasSc, hSendReal, hNeedsDH, hBadAt, hIjPre, hIjPost]

private theorem trPreE2EC_opSampCountNonPtEq_le (qep : ℕ) :
    compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (ptStblC ℓ Pt)
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl (trPreE2EC C K encT decT qep)) ≤ 10 := by
  dsimp only [trPreE2EC, e2eSamIfNec512C, liftCompCoins, compOpSampCount]
  have h1 := exprOpCount_liftExpr_pure_eq_zero (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fun _ => rfl)
    (orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)) :
      Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT)
        [.prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512)))] .bool) rfl
  have h2 := exprOpCount_liftExpr_pure_eq_zero (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fun _ => rfl)
    (e2eEpMgmtE 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0) :
      Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT)
        [.prod CryptoVerification.E2E.Costed.BV512 .bool,
         .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512)))] _) rfl
  rw [h1, h2]
  simp only [liftExpr, exprOpCount, Expr.v0, Expr.v1, Expr.v2,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.coinE2ESamplers,
    Computational.Proofs.E2E.Dsl.DrSessionSim.mkE2ECoinSamplers,
    liftCompCoins, Nat.add_zero, Nat.zero_add, max_eq_right, zero_le]
  dsimp only [tblC, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSampComp,
    compOpSampCount, exprOpCount, ptStblC]; simp

private theorem chPreE2EC_opSampCountNonPtEq_le (qep : ℕ) :
    compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (ptStblC ℓ Pt)
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl (chPreE2EC C K encT decT qep)) ≤ 10 := by
  dsimp only [chPreE2EC, e2eSamIfNec512C, liftCompCoins, compOpSampCount]
  let inpT : Ty (e2eSig ℓ) := .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
    (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))))
  have h1 := exprOpCount_liftExpr_pure_eq_zero (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fun _ => rfl)
    (orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)) : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [inpT] .bool) rfl
  have h2 := exprOpCount_liftExpr_pure_eq_zero (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fun _ => rfl)
    (e2eEpMgmtE 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0) : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [.prod CryptoVerification.E2E.Costed.BV512 .bool, inpT] _) rfl
  have h3 := exprOpCount_liftExpr_pure_eq_zero (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fun _ => rfl)
    (Expr.not (e2eSafeChE 3 .v0 (.fst (.snd .v2))) : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [e2eGsTy ℓ, .prod CryptoVerification.E2E.Costed.BV512 .bool, inpT] .bool) rfl
  dsimp only [inpT] at h1 h2 h3; rw [h1, h2, h3]
  simp only [liftExpr, e2eGsB, exprOpCount, Expr.v0, Expr.v1, Expr.v2,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.coinE2ESamplers,
    Computational.Proofs.E2E.Dsl.DrSessionSim.mkE2ECoinSamplers,
    liftCompCoins, Nat.add_zero, Nat.zero_add, max_eq_right, zero_le]
  dsimp only [tblC, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSampComp,
    compOpSampCount, exprOpCount, ptStblC]; simp

private theorem drCrArmC_opSampCountNonPtEq_eq (q : ℕ) :
    compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (ptStblC ℓ Pt)
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
        (drCrArmC q (.fst .v0) (.snd .v0) :
          Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (coinOnlyIface ℓ Pt)) [.prod (e2eGsTy ℓ) .bool] _)) = 0 := by
  dsimp only [drCrArmC, liftCompCoins, compOpSampCount]
  let tCr : List (Ty (e2eSig ℓ)) := [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool]
  have hCondZ := exprOpCount_liftExpr_pure_eq_zero (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fun _ => rfl)
    (orE (e2eGsWin (.fst .v0)) (orE (.not (e2eCorrAllowedE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) q (.fst .v0) (.snd .v0)))
      (orE (e2eInWindowE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (.fst .v0) (.snd .v0))
        (.not (e2eCorrOKE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (.fst .v0) (.snd .v0))))) :
      Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) tCr .bool) rfl
  have hBr2Z := exprOpCount_liftExpr_pure_eq_zero (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fun _ => rfl)
    (.pair (smRCorrE (.some (pGet (e2eGsSt (.fst .v0)) (.snd .v0))))
      (e2eAfterCorrAllowedE (ℓ := ℓ) (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (.fst .v0) (.snd .v0)) :
      Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) tCr _) rfl
  dsimp only [tCr] at hCondZ hBr2Z; rw [hCondZ, hBr2Z]; simp [liftExpr, smRCorrE, exprOpCount, Expr.v0]

set_option maxHeartbeats 400000 in
/-- Mode-generic `compOpSampCount (tblNonPtEq …)` upper bound (`≤ 6,700,000`) on `hop2StepTrackC`,
completely independent of `q` and `qep` under `ℓ < 10 ^ 6` (since all `q`-loops, including
`hop2LookupE`, have `0` non-`ptEq` tabled ops). -/
private theorem hop2StepTrackC_opSampCountNonPtEq_le
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) T')
    (stbl : SampQTbl I T')
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I)
    (hopEq : ∀ o, (tblNonPtEq tbl o).isSome =
      (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o).isSome)
    (hEmbedEq : ∀ {Γ t} (c : Comp (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (coinOnlyIface ℓ Pt) Γ t),
      compOpSampCount (tblNonPtEq tbl) stbl (M.embedCoin c) =
      compOpSampCount (tblC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (ptStblC ℓ Pt) c)
    (hStepC : ∀ {Γ} (c1E : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ BV256)
      (qE : Expr (AOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) Γ PtT),
      compOpSampCount (tblNonPtEq tbl) stbl (M.stepC c1E qE) ≤ exprOpCount (tblNonPtEq tbl) c1E + exprOpCount (tblNonPtEq tbl) qE + 2)
    (q qep k : ℕ) (hℓ : ℓ < 10 ^ 6) :
    compOpSampCount (tblNonPtEq tbl) stbl
      (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k) ≤ 6700000 := by
  let tbl' := tblNonPtEq tbl
  have hPureOp := fun {Γ} o a => exprOpCount_sPureOp hopEq (Γ := Γ) o a
  have hPureOpC := fun {Γ} o a => exprOpCount_sPureOp (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (fun _ => rfl) (Γ := Γ) o a
  have hSOpPure : ∀ {Γ} (o : ReductionDsl.AtomicPureOp) (a : Expr _ Γ (o.dom ℓ Pt)),
      exprOpCount tbl' (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPure
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) = exprOpCount tbl' a := fun o a => by
    have h0 : (tbl' (.inl (.inl (.inl (.inl o))))).isSome = false := hopEq _
    simp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPure, sessPureOp, exprOpCount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
  have hSpqr1 : ∀ {Γ} (o : ReductionDsl.AtomicSpqrKemOp) (a : Expr _ Γ (o.dom ℓ Pt)),
      exprOpCount tbl' (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpSpqr
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a) ≤ exprOpCount tbl' a + 1 :=
    fun _ _ => exprOpCount_op_le_add_one tbl' _ _
  have hTrPre := trPreE2EC_opSampCountNonPtEq_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) qep
  have hChPre := chPreE2EC_opSampCountNonPtEq_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) qep
  have hCrArm := drCrArmC_opSampCountNonPtEq_eq (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
  have hSend := fun isChall => hop2SendAfterPreTrackC_opSampCountNonPtEq_le tbl stbl M hopEq hEmbedEq q hℓ isChall
  have hDlArm := hop2DlArmC_opSampCountNonPtEq_le tbl stbl M hopEq hEmbedEq hStepC q k hℓ
  have hIjArm := hop2IjArmC_opSampCountNonPtEq_le tbl stbl M hopEq hEmbedEq hStepC q qep k hℓ
  change compOpSampCount tbl' stbl (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k) ≤ 6700000
  auto_op_count [exprOpCount_wk1Expr_local, exprOpCount_renExpr_local,
    compOpSampCount_wk1Comp_local, compOpSampCount_renComp_local,
    hEmbedEq, hPureOp, hPureOpC, hSOpPure, hSpqr1,
    hSend, hDlArm, hIjArm, hTrPre, hChPre, hCrArm]

end WithSample

end Core

/-- **Unconditional `spkHopBudgetN q qep ℓ` bound on lifted non-`.ptEq` primitive queries
(`wOpSampNonPtEq`) of `(v1SpkHaltedTier1 …).hop2PrgRedK k` (`#28`, `k < spkSwapHybridCount`).** -/
theorem v1SpkHaltedTier1_hop2PrgRedK_wOpSampNonPtEq_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrgRedK
        k)).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  let I := coinOnlyIface ℓ Pt; let Emb := coinEmb (sessPrimSpec ℓ Pt)
  let tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam; let stbl := ptStblC ℓ Pt
  let wTag := wOpSampNonPtEq I Emb tbl stbl
  have hBudGe := spkHopBudgetN_ge q qep ℓ
  rw [liftSessCoinBaseRed_totalQueries]; dsimp only [v1SpkHaltedTier1]
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk]; unfold spkHop2PrgProgHaltedTier1
  split_ifs with hguard
  · rcases hguard with ⟨hℓ, _⟩
    dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed, ReductionDsl.OpQuery.liftRed, CostedReduction.totalQueries]
    have hInit : (liftC I Emb tbl stbl (prgCoinMode.embedCoin
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k))).queries wTag (fun _ => 0) ≤ 70000 :=
      ((liftC_queries_wOpSampNonPtEq_le I Emb tbl stbl _).trans (compOpSampCount_tblNonPtEq_coin_le_cost _)).trans
        (Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight.cost_hop2InitBodyTrackC_tight
          (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)
    have hFin := hop2Fin_queries_le I Emb tbl stbl
    have hStep : (liftC I Emb tbl stbl (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam prgCoinMode
        q (qepClamp qep q) k)).queries wTag (fun _ => 0) ≤ 6700000 :=
      (liftC_queries_wOpSampNonPtEq_le I Emb tbl stbl _).trans
        (hop2StepTrackC_opSampCountNonPtEq_le tbl stbl prgCoinMode (fun _ => rfl) (fun _ => rfl)
          (fun _ _ => by dsimp only [prgCoinMode, sGroupOp, sessGroupOp, compOpSampCount, exprOpCount]; split_ifs <;> omega)
          q (qepClamp qep q) k hℓ)
    change (liftC I Emb tbl stbl _).queries wTag (fun _ => 0) +
      q * (liftC I Emb tbl stbl _).queries wTag (fun _ => 0) + (liftC I Emb tbl stbl _).queries wTag (fun _ => 0) ≤ _
    generalize (liftC I Emb tbl stbl (prgCoinMode.embedCoin _)).queries wTag (fun _ => 0) = qi at hInit ⊢
    generalize (liftC I Emb tbl stbl (hop2StepTrackC _ _ _ _ _ _ _ _ _ _ _)).queries wTag (fun _ => 0) = qs at hStep ⊢
    generalize (liftC I Emb tbl stbl (.ret _)).queries wTag (fun _ => 0) = qf at hFin ⊢
    nlinarith
  · dsimp only [Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon.dummyBoolSessionRed,
      ReductionDsl.OpQuery.liftRed, CostedReduction.totalQueries]
    rw [liftC_ret_queries_zero I Emb tbl stbl _ rfl, liftC_ret_queries_zero I Emb tbl stbl _ rfl,
      liftC_ret_queries_zero I Emb tbl stbl _ rfl]; omega

/-- **Unconditional `spkHopBudgetN q qep ℓ` bound on lifted non-`.ptEq` primitive queries
(`wOpSampNonPtEq`) of `(v1SpkHaltedTier1 …).hop2PrfRedK k` (`#29`, `k < spkSwapHybridCount`).** -/
theorem v1SpkHaltedTier1_hop2PrfRedK_wOpSampNonPtEq_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrfRedK
        k)).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  let I := extractPtPrfBaseIface ℓ Pt; let PrfI := extractPtPrfIface ℓ Pt
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)
  let tbl := sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt (PtPrfG Pt) I
  let wTag := wOpSampNonPtEq (withAtomicSmp I) Emb tbl stbl
  have hBudGe := spkHopBudgetN_ge q qep ℓ
  rw [liftSessBaseRed_totalQueries]; dsimp only [v1SpkHaltedTier1]
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk]; unfold spkHop2PrfProgHaltedTier1
  split_ifs with hguard
  · rcases hguard with ⟨hℓ, _⟩
    dsimp only [spkHop2PrfProgHaltedReal, ReductionDsl.OpQuery.liftRed, CostedReduction.totalQueries]
    have hInit : (liftC PrfI Emb tbl stbl
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)).queries wTag (fun _ => 0) ≤ 70100 :=
      ((liftC_queries_wOpSampNonPtEq_le PrfI Emb tbl stbl _).trans (compOpSampCount_tblNonPtEq_le_cost _)).trans
        (Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight.cost_hop2InitPrfTrackC_tight
          (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)
    have hFin := hop2Fin_queries_le PrfI Emb tbl stbl
    have hStep : (liftC PrfI Emb tbl stbl (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam prfOracleMode
        q (qepClamp qep q) k)).queries wTag (fun _ => 0) ≤ 6700000 :=
      (liftC_queries_wOpSampNonPtEq_le PrfI Emb tbl stbl _).trans
        (hop2StepTrackC_opSampCountNonPtEq_le tbl stbl prfOracleMode
          tblNonPtEq_isSome_eq compOpSampCount_compCoinToPrf_eq
          (fun c1E qE => by change exprOpCount (tblNonPtEq tbl) qE ≤ exprOpCount (tblNonPtEq tbl) c1E + exprOpCount (tblNonPtEq tbl) qE + 2; omega)
          q (qepClamp qep q) k hℓ)
    change (liftC PrfI Emb tbl stbl _).queries wTag (fun _ => 0) +
      q * (liftC PrfI Emb tbl stbl _).queries wTag (fun _ => 0) + (liftC PrfI Emb tbl stbl _).queries wTag (fun _ => 0) ≤ _
    generalize (liftC PrfI Emb tbl stbl (hop2InitPrfTrackC _ _ _ _ _ _ _ _ _ _)).queries wTag (fun _ => 0) = qi at hInit ⊢
    generalize (liftC PrfI Emb tbl stbl (hop2StepTrackC _ _ _ _ _ _ _ _ _ _ _)).queries wTag (fun _ => 0) = qs at hStep ⊢
    generalize (liftC PrfI Emb tbl stbl (.ret _)).queries wTag (fun _ => 0) = qf at hFin ⊢
    nlinarith
  · dsimp only [Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon.dummyBoolSessionRed,
      ReductionDsl.OpQuery.liftRed, CostedReduction.totalQueries]
    rw [liftC_ret_queries_zero PrfI Emb tbl stbl _ rfl, liftC_ret_queries_zero PrfI Emb tbl stbl _ rfl,
      liftC_ret_queries_zero PrfI Emb tbl stbl _ rfl]; omega

end WOpSampNonPtEqBounds

end Computational.Proofs.WordRAM.Session.SpkHop2WOpBound
