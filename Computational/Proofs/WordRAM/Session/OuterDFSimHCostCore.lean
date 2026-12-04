/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import Computational.Proofs.ReductionDsl.Fig8WeightedParts  -- proof-setup: allow-public-import fig8AtomicStepBound in exported *_parts_le signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim  -- proof-setup: allow-public-import challSimDF'PaperProg in exported signature
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import shifted paper prog defs in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds2  -- proof-setup: allow-public-import shifted Dir2 defs in exported signatures
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperBucketPRNG  -- proof-setup: allow-public-import redPRNGAuthDFPaperBucketSplitProg in exported signature
public import Computational.Proofs.ReductionDsl.Fig8ExcessCosts  -- proof-setup: allow-public-import smOpC/ckaOpC/ckaSampC/prngQueryC in exported signatures
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import compCostW in exported signatures
import Computational.Proofs.SessionCostedFig8.ProgBoundsDefs
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.GameHop.ReductionDsl.CostUB
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.ReductionDsl.SM.DeliverForge

/-!
# `compCostW` `*_parts_le` bounds for DF `challSimDF`, `B_cka`, `B_prng`, `B_prng_u`

Internal helper module supporting `Session/OuterDFSimHCost`: exposes non-private copies of
`challSimDF'PaperProg_parts_le`, `redCKAAuthDFShiftedPaperGenProg_parts_le`,
`redPRNGAuthDFShiftedPaperGenProg_parts_le`, and `redPRNGAuthDFPaperBucketSplitProg_parts_le`
without editing `DFProgBoundsPaper`, `DFProgBoundsShifted`, or `DFProgBucketBounds`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (maxForwardJumps)
open _root_.CryptoGames.SM.Construction (Header healEpoch)
open _root_.ReductionDsl (Sig Ty Ops Iface Expr Comp CostedReduction bits bits_le_succ)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (bits_zero bits_one bits_two
  bits_three bits_four)
open Computational.Proofs.GameHop.ReductionDsl.CostUB (compCostUB exprCostUB
  compCost_le_costUB exprCost_le_costUB)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compCostW exprCostW)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound
  bits_le_add_one compCostW_le_of_parts)
open Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (const_le_fig8AtomicStepBound
  linear_le_fig8AtomicStepBound)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts
  (HooksCostBounded authOutE_cost_le bits_le_bits_qep_add bits_succ_le
   cCompContainsE_cost_le cGsSetWin_cost cGsSt_cost cInTransitE_cost_le cRecPos_cost
   cTrivialE_cost_le commitEC_cost_le esAbort_cost esG_cost esH_cost esSetG_cost esSetH_cost
   hooksPRNGC_costBounded implEC_cost_le initPRNGEStateC_cost_le isSomeE_cost
   mAcceptE_cost_le mAfterCorrE_cost_le mB_cost mChallContainsE_cost_le mEpMgmtE_cost_le
   mEpoch_cost mIdx_cost mInTransitE_cost_le mRecordE_cost_le mSafeChE_cost_le
   modeCfgEC_injectFullE_cost_le otherE_cost pGet_cost recPos_cost cGsEpoch_cost
   v0_cost v1_cost v2_cost v3_cost v4_cost v5_cost v6_cost vRecvC_cost_le)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts
  (HooksExcessBounded smOpC smSampC smQueryC ckaOpC ckaSampC ckaQueryC prngQueryC
   cInTransitE_excessUB commitEC_excessUB_le compCostW_le_cost_add_excessUB compExcessUB
   compExcessUB_bind compExcessUB_caseOpt compExcessUB_caseSum compExcessUB_ite
   compExcessUB_query compExcessUB_ret compExcessUB_sample exprExcessUB exprExcessUB_add
   exprExcessUB_sub exprExcessUB_and exprExcessUB_anyB exprExcessUB_bool exprExcessUB_caseOpt
   exprExcessUB_cons exprExcessUB_eqN exprExcessUB_findB exprExcessUB_foldrB exprExcessUB_fst
   exprExcessUB_inl exprExcessUB_inr exprExcessUB_ite exprExcessUB_letE exprExcessUB_lt
   exprExcessUB_modK exprExcessUB_nat exprExcessUB_nil exprExcessUB_none exprExcessUB_not
   exprExcessUB_op exprExcessUB_pair exprExcessUB_snd exprExcessUB_some exprExcessUB_tconst
   exprExcessUB_tget exprExcessUB_tset exprExcessUB_unit exprExcessUB_var
   exprExcessUB_v0 exprExcessUB_v1 exprExcessUB_v2 exprExcessUB_v3 exprExcessUB_v4
   exprExcessUB_v5 exprExcessUB_v6 exprExcessUB_v7 hooksPRNGC_excessBounded
   implEC_excessUB_le initPRNGEStateC_excessUB_le modeCfgEC_injectFullE_excessUB
   optNatLit_excessUB pureEngineExprs_excessUB vRecvC_excessUB_le vSendC_excessUB_le)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
  (cAuthOKE_any_cost_le cCorrAllowedE_cost_le cCorrAllowedPaperE_cost_le cAfterCorrE_cost_le
   cEpMgmtE_any_cost_le cRecordE_any_cost_le cSafeInjE_any_cost_le cTrivialE_any_cost_le
   corrAllowedChoiceE deliverEC_any_cost_le deliverEC_any_excessUB_le
   deliverForgeEC_anyCfg_cost_le deliverForgeEC_anyCfg_excessUB_le
   injectEC_anyCfg_cost_le injectEC_anyCfg_excessUB_le vSendC_any_cost_le)
open scoped Computational.Proofs.ReductionDsl.Notation

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHCostCore

/-! ## §1. `challSimDF'PaperProg_parts_le` -/
section ChallSim
variable
  {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St}
  {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool}
  {eqCt : C → C → Bool}
  {blank : Msg → Msg}
  {injOK : C → Bool}
  {stOK : Party → St → Bool}
  {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)}
  {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

local notation "S_sm" => CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C
local notation "OO_sm" => CryptoGames.SM.smOps init send receive eqMsg eqCt blank injOK stOK φ
local notation "SQ_df" => CryptoGames.SM.smQDF Key St St₂ Msg Coins RCoins C

private lemma mCorrAllowedPaperE_cost_le' {O' : _root_.ReductionDsl.Ops S_sm} (K : ℕ) {Γ}
    (s : _root_.ReductionDsl.Expr O' Γ CryptoGames.SM.mirrorTy) (p : _root_.ReductionDsl.Expr O' Γ .bool) :
    (CryptoGames.SM.mCorrAllowedPaperE K s p).cost ≤ s.cost + p.cost + 20 * K + 20 := by
  have hmax34 : max 3 4 = 4 := rfl
  simp only [CryptoGames.SM.mCorrAllowedPaperE, CryptoGames.SM.mChall, CryptoGames.SM.boolEq,
    CryptoGames.SM.posSender, CryptoGames.SM.otherE, _root_.ReductionDsl.Expr.cost,
    v0_cost, v1_cost, hmax34, Nat.reduceAdd]
  omega

private lemma simTransmitC'DFPaper_cost_le' (qep : ℕ) {Γ}
    (s : _root_.ReductionDsl.Expr OO_sm Γ CryptoGames.SM.mirrorTy) (arg : _root_.ReductionDsl.Expr OO_sm Γ
      (.prod .bool (.prod (.base .msg) (.opt (.base .coins))))) :
    (CryptoGames.SM.simTransmitC'DFPaper (stSort := stSort) (sampKey := sampKey)
      (sampCoins := sampCoins) (sampRCoins := sampRCoins) 3 qep s arg).cost ≤
      s.cost + arg.cost + 5 * _root_.ReductionDsl.bits qep + 1205 := by
  have hb1 : _root_.ReductionDsl.bits 1 = 1 := rfl
  let Γ0 : List (_root_.ReductionDsl.Ty S_sm) :=
    .prod CryptoGames.SM.mirrorTy (.prod .bool (.prod (.base .msg) (.opt (.base .coins)))) :: Γ
  let Γ1 : List (_root_.ReductionDsl.Ty S_sm) := .base .ct :: .opt (.base .ct) :: Γ0
  let Γ2 : List (_root_.ReductionDsl.Ty S_sm) := CryptoGames.SM.mirrorTy :: Γ1
  have hep := mEpMgmtE_cost_le (O' := OO_sm) qep (Γ := Γ1) (.fst .v2) (.fst (.snd .v2)) (.bool false)
  have hrec := mRecordE_cost_le (O' := OO_sm) (Γ := Γ2) .v0 (.fst (.snd .v3))
    (.pair (.pair (.fst (.snd .v3)) (.pair (CryptoGames.SM.pGet (CryptoGames.SM.mEpoch .v0) (.fst (.snd .v3)))
        (.add (CryptoGames.SM.pGet (CryptoGames.SM.mIdx .v0) (.fst (.snd .v3))) (.nat 1))))
      (.pair (.fst (.snd (.snd .v3))) .v1))
    (.bool false)
  simp only [pGet_cost, mEpoch_cost, mIdx_cost,
    v0_cost, v1_cost, v2_cost, v3_cost, _root_.ReductionDsl.Expr.cost, hb1, Nat.reduceAdd] at hep hrec
  simp only [CryptoGames.SM.simTransmitC'DFPaper, _root_.ReductionDsl.Comp.cost,
    _root_.ReductionDsl.Expr.cost, v0_cost, v1_cost, v2_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]
  omega

private lemma simChallC'DFPaper_cost_le' (qep : ℕ) {Γ}
    (s : _root_.ReductionDsl.Expr OO_sm Γ CryptoGames.SM.mirrorTy) (arg : _root_.ReductionDsl.Expr OO_sm Γ
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins)))))) :
    (CryptoGames.SM.simChallC'DFPaper (stSort := stSort) (sampKey := sampKey)
      (sampCoins := sampCoins) (sampRCoins := sampRCoins) 3 qep s arg).cost ≤
      s.cost + arg.cost + 5 * _root_.ReductionDsl.bits qep + 1405 := by
  have hb1 : _root_.ReductionDsl.bits 1 = 1 := rfl
  let Γ0 : List (_root_.ReductionDsl.Ty S_sm) :=
    .prod CryptoGames.SM.mirrorTy
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins))))) :: Γ
  let Γ1 : List (_root_.ReductionDsl.Ty S_sm) := CryptoGames.SM.mirrorTy :: Γ0
  let Γ2 : List (_root_.ReductionDsl.Ty S_sm) := .base .ct :: .opt (.base .ct) :: Γ1
  have hep := mEpMgmtE_cost_le (O' := OO_sm) qep (Γ := Γ0) (.fst .v0) (.fst (.snd .v0)) (.bool false)
  have hsc := mSafeChE_cost_le (O' := OO_sm) (Γ := Γ1) .v0 (.fst (.snd .v1))
  have hrec := mRecordE_cost_le (O' := OO_sm) (Γ := Γ2) .v2 (.fst (.snd .v3))
    (.pair (.pair (.fst (.snd .v3)) (.pair (CryptoGames.SM.pGet (CryptoGames.SM.mEpoch .v2) (.fst (.snd .v3)))
        (.add (CryptoGames.SM.pGet (CryptoGames.SM.mIdx .v2) (.fst (.snd .v3))) (.nat 1))))
      (.pair (.ite (CryptoGames.SM.mB (.fst .v3)) (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3)))) .v0))
    (.bool true)
  simp only [pGet_cost, mEpoch_cost, mIdx_cost, mB_cost, v0_cost, v1_cost, v2_cost, v3_cost,
    _root_.ReductionDsl.Expr.cost, hb1, Nat.reduceAdd] at hep hsc hrec
  simp only [CryptoGames.SM.simChallC'DFPaper, mB_cost, _root_.ReductionDsl.Comp.cost,
    _root_.ReductionDsl.Expr.cost, v0_cost, v1_cost, v2_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]
  omega

private lemma simDeliverCDF_cost_le' (K : ℕ) {Γ} (s : _root_.ReductionDsl.Expr OO_sm Γ CryptoGames.SM.mirrorTy)
    (arg : _root_.ReductionDsl.Expr OO_sm Γ (.prod .bool (.base .ct))) :
    (CryptoGames.SM.simDeliverCDF (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) K s arg).cost ≤ s.cost + arg.cost + 400 * K + 1000 := by
  let Γ0 : List (_root_.ReductionDsl.Ty S_sm) := .prod CryptoGames.SM.mirrorTy (.prod .bool (.base .ct)) :: Γ
  let Γ1 : List (_root_.ReductionDsl.Ty S_sm) := .prod .nat (.prod .nat (.opt (.base .msg))) ::
    CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C ::
    .opt (CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C) :: Γ0
  let Γ2 : List (_root_.ReductionDsl.Ty S_sm) := CryptoGames.SM.recTy :: Γ1
  have hit := mInTransitE_cost_le (init := init) (send := send) (receive := receive)
    (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
    K (Γ := Γ1) (.fst .v3) (CryptoGames.SM.otherE (.fst (.snd .v3))) (.snd (.snd .v3))
  have hcc := mChallContainsE_cost_le (O' := OO_sm) K (Γ := Γ2) (.fst .v4) (CryptoGames.SM.recPos .v0)
  have hacc := mAcceptE_cost_le (O' := OO_sm) K (Γ := Γ2) (.fst .v4) (.fst (.snd .v4)) (CryptoGames.SM.recPos .v0)
  simp only [otherE_cost, recPos_cost, v0_cost, v3_cost, v4_cost,
    _root_.ReductionDsl.Expr.cost, Nat.reduceAdd] at hit hcc hacc
  simp only [CryptoGames.SM.simDeliverCDF, _root_.ReductionDsl.Comp.cost,
    _root_.ReductionDsl.Expr.cost, v0_cost, v1_cost, v3_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]
  omega

private lemma simInjectCDF_cost_le' (K : ℕ) {Γ} (s : _root_.ReductionDsl.Expr OO_sm Γ CryptoGames.SM.mirrorTy)
    (arg : _root_.ReductionDsl.Expr OO_sm Γ (.prod .bool (.base .ct))) :
    (CryptoGames.SM.simInjectCDF (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) K s arg).cost ≤ s.cost + arg.cost + 250 * K + 900 := by
  let Γ0 : List (_root_.ReductionDsl.Ty S_sm) := .prod CryptoGames.SM.mirrorTy (.prod .bool (.base .ct)) :: Γ
  let Γ1 : List (_root_.ReductionDsl.Ty S_sm) := .prod .nat (.prod .nat (.opt (.base .msg))) ::
    CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C ::
    .opt (CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C) :: Γ0
  have hacc := mAcceptE_cost_le (O' := OO_sm) K (Γ := Γ1) (.fst .v3) (.fst (.snd .v3))
    (.pair (CryptoGames.SM.otherE (.fst (.snd .v3))) (.pair (.fst .v0) (.fst (.snd .v0))))
  simp only [otherE_cost, v0_cost, v3_cost, _root_.ReductionDsl.Expr.cost, Nat.reduceAdd] at hacc
  simp only [CryptoGames.SM.simInjectCDF, _root_.ReductionDsl.Comp.cost,
    _root_.ReductionDsl.Expr.cost, v0_cost, v1_cost, v3_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]
  omega

private lemma simCorrCDFPaper_cost_le' (K : ℕ) {Γ} (s : _root_.ReductionDsl.Expr OO_sm Γ CryptoGames.SM.mirrorTy)
    (p : _root_.ReductionDsl.Expr OO_sm Γ .bool) :
    (CryptoGames.SM.simCorrCDFPaper (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) K s p).cost ≤ s.cost + p.cost + 420 * K + 4100 := by
  let Γ0 : List (_root_.ReductionDsl.Ty S_sm) := .prod CryptoGames.SM.mirrorTy .bool :: Γ
  let Γ1 : List (_root_.ReductionDsl.Ty S_sm) := .opt (.base stSort) :: Γ0
  have hca := mCorrAllowedPaperE_cost_le' (O' := OO_sm) K (Γ := Γ0) (.fst .v0) (.snd .v0)
  have hac := mAfterCorrE_cost_le (O' := OO_sm) K (Γ := Γ1) (.fst .v1) (.snd .v1)
  simp only [v0_cost, v1_cost, _root_.ReductionDsl.Expr.cost, Nat.reduceAdd] at hca hac
  simp only [CryptoGames.SM.simCorrCDFPaper, isSomeE_cost, _root_.ReductionDsl.Comp.cost,
    _root_.ReductionDsl.Expr.cost, v0_cost, v1_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]
  omega

private lemma simDeliverForgeCDF_cost_le' (K : ℕ) {Γ}
    (s : _root_.ReductionDsl.Expr OO_sm Γ CryptoGames.SM.mirrorTy)
    (arg : _root_.ReductionDsl.Expr OO_sm Γ (.prod .bool (.prod (.base .ct) (.base .ct)))) :
    (CryptoGames.SM.simDeliverForgeCDF (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) K s arg).cost ≤ s.cost + arg.cost + 250 * K + 900 := by
  let Γ0 : List (_root_.ReductionDsl.Ty S_sm) :=
    .prod CryptoGames.SM.mirrorTy (.prod .bool (.prod (.base .ct) (.base .ct))) :: Γ
  let Γ1 : List (_root_.ReductionDsl.Ty S_sm) := .prod .nat (.prod .nat (.opt (.base .msg))) ::
    CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C ::
    .opt (CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C) :: Γ0
  have hacc := mAcceptE_cost_le (O' := OO_sm) K (Γ := Γ1) (.fst .v3) (.fst (.snd .v3))
    (.pair (CryptoGames.SM.otherE (.fst (.snd .v3))) (.pair (.fst .v0) (.fst (.snd .v0))))
  simp only [otherE_cost, v0_cost, v3_cost, _root_.ReductionDsl.Expr.cost, Nat.reduceAdd] at hacc
  simp only [CryptoGames.SM.simDeliverForgeCDF, _root_.ReductionDsl.Comp.cost,
    _root_.ReductionDsl.Expr.cost, v0_cost, v1_cost, v3_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]
  omega

private lemma simHandleC'DFPaper_cost_le' (K qep : ℕ) :
    (CryptoGames.SM.simHandleC'DFPaper (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
      K 3 qep).cost ≤ 5 * _root_.ReductionDsl.bits qep + 420 * K + 4205 := by
  let trQ : _root_.ReductionDsl.Ty S_sm := .prod .bool (.prod (.base .msg) (.opt (.base .coins)))
  let chQ : _root_.ReductionDsl.Ty S_sm :=
    .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins))))
  let dlQ : _root_.ReductionDsl.Ty S_sm := .prod .bool (.base .ct)
  let dfQ : _root_.ReductionDsl.Ty S_sm := .prod .bool (.prod (.base .ct) (.base .ct))
  let s1 : _root_.ReductionDsl.Ty S_sm := .sum (.sum (.sum (.sum trQ chQ) dlQ) dlQ) .bool
  let s2 : _root_.ReductionDsl.Ty S_sm := .sum (.sum (.sum trQ chQ) dlQ) dlQ
  let s3 : _root_.ReductionDsl.Ty S_sm := .sum (.sum trQ chQ) dlQ
  let s4 : _root_.ReductionDsl.Ty S_sm := .sum trQ chQ
  have hb_tr := simTransmitC'DFPaper_cost_le' (init := init) (send := send) (receive := receive)
    (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
    (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
    qep (Γ := trQ :: s4 :: s3 :: s2 :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) .v5 .v0
  have hb_ch := simChallC'DFPaper_cost_le' (init := init) (send := send) (receive := receive)
    (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
    (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
    qep (Γ := chQ :: s4 :: s3 :: s2 :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) .v5 .v0
  have hb_dl := simDeliverCDF_cost_le' (init := init) (send := send) (receive := receive)
    (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
    (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
    K (Γ := dlQ :: s3 :: s2 :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) .v4 .v0
  have hb_ij := simInjectCDF_cost_le' (init := init) (send := send) (receive := receive)
    (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
    (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
    K (Γ := dlQ :: s2 :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) .v3 .v0
  have hb_cr := simCorrCDFPaper_cost_le' (init := init) (send := send) (receive := receive)
    (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
    (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
    K (Γ := .bool :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) .v2 .v0
  have hb_df := simDeliverForgeCDF_cost_le' (init := init) (send := send) (receive := receive)
    (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
    (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
    K (Γ := dfQ :: [CryptoGames.SM.mirrorTy, SQ_df]) .v1 .v0
  simp only [v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, v5_cost] at hb_tr hb_ch hb_dl hb_ij hb_cr hb_df
  simp only [CryptoGames.SM.simHandleC'DFPaper, _root_.ReductionDsl.Comp.cost,
    _root_.ReductionDsl.Expr.cost, v0_cost, v1_cost, Nat.reduceAdd]
  omega

private lemma simHandleC'DFPaper_excessUB_le' (K qep : ℕ) : compExcessUB smOpC smSampC smQueryC
      (CryptoGames.SM.simHandleC'DFPaper (init := init) (send := send) (receive := receive)
        (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
        (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
        K 3 qep) ≤ 400 * K + 1000000 := by
  simp only [CryptoGames.SM.simHandleC'DFPaper, CryptoGames.SM.simTransmitC'DFPaper,
    CryptoGames.SM.simChallC'DFPaper, CryptoGames.SM.simDeliverCDF, CryptoGames.SM.simInjectCDF,
    CryptoGames.SM.simCorrCDFPaper, CryptoGames.SM.simDeliverForgeCDF,
    CryptoGames.SM.mCorrAllowedPaperE, CryptoGames.SM.mEpMgmtE, CryptoGames.SM.mSafeChE,
    CryptoGames.SM.mLeakE, CryptoGames.SM.mRecordE, CryptoGames.SM.mInTransitE,
    CryptoGames.SM.mDeleteE, CryptoGames.SM.mAcceptE, CryptoGames.SM.mChallContainsE,
    CryptoGames.SM.mAfterCorrE, CryptoGames.SM.mMk, CryptoGames.SM.mSt, CryptoGames.SM.mB,
    CryptoGames.SM.mWin, CryptoGames.SM.mEpoch, CryptoGames.SM.mIdx, CryptoGames.SM.mTL,
    CryptoGames.SM.mTrans, CryptoGames.SM.mChall, CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc,
    CryptoGames.SM.mLeaks, CryptoGames.SM.mCorrs, CryptoGames.SM.recPos, CryptoGames.SM.recCt,
    CryptoGames.SM.isSomeE, CryptoGames.SM.otherE, CryptoGames.SM.pGet, CryptoGames.SM.pSet,
    CryptoGames.SM.sendsInE, CryptoGames.SM.healedByE, CryptoGames.SM.leN, CryptoGames.SM.maxN,
    CryptoGames.SM.maxOptE, CryptoGames.SM.maxAccSet, CryptoGames.SM.maxAccGet,
    CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
    CryptoGames.SM.boolEq, smOpC, smQueryC,
    exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_v4,
    exprExcessUB_v5,
    exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat,
    exprExcessUB_none, exprExcessUB_nil, exprExcessUB_add,
    exprExcessUB_modK, exprExcessUB_lt,
    exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite,
    exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_inl,
    exprExcessUB_inr, exprExcessUB_some, exprExcessUB_caseOpt,
    exprExcessUB_letE, exprExcessUB_op, exprExcessUB_cons,
    exprExcessUB_findB, exprExcessUB_anyB,
    exprExcessUB_foldrB, exprExcessUB_tget,
    exprExcessUB_tset, compExcessUB_ret, compExcessUB_bind, compExcessUB_ite,
    compExcessUB_caseOpt, compExcessUB_caseSum, compExcessUB_query,
    Nat.reduceAdd, Nat.zero_add, Nat.add_zero, Nat.mul_zero]
  omega

theorem challSimDF'PaperProg_parts_le (q qep : ℕ) :
    let P := CryptoGames.SM.challSimDF'PaperProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    compCostW smOpC smSampC smQueryC P.init + compCostW smOpC smSampC smQueryC P.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro P
  have hi : compCostW smOpC smSampC smQueryC P.init ≤ 700 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    refine compCostW_le_of_parts (a := 200) (b := 500) ?_ ?_ (by omega)
    · rw [CryptoGames.SM.simInitCDF_cost]; decide
    · simp [CryptoGames.SM.simInitCDF, CryptoGames.SM.mMk, smSampC]
  have hf : compCostW smOpC smSampC smQueryC P.finish ≤ 20 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    exact compCostW_le_of_parts (a := 10) (b := 0) (by simp only [ReductionDsl.Comp.cost, v1_cost]; decide)
      (by simp only [compExcessUB_ret, exprExcessUB_v1]; decide) (by omega)
  have hh : compCostW smOpC smSampC smQueryC P.handle ≤
      5 * _root_.ReductionDsl.bits qep + 820 * (q + 1) + 1004205 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    exact compCostW_le_of_parts (simHandleC'DFPaper_cost_le' q qep)
      (simHandleC'DFPaper_excessUB_le' q qep) (by omega)
  refine ⟨(Nat.add_le_add_right (Nat.add_le_add hi hf) 100000).trans
    (const_le_fig8AtomicStepBound (by decide)), ?_⟩
  refine (Nat.add_le_add_right hh 200000).trans ?_
  refine (le_of_eq ?_).trans (linear_le_fig8AtomicStepBound (k := 5) (a := 820)
    (b := 1204205) (q := q) (qep := qep) (by decide) (by decide) (by decide))
  ring

end ChallSim

/-! ## §2. Shifted `B_cka` / `B_prng` `*_parts_le` -/
section Shifted

private lemma bits_le_bits_qep_add3 {x qep : ℕ} (hx : x ≤ qep + 3) :
    _root_.ReductionDsl.bits x ≤ _root_.ReductionDsl.bits qep + 3 := by
  have h1 := bits_succ_le qep; have hm := _root_.ReductionDsl.bits_mono hx
  have h2 : _root_.ReductionDsl.bits (qep + 2) ≤ _root_.ReductionDsl.bits (qep + 1) + 1 := bits_succ_le (qep + 1)
  have h3 : _root_.ReductionDsl.bits (qep + 3) ≤ _root_.ReductionDsl.bits (qep + 2) + 1 :=
    bits_succ_le (qep + 2); omega

private lemma healEpoch_some_sub_le {l t : ℕ} (hl : l ≤ t) :
    CryptoGames.SM.Construction.healEpoch (some (l - 1)) ≤ t + 2 := by
  simp only [CryptoGames.SM.Construction.healEpoch]; omega

private lemma le_fig8AtomicStepBound_linear {q qep k a b : ℕ}
    (hk : k ≤ 200) (ha : a ≤ 100000) (hb : b ≤ 25000000) :
    k * _root_.ReductionDsl.bits qep + a * (q + 1) + b ≤ fig8AtomicStepBound q qep := by
  unfold fig8AtomicStepBound; dsimp only
  have hk' := Nat.mul_le_mul_right (_root_.ReductionDsl.bits qep) hk
  have ha' := Nat.mul_le_mul_right (q + 1) ha
  generalize _root_.ReductionDsl.bits qep = bq at hk' ⊢
  generalize (q + 1) * (3 * bq + 60) = qbq
  generalize (q + 1) * (maxForwardJumps + 1) = B; generalize q + 1 = L at ha' ⊢; omega

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → M → SS × E}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" => CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

private lemma hdrEqE_cost_le {Γ'}
    (c₁ c₂ : Expr OO_cka Γ' (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    (CryptoGames.SM.Engine.hdrEqE c₁ c₂).cost ≤ c₁.cost + c₂.cost + 40 := by
  have hmax11 : max 1 1 = 1 := rfl; have hmax14 : max 1 4 = 4 := rfl
  simp only [CryptoGames.SM.Engine.hdrEqE, CryptoGames.SM.Engine.optTEqE, CryptoGames.CKA.ckaOps, ReductionDsl.Expr.cost,
    v0_cost, v1_cost, hmax11, hmax14, Nat.reduceAdd]; omega

private lemma deliverForgeEC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : _root_.ReductionDsl.Iface S_cka (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : _root_.ReductionDsl.Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L qep : ℕ)
    (mo : CryptoGames.SM.Construction.Mode) (hhk : HooksCostBounded hk H) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)
      (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)))) :
    (CryptoGames.SM.Engine.deliverForgeEC hk L 3 qep (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) es arg).cost ≤
      es.cost + arg.cost + 3 * H + 650 * L +
        _root_.ReductionDsl.bits qep + _root_.ReductionDsl.bits mo.tStar + 5010 := by
  have hqep1 := bits_succ_le qep
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let hdrCtT := CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let decT : _root_.ReductionDsl.Ty S_cka := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ0 := .prod (CryptoGames.SM.Engine.esTy vpT hsT) (.prod .bool (.prod hdrCtT hdrCtT)) :: Γ'
  let Γ1 : List (_root_.ReductionDsl.Ty S_cka) := CryptoGames.SM.Engine.cRecTy :: Γ0
  let Γ2 : List (_root_.ReductionDsl.Ty S_cka) := decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ1
  have hit0 := cInTransitE_cost_le (vpT := vpT) L (Γ' := Γ0)
    (CryptoGames.SM.Engine.esG (O' := OO_cka) (.fst .v0)) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
  have hit1 := cInTransitE_cost_le (vpT := vpT) L (Γ' := Γ1)
    (CryptoGames.SM.Engine.esG (O' := OO_cka) (.fst .v1)) (CryptoGames.SM.otherE (.fst (.snd .v1))) (.snd (.snd (.snd .v1)))
  have hcc1 := cCompContainsE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' := Γ1)
    (CryptoGames.SM.Engine.esG (.fst .v1)) (CryptoGames.SM.Engine.cRecPos .v0)
  have hhe1 := hdrEqE_cost_le (Γ' := Γ1) (.fst (.snd (.snd (ReductionDsl.Expr.v1 (O := OO_cka)))))
    (.snd (.snd (.snd .v1)))
  have hvr := vRecvC_cost_le hk H hhk (Γ' := Γ1) (CryptoGames.SM.Engine.esH (.fst .v1))
    (CryptoGames.SM.Engine.esG (.fst .v1)) (.fst (.snd .v1))
    (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt (CryptoGames.SM.Engine.esG (.fst .v1))) (.fst (.snd .v1)))
    (.snd (.snd (.snd .v1))) .none
  have htr := cTrivialE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' := Γ2) (CryptoGames.SM.Engine.esG (.fst .v4))
    (.pair (CryptoGames.SM.otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hcm := commitEC_cost_le hk H L hhk (Γ' := Γ2) (CryptoGames.SM.Engine.esSetH (.fst .v4) (.snd .v2))
    (CryptoGames.SM.Engine.esG (.fst .v4)) (.fst (.snd .v4))
    (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt (CryptoGames.SM.Engine.esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0)
    (.pair (CryptoGames.SM.otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hij := modeCfgEC_injectFullE_cost_le (O' := OO_cka) mo (Γ' := Γ2) (.fst (.snd .v0))
  simp only [esG_cost, esH_cost, esSetH_cost, pGet_cost, cGsSt_cost, cRecPos_cost, otherE_cost,
    ReductionDsl.Expr.cost, v0_cost, v1_cost, v2_cost, v4_cost, Nat.reduceAdd]
    at hit0 hit1 hcc1 hhe1 hvr htr hcm hij
  simp only [CryptoGames.SM.Engine.deliverForgeEC, CryptoGames.SM.orE, CryptoGames.SM.isSomeE, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.posEpoch, cRecPos_cost, esG_cost, esAbort_cost, esSetH_cost, esSetG_cost, cGsSetWin_cost,
    ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, Nat.reduceAdd]; omega

private lemma cAfterCorrShiftedE_cost_le_cAfterCorrE {O' : _root_.ReductionDsl.Ops S_cka}
    {vpT : _root_.ReductionDsl.Ty S_cka} (L l : ℕ) {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (CryptoGames.SM.Engine.cAfterCorrShiftedE L l s p).cost ≤
      (CryptoGames.SM.Engine.cAfterCorrE L s p).cost + 36 * _root_.ReductionDsl.bits l + 650 := by
  have hl1 := _root_.ReductionDsl.bits_mono (Nat.sub_le l 1)
  have hb1 : _root_.ReductionDsl.bits 1 = 1 := rfl
  simp only [CryptoGames.SM.Engine.cAfterCorrShiftedE, CryptoGames.SM.Engine.cAfterCorrE, CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.cLeakE,
    CryptoGames.SM.maxOptE, CryptoGames.SM.maxN, CryptoGames.SM.leN, CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.pGet, CryptoGames.SM.Engine.cRecPos, CryptoGames.SM.posSender,
    CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx,
    CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp,
    CryptoGames.SM.Engine.cGsMaxAcc, CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs,
    ReductionDsl.Expr.cost, v0_cost, v1_cost, v2_cost, hb1, Nat.reduceAdd]; omega

private lemma leakDoomE_cost_le_add {O' : _root_.ReductionDsl.Ops S_cka}
    {vpT : _root_.ReductionDsl.Ty S_cka} (L : ℕ) (π : CryptoGames.SM.Engine.Policy) {Γ'}
    (g g₁ g₂ : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) {d : ℕ} (h : g₁.cost ≤ g₂.cost + d) :
    (CryptoGames.SM.Engine.leakDoomE L π g g₁).cost ≤ (CryptoGames.SM.Engine.leakDoomE L π g g₂).cost + d := by
  simp only [CryptoGames.SM.Engine.leakDoomE, ReductionDsl.Expr.cost]; omega

private lemma corrECShifted_cost_le_corrEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : _root_.ReductionDsl.Iface S_cka (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : _root_.ReductionDsl.Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L l : ℕ) (π : CryptoGames.SM.Engine.Policy) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (p : Expr OO_cka Γ' .bool) : (CryptoGames.SM.Engine.corrECShifted hk L l π es p).cost ≤
      (CryptoGames.SM.Engine.corrEC hk L π es p).cost + 72 * _root_.ReductionDsl.bits l + 1300 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let psT := CryptoGames.CKA.ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
  let Γ0 : List (_root_.ReductionDsl.Ty S_cka) := .prod (CryptoGames.SM.Engine.esTy vpT hsT) .bool :: Γ'
  let Γ1 : List (_root_.ReductionDsl.Ty S_cka) := psT :: .prod (.opt psT) hsT :: Γ0
  have hac0 := cAfterCorrShiftedE_cost_le_cAfterCorrE (O' := OO_cka) (vpT := vpT) L l (Γ' := Γ0)
    (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0)
  have hld := leakDoomE_cost_le_add (O' := OO_cka) (vpT := vpT) L π (Γ' := Γ0)
    (CryptoGames.SM.Engine.esG (.fst .v0))
    (CryptoGames.SM.Engine.cAfterCorrShiftedE L l (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0))
    (CryptoGames.SM.Engine.cAfterCorrE L (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0)) (Nat.add_assoc _ _ _ ▸ hac0)
  have hac1 := cAfterCorrShiftedE_cost_le_cAfterCorrE (O' := OO_cka) (vpT := vpT) L l (Γ' := Γ1)
    (CryptoGames.SM.Engine.esG (.fst .v2)) (.snd .v2)
  simp only [CryptoGames.SM.Engine.corrECShifted, CryptoGames.SM.Engine.corrEC, CryptoGames.SM.orE, CryptoGames.SM.Engine.esMk,
    ReductionDsl.Comp.cost, ReductionDsl.Expr.cost]; omega

private lemma add_eq_both {a1 a2 b1 b2 : ℕ} (ha : a1 = a2) (hb : b1 = b2) : a1 + b1 + 1 = a2 + b2 + 1 := by omega
private lemma max_eq_right {a1 a2 b c1 c2 : ℕ} (ha : a1 = a2) (hc : c1 = c2) :
    a1 + max b c1 + 1 = a2 + max b c2 + 1 := by omega
private lemma cEpMgmtE_cost_2_eq_3 {O' : _root_.ReductionDsl.Ops S_cka}
    {vpT : _root_.ReductionDsl.Ty S_cka} {Γ'} (qep : ℕ)
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p bad : Expr O' Γ' .bool) :
    (CryptoGames.SM.Engine.cEpMgmtE 2 qep s p bad).cost = (CryptoGames.SM.Engine.cEpMgmtE 3 qep s p bad).cost := rfl
private lemma cSafeCh_or_cost_2_eq_3 {O' : _root_.ReductionDsl.Ops S_cka} {vpT : _root_.ReductionDsl.Ty S_cka} {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p b : Expr O' Γ' .bool) :
    (CryptoGames.SM.orE (.not (CryptoGames.SM.Engine.cSafeChE 2 s p)) b).cost =
      (CryptoGames.SM.orE (.not (CryptoGames.SM.Engine.cSafeChE 3 s p)) b).cost := rfl
private lemma implEC_cost_arith {c d e f g h1 h2 i j m tr2 tr3 ch2 ch3 del inj2 inj3 cr0 cr1 cr2 bl bt : ℕ}
    (htr : tr2 = tr3) (hch : ch2 = ch3) (hij : inj2 ≤ inj3 + (bt + 81))
    (hcr0 : cr0 ≤ cr1) (hcr1 : cr1 ≤ cr2 + 72 * bl + 1300) : c + (d + max (e + max (f + max
      (g + max (tr2 + h1 + 1) (ch2 + h2 + 1) + 1) (del + i + 1) + 1)
      (inj2 + j + 1) + 1) (cr0 + m + 1) + 1) + 1 ≤
    c + (d + max (e + max (f + max (g + max (tr3 + h1 + 1) (ch3 + h2 + 1) + 1) (del + i + 1) + 1)
      (inj3 + j + 1) + 1) (cr2 + m + 1) + 1) + 1 + 72 * bl + bt + 1400 := by omega

private lemma implECShiftedPaperGen_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : _root_.ReductionDsl.Iface S_cka (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : _root_.ReductionDsl.Ty S_cka}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L l Δ qep maxSkip tStar : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka) (π : CryptoGames.SM.Engine.Policy)
    (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2)) {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (q : Expr OO_cka Γ' (CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) :
    (CryptoGames.SM.Engine.implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar cfg π es q).cost ≤
      (CryptoGames.SM.Engine.implEC hk L 3 qep maxSkip cfg π es q).cost +
        72 * _root_.ReductionDsl.bits l + _root_.ReductionDsl.bits tStar + 1400 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let smQ := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  let Γ_base := .prod (CryptoGames.SM.Engine.esTy vpT hsT) smQ :: Γ'
  let smQ1 := match smQ with | .sum a _ => a | t => t
  let smQ2 := match smQ1 with | .sum a _ => a | t => t
  let smQ3 := match smQ2 with | .sum a _ => a | t => t
  let trQ := match smQ3 with | .sum a _ => a | t => t
  let chQ := match smQ3 with | .sum _ b => b | t => t
  let ijG := .prod .bool (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E) :: smQ1 :: Γ_base
  have hcr0 := CryptoGames.SM.Engine.corrECShiftedPaper_cost_le hk L l π (Γ' := .bool :: Γ_base) (.fst .v1) .v0
  have hcr1 := corrECShifted_cost_le_corrEC hk L l π (Γ' := .bool :: Γ_base) (.fst .v1) .v0
  rcases hbΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hij : (CryptoGames.SM.Engine.injectECGen false hk L 3 qep tStar cfg (Γ' := ijG) (.fst .v2) .v0).cost ≤
        (CryptoGames.SM.Engine.injectEC hk L 3 qep cfg (Γ' := ijG) (.fst .v2) .v0).cost +
          (_root_.ReductionDsl.bits tStar + 81) := Nat.le_add_right _ _
    dsimp only [CryptoGames.SM.Engine.implECShiftedPaperGen, CryptoGames.SM.Engine.implEC, ReductionDsl.Comp.cost]
    with_reducible exact implEC_cost_arith rfl rfl hij hcr0 hcr1
  · let trG := trQ :: smQ3 :: smQ2 :: smQ1 :: Γ_base
    let chG := chQ :: smQ3 :: smQ2 :: smQ1 :: Γ_base
    have htr : (CryptoGames.SM.Engine.transmitEC hk L 2 qep π (Γ' := trG) (.fst .v4) .v0).cost =
        (CryptoGames.SM.Engine.transmitEC hk L 3 qep π (Γ' := trG) (.fst .v4) .v0).cost := by
      dsimp only [CryptoGames.SM.Engine.transmitEC, ReductionDsl.Comp.cost]
      with_reducible apply add_eq_both rfl
      with_reducible apply max_eq_right rfl
      with_reducible apply max_eq_right (cEpMgmtE_cost_2_eq_3 qep _ _ _)
      with_reducible apply max_eq_right rfl
      with_reducible apply add_eq_both rfl
      with_reducible apply max_eq_right rfl
      rfl
    have hch : (CryptoGames.SM.Engine.challEC hk L 2 qep cfg π (Γ' := chG) (.fst .v4) .v0).cost =
        (CryptoGames.SM.Engine.challEC hk L 3 qep cfg π (Γ' := chG) (.fst .v4) .v0).cost := by
      dsimp only [CryptoGames.SM.Engine.challEC, ReductionDsl.Comp.cost]
      with_reducible apply add_eq_both rfl
      with_reducible apply max_eq_right rfl
      with_reducible apply max_eq_right (cEpMgmtE_cost_2_eq_3 qep _ _ _)
      with_reducible apply max_eq_right (cSafeCh_or_cost_2_eq_3 _ _ _)
      with_reducible apply max_eq_right rfl
      with_reducible apply add_eq_both rfl
      with_reducible apply max_eq_right rfl
      rfl
    have hij : (CryptoGames.SM.Engine.injectECGen true hk L 2 qep tStar cfg (Γ' := ijG) (.fst .v2) .v0).cost ≤
        (CryptoGames.SM.Engine.injectEC hk L 3 qep cfg (Γ' := ijG) (.fst .v2) .v0).cost +
          (_root_.ReductionDsl.bits tStar + 81) :=
      CryptoGames.SM.Engine.injectECB1_cost_le_injectEC hk L qep tStar cfg (Γ' := ijG) (.fst .v2) .v0
    dsimp only [CryptoGames.SM.Engine.implECShiftedPaperGen, CryptoGames.SM.Engine.implEC, ReductionDsl.Comp.cost]
    with_reducible exact implEC_cost_arith htr hch hij hcr0 hcr1

private lemma deliverForgeECGen_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : _root_.ReductionDsl.Iface S_cka (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : _root_.ReductionDsl.Ty S_cka}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L Δ qep tStar : ℕ)
    (mo : CryptoGames.SM.Construction.Mode) (hhk : HooksCostBounded hk H)
    (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2)) {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)
      (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)))) :
    (CryptoGames.SM.Engine.deliverForgeECGen b1 hk L Δ qep tStar (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) es arg).cost ≤
      es.cost + arg.cost + 3 * H + 650 * L + _root_.ReductionDsl.bits qep + _root_.ReductionDsl.bits mo.tStar +
        _root_.ReductionDsl.bits tStar + 5100 := by
  have hdf := deliverForgeEC_cost_le hk H L qep mo hhk es arg
  rcases hbΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [CryptoGames.SM.Engine.deliverForgeECGen, Bool.false_eq_true, ↓reduceIte]; omega
  · have hb := CryptoGames.SM.Engine.deliverForgeECB1_cost_le_deliverForgeEC hk L qep tStar
      (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) es arg
    simp only [CryptoGames.SM.Engine.deliverForgeECGen, ↓reduceIte]; omega

private lemma hdrEqE_excessUB_le (B0 : ℕ) {Γ'}
    (c₁ c₂ : Expr OO_cka Γ' (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    exprExcessUB (ckaOpC B0) (CryptoGames.SM.Engine.hdrEqE c₁ c₂) ≤
      exprExcessUB (ckaOpC B0) c₁ + exprExcessUB (ckaOpC B0) c₂ + 300 := by
  simp only [CryptoGames.SM.Engine.hdrEqE, CryptoGames.SM.Engine.optTEqE, CryptoGames.CKA.ckaOps, ckaOpC,
    exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_bool,
    exprExcessUB_eqN, exprExcessUB_and, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
    exprExcessUB_caseOpt, exprExcessUB_letE, exprExcessUB_op,
    Nat.add_zero, Nat.zero_add]
  omega

private lemma deliverForgeECGen_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : _root_.ReductionDsl.Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : _root_.ReductionDsl.Ty S_cka}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep tStar : ℕ) (mo : CryptoGames.SM.Construction.Mode)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)
      (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)))) :
    compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.deliverForgeECGen b1 hk L Δ qep tStar (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) es arg) ≤
      60 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) +
        2 * Ho + Hr + 500 * L + 2000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let hdrCtT := CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let decT : _root_.ReductionDsl.Ty S_cka := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ0 := .prod (CryptoGames.SM.Engine.esTy vpT hsT) (.prod .bool (.prod hdrCtT hdrCtT)) :: Γ'
  let Γ1 : List (_root_.ReductionDsl.Ty S_cka) := CryptoGames.SM.Engine.cRecTy :: Γ0
  let Γ2 : List (_root_.ReductionDsl.Ty S_cka) := decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ1
  have hit0 := cInTransitE_excessUB (vpT := vpT) B0 L (Γ' := Γ0)
    (CryptoGames.SM.Engine.esG (O' := OO_cka) (.fst .v0)) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
  have hit1 := cInTransitE_excessUB (vpT := vpT) B0 L (Γ' := Γ1)
    (CryptoGames.SM.Engine.esG (O' := OO_cka) (.fst .v1)) (CryptoGames.SM.otherE (.fst (.snd .v1))) (.snd (.snd (.snd .v1)))
  have hhe1 := hdrEqE_excessUB_le B0 (Γ' := Γ1)
    (.fst (.snd (.snd (ReductionDsl.Expr.v1 (O := OO_cka))))) (.snd (.snd (.snd .v1)))
  have hvr := vRecvC_excessUB_le hk Ho Hs Hr hhk (Γ' := Γ1)
    (CryptoGames.SM.Engine.esH (.fst .v1)) (CryptoGames.SM.Engine.esG (.fst .v1)) (.fst (.snd .v1))
    (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt (CryptoGames.SM.Engine.esG (.fst .v1))) (.fst (.snd .v1)))
    (.snd (.snd (.snd .v1))) .none
  have hcm := commitEC_excessUB_le hk Ho Hs Hr L hhk (Γ' := Γ2)
    (CryptoGames.SM.Engine.esSetH (.fst .v4) (.snd .v2)) (CryptoGames.SM.Engine.esG (.fst .v4)) (.fst (.snd .v4))
    (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt (CryptoGames.SM.Engine.esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0)
    (.pair (CryptoGames.SM.otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hij := modeCfgEC_injectFullE_excessUB (O' := OO_cka) (ckaOpC B0) mo (Γ' := Γ2) (.fst (.snd .v0))
  simp only [CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esSetH,
    CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.pGet, CryptoGames.SM.otherE, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2,
    exprExcessUB_v4, exprExcessUB_not, exprExcessUB_ite, exprExcessUB_pair,
    exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_none, exprExcessUB_letE,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hit0 hit1 hhe1 hvr hcm hij
  cases b1 <;>
    simp only [CryptoGames.SM.Engine.deliverForgeECGen, CryptoGames.SM.Engine.deliverForgeEC, CryptoGames.SM.Engine.deliverForgeECB1,
      Bool.false_eq_true, ↓reduceIte, CryptoGames.SM.Engine.cCompContainsE, CryptoGames.SM.Engine.cTrivialE,
      CryptoGames.SM.Engine.cTrivialB1E, CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort,
      CryptoGames.SM.Engine.esSetG, CryptoGames.SM.Engine.esSetH, CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.cGsSetWin, CryptoGames.SM.Engine.cGsSt,
      CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx, CryptoGames.SM.Engine.cGsTL,
      CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp, CryptoGames.SM.Engine.cGsMaxAcc,
      CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs, CryptoGames.SM.Engine.cRecPos, CryptoGames.SM.pGet, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
      CryptoGames.SM.otherE, CryptoGames.SM.leN, CryptoGames.SM.healedByE, CryptoGames.SM.posEq, CryptoGames.SM.boolEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_v4,
      exprExcessUB_unit,
      exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_add,
      exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_and,
      exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_inl,
      exprExcessUB_inr, exprExcessUB_some, exprExcessUB_caseOpt, exprExcessUB_letE,
      exprExcessUB_anyB, exprExcessUB_tget, compExcessUB_ret, compExcessUB_bind,
      compExcessUB_ite, compExcessUB_caseOpt, Nat.add_zero, Nat.zero_add,
      Nat.mul_zero] <;>
    omega

private lemma implECShiftedPaperGen_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : _root_.ReductionDsl.Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : _root_.ReductionDsl.Ty S_cka}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L l Δ qep maxSkip tStar : ℕ) (mo : CryptoGames.SM.Construction.Mode)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'} (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (q : Expr OO_cka Γ' (CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (hes : exprExcessUB (ckaOpC B0) es = 0) (hq : exprExcessUB (ckaOpC B0) q = 0) : compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es q) ≤
      7 * Ho + 2 * Hs + 2 * Hr + 300 * L + 40000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := CryptoGames.SM.Engine.esTy vpT hsT
  let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  let trQ : _root_.ReductionDsl.Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let chQ : _root_.ReductionDsl.Ty S_cka :=
    .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let dlQ : _root_.ReductionDsl.Ty S_cka :=
    .prod .bool (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)
  let Γ_base : List (_root_.ReductionDsl.Ty S_cka) := .prod esT smqT :: Γ'
  let Γ_s1 : List (_root_.ReductionDsl.Ty S_cka) := .sum (.sum (.sum trQ chQ) dlQ) dlQ :: Γ_base
  let Γ_s2 : List (_root_.ReductionDsl.Ty S_cka) := .sum (.sum trQ chQ) dlQ :: Γ_s1
  let Γ_s3 : List (_root_.ReductionDsl.Ty S_cka) := .sum trQ chQ :: Γ_s2
  have htr : compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.transmitEC hk L Δ qep mo.policy (Γ' := trQ :: Γ_s3) (.fst .v4) .v0) =
    compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.transmitEC hk L 3 qep mo.policy (Γ' := trQ :: Γ_s3) (.fst .v4) .v0) := rfl
  have hch : compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.challEC hk L Δ qep (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy
        (Γ' := chQ :: Γ_s3) (.fst .v4) .v0) =
    compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.challEC hk L 3 qep (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy
        (Γ' := chQ :: Γ_s3) (.fst .v4) .v0) := rfl
  have hcr : compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.corrECShiftedPaper hk L l mo.policy (Γ' := .bool :: Γ_base) (.fst .v1) .v0) =
    compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.corrEC hk L mo.policy (Γ' := .bool :: Γ_base) (.fst .v1) .v0) := by
    simp only [CryptoGames.SM.Engine.corrECShiftedPaper, CryptoGames.SM.Engine.corrEC, CryptoGames.SM.Engine.cCorrAllowedPaperE,
      CryptoGames.SM.Engine.cCorrAllowedE, CryptoGames.SM.Engine.cCompContainsE, CryptoGames.SM.Engine.cCompInsertE,
      CryptoGames.SM.Engine.cCompSetE, CryptoGames.SM.Engine.cAfterCorrShiftedE,
      CryptoGames.SM.Engine.cAfterCorrE, CryptoGames.SM.Engine.leakDoomE, CryptoGames.SM.Engine.corrDoomE, CryptoGames.SM.Engine.cLeakE,
      CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esSetAbort,
      CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsEpoch,
      CryptoGames.SM.Engine.cGsIdx, CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp,
      CryptoGames.SM.Engine.cGsMaxAcc, CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs, CryptoGames.SM.Engine.cRecPos,
      CryptoGames.SM.pGet, CryptoGames.SM.pSet,
      CryptoGames.SM.orE, CryptoGames.SM.otherE, CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.maxOptE, CryptoGames.SM.ltOptE, CryptoGames.SM.boolEq,
      CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, optNatLit_excessUB, exprExcessUB_v0, exprExcessUB_v1,
      exprExcessUB_v2, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none,
      exprExcessUB_add, exprExcessUB_lt, exprExcessUB_eqN,
      exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst,
      exprExcessUB_snd, exprExcessUB_some, exprExcessUB_caseOpt, exprExcessUB_cons,
      exprExcessUB_letE, exprExcessUB_anyB, exprExcessUB_foldrB, exprExcessUB_tget, exprExcessUB_tset, compExcessUB_ret,
      compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt, Nat.add_zero, Nat.zero_add,
      Nat.mul_zero]
  have hij : compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.injectECGen b1 hk L Δ qep tStar (CryptoGames.SM.Engine.modeCfgEC OO_cka mo)
        (Γ' := dlQ :: Γ_s1) (.fst .v2) .v0) =
    compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.injectEC hk L 3 qep (CryptoGames.SM.Engine.modeCfgEC OO_cka mo)
        (Γ' := dlQ :: Γ_s1) (.fst .v2) .v0) := by
    cases b1 <;>
      simp only [CryptoGames.SM.Engine.injectECGen, CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.injectECB1,
        Bool.false_eq_true, ↓reduceIte, CryptoGames.SM.Engine.cSafeInjE, CryptoGames.SM.Engine.cCompContainsE,
        CryptoGames.SM.Engine.cTrivialE, CryptoGames.SM.Engine.cTrivialB1E, CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH,
        CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esSetG, CryptoGames.SM.Engine.esSetH, CryptoGames.SM.Engine.cGsSetWin, CryptoGames.SM.Engine.cGsSt,
        CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx, CryptoGames.SM.Engine.cGsTL,
        CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp, CryptoGames.SM.Engine.cGsMaxAcc,
        CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs, CryptoGames.SM.Engine.cRecPos, CryptoGames.SM.pGet, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
        CryptoGames.SM.otherE, CryptoGames.SM.leN, CryptoGames.SM.minN, CryptoGames.SM.healedByE, CryptoGames.SM.posEq, CryptoGames.SM.boolEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
        CryptoGames.SM.posIdx, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3,
        exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat,
        exprExcessUB_none, exprExcessUB_add, exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not,
        exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
        exprExcessUB_inl, exprExcessUB_inr, exprExcessUB_some, exprExcessUB_caseOpt,
        exprExcessUB_letE, exprExcessUB_anyB, exprExcessUB_tget, compExcessUB_ret,
        compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt, Nat.add_zero, Nat.zero_add,
        Nat.mul_zero]
  have hEq : compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es q) =
    compExcessUB (ckaOpC B0) sC qC
      (CryptoGames.SM.Engine.implEC hk L 3 qep maxSkip (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es q) := by
    simp only [CryptoGames.SM.Engine.implECShiftedPaperGen, CryptoGames.SM.Engine.implEC, compExcessUB_bind,
      compExcessUB_ret, compExcessUB_caseSum, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_inl, exprExcessUB_inr, exprExcessUB_v0, htr, hch, hij, hcr]
  rw [hEq]; have hBase := implEC_excessUB_le hk Ho Hs Hr L qep maxSkip mo hhk es q
  rw [hes, hq] at hBase; omega

set_option maxRecDepth 100000 in
private lemma implECDFShiftedPaperGen_compCostW_le_fig8AtomicStepBound {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : _root_.ReductionDsl.Iface S_cka (unifSpec + TSpec)} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : _root_.ReductionDsl.Ty S_cka}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (q qep l Δ : ℕ) (mo : CryptoGames.SM.Construction.Mode) (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2))
    (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar) (hl : l ≤ mo.tStar) (hhkC : HooksCostBounded hk
      (let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
       320 * L + 10 * _root_.ReductionDsl.bits qep + B + 2500))
    (hhkE : HooksExcessBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk (300 * (q + 1) + 250000) 2000000
      (500 * (q + 1) + 40 * ((q + 1) * (maxForwardJumps + 1)) +
        6 * _root_.ReductionDsl.bits ((q + 1) * (maxForwardJumps + 1)) + 5700000)) :
    compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
      (CryptoGames.SM.Engine.implECDFShiftedPaperGen b1 hk (q + 1) l Δ qep maxForwardJumps mo.tStar
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy
        (Γ' := [CryptoGames.SM.Engine.esTy
          (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT,
          CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1) + 200000 ≤
      fig8AtomicStepBound q qep := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := CryptoGames.SM.Engine.esTy vpT hsT
  let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  let hdrCtT := CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let dfqT : _root_.ReductionDsl.Ty S_cka := .prod .bool (.prod hdrCtT hdrCtT)
  let smqDFT := CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
  let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
  let H := 320 * L + 10 * _root_.ReductionDsl.bits qep + B + 2500
  let Ho := 300 * L + 250000; let Hs := 2000000
  let Hr := 500 * L + 40 * B + 6 * _root_.ReductionDsl.bits B + 5700000
  let Γ0 : List (_root_.ReductionDsl.Ty S_cka) := .prod esT smqDFT :: [esT, smqDFT]
  have hmfj : maxForwardJumps ≤ 25000 := le_rfl
  have htStar_bits := bits_le_bits_qep_add3 (x := mo.tStar) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add3 (x := mo.tL.getD 0) (qep := qep) (by omega)
  have hl_bits := bits_le_bits_qep_add3 (x := l) (qep := qep) (by omega)
  have hbB := bits_le_add_one B
  have hC1_0 := implECShiftedPaperGen_cost_le b1 hk L l Δ qep maxForwardJumps mo.tStar
    (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy hbΔ (Γ' := smqT :: Γ0) (.fst .v1) .v0
  have hC1_1 := implEC_cost_le hk H L qep maxForwardJumps mo hhkC (Γ' := smqT :: Γ0) (.fst .v1) .v0
  simp only [v0_cost, v1_cost, ReductionDsl.Expr.cost, Nat.reduceAdd] at hC1_1
  have hmul : L * (_root_.ReductionDsl.bits (mo.tL.getD 0) + 2 * _root_.ReductionDsl.bits mo.tStar + 40) ≤
        L * (3 * _root_.ReductionDsl.bits qep + 60) := Nat.mul_le_mul_left L (by omega)
  have hE1 := implECShiftedPaperGen_excessUB_le (B0 := B) b1 hk Ho Hs Hr
    L l Δ qep maxForwardJumps mo.tStar mo hhkE (Γ' := smqT :: Γ0) (.fst .v1) .v0 rfl rfl
  have hW1 := compCostW_le_cost_add_excessUB (ckaOpC B) ckaSampC qC
    (CryptoGames.SM.Engine.implECShiftedPaperGen b1 hk L l Δ qep maxForwardJumps mo.tStar
      (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0)
  have hC2 := deliverForgeECGen_cost_le b1 hk H L Δ qep mo.tStar mo hhkC hbΔ (Γ' := dfqT :: Γ0) (.fst .v1) .v0
  simp only [v0_cost, v1_cost, ReductionDsl.Expr.cost, Nat.reduceAdd] at hC2
  have hE2 := deliverForgeECGen_excessUB_le (B0 := B) b1 hk Ho Hs Hr
    L Δ qep mo.tStar mo hhkE (Γ' := dfqT :: Γ0) (.fst .v1) .v0
  simp only [exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_fst] at hE2
  have hW2 := compCostW_le_cost_add_excessUB (ckaOpC B) ckaSampC qC
    (CryptoGames.SM.Engine.deliverForgeECGen b1 hk L Δ qep mo.tStar
      (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) (Γ' := dfqT :: Γ0) (.fst .v1) .v0)
  have hOuter : compCostW (ckaOpC B) ckaSampC qC
      (CryptoGames.SM.Engine.implECDFShiftedPaperGen b1 hk L l Δ qep maxForwardJumps mo.tStar
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy (Γ' := [esT, smqDFT]) .v0 .v1) ≤
      max (compCostW (ckaOpC B) ckaSampC qC
            (CryptoGames.SM.Engine.implECShiftedPaperGen b1 hk L l Δ qep maxForwardJumps mo.tStar
              (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy (Γ' := smqT :: Γ0) (.fst .v1) .v0))
          (compCostW (ckaOpC B) ckaSampC qC (CryptoGames.SM.Engine.deliverForgeECGen b1 hk L Δ qep mo.tStar
              (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) (Γ' := dfqT :: Γ0) (.fst .v1) .v0)) + 20 := by
    dsimp only [CryptoGames.SM.Engine.implECDFShiftedPaperGen, compCostW, exprCostW, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]; omega
  unfold fig8AtomicStepBound
  dsimp only [L, B, H, Ho, Hs, Hr] at hOuter hW1 hW2 hC1_0 hC1_1 hE1 hC2 hE2 hmul hbB ⊢
  generalize _root_.ReductionDsl.bits ((q + 1) * (maxForwardJumps + 1)) = bB at hE1 hE2 hbB
  generalize (q + 1) * (maxForwardJumps + 1) = Bv at hOuter hW1 hW2 hC1_0 hC1_1 hE1 hC2 hE2 hbB ⊢
  generalize (q + 1) * (3 * _root_.ReductionDsl.bits qep + 60) = Lbq at hmul ⊢; omega

local notation "hkCKASh" => @CryptoGames.SM.Construction.hooksCKAShiftedC KC Γ CCoins T I KR RSt K SS RS M E
  ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver
  fsSend fsReceive eqT eqI eqM eqE lam defaultE sampKR sampKC sampCCoins sampI sampK
local notation "hkPRNG" => @CryptoGames.SM.Construction.hooksPRNGC KC Γ CCoins T I KR RSt K SS RS M E
  ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver
  fsSend fsReceive eqT eqI eqM eqE lam defaultE sampKR sampKC sampCCoins sampI sampK
local notation "initCKAShC" =>
  @CryptoGames.SM.Construction.initCKAShiftedEStateC KC Γ CCoins T I KR RSt K SS RS M E
    ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver
    fsSend fsReceive eqT eqI eqM eqE lam defaultE sampKR sampKC sampCCoins sampI sampK
local notation "initPRNGC_" => @CryptoGames.SM.Construction.initPRNGEStateC KC Γ CCoins T I KR RSt K SS RS M E
  ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver
  fsSend fsReceive eqT eqI eqM eqE lam defaultE sampKR sampKC sampCCoins sampI sampK
local notation "redCKAGenP" =>
  @CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg KC Γ CCoins T I KR RSt K SS RS M E
    ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver
    fsSend fsReceive eqT eqI eqM eqE lam defaultE sampKR sampKC sampCCoins sampI sampK
local notation "redPRNGGenP" =>
  @CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg KC Γ CCoins T I KR RSt K SS RS M E
    ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver
    fsSend fsReceive eqT eqI eqM eqE lam defaultE sampKR sampKC sampCCoins sampI sampK

private lemma hooksCKAShiftedC_costBounded (B l tStar : ℕ) : HooksCostBounded (hkCKASh B l tStar)
      (5 * _root_.ReductionDsl.bits l + _root_.ReductionDsl.bits tStar + (B + 1) + 530) where
  startSend_le h ctx p t γv σ r := by
    have hl1 := bits_succ_le l; have hb1 : _root_.ReductionDsl.bits 1 = 1 := rfl
    have hl2 : _root_.ReductionDsl.bits (l + 2) ≤ _root_.ReductionDsl.bits (l + 1) + 1 := bits_succ_le (l + 1)
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedStartSendC,
      CryptoGames.SM.Construction.ckaShiftedSetCache, CryptoGames.SM.Construction.ckaShiftedSetΓPre, CryptoGames.SM.pSet, CryptoGames.SM.leN,
      CryptoGames.CKA.ckaIface, CryptoGames.CKA.ckaSamplers, CryptoGames.CKA.ckaOps, ReductionDsl.Comp.cost, ReductionDsl.Expr.cost,
      v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, hb1, Nat.reduceAdd]; omega
  startRecv_le h ctx p t γv σ tn := by
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedStartRecvC,
      CryptoGames.SM.Construction.ckaStartRecvAnsE, CryptoGames.CKA.ckaOps, ReductionDsl.Comp.cost, ReductionDsl.Expr.cost,
      v0_cost, v1_cost, v2_cost, Nat.reduceAdd]; omega
  fsSend_le h ctx p t ss hdr m pair := by
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedFsSendC, CryptoGames.CKA.ckaOps,
      ReductionDsl.Comp.cost, ReductionDsl.Expr.cost]; omega
  fsRecv_le h ctx p t rs hdr e rec_ := by
    have hB := _root_.ReductionDsl.bits_le_succ B
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedFsRecvC, CryptoGames.CKA.ckaOps,
      ReductionDsl.Comp.cost, ReductionDsl.Expr.cost]; omega
  commit_le h ctx p old new := by
    have hl1 := bits_succ_le l; have hb1 : _root_.ReductionDsl.bits 1 = 1 := rfl
    have hl2 : _root_.ReductionDsl.bits (l + 2) ≤ _root_.ReductionDsl.bits (l + 1) + 1 := bits_succ_le (l + 1)
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedCommitC,
      CryptoGames.SM.Construction.ckaShiftedSetΓPre, CryptoGames.SM.pSet, CryptoGames.SM.isSomeE, CryptoGames.SM.leN, CryptoGames.SM.Engine.vpTcurNat,
      CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpSetΓ, CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot,
      CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR, CryptoGames.SM.Engine.vpTcur, CryptoGames.CKA.ckaIface, ReductionDsl.Comp.cost, ReductionDsl.Expr.cost,
      v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, hb1, Nat.reduceAdd]; omega
  reveal_le h ctx p vp := by
    have hb1 : _root_.ReductionDsl.bits 1 = 1 := rfl
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedRevealC,
      CryptoGames.SM.Engine.realPartyE, CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot, CryptoGames.SM.Engine.vpVS,
      CryptoGames.SM.Engine.vpVR, CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat, CryptoGames.SM.leN, CryptoGames.SM.pGet,
      CryptoGames.CKA.ckaIface, ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, v0_cost, v1_cost, v2_cost, hb1, Nat.reduceAdd]; omega

private lemma hooksCKAShiftedC_excessBounded (B0 B l tStar : ℕ) :
    HooksExcessBounded B0 ckaSampC ckaQueryC (hkCKASh B l tStar)
      5000 400000 (20 * B0 + 3 * _root_.ReductionDsl.bits B + 2710000) where
  startSend_le h ctx p t γv σ r := by
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedStartSendC,
      CryptoGames.SM.Construction.ckaShiftedSetCache, CryptoGames.SM.Construction.ckaShiftedSetΓPre, CryptoGames.SM.pSet, CryptoGames.SM.leN,
      ckaOpC, ckaSampC, ckaQueryC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2,
      exprExcessUB_v3, exprExcessUB_v4,
      exprExcessUB_unit, exprExcessUB_nat, exprExcessUB_add,
      exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_ite,
      exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_none, exprExcessUB_some,
      exprExcessUB_letE, exprExcessUB_op, exprExcessUB_tset,
      compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt,
      compExcessUB_sample, compExcessUB_query, Nat.reduceAdd, Nat.add_zero, Nat.zero_add]; omega
  startRecv_le h ctx p t γv σ tn := by
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedStartRecvC,
      CryptoGames.SM.Construction.ckaStartRecvAnsE, ckaOpC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2,
      exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_eqN,
      exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_none, exprExcessUB_some, exprExcessUB_caseOpt, exprExcessUB_letE, exprExcessUB_op,
      exprExcessUB_tget, compExcessUB_ret, Nat.reduceAdd, Nat.add_zero, Nat.zero_add]; omega
  fsSend_le h ctx p t ss hdr m pair := by
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedFsSendC, ckaOpC,
      exprExcessUB_pair, exprExcessUB_some, exprExcessUB_op, compExcessUB_ret]; omega
  fsRecv_le h ctx p t rs hdr e rec_ := by
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedFsRecvC, ckaOpC,
      exprExcessUB_pair, exprExcessUB_some, exprExcessUB_op, compExcessUB_ret]; omega
  commit_le h ctx p old new := by
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedCommitC,
      CryptoGames.SM.Construction.ckaShiftedSetΓPre, CryptoGames.SM.pSet, CryptoGames.SM.isSomeE, CryptoGames.SM.leN, CryptoGames.SM.Engine.vpSetΓ,
      CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot, CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR,
      CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat, ckaQueryC, exprExcessUB_v0,
      exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_v4,
      exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_add, exprExcessUB_lt,
      exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst,
      exprExcessUB_snd, exprExcessUB_none, exprExcessUB_some, exprExcessUB_caseOpt,
      exprExcessUB_letE, compExcessUB_ret, compExcessUB_bind, compExcessUB_ite,
      compExcessUB_caseOpt, compExcessUB_query, Nat.reduceAdd, Nat.add_zero, Nat.zero_add]; omega
  reveal_le h ctx p vp := by
    simp only [CryptoGames.SM.Construction.hooksCKAShiftedC, CryptoGames.SM.Construction.ckaShiftedRevealC,
      CryptoGames.SM.Engine.realPartyE, CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot, CryptoGames.SM.Engine.vpVS,
      CryptoGames.SM.Engine.vpVR, CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat, CryptoGames.SM.leN, CryptoGames.SM.pGet,
      ckaQueryC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2,
      exprExcessUB_nat, exprExcessUB_add, exprExcessUB_lt,
      exprExcessUB_not, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_none, exprExcessUB_some, exprExcessUB_letE,
      compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt,
      compExcessUB_query, Nat.add_zero, Nat.zero_add]; omega

private lemma initCKAShiftedEStateC_cost_le (l : ℕ) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    (initCKAShC l bE).cost ≤ bE.cost + 800 := by
  have hb0 : _root_.ReductionDsl.bits 0 = 1 := rfl
  simp only [CryptoGames.SM.Construction.initCKAShiftedEStateC, CryptoGames.SM.Engine.mkPartiesE, CryptoGames.SM.Engine.cGsInitE,
    CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.esMk, CryptoGames.CKA.ckaIface, CryptoGames.CKA.ckaSamplers, CryptoGames.CKA.ckaOps,
    ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, v0_cost, v1_cost, v2_cost, hb0, Nat.reduceAdd]; omega

private lemma initCKAShiftedEStateC_excessUB_le (B0 l : ℕ) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    compExcessUB (ckaOpC B0) ckaSampC ckaQueryC (initCKAShC l bE) ≤
      exprExcessUB (ckaOpC B0) bE + 3000 := by
  simp only [CryptoGames.SM.Construction.initCKAShiftedEStateC, CryptoGames.SM.Engine.mkPartiesE, CryptoGames.SM.Engine.cGsInitE,
    CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.vpMk, ckaOpC, ckaSampC, ckaQueryC,
    exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2,
    exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_nil,
    exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some, exprExcessUB_letE,
    exprExcessUB_op, exprExcessUB_tconst, exprExcessUB_tset,
    compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_sample, compExcessUB_query,
    Nat.reduceAdd, Nat.add_zero, Nat.zero_add]; omega

private lemma authOutE_cost_excess_eq {vpT hsT : _root_.ReductionDsl.Ty S_cka}
    (B0 L Δ : ℕ) (π : CryptoGames.SM.Engine.Policy) (hΔ : Δ = 3 ∨ Δ = 2) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy vpT hsT)) :
    (CryptoGames.SM.Engine.authOutE L Δ π es).cost = (CryptoGames.SM.Engine.authOutE L 3 π es).cost ∧
      exprExcessUB (ckaOpC B0) (CryptoGames.SM.Engine.authOutE L Δ π es) =
        exprExcessUB (ckaOpC B0) (CryptoGames.SM.Engine.authOutE L 3 π es) := by
  rcases hΔ with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem redCKAAuthDFShiftedPaperGenProg_parts_le (q qep Δcka l tStarH t : ℕ)
    (hbΔ : (decide (Δcka = 0) = false ∧ 2 + Δcka = 3) ∨ (decide (Δcka = 0) = true ∧ 2 + Δcka = 2))
    (ht : t < qep + 2) (hl : l ≤ t) (htH : tStarH ≤ t) :
    let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
    let P := redCKAGenP L B Δcka qep maxForwardJumps l tStarH t
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.init +
        compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P; let mo : CryptoGames.SM.Construction.Mode := ⟨true, some (l - 1), t⟩
  have ht_bits := bits_le_bits_qep_add3 (x := t) (qep := qep) (by omega)
  have hl_bits := bits_le_bits_qep_add3 (x := l) (qep := qep) (by omega)
  have hl1_bits := bits_le_bits_qep_add3 (x := l - 1) (qep := qep) (by omega)
  have htSH_bits := bits_le_bits_qep_add3 (x := tStarH) (qep := qep) (by omega)
  have hhkC : HooksCostBounded (hkCKASh B l tStarH) (320 * L + 10 * bits qep + B + 2500) :=
    (hooksCKAShiftedC_costBounded B l tStarH).mono (by omega)
  have hhkE : HooksExcessBounded B ckaSampC ckaQueryC (hkCKASh B l tStarH)
      (300 * L + 250000) 2000000 (500 * L + 40 * B + 6 * bits B + 5700000) :=
    (hooksCKAShiftedC_excessBounded B B l tStarH).mono (by omega) (by decide) (by omega)
  have hΔ23 : 2 + Δcka = 3 ∨ 2 + Δcka = 2 := hbΔ.imp And.right And.right
  refine ⟨?_, ?_⟩
  · have hi : compCostW (ckaOpC B) ckaSampC ckaQueryC P.init ≤ 4000 := by
      dsimp only [P, CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg]
      have hiC : (initCKAShC l (Γ' := [.unit]) (.bool false)).cost ≤ _ := initCKAShiftedEStateC_cost_le l (.bool false)
      have hiE : compExcessUB (ckaOpC B) ckaSampC ckaQueryC (initCKAShC l (Γ' := [.unit]) (.bool false)) ≤ _ :=
        initCKAShiftedEStateC_excessUB_le B l (.bool false)
      refine compCostW_le_of_parts (a := 820) (b := 3010) ?_ ?_ (by decide)
      · simp only [Comp.cost, Expr.cost, v0_cost] at hiC ⊢; omega
      · simp only [compExcessUB_bind, compExcessUB_ret, exprExcessUB_pair, exprExcessUB_unit,
          exprExcessUB_v0, exprExcessUB_bool] at hiE ⊢; omega
    have hf : compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish ≤ 2 * bits qep + 100 * (q + 1) + 500 := by
      dsimp only [P, CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg]
      obtain ⟨hout_eq, hfE_eq⟩ := authOutE_cost_excess_eq B L (2 + Δcka) mo.policy hΔ23
        (Γ' := [CryptoGames.SM.Construction.ckaShiftedEsTy, .bool]) .v0
      have hfC0 := authOutE_cost_le (O' := OO_cka)
        (vpT := @CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
        (hsT := @CryptoGames.SM.Construction.ckaShiftedHsTy KC Γ CCoins T I KR RSt K SS RS M E)
        L mo.policy (Γ' := [CryptoGames.SM.Construction.ckaShiftedEsTy, .bool]) .v0
      have hfE0 := (pureEngineExprs_excessUB (ckaOpC B) L 3 0 mo.policy
        (Γ' := [CryptoGames.SM.Construction.ckaShiftedEsTy, .bool])
        (Expr.v0 (O := OO_cka) (t := CryptoGames.SM.Construction.ckaShiftedEsTy))).1
      dsimp only [mo, CryptoGames.SM.Construction.Mode.policy, Option.getD_some] at hout_eq hfC0 hfE0 hfE_eq ⊢
      refine compCostW_le_of_parts (a := 2 * bits qep + 100 * (q + 1) + 500) (b := 0) ?_ ?_ (by omega)
      · simp only [Comp.cost, v0_cost, hout_eq] at hfC0 ⊢; dsimp only [L] at hfC0 ⊢; omega
      · simp only [compExcessUB_ret, hfE_eq, hfE0, exprExcessUB_v0]; exact le_rfl
    refine (Nat.add_le_add (Nat.add_le_add hi hf) le_rfl).trans ((le_of_eq ?_).trans
      (le_fig8AtomicStepBound_linear (k := 2) (a := 100) (b := 104500) (by decide) (by decide) (by decide))); ring
  · dsimp only [P, L, B, CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg]
    exact implECDFShiftedPaperGen_compCostW_le_fig8AtomicStepBound
      (decide (Δcka = 0)) _ q qep l (2 + Δcka) mo hbΔ ht (by simp [mo]; omega) hl hhkC hhkE

theorem redPRNGAuthDFShiftedPaperGenProg_parts_le (q qep Δcka l t : ℕ) (authH : Bool)
    (hbΔ : ((!authH) = false ∧ 2 + Δcka = 3) ∨ ((!authH) = true ∧ 2 + Δcka = 2)) (ht : t < qep + 2) (hl : l ≤ t) :
    let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
    let P := redPRNGGenP L B Δcka qep maxForwardJumps l t authH
    compCostW (ckaOpC B) ckaSampC prngQueryC P.init +
        compCostW (ckaOpC B) ckaSampC prngQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P; let moH : CryptoGames.SM.Construction.Mode := ⟨authH, some (l - 1), t⟩
  let mo : CryptoGames.SM.Construction.Mode := ⟨true, some (l - 1), t⟩
  have ht_bits := bits_le_bits_qep_add3 (x := t) (qep := qep) (by omega)
  have hl1_bits := bits_le_bits_qep_add3 (x := l - 1) (qep := qep) (by omega)
  have htH_le : moH.tH ≤ qep + 3 := by
    have h1 := healEpoch_some_sub_le hl; cases authH <;> simp only [moH, CryptoGames.SM.Construction.Mode.tH] <;> omega
  have htH_bits := bits_le_bits_qep_add3 (x := moH.tH) (qep := qep) htH_le
  have hhkC : HooksCostBounded (hkPRNG B moH) (320 * L + 10 * bits qep + B + 2500) :=
    (hooksPRNGC_costBounded B moH).mono (by dsimp only [moH] at ht_bits htH_bits ⊢; omega)
  have hhkE : HooksExcessBounded B ckaSampC prngQueryC (hkPRNG B moH)
      (300 * L + 250000) 2000000 (500 * L + 40 * B + 6 * bits B + 5700000) :=
    (hooksPRNGC_excessBounded B B moH).mono (by omega) (by decide) (by omega)
  have hΔ23 : 2 + Δcka = 3 ∨ 2 + Δcka = 2 := hbΔ.imp And.right And.right
  refine ⟨?_, ?_⟩
  · have hi : compCostW (ckaOpC B) ckaSampC prngQueryC P.init ≤ 5 * bits qep + 5000 := by
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg, CryptoGames.PRFPRNG.prngOps]
      have hiC : (initPRNGC_ moH (Γ' := [.unit]) (.bool false)).cost ≤ _ := initPRNGEStateC_cost_le moH (.bool false)
      have hiE : compExcessUB (ckaOpC B) ckaSampC prngQueryC (initPRNGC_ moH (Γ' := [.unit]) (.bool false)) ≤ _ :=
        initPRNGEStateC_excessUB_le B moH (.bool false)
      refine compCostW_le_of_parts (a := 5 * bits qep + 1000) (b := 3300) ?_ ?_ (by omega)
      · simp only [Comp.cost, Expr.cost, v0_cost] at hiC ⊢; dsimp only [moH] at ht_bits htH_bits hiC; omega
      · simp only [compExcessUB_bind, compExcessUB_ret, exprExcessUB_pair, exprExcessUB_unit,
          exprExcessUB_v0, exprExcessUB_bool] at hiE ⊢; dsimp only [moH] at hiE; omega
    have hf : compCostW (ckaOpC B) ckaSampC prngQueryC P.finish ≤ 2 * bits qep + 100 * (q + 1) + 500 := by
      dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg, CryptoGames.PRFPRNG.prngOps]
      obtain ⟨hout_eq, hfE_eq⟩ := authOutE_cost_excess_eq B L (2 + Δcka) mo.policy hΔ23
        (Γ' := [CryptoGames.SM.Construction.prngEsTy, .bool]) .v0
      have hfC0 := authOutE_cost_le (O' := OO_cka)
        (vpT := @CryptoGames.SM.Construction.prngVpTy KC Γ CCoins T I KR RSt K SS RS M E)
        (hsT := @CryptoGames.SM.Construction.prngHsTy KC Γ CCoins T I KR RSt K SS RS M E)
        L mo.policy (Γ' := [CryptoGames.SM.Construction.prngEsTy, .bool]) .v0
      have hfE0 := (pureEngineExprs_excessUB (ckaOpC B) L 3 0 mo.policy
        (Γ' := [CryptoGames.SM.Construction.prngEsTy, .bool])
        (Expr.v0 (O := OO_cka) (t := CryptoGames.SM.Construction.prngEsTy))).1
      dsimp only [mo, CryptoGames.SM.Construction.Mode.policy, Option.getD_some] at hout_eq hfC0 hfE0 hfE_eq ⊢
      refine compCostW_le_of_parts (a := 2 * bits qep + 100 * (q + 1) + 500) (b := 0) ?_ ?_ (by omega)
      · simp only [Comp.cost, v0_cost, hout_eq] at hfC0 ⊢; dsimp only [L] at hfC0 ⊢; omega
      · simp only [compExcessUB_ret, hfE_eq, hfE0, exprExcessUB_v0]; exact le_rfl
    refine (Nat.add_le_add (Nat.add_le_add hi hf) le_rfl).trans ((le_of_eq ?_).trans
      (le_fig8AtomicStepBound_linear (k := 7) (a := 100) (b := 105500) (by decide) (by decide) (by decide))); ring
  · dsimp only [P, L, B, CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg, CryptoGames.PRFPRNG.prngOps]
    exact implECDFShiftedPaperGen_compCostW_le_fig8AtomicStepBound
      (!authH) _ q qep l (2 + Δcka) mo hbΔ ht (by simp [mo]; omega) hl hhkC hhkE

end Shifted

/-! ## §3. Bucket PRNG `redPRNGAuthDFPaperBucketSplitProg_parts_le` -/
section BucketPrng
variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "ckaHdrCtT" => CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E



private theorem cost_bind_ret_le_costUB {S : Sig} {O : Ops S} {ι : Type} {TSpec : OracleSpec ι}
    {I' : Iface S TSpec} {Γ' : List (Ty S)} {t u : Ty S} (e : Expr O Γ' t) (k : Comp O I' (t :: Γ') u) :
    (Comp.bind (.ret e) k).cost ≤ e.cost + compCostUB k + 2 := by
  have hk := compCost_le_costUB k; simp only [Comp.cost]; omega

private theorem corrAllowedChoiceE_cost_le {vpT : Ty S_cka} (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    (corrAllowedChoiceE paper L s0 p0).cost ≤ s0.cost + p0.cost + 300 * L + 150 := by
  cases paper
  · exact cCorrAllowedE_cost_le L s0 p0
  · exact cCorrAllowedPaperE_cost_le L s0 p0

set_option linter.unusedSimpArgs false in
private theorem corrAllowedChoiceE_excessUB {vpT : Ty S_cka} (B0 : ℕ) (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    exprExcessUB (ckaOpC B0) (corrAllowedChoiceE paper L s0 p0) ≤
      2 * (exprExcessUB (ckaOpC B0) s0 + exprExcessUB (ckaOpC B0) p0) := by
  cases paper <;> ·
    simp only [corrAllowedChoiceE, CryptoGames.SM.Engine.cCorrAllowedPaperE,
      CryptoGames.SM.Engine.cCorrAllowedE, CryptoGames.SM.Engine.cCompContainsE,
      CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsComp,
      CryptoGames.SM.Engine.cRecPos, CryptoGames.SM.pGet, CryptoGames.SM.posSender,
      CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq, CryptoGames.SM.otherE,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_var, exprExcessUB_bool,
      exprExcessUB_nat, exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite,
      exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_letE, exprExcessUB_anyB,
      exprExcessUB_tget, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega



private theorem bits_healEpoch_le (tL : Option ℕ) : bits (healEpoch tL) ≤ bits (tL.getD 0) + 2 := by
  cases tL with
  | none => simp [healEpoch]
  | some n =>
    dsimp only [healEpoch, Option.getD]
    rw [show n + 2 = (n + 1) + 1 from rfl]
    have h1 := bits_succ_le n; have h2 := bits_succ_le (n + 1); omega

private theorem bind_ret_bucketInit_cost_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {σ : Ty S'} (c : Comp O' I' [.unit] σ) :
    (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))).cost ≤ c.cost + 8 := by
  simp only [Comp.cost, Expr.cost, v0_cost]; omega

private theorem bind_ret_bucketInit_excessUB_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opC : O'.Op → ℕ}
    {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ} {σ : Ty S'} (c : Comp O' I' [.unit] σ) :
    compExcessUB opC sC qC (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      compExcessUB opC sC qC c := by
  simp only [compExcessUB_bind, compExcessUB_ret, exprExcessUB_pair, exprExcessUB_unit,
    exprExcessUB_v0, exprExcessUB_none, Nat.add_zero]; omega

set_option linter.unusedSimpArgs false in
private theorem validGuessBucketParPaperE_cost_le {O' : Ops S_cka} (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr O' Γ' .nat) : (CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e).cost ≤
      3 * e.cost + (2 * bits (tL.getD 0) + 80) := by
  have hb5 : bits 5 = 3 := rfl
  cases tL <;> cases par <;> ·
    simp only [CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
      CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.ltOptE,
      CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.boolEq,
      CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE, CryptoGames.SM.Engine.optNatLit,
      Option.getD, Expr.cost, dsl_cost, v0_cost, v1_cost, bits_zero, bits_one, bits_two,
      bits_three, bits_four, hb5, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem validGuessBucketParPaperE_excessUB (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr OO_cka Γ' .nat) :
    exprExcessUB (ckaOpC B0) (CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e) ≤
      4 * exprExcessUB (ckaOpC B0) e := by
  cases tL <;> cases par <;> ·
    simp only [CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
      CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.ltOptE,
      CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.boolEq,
      CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE, optNatLit_excessUB,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_var, exprExcessUB_bool, exprExcessUB_nat,
      exprExcessUB_add, exprExcessUB_modK, exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not,
      exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_caseOpt, exprExcessUB_letE, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega


set_option linter.unusedSimpArgs false in
private theorem hooksPRNGBucketParPaperC_costBounded (L B qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    HooksCostBounded
      (CryptoGames.SM.Construction.hooksPRNGBucketParPaperC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B (3 + 1) qep tL par t)
      (20 * L + 2 * bits (qep + 1) + 6 * bits (healEpoch tL) + 4 * bits (tL.getD 0) +
        2 * bits t + (B + 1) + 3500) where
  startSend_le h ctx p tE γv σ r := by
    have hb5 : bits 5 = 3 := rfl
    cases tL <;> cases par <;> ·
      dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
        CryptoGames.SM.Construction.prngBucketStartSendC]
      refine (cost_bind_ret_le_costUB _ _).trans ?_
      simp only [CryptoGames.SM.Construction.rootPRNGBucketHybridC,
        CryptoGames.SM.Construction.postLeakBucketE, CryptoGames.SM.Construction.resolveCorrRootE,
        CryptoGames.SM.Construction.lookupPRNGBucketFC, CryptoGames.SM.Construction.tableLookupE,
        CryptoGames.SM.Construction.prngProcessCorrC, CryptoGames.SM.Construction.prngBucketHsCache,
        CryptoGames.SM.Construction.prngBucketHsFTbl, CryptoGames.SM.Construction.prngBucketHsCorrRoot,
        CryptoGames.SM.Construction.prngBucketHsLc, CryptoGames.SM.Construction.prngBucketHsSetLc,
        CryptoGames.SM.Construction.prngBucketHsSetCache, CryptoGames.SM.Construction.prngBucketHsSetFTblAt,
        CryptoGames.SM.Construction.prngBucketHsSetCorrRoot, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
        CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
        CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.leN, CryptoGames.SM.maxN,
        CryptoGames.SM.boolEq, CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE,
        healEpoch, bits_two, bits_three, bits_four, hb5,
        CryptoGames.SM.ltOptE, CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.optNatLit, Option.getD,
        CryptoGames.PRFPRNG.prngIface, CryptoGames.PRFPRNG.prngSamplers, CryptoGames.PRFPRNG.prngOps,
        CryptoGames.CKA.ckaSamplers, CryptoGames.CKA.ckaOps,
        Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        bits_zero, bits_one, dsl_cost, compCostUB, exprCostUB, Nat.reduceAdd]; omega
  startRecv_le h ctx p tE γv σ tn := by
    have hb5 : bits 5 = 3 := rfl
    cases tL <;> cases par <;> ·
      dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
        CryptoGames.SM.Construction.prngBucketStartRecvC]
      refine (cost_bind_ret_le_costUB _ _).trans ?_
      simp only [CryptoGames.SM.Construction.lookupPRNGBucketFC,
        CryptoGames.SM.Construction.postLeakBucketE, CryptoGames.SM.Construction.resolveCorrRootE,
        CryptoGames.SM.Construction.tableLookupE, CryptoGames.SM.Construction.prngBucketHsCache,
        CryptoGames.SM.Construction.prngBucketHsFTbl, CryptoGames.SM.Construction.prngBucketHsCorrRoot,
        CryptoGames.SM.Construction.prngBucketHsLc,
        CryptoGames.SM.Construction.prngBucketHsSetFTblAt, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
        CryptoGames.SM.Engine.cGsTL,
        CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
        CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.ltOptE,
        CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.boolEq,
        CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE, CryptoGames.SM.Engine.optNatLit,
        healEpoch, Option.getD, CryptoGames.PRFPRNG.prngIface, CryptoGames.PRFPRNG.prngSamplers,
        CryptoGames.PRFPRNG.prngOps, CryptoGames.CKA.ckaSamplers, CryptoGames.CKA.ckaOps,
        Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, dsl_cost, compCostUB, exprCostUB,
        bits_zero, bits_one, bits_two, bits_three, bits_four, hb5, Nat.reduceAdd]; omega
  fsSend_le h ctx p tE ss hdr m pair := by
    simp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
      CryptoGames.SM.Construction.prngBucketFsSendC, CryptoGames.PRFPRNG.prngOps,
      CryptoGames.CKA.ckaOps, Comp.cost, Expr.cost]; omega
  fsRecv_le h ctx p tE rs hdr e rec_ := by
    have hB := bits_le_succ B
    simp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
      CryptoGames.SM.Construction.prngBucketFsRecvC, CryptoGames.PRFPRNG.prngOps,
      CryptoGames.CKA.ckaOps, Comp.cost, Expr.cost]; omega
  commit_le h ctx p old new := by
    simp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
      CryptoGames.SM.Construction.prngBucketCommitC, Comp.cost, Expr.cost]; omega
  reveal_le h ctx p vp := by
    cases tL <;> ·
      dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
        CryptoGames.SM.Construction.prngBucketRevealC]
      refine (cost_bind_ret_le_costUB _ _).trans ?_
      simp only [CryptoGames.SM.Construction.postLeakBucketE, CryptoGames.SM.Construction.resolveCorrRootE,
        CryptoGames.SM.Construction.prngBucketHsCorrRoot,
        CryptoGames.SM.Construction.prngBucketHsSetCorrRoot,
        CryptoGames.SM.Construction.prngBucketHsLc, CryptoGames.SM.Construction.prngBucketHsSetLc,
        CryptoGames.SM.Construction.prngBucketHsCache,
        CryptoGames.SM.Construction.prngBucketHsFTbl,
        CryptoGames.SM.isSomeE, CryptoGames.SM.maxN, CryptoGames.SM.leN, CryptoGames.SM.ltOptE,
        CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsTL,
        CryptoGames.SM.Engine.optNatLit, healEpoch, Option.getD,
        CryptoGames.PRFPRNG.prngIface, CryptoGames.PRFPRNG.prngSamplers,
        CryptoGames.PRFPRNG.prngOps, CryptoGames.CKA.ckaSamplers, CryptoGames.CKA.ckaOps,
        CryptoGames.SM.Engine.realPartyE, CryptoGames.SM.Engine.vpMk,
        CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot, CryptoGames.SM.Engine.vpVS,
        CryptoGames.SM.Engine.vpVR, CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpTcur,
        CryptoGames.SM.Engine.vpTcurNat, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
        bits_zero, bits_one, dsl_cost, compCostUB, exprCostUB, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem hooksPRNGBucketParPaperC_excessBounded (B0 L B qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    HooksExcessBounded B0 ckaSampC prngQueryC
      (CryptoGames.SM.Construction.hooksPRNGBucketParPaperC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B (3 + 1) qep tL par t)
      (15 * L + 8000) 380000 (20 * B0 + 3 * bits B + 2710000) where
  startSend_le h ctx p tE γv σ r := by
    cases tL <;> cases par <;> ·
      simp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
        CryptoGames.SM.Construction.prngBucketStartSendC,
        CryptoGames.SM.Construction.rootPRNGBucketHybridC,
        CryptoGames.SM.Construction.postLeakBucketE, CryptoGames.SM.Construction.resolveCorrRootE,
        CryptoGames.SM.Construction.lookupPRNGBucketFC, CryptoGames.SM.Construction.tableLookupE,
        CryptoGames.SM.Construction.prngProcessCorrC, CryptoGames.SM.Construction.prngBucketHsCache,
        CryptoGames.SM.Construction.prngBucketHsFTbl, CryptoGames.SM.Construction.prngBucketHsCorrRoot,
        CryptoGames.SM.Construction.prngBucketHsLc, CryptoGames.SM.Construction.prngBucketHsSetLc,
        CryptoGames.SM.Construction.prngBucketHsSetCache, CryptoGames.SM.Construction.prngBucketHsSetFTblAt,
        CryptoGames.SM.Construction.prngBucketHsSetCorrRoot, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
        CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
        CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.leN, CryptoGames.SM.maxN,
        CryptoGames.SM.boolEq, CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE,
        CryptoGames.SM.ltOptE, CryptoGames.SM.Engine.cGsTL, optNatLit_excessUB,
        ckaOpC, ckaSampC, prngQueryC,
        exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_v4,
        exprExcessUB_v5, exprExcessUB_var, exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat,
        exprExcessUB_none, exprExcessUB_add, exprExcessUB_sub, exprExcessUB_modK, exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not,
      exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_some, exprExcessUB_cons, exprExcessUB_caseOpt, exprExcessUB_letE, exprExcessUB_op,
      exprExcessUB_foldrB, exprExcessUB_tget, exprExcessUB_tset, compExcessUB_ret, compExcessUB_bind,
      compExcessUB_ite, compExcessUB_caseOpt, compExcessUB_sample, compExcessUB_query,
      Nat.reduceAdd, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega
  startRecv_le h ctx p tE γv σ tn := by
    cases tL <;> cases par <;> ·
      simp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
        CryptoGames.SM.Construction.prngBucketStartRecvC,
        CryptoGames.SM.Construction.postLeakBucketE, CryptoGames.SM.Construction.resolveCorrRootE,
        CryptoGames.SM.Construction.lookupPRNGBucketFC, CryptoGames.SM.Construction.tableLookupE,
        CryptoGames.SM.Construction.prngBucketHsCache, CryptoGames.SM.Construction.prngBucketHsFTbl,
        CryptoGames.SM.Construction.prngBucketHsCorrRoot, CryptoGames.SM.Construction.prngBucketHsLc,
        CryptoGames.SM.Construction.prngBucketHsSetFTblAt, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
        CryptoGames.SM.Engine.cGsTL,
        CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
        CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.ltOptE,
        CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.boolEq,
        CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE, optNatLit_excessUB,
        ckaOpC, ckaSampC, prngQueryC,
        exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_v4,
        exprExcessUB_var, exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none,
        exprExcessUB_add, exprExcessUB_sub, exprExcessUB_modK, exprExcessUB_lt, exprExcessUB_eqN,
        exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst,
        exprExcessUB_snd, exprExcessUB_some, exprExcessUB_cons, exprExcessUB_caseOpt,
        exprExcessUB_letE, exprExcessUB_op, exprExcessUB_foldrB, exprExcessUB_tget, exprExcessUB_tset,
        compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt,
        compExcessUB_sample, compExcessUB_query, Nat.reduceAdd, Nat.add_zero, Nat.zero_add,
        Nat.mul_zero]; omega
  fsSend_le h ctx p tE ss hdr m pair := by
    simp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
      CryptoGames.SM.Construction.prngBucketFsSendC, ckaOpC,
      exprExcessUB_pair, exprExcessUB_some, exprExcessUB_op, compExcessUB_ret]; omega
  fsRecv_le h ctx p tE rs hdr e rec_ := by
    simp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC,
      CryptoGames.SM.Construction.prngBucketFsRecvC, ckaOpC,
      exprExcessUB_pair, exprExcessUB_some, exprExcessUB_op, compExcessUB_ret]; omega
  commit_le h ctx p old new := by
    simp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC, CryptoGames.SM.Construction.prngBucketCommitC,
      exprExcessUB_pair, exprExcessUB_some, compExcessUB_ret]; omega
  reveal_le h ctx p vp := by
    simp only [CryptoGames.SM.Construction.hooksPRNGBucketParPaperC, CryptoGames.SM.Construction.prngBucketRevealC,
      CryptoGames.SM.Construction.postLeakBucketE, CryptoGames.SM.Construction.resolveCorrRootE,
      CryptoGames.SM.Construction.prngBucketHsCorrRoot,
      CryptoGames.SM.Construction.prngBucketHsSetCorrRoot,
      CryptoGames.SM.Construction.prngBucketHsLc, CryptoGames.SM.Construction.prngBucketHsSetLc,
      CryptoGames.SM.Construction.prngBucketHsCache, CryptoGames.SM.Construction.prngBucketHsFTbl,
      CryptoGames.SM.isSomeE, CryptoGames.SM.maxN, CryptoGames.SM.leN, CryptoGames.SM.ltOptE,
      CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsTL, optNatLit_excessUB,
      ckaOpC, ckaSampC, prngQueryC,
      CryptoGames.SM.Engine.realPartyE, CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId,
      CryptoGames.SM.Engine.vpRoot, CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR,
      CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_var, exprExcessUB_unit,
      exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not,
      exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_none, exprExcessUB_some, exprExcessUB_caseOpt, exprExcessUB_letE,
      compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt,
      compExcessUB_query, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega


set_option linter.unusedSimpArgs false in
private theorem initPRNGBucketHybridEStateC_cost_le (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) {Γ'}
    (bE : Expr OO_cka Γ' .bool) : (CryptoGames.SM.Construction.initPRNGBucketHybridEStateC (ckaInitA := ckaInitA)
      (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L Δbucket tL par t bE).cost ≤
      bE.cost + 20 * L + 2 * bits t + 3 * bits Δbucket + 3 * bits (healEpoch tL) + 3 * bits (tL.getD 0) + 1500 := by
  cases tL <;> cases par <;> ·
    dsimp only [CryptoGames.SM.Construction.initPRNGBucketHybridEStateC]
    refine (cost_bind_ret_le_costUB _ _).trans ?_
    simp only [CryptoGames.SM.Construction.rootPRNGBucketHybridC,
      CryptoGames.SM.Construction.prngBucketHsLc, CryptoGames.SM.Construction.prngBucketHsSetLc,
      CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
      CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.ltOptE,
      CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.boolEq,
      CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE, CryptoGames.SM.Engine.optNatLit, Option.getD,
      bits_two,
    CryptoGames.SM.Construction.resolveCorrRootE,
    CryptoGames.SM.Construction.lookupPRNGBucketFC, CryptoGames.SM.Construction.tableLookupE,
    CryptoGames.SM.Construction.prngProcessCorrC, CryptoGames.SM.Construction.prngBucketHsEmptyE,
    CryptoGames.SM.Construction.prngBucketHsCache, CryptoGames.SM.Construction.prngBucketHsFTbl,
    CryptoGames.SM.Construction.prngBucketHsCorrRoot,
    CryptoGames.SM.Construction.prngBucketHsSetFTblAt,
    CryptoGames.SM.Construction.prngBucketHsSetCorrRoot,
    CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
    CryptoGames.SM.Construction.abortedPartiesE, CryptoGames.SM.Engine.mkPartiesE,
    CryptoGames.SM.Engine.cGsInitE, CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.Engine.vpMk, CryptoGames.PRFPRNG.prngIface, CryptoGames.PRFPRNG.prngSamplers,
    CryptoGames.PRFPRNG.prngOps, CryptoGames.CKA.ckaSamplers, CryptoGames.CKA.ckaOps,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, bits_zero, bits_one,
    dsl_cost, compCostUB, exprCostUB, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem initPRNGBucketHybridEStateC_excessUB_le (B0 L Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) {Γ'}
    (bE : Expr OO_cka Γ' .bool) : compExcessUB (ckaOpC B0) ckaSampC prngQueryC
      (CryptoGames.SM.Construction.initPRNGBucketHybridEStateC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L Δbucket tL par t bE) ≤
      exprExcessUB (ckaOpC B0) bE + 15 * L + 5000 := by
  cases tL <;> cases par <;> ·
    simp only [CryptoGames.SM.Construction.initPRNGBucketHybridEStateC,
      CryptoGames.SM.Construction.rootPRNGBucketHybridC,
      CryptoGames.SM.Construction.prngBucketHsLc, CryptoGames.SM.Construction.prngBucketHsSetLc,
      CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
      CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.ltOptE,
      CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.boolEq,
      CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE, optNatLit_excessUB,
      exprExcessUB_add, exprExcessUB_modK,
    CryptoGames.SM.Construction.resolveCorrRootE,
    CryptoGames.SM.Construction.lookupPRNGBucketFC, CryptoGames.SM.Construction.tableLookupE,
    CryptoGames.SM.Construction.prngProcessCorrC, CryptoGames.SM.Construction.prngBucketHsEmptyE,
    CryptoGames.SM.Construction.prngBucketHsCache, CryptoGames.SM.Construction.prngBucketHsFTbl,
    CryptoGames.SM.Construction.prngBucketHsCorrRoot,
    CryptoGames.SM.Construction.prngBucketHsSetFTblAt,
    CryptoGames.SM.Construction.prngBucketHsSetCorrRoot,
    CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
    CryptoGames.SM.Construction.abortedPartiesE, CryptoGames.SM.Engine.mkPartiesE,
    CryptoGames.SM.Engine.cGsInitE, CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.Engine.vpMk, ckaOpC, ckaSampC, prngQueryC,
    exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_v4,
    exprExcessUB_v5, exprExcessUB_var, exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat,
    exprExcessUB_none, exprExcessUB_nil, exprExcessUB_sub, exprExcessUB_lt, exprExcessUB_eqN,
    exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst,
    exprExcessUB_snd, exprExcessUB_some, exprExcessUB_cons, exprExcessUB_caseOpt, exprExcessUB_letE,
    exprExcessUB_op, exprExcessUB_foldrB, exprExcessUB_tconst, exprExcessUB_tget, exprExcessUB_tset,
    compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt,
    compExcessUB_sample, compExcessUB_query, Nat.reduceAdd, Nat.add_zero, Nat.zero_add,
    Nat.mul_zero]; omega


private def prngBucketLcFinishC {ι : Type} {Spec' : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka Spec'} (checkGMain : Option Bool) (L Δ : ℕ) (tL : Option ℕ) (t0 : ℕ) : Comp OO_cka I'
      [.prod (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
          (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))
        (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E))
        (.opt .nat), .bool] .bool :=
  match checkGMain with
  | none =>
    rdsl [st, _] do
      (es0, winEp0) ← return (st.1, st.2)
      match winEp0 with
      | none => return false
      | some tWin =>
        let lcOK :=
          match CryptoGames.SM.Construction.prngBucketHsLc (CryptoGames.SM.Engine.esH es0) with
          | none => true
          | some e => !(e < nat t0)
        return (((!(CryptoGames.SM.Engine.esAbort es0) &&
          CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)) &&
          CryptoGames.SM.Engine.cAuthOKE (raw L) (raw Δ)
            (CryptoGames.SM.Engine.optNatLit (raw tL)) tWin (CryptoGames.SM.Engine.esG es0)) && lcOK)
  | some gMain =>
    rdsl [st, _] do
      (es0, winEp0) ← return (st.1, st.2)
      match winEp0 with
      | none => return false
      | some tWin =>
        let lcOK :=
          if bool gMain then
            match CryptoGames.SM.Construction.prngBucketHsLc (CryptoGames.SM.Engine.esH es0) with
            | none => true
            | some e => !(e < nat t0)
          else
            true
        return (((!(CryptoGames.SM.Engine.esAbort es0) &&
          CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)) &&
          CryptoGames.SM.Engine.cAuthOKE (raw L) (raw Δ)
            (CryptoGames.SM.Engine.optNatLit (raw tL)) tWin (CryptoGames.SM.Engine.esG es0)) && lcOK)

set_option linter.unusedSimpArgs false in
private theorem prngBucketLcFinishC_cost_le {ι : Type} {Spec' : OracleSpec.{0, 0} ι} {I' : Iface S_cka Spec'}
    (checkGMain : Option Bool) (L Δ : ℕ) (hΔ : Δ ≤ 4) (tL : Option ℕ) (t0 : ℕ) :
    (prngBucketLcFinishC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (I' := I') checkGMain L Δ tL t0).cost ≤
      240 * L + 2 * bits (tL.getD 0) + bits t0 + 420 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
    (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)
  let hsT := @CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
  let Γf : List (Ty S_cka) := .nat :: .prod (CryptoGames.SM.Engine.esTy vpT hsT) (.opt .nat) ::
    [.prod (CryptoGames.SM.Engine.esTy vpT hsT) (.opt .nat), .bool]
  have hAuth := cAuthOKE_any_cost_le (O' := OO_cka) (vpT := vpT) L Δ hΔ (Γ' := Γf)
    (CryptoGames.SM.Engine.optNatLit tL) .v0 (CryptoGames.SM.Engine.esG (hsT := hsT) (.fst .v1))
  have hOpt : (CryptoGames.SM.Engine.optNatLit (O' := OO_cka) (Γ' := Γf) tL).cost ≤
      bits (tL.getD 0) + 2 := by
    cases tL <;> simp only [CryptoGames.SM.Engine.optNatLit, Option.getD, Expr.cost, bits_zero] <;> omega
  cases checkGMain <;> ·
    dsimp only [prngBucketLcFinishC]
    simp only [CryptoGames.SM.Construction.prngBucketHsLc, esG_cost, esH_cost, esAbort_cost,
      CryptoGames.SM.Engine.cGsWin, Comp.cost, Expr.cost, dsl_cost,
      v0_cost, v1_cost, Nat.reduceAdd] at hAuth ⊢; omega

set_option linter.unusedSimpArgs false in
private theorem prngBucketLcFinishC_excessUB_le {ι : Type} {Spec' : OracleSpec.{0, 0} ι} {I' : Iface S_cka Spec'}
    (B0 : ℕ) (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ)
    (checkGMain : Option Bool) (L Δ : ℕ) (tL : Option ℕ) (t0 : ℕ) : compExcessUB (ckaOpC B0) sC qC
      (prngBucketLcFinishC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (I' := I') checkGMain L Δ tL t0) ≤ 30 := by
  cases checkGMain <;> ·
    simp only [prngBucketLcFinishC, CryptoGames.SM.Construction.prngBucketHsLc,
      CryptoGames.SM.Engine.cAuthOKE, CryptoGames.SM.Engine.cCanonE,
      CryptoGames.SM.validGuessE, CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE,
      CryptoGames.SM.ltOptE, CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.boolEq,
      CryptoGames.SM.receiverOfE, CryptoGames.SM.Engine.esH,
      CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.esG,
      CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs, optNatLit_excessUB,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_var,
      exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_add, exprExcessUB_modK,
      exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite,
      exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some, exprExcessUB_caseOpt,
      exprExcessUB_letE, exprExcessUB_anyB, exprExcessUB_foldrB, compExcessUB_ret, compExcessUB_bind,
      compExcessUB_caseOpt, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega


set_option linter.unusedSimpArgs false in
private theorem hooksPRNGBucketSplitPaperC_costBounded (L B qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    HooksCostBounded
      (CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B (3 + 1) qep tL par gMain t0)
      (20 * L + 2 * bits (qep + 1) + 6 * bits (healEpoch tL) + 4 * bits (tL.getD 0) +
        2 * bits t0 + (B + 1) + 3500) where
  startSend_le := (hooksPRNGBucketParPaperC_costBounded L B qep tL par t0).startSend_le
  startRecv_le h ctx p tE γv σ tn := by
    have hb5 : bits 5 = 3 := rfl
    cases gMain
    · exact (hooksPRNGBucketParPaperC_costBounded L B qep tL par t0).startRecv_le h ctx p tE γv σ tn
    · cases tL <;> cases par <;> ·
        dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
          CryptoGames.SM.Construction.prngBucketStartRecvSplitC,
          CryptoGames.SM.Construction.prngBucketStartRecvMainC]
        refine (cost_bind_ret_le_costUB _ _).trans ?_
        simp only [CryptoGames.SM.Construction.resolveCorrRootE, CryptoGames.SM.Construction.prngBucketHsCache,
          CryptoGames.SM.Construction.prngBucketHsCorrRoot,
          CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
          CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
          CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.ltOptE,
          CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.boolEq,
          CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE, CryptoGames.SM.Engine.optNatLit,
          healEpoch, Option.getD, Option.isSome, ite_true, ite_false,
          Bool.false_eq_true, Bool.true_eq_false,
          CryptoGames.PRFPRNG.prngIface, CryptoGames.PRFPRNG.prngSamplers,
          CryptoGames.PRFPRNG.prngOps, CryptoGames.CKA.ckaSamplers, CryptoGames.CKA.ckaOps,
          Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, dsl_cost, compCostUB, exprCostUB,
          bits_zero, bits_one, bits_two, bits_three, bits_four, hb5, Nat.reduceAdd]; omega
  fsSend_le := (hooksPRNGBucketParPaperC_costBounded L B qep tL par t0).fsSend_le
  fsRecv_le := (hooksPRNGBucketParPaperC_costBounded L B qep tL par t0).fsRecv_le
  commit_le := (hooksPRNGBucketParPaperC_costBounded L B qep tL par t0).commit_le
  reveal_le h ctx p vp := by
    cases gMain
    · cases tL <;> ·
        dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
          CryptoGames.SM.Construction.prngBucketRevealSplitC,
          CryptoGames.SM.Construction.prngBucketRevealForgedHdrC]
        simp only [ite_false, Bool.false_eq_true]
        refine (cost_bind_ret_le_costUB _ _).trans ?_
        simp only [CryptoGames.SM.orE, CryptoGames.SM.maxN, CryptoGames.SM.leN,
          CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.realPartyE,
          CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot,
          CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR, CryptoGames.SM.Engine.vpΓ,
          CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat,
          healEpoch, Option.getD, Option.isSome, ite_true, ite_false,
          Bool.false_eq_true, Bool.true_eq_false,
          CryptoGames.PRFPRNG.prngIface, CryptoGames.PRFPRNG.prngSamplers,
          CryptoGames.PRFPRNG.prngOps, CryptoGames.CKA.ckaSamplers, CryptoGames.CKA.ckaOps,
          Expr.cost, Expr.v0, Expr.v1, Expr.v2,
          bits_zero, bits_one, dsl_cost, compCostUB, exprCostUB, Nat.reduceAdd]; omega
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketRevealSplitC]
      simp only [ite_true]
      exact (hooksPRNGBucketParPaperC_costBounded L B qep tL par t0).reveal_le h ctx p vp

set_option linter.unusedSimpArgs false in
private theorem hooksPRNGBucketSplitPaperC_excessBounded (B0 L B qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) : HooksExcessBounded B0 ckaSampC prngQueryC
      (CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B (3 + 1) qep tL par gMain t0)
      (15 * L + 8000) 380000 (20 * B0 + 3 * bits B + 2710000) where
  startSend_le := (hooksPRNGBucketParPaperC_excessBounded B0 L B qep tL par t0).startSend_le
  startRecv_le h ctx p tE γv σ tn := by
    cases gMain
    · exact (hooksPRNGBucketParPaperC_excessBounded B0 L B qep tL par t0).startRecv_le h ctx p tE γv σ tn
    · cases tL <;> cases par <;> ·
        simp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
          CryptoGames.SM.Construction.prngBucketStartRecvSplitC,
          CryptoGames.SM.Construction.prngBucketStartRecvMainC,
          CryptoGames.SM.Construction.resolveCorrRootE,
          CryptoGames.SM.Construction.prngBucketHsCache,
          CryptoGames.SM.Construction.prngBucketHsCorrRoot,
          CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
          CryptoGames.SM.Construction.validGuessBucketParPaperE, CryptoGames.SM.validGuessE,
          CryptoGames.SM.healedByE, CryptoGames.SM.optNatEqE, CryptoGames.SM.ltOptE,
          CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.boolEq,
          CryptoGames.SM.receiverOfE, CryptoGames.SM.senderOfE, optNatLit_excessUB,
          healEpoch, Option.getD, Option.isSome, ite_true, ite_false,
          Bool.false_eq_true, Bool.true_eq_false,
          ckaOpC, ckaSampC, prngQueryC,
          exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_v4,
          exprExcessUB_var, exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none,
          exprExcessUB_add, exprExcessUB_sub, exprExcessUB_modK, exprExcessUB_lt, exprExcessUB_eqN,
          exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst,
          exprExcessUB_snd, exprExcessUB_some, exprExcessUB_cons, exprExcessUB_caseOpt,
          exprExcessUB_letE, exprExcessUB_op, exprExcessUB_foldrB, exprExcessUB_tget, exprExcessUB_tset,
          compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt,
          compExcessUB_sample, compExcessUB_query, Nat.reduceAdd, Nat.add_zero, Nat.zero_add,
          Nat.mul_zero]; omega
  fsSend_le := (hooksPRNGBucketParPaperC_excessBounded B0 L B qep tL par t0).fsSend_le
  fsRecv_le := (hooksPRNGBucketParPaperC_excessBounded B0 L B qep tL par t0).fsRecv_le
  commit_le := (hooksPRNGBucketParPaperC_excessBounded B0 L B qep tL par t0).commit_le
  reveal_le h ctx p vp := by
    cases gMain
    · simp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketRevealSplitC,
        CryptoGames.SM.Construction.prngBucketRevealForgedHdrC,
        CryptoGames.SM.orE, CryptoGames.SM.maxN, CryptoGames.SM.leN,
        CryptoGames.SM.Engine.cGsEpoch, optNatLit_excessUB, ckaOpC, ckaSampC, prngQueryC,
        healEpoch, Option.getD, Option.isSome, ite_true, ite_false,
        Bool.false_eq_true, Bool.true_eq_false,
        CryptoGames.SM.Engine.realPartyE, CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId,
        CryptoGames.SM.Engine.vpRoot, CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR,
        CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat,
        exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_var, exprExcessUB_unit,
        exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not,
        exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
        exprExcessUB_none, exprExcessUB_some, exprExcessUB_caseOpt, exprExcessUB_letE,
        compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt,
        compExcessUB_query, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega
    · dsimp only [CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC,
        CryptoGames.SM.Construction.prngBucketRevealSplitC]
      simp only [ite_true]
      exact (hooksPRNGBucketParPaperC_excessBounded B0 L B qep tL par t0).reveal_le h ctx p vp



private def splitHandleC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)
      (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E))
    (L Δ qep maxSkip : ℕ) (gMain : Bool) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka) : Comp OO_cka I'
      [.prod (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
          (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))
        (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E))
        (.opt .nat),
       (CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).Q]
      (.prod (CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).R (.prod (CryptoGames.SM.Engine.esTy
          (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
            (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))
          (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E))
          (.opt .nat))) :=
  rdsl [st, q] do
    (es0, winEp0, q0) ← return (st.1, st.2, q)
    match q0 with
    | .inl qBase =>
      match qBase with
      | .inl (.inl (.inl (.inl x))) =>
        (p0, m0, r0) ← return x
        if CryptoGames.SM.orE (CryptoGames.SM.Engine.esAbort es0)
            (CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)) then
          return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
        else
          match CryptoGames.SM.Engine.cEpMgmtE (raw Δ) (raw qep) (CryptoGames.SM.Engine.esG es0) p0
              (CryptoGames.SM.isSomeE r0) with
          | none => return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
          | some s1 =>
            (res, h') ← CryptoGames.SM.Engine.vSendC (raw hk) (CryptoGames.SM.Engine.esH es0) s1 p0
              (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt s1) p0) m0 none r0
            match res with
            | none =>
              return (.inl (inl (inl (inl (inl none)))),
                (CryptoGames.SM.Engine.esMk (CryptoGames.SM.Engine.esG es0) h' true, winEp0))
            | some (st', ct) =>
              let recE :=
                ((p0, CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch s1) p0,
                  CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsIdx s1) p0 + 1), m0, ct)
              let g' := CryptoGames.SM.Engine.cRecordE (raw L) (raw Δ) s1 p0 st' recE false
              return (.inl (inl (inl (inl (inl (some ct))))),
                (CryptoGames.SM.Engine.esMk g' h' (CryptoGames.SM.Engine.esAbort es0), winEp0))
      | .inl (.inl (.inl (.inr _))) =>
        return (.inl (inl (inl (inl (inr none)))), (es0, winEp0))
      | .inl (.inl (.inr x)) =>
        (out, es') ← CryptoGames.SM.Engine.deliverEC (raw hk) L maxSkip (raw cfg) es0 x
        return (.inl (inl (inl (inr out))), (es', winEp0))
      | .inl (.inr x) =>
        let wasWin := CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)
        let isNewForged :=
          (x.2.1.1 == CryptoGames.SM.Engine.vpTcurNat
            (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt (CryptoGames.SM.Engine.esG es0)) x.1) + 1) &&
            !(CryptoGames.SM.Construction.isHonestHdrPRNGBucketE (ckaInitA := ckaInitA)
              (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
              (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
              (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
              (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
              (defaultE := defaultE) (CryptoGames.SM.Engine.esH es0) x.2.1)
        (out, es') ← CryptoGames.SM.Engine.injectEC (raw hk) L (raw Δ) qep (raw cfg) es0 x
        let winEp' :=
          if !wasWin && CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es') &&
              CryptoGames.SM.orE (bool gMain) isNewForged then
            some x.2.1.1
          else winEp0
        return (.inl (inl (inr out)), (es', winEp'))
      | .inr p0 =>
        let s0 := CryptoGames.SM.Engine.esG es0
        if CryptoGames.SM.orE (CryptoGames.SM.Engine.esAbort es0)
            (CryptoGames.SM.orE (CryptoGames.SM.Engine.cGsWin s0)
              (!(CryptoGames.SM.Engine.cCorrAllowedPaperE (raw L) s0 p0))) then
          return (.inl (inr none), (es0, winEp0))
        else
          let s1 := CryptoGames.SM.Engine.cAfterCorrE (raw L) s0 p0
          (res, h') ← CryptoGames.SM.Engine.HooksC.reveal (raw hk) (CryptoGames.SM.Engine.esH es0) s0 p0
            (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt s0) p0)
          match res with
          | none =>
            return (.inl (inr none), (CryptoGames.SM.Engine.esMk s0 h' true, winEp0))
          | some stOut =>
            return (.inl (inr (some stOut)),
              (CryptoGames.SM.Engine.esMk s1 h' (CryptoGames.SM.Engine.esAbort es0), winEp0))
    | .inr x =>
      let wasWin := CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es0)
      (out, es') ← CryptoGames.SM.Engine.deliverForgeEC (raw hk) L (raw Δ) qep (raw cfg) es0 x
      let winEp' :=
        if !wasWin && CryptoGames.SM.Engine.cGsWin (CryptoGames.SM.Engine.esG es') && bool gMain then
          some x.2.2.1.1
        else winEp0
      return (.inr out, (es', winEp'))

set_option linter.unusedSimpArgs false in
private theorem splitHandleC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cka (unifSpec + TSpec)}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)
      (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E))
    (H L Δ qep maxSkip C_inj : ℕ) (hΔ : Δ ≤ 4) (gMain : Bool) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hhk : HooksCostBounded hk H) :
    (splitHandleC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      hk L Δ qep maxSkip gMain cfg).cost ≤
      3 * H + 6000 * L + 5 * bits qep + 2 * (maxSkip + 1) + C_inj + 8000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
    (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)
  let hsT := @CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
  let psT := CryptoGames.CKA.ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
  let esT := CryptoGames.SM.Engine.esTy vpT hsT
  let qT := (CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).Q
  let txQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let chQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let dlQ : Ty S_cka := .prod .bool ckaHdrCtT
  let dfQ : Ty S_cka := .prod .bool (.prod ckaHdrCtT ckaHdrCtT)
  let smqT : Ty S_cka := .sum (.sum (.sum (.sum txQ chQ) dlQ) dlQ) .bool
  let Γ0 : List (Ty S_cka) := .prod esT (.prod (.opt .nat) qT) :: [.prod esT (.opt .nat), qT]
  let Γ_df : List (Ty S_cka) := dfQ :: Γ0; let Γ_cr : List (Ty S_cka) := .bool :: smqT :: Γ0
  let Γ_cr2 : List (Ty S_cka) := psT :: .prod (.opt psT) hsT :: Γ_cr
  let Γ_ij : List (Ty S_cka) := dlQ :: .sum (.sum (.sum txQ chQ) dlQ) dlQ :: smqT :: Γ0
  let Γ_dl : List (Ty S_cka) := dlQ :: .sum (.sum txQ chQ) dlQ :: .sum (.sum (.sum txQ chQ) dlQ) dlQ :: smqT :: Γ0
  let Γ_tx0 : List (Ty S_cka) := txQ :: txQ :: .sum txQ chQ :: .sum (.sum txQ chQ) dlQ :: .sum (.sum (.sum txQ chQ) dlQ) dlQ :: smqT :: Γ0
  let Γ_tx1 : List (Ty S_cka) := CryptoGames.SM.Engine.cGsTy vpT :: Γ_tx0
  let Γ_tx2 : List (Ty S_cka) := .prod vpT ckaHdrCtT :: .prod (.opt (.prod vpT ckaHdrCtT)) hsT :: Γ_tx1
  have hep := cEpMgmtE_any_cost_le (O' := OO_cka) (vpT := vpT) Δ qep hΔ (Γ' := Γ_tx0)
    (CryptoGames.SM.Engine.esG (.fst .v6)) (.fst .v0) (CryptoGames.SM.isSomeE (.snd (.snd .v0)))
  have hvs := vSendC_any_cost_le hk H hhk (Γ' := Γ_tx1) (CryptoGames.SM.Engine.esH (.fst .v7)) .v0
    (.fst .v1) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt .v0) (.fst .v1)) (.fst (.snd .v1)) .none (.snd (.snd .v1))
  have hrec := cRecordE_any_cost_le (O' := OO_cka) (vpT := vpT) L Δ hΔ (Γ' := Γ_tx2) .v2 (.fst .v3) (.fst .v0)
    (.pair (.pair (.fst .v3) (.pair (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v2) (.fst .v3))
      (.add (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsIdx .v2) (.fst .v3)) (.nat 1))))
      (.pair (.fst (.snd .v3)) (.snd .v0))) (.bool false)
  have hdl := deliverEC_any_cost_le hk H L maxSkip cfg hhk (Γ' := Γ_dl) (.fst .v4) .v0
  have hij := injectEC_anyCfg_cost_le hk H L Δ qep C_inj hΔ cfg hcfg hhk (Γ' := Γ_ij) (.fst .v3) .v0
  have hca := corrAllowedChoiceE_cost_le (vpT := vpT) true L (Γ' := Γ_cr)
    (CryptoGames.SM.Engine.esG (O' := OO_cka) (.fst .v2)) .v0
  have hac := cAfterCorrE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' := Γ_cr2)
    (CryptoGames.SM.Engine.esG (hsT := hsT) (.fst .v4)) .v2
  have hrv := hhk.reveal_le (Γ' := Γ_cr) (CryptoGames.SM.Engine.esH (.fst .v2))
    (CryptoGames.SM.Engine.esG (.fst .v2)) .v0
    (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt (CryptoGames.SM.Engine.esG (.fst .v2))) .v0)
  have hdf := deliverForgeEC_anyCfg_cost_le hk H L Δ qep C_inj hΔ cfg hcfg hhk (Γ' := Γ_df) (.fst .v1) .v0
  dsimp only [corrAllowedChoiceE] at hca
  simp only [esG_cost, esH_cost, pGet_cost, cGsSt_cost, cGsEpoch_cost, CryptoGames.SM.Engine.cGsIdx,
    isSomeE_cost, Expr.cost, dsl_cost, v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, v6_cost,
    Expr.v7, bits_one, Nat.reduceAdd] at hep hvs hrec hdl hij hca hac hrv hdf
  dsimp only [splitHandleC]
  simp only [CryptoGames.SM.Construction.isHonestHdrPRNGBucketE,
    CryptoGames.SM.Construction.prngBucketHsCache, CryptoGames.SM.Engine.vpTcurNat,
    CryptoGames.SM.Engine.vpTcur, pGet_cost, cGsSt_cost,
    CryptoGames.SM.orE, CryptoGames.SM.Engine.cGsIdx,
    CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.esMk, esG_cost, esH_cost, esAbort_cost,
    Comp.cost, Expr.cost, dsl_cost, v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, v5_cost, v6_cost,
    Expr.v7, bits_zero, bits_one, Nat.reduceAdd]; omega

private theorem prngBucketSplitHandle_cost_le (H L B Δcka Δbucket qep maxSkip C_inj : ℕ) (hΔ : 2 + Δcka ≤ 4)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
      ((CryptoGames.SM.Construction.bucketParPaperAuthCfgEC Δbucket tL par).injectFullE e).cost ≤
        3 * e.cost + C_inj)
    (hhk : HooksCostBounded (CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B Δbucket qep tL par gMain t0) H) :
    (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen (ckaInitA := ckaInitA)
      (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka Δbucket qep maxSkip tL par gMain t0).handle.cost ≤
      3 * H + 6000 * L + 5 * bits qep + 2 * (maxSkip + 1) + C_inj + 8000 :=
  splitHandleC_cost_le _ H L (2 + Δcka) qep maxSkip C_inj hΔ gMain _ hcfg hhk

set_option linter.unusedSimpArgs false in
private theorem splitHandleC_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)
      (@CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E))
    (Ho Hs Hr L Δ qep maxSkip : ℕ) (gMain : Bool) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat),
      exprExcessUB (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprExcessUB (ckaOpC B0) e)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr) : compExcessUB (ckaOpC B0) sC qC
      (splitHandleC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        hk L Δ qep maxSkip gMain cfg) ≤
      8 * Ho + Hs + 3 * Hr + 600 * L + 35000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
    (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)
  let hsT := @CryptoGames.SM.Construction.prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
  let esT := CryptoGames.SM.Engine.esTy vpT hsT
  let qT := (CryptoGames.CKA.ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).Q
  let txQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let chQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let dlQ : Ty S_cka := .prod .bool ckaHdrCtT
  let dfQ : Ty S_cka := .prod .bool (.prod ckaHdrCtT ckaHdrCtT)
  let smqT : Ty S_cka := .sum (.sum (.sum (.sum txQ chQ) dlQ) dlQ) .bool
  let Γ0 : List (Ty S_cka) := .prod esT (.prod (.opt .nat) qT) :: [.prod esT (.opt .nat), qT]
  let Γ_df : List (Ty S_cka) := dfQ :: Γ0; let Γ_cr : List (Ty S_cka) := .bool :: smqT :: Γ0
  let Γ_ij : List (Ty S_cka) := dlQ :: .sum (.sum (.sum txQ chQ) dlQ) dlQ :: smqT :: Γ0
  let Γ_dl : List (Ty S_cka) := dlQ :: .sum (.sum txQ chQ) dlQ :: .sum (.sum (.sum txQ chQ) dlQ) dlQ :: smqT :: Γ0
  let Γ_tx0 : List (Ty S_cka) := txQ :: txQ :: .sum txQ chQ :: .sum (.sum txQ chQ) dlQ :: .sum (.sum (.sum txQ chQ) dlQ) dlQ :: smqT :: Γ0
  let Γ_tx1 : List (Ty S_cka) := CryptoGames.SM.Engine.cGsTy vpT :: Γ_tx0
  have hvs := vSendC_excessUB_le hk Ho Hs Hr hhk (Γ' := Γ_tx1) (CryptoGames.SM.Engine.esH (.fst .v7)) .v0
    (.fst .v1) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt .v0) (.fst .v1)) (.fst (.snd .v1)) .none (.snd (.snd .v1))
  have hdl := deliverEC_any_excessUB_le hk Ho Hs Hr L maxSkip cfg hhk (Γ' := Γ_dl) (.fst .v4) .v0
  have hij := injectEC_anyCfg_excessUB_le hk Ho Hs Hr L Δ qep cfg hcfg hhk (Γ' := Γ_ij) (.fst .v3) .v0
  have hca := corrAllowedChoiceE_excessUB (vpT := vpT) B0 true L (Γ' := Γ_cr)
    (CryptoGames.SM.Engine.esG (O' := OO_cka) (.fst .v2)) .v0
  have hrv := hhk.reveal_le (Γ' := Γ_cr) (CryptoGames.SM.Engine.esH (.fst .v2))
    (CryptoGames.SM.Engine.esG (.fst .v2)) .v0
    (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt (CryptoGames.SM.Engine.esG (.fst .v2))) .v0)
  have hdf := deliverForgeEC_anyCfg_excessUB_le hk Ho Hs Hr L Δ qep cfg hcfg hhk (Γ' := Γ_df) (.fst .v1) .v0
  dsimp only [corrAllowedChoiceE] at hca
  simp only [CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.cGsSt,
    CryptoGames.SM.pGet, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3,
    exprExcessUB_v4, exprExcessUB_v7, exprExcessUB_var, exprExcessUB_none, exprExcessUB_ite,
    exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_letE,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hvs hdl hij hca hrv hdf
  dsimp only [splitHandleC]
  simp only [CryptoGames.SM.Construction.isHonestHdrPRNGBucketE,
    CryptoGames.SM.Construction.prngBucketHsCache, CryptoGames.SM.Engine.vpTcurNat,
    CryptoGames.SM.Engine.vpTcur, ckaOpC,
    CryptoGames.SM.Engine.cEpMgmtE, CryptoGames.SM.Engine.cRecordE,
    CryptoGames.SM.Engine.cAfterCorrE, CryptoGames.SM.Engine.cSafeChE, CryptoGames.SM.Engine.cLeakE,
    CryptoGames.SM.Engine.cCompInsertE, CryptoGames.SM.Engine.cCompSetE,
    CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH,
    CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.cGsSt,
    CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsEpoch,
    CryptoGames.SM.Engine.cGsIdx, CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsTrans,
    CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp, CryptoGames.SM.Engine.cGsMaxAcc,
    CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs, CryptoGames.SM.Engine.cRecPos,
    CryptoGames.SM.sendsInE, CryptoGames.SM.healedByE, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN,
    CryptoGames.SM.leN, CryptoGames.SM.pSet, CryptoGames.SM.pGet, CryptoGames.SM.orE,
    CryptoGames.SM.isSomeE, CryptoGames.SM.boolEq,
    CryptoGames.SM.otherE, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
    exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_v4,
    exprExcessUB_v5, exprExcessUB_v6, exprExcessUB_v7, exprExcessUB_var, exprExcessUB_unit,
    exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_nil, exprExcessUB_add,
    exprExcessUB_modK, exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite,
    exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_inl, exprExcessUB_inr,
    exprExcessUB_some, exprExcessUB_cons, exprExcessUB_caseOpt, exprExcessUB_letE, exprExcessUB_op,
    exprExcessUB_foldrB, exprExcessUB_tget, exprExcessUB_tset,
    compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt, compExcessUB_caseSum,
    Nat.reduceAdd, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega

private theorem prngBucketSplitHandle_excessUB_le (B0 Ho Hs Hr L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprExcessUB (ckaOpC B0)
        ((CryptoGames.SM.Construction.bucketParPaperAuthCfgEC Δbucket tL par).injectFullE e) ≤
        4 * exprExcessUB (ckaOpC B0) e)
    (hhk : HooksExcessBounded B0 ckaSampC prngQueryC
      (CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B Δbucket qep tL par gMain t0) Ho Hs Hr) :
    compExcessUB (ckaOpC B0) ckaSampC prngQueryC
      (CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B Δcka Δbucket qep maxSkip tL par gMain t0).handle ≤
      8 * Ho + Hs + 3 * Hr + 600 * L + 35000 :=
  splitHandleC_excessUB_le _ Ho Hs Hr L (2 + Δcka) qep maxSkip gMain _ hcfg hhk

set_option linter.unusedSimpArgs false in

set_option maxRecDepth 100000 in
theorem redPRNGAuthDFPaperBucketSplitProg_parts_le (B0 q qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (ht0 : t0 < qep + 2) (htL : tL.getD 0 ≤ qep + 2) :
    let P := CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B0 1 qep maxForwardJumps tL par gMain t0
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.init +
      compCostW (ckaOpC B0) ckaSampC prngQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B0) ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  subst hB0
  intro P
  have hqep1 := bits_succ_le qep
  have ht0_bits := bits_le_bits_qep_add (x := t0) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have htH_bits := bits_healEpoch_le tL
  constructor
  · let e0 := CryptoGames.SM.Construction.initPRNGBucketHybridEStateC (ckaInitA := ckaInitA)
      (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (Γ' := [.unit]) (q + 1) (3 + 1) tL par t0 (.bool false)
    have hiC := (bind_ret_bucketInit_cost_le e0).trans
      (Nat.add_le_add_right (initPRNGBucketHybridEStateC_cost_le (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) (Γ' := [.unit]) (q + 1) (3 + 1) tL par t0 (.bool false)) 8)
    have hiE := (bind_ret_bucketInit_excessUB_le (opC := ckaOpC ((q + 1) * (maxForwardJumps + 1))) (sC := ckaSampC)
      (qC := prngQueryC) e0).trans (initPRNGBucketHybridEStateC_excessUB_le
        (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
        ((q + 1) * (maxForwardJumps + 1)) (q + 1) (3 + 1) tL par t0 (.bool (Γ := [.unit]) false))
    have hiW := compCostW_le_cost_add_excessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1)))
      ckaSampC prngQueryC P.init
    have hfC := prngBucketLcFinishC_cost_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE)
      (I' := CryptoGames.PRFPRNG.prngIface KC Γ CCoins T I KR RSt K
        SS RS M E sampKR sampKC sampCCoins sampI sampK) (some gMain) (q + 1) (2 + 1) (by omega) tL t0
    have hfE := prngBucketLcFinishC_excessUB_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE)
      (I' := CryptoGames.PRFPRNG.prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      ((q + 1) * (maxForwardJumps + 1)) ckaSampC prngQueryC (some gMain) (q + 1) (2 + 1) tL t0
    have hfW := compCostW_le_cost_add_excessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1)))
      ckaSampC prngQueryC P.finish
    simp only [Expr.cost, exprExcessUB_bool, Nat.reduceAdd, bits_four] at hiC hiE
    dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
      CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen,
      prngBucketLcFinishC, e0] at hiC hiE hiW hfC hfE hfW ⊢
    generalize (q + 1) * (maxForwardJumps + 1) = B0 at hiE hfE hiW hfW ⊢
    simp only [fig8AtomicStepBound, maxForwardJumps, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  · let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
    let H := 30 * L + 15 * bits qep + B + 5000
    let Ho := 30 * L + 10000; let Hs := 400000; let Hr := 20 * B + 3 * bits B + 2710000
    have hmfj : maxForwardJumps = 25000 := rfl
    have hbB := bits_le_add_one B
    have hhkC : HooksCostBounded (CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA)
          (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
          (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
          (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
          (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
          (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B (3 + 1) qep tL par gMain t0) H :=
      (hooksPRNGBucketSplitPaperC_costBounded L B qep tL par gMain t0).mono
        (by dsimp only [L, B, H]; generalize (q + 1) * (maxForwardJumps + 1) = Bv at ⊢; omega)
    have hhkE : HooksExcessBounded B ckaSampC prngQueryC
        (CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA)
          (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
          (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
          (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
          (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
          (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B (3 + 1) qep tL par gMain t0) Ho Hs Hr :=
      (hooksPRNGBucketSplitPaperC_excessBounded B L B qep tL par gMain t0).mono
        (by dsimp only [L, Ho]; omega) (by decide) le_rfl
    have hC := prngBucketSplitHandle_cost_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
      H L B 1 (3 + 1) qep maxForwardJumps (2 * bits (tL.getD 0) + 80) (by omega) tL par gMain t0
      (fun e => validGuessBucketParPaperE_cost_le tL par e) hhkC
    have hE := prngBucketSplitHandle_excessUB_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
      B Ho Hs Hr L B 1 (3 + 1) qep maxForwardJumps tL par gMain t0
      (fun e => validGuessBucketParPaperE_excessUB B tL par e) hhkE
    have hW := compCostW_le_cost_add_excessUB (ckaOpC B) ckaSampC prngQueryC P.handle
    unfold fig8AtomicStepBound
    dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProg,
      L, B, H, Ho, Hs, Hr] at hC hE hW hbB ⊢
    generalize bits ((q + 1) * (maxForwardJumps + 1)) = bB at hE hbB
    generalize (q + 1) * (maxForwardJumps + 1) = Bv at hC hE hW hbB ⊢
    generalize (q + 1) * (3 * bits qep + 60) = Lbq at ⊢
    omega

end BucketPrng

end Computational.Proofs.WordRAM.Session.OuterDFSimHCostCore
