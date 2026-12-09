/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Fig8WeightedParts -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.DFProgBoundsBase
import Computational.Proofs.SessionCostedFig8.ProgBoundsDefs
import Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
import Computational.Proofs.SessionCostedFig8.DFProgBoundsShifted
import Computational.Proofs.ReductionDsl.CostWBounds
import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds2 -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim -- proof-setup: allow-public-import

/-!
# Cost Bounds for Paper Atomic `DeliverForge` Reductions

Compiles the `Paper` and `CasePaper` atomic `DeliverForge` reductions and proves their
`GRedBounded` obligations by delegating `init`/`finish` and base `handle` bounds to
`DFProgBoundsBase` and `DFProgBoundsShifted`.-/

open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (compExcessUB)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (isSomeE_cost mAcceptE_cost_le
  mAfterCorrE_cost_le mB_cost mChallContainsE_cost_le mEpMgmtE_cost_le mEpoch_cost mIdx_cost
  mInTransitE_cost_le mRecordE_cost_le mSafeChE_cost_le otherE_cost pGet_cost recPos_cost
  v0_cost v1_cost v2_cost v3_cost v4_cost v5_cost)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (compCostW_le_of_parts)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsShifted (compileCkaDFAtomic_gRedBounded_df
  compileFsDFAtomic_gRedBounded_df compilePrngDFAtomic_gRedBounded_df
  redCKAAuthDFShiftedDir2PaperAtomicProg_gRedBounded redCKAAuthDFShiftedPaperAtomicProg_gRedBounded
  redFSAuthDFShiftedDir2PaperAtomicProg_gRedBounded redFSAuthDFShiftedPaperAtomicProg_gRedBounded
  redPRNGAuthDFShiftedDir2PaperAtomicProg_gRedBounded redPRNGAuthDFShiftedPaperAtomicProg_gRedBounded)
open Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (const_le_fig8AtomicStepBound
  linear_le_fig8AtomicStepBound)
open CryptoGames.SM.Construction (Header)
open ReductionDsl (Comp CostedReduction Expr Iface Ops Sig Ty atomicFig8Ops bits fig8SmCodecDF
  fig8SmIfaceDF ckaTargetIface fsaeadHeaderIface prngTargetIface)

public section

namespace Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Expr Comp CostedReduction atomicFig8Ops fig8SmIfaceDF fig8SmCodecDF
  ckaTargetIface prngTargetIface fsaeadHeaderIface bits reductionSizeBudget)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (smOpC smSampC smQueryC ckaOpC ckaSampC
  ckaQueryC prngQueryC fsQueryC)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compCostW)
open Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
  (challSimDF'PaperProg_size_le redCKAAuthDFPaperProg_size_le
   redPRNGAuthDFPaperProg_size_le redFSAuthDFPaperProg_size_le)

section GenericDFWrappers

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt)

theorem compileSmDFAtomic_gRedBounded_df
    (R : CostedReduction (Bundles.fig8SmOpsShallow ℓ Pt)
      (CryptoGames.SM.smIfaceDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (CryptoGames.SM.smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW smOpC smSampC smQueryC R.init + compCostW smOpC smSampC smQueryC R.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS R.init +
      Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS R.handle +
      Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS R.finish + 600 ≤
        reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) :=
  DFProgBoundsBase.compileSmDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam R q qep qOut
    hparts (by omega) hQ

end GenericDFWrappers

section ChallSimDFPaperParts

set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

variable
  {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

local notation "S_sm" => CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C
local notation "OO_sm" => CryptoGames.SM.smOps init send receive eqMsg eqCt blank injOK stOK φ
local notation "SQ_df" => CryptoGames.SM.smQDF Key St St₂ Msg Coins RCoins C

private lemma mCorrAllowedPaperE_cost_le' {O' : Ops S_sm} (K : ℕ) {Γ}
    (s : Expr O' Γ CryptoGames.SM.mirrorTy) (p : Expr O' Γ .bool) :
    (CryptoGames.SM.mCorrAllowedPaperE K s p).cost ≤ s.cost + p.cost + 20 * K + 20 := by
  have hmax34 : max 3 4 = 4 := rfl
  simp only [CryptoGames.SM.mCorrAllowedPaperE, CryptoGames.SM.mChall, CryptoGames.SM.boolEq,
    CryptoGames.SM.posSender, CryptoGames.SM.otherE, Expr.cost, v0_cost, v1_cost, hmax34, Nat.reduceAdd]; omega

private lemma simTransmitC'DFPaper_cost_le' (qep : ℕ) {Γ}
    (s : Expr OO_sm Γ CryptoGames.SM.mirrorTy)
    (arg : Expr OO_sm Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins))))) :
    (CryptoGames.SM.simTransmitC'DFPaper (stSort := stSort) (sampKey := sampKey)
      (sampCoins := sampCoins) (sampRCoins := sampRCoins) 3 qep s arg).cost ≤
      s.cost + arg.cost + 5 * bits qep + 1205 := by
  have hb1 : bits 1 = 1 := rfl
  let Γ0 : List (Ty S_sm) := .prod CryptoGames.SM.mirrorTy (.prod .bool (.prod (.base .msg) (.opt (.base .coins)))) :: Γ
  let Γ1 : List (Ty S_sm) := .base .ct :: .opt (.base .ct) :: Γ0
  let Γ2 : List (Ty S_sm) := CryptoGames.SM.mirrorTy :: Γ1
  have hep := mEpMgmtE_cost_le (O' := OO_sm) qep (Γ := Γ1) (.fst .v2) (.fst (.snd .v2)) (.bool false)
  have hrec := mRecordE_cost_le (O' := OO_sm) (Γ := Γ2) .v0 (.fst (.snd .v3))
    (.pair (.pair (.fst (.snd .v3)) (.pair (CryptoGames.SM.pGet (CryptoGames.SM.mEpoch .v0) (.fst (.snd .v3)))
        (.add (CryptoGames.SM.pGet (CryptoGames.SM.mIdx .v0) (.fst (.snd .v3))) (.nat 1))))
      (.pair (.fst (.snd (.snd .v3))) .v1)) (.bool false)
  simp only [pGet_cost, mEpoch_cost, mIdx_cost, v0_cost, v1_cost, v2_cost, v3_cost, Expr.cost, hb1, Nat.reduceAdd] at hep hrec
  simp only [CryptoGames.SM.simTransmitC'DFPaper, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]; omega

private lemma simChallC'DFPaper_cost_le' (qep : ℕ) {Γ}
    (s : Expr OO_sm Γ CryptoGames.SM.mirrorTy)
    (arg : Expr OO_sm Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins)))))) :
    (CryptoGames.SM.simChallC'DFPaper (stSort := stSort) (sampKey := sampKey)
      (sampCoins := sampCoins) (sampRCoins := sampRCoins) 3 qep s arg).cost ≤
      s.cost + arg.cost + 5 * bits qep + 1405 := by
  have hb1 : bits 1 = 1 := rfl
  let Γ0 : List (Ty S_sm) := .prod CryptoGames.SM.mirrorTy (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins))))) :: Γ
  let Γ1 : List (Ty S_sm) := CryptoGames.SM.mirrorTy :: Γ0
  let Γ2 : List (Ty S_sm) := .base .ct :: .opt (.base .ct) :: Γ1
  have hep := mEpMgmtE_cost_le (O' := OO_sm) qep (Γ := Γ0) (.fst .v0) (.fst (.snd .v0)) (.bool false)
  have hsc := mSafeChE_cost_le (O' := OO_sm) (Γ := Γ1) .v0 (.fst (.snd .v1))
  have hrec := mRecordE_cost_le (O' := OO_sm) (Γ := Γ2) .v2 (.fst (.snd .v3))
    (.pair (.pair (.fst (.snd .v3)) (.pair (CryptoGames.SM.pGet (CryptoGames.SM.mEpoch .v2) (.fst (.snd .v3)))
        (.add (CryptoGames.SM.pGet (CryptoGames.SM.mIdx .v2) (.fst (.snd .v3))) (.nat 1))))
      (.pair (.ite (CryptoGames.SM.mB (.fst .v3)) (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3)))) .v0)) (.bool true)
  simp only [pGet_cost, mEpoch_cost, mIdx_cost, mB_cost, v0_cost, v1_cost, v2_cost, v3_cost, Expr.cost, hb1, Nat.reduceAdd] at hep hsc hrec
  simp only [CryptoGames.SM.simChallC'DFPaper, mB_cost, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]; omega

private lemma simDeliverCDF_cost_le' (K : ℕ) {Γ}
    (s : Expr OO_sm Γ CryptoGames.SM.mirrorTy) (arg : Expr OO_sm Γ (.prod .bool (.base .ct))) :
    (CryptoGames.SM.simDeliverCDF (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) K s arg).cost ≤ s.cost + arg.cost + 400 * K + 1000 := by
  let Γ0 : List (Ty S_sm) := .prod CryptoGames.SM.mirrorTy (.prod .bool (.base .ct)) :: Γ
  let Γ1 : List (Ty S_sm) := .prod .nat (.prod .nat (.opt (.base .msg))) ::
    CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C :: .opt (CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C) :: Γ0
  let Γ2 : List (Ty S_sm) := CryptoGames.SM.recTy :: Γ1
  have hit := mInTransitE_cost_le K ((.fst .v3) : Expr OO_sm Γ1 _) (CryptoGames.SM.otherE (.fst (.snd .v3))) (.snd (.snd .v3))
  have hcc := mChallContainsE_cost_le (O' := OO_sm) K (Γ := Γ2) (.fst .v4) (CryptoGames.SM.recPos .v0)
  have hacc := mAcceptE_cost_le (O' := OO_sm) K (Γ := Γ2) (.fst .v4) (.fst (.snd .v4)) (CryptoGames.SM.recPos .v0)
  simp only [otherE_cost, recPos_cost, v0_cost, v3_cost, v4_cost, Expr.cost, Nat.reduceAdd] at hit hcc hacc
  simp only [CryptoGames.SM.simDeliverCDF, Comp.cost, Expr.cost, v0_cost, v1_cost, v3_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]; omega

private lemma simInjectCDF_cost_le' (K : ℕ) {Γ}
    (s : Expr OO_sm Γ CryptoGames.SM.mirrorTy) (arg : Expr OO_sm Γ (.prod .bool (.base .ct))) :
    (CryptoGames.SM.simInjectCDF (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) K s arg).cost ≤ s.cost + arg.cost + 250 * K + 900 := by
  let Γ0 : List (Ty S_sm) := .prod CryptoGames.SM.mirrorTy (.prod .bool (.base .ct)) :: Γ
  let Γ1 : List (Ty S_sm) := .prod .nat (.prod .nat (.opt (.base .msg))) ::
    CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C :: .opt (CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C) :: Γ0
  have hacc := mAcceptE_cost_le (O' := OO_sm) K (Γ := Γ1) (.fst .v3) (.fst (.snd .v3))
    (.pair (CryptoGames.SM.otherE (.fst (.snd .v3))) (.pair (.fst .v0) (.fst (.snd .v0))))
  simp only [otherE_cost, v0_cost, v3_cost, Expr.cost, Nat.reduceAdd] at hacc
  simp only [CryptoGames.SM.simInjectCDF, Comp.cost, Expr.cost, v0_cost, v1_cost, v3_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]; omega

private lemma simCorrCDFPaper_cost_le' (K : ℕ) {Γ}
    (s : Expr OO_sm Γ CryptoGames.SM.mirrorTy) (p : Expr OO_sm Γ .bool) :
    (CryptoGames.SM.simCorrCDFPaper (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) K s p).cost ≤ s.cost + p.cost + 420 * K + 4100 := by
  let Γ0 : List (Ty S_sm) := .prod CryptoGames.SM.mirrorTy .bool :: Γ
  let Γ1 : List (Ty S_sm) := .opt (.base stSort) :: Γ0
  have hca := mCorrAllowedPaperE_cost_le' (O' := OO_sm) K (Γ := Γ0) (.fst .v0) (.snd .v0)
  have hac := mAfterCorrE_cost_le (O' := OO_sm) K (Γ := Γ1) (.fst .v1) (.snd .v1)
  simp only [v0_cost, v1_cost, Expr.cost, Nat.reduceAdd] at hca hac
  simp only [CryptoGames.SM.simCorrCDFPaper, isSomeE_cost, Comp.cost, Expr.cost, v0_cost, v1_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]; omega

private lemma simDeliverForgeCDF_cost_le' (K : ℕ) {Γ}
    (s : Expr OO_sm Γ CryptoGames.SM.mirrorTy) (arg : Expr OO_sm Γ (.prod .bool (.prod (.base .ct) (.base .ct)))) :
    (CryptoGames.SM.simDeliverForgeCDF (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) K s arg).cost ≤ s.cost + arg.cost + 250 * K + 900 := by
  let Γ0 : List (Ty S_sm) := .prod CryptoGames.SM.mirrorTy (.prod .bool (.prod (.base .ct) (.base .ct))) :: Γ
  let Γ1 : List (Ty S_sm) := .prod .nat (.prod .nat (.opt (.base .msg))) ::
    CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C :: .opt (CryptoGames.SM.smRrTy Key St St₂ Msg Coins RCoins C) :: Γ0
  have hacc := mAcceptE_cost_le (O' := OO_sm) K (Γ := Γ1) (.fst .v3) (.fst (.snd .v3))
    (.pair (CryptoGames.SM.otherE (.fst (.snd .v3))) (.pair (.fst .v0) (.fst (.snd .v0))))
  simp only [otherE_cost, v0_cost, v3_cost, Expr.cost, Nat.reduceAdd] at hacc
  simp only [CryptoGames.SM.simDeliverForgeCDF, Comp.cost, Expr.cost, v0_cost, v1_cost, v3_cost, CryptoGames.SM.smIfaceDF, Nat.reduceAdd]; omega

private lemma simHandleC'DFPaper_cost_le' (K qep : ℕ) :
    (CryptoGames.SM.simHandleC'DFPaper (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
      K 3 qep).cost ≤ 5 * bits qep + 420 * K + 4205 := by
  let trQ : Ty S_sm := .prod .bool (.prod (.base .msg) (.opt (.base .coins)))
  let chQ : Ty S_sm := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins))))
  let dlQ : Ty S_sm := .prod .bool (.base .ct)
  let dfQ : Ty S_sm := .prod .bool (.prod (.base .ct) (.base .ct))
  let s1 : Ty S_sm := .sum (.sum (.sum (.sum trQ chQ) dlQ) dlQ) .bool
  let s2 : Ty S_sm := .sum (.sum (.sum trQ chQ) dlQ) dlQ
  let s3 : Ty S_sm := .sum (.sum trQ chQ) dlQ
  let s4 : Ty S_sm := .sum trQ chQ
  have hb_tr := simTransmitC'DFPaper_cost_le' (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) qep ((.v5) : Expr OO_sm (trQ :: s4 :: s3 :: s2 :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) _) .v0
  have hb_ch := simChallC'DFPaper_cost_le' (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) qep ((.v5) : Expr OO_sm (chQ :: s4 :: s3 :: s2 :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) _) .v0
  have hb_dl := simDeliverCDF_cost_le' (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) K ((.v4) : Expr OO_sm (dlQ :: s3 :: s2 :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) _) .v0
  have hb_ij := simInjectCDF_cost_le' (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) K ((.v3) : Expr OO_sm (dlQ :: s2 :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) _) .v0
  have hb_cr := simCorrCDFPaper_cost_le' (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) K ((.v2) : Expr OO_sm (.bool :: s1 :: [CryptoGames.SM.mirrorTy, SQ_df]) _) .v0
  have hb_df := simDeliverForgeCDF_cost_le' (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) K ((.v1) : Expr OO_sm (dfQ :: [CryptoGames.SM.mirrorTy, SQ_df]) _) .v0
  simp only [v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, v5_cost] at hb_tr hb_ch hb_dl hb_ij hb_cr hb_df
  simp only [CryptoGames.SM.simHandleC'DFPaper, Comp.cost, Expr.cost, v0_cost, v1_cost, Nat.reduceAdd]; omega

private lemma simHandleC'DFPaper_excessUB_le' (K qep : ℕ) :
    compExcessUB smOpC smSampC smQueryC
      (CryptoGames.SM.simHandleC'DFPaper (init := init) (send := send) (receive := receive)
        (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
        (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
        K 3 qep) ≤ 400 * K + 1000000 := by
  rdsl_excess_le [CryptoGames.SM.simHandleC'DFPaper, CryptoGames.SM.simTransmitC'DFPaper,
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
    CryptoGames.SM.boolEq, smOpC, smQueryC]

private theorem challSimDF'PaperProg_parts_le (q qep : ℕ) :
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
    exact compCostW_le_of_parts (a := 200) (b := 500)
      (by rw [CryptoGames.SM.simInitCDF_cost]; decide)
      (by simp [CryptoGames.SM.simInitCDF, CryptoGames.SM.mMk, smSampC]) (by omega)
  have hf : compCostW smOpC smSampC smQueryC P.finish ≤ 20 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    exact compCostW_le_of_parts (a := 10) (b := 0) (by simp only [Comp.cost, v1_cost]; decide)
      (by rdsl_excess_le) (by omega)
  have hh : compCostW smOpC smSampC smQueryC P.handle ≤ 5 * bits qep + 820 * (q + 1) + 1004205 := by
    dsimp only [P, CryptoGames.SM.challSimDF'PaperProg]
    exact compCostW_le_of_parts (simHandleC'DFPaper_cost_le' q qep) (simHandleC'DFPaper_excessUB_le' q qep) (by omega)
  refine ⟨(Nat.add_le_add_right (Nat.add_le_add hi hf) 100000).trans (const_le_fig8AtomicStepBound (by decide)),
    (Nat.add_le_add_right hh 200000).trans ((le_of_eq (by ring)).trans
      (linear_le_fig8AtomicStepBound (k := 5) (a := 820) (b := 1204205) (q := q) (qep := qep) (by decide) (by decide) (by decide)))⟩

end ChallSimDFPaperParts

section DFEnginePaperParts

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

theorem implECDFPaper_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (opC : (OO_cka).Op → ℕ) (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ)
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cka) (π : CryptoGames.SM.Engine.Policy) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (q : Expr OO_cka Γ' (CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E)) :
    compCostW opC sC qC (CryptoGames.SM.Engine.implECDFPaper hk L Δ qep maxSkip cfg π es q) ≤
      compCostW opC sC qC (CryptoGames.SM.Engine.implECDF hk L Δ qep maxSkip cfg π es q) := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := CryptoGames.SM.Engine.esTy vpT hsT
  let smQ := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  let smQDF := CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
  have hca : exprCostW opC (CryptoGames.SM.Engine.cCorrAllowedPaperE L
      (CryptoGames.SM.Engine.esG (.fst (.v0 : Expr OO_cka (.prod esT .bool :: .bool :: .prod esT smQ :: smQ :: .prod esT smQDF :: Γ') _))) (.snd .v0)) ≤
      exprCostW opC (CryptoGames.SM.Engine.cCorrAllowedE L
        (CryptoGames.SM.Engine.esG (.fst (.v0 : Expr OO_cka (.prod esT .bool :: .bool :: .prod esT smQ :: smQ :: .prod esT smQDF :: Γ') _))) (.snd .v0)) := by
    unfold CryptoGames.SM.Engine.cCorrAllowedPaperE CryptoGames.SM.Engine.cCorrAllowedE
    dsimp only [exprCostW]; omega
  have hcr : compCostW opC sC qC (CryptoGames.SM.Engine.corrECPaper hk L π
      (Γ' := .bool :: .prod esT smQ :: smQ :: .prod esT smQDF :: Γ') (.fst .v1) .v0) ≤
      compCostW opC sC qC (CryptoGames.SM.Engine.corrEC hk L π
        (Γ' := .bool :: .prod esT smQ :: smQ :: .prod esT smQDF :: Γ') (.fst .v1) .v0) := by
    unfold CryptoGames.SM.Engine.corrECPaper CryptoGames.SM.Engine.corrEC
    dsimp only [compCostW, exprCostW, CryptoGames.SM.orE]; omega
  unfold CryptoGames.SM.Engine.implECDFPaper CryptoGames.SM.Engine.implECDF
    CryptoGames.SM.Engine.implECPaper CryptoGames.SM.Engine.implEC
  dsimp only [compCostW, exprCostW]; omega

private theorem redCKAAuthDFPaperProg_parts_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) :
    let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redCKAAuthDFPaperProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B 1 qep maxForwardJumps tL t
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.init +
        compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  have h := DFProgBoundsBase.redCKAAuthDFProg_parts_le_of_getD (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
    (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) q qep t tL ht htL
  exact ⟨h.1, (Nat.add_le_add_right (implECDFPaper_costW_le _ _ _ _ _ _ _ _ _ _ .v0 .v1) 200000).trans h.2⟩

private theorem redPRNGAuthDFPaperProg_parts_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) :
    let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redPRNGAuthDFPaperProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B 1 qep maxForwardJumps tL t
    compCostW (ckaOpC B) ckaSampC prngQueryC P.init +
        compCostW (ckaOpC B) ckaSampC prngQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  have h := DFProgBoundsBase.redPRNGAuthDFProg_parts_le_of_getD (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
    (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) q qep t tL ht htL
  exact ⟨h.1, (Nat.add_le_add_right (implECDFPaper_costW_le _ _ _ _ _ _ _ _ _ _ .v0 .v1) 200000).trans h.2⟩

private theorem redFSAuthDFPaperProg_parts_le (q qep j t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) (hj : j < q) :
    let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redFSAuthDFPaperProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B 1 qep maxForwardJumps j tL t
    compCostW (ckaOpC B) ckaSampC fsQueryC P.init +
        compCostW (ckaOpC B) ckaSampC fsQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC fsQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  have h := DFProgBoundsBase.redFSAuthDFProg_parts_le_of_getD (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
    (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) q qep j t tL ht htL hj
  exact ⟨h.1, (Nat.add_le_add_right (implECDFPaper_costW_le _ _ _ _ _ _ _ _ _ _ .v0 .v1) 200000).trans h.2⟩

end DFEnginePaperParts

section ConcretePaperAtomicProgs

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local instance : Inhabited Pt := ⟨0⟩

@[expose] def challSimDF'PaperAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIfaceDF ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  Bundles.compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam
    (CryptoGames.SM.challSimDF'PaperProg q (2 + 1) qep)

@[expose] def redCKAAuthDFPaperAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redCKAAuthDFPaperProg (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redCKAAuthDFCasePaperAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (if 2 ≤ t ∧ tL = some (t - 2) then
      CryptoGames.SM.Construction.redCKAAuthDFShiftedDir2PaperProg
        (q + 1) B0 qep maxForwardJumps (t - 1) t
    else if 3 ≤ t ∧ tL = some (t - 3) then
      CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperProg
        (q + 1) B0 1 qep maxForwardJumps (t - 2) t
    else
      CryptoGames.SM.Construction.redCKAAuthDFPaperProg
        (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redPRNGAuthDFPaperAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redPRNGAuthDFPaperProg (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redPRNGAuthDFCasePaperAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngTargetIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (if 2 ≤ t ∧ tL = some (t - 2) then
      CryptoGames.SM.Construction.redPRNGAuthDFShiftedDir2PaperProg
        (q + 1) B0 qep maxForwardJumps (t - 1) t
    else if 3 ≤ t ∧ tL = some (t - 3) then
      CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperProg
        (q + 1) B0 1 qep maxForwardJumps (t - 2) t
    else
      CryptoGames.SM.Construction.redPRNGAuthDFPaperProg
        (q + 1) B0 1 qep maxForwardJumps tL t)

@[expose] def redFSAuthDFPaperAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (CryptoGames.SM.Construction.redFSAuthDFPaperProg (q + 1) B0 1 qep maxForwardJumps j tL t)

@[expose] def redFSAuthDFCasePaperAtomicProg (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let B0 := (q + 1) * (maxForwardJumps + 1)
  Bundles.compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0
    (if 2 ≤ t ∧ tL = some (t - 2) then
      CryptoGames.SM.Construction.redFSAuthDFShiftedDir2PaperProg
        (q + 1) B0 qep maxForwardJumps j (t - 1) t
    else if 3 ≤ t ∧ tL = some (t - 3) then
      CryptoGames.SM.Construction.redFSAuthDFShiftedPaperProg
        (q + 1) B0 1 qep maxForwardJumps j (t - 2) t
    else
      CryptoGames.SM.Construction.redFSAuthDFPaperProg
        (q + 1) B0 1 qep maxForwardJumps j tL t)

theorem challSimDF'PaperAtomicProg_gRedBounded (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (challSimDF'PaperAtomicProg Dh encPt C ℓ encT idOf lam qep q)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q qep) :=
  compileSmDFAtomic_gRedBounded_df ℓ Pt C Dh encPt encT idOf lam
    (CryptoGames.SM.challSimDF'PaperProg q (2 + 1) qep) q qep q
    (challSimDF'PaperProg_parts_le q qep) (challSimDF'PaperProg_size_le q qep hqep)
    (CryptoGames.SM.challSimDF'PaperProg_totalQueries q (2 + 1) qep q).le

theorem redCKAAuthDFPaperAtomicProg_gRedBounded (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redCKAAuthDFPaperAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redCKAAuthDFPaperAtomicProg]
  exact compileCkaDFAtomic_gRedBounded_df ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
    (redCKAAuthDFPaperProg_parts_le q qep t tL ht htL)
    (redCKAAuthDFPaperProg_size_le q qep t tL ht htL hqep)
    (by rw [CryptoGames.SM.Construction.redCKAAuthDFPaperProg_totalQueries]; omega)

theorem redCKAAuthDFCasePaperAtomicProg_gRedBounded (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redCKAAuthDFCasePaperAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  unfold redCKAAuthDFCasePaperAtomicProg; split_ifs
  · exact redCKAAuthDFShiftedDir2PaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (t - 1) t ht (Nat.sub_le t 1) hqep
  · exact redCKAAuthDFShiftedPaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (t - 2) t ht (Nat.sub_le t 2) hqep
  · exact redCKAAuthDFPaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q t tL ht htL hqep

theorem redPRNGAuthDFPaperAtomicProg_gRedBounded (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFPaperAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redPRNGAuthDFPaperAtomicProg]
  exact compilePrngDFAtomic_gRedBounded_df ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 + 2 * q)
    (redPRNGAuthDFPaperProg_parts_le q qep t tL ht htL)
    (redPRNGAuthDFPaperProg_size_le q qep t tL ht htL hqep)
    (by rw [CryptoGames.SM.Construction.redPRNGAuthDFPaperProg_totalQueries]; omega)

theorem redPRNGAuthDFCasePaperAtomicProg_gRedBounded (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redPRNGAuthDFCasePaperAtomicProg Dh encPt C ℓ encT idOf lam qep q tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  unfold redPRNGAuthDFCasePaperAtomicProg; split_ifs
  · exact redPRNGAuthDFShiftedDir2PaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (t - 1) t ht (Nat.sub_le t 1) hqep
  · exact redPRNGAuthDFShiftedPaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (t - 2) t ht (Nat.sub_le t 2) hqep
  · exact redPRNGAuthDFPaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q t tL ht htL hqep

theorem redFSAuthDFPaperAtomicProg_gRedBounded (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q j : ℕ)
    (t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) (hj : j < q)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redFSAuthDFPaperAtomicProg Dh encPt C ℓ encT idOf lam qep q j tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  dsimp only [redFSAuthDFPaperAtomicProg]
  exact compileFsDFAtomic_gRedBounded_df ℓ Pt C Dh encPt encT idOf lam _ _ q qep (2 * q)
    (redFSAuthDFPaperProg_parts_le q qep j t tL ht htL hj)
    (redFSAuthDFPaperProg_size_le q qep j t tL ht htL hj hqep)
    (by rw [CryptoGames.SM.Construction.redFSAuthDFPaperProg_totalQueries]; omega)

theorem redFSAuthDFCasePaperAtomicProg_gRedBounded (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q j : ℕ)
    (t : ℕ) (tL : Option ℕ) (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) (hj : j < q)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (redFSAuthDFCasePaperAtomicProg Dh encPt C ℓ encT idOf lam qep q j tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFCasePaperAtomicProg; split_ifs
  · exact redFSAuthDFShiftedDir2PaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q j (t - 1) t ht (Nat.sub_le t 1) hj hqep
  · exact redFSAuthDFShiftedPaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q j (t - 2) t ht (Nat.sub_le t 2) hj hqep
  · exact redFSAuthDFPaperAtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q j t tL ht htL hj hqep

end ConcretePaperAtomicProgs

end Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
