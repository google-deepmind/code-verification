/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
public import Computational.Specifications.Pqxdh.Bound
import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline
import Computational.Proofs.SignalPqxdh.PqxdhIoFacts
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistBounds

/-!
# Primitive-Query Bounds for the Hoisted `gdh` KeyInd Program (E8 lane A1)

For `fgKeyInd1KeyGapDhKindAtomicProgH` (route B (i)):

* `fgKeyInd1KeyGapDhKindAtomicProgH_q_prim`: syntactic `primQueryBudget` total.
* `fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget`: the structural cap
  `IsQueryBoundP (H.eval …) isPrimQuery (gdhPrimQueryBudget S b)` for a `b`-bounded adversary,
  via `CostedReduction.queryBound_eval₂` with heavy class `isSessionQ` (non-session steps cost
  at most 32 primitive queries; see `gdh1KeyKindHandleNSCH`).

Per-arm lemmas are private copies of those in `KeyInd1KeyKindGapDhBounds`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH

public section

open Computational.Proofs.SignalPqxdh.PqxdhIoFacts (ioHonest_keyInd_sigAndDdh)

set_option autoImplicit false

open OracleSpec
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqSigAndDdhIface pqKeyIndCodec
  B PB drKeyT bits bits_mono bits_mul bits_le_succ reductionSizeBudget
  pqAtomicSamplers_sizeHonest)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery
  activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded keyIndQueryKind keyIndKindCounts
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV anyMV
  isSomeE eCaseOpt eAny eFind eMap litB rNone
  keyIndRespTy initQTy accQTy keyIndStateTy simTy paramsTy params2Ty gdhStateTy gdhState2Ty
  emptySimE emptyStE smMk smUpd stMk stUpd smBase paMk pa2Mk
  paU paV paUp paOpkMode
  wrapBase2 wrapSim2 corruptB testB revealB registerGdhB revealSpkB
  finishAcceptGdhC chooseArm2C bernoulliRatioGdhC
  sBool sIndex sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qPow8 qIsCanonical qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps
  fgPosTy fgPatchEntryTy drKeyTy bits_0 bits_1 bits_2 bits_3 bits_eq_log2_succ)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_costUB bindV_costUB sIndex_costUB sBool_costUB v_costUB gPrim_costUB
  bindV_queries letV_queries caseOptV_queries findMV_queries foldMV_queries
  letV_queriesUB bindV_queriesUB caseOptV_queriesUB caseSumV_queriesUB findMV_queriesUB
  wDdhGdh wPrimGdh wsZero
  gPrim_queries_wDdhGdh gPrim_queries_wPrimGdh gPrim_queriesUB_wPrimGdh
  mkSecretPosC_chal computePosC_chal computeOptPosInitC_chal
  entryMatchesC_chal chooseInitRandC_chal
  koskBundleOkPowsC_primUB koskSenderOkPowsC_primUB
  isGameSpkC_primUB isGameOpkC_primUB partnerC_primUB
  resolveSigPkC_primUB lookupSpkSkC_primUB honestPeerC_primUB checkProvC_primUB
  findHonestC_primUB chooseInitRandC_primUB chooseRespRandC_primUB
  computePosC_primUB computeOptPosInitC_primUB mkSecretPosC_primUB mkPairPosC_primUB
  ddhEqC_primUB ddhEqOptC_primUB entryMatchesC_primUB
  sIndex_queriesUB sBool_queriesUB sBytes32_queriesUB sRandom64_queriesUB sDrKey96_queriesUB
  qX25519_queriesUB qX25519Base_queriesUB qIsCanonical_queriesUB qPow8_queriesUB
  qSigPkGen_queriesUB qSigSign_queriesUB qSigVerify_queriesUB
  qKemKeyGen_queriesUB qKemEncaps_queriesUB qKemDecaps_queriesUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_cost
  liftGdhComp_queries_sig liftGdhComp_queries_ddh liftGdhComp_queries_prim
  sigChalQ_dsl)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget fgActiveTotalIndexCount optNatMatchesE gdh1KeyActiveStateTy
  initPrin1KeyActiveGdhB genSpk1KeyActiveGdhB genSpkGdhActiveB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift mapExpr mapComp tlSigDdhKeyInd embedTy embedCtx
  compRename exprRename exprRename_cost compRename_cost
  mapComp_cost_eleven_mul_le mapComp_cost_two_mul_le
  mapComp_queries_le samplerZeroQueryWeight_eq
  tlSigDdhKeyInd_sigW tlSigDdhKeyInd_ddhW tlSigDdhKeyInd_primW
  compLitSize exprLitSize pqOpLitSize mapComp_size_le tlSigDdhKeyInd_sizeLe
  bits_le_bits_stepCostBudget
  gredBlockBounded_atomic_of_totalCost_le
  one_le_pqSigAndDdhIface_qCost one_le_pqAtomicSamplers_sCost)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  fgKeyInd1KeyGapDhKindAtomicProg gdh1KeyKindInitC gdh1KeyKindHandleC gdh1KeyKindFinishC
  gdh1KeyKindBaseInit initParams1KeyKindC gdhKindRoArm
  gdhKindInitPrinLeg gdhKindGenSpkLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg
  gdhKindInitiateSessLeg gdhKindAcceptOpkSessLeg gdhKindAcceptNoOpkSessLeg
  liftSigDdhNoFgArm liftSigDdhSessArm gdh1KeyActiveKindStateTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndSentinel dispatchKeyIndQ atomicRNoneE runAt2 runAt3 runAt4)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_ro_costAt_le dispatchKeyIndQ_online_costAt_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget gdhLift1Key liftGdhAtomic seqFgEntryTy fgSessCtrTy
  fgSessScanPackC fgPatchShadowC sessScanMinPredC
  roParsedPrePos160C roParsedPrePos192C roRawFallbackShadowAtomicC
  roParsedPostPosShadowAtomicC roParsedShadowAtomicC sampleDrKey96LiftC
  initiateGdhActiveShadowInnerB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB
  gdhFinishK extractMode0KC emptyFgShadowE runAt1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  roParsedShadowAtomicC_cost_le gdhFinishK_atomic_cost_le
  genSpkGdhActiveKB_atomic_cost_le initiateGdhActiveShadowInnerB_atomic_cost_le
  acceptOpkGdh2ShadowB_atomic_cost_le acceptNoOpkGdhShadowB_atomic_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_cost_le avlInsertAtPathC_cost_le
  avlSearchB192C_queries avlInsertAtPathC_queries
  avlSearchB192C_size_le avlInsertAtPathC_size_le)
open Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms (
  gdhOnlineArmBudget gdhKindRoArm_cost_le gdh1KeyKindHandleC_cost_le
  gdh1KeyKindHandleC_costAt_online_le gdh1KeyKindHandleC_costAt_ro_le
  fgKeyInd1KeyGapDhKindAtomicProg_size_le_aux)
open _root_.SignalPqxdh (isPrimQuery PrimBaseSpec sigAndDdhSpec BoundedAdv KeyIndAdversary)
open _root_.SignalPqxdh.Security (gdhPrimQueryBudget)
open _root_.ReductionDsl (isGameQuery onGame)
open OracleComp
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (koskSenderOkPowsHC finishAcceptGdhHC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  wPrimBase wsZeroBase
  koskBundleOkPowsHC_primUB resolveSigPkHC_primUB lookupSpkSkHC_primUB honestPeerHC_primUB
  checkProvHC_primUB findHonestHC_primUB chooseInitRandHC_primUB chooseRespRandHC_primUB
  bundleP8C_primUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  isSessionQ keyIndAdv_gameBound keyIndAdv_sessionBound_on split_prim_eq_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindHandleCH gdh1KeyKindFinishCH
  genSpkGdhActiveBH genSpk1KeyActiveGdhBH gdhKindGenSpkLegH
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdhActiveShadowInnerBH acceptOpkGdhCoreShadowBH acceptOpkGdh2ShadowBH
  acceptNoOpkGdhShadowBH gdhFinishKH extractMode0KCH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH (
  compRename_queries' dispatchKeyIndQ_queries_le' dispatchKeyIndQ_eval_NS
  pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE)
open Computational.Proofs.SignalPqxdh.AtomicLift (finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)


private abbrev lcSigW := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wSig1Key
private abbrev lcDdhW := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wDdh1Key
private abbrev lcPrimW := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wPrim1Key
private abbrev lcZeroWS := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key

private theorem liftSigDdhNoFgArm_queries_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy))
    (w : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag → Nat)
    (w' : pqSigAndDdhIface.Tag → Nat)
    (hw : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries w' (fun _ => 0) ≤ w g) :
    (liftSigDdhNoFgArm S payE arm).queries w' samplerZeroQueryWeight ≤
      arm.queries w lcZeroWS := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero,
    samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS w' hw arm

private theorem liftSigDdhSessArm_queries_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy fgSessCtrTy)))
    (w : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag → Nat)
    (w' : pqSigAndDdhIface.Tag → Nat)
    (hw : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries w' (fun _ => 0) ≤ w g) :
    (liftSigDdhSessArm S payE arm).queries w' samplerZeroQueryWeight ≤
      arm.queries w lcZeroWS := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero,
    samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS w' hw arm

section QueryBounds
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

private theorem act_bernoulliRatioGdhC_queries_zero {Δ : List PT}
    (w : _root_.SignalPqxdh.LegacyCosted.pqGapDhIface.Tag → ℕ) (A B : Nat) :
    (bernoulliRatioGdhC (Δ := Δ) A B).queries w wsZero = 0 := by
  unfold bernoulliRatioGdhC
  split_ifs <;> simp [bindV, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, sIndex, wsZero, Comp.queries]

private theorem act_chooseArm2C_queries_zero {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT}
    (w : _root_.SignalPqxdh.LegacyCosted.pqGapDhIface.Tag → ℕ) (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Δ' τ)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).queries w wsZero = 0)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).queries w wsZero = 0) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).queries w wsZero = 0 := by
  unfold chooseArm2C
  split_ifs
  · exact hc2
  · exact hc1
  · simp [bindV, act_bernoulliRatioGdhC_queries_zero, hc1, hc2, Comp.queries]

private theorem initParams1KeyKindC_queries_zero (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (w : _root_.SignalPqxdh.LegacyCosted.pqGapDhIface.Tag → ℕ) :
    (initParams1KeyKindC S b (Δ := Δ) uv).queries w wsZero = 0 := by
  unfold initParams1KeyKindC; dsimp only
  by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [h0, ↓reduceIte]; rfl
  · simp only [h0, ↓reduceIte]
    refine act_chooseArm2C_queries_zero w _ _ _ _
      (fun {Δ'} [_] => act_chooseArm2C_queries_zero w _ _ _ _
        (fun {Δ''} [_] => by
          by_cases hA : activeIdCount S b.q_on * activeSpkCount S b.q_on = 0 <;>
            simp [hA, bindV, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, sIndex, wsZero, Comp.queries])
        (fun {Δ''} [_] => by
          by_cases hC : activeSendCount S b.q_on * activeSpkCount S b.q_on = 0 <;>
            simp [hC, bindV, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, sIndex, wsZero, Comp.queries]))
      (fun {Δ'} [_] => act_chooseArm2C_queries_zero w _ _ _ _
        (fun {Δ''} [_] => by
          by_cases hB : activeSendCount S b.q_on * activeIdCount S b.q_on = 0 <;>
            simp [hB, bindV, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, sIndex, wsZero, Comp.queries])
        (fun {Δ''} [_] => by
          by_cases hD : activeSendOpkCount S b.q_on * activeOpkCount S b.q_on = 0 <;>
            simp [hD, bindV, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, sIndex, wsZero, Comp.queries]))

@[local simp] private theorem gPrim_sBool_queries_wsZero {Δ : List PT}
    (w : _root_.SignalPqxdh.LegacyCosted.pqGapDhIface.Tag → ℕ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim (Γ := Δ) sBool).queries w wsZero = 0 := rfl

@[local simp] private theorem liftGdhComp_primUB :
    ∀ {Γ : List PT} {t : PT} (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t),
      (liftGdhComp c).queriesUB lcPrimW lcZeroWS = c.queriesUB wPrimGdh wsZero := by
  intro Γ t c; induction c with
  | query q _ => rcases q with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, Comp.queriesUB]

@[local simp] private theorem sigChalQ_dsl_primUB (m : ℕ+) {Γ : List PT}
    (msg : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) :
    (sigChalQ_dsl m msg).queriesUB lcPrimW lcZeroWS = 0 := rfl

@[local simp] private theorem loc_wrapBase2_primUB {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ
      (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).queriesUB wPrimGdh wsZero =
      c.queriesUB _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.wPrimBase
        _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.wsZeroBase := by
  simp [wrapBase2, bindV_queriesUB, gPrim_queriesUB_wPrimGdh, Comp.queriesUB]

@[local simp] private theorem loc_wrapSim2_primUB {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).queriesUB wPrimGdh wsZero = c.queriesUB wPrimGdh wsZero := by
  simp [wrapSim2, bindV_queriesUB, Comp.queriesUB]

@[local simp] private theorem fgPatchShadowC_primUB (kFg : Nat)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).queriesUB wPrimGdh wsZero = 0 := by
  simp [fgPatchShadowC, letV_queriesUB, bindV_queriesUB, findMV_queriesUB, caseOptV_queriesUB,
    entryMatchesC_primUB, gPrim_queriesUB_wPrimGdh, sDrKey96_queriesUB, Comp.queriesUB]

private theorem liftGdhAtomic_primUB_le {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    (liftGdhAtomic gdhLift1Key c).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      c.queriesUB wPrimGdh wsZero := by
  unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
  refine (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS
    chalIfacePrimQueryWeight tlSigDdhKeyInd_primW (liftGdhComp c)).trans ?_
  exact (liftGdhComp_queries_prim c).le.trans (Comp.queries_le_queriesUB wPrimGdh wsZero c)

private theorem gdhKindRoArm_primQueries_le (S : Setup) (f : KeyIndKFuels) :
    (gdhKindRoArm S f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  have hPre160 : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 3 :=
    (liftGdhAtomic_primUB_le _).trans (by
      simp [roParsedPrePos160C, letV_queriesUB, bindV_queriesUB, mkSecretPosC_primUB,
        Comp.queriesUB])
  have hPre192 : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 :=
    (liftGdhAtomic_primUB_le _).trans (by
      simp [roParsedPrePos192C, letV_queriesUB, bindV_queriesUB, mkSecretPosC_primUB,
        Comp.queriesUB])
  have hScan : (liftGdhAtomic gdhLift1Key (fgSessScanPackC f.kOn)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 0 :=
    (liftGdhAtomic_primUB_le _).trans (by
      simp [fgSessScanPackC,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessScanC,
        sessScanMinPredC, letV_queriesUB, findMV_queriesUB, entryMatchesC_primUB, Comp.queriesUB])
  have hDr : (liftGdhAtomic gdhLift1Key
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim (sDrKey96 (Γ := [])))).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := rfl
  unfold gdhKindRoArm roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
    sampleDrKey96LiftC
  simp only [runAt1, runAt2, runAt3, runAt4, Comp.queries, compRename_queries',
    avlSearchB192C_queries, avlInsertAtPathC_queries, hDr]
  omega

private theorem liftSigDdhNoFgArm_primUB_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      arm.queriesUB lcPrimW lcZeroWS :=
  (liftSigDdhNoFgArm_queries_le S payE arm lcPrimW chalIfacePrimQueryWeight tlSigDdhKeyInd_primW).trans
    (Comp.queries_le_queriesUB lcPrimW lcZeroWS arm)

private theorem liftSigDdhSessArm_primUB_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      arm.queriesUB lcPrimW lcZeroWS :=
  (liftSigDdhSessArm_queries_le S payE arm lcPrimW chalIfacePrimQueryWeight tlSigDdhKeyInd_primW).trans
    (Comp.queries_le_queriesUB lcPrimW lcZeroWS arm)

@[local simp] private theorem koskSenderOkPowsHC_primUB' (S : Setup) (K : Nat)
    {Γ Γ₁ Δ : List PT} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (ikP8 : Var Γ₁ (_root_.SignalPqxdh.LegacyCosted.B 32)) :
    (koskSenderOkPowsHC S K st pows ikP8).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp [koskSenderOkPowsHC, letV_queriesUB, bindV_queriesUB, findHonestHC_primUB, Comp.queriesUB]

/-! ## Non-session arms (shared with `gdh1KeyKindHandleC`) -/

set_option linter.unusedSimpArgs false in
private theorem gdhNoFgArms_le32 (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg f.kOn)).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB f.kOn bSt u))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH f.kOn)).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
      (gdhKindGenOpkLeg f.kOn)).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB f.kOn bSt sid))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (gdhKindRoArm S f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB f.kOn bSt sid))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S .v0
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB f.kOn bSt x))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
    simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, letV_queriesUB, bindV_queriesUB,
      liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh, sBytes32_queriesUB, qX25519Base_queriesUB,
      Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, corruptB, loc_wrapBase2_primUB, letV_queriesUB,
      bindV_queriesUB, caseOptV_queriesUB, liftGdhComp_primUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
    simp only [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH, genSpkGdhActiveBH,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
      liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh, sigChalQ_dsl_primUB,
      sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB, qSigSign_queriesUB,
      qKemKeyGen_queriesUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
    simp only [gdhKindGenOpkLeg, genOpkActiveGdhB, letV_queriesUB, bindV_queriesUB,
      liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh, sBytes32_queriesUB, qX25519Base_queriesUB,
      Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, testB, loc_wrapBase2_primUB, letV_queriesUB,
      bindV_queriesUB, caseOptV_queriesUB, liftGdhComp_primUB, Comp.queriesUB]; omega
  · exact (gdhKindRoArm_primQueries_le S f).trans (by omega)
  · refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, revealB, loc_wrapBase2_primUB, letV_queriesUB,
      bindV_queriesUB, caseOptV_queriesUB, liftGdhComp_primUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, registerGdhB, loc_wrapSim2_primUB, letV_queriesUB,
      bindV_queriesUB, liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh,
      qX25519Base_queriesUB, qPow8_queriesUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, revealSpkB, loc_wrapBase2_primUB, letV_queriesUB,
      bindV_queriesUB, caseOptV_queriesUB, liftGdhComp_primUB, Comp.queriesUB]; omega

/-! ## Hoisted session arms -/

set_option linter.unusedSimpArgs false in
private theorem gdhSessArmsH_primUB (S : Setup) (f : KeyIndKFuels) :
    (gdhKindInitiateSessLegH S f true).queriesUB lcPrimW lcZeroWS ≤
        100 + 30 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (gdhKindInitiateSessLegH S f false).queriesUB lcPrimW lcZeroWS ≤
        100 + 30 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (gdhKindAcceptOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤
        100 + 30 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (gdhKindAcceptNoOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤
        100 + 30 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhComp_primUB,
      gPrim_queriesUB_wPrimGdh,
      honestPeerHC_primUB, koskBundleOkPowsHC_primUB, resolveSigPkHC_primUB,
      lookupSpkSkHC_primUB, checkProvHC_primUB, findHonestHC_primUB, chooseInitRandHC_primUB,
      bundleP8C_primUB, computePosC_primUB, computeOptPosInitC_primUB, fgPatchShadowC_primUB,
      sBytes32_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB,
      qSigVerify_queriesUB, qKemEncaps_queriesUB, Comp.queriesUB]; omega
  · simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhComp_primUB,
      gPrim_queriesUB_wPrimGdh,
      honestPeerHC_primUB, koskBundleOkPowsHC_primUB, resolveSigPkHC_primUB,
      lookupSpkSkHC_primUB, checkProvHC_primUB, findHonestHC_primUB, chooseInitRandHC_primUB,
      bundleP8C_primUB, computePosC_primUB, computeOptPosInitC_primUB, fgPatchShadowC_primUB,
      sBytes32_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB,
      qSigVerify_queriesUB, qKemEncaps_queriesUB, Comp.queriesUB]; omega
  · simp only [gdhKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH,
      finishAcceptGdhHC, letV_queriesUB, bindV_queriesUB,
      caseOptV_queriesUB, liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh,
      koskSenderOkPowsHC_primUB', findHonestHC_primUB, chooseRespRandHC_primUB,
      computePosC_primUB, mkSecretPosC_primUB, fgPatchShadowC_primUB,
      qX25519_queriesUB, qIsCanonical_queriesUB, qKemDecaps_queriesUB, qPow8_queriesUB,
      Comp.queriesUB]; omega
  · simp only [gdhKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, finishAcceptGdhHC,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhComp_primUB,
      gPrim_queriesUB_wPrimGdh,
      koskSenderOkPowsHC_primUB', findHonestHC_primUB, chooseRespRandHC_primUB,
      computePosC_primUB, fgPatchShadowC_primUB,
      qX25519_queriesUB, qIsCanonical_queriesUB, qKemDecaps_queriesUB, qPow8_queriesUB,
      Comp.queriesUB]; omega

/-! ## Handler, init and finish bounds -/

/-- Per-step primitive-query bound for the hoisted `gdh` handler. -/
theorem gdh1KeyKindHandleCH_primQueries_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindHandleCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      160 + 76 * S.N_dh + 16 * S.N_sess_tot := by
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot :=
    Nat.min_le_right _ _
  obtain ⟨h1, h2, h3, h4, h9, h10, h12, h13, h14⟩ := gdhNoFgArms_le32 S b
  obtain ⟨h5, h6, h7, h8⟩ := gdhSessArmsH_primUB S (keyIndKFuelsOfBudget S b)
  unfold gdh1KeyKindHandleCH
  dsimp only
  apply dispatchKeyIndQ_queries_le'
  · omega
  · omega
  · omega
  · omega
  · exact (liftSigDdhSessArm_primUB_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_primUB_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_primUB_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_primUB_le S _ _).trans (by omega)
  · omega
  · omega
  · simp only [Comp.queries]; omega
  · omega
  · omega
  · omega

/-- `gdh1KeyKindHandleCH` with the four session arms replaced by the no-op arm. -/
@[expose] def gdh1KeyKindHandleNSCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqSigAndDdhIface [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) gdh1KeyActiveKindStateTy) :=
  let f := keyIndKFuelsOfBudget S b
  dispatchKeyIndQ S .v1
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg f.kOn))
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB f.kOn bSt u)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH f.kOn))
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg f.kOn))
    (.ret (.pair atomicRNoneE .v1))
    (.ret (.pair atomicRNoneE .v1))
    (.ret (.pair atomicRNoneE .v1))
    (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB f.kOn bSt sid)))
    (gdhKindRoArm S f)
    (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB f.kOn bSt sid)))
    (liftSigDdhNoFgArm S .v0
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB f.kOn bSt x)))

theorem gdh1KeyKindHandleNSCH_primQueries_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindHandleNSCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  obtain ⟨h1, h2, h3, h4, h9, h10, h12, h13, h14⟩ := gdhNoFgArms_le32 S b
  unfold gdh1KeyKindHandleNSCH
  dsimp only
  apply dispatchKeyIndQ_queries_le'
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · simp only [Comp.queries]; omega
  · simp only [Comp.queries]; omega
  · simp only [Comp.queries]; omega
  · simp only [Comp.queries]; omega
  · exact h9
  · exact h10
  · simp only [Comp.queries]; omega
  · exact h12
  · exact h13
  · exact h14

theorem gdh1KeyKindHandleCH_eval_NS (S : Setup) (b : QueryBudget)
    (s : gdh1KeyActiveKindStateTy.denote)
    (t : KeyIndQuery S) (ht : isSessionQ t = false) :
    (gdh1KeyKindHandleCH S b).eval (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      (gdh1KeyKindHandleNSCH S b).eval (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) :=
  dispatchKeyIndQ_eval_NS S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t rfl ht

set_option linter.unusedSimpArgs false in
theorem fgKeyInd1KeyGapDhKindAtomicProgH_init_primQueries (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.le_zero.mp ?_
  unfold gdh1KeyKindInitC
  simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
  refine (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS
    chalIfacePrimQueryWeight tlSigDdhKeyInd_primW (gdh1KeyKindBaseInit S b)).trans ?_
  simp [gdh1KeyKindBaseInit, letV_queries, bindV_queries,
    liftGdhComp_queries_prim, initParams1KeyKindC_queries_zero, Comp.queries]

set_option linter.unusedSimpArgs false in
theorem fgKeyInd1KeyGapDhKindAtomicProgH_finish_primQueries (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindFinishCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      3 * S.N_dh + S.N_sess_tot := by
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot :=
    Nat.min_le_right _ _
  unfold gdh1KeyKindFinishCH runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add]
  refine (liftGdhAtomic_primUB_le (gdhFinishKH S (keyIndKFuelsOfBudget S b))).trans ?_
  simp only [gdhFinishKH, extractMode0KCH,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.logFindC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkPowsC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMapStepC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandHC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.respDh1CandC,
    letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, findMV_queriesUB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.mapMV_queriesUB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.foldMV_queriesUB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.ddhQ_queriesUB_wPrimGdh,
    gPrim_queriesUB_wPrimGdh, qPow8_queriesUB, qX25519_queriesUB, Comp.queriesUB]
  linarith

/-- Syntactic `primQueryBudget` total for the hoisted `gdh` program. -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_q_prim (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).totalQueries
      chalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  have hH := gdh1KeyKindHandleCH_primQueries_le S b
  have hI := fgKeyInd1KeyGapDhKindAtomicProgH_init_primQueries S b
  have hF := fgKeyInd1KeyGapDhKindAtomicProgH_finish_primQueries S b
  have hMul := Nat.mul_le_mul_left b.q_total hH
  have hTot : (fgKeyInd1KeyGapDhKindAtomicProgH S b).totalQueries
      chalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      b.q_total * (160 + 76 * S.N_dh + 16 * S.N_sess_tot) + (3 * S.N_dh + S.N_sess_tot) := by
    dsimp only [CostedReduction.totalQueries, fgKeyInd1KeyGapDhKindAtomicProgH]; omega
  unfold primQueryBudget; nlinarith

end QueryBounds

private theorem split_arith_kind (q k X F : ℕ) (hk : k ≤ q) (hX : 2 ≤ X) (hF : F ≤ 16 * X) :
    0 + (q * 32 + k * (16 * X - 32)) + F ≤ 32 * (q - k) + 16 * (k + 1) * X := by
  obtain ⟨r, rfl⟩ : ∃ r, q = k + r := ⟨q - k, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 16 * X = 32 + d := ⟨16 * X - 32, by omega⟩
  have h1 : 16 * X - 32 = d := by omega
  have h2 : k + r - k = r := by omega
  have h3 : 16 * (k + 1) * X = (k + 1) * (32 + d) := by rw [← hd]; ring
  rw [h1, h2, h3]
  nlinarith

theorem fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_split (S : Setup) (b : QueryBudget)
    (q m : Nat)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessionQ t = true)) m)
    (UV : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes) :
    ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval A UV).IsQueryBoundP
      (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  refine (CostedReduction.queryBound_eval₂ (fgKeyInd1KeyGapDhKindAtomicProgH S b)
    (fun q => isPrimQuery q = true) chalIfacePrimQueryWeight samplerZeroQueryWeight
    pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound
    (fun t => isSessionQ t = true) (kL := 32)
    (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqSigAndDdhIface_primW_hw
      pqSigAndDdhIface_fwdU_primBound _ _).mono
        ((gdh1KeyKindHandleCH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
      rw [gdh1KeyKindHandleCH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqSigAndDdhIface_primW_hw
        pqSigAndDdhIface_fwdU_primBound _ _).mono (gdh1KeyKindHandleNSCH_primQueries_le S b))
    A q m hA hAH UV).mono ?_
  dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
  rw [fgKeyInd1KeyGapDhKindAtomicProgH_init_primQueries]
  exact split_arith_kind q (min q m) _ _ (min_le_left _ _) (by omega)
    ((fgKeyInd1KeyGapDhKindAtomicProgH_finish_primQueries S b).trans (by omega))

/-- Structural primitive cap of the hoisted `gdh` program at `gdhPrimQueryBudget`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget (S : Setup)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (UV : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes) :
    ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) UV).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_split S b b.q_total (min b.q_on S.N_sess_tot)
    (fun _ => A.1.run) (keyIndAdv_gameBound S b A) (fun _ => keyIndAdv_sessionBound_on S b A)
    UV).mono
    (le_of_eq (split_prim_eq_gdhPrimQueryBudget S b))

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
