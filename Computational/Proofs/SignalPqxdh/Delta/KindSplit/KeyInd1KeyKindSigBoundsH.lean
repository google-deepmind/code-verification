/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.SignalPqxdh.AtomicLift
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.KindedDispatch
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import

/-!
# Step-Cost Bound for the Hoisted `sigKeyInd1KeyKindAtomicProgH` (E8 lane A1)

`sigKeyInd1KeyKindAtomicProgH S b` meets the same `stepCostBudget S b` as the unhoisted
`sigKeyInd1KeyKindAtomicProg`. Only the four session arms differ; their hoisted legs satisfy the
unhoisted per-arm bounds (`KeyIndGapDhKHCost`), so the per-arm budget `sigOnlineArmBudget` and the
final arithmetic are reused verbatim.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH

public section

set_option autoImplicit false

open OracleSpec
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqSigAndDdhIface pqKeyIndCodec
  B PB drKeyT bits bits_mono bits_mul bits_le_succ reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery activeIdCount)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded keyIndQueryKind keyIndKindCounts
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV anyMV
  isSomeE eCaseOpt eAny eFind eMap litB rNone
  keyIndRespTy initQTy accQTy s1Prim s1Forgery s1Fg s1Pk s1Upd s1Mk s1Base s1Target s1Budget
  emptySimE emptyStE smMk smUpd stMk stUpd
  sig1KeyStTy sig1KeyTargetGenSpkB liftGdhToSigDdh keyIndStateTy simTy params2Ty gdhState2Ty
  smBase pa2Mk wrapBase2 wrapSim2 genSpkGdh2B genOpkGdh2B
  corruptB testB revealB registerGdhB revealSpkB
  initiateGdh2B acceptOpkGdh2B acceptNoOpkGdhB finishAcceptGdhC
  preKeyBundleTy sBool sIndex sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qPow8 qIsCanonical qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps qHkdfDerive96
  fgPosTy fgPatchEntryTy drKeyTy bits_0 bits_1 bits_eq_log2_succ
  s1Prim_costUB s1Prim_primUB qSigDdhSign_primUB liftGdhToSigDdh_primUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bindV_costUB sIndex_costUB sBool_costUB v_costUB
  bindV_costUB sIndex_costUB sBool_costUB v_costUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_queries_sig liftGdhComp_queries_ddh liftGdhComp_queries_prim)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget optNatMatchesE sig1KeyActiveStTy S1ARS saTP saInner
  extract1KeyActiveC sig1KeyActiveInitPrinB)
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
  sigKeyInd1KeyKindAtomicProg sig1KeyKindInitC sig1KeyKindHandleC sig1KeyKindFinishC
  sig1KeyKindBaseInit sig1KeyKindBaseFinish sigKindRoArm
  sigKindInitPrinLeg sigKindGenSpkLeg sigWrapGdh2NoFgLeg
  sigKindInitiateSessLeg sigKindAcceptOpkSessLeg sigKindAcceptNoOpkSessLeg
  liftSigDdhNoFgArm liftSigDdhSessArm
  sigHasForgeryAtomicE sigGetFgAtomicE sigSetFgAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndSentinel dispatchKeyIndQ atomicRNoneE runAt2 runAt3 runAt4)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_ro_costAt_le dispatchKeyIndQ_online_costAt_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget gdhLift1Key liftGdhAtomic seqFgEntryTy
  fgSessScanPackC fgPatchShadowC sessScanMinPredC
  roParsedPrePos160C roParsedPrePos192C roRawFallbackShadowAtomicC
  roParsedPostPosShadowAtomicC roParsedShadowAtomicC sampleDrKey96LiftC
  initiateGdh2ShadowB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB emptyFgShadowE runAt1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_cost_le avlInsertAtPathC_cost_le
  avlSearchB192C_queries avlInsertAtPathC_queries
  avlSearchB192C_size_le avlInsertAtPathC_size_le)

section CostH

open _root_.ReductionDsl (atomicPureOps AtomicPureOp)
open Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  widenEC widenEC_costUB qSigDdhSign_costUB encEC encKEM eqB honestPeerC
  natEq nat2Eq nat3Eq sidEq eLet2
  stPrin stSpks peIkAPk peSecIKAsign peUpd peMk sbSpkPk sbPqspkPk sbUpd sbMk
  buIkB buSpkB buSpkSig buPqspkB buPqspkSig buMk
  rInitPrin rBundle rPk rCorr rDrKey rSpkSk oeMk seMk seUpd reMk reUpd rs freshE
  pa2OpkMode pa2OpkTarget pa2SpkTarget pa2PrinTarget pa2Up pa2V)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_costUB caseOptV_costUB eLet_costUB eCaseOpt_costUB eCaseSum_costUB
  eFind_costUB eAny_costUB eMap_costUB
  litB_costUB lenB_costUB takeKB_costUB eqB_costUB u32OfNat_costUB
  sBytes32_costUB sRandom64_costUB qX25519Base_costUB qPow8_costUB
  qSigPkGen_costUB qSigSign_costUB qSigVerify_costUB qKemKeyGen_costUB
  honestPeerC_costUB encEC_costUB encKEM_costUB
  rNone_costUB rInitPrin_costUB rPk_costUB rCorr_costUB rBundle_costUB rDrKey_costUB rSpkSk_costUB
  smBase_costUB smFgL_costUB smRaw_costUB smLog_costUB smPows_costUB bits_32)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  aop expr_cost_two_mul_le finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_ro_costAt_le dispatchKeyIndQ_online_costAt_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  fgShadowAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  keyInd_gpair_sum_eq roParsedShadowAtomicC_cost_le
  initiateGdh2ShadowB_atomic_cost_le acceptOpkGdh2ShadowB_atomic_cost_le
  acceptNoOpkGdhShadowB_atomic_cost_le)

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost (
  sigOnlineArmBudget sigOnlineArms_all_cost_le sigKindRoArm_cost_le dispatchKeyIndQ_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sig1KeyTargetGenSpkBH genSpkGdh2BH sigKindGenSpkLegH
  extract1KeyActiveHC sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH
  sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost (
  initiateGdh2ShadowBH_atomic_cost_le acceptOpkGdh2ShadowBH_atomic_cost_le
  acceptNoOpkGdhShadowBH_atomic_cost_le)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (honestPeerHC_costUB)

private theorem mapComp_liftGdhToSigDdh_eq {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ τ) :
    mapComp tlSigDdhKeyInd (liftGdhToSigDdh c) = liftGdhAtomic gdhLift1Key c := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, liftGdhAtomic, gdhLift1Key, liftGdhComp, mapComp]

private theorem sigPayExprs_cost_le (S : Setup) {A : Ty pqAtomicSig} (N_s N_o : Nat) :
    (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finPairToNatE S.N_id S.N_recv
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finTripleToNatE S.N_id S.N_recv S.N_opk
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (_root_.ReductionDsl.sidT S :: [A, (pqKeyIndCodec S).Q]) _)).cost ≤ 60 ∧
    (initPayToNatE N_s S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (accPayToNatE N_o S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32)).cost ≤ 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [finPairToNatE, finTripleToNatE, finSidToNatExpr, initPayToNatE, accPayToNatE,
      aop, Expr.cost, Expr.v0, pqAtomicOps, atomicPureOps, AtomicPureOp.cost]; omega)

private theorem expr_cost_le_costUB_loc {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    e.cost ≤ e.costUB := by
  have h := (Comp.ret (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface) e).cost_le_costUB
  simp only [Comp.cost, Comp.costUB] at h; omega

private theorem mapExpr_cost_le_two_costUB_loc {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapExpr e).cost ≤ 2 * e.costUB := by
  have h1 := expr_cost_two_mul_le e
  have h2 := expr_cost_le_costUB_loc e
  omega

private theorem mapComp_sigDdh_cost_le_eleven_costUB {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ) :
    (mapComp tlSigDdhKeyInd c).cost ≤ 11 * c.costUB := by
  have h1 := mapComp_cost_eleven_mul_le tlSigDdhKeyInd c
  have h2 := c.cost_le_costUB
  omega

private theorem letV_sigDdh_cost_le {Γ : List PT} {τ₁ τ₂ : PT}
    (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bk : Nat} (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (letV e k)).cost ≤ 2 * e.costUB + Bk + 2 := by
  have he := mapExpr_cost_le_two_costUB_loc e
  simp only [letV, mapComp, Comp.cost] at hk ⊢; omega

private theorem bindV_sigDdh_cost_le {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bm Bk : Nat} (hm : (mapComp tlSigDdhKeyInd m).cost ≤ Bm)
    (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (bindV m k)).cost ≤ Bm + Bk + 1 := by
  simp only [bindV, mapComp, Comp.cost] at hm hk ⊢; omega

private theorem bindV_sigDdh_ub {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bk : Nat} (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (bindV m k)).cost ≤ 11 * m.costUB + Bk + 1 :=
  bindV_sigDdh_cost_le m k (mapComp_sigDdh_cost_le_eleven_costUB m) hk

private theorem ite_sigDdh_cost_le {Γ : List PT} {τ : PT}
    (b : Expr pqxdhOps Γ .bool)
    (t e : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ)
    {Bt Be : Nat} (ht : (mapComp tlSigDdhKeyInd t).cost ≤ Bt)
    (he : (mapComp tlSigDdhKeyInd e).cost ≤ Be) :
    (mapComp tlSigDdhKeyInd (.ite b t e)).cost ≤ 2 * b.costUB + max Bt Be + 1 := by
  have hb := mapExpr_cost_le_two_costUB_loc b
  simp only [mapComp, Comp.cost] at ht he ⊢; omega

private theorem ret_sigDdh_cost_le {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapComp tlSigDdhKeyInd (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface) (.ret e)).cost ≤
      2 * e.costUB + 1 := by
  have h := mapExpr_cost_le_two_costUB_loc e
  dsimp only [mapComp, Comp.cost]; omega

private theorem caseOptV_sigDdh_cost_le {Γ : List PT} {τ₁ τ₂ : PT}
    (o : Expr pqxdhOps Γ (.opt τ₁))
    (kn : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bn Bs : Nat} (hn : (mapComp tlSigDdhKeyInd kn).cost ≤ Bn)
    (hs : (mapComp tlSigDdhKeyInd (ks .zero)).cost ≤ Bs) :
    (mapComp tlSigDdhKeyInd (caseOptV o kn ks)).cost ≤ 2 * o.costUB + max Bn (Bs + 1) + 2 := by
  have ho := mapExpr_cost_le_two_costUB_loc o
  simp only [caseOptV, mapComp, Comp.cost] at hn hs ⊢; omega

private theorem mapComp_liftGdhToSigDdh_cost_le_three {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ τ) :
    (mapComp tlSigDdhKeyInd (liftGdhToSigDdh c)).cost ≤ 3 * c.costUB := by
  rw [mapComp_liftGdhToSigDdh_eq,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost.liftGdhAtomic_gdhLift1Key_cost_eq]
  have h11 := mapComp_cost_eleven_mul_le Computational.Proofs.SignalPqxdh.AtomicLift.tlGapDhKeyInd c
  have hUB := c.cost_le_costUB
  dsimp only [liftGdhAtomic,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.gdhLift2Key]
  omega

private theorem s1Prim_sigDdh_cost_le {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ τ) :
    (mapComp tlSigDdhKeyInd (s1Prim c)).cost ≤ 3 * c.costUB := by
  have heq : mapComp tlSigDdhKeyInd (s1Prim c) =
      mapComp tlSigDdhKeyInd (liftGdhToSigDdh (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim c)) := by
    unfold s1Prim _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim
    induction c <;>
      (simp_all [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, liftGdhToSigDdh, mapComp]; try rfl)
  rw [heq]
  simpa [_root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.gPrim_costUB] using
    mapComp_liftGdhToSigDdh_cost_le_three (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim c)

private theorem extract1KeyActiveHC_atomic_cost_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) :
    (mapComp tlSigDdhKeyInd (extract1KeyActiveHC S K (Δ := Δ) st bu)).cost ≤
      8100 * K + 45400 := by
  apply Nat.le_trans
  · dsimp only [extract1KeyActiveHC]
    apply letV_sigDdh_cost_le
    apply ite_sigDdh_cost_le
    · apply bindV_sigDdh_cost_le; · exact s1Prim_sigDdh_cost_le _
      apply bindV_sigDdh_cost_le; · exact s1Prim_sigDdh_cost_le _
      apply bindV_sigDdh_cost_le; · exact s1Prim_sigDdh_cost_le _
      exact ret_sigDdh_cost_le _
    · exact ret_sigDdh_cost_le _
  · have hb64 : bits 64 = 7 := by decide
    have hb1568 : bits 1568 = 11 := by decide
    have hmin := Nat.min_le_left K S.N_dh
    simp only [saTP, optNatMatchesE, eLet2, s1Forgery, s1Base, s1Fg, smBase, s1Pk,
      stSpks, sbSpkPk, sbPqspkPk, buIkB, buSpkB, buSpkSig, buPqspkB, buPqspkSig, natEq,
      letV_costUB, bindV_costUB, qPow8_costUB, honestPeerHC_costUB,
      qSigVerify_costUB,
      eLet_costUB, eCaseOpt_costUB, eAny_costUB, eqB_costUB, lenB_costUB, takeKB_costUB,
      encEC_costUB, encKEM_costUB, widenEC_costUB,
      v_costUB, Expr.costUB, PNat.val_ofNat, bits_32, hb64, hb1568]
    omega

set_option linter.unusedSimpArgs false in
private theorem sigSessLegsH_atomic_cost_le (S : Setup) (f : KeyIndKFuels) :
    (∀ hasOpk, (mapComp tlSigDdhKeyInd (sigKindInitiateSessLegH S f hasOpk)).cost ≤
      1336 * f.kFg + 21100 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 102000) ∧
    (mapComp tlSigDdhKeyInd (sigKindAcceptOpkSessLegH S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35600 ∧
    (mapComp tlSigDdhKeyInd (sigKindAcceptNoOpkSessLegH S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35600 := by
  refine ⟨fun hasOpk => ?_, ?_, ?_⟩
  · apply Nat.le_trans
    · dsimp only [sigKindInitiateSessLegH]
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply ite_sigDdh_cost_le; · exact ret_sigDdh_cost_le _
      apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le; · exact extract1KeyActiveHC_atomic_cost_le S f.kOn _ _
      apply ite_sigDdh_cost_le; · exact ret_sigDdh_cost_le _
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · exact (congrArg Comp.cost (mapComp_liftGdhToSigDdh_eq _)).le.trans
          (initiateGdh2ShadowBH_atomic_cost_le gdhLift1Key S f _ _ _ _ hasOpk _)
      · exact ret_sigDdh_cost_le _
    · simp only [saTP, saInner, isSomeE, s1Forgery, s1Pk, s1Fg, s1Upd, s1Mk,
        s1Target, s1Budget, smBase_costUB, pa2Mk, rNone_costUB, eCaseOpt_costUB,
        litB_costUB, v_costUB, Expr.costUB, List.length_nil, PNat.val_ofNat, bits_1]
      omega
  · apply Nat.le_trans
    · dsimp only [sigKindAcceptOpkSessLegH]
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply ite_sigDdh_cost_le; · exact ret_sigDdh_cost_le _
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · exact (congrArg Comp.cost (mapComp_liftGdhToSigDdh_eq _)).le.trans
          (acceptOpkGdh2ShadowBH_atomic_cost_le gdhLift1Key S f _ _ _ _ _)
      · exact ret_sigDdh_cost_le _
    · simp only [saTP, saInner, isSomeE, s1Forgery, s1Pk, s1Fg, s1Upd, s1Mk,
        s1Target, s1Budget, smBase_costUB, pa2Mk, rNone_costUB, eCaseOpt_costUB,
        litB_costUB, v_costUB, Expr.costUB, List.length_nil, PNat.val_ofNat, bits_1]
      omega
  · apply Nat.le_trans
    · dsimp only [sigKindAcceptNoOpkSessLegH]
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply ite_sigDdh_cost_le; · exact ret_sigDdh_cost_le _
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · exact (congrArg Comp.cost (mapComp_liftGdhToSigDdh_eq _)).le.trans
          (acceptNoOpkGdhShadowBH_atomic_cost_le gdhLift1Key S f _ _ _ _)
      · exact ret_sigDdh_cost_le _
    · simp only [saTP, saInner, isSomeE, s1Forgery, s1Fg, s1Upd, s1Mk,
        s1Pk, s1Target, s1Budget, smBase_costUB, rNone_costUB, eCaseOpt_costUB,
        v_costUB, Expr.costUB]
      omega

private theorem liftSigDdhSessArm_cost_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).cost ≤ payE.cost + (mapComp tlSigDdhKeyInd arm).cost + 40 := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

/-- The four hoisted session arms fit `sigOnlineArmBudget`. -/
theorem sigSessArmsH_cost_le (S : Setup) (f : KeyIndKFuels) :
    let B := sigOnlineArmBudget S f
    (liftSigDdhSessArm S (initPayToNatE S.N_send_opk S .v0)
      (sigKindInitiateSessLegH S f true)).cost ≤ B ∧
    (liftSigDdhSessArm S (initPayToNatE S.N_send_no_opk S .v0)
      (sigKindInitiateSessLegH S f false)).cost ≤ B ∧
    (liftSigDdhSessArm S (accPayToNatE S.N_opk S .v0)
      (sigKindAcceptOpkSessLegH S f)).cost ≤ B ∧
    (liftSigDdhSessArm S (accPayToNatE S.N_no_opk S .v0)
      (sigKindAcceptNoOpkSessLegH S f)).cost ≤ B := by
  dsimp only [sigOnlineArmBudget]
  obtain ⟨hSInit, hS7, hS8⟩ := sigSessLegsH_atomic_cost_le S f
  have hS5 := hSInit true
  have hS6 := hSInit false
  obtain ⟨_, _, _, _, hP5b, hP7b, _⟩ :=
    sigPayExprs_cost_le S (A := sig1KeyActiveKindStTy) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, hP6b, hP8b, _⟩ :=
    sigPayExprs_cost_le S (A := sig1KeyActiveKindStTy) S.N_send_no_opk S.N_no_opk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hW := liftSigDdhSessArm_cost_le S (initPayToNatE S.N_send_opk S .v0) (sigKindInitiateSessLegH S f true); omega
  · have hW := liftSigDdhSessArm_cost_le S (initPayToNatE S.N_send_no_opk S .v0) (sigKindInitiateSessLegH S f false); omega
  · have hW := liftSigDdhSessArm_cost_le S (accPayToNatE S.N_opk S .v0) (sigKindAcceptOpkSessLegH S f); omega
  · have hW := liftSigDdhSessArm_cost_le S (accPayToNatE S.N_no_opk S .v0) (sigKindAcceptNoOpkSessLegH S f); omega

private theorem mapComp_liftGdhToSigDdh_cost_le_loc {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ τ) :
    (mapComp tlSigDdhKeyInd (liftGdhToSigDdh c)).cost ≤ 11 * c.costUB := by
  rw [mapComp_liftGdhToSigDdh_eq,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost.liftGdhAtomic_gdhLift1Key_cost_eq]
  have h11 := mapComp_cost_eleven_mul_le Computational.Proofs.SignalPqxdh.AtomicLift.tlGapDhKeyInd c
  have hUB := c.cost_le_costUB
  dsimp only [liftGdhAtomic,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.gdhLift2Key]
  omega

set_option linter.unusedSimpArgs false in
private theorem sigKindGenSpkLegH_arm_cost_le (S : Setup) (f : KeyIndKFuels) :
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)).cost ≤
      15000 * f.kOn + 102180 := by
  have hPay := (sigPayExprs_cost_le S (A := sig1KeyActiveKindStTy) S.N_send_opk S.N_opk).2.1
  have hWrap :
      (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
        (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)).cost ≤
      (finPairToNatE S.N_id S.N_recv
        (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)),
          sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] _)).cost +
      (mapComp tlSigDdhKeyInd (sigKindGenSpkLegH f.kOn)).cost + 20 := by
    unfold liftSigDdhNoFgArm runAt2
    simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
    omega
  have hLeg : (mapComp tlSigDdhKeyInd (sigKindGenSpkLegH f.kOn)).cost ≤ 15000 * f.kOn + 102100 := by
    apply Nat.le_trans
    · dsimp only [sigKindGenSpkLegH]
      apply ite_sigDdh_cost_le; · exact ret_sigDdh_cost_le _
      apply ite_sigDdh_cost_le
      · apply letV_sigDdh_cost_le
        apply bindV_sigDdh_cost_le
        · dsimp only [sig1KeyTargetGenSpkBH]
          apply ite_sigDdh_cost_le; · exact ret_sigDdh_cost_le _
          apply caseOptV_sigDdh_cost_le; · exact ret_sigDdh_cost_le _
          apply ite_sigDdh_cost_le; · exact ret_sigDdh_cost_le _
          apply bindV_sigDdh_cost_le; · exact s1Prim_sigDdh_cost_le _
          apply bindV_sigDdh_cost_le; · exact s1Prim_sigDdh_cost_le _
          apply bindV_sigDdh_ub
          apply bindV_sigDdh_cost_le; · exact s1Prim_sigDdh_cost_le _
          apply bindV_sigDdh_cost_le; · exact s1Prim_sigDdh_cost_le _
          apply bindV_sigDdh_ub
          exact ret_sigDdh_cost_le _
        · exact ret_sigDdh_cost_le _
      · apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
        apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
        apply bindV_sigDdh_cost_le
        · exact mapComp_liftGdhToSigDdh_cost_le_three _
        · exact ret_sigDdh_cost_le _
    · have hb1568 : bits 1568 = 11 := by decide
      simp only [sig1KeyTargetGenSpkBH, genSpkGdh2BH, wrapSim2, saTP, saInner, optNatMatchesE, eLet2,
        isSomeE, s1Forgery, s1Base, s1Fg, s1Target, s1Pk, s1Budget, s1Upd, s1Mk,
        pa2Mk, pa2SpkTarget, pa2V, smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
        smUpd, smMk, stPrin, stSpks, stUpd, stMk, peIkAPk, peSecIKAsign, sbMk, buMk,
        rNone_costUB, rBundle_costUB, nat2Eq, natEq,
        letV_costUB, bindV_costUB, caseOptV_costUB, s1Prim_costUB,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.gPrim_costUB,
        sBytes32_costUB, sRandom64_costUB, qX25519Base_costUB, qKemKeyGen_costUB,
        qSigSign_costUB, qSigDdhSign_costUB, encEC_costUB, encKEM_costUB, widenEC_costUB, takeKB_costUB,
        eLet_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB,
        u32OfNat_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB,
        List.length_nil, PNat.val_ofNat, bits_0, bits_1, bits_32, hb1568]
      omega
  omega

/-- The hoisted `genSpk` arm fits `sigOnlineArmBudget`. -/
theorem sigGenSpkArmH_cost_le (S : Setup) (f : KeyIndKFuels) :
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)).cost ≤
      sigOnlineArmBudget S f := by
  have h3 := sigKindGenSpkLegH_arm_cost_le S f
  dsimp only [sigOnlineArmBudget]
  omega

/-! ### Init / finish (identical to the unhoisted program) and the total -/

private theorem bits_le_log_dh_succ {n : Nat} {S : Setup} (h : n ≤ S.N_dh) :
    bits n ≤ Nat.log 2 S.N_dh + 1 := by
  rw [bits_eq_log2_succ]
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

private theorem bits_keyIndSentinel_le_split (S : Setup) (b : QueryBudget) :
    bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + bits (min b.q_on b.q_total + 1) + 3 := by
  have hle : keyIndSentinel S b ≤ S.N_dh + (min b.q_on b.q_total + 1) := by
    unfold keyIndSentinel
    exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  by_cases hdh : S.N_dh = 0
  · have hle' : keyIndSentinel S b ≤ min b.q_on b.q_total + 1 := by omega
    have hb := bits_mono hle'
    omega
  · have hpos : 1 ≤ S.N_dh := Nat.pos_of_ne_zero hdh
    have hm1 : S.N_dh ≤ S.N_dh * (min b.q_on b.q_total + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hm2 : min b.q_on b.q_total + 1 ≤ S.N_dh * (min b.q_on b.q_total + 1) :=
      Nat.le_mul_of_pos_left _ hpos
    have hprod : S.N_dh + (min b.q_on b.q_total + 1) ≤
        2 * S.N_dh * (min b.q_on b.q_total + 1) := by
      rw [Nat.mul_assoc]; omega
    have hb1 : bits (keyIndSentinel S b) ≤ bits (2 * S.N_dh * (min b.q_on b.q_total + 1)) :=
      bits_mono (Nat.le_trans hle hprod)
    have hb2 := bits_mul (2 * S.N_dh) (min b.q_on b.q_total + 1)
    have hb3 := bits_mul 2 S.N_dh
    have hb2_val : bits 2 = 2 := by decide
    have hb_dh : bits S.N_dh = Nat.log 2 S.N_dh + 1 := bits_eq_log2_succ S.N_dh
    omega

private theorem sig1KeyKindBaseInit_cost_le_split (S : Setup) (b : QueryBudget) :
    (sig1KeyKindBaseInit S b).cost ≤
      2 * Nat.log 2 S.N_dh + bits (min b.q_on b.q_total + 1) + 80 := by
  refine Nat.le_trans (sig1KeyKindBaseInit S b).cost_le_costUB ?_
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hn : activeIdCount S b.q_on ≤ S.N_dh :=
    Nat.le_trans (Nat.min_le_right _ _) (by omega)
  have b1 := bits_le_log_dh_succ hn
  have hsb : activeSigBudget S b ≤ S.N_dh :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega))
  have b2 := bits_le_log_dh_succ hsb
  have b3 := bits_keyIndSentinel_le_split S b
  unfold sig1KeyKindBaseInit
  by_cases h0 : activeIdCount S b.q_on = 0 <;>
    (simp only [h0, ↓reduceIte, s1Mk, emptySimE, smMk, emptyStE, stMk,
      bindV_costUB, s1Prim_costUB, sIndex_costUB, sBool_costUB, v_costUB,
      Comp.costUB, Expr.costUB, bits_0]
     omega)

private theorem sig1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    (sig1KeyKindInitC S b).cost ≤
      22 * Nat.log 2 S.N_dh + 11 * bits (min b.q_on b.q_total + 1) + 2900 := by
  have hBase := sig1KeyKindBaseInit_cost_le_split S b
  have hMap := mapComp_cost_eleven_mul_le tlSigDdhKeyInd (sig1KeyKindBaseInit S b)
  have hTail : (Expr.pair (Expr.fst (Expr.var (Γ := [embedTy (.prod .unit sig1KeyActiveStTy), PB 32]) .zero))
      (Expr.pair (Expr.snd (Expr.var .zero)) emptyFgShadowE)).cost ≤ 2000 := by
    decide
  unfold sig1KeyKindInitC
  simp only [Comp.cost]
  omega

private theorem sig1KeyKindFinishC_cost_le :
    sig1KeyKindFinishC.cost ≤ 10000 := by
  decide

private theorem total_budget_arith (q M_dh M_sess logDh logSess : Nat) :
    (22 * logDh + 11 * q + 2922) +
      q * (22536 * q + 25100 * M_dh + 23100 * M_sess + 102291) + 10000 ≤
      2 ^ 16 * (q + 1) * (q + 1) +
        2 ^ 15 * (q + 1) * (M_dh + M_sess) +
        2 ^ 10 * (q + 1) * (logDh + logSess) +
        2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess :=
  Nat.le.intro (k := 43000 * q ^ 2 + 28770 * q + 52614 + 7668 * q * M_dh + 32768 * M_dh +
    9668 * q * M_sess + 32768 * M_sess + 1024 * q * logDh + 1002 * logDh +
    1024 * q * logSess + 1024 * logSess + 2048 * M_dh ^ 2 + 256 * M_dh * M_sess) (by ring)

private theorem max_uCost_codecCost_le (S : Setup) {x y : Nat} (h : x ≤ y) :
    max pqSigAndDdhIface.uCost (x + (pqKeyIndCodec S).codecCost) ≤ y + 64 := by
  have hU : pqSigAndDdhIface.uCost ≤ 64 := by decide
  have hC : (pqKeyIndCodec S).codecCost = 64 := rfl
  omega

/-- **Gate 3 (sig).** The hoisted `sigKeyInd1KeyKindAtomicProgH` meets `stepCostBudget`. -/
theorem sigKeyInd1KeyKindAtomicProgH_totalCost_le (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let f := keyIndKFuelsOfBudget S b
  let q := b.q_total
  let M_dh := min q S.N_dh
  let M_sess := min q S.N_sess_tot
  let B := 22536 * q + 25100 * M_dh + 23100 * M_sess + 102200
  have hkOn : f.kOn ≤ q := Nat.min_le_right _ _
  have hkFg : f.kFg ≤ q := Nat.min_le_left _ _
  have hmDh : min f.kOn S.N_dh ≤ M_dh := by
    dsimp only [M_dh]; have := Nat.min_le_left f.kOn S.N_dh; have := Nat.min_le_right f.kOn S.N_dh; omega
  have hmSess : min f.kOn S.N_sess_tot ≤ M_sess := by
    dsimp only [M_sess]
    have := Nat.min_le_left f.kOn S.N_sess_tot
    have := Nat.min_le_right f.kOn S.N_sess_tot
    omega
  have hOnLeB : sigOnlineArmBudget S f ≤ B := by
    dsimp only [sigOnlineArmBudget, B]; omega
  have hAvlLe : bits f.kAvl ≤ 3 * q + 2 := by
    have hkAvl : f.kAvl ≤ 3 * q + 1 := by
      dsimp only [f, keyIndKFuelsOfBudget, q]
      have := Nat.min_le_right b.q_on b.q_total
      have := Nat.min_le_right b.q_ro b.q_total
      omega
    have hLog : bits f.kAvl ≤ f.kAvl + 1 := by
      rw [bits_eq_log2_succ]; exact Nat.succ_le_succ (Nat.log_le_self 2 f.kAvl)
    omega
  have hRoLeB : (sigKindRoArm S f).cost ≤ B := by
    have hRo := sigKindRoArm_cost_le S f
    dsimp only [B]; omega
  obtain ⟨h1, h2, _, h4, _, _, _, _, h9, h11, h12, h13, h14⟩ := sigOnlineArms_all_cost_le S f
  have h3B : (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)).cost ≤ B := by
    have h3 := sigKindGenSpkLegH_arm_cost_le S f
    dsimp only [B]; omega
  obtain ⟨h5, h6, h7, h8⟩ := sigSessArmsH_cost_le S f
  have hHandle : (sig1KeyKindHandleCH S b).cost ≤ B + 27 := by
    unfold sig1KeyKindHandleCH; dsimp only
    refine (dispatchKeyIndQ_cost_le S .v1 B _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (h1.trans hOnLeB) (h2.trans hOnLeB) h3B (h4.trans hOnLeB)
      (h5.trans hOnLeB) (h6.trans hOnLeB) (h7.trans hOnLeB) (h8.trans hOnLeB)
      (h9.trans hOnLeB) hRoLeB (h11.trans hOnLeB) (h12.trans hOnLeB)
      (h13.trans hOnLeB) (h14.trans hOnLeB)).trans ?_
    have hv1 : (.v1 : Expr pqAtomicOps [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
    omega
  have hInit : (sig1KeyKindInitC S b).cost ≤ 22 * Nat.log 2 S.N_dh + 11 * q + 2922 := by
    have hI := sig1KeyKindInitC_cost_le_split S b
    have hbOn : bits (min b.q_on b.q_total + 1) ≤ q + 2 := by
      rw [bits_eq_log2_succ]
      have := Nat.log_le_self 2 (min b.q_on b.q_total + 1)
      have := Nat.min_le_right b.q_on b.q_total
      omega
    omega
  have hFin := sig1KeyKindFinishC_cost_le
  have hMax : max pqSigAndDdhIface.uCost ((sig1KeyKindHandleCH S b).cost + (pqKeyIndCodec S).codecCost) ≤
      B + 91 := max_uCost_codecCost_le S hHandle
  unfold CostedReduction.totalCost sigKeyInd1KeyKindAtomicProgH; dsimp only
  exact (Nat.add_le_add (Nat.add_le_add hInit (Nat.mul_le_mul_left q hMax)) hFin).trans
    ((total_budget_arith q M_dh M_sess (Nat.log 2 S.N_dh) (Nat.log 2 S.N_sess_tot)).trans
      (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
        _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b))

end CostH

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH
