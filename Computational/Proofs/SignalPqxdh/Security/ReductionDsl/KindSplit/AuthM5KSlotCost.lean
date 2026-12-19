/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Size

/-!
# Cost, Query, Size, Block, and Per-Kind Bounds for `AuthM5KSlot`

Proves all syntactic `Auth1KeyCostedReductionBounds` obligations for both recv-side slot-PRF
reductions `prfCkRecv1KeyKindProg` (`ckRecv`) and `prfMkRecv1KeyKindProg` (`mkRecv`):
- `totalCost ≤ stepCostBudget S b`,
- `totalQueries ≤ primQueryBudget S b`,
- `CostedReduction.size ≤ reductionSizeBudget + 2^12 * bits (stepCostBudget S b)`,
- `GRedBlockBounded S b ℓ`,
- `CostBoundedByKind authQueryKind (authKindCounts b) (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot))`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost

open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle
  msgKeyPrfOracle PTag PSamp B)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetSplit primQueryBudget GRedBlockBounded
  authQueryKind authKindCounts
  authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers_sizeHonest PB bits reductionSizeBudget)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (
  costBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface embedTy mapExpr mapComp exprRename compRename
  tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk
  tlAuthPrim_primW tlPrfMk_primW tlAuthPrim_sizeLe tlPrfMk_sizeLe
  exprRename_cost exprRename_size mapExpr_size exprLitSize compLitSize pqOpLitSize
  compRename_cost compRename_size compRename_queries
  samplerZeroQueryWeight_eq mapComp_cost_two_mul_le mapComp_size_le mapComp_queries_le
  atomicSize_le_budget bits_le_bits_stepCostBudget
  gredBlockBounded_atomic_of_totalCost_le
  one_le_pqAtomicSamplers_sCost one_le_pqAuthPrimIface_qCost
  one_le_pqAuthChalIface_qCost one_le_msgKeyPrfOracle_qCost
  sampR64W r64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy emptyRoBothAvlE liftExpr2 aNoneAtomicE
  authQueryAtomicTy authRespAtomicTy authSendQAtomicTy authRecvQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_v1_costAt_kind0_le dispatchAuthQ_v1_costAt_kind1_le
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le
  avl_split_budget_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (
  ofBudget_bits_K_cap_le ofBudget_M_dh_le_M_on)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v boolOr bindV letV caseOptV caseSumV eLet eCaseOpt eCaseSum eFind eAny
  litB bytesBeq natEq isSomeE sameSaltKeyE saltBytesE takeKB catB widenB
  samplePrim sampleChal queryPrim queryDeriveMk liftPrimComp primW primWS mkPrimW mkWS
  drKeyTy sendQTy recvQTy
  pkbOpkB? pkmPqRatchetMsg pkmAeadCt iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1
  asRoCache asRootRoCache ahsBase aNone hkdfRoC rootRoC
  bits_0 authMaxMsgLen_val authMaxWireLen_val
  cost_boolOr cost_litB cost_bytesBeq cost_samplePrim cost_sampleChal
  cost_queryPrim cost_queryDeriveMk cost_letC cost_liftPrimComp
  sidEq_cost sameSaltKeyE_cost hkdfRoC_cost rootRoC_cost queries_letC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 bKeyTy bKeyEq isTargetB2RootKeyE emptyAuthM5StateE
  iasAd iasAeadCt iasMsgPlain iasMsgPlainWire
  m5Irc m5Mkc pmsIsIdeal pmsDrKey
  m5RecvSchedResTy preparedM5RecvTy pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr
  pmrMatched? pmrSameEph pmrHstDec pmrTag
  liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  prepareAuthM5SendKC finishUnifSendKC prepareAuthM5RecvKC finishAuthM5RecvKC
  evalIdealRootCacheKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  liftPrimComp_size liftPrimComp_litSize liftPrimComp_queries
  liftM5Comp1_cost_two_mul_le liftM5Comp1_size_le liftM5Comp1_queries_le
  liftM5PrimChal1_cost_two_mul_le liftM5PrimChal1_size_le liftM5PrimChal1_queries_le
  roM5ShadowArmC_queries_zero roM5ShadowArmC_cost_le roM5ShadowArmC_size_le
  roRootM5ShadowArmC_queries_zero roRootM5ShadowArmC_cost_le roRootM5ShadowArmC_size_le
  syncM5ShadowRespC_queries_zero syncM5ShadowRespC_cost_le syncM5ShadowRespC_size_le
  m5InitPrin1KeyB_cost_le m5InitPrin1KeyB_r64_eq m5InitPrin1KeyB_prim_le m5InitPrin1KeyB_size_le
  m5CorruptB_cost_le m5CorruptB_r64_eq m5CorruptB_prim_eq m5CorruptB_size_le
  m5GenSpkB_cost_le m5GenSpkB_r64_le m5GenSpkB_prim_le m5GenSpkB_size_le
  m5GenOpkB_cost_le m5GenOpkB_r64_eq m5GenOpkB_prim_le m5GenOpkB_size_le
  m5RegisterB_cost_le m5RegisterB_r64_eq m5RegisterB_prim_le m5RegisterB_size_le
  bKeyEq_cost bKeyEq_size_le isTargetB2RootKeyE_cost isTargetB2RootKeyE_size_le
  prepareAuthM5SendKC_cost_le prepareAuthM5SendKC_r64_eq prepareAuthM5SendKC_prim_le
  prepareAuthM5SendKC_size_le
  finishUnifSendKC_cost_le finishUnifSendKC_r64_eq finishUnifSendKC_prim_le
  finishUnifSendKC_size_le
  prepareAuthM5RecvKC_cost_le prepareAuthM5RecvKC_r64_eq prepareAuthM5RecvKC_prim_le
  prepareAuthM5RecvKC_size_le
  finishAuthM5RecvKC_cost_le finishAuthM5RecvKC_r64_eq finishAuthM5RecvKC_prim_le
  finishAuthM5RecvKC_size_le
  evalIdealRootCacheKC_cost_le evalIdealRootCacheKC_r64_eq evalIdealRootCacheKC_prim_eq
  evalIdealRootCacheKC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  m5SlotMetaTy m5SlotResLegTy m5SlotShadowStTy
  smHalted smForged smTargetKey? smNonB2 smCSlot smMkSeed smBornKeys smBornCount smUpd
  emptyM5SlotMetaE slotHaltedAtomE slotForgedAtomE slotTargetKeyAtomE
  slotSetHaltedAtomE slotConsNonB2AtomE isTargetB2RootKeyAtomE
  optBKeyEqSomeE m5SlotSendKC evalSlotRecvSchedPreKC
  evalSlotTargetForgedPrimKC evalSlotTargetForgedChalKC
  m5SlotRecvPrimKC m5SlotRecvChalKC
  slotSyncMetaC slotRoArmC slotRoRootArmC slotBaseArmPrimC slotBaseArmChalC
  m5SlotSendClosedKC m5SlotRecvPrimClosedKC m5SlotRecvChalClosedKC
  prfCkRecvInitLegC prfCkRecvKindInitC prfCkRecvKindHandleC prfCkRecvKindFinishC
  prfCkRecv1KeyKindProg
  prfMkRecvInitLegC prfMkRecvKindInitC prfMkRecvKindHandleC prfMkRecvKindFinishC
  prfMkRecv1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotFix (
  prfCkRecv1KeyKindProg_fix prfMkRecv1KeyKindProg_fix)

/-! ## Section 1: Small Local Arithmetic & `pqxdhOps` Helpers -/

@[local simp] private theorem v_cost {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).cost = 1 := rfl
@[local simp] private theorem v_size {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).size = 1 := rfl
@[local simp] private theorem v_litSize {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    exprLitSize (v (Δ := Δ) x) = 0 := rfl
@[local simp] private theorem samplePrim_r64_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries (fun _ => 0) (sampR64W rfl) = r64W s := rfl
@[local simp] private theorem queryPrim_r64_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries (fun _ => 0) (sampR64W rfl) = 0 := rfl
@[local simp] private theorem samplePrim_prim_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl
@[local simp] private theorem queryPrim_prim_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries primW primWS = 1 := rfl
@[local simp] private theorem queryDeriveMk_r64_eq {Γ : List PT} (e : Expr pqxdhOps Γ (.opt (B 32))) :
    (queryDeriveMk e).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 := rfl
@[local simp] private theorem queryDeriveMk_prim_eq {Γ : List PT} (e : Expr pqxdhOps Γ (.opt (B 32))) :
    (queryDeriveMk e).queries mkPrimW mkWS = 0 := rfl

@[local simp] private theorem hkdfRoC_r64_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq, r64W]

@[local simp] private theorem rootRoC_r64_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq, r64W]

@[local simp] private theorem hkdfRoC_prim_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries primW primWS = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq]

@[local simp] private theorem rootRoC_prim_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries primW primWS = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq]

private theorem pqxdhOps_opSize_inl (o : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

private theorem bKeyEq_size_le {Γ : List PT} (x y : Expr pqxdhOps Γ bKeyTy) :
    (bKeyEq x y).size ≤ x.size + y.size + 180 := by
  simp only [bKeyEq, eLet, eCaseSum, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    bytesBeq, natEq, Expr.size, pqxdhOps_opSize_inl, v]; omega

private theorem bKeyEq_litSize_eq {Γ : List PT} (x y : Expr pqxdhOps Γ bKeyTy) :
    exprLitSize (bKeyEq x y) = exprLitSize x + exprLitSize y := by
  simp only [bKeyEq, eLet, eCaseSum, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    bytesBeq, natEq, exprLitSize, pqOpLitSize, v_litSize]; omega

private theorem hkdfRoC_size_le (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).size ≤ sec.size + 120 + bits K := by
  simp only [hkdfRoC, letV, bindV, caseOptV, eFind, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    samplePrim, asRoCache, Comp.size, Expr.size, pqxdhOps_opSize_inl, v_size]; omega

private theorem hkdfRoC_litSize_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    compLitSize (hkdfRoC K st sec) = exprLitSize sec := by
  simp only [hkdfRoC, letV, bindV, caseOptV, eFind, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    samplePrim, asRoCache, compLitSize, exprLitSize, pqOpLitSize, v_litSize]; omega

private theorem rootRoC_size_le (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).size ≤ rk.size + dh.size + 120 + bits K := by
  simp only [rootRoC, letV, bindV, caseOptV, eFind, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
    samplePrim, asRootRoCache, Comp.size, Expr.size, pqxdhOps_opSize_inl, v_size]; omega

private theorem rootRoC_litSize_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    compLitSize (rootRoC K st rk dh) = exprLitSize rk + exprLitSize dh := by
  simp only [rootRoC, letV, bindV, caseOptV, eFind, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
    samplePrim, asRootRoCache, compLitSize, exprLitSize, pqOpLitSize, v_litSize]; omega

private theorem iasMsgPlainWire_size_eq {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :
    (iasMsgPlainWire s).size = s.size + 15 := by
  change ((((((((((((((s.size + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 + 0 = s.size + 15
  omega

private theorem iasMsgPlainWire_litSize_eq {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :
    exprLitSize (iasMsgPlainWire s) = exprLitSize s := by
  change exprLitSize s + 0 = exprLitSize s; exact Nat.add_zero _

private theorem isTargetB2RootKeyE_litSize_eq {Γ : List PT}
    (tk : Expr pqxdhOps Γ (.opt bKeyTy)) (rk : Expr pqxdhOps Γ (B 32)) :
    exprLitSize (isTargetB2RootKeyE tk rk) = exprLitSize tk + exprLitSize rk := by
  simp only [isTargetB2RootKeyE, eLet, eCaseOpt, eCaseSum, bytesBeq, exprLitSize, pqOpLitSize, v_litSize]; omega

private theorem evalIdealRootCacheKC_size_le' (K : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.idealRootCacheTy)
    (sid : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K irc sid dh).size ≤ irc.size + sid.size + dh.size + 200 + bits K := by
  have h := (evalIdealRootCacheKC_size_le K irc sid dh).1; omega

private theorem evalIdealRootCacheKC_litSize_le' (K : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.idealRootCacheTy)
    (sid : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    compLitSize (evalIdealRootCacheKC K irc sid dh) = exprLitSize irc + exprLitSize sid + exprLitSize dh :=
  (evalIdealRootCacheKC_size_le K irc sid dh).2

theorem tlPrfMk_mkPrimW {Γ : List (Ty pqAtomicSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g))) :
    (tlPrfMk.mapQuery g e).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ (fun | .inl _ => 1 | .inr _ => 0) g := by
  rcases g with g | g <;> exact tlPrfMk_primW _ e

private theorem emptyRoBothAvlE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).cost ≤ 500 := by
  change (emptyRoBothAvlE (Γ := [])).cost ≤ 500; decide

private theorem emptyRoBothAvlE_size_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).size ≤ 500 := by
  change (emptyRoBothAvlE (Γ := [])).size ≤ 500; decide

private theorem isTargetB2RootKeyAtomE_cost_le {Γ : List (Ty pqAtomicSig)}
    (tkE : Expr pqAtomicOps Γ (embedTy (.opt bKeyTy))) (rkE : Expr pqAtomicOps Γ (PB 32)) :
    (isTargetB2RootKeyAtomE tkE rkE).cost ≤ tkE.cost + rkE.cost + 140 := by
  have hInner : (mapExpr (isTargetB2RootKeyE (Γ := [.opt bKeyTy, B 32]) (.var .zero) (.var (.succ .zero)))).cost + 2 ≤ 140 := by decide
  simp only [isTargetB2RootKeyAtomE, liftExpr2, Expr.cost, exprRename_cost]; omega

private theorem isTargetB2RootKeyAtomE_size_le {Γ : List (Ty pqAtomicSig)}
    (tkE : Expr pqAtomicOps Γ (embedTy (.opt bKeyTy))) (rkE : Expr pqAtomicOps Γ (PB 32)) :
    (isTargetB2RootKeyAtomE tkE rkE).size ≤ tkE.size + rkE.size + 60 := by
  have hInner : (isTargetB2RootKeyE (Γ := [.opt bKeyTy, B 32]) (.var .zero) (.var (.succ .zero))).size +
      exprLitSize (isTargetB2RootKeyE (Γ := [.opt bKeyTy, B 32]) (.var .zero) (.var (.succ .zero))) + 2 ≤ 60 := by decide
  simp only [isTargetB2RootKeyAtomE, liftExpr2, Expr.size, exprRename_size, mapExpr_size]; omega

private theorem sampR64W_tlAuthPrim (s : PSamp) : sampR64W tlAuthPrim.hsmp s = r64W s := by cases s <;> rfl
theorem sampR64W_tlPrfMk (s : PSamp) : sampR64W tlPrfMk.hsmp s = r64W s := by cases s <;> rfl

abbrev slotPreTy : PT := .prod m5RecvSchedResTy (.prod m5SlotMetaTy (.opt drKeyTy))

theorem stepCostBudget_ge_lead (S : Setup) (b : QueryBudget) :
    498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2 ≤
      stepCostBudget S b := by
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  have hEq : 498016 * (b.q_total + 1) * (b.q_total + 1) +
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * min b.q_total S.N_dh ^ 2 +
        2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot =
      (498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2) +
      (32768 * (b.q_total * min b.q_total S.N_sess_tot) + 32768 * min b.q_total S.N_sess_tot +
        1024 * (b.q_total * Nat.log 2 S.N_dh) + 1024 * Nat.log 2 S.N_dh +
        1024 * (b.q_total * Nat.log 2 S.N_sess_tot) +
        256 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot)) := by ring
  rw [hEq]; exact Nat.le_add_right _ _

theorem ofBudget_slot_size_bits (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧ bits (min b.q_total S.N_recv_tot) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧ bits (avlHeightCap F.K_cap) ≤ B := by
  dsimp only
  have hq : bits b.q_total ≤ bits (stepCostBudget S b) := bits_le_bits_stepCostBudget S b (by omega)
  have hkon := (_root_.ReductionDsl.bits_mono (AuthKindFuels.K_on_le_q_total S b)).trans hq
  have hkro := (_root_.ReductionDsl.bits_mono (AuthKindFuels.K_ro_le_q_total S b)).trans hq
  have hrecv := (_root_.ReductionDsl.bits_mono (Nat.min_le_left b.q_total S.N_recv_tot)).trans hq
  have hmdh := (_root_.ReductionDsl.bits_mono (Nat.min_le_left (AuthKindFuels.ofBudget S b).K_on S.N_dh)).trans hkon
  have havl : bits (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) ≤ bits (stepCostBudget S b) := by
    have hbk := ofBudget_bits_K_cap_le S b
    have hLead := stepCostBudget_ge_lead S b
    have hq2 : b.q_total ≤ b.q_total ^ 2 := by nlinarith
    exact _root_.ReductionDsl.bits_mono (by unfold avlHeightCap; omega)
  exact ⟨hkon, hkro, hrecv, hmdh, havl⟩

/-! ## Section 2: `pqxdhOps` Block Bounds (Cost, `.random64`, Queries, Size, LitSize) -/

private theorem iasMsgPlainWire_cost_eq {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :
    (iasMsgPlainWire s).cost = s.cost + 8206 := by
  have hOp : pqxdhOps.cost (Sum.inl (.widen authMaxMsgLen 4096)) = 8192 := by
    change authMaxMsgLen.val + (4096 : ℕ+).val = 8192; rw [authMaxMsgLen_val, PNat.val_ofNat]
  have hP : (iasMsgPlain s).cost = s.cost + 14 := by simp only [iasMsgPlain, Expr.cost]
  calc (iasMsgPlainWire s).cost
    _ = (iasMsgPlain s).cost + pqxdhOps.cost (Sum.inl (.widen authMaxMsgLen 4096)) := rfl
    _ = (s.cost + 14) + 8192 := congrArg₂ HAdd.hAdd hP hOp
    _ = s.cost + 8206 := by omega

private theorem bKeyEq_cost_eq {Γ : List PT} (x y : Expr pqxdhOps Γ bKeyTy) :
    (bKeyEq x y).cost = x.cost + y.cost + 147 := by
  simp only [bKeyEq, eLet, eCaseSum, sidEq_cost, cost_bytesBeq, v_cost, Expr.cost, PNat.val_ofNat]; omega

private theorem liftPrimComp_queries_mk {Γ : List PT} {t : PT}
    (w : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → ℕ)
    (ws : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.smp.Samp → ℕ)
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := msgKeyPrfOracle) c).queries (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) w ws =
      c.queries (I := pqPrimIface) (fun g => w (.inl g)) ws := liftPrimComp_queries w ws c

private theorem m5SlotSendKC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5SlotSendKC S K_on K_ro opk mst metaV x
        (Δ := Δ)).cost ≤ 131000 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 ∧
    (m5SlotSendKC S K_on K_ro opk mst metaV x (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (m5SlotSendKC S K_on K_ro opk mst metaV x (Δ := Δ)).queries primW primWS ≤ min K_on S.N_dh * 20 + 18 ∧
    (m5SlotSendKC S K_on K_ro opk mst metaV x
        (Δ := Δ)).size ≤ 4300 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (m5SlotSendKC S K_on K_ro opk mst metaV x (Δ := Δ)) ≤ 180 := by
  let Δp : List PT := AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy ::
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ
  have hPS := prepareAuthM5SendKC_size_le false S K_on K_ro opk
    (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) (.bool false) mst x
  have hFS := finishUnifSendKC_size_le (Δ := .list (B 32) :: Δp) (.zero : Var Δp _) mst (.zero : Var (.list
      (B 32) :: Δp) _)
  have hTkS := isTargetB2RootKeyE_size_le (Γ := Δp) (.fst (.snd (.snd (v metaV))))
    (.fst (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v (.zero : Var Δp _)))))))))))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear hPS hFS hTkS
    have hPC := prepareAuthM5SendKC_cost_le false S K_on K_ro opk
      (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) (.bool false) mst x
    have hFC := finishUnifSendKC_cost_le (Δ := .list (B 32) :: Δp) (.zero : Var Δp _) mst (.zero : Var (.list
        (B 32) :: Δp) _)
    have hTkC := isTargetB2RootKeyE_cost (Γ := Δp) (.fst (.snd (.snd (v metaV))))
      (.fst (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v (.zero : Var Δp _)))))))))))
    unfold m5SlotSendKC; cases opk <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV, cost_letC, isSomeE,
        pkbOpkB?, pmsIsIdeal, pmsDrKey, smHalted, smForged, smTargetKey?, smNonB2, smCSlot,
        smMkSeed, smBornKeys, smBornCount, smUpd, aNone, v_cost, Comp.cost, Expr.cost] at hPC hFC hTkC ⊢
      generalize (prepareAuthM5SendKC false S K_on K_ro _ (.bool false) mst x
        (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ)).cost = c1 at hPC ⊢
      generalize (finishUnifSendKC (Δ := .list (B 32) :: Δp) (.zero : Var Δp _) mst
        (.zero : Var (.list (B 32) :: Δp) _)).cost = c2 at hFC ⊢
      generalize (isTargetB2RootKeyE (Γ := Δp) (.fst (.snd (.snd (v metaV))))
        (.fst (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v (.zero : Var Δp _)))))))))))).cost = c3 at hTkC ⊢
      clear * - hPC hFC hTkC; omega)
  · cases opk <;> simp [m5SlotSendKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      prepareAuthM5SendKC_r64_eq, finishUnifSendKC_r64_eq]
  · have hPP := prepareAuthM5SendKC_prim_le false S K_on K_ro opk
      (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) (.bool false) mst x
    have hFP := finishUnifSendKC_prim_le (Δ := .list (B 32) :: Δp) (.zero : Var Δp _) mst (.zero : Var (.list
        (B 32) :: Δp) _)
    cases opk <;> (
      simp only [m5SlotSendKC, letV, bindV, caseOptV, queries_letC, Comp.queries] at hPP hFP ⊢
      generalize (prepareAuthM5SendKC false S K_on K_ro _ (.bool false) mst x
        (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ)).queries primW primWS = q1 at hPP ⊢
      generalize (finishUnifSendKC (Δ := .list (B 32) :: Δp) (.zero : Var Δp _) mst
        (.zero : Var (.list (B 32) :: Δp) _)).queries primW primWS = q2 at hFP ⊢
      clear * - hPP hFP; omega)
  · unfold m5SlotSendKC; cases opk <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, isSomeE, pkbOpkB?, pmsIsIdeal, pmsDrKey,
        smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount,
        smUpd, aNone, Comp.size, Expr.size, v_size] at hPS hFS hTkS ⊢
      generalize (prepareAuthM5SendKC false S K_on K_ro _ (.bool false) mst x
        (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ)).size = s1 at hPS ⊢
      generalize (finishUnifSendKC (Δ := .list (B 32) :: Δp) (.zero : Var Δp _) mst
        (.zero : Var (.list (B 32) :: Δp) _)).size = s2 at hFS ⊢
      generalize (isTargetB2RootKeyE (Γ := Δp) (.fst (.snd (.snd (v metaV))))
        (.fst (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v (.zero : Var Δp _)))))))))))).size = s3 at hTkS ⊢
      omega)
  · unfold m5SlotSendKC; cases opk <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, isSomeE, pkbOpkB?, pmsIsIdeal, pmsDrKey,
        smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount,
        smUpd, aNone, compLitSize, exprLitSize, v_litSize] at hPS hFS hTkS ⊢
      generalize compLitSize (prepareAuthM5SendKC false S K_on K_ro _ (.bool false) mst x
        (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ)) = l1 at hPS ⊢
      generalize compLitSize (finishUnifSendKC (Δ := .list (B 32) :: Δp) (.zero : Var Δp _) mst
        (.zero : Var (.list (B 32) :: Δp) _)) = l2 at hFS ⊢
      generalize exprLitSize (isTargetB2RootKeyE (Γ := Δp) (.fst (.snd (.snd (v metaV))))
        (.fst (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v (.zero : Var Δp _)))))))))))) = l3 at hTkS ⊢
      omega)

theorem evalSlotRecvSchedPreKC_bounds (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (p : Var Γ₃ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).cost ≤ 68500 + K_on * 400 + K_ro * 650 ∧
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 5 ∧
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).size ≤ 3600 + 4 * bits K_on + 6 * bits K_ro ∧
    compLitSize (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)) ≤ 150 := by
  have hB1 : bits 1 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [evalSlotRecvSchedPreKC, optBKeyEqSomeE, isTargetB2RootKeyE, bKeyEq_cost_eq,
      iasMsgPlainWire_cost_eq, evalIdealRootCacheKC, letV, bindV, caseOptV, eLet, eCaseOpt, eCaseSum,
      eFind, eAny, natEq, sidEq_cost, cost_letC, cost_samplePrim, cost_queryPrim, cost_bytesBeq, cost_litB,
      sameSaltKeyE_cost, hkdfRoC_cost, rootRoC_cost, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrIsUncorr, pmrSameEph,
      pkmPqRatchetMsg, pkmAeadCt, iasSid, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1, iasAd, iasAeadCt,
      asRoCache, asRootRoCache, m5Irc, m5Mkc,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxWireLen_val, List.length_nil, hB1]
    clear * -
    simp only [Nat.reduceAdd, Nat.reduceMul]
    have hmax1L : ∀ n : ℕ, max 1 (n + 1) = n + 1 := fun n => Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le n))
    simp only [hmax1L, add_max, max_add, max_le_iff]
    and_intros <;> omega
  · simp [evalSlotRecvSchedPreKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      hkdfRoC_r64_eq, rootRoC_r64_eq, evalIdealRootCacheKC_r64_eq, samplePrim_r64_eq, queryPrim_r64_eq, r64W]
  · change (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).queries primW primWS ≤ 5
    simp only [evalSlotRecvSchedPreKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      hkdfRoC_prim_eq, rootRoC_prim_eq, evalIdealRootCacheKC_prim_eq, samplePrim_prim_eq, queryPrim_prim_eq]; omega
  · simp only [evalSlotRecvSchedPreKC, optBKeyEqSomeE, iasMsgPlainWire_size_eq,
      letV, bindV, caseOptV, eLet, eCaseOpt, eAny, natEq,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      sameSaltKeyE, saltBytesE, takeKB, catB, litB, samplePrim, queryPrim, bytesBeq,
      ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrIsUncorr, pmrSameEph,
      pkmPqRatchetMsg, pkmAeadCt, iasSid, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1, iasAd, iasAeadCt,
      asRoCache, asRootRoCache, m5Irc, m5Mkc,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      Comp.size, Expr.size, pqxdhOps_opSize_inl, v_size, hB1]
    have hTgt : ∀ {Γ : List PT} (tk : Expr pqxdhOps Γ (.opt bKeyTy)) (rk : Expr pqxdhOps Γ (B 32)),
        (isTargetB2RootKeyE tk rk).size ≤ tk.size + rk.size + 30 :=
      fun tk rk => (isTargetB2RootKeyE_size_le tk rk).1
    repeat grw [bKeyEq_size_le]
    repeat grw [hTgt]
    repeat grw [hkdfRoC_size_le]
    repeat grw [rootRoC_size_le]
    repeat grw [evalIdealRootCacheKC_size_le']
    simp only [Expr.size, v]
    clear * -
    omega
  · simp only [evalSlotRecvSchedPreKC, optBKeyEqSomeE, bKeyEq_litSize_eq, isTargetB2RootKeyE_litSize_eq,
      iasMsgPlainWire_litSize_eq, hkdfRoC_litSize_eq, rootRoC_litSize_eq, evalIdealRootCacheKC_litSize_le',
      letV, bindV, caseOptV, eLet, eCaseOpt, eAny, natEq,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      sameSaltKeyE, saltBytesE, takeKB, catB, litB, samplePrim, queryPrim, bytesBeq,
      ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrIsUncorr, pmrSameEph,
      pkmPqRatchetMsg, pkmAeadCt, iasSid, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1, iasAd, iasAeadCt,
      asRoCache, asRootRoCache, m5Irc, m5Mkc,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      compLitSize, exprLitSize, pqOpLitSize, v, List.length_nil, List.length_replicate]
    clear * -
    omega

theorem evalSlotTargetForgedPrimKC_bounds {Γ : List PT}
    (mkSeed : Expr pqxdhOps Γ (B 32)) (drKey : Expr pqxdhOps Γ drKeyTy)
    (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    (evalSlotTargetForgedPrimKC mkSeed drKey p).cost ≤ mkSeed.cost + drKey.cost + p.cost + 50000 ∧
    (evalSlotTargetForgedPrimKC mkSeed drKey p).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalSlotTargetForgedPrimKC mkSeed drKey p).queries (fun _ => 1) (fun _ => 0) ≤ 3 ∧
    (evalSlotTargetForgedPrimKC mkSeed drKey p).size ≤ mkSeed.size + drKey.size + p.size + 100 ∧
    compLitSize (evalSlotTargetForgedPrimKC mkSeed drKey p) =
      exprLitSize mkSeed + exprLitSize drKey + exprLitSize p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, isSomeE, pmrAd, pmrMsg,
      pkmPqRatchetMsg, pkmAeadCt, cost_letC, cost_queryPrim, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxWireLen_val]; omega
  · simp [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, queries_letC, Comp.queries, queryPrim_r64_eq]
  · change (evalSlotTargetForgedPrimKC mkSeed drKey p).queries primW primWS ≤ 3
    simp [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, queries_letC, Comp.queries, queryPrim_prim_eq]
  · simp [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, isSomeE, queryPrim, pmrAd, pmrMsg,
      pkmPqRatchetMsg, pkmAeadCt, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size, compLitSize, exprLitSize, v_size, v_litSize]; exact ⟨by omega, by omega⟩

private theorem evalSlotTargetForgedChalKC_bounds {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    (evalSlotTargetForgedChalKC drKey p).cost ≤ drKey.cost + p.cost + 50000 ∧
    (evalSlotTargetForgedChalKC drKey p).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 ∧
    (evalSlotTargetForgedChalKC drKey p).queries mkPrimW mkWS ≤ 2 ∧
    (evalSlotTargetForgedChalKC drKey p).size ≤ drKey.size + p.size + 100 ∧
    compLitSize (evalSlotTargetForgedChalKC drKey p) = exprLitSize drKey + exprLitSize p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [evalSlotTargetForgedChalKC, letV, bindV, caseOptV, isSomeE, pmrAd, pmrMsg,
      pkmPqRatchetMsg, pkmAeadCt, cost_letC, cost_liftPrimComp, cost_queryPrim, cost_queryDeriveMk,
      _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxWireLen_val]; omega
  · simp [evalSlotTargetForgedChalKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      liftPrimComp, queryDeriveMk_r64_eq, queryPrim]
  · simp only [evalSlotTargetForgedChalKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      liftPrimComp, queryDeriveMk_prim_eq, queryPrim]
    change 1 + (0 ⊔ (0 + (1 + 0))) ≤ 2; omega
  · simp [evalSlotTargetForgedChalKC, letV, bindV, caseOptV, isSomeE, queryPrim, queryDeriveMk,
      liftPrimComp, pmrAd, pmrMsg, pkmPqRatchetMsg, pkmAeadCt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size, Expr.size, compLitSize, exprLitSize, v]

private theorem m5SlotRecvPrimKC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5SlotRecvPrimKC S K_on K_ro opk mst metaV x (Δ := Δ)).cost ≤
      154000 + K_on * 750 + min K_on S.N_dh * 28200 + K_ro * 650 ∧
    (m5SlotRecvPrimKC S K_on K_ro opk mst metaV x (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (m5SlotRecvPrimKC S K_on K_ro opk mst metaV x (Δ := Δ)).queries primW primWS ≤ min K_on S.N_dh * 26 + 19 ∧
    (m5SlotRecvPrimKC S K_on K_ro opk mst metaV x (Δ := Δ)).size ≤
      7700 + 14 * bits K_on + 10 * bits (min K_on S.N_dh) + 6 * bits K_ro ∧
    compLitSize (m5SlotRecvPrimKC S K_on K_ro opk mst metaV x (Δ := Δ)) ≤ 320 := by
  let Δp : List PT := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ
  let Δd : List PT := .opt drKeyTy :: m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp
  let Δt : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: .bool :: Δd
  have h1C := prepareAuthM5RecvKC_cost_le false S K_on opk mst x (Δ := Δ)
  have h1R := prepareAuthM5RecvKC_r64_eq false S K_on opk mst x (Δ := Δ)
  have h1P := prepareAuthM5RecvKC_prim_le false S K_on opk mst x (Δ := Δ)
  have h1S := prepareAuthM5RecvKC_size_le false S K_on opk mst x (Δ := Δ)
  rcases evalSlotRecvSchedPreKC_bounds K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp) with ⟨h2C, h2R, h2P, h2S, h2L⟩
  rcases evalSlotTargetForgedPrimKC_bounds (Γ := drKeyTy :: Δd)
    (smMkSeed (v (.zero : Var (m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _)))
    (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _)) with ⟨h3C, h3R, h3P, h3S, h3L⟩
  have h4C := finishAuthM5RecvKC_cost_le false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4R := finishAuthM5RecvKC_r64_eq false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4P := finishAuthM5RecvKC_prim_le false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4S := finishAuthM5RecvKC_size_le false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold m5SlotRecvPrimKC; simp only [letV, bindV, caseOptV, cost_letC, cost_boolOr,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, v_cost, Comp.cost, Expr.cost] at h1C h2C h3C h4C ⊢
    generalize (prepareAuthM5RecvKC false S K_on opk mst x (Δ := Δ)).cost = c1 at h1C ⊢
    generalize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).cost = c2 at h2C ⊢
    generalize (evalSlotTargetForgedPrimKC (Γ := drKeyTy :: Δd)
      (smMkSeed (v (.zero : Var (m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _)))
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))).cost = c3 at h3C ⊢
    generalize (finishAuthM5RecvKC false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))).cost = c4 at h4C ⊢
    clear * - h1C h2C h3C h4C; omega
  · simp [m5SlotRecvPrimKC, letV, bindV, caseOptV, queries_letC, Comp.queries, h1R, h2R, h3R, h4R]
  · change (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).queries primW primWS ≤ 5 at h2P
    change (evalSlotTargetForgedPrimKC _ _ _).queries primW primWS ≤ 3 at h3P
    unfold m5SlotRecvPrimKC; simp only [letV, bindV, caseOptV, queries_letC, Comp.queries] at h1P h2P h3P h4P ⊢
    generalize (prepareAuthM5RecvKC false S K_on opk mst x (Δ := Δ)).queries primW primWS = q1 at h1P ⊢
    generalize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).queries primW primWS = q2 at h2P ⊢
    generalize (evalSlotTargetForgedPrimKC (Γ := drKeyTy :: Δd)
      (smMkSeed (v (.zero : Var (m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _)))
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))).queries primW primWS = q3 at h3P ⊢
    generalize (finishAuthM5RecvKC false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))).queries primW primWS = q4 at h4P ⊢
    clear * - h1P h2P h3P h4P; omega
  · unfold m5SlotRecvPrimKC; simp only [letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, boolOr, Comp.size, Expr.size, v_size] at h1S h2S h3S h4S ⊢
    generalize (prepareAuthM5RecvKC false S K_on opk mst x (Δ := Δ)).size = s1 at h1S ⊢
    generalize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).size = s2 at h2S ⊢
    generalize (evalSlotTargetForgedPrimKC (Γ := drKeyTy :: Δd)
      (smMkSeed (v (.zero : Var (m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _)))
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))).size = s3 at h3S ⊢
    generalize (finishAuthM5RecvKC false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))).size = s4 at h4S ⊢
    clear * - h1S h2S h3S h4S; omega
  · unfold m5SlotRecvPrimKC; simp only [letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, boolOr, compLitSize, exprLitSize, v_litSize] at h1S h2L h3L h4S ⊢
    generalize compLitSize (prepareAuthM5RecvKC false S K_on opk mst x (Δ := Δ)) = l1 at h1S ⊢
    generalize compLitSize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)) = l2 at h2L ⊢
    generalize compLitSize (evalSlotTargetForgedPrimKC (Γ := drKeyTy :: Δd)
      (smMkSeed (v (.zero : Var (m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _)))
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))) = l3 at h3L ⊢
    generalize compLitSize (finishAuthM5RecvKC false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))) = l4 at h4S ⊢
    clear * - h1S h2L h3L h4S; omega

private theorem m5SlotRecvChalKC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5SlotRecvChalKC S K_on K_ro opk mst metaV x (Δ := Δ)).cost ≤
      154000 + K_on * 750 + min K_on S.N_dh * 28200 + K_ro * 650 ∧
    (m5SlotRecvChalKC S K_on K_ro opk mst metaV x (Δ := Δ)).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 ∧
    (m5SlotRecvChalKC S K_on K_ro opk mst metaV x (Δ := Δ)).queries mkPrimW mkWS ≤ min K_on S.N_dh * 26 + 18 ∧
    (m5SlotRecvChalKC S K_on K_ro opk mst metaV x (Δ := Δ)).size ≤
      7700 + 14 * bits K_on + 10 * bits (min K_on S.N_dh) + 6 * bits K_ro ∧
    compLitSize (m5SlotRecvChalKC S K_on K_ro opk mst metaV x (Δ := Δ)) ≤ 320 := by
  let Δp : List PT := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ
  let Δd : List PT := .opt drKeyTy :: m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp
  let Δt : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: .bool :: Δd
  have h1C := prepareAuthM5RecvKC_cost_le false S K_on opk mst x (Δ := Δ)
  have h1R := prepareAuthM5RecvKC_r64_eq false S K_on opk mst x (Δ := Δ)
  have h1P := prepareAuthM5RecvKC_prim_le false S K_on opk mst x (Δ := Δ)
  have h1S := prepareAuthM5RecvKC_size_le false S K_on opk mst x (Δ := Δ)
  rcases evalSlotRecvSchedPreKC_bounds K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp) with ⟨h2C, h2R, h2P, h2S, h2L⟩
  rcases evalSlotTargetForgedChalKC_bounds (Γ := drKeyTy :: Δd)
    (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _)) with ⟨h3C, h3R, h3P, h3S, h3L⟩
  have h4C := finishAuthM5RecvKC_cost_le false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4R := finishAuthM5RecvKC_r64_eq false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4P := finishAuthM5RecvKC_prim_le false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4S := finishAuthM5RecvKC_size_le false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have hSmp : (sampR64W tlPrfMk.hsmp : pqPrimIface.smp.Samp → ℕ) = sampR64W rfl := funext sampR64W_tlPrfMk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold m5SlotRecvChalKC; simp only [letV, bindV, caseOptV, cost_letC, cost_liftPrimComp, cost_boolOr,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, v_cost, Comp.cost, Expr.cost] at h1C h2C h3C h4C ⊢
    generalize (prepareAuthM5RecvKC false S K_on opk mst x (Δ := Δ)).cost = c1 at h1C ⊢
    generalize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).cost = c2 at h2C ⊢
    generalize (evalSlotTargetForgedChalKC (Γ := drKeyTy :: Δd)
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))).cost = c3 at h3C ⊢
    generalize (finishAuthM5RecvKC false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))).cost = c4 at h4C ⊢
    clear * - h1C h2C h3C h4C; omega
  · unfold m5SlotRecvChalKC
    have hLQ : ∀ {Γ' : List PT} {r' : PT} (c : Comp pqxdhOps pqPrimIface Γ' r'),
        (liftPrimComp (C := msgKeyPrfOracle) c).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) =
          c.queries (fun _ => 0) (sampR64W rfl) := fun c =>
      (liftPrimComp_queries (C := msgKeyPrfOracle) (fun _ => 0) (sampR64W tlPrfMk.hsmp) c).trans
        (congrArg (fun ws => c.queries (fun _ => 0) ws) hSmp)
    simp only [letV, bindV, caseOptV, queries_letC, Comp.queries, hLQ, h1R, h2R, h3R, h4R, Nat.zero_add, Nat.max_self]
  · unfold m5SlotRecvChalKC
    have hLP : ∀ {Γ' : List PT} {r' : PT} (c : Comp pqxdhOps pqPrimIface Γ' r'),
        (liftPrimComp (C := msgKeyPrfOracle) c).queries mkPrimW mkWS = c.queries primW primWS := fun c =>
      liftPrimComp_queries (C := msgKeyPrfOracle) mkPrimW mkWS c
    change (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).queries primW primWS ≤ 5 at h2P
    simp only [letV, bindV, caseOptV, queries_letC, Comp.queries, hLP] at h1P h2P h3P h4P ⊢
    generalize (prepareAuthM5RecvKC false S K_on opk mst x (Δ := Δ)).queries primW primWS = q1 at h1P ⊢
    generalize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).queries primW primWS = q2 at h2P ⊢
    generalize (evalSlotTargetForgedChalKC (Γ := drKeyTy :: Δd)
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))).queries mkPrimW mkWS = q3 at h3P ⊢
    generalize (finishAuthM5RecvKC false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))).queries primW primWS = q4 at h4P ⊢
    clear * - h1P h2P h3P h4P; omega
  · unfold m5SlotRecvChalKC; simp only [letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_size, smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, boolOr, Comp.size, Expr.size, v_size] at h1S h2S h3S h4S ⊢
    generalize (prepareAuthM5RecvKC false S K_on opk mst x (Δ := Δ)).size = s1 at h1S ⊢
    generalize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).size = s2 at h2S ⊢
    generalize (evalSlotTargetForgedChalKC (Γ := drKeyTy :: Δd)
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))).size = s3 at h3S ⊢
    generalize (finishAuthM5RecvKC false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))).size = s4 at h4S ⊢
    clear * - h1S h2S h3S h4S; omega
  · unfold m5SlotRecvChalKC; simp only [letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_litSize, smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, boolOr, compLitSize, exprLitSize, v_litSize] at h1S h2L h3L h4S ⊢
    generalize compLitSize (prepareAuthM5RecvKC false S K_on opk mst x (Δ := Δ)) = l1 at h1S ⊢
    generalize compLitSize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)) = l2 at h2L ⊢
    generalize compLitSize (evalSlotTargetForgedChalKC (Γ := drKeyTy :: Δd)
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))) = l3 at h3L ⊢
    generalize compLitSize (finishAuthM5RecvKC false S K_on (Δ := Δt) (.zero : Var Δt _) (v (.zero : Var
      (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))) = l4 at h4S ⊢
    clear * - h1S h2L h3L h4S; omega

/-! ## Section 3: Atomic Wrapper Bounds (Exported for `AuthM5KSlotHCost`) -/

theorem slotSyncMetaC_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (slotSyncMetaC (I := I) cap resE roBothE).cost ≤ 8500 * bits cap + 2070 + resE.cost + roBothE.cost := by
  unfold slotSyncMetaC
  have h := syncM5ShadowRespC_cost_le (I := I) cap
    (Γ := .prod (embedTy m5SlotResLegTy) roBothAvlTy :: Γ) (.fst (.fst .v0)) (.snd .v0)
  dsimp only [Expr.v0, Expr.v1] at h ⊢; simp only [Comp.cost, Expr.cost] at h ⊢; omega

theorem slotSyncMetaC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (slotSyncMetaC (I := I) cap resE roBothE).queries w ws = 0 := by
  simp [slotSyncMetaC, Comp.queries, syncM5ShadowRespC_queries_zero]

theorem slotSyncMetaC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (slotSyncMetaC (I := I) cap resE roBothE).size ≤ 3900 + 4 * bits (avlHeightCap cap) + resE.size + roBothE.size := by
  unfold slotSyncMetaC
  have h := syncM5ShadowRespC_size_le (I := I) cap
    (Γ := .prod (embedTy m5SlotResLegTy) roBothAvlTy :: Γ) (.fst (.fst .v0)) (.snd .v0)
  dsimp only [Expr.v0, Expr.v1] at h ⊢; simp only [Comp.size, Expr.size] at h ⊢; omega

theorem slotRoArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  unfold slotRoArmC
  have h := roM5ShadowArmC_cost_le A false cap (Γ := PB 192 :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  dsimp only [Expr.v0, Expr.v1, Expr.v2] at h ⊢; simp only [Comp.cost, Expr.cost] at h ⊢; omega

theorem slotRoArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).queries w (fun _ => 0) = 0 := by
  simp [slotRoArmC, Comp.queries, roM5ShadowArmC_queries_zero]

theorem slotRoArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).size ≤ 2400 + 2 * bits (avlHeightCap cap) := by
  unfold slotRoArmC
  have h := roM5ShadowArmC_size_le A false cap (Γ := PB 192 :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  dsimp only [Expr.v0, Expr.v1, Expr.v2] at h ⊢; simp only [Comp.size, Expr.size] at h ⊢; omega

theorem slotRoRootArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  unfold slotRoRootArmC
  have hT := isTargetB2RootKeyAtomE_cost_le (Γ := .prod (PB 32)
      (PB 32) :: m5SlotShadowStTy :: Γ) (slotTargetKeyAtomE .v1) (.fst .v0)
  have hR := roRootM5ShadowArmC_cost_le A false cap (Γ := .prod (PB 32) (PB 32) :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  have hBits := _root_.ReductionDsl.one_le_bits cap
  dsimp only [slotTargetKeyAtomE, slotSetHaltedAtomE, slotConsNonB2AtomE, aNoneAtomicE,
    Expr.v0, Expr.v1, Expr.v2] at hT hR ⊢
  simp only [Comp.cost, Expr.cost] at hT hR ⊢; omega

theorem slotRoRootArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).queries w (fun _ => 0) = 0 := by
  simp [slotRoRootArmC, Comp.queries, roRootM5ShadowArmC_queries_zero]

theorem slotRoRootArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).size ≤ 2600 + 2 * bits (avlHeightCap cap) := by
  unfold slotRoRootArmC
  have hT := isTargetB2RootKeyAtomE_size_le (Γ := .prod (PB 32)
      (PB 32) :: m5SlotShadowStTy :: Γ) (slotTargetKeyAtomE .v1) (.fst .v0)
  have hR := roRootM5ShadowArmC_size_le A false cap (Γ := .prod (PB 32) (PB 32) :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  dsimp only [slotTargetKeyAtomE, slotSetHaltedAtomE, slotConsNonB2AtomE, aNoneAtomicE,
    Expr.v0, Expr.v1, Expr.v2] at hT hR ⊢
  simp only [Comp.size, Expr.size] at hT hR ⊢; omega

theorem slotBaseArmPrimC_bounds {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {B R Q S0 L0 : ℕ}
    (hc : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).cost ≤ B)
    (hr : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries (fun _ => 0) (sampR64W rfl) ≤ R)
    (hq : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hs : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).size ≤ S0 ∧
      compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)) ≤ L0) :
    (slotBaseArmPrimC step (Γ := Γ)).cost ≤ (3 * B + 78 * R + 80) / 2 ∧
    (slotBaseArmPrimC step (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (slotBaseArmPrimC step (Γ := Γ)).size ≤ 10 * S0 + L0 + 160 := by
  let body := letV (I := pqPrimIface) (Γ := [.prod authM5StateTy arg])
    (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  refine ⟨?_, ?_, ?_⟩
  · unfold slotBaseArmPrimC
    have hm := liftM5Comp1_cost_two_mul_le tlAuthPrim body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst
        (.fst .v1)) .v0)
    simp only [body, letV, cost_letC, queries_letC, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hm ⊢; omega
  · unfold slotBaseArmPrimC
    have hm := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
      tlAuthPrim_primW body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
    simp only [body, letV, queries_letC, Comp.queries, Nat.add_zero] at hm ⊢; exact le_trans hm hq
  · unfold slotBaseArmPrimC
    have hm := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
    simp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2] at hm ⊢; omega

theorem slotBaseArmChalC_bounds {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {B R Q S0 L0 : ℕ}
    (hc : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).cost ≤ B)
    (hr : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries (fun _ => 0) (sampR64W rfl) ≤ R)
    (hq : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hs : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).size ≤ S0 ∧
      compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)) ≤ L0) :
    (slotBaseArmChalC step (Γ := Γ)).cost ≤ (3 * B + 78 * R + 80) / 2 ∧
    (slotBaseArmChalC step (Γ := Γ)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (slotBaseArmChalC step (Γ := Γ)).size ≤ 10 * S0 + L0 + 180 := by
  let body := letV (I := pqPrimIface) (Γ := [.prod authM5StateTy arg])
    (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  have hSmp : (sampR64W tlPrfMk.hsmp : pqPrimIface.smp.Samp → ℕ) = sampR64W rfl := funext sampR64W_tlPrfMk
  refine ⟨?_, ?_, ?_⟩
  · have hm := liftM5PrimChal1_cost_two_mul_le tlPrfMk body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst
        (.fst .v1)) .v0)
    have hc' : body.cost ≤ B + 8 := by simp only [body, letV, cost_letC, Expr.cost]; omega
    have hr' : body.queries (fun _ => 0) (sampR64W rfl) ≤ R := by simp only [body, letV, queries_letC]; exact hr
    rw [hSmp] at hm
    have hEq : (slotBaseArmChalC step (Γ := Γ)).cost =
        (liftM5PrimChal1 tlPrfMk body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)).cost +
          (Expr.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2)) :
            Expr pqAtomicOps (embedTy RSM5 :: embedTy arg :: m5SlotShadowStTy :: Γ) _).cost + 2 := rfl
    rw [hEq]; simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hm ⊢; omega
  · have hm := liftM5PrimChal1_queries_le tlPrfMk mkPrimW mkWS authChalIfacePrimQueryWeight
      tlPrfMk_mkPrimW body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
    have hEq : (slotBaseArmChalC step (Γ := Γ)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight =
        (liftM5PrimChal1 tlPrfMk body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ)
          (.pair (.fst (.fst .v1)) .v0)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight := by
      change _ + 0 = _; exact Nat.add_zero _
    rw [hEq]; exact hm.trans (by change body.queries primW primWS ≤ Q; simp only [body, letV, queries_letC]; exact hq)
  · have hm := liftM5PrimChal1_size_le tlPrfMk tlPrfMk_sizeLe body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair
        (.fst (.fst .v1)) .v0)
    have hEq : (slotBaseArmChalC step (Γ := Γ)).size =
        (liftM5PrimChal1 tlPrfMk body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)).size +
          (Expr.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2)) :
            Expr pqAtomicOps (embedTy RSM5 :: embedTy arg :: m5SlotShadowStTy :: Γ) _).size + 2 := rfl
    rw [hEq]
    have hs' : body.size ≤ S0 + 14 ∧ compLitSize body ≤ L0 := by
      simp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize]; omega
    simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hm ⊢; omega

/-! ## Section 4: Generic Slot-Handler & Program Bounds -/

private theorem slotHandle_all_bounds {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (w : A.toIface.Tag → ℕ) (S : Setup) (F : AuthKindFuels) (Qmax : ℕ)
    {a1 a2 : Comp pqAtomicOps A.toIface [.nat, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy)}
    {a3 : Comp pqAtomicOps A.toIface [.prod .nat .nat, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy)}
    {a4 : Comp pqAtomicOps A.toIface [.prod .nat (.prod .nat .nat), m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy)}
    {a5 a6 : Comp pqAtomicOps A.toIface [authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy)}
    {a7 a8 : Comp pqAtomicOps A.toIface [authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy)}
    {a12 : Comp pqAtomicOps A.toIface [PB 32, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy)}
    (h1C : a1.cost ≤ 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
    (h2C : a2.cost ≤ 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
    (h3C : a3.cost ≤ 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
    (h4C : a4.cost ≤ 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
    (h5C : a5.cost ≤ 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
    (h6C : a6.cost ≤ 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
    (h7C : a7.cost ≤ 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
    (h8C : a8.cost ≤ 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
    (h12C : a12.cost ≤ 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
    (h1Q : a1.queries w samplerZeroQueryWeight ≤ Qmax) (h2Q : a2.queries w samplerZeroQueryWeight ≤ Qmax)
    (h3Q : a3.queries w samplerZeroQueryWeight ≤ Qmax) (h4Q : a4.queries w samplerZeroQueryWeight ≤ Qmax)
    (h5Q : a5.queries w samplerZeroQueryWeight ≤ Qmax) (h6Q : a6.queries w samplerZeroQueryWeight ≤ Qmax)
    (h7Q : a7.queries w samplerZeroQueryWeight ≤ Qmax) (h8Q : a8.queries w samplerZeroQueryWeight ≤ Qmax)
    (h12Q : a12.queries w samplerZeroQueryWeight ≤ Qmax)
    (hS : a1.size + a2.size + a3.size + a4.size + a5.size + a6.size + a7.size + a8.size + a12.size ≤
      284800 + 500 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 160 * bits F.K_ro + 16 * bits (avlHeightCap F.K_cap)) :
    let hdl : Comp pqAtomicOps A.toIface [m5SlotShadowStTy,
        (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy) :=
      .ite (slotHaltedAtomE .v0) (.ret (.pair aNoneAtomicE .v0))
        (AuthCoreK.dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8
          (slotRoArmC A F.K_cap) (slotRoRootArmC A F.K_cap) (.ret (.pair aNoneAtomicE .v1)) a12)
    (∀ s q, authQueryKind q = 1 → hdl.costAt (.cons s (.cons
        ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1650) ∧
    (∀ s q, authQueryKind q = 0 → hdl.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)) ∧
    hdl.cost ≤ 232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    hdl.queries w samplerZeroQueryWeight ≤ Qmax ∧
    hdl.size ≤ 290000 + 500 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 160 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap) := by
  intro hdl
  have hRoC := slotRoArmC_cost_le A F.K_cap (Γ := [(authCodec S).Q])
  have hRoRC := slotRoRootArmC_cost_le A F.K_cap (Γ := [(authCodec S).Q])
  have hRevC : (Comp.ret (O := pqAtomicOps) (I := A.toIface)
      (.pair aNoneAtomicE (Expr.v1 : Expr pqAtomicOps [.unit, m5SlotShadowStTy, (authCodec S).Q] m5SlotShadowStTy))).cost ≤ 20 := by
    simp [aNoneAtomicE, Comp.cost, Expr.cost, Expr.v1]
  have hHaltC : (Comp.ret (O := pqAtomicOps) (I := A.toIface)
      (.pair aNoneAtomicE (Expr.v0 : Expr pqAtomicOps [m5SlotShadowStTy, (authCodec S).Q] m5SlotShadowStTy))).cost ≤ 20 := by
    simp [aNoneAtomicE, Comp.cost, Expr.cost, Expr.v0]
  have hCondC : (slotHaltedAtomE (Γ := [m5SlotShadowStTy, (authCodec S).Q]) .v0).cost = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s q hk; dsimp only [hdl]; simp only [Comp.costAt]
    have hC : (slotHaltedAtomE (Γ := [m5SlotShadowStTy, (authCodec S).Q]) .v0).costAt (.cons s (.cons
        ((authCodec S).qenc q) .nil)) = 3 := rfl
    rw [hC]; split_ifs
    · simp only [aNoneAtomicE, Expr.costAt, Expr.v0]; omega
    · refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left
        (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
          (B₁ := 4420 * bits F.K_cap + 1570) hk hRoC hRoRC) _) _) (by omega)
  · intro s q hk; dsimp only [hdl]; simp only [Comp.costAt]
    have hC : (slotHaltedAtomE (Γ := [m5SlotShadowStTy, (authCodec S).Q]) .v0).costAt (.cons s (.cons
        ((authCodec S).qenc q) .nil)) = 3 := rfl
    rw [hC]; split_ifs
    · simp only [aNoneAtomicE, Expr.costAt, Expr.v0]; omega
    · refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left
        (dispatchAuthQ_v1_costAt_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
          (B₀ := 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
          hk h1C h2C h3C h4C h5C h6C h7C h8C (hRevC.trans (by omega)) h12C) _) _) (by omega)
  · dsimp only [hdl]
    have hDisp := dispatchAuthQ_cost_le (I := A.toIface)
      (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStTy, (authCodec S).Q] authQueryAtomicTy)
      a1 a2 a3 a4 a5 a6 a7 a8 (slotRoArmC A F.K_cap) (slotRoRootArmC A F.K_cap) (.ret (.pair aNoneAtomicE .v1)) a12
      (B := 231500 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2085))
      h1C h2C h3C h4C h5C h6C h7C h8C (hRoC.trans (by omega)) (hRoRC.trans (by omega)) (hRevC.trans (by omega)) h12C
    dsimp only [Expr.v1, Expr.cost] at hDisp
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hCondC.le (Nat.max_le.mpr ⟨hHaltC.trans (by omega), hDisp⟩)) 1) (by omega)
  · dsimp only [hdl]; simp only [Comp.queries, Nat.zero_max]
    exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h1Q h2Q h3Q h4Q h5Q h6Q h7Q h8Q
      ((slotRoArmC_queries_zero A w F.K_cap (Γ := [(authCodec S).Q])).le.trans (Nat.zero_le _))
      ((slotRoRootArmC_queries_zero A w F.K_cap (Γ := [(authCodec S).Q])).le.trans (Nat.zero_le _))
      (by simp [Comp.queries]) h12Q
  · dsimp only [hdl]
    have hD := dispatchAuthQ_size_le (I := A.toIface)
      (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStTy, (authCodec S).Q] authQueryAtomicTy)
      a1 a2 a3 a4 a5 a6 a7 a8 (slotRoArmC A F.K_cap) (slotRoRootArmC A F.K_cap) (.ret (.pair aNoneAtomicE .v1)) a12
    have hRoS := slotRoArmC_size_le A F.K_cap (Γ := [(authCodec S).Q])
    have hRoRS := slotRoRootArmC_size_le A F.K_cap (Γ := [(authCodec S).Q])
    have hRevS : (Comp.ret (O := pqAtomicOps) (I := A.toIface)
        (.pair aNoneAtomicE (Expr.v1 : Expr pqAtomicOps [.unit, m5SlotShadowStTy, (authCodec S).Q] m5SlotShadowStTy))).size ≤ 20 := by
      simp [aNoneAtomicE, Comp.size, Expr.size, Expr.v1]
    have hHaltS : (Comp.ret (O := pqAtomicOps) (I := A.toIface)
        (.pair aNoneAtomicE (Expr.v0 : Expr pqAtomicOps [m5SlotShadowStTy, (authCodec S).Q] m5SlotShadowStTy))).size ≤ 20 := by
      simp [aNoneAtomicE, Comp.size, Expr.size, Expr.v0]
    have hCondS : (slotHaltedAtomE (Γ := [m5SlotShadowStTy, (authCodec S).Q]) .v0).size = 3 := rfl
    change (slotHaltedAtomE .v0).size + (Comp.ret _).size + (AuthCoreK.dispatchAuthQ .v1 _ _ _ _ _ _ _ _ _ _ _ _).size + 1 ≤ _
    have hD' : (AuthCoreK.dispatchAuthQ (I := A.toIface)
        (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStTy, (authCodec S).Q] authQueryAtomicTy)
        a1 a2 a3 a4 a5 a6 a7 a8 (slotRoArmC A F.K_cap) (slotRoRootArmC A F.K_cap) (.ret
            (.pair aNoneAtomicE .v1)) a12).size ≤
        1 + a1.size + a2.size + a3.size + a4.size + a5.size + a6.size + a7.size + a8.size +
          (slotRoArmC A F.K_cap).size + (slotRoRootArmC A F.K_cap).size +
          (Comp.ret (O := pqAtomicOps) (I := A.toIface) (.pair aNoneAtomicE (Expr.v1 : Expr pqAtomicOps [.unit,
              m5SlotShadowStTy, (authCodec S).Q] m5SlotShadowStTy))).size +
          a12.size + 21 := hD
    rw [hCondS]
    have hRoAll : (slotRoArmC A F.K_cap (Γ := [(authCodec S).Q])).size + (slotRoRootArmC A F.K_cap
        (Γ := [(authCodec S).Q])).size +
        (Comp.ret (O := pqAtomicOps) (I := A.toIface) (.pair aNoneAtomicE (Expr.v1 : Expr pqAtomicOps [.unit,
            m5SlotShadowStTy, (authCodec S).Q] m5SlotShadowStTy))).size ≤
        5020 + 4 * bits (avlHeightCap F.K_cap) := by omega
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hHaltS 3) hD') 1) (by omega)

private theorem slotProg_totalCost_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (hU : I.uCost = 1) (S : Setup) (b : QueryBudget) {rIn aIn aOut out : Ty pqAtomicSig}
    (P : CostedReduction pqAtomicOps I (_root_.SignalPqxdh.authSpec S) (authCodec S) rIn aIn aOut out)
    (hInit : P.init.cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot)
    (hHandle : P.handle.cost ≤
      232000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
        42300 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        975 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100))
    (hFin : P.finish.cost ≤ 10) :
    P.totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hU, hCodec, Nat.max_eq_right (by omega)]
  have hStep : P.handle.cost + 32 ≤ 259632 + 24407 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * (P.handle.cost + 32) ≤
      259632 * b.q_total + 24407 * b.q_total ^ 2 + 32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * (P.handle.cost + 32)
      _ ≤ b.q_total * (259632 + 24407 * b.q_total + 32768 * min b.q_total S.N_dh) := Nat.mul_le_mul_left b.q_total hStep
      _ = 259632 * b.q_total + 24407 * b.q_total ^ 2 + 32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  clear hHandle hStep hKon hKro hKdh hMdQ hCap hCodec
  refine le_trans ?_ (stepCostBudget_ge_lead S b); omega

private theorem slotProg_costByKind_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (hU : I.uCost = 1) (S : Setup) (b : QueryBudget) {rIn aIn aOut out : Ty pqAtomicSig}
    (P : CostedReduction pqAtomicOps I (_root_.SignalPqxdh.authSpec S) (authCodec S) rIn aIn aOut out)
    (hInit : P.init.cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot)
    (hK0 : ∀ s q, authQueryKind q = 0 → P.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      232000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
        42300 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        975 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100))
    (hK1 : ∀ s q, authQueryKind q = 1 → P.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1650)
    (hFin : P.finish.cost ≤ 10) :
    P.CostBoundedByKind authQueryKind (authKindCounts b) (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine costBoundedByKind_fin2_of_armCosts P authQueryKind (authKindCounts b) hK0 hK1 ?_
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) + F.M_on * (8500 * bits F.K_cap + 2100) ≤
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
    avl_split_budget_le F.M_on F.M_off
  have hQ0 : authKindCounts b 0 = F.M_on := rfl
  have hQ1 : authKindCounts b 1 = F.M_off := rfl
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hQ0, hQ1, hU, hCodec, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega), hKdh, hKon]
  have hOn : F.M_on * (232000 + 5400 * F.M_on + 42300 * F.M_dh + 975 * F.K_ro +
        (8500 * bits F.K_cap + 2100) + 32) ≤
      F.M_on * (232032 + 15907 * F.M_on + 32768 * F.M_dh + 975 * F.M_off + (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤ F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by omega)
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
  change P.init.cost + _ + _ + P.finish.cost ≤
    498016 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 2 ^ 13 * F.M_off * F.M_on +
      2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  nlinarith

/-! ## Section 5: `prfCkRecv1KeyKindProg` Resource Bounds -/

theorem prfCkRecvKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot := by
  have hc : (prfCkRecvInitLegC S b).cost ≤ 90 + bits (min b.q_total S.N_recv_tot) := by
    simp only [prfCkRecvInitLegC, bindV, emptyAuthM5StateE, emptyM5SlotMetaE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
      cost_samplePrim, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      v_cost, Comp.cost, Expr.cost, bits_0]; omega
  have hr64 : (prfCkRecvInitLegC S b).queries (fun _ => 0) (sampR64W tlAuthPrim.hsmp) = 0 := by
    simp [prfCkRecvInitLegC, bindV, samplePrim, Comp.queries, sampR64W_tlAuthPrim, r64W]
  have hlog : bits (min b.q_total S.N_recv_tot) ≤ Nat.log 2 S.N_sess_tot + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right ((Nat.min_le_right _ _).trans (by unfold Setup.N_sess_tot; omega))) 1
  have hm := mapComp_cost_two_mul_le tlAuthPrim (prfCkRecvInitLegC S b)
  have he := emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod authM5StateTy m5SlotMetaTy), .prod (PB 32) (PB 32)])
  unfold prfCkRecvKindInitC; simp only [Comp.cost, Expr.cost, Expr.v0]; omega

theorem prfCkRecvKindInitC_queries_prim_eq (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have hm := mapComp_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight tlAuthPrim_primW (prfCkRecvInitLegC S b)
  have hq : (prfCkRecvInitLegC S b).queries primW primWS = 0 := by
    simp [prfCkRecvInitLegC, bindV, Comp.queries, samplePrim_prim_eq]
  unfold prfCkRecvKindInitC; simp only [Comp.queries, Nat.add_zero]
  exact Nat.le_zero.mp (hm.trans (by omega))

theorem prfCkRecvKindInitC_size_le (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_recv_tot) := by
  have hs : (prfCkRecvInitLegC S b).size ≤ 120 + 2 * bits (min b.q_total S.N_recv_tot) := by
    simp only [prfCkRecvInitLegC, bindV, emptyAuthM5StateE, emptyM5SlotMetaE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
      samplePrim, Comp.size, Expr.size, v_size, bits_0]; omega
  have hl : compLitSize (prfCkRecvInitLegC S b) = 0 := by
    simp [prfCkRecvInitLegC, bindV, emptyAuthM5StateE, emptyM5SlotMetaE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
      samplePrim, compLitSize, exprLitSize, v_litSize]
  have hm := mapComp_size_le tlAuthPrim tlAuthPrim_sizeLe (prfCkRecvInitLegC S b)
  have he := emptyRoBothAvlE_size_le (Γ := [embedTy (.prod authM5StateTy m5SlotMetaTy), .prod (PB 32) (PB 32)])
  unfold prfCkRecvKindInitC; simp only [Comp.size, Expr.size, Expr.v0]; omega

theorem prfCkRecvKindFinishC_cost_le : prfCkRecvKindFinishC.cost ≤ 10 := by
  simp [prfCkRecvKindFinishC, slotForgedAtomE, Comp.cost, Expr.cost, Expr.v0]
theorem prfCkRecvKindFinishC_queries_eq :
    prfCkRecvKindFinishC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := rfl
theorem prfCkRecvKindFinishC_size_le : prfCkRecvKindFinishC.size ≤ 10 := by
  simp [prfCkRecvKindFinishC, slotForgedAtomE, Comp.size, Expr.size, Expr.v0]

private theorem slotSyncBind_bounds {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (w : A.toIface.Tag → ℕ) (S : Setup) (F : AuthKindFuels) {qT : Ty pqAtomicSig}
    (body : Comp pqAtomicOps A.toIface [qT, m5SlotShadowStTy, (authCodec S).Q] (embedTy m5SlotResLegTy))
    {BC BQ BS : ℕ}
    (hC : body.cost ≤ BC) (hQ : body.queries w samplerZeroQueryWeight ≤ BQ) (hS : body.size ≤ BS) :
    (Comp.bind body (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))).cost ≤ BC + (8500 * bits F.K_cap + 2085) ∧
    (Comp.bind body (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))).queries w samplerZeroQueryWeight ≤ BQ ∧
    (Comp.bind body (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))).size ≤ BS + (3915 + 4 * bits (avlHeightCap F.K_cap)) := by
  have hyC := slotSyncMetaC_cost_le (I := A.toIface) F.K_cap (Γ := [embedTy m5SlotResLegTy, qT, m5SlotShadowStTy, (authCodec S).Q]) .v0 (.snd (.fst .v2))
  have hyQ := slotSyncMetaC_queries_zero (I := A.toIface) w samplerZeroQueryWeight F.K_cap (Γ := [embedTy m5SlotResLegTy, qT, m5SlotShadowStTy, (authCodec S).Q]) .v0 (.snd (.fst .v2))
  have hyS := slotSyncMetaC_size_le (I := A.toIface) F.K_cap (Γ := [embedTy m5SlotResLegTy, qT, m5SlotShadowStTy,
      (authCodec S).Q]) .v0 (.snd (.fst .v2))
  simp only [Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0, Expr.v2] at hyC hyQ hyS ⊢
  exact ⟨by omega, by omega, by omega⟩

private theorem ckRecvKindHandleC_all (S : Setup) (F : AuthKindFuels) :
    (∀ s q, authQueryKind q = 1 → (prfCkRecvKindHandleC S F).costAt (.cons s (.cons
        ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1650) ∧
    (∀ s q, authQueryKind q = 0 → (prfCkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)) ∧
    (prfCkRecvKindHandleC S F).cost ≤ 232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (prfCkRecvKindHandleC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 26 + 19 ∧
    (prfCkRecvKindHandleC S F).size ≤ 290000 + 500 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 160 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap) := by
  rcases slotBaseArmPrimC_bounds (fun mst u => m5InitPrin1KeyB false F.K_on mst u) (m5InitPrin1KeyB_cost_le false F.K_on _ _) (by rw [m5InitPrin1KeyB_r64_eq]) (m5InitPrin1KeyB_prim_le false F.K_on _ _) (m5InitPrin1KeyB_size_le false F.K_on _ _) (Γ := [(authCodec S).Q]) with ⟨h1C, h1Q, h1S⟩
  rcases slotBaseArmPrimC_bounds (fun mst u => m5CorruptB false F.K_on mst u) (m5CorruptB_cost_le false F.K_on _ _) (by rw [m5CorruptB_r64_eq]) (m5CorruptB_prim_eq false F.K_on _ _).le (m5CorruptB_size_le false F.K_on _ _) (Γ := [(authCodec S).Q]) with ⟨h2C, h2Q, h2S⟩
  rcases slotBaseArmPrimC_bounds (fun mst x => m5GenSpkB false F.K_on mst x) (m5GenSpkB_cost_le false F.K_on _ _) (m5GenSpkB_r64_le false F.K_on _ _) (m5GenSpkB_prim_le false F.K_on _ _) (m5GenSpkB_size_le false F.K_on _ _) (Γ := [(authCodec S).Q]) with ⟨h3C, h3Q, h3S⟩
  rcases slotBaseArmPrimC_bounds (fun mst x => m5GenOpkB false F.K_on mst x) (m5GenOpkB_cost_le false F.K_on _ _) (by rw [m5GenOpkB_r64_eq]) (m5GenOpkB_prim_le false F.K_on _ _) (m5GenOpkB_size_le false F.K_on _ _) (Γ := [(authCodec S).Q]) with ⟨h4C, h4Q, h4S⟩
  rcases slotBaseArmPrimC_bounds (fun mst sk => m5RegisterB false mst sk) (m5RegisterB_cost_le false _ _) (by rw [m5RegisterB_r64_eq]) (m5RegisterB_prim_le false _ _) (m5RegisterB_size_le false _ _) (Γ := [(authCodec S).Q]) with ⟨h12C, h12Q, h12S⟩
  have hSend (opk : Bool) :=
    let ⟨hc, hr, hp, hs, hl⟩ := m5SlotSendKC_bounds S F.K_on F.K_ro opk
      (Δ := [sendQTy, m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) sendQTy])
      (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) sendQTy] _)
      (.zero : Var [m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) sendQTy] _)
      (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) sendQTy] _)
    let arg : Expr pqAtomicOps [authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q] _ := .pair (.pair (.fst
        (.fst .v1)) (.snd .v1)) .v0
    let hmC := liftM5Comp1_cost_two_mul_le tlAuthPrim (m5SlotSendClosedKC S F.K_on F.K_ro opk) arg
    let hmQ := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight tlAuthPrim_primW (m5SlotSendClosedKC S F.K_on F.K_ro opk) arg
    let hmS := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (m5SlotSendClosedKC S F.K_on F.K_ro opk) arg
    slotSyncBind_bounds aiAuthPrim authPrimIfacePrimQueryWeight S F (liftM5Comp1 tlAuthPrim
        (m5SlotSendClosedKC S F.K_on F.K_ro opk) arg)
      (BC := 197000 + 5400 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro)
      (BQ := min F.K_on S.N_dh * 20 + 18)
      (BS := 44085 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
      (by simp only [m5SlotSendClosedKC, letV, cost_letC, queries_letC, arg, Expr.cost, Expr.v0, Expr.v1] at hmC hc hr ⊢; omega)
      (by simp only [m5SlotSendClosedKC, letV, queries_letC, samplerZeroQueryWeight_eq] at hmQ hp ⊢; omega)
      (hmS.trans (by simp only [m5SlotSendClosedKC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize, arg, Expr.v0, Expr.v1] at hs hl ⊢; omega))
  have hRecv (opk : Bool) :=
    let ⟨hc, hr, hp, hs, hl⟩ := m5SlotRecvPrimKC_bounds S F.K_on F.K_ro opk
      (Δ := [recvQTy, m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) recvQTy])
      (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) recvQTy] _)
      (.zero : Var [m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) recvQTy] _)
      (.zero : Var [recvQTy, m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) recvQTy] _)
    let arg : Expr pqAtomicOps [authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q] _ := .pair (.pair (.fst
        (.fst .v1)) (.snd .v1)) .v0
    let hmC := liftM5Comp1_cost_two_mul_le tlAuthPrim (m5SlotRecvPrimClosedKC S F.K_on F.K_ro opk) arg
    let hmQ := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight tlAuthPrim_primW (m5SlotRecvPrimClosedKC S F.K_on F.K_ro opk) arg
    let hmS := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (m5SlotRecvPrimClosedKC S F.K_on F.K_ro opk) arg
    slotSyncBind_bounds aiAuthPrim authPrimIfacePrimQueryWeight S F (liftM5Comp1 tlAuthPrim
        (m5SlotRecvPrimClosedKC S F.K_on F.K_ro opk) arg)
      (BC := 231500 + 1125 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro)
      (BQ := min F.K_on S.N_dh * 26 + 19)
      (BS := 78085 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 60 * bits F.K_ro)
      (by simp only [m5SlotRecvPrimClosedKC, letV, cost_letC, queries_letC, arg, Expr.cost, Expr.v0, Expr.v1] at hmC hc hr ⊢; omega)
      (by simp only [m5SlotRecvPrimClosedKC, letV, queries_letC, samplerZeroQueryWeight_eq] at hmQ hp ⊢; omega)
      (by simp only [m5SlotRecvPrimClosedKC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize, arg, Expr.v0, Expr.v1] at hmS hs hl ⊢; omega)
  rcases hSend true with ⟨hSTC, hSTQ, hSTS⟩; rcases hSend false with ⟨hSFC, hSFQ, hSFS⟩
  rcases hRecv true with ⟨hRTC, hRTQ, hRTS⟩; rcases hRecv false with ⟨hRFC, hRFQ, hRFS⟩
  unfold prfCkRecvKindHandleC; dsimp only
  exact slotHandle_all_bounds aiAuthPrim authPrimIfacePrimQueryWeight S F (min F.K_on S.N_dh * 26 + 19)
    (h1C.trans (by omega)) (h2C.trans (by omega)) (h3C.trans (by omega)) (h4C.trans (by omega))
    (hSTC.trans (by omega)) (hSFC.trans (by omega)) (hRTC.trans (by omega)) (hRFC.trans (by omega)) (h12C.trans (by omega))
    (h1Q.trans (by omega)) (h2Q.trans (by omega)) (h3Q.trans (by omega)) (h4Q.trans (by omega))
    (hSTQ.trans (by omega)) (hSFQ.trans (by omega)) (hRTQ.trans (by omega)) (hRFQ.trans (by omega)) (h12Q.trans (by omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1S h2S) h3S) h4S) hSTS) hSFS) hRTS) hRFS) h12S) (by omega))

theorem prfCkRecvKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5SlotShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (prfCkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1650 :=
  (ckRecvKindHandleC_all S F).1 s q hk

theorem prfCkRecvKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5SlotShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (prfCkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  (ckRecvKindHandleC_all S F).2.1 s q hk

theorem prfCkRecvKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfCkRecvKindHandleC S F).cost ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  (ckRecvKindHandleC_all S F).2.2.1

theorem prfCkRecvKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfCkRecvKindHandleC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 26 + 19 :=
  (ckRecvKindHandleC_all S F).2.2.2.1

theorem prfCkRecv1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_slot_size_bits S b with ⟨hkon, hkro, hrecv, hmdh, havl⟩
  have hInit := prfCkRecvKindInitC_size_le S b
  have hHandle := (ckRecvKindHandleC_all S (AuthKindFuels.ofBudget S b)).2.2.2.2
  have hFin := prfCkRecvKindFinishC_size_le
  refine atomicSize_le_budget (C₀ := 295000) (C₁ := 1200) S b (by decide) (by decide) ?_
  change (prfCkRecvKindInitC S b).size + (prfCkRecvKindHandleC S
      (AuthKindFuels.ofBudget S b)).size + prfCkRecvKindFinishC.size ≤ _
  omega

theorem prfCkRecv1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  slotProg_totalCost_le_of rfl S b (prfCkRecv1KeyKindProg S b)
    (prfCkRecvKindInitC_cost_le S b) (prfCkRecvKindHandleC_cost_le S _) prfCkRecvKindFinishC_cost_le

theorem prfCkRecv1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  have hI := prfCkRecvKindInitC_queries_prim_eq S b
  have hH := prfCkRecvKindHandleC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hF := prfCkRecvKindFinishC_queries_eq
  have hMin : min (AuthKindFuels.ofBudget S b).K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  dsimp only [prfCkRecv1KeyKindProg, CostedReduction.totalQueries]; unfold primQueryBudget; nlinarith

theorem prfCkRecv1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfCkRecv1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    one_le_pqAuthPrimIface_qCost one_le_pqAtomicSamplers_sCost S b ℓ (prfCkRecv1KeyKindProg S b)
    (prfCkRecv1KeyKindProg_totalCost_le_stepCostBudget S b) (prfCkRecv1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (prfCkRecv1KeyKindProg_fix S b)

theorem prfCkRecv1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  slotProg_costByKind_of rfl S b (prfCkRecv1KeyKindProg S b)
    (prfCkRecvKindInitC_cost_le S b) (prfCkRecvKindHandleC_costAt_kind0_le S _)
    (prfCkRecvKindHandleC_costAt_kind1_le S _) prfCkRecvKindFinishC_cost_le

/-! ## Section 6: `prfMkRecv1KeyKindProg` Resource Bounds -/

theorem prfMkRecvKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot := by
  have hc : (prfMkRecvInitLegC S b).cost ≤ 120 + bits (min b.q_total S.N_recv_tot) := by
    simp only [prfMkRecvInitLegC, bindV, emptyAuthM5StateE, emptyM5SlotMetaE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
      cost_sampleChal, cost_litB, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      v_cost, Comp.cost, Expr.cost, bits_0, PNat.val_ofNat, List.length_nil]; omega
  have hr64 : (prfMkRecvInitLegC S b).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 := by
    simp [prfMkRecvInitLegC, bindV, sampleChal, Comp.queries, sampR64W_tlPrfMk, r64W]
  have hlog : bits (min b.q_total S.N_recv_tot) ≤ Nat.log 2 S.N_sess_tot + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right ((Nat.min_le_right _ _).trans (by unfold Setup.N_sess_tot; omega))) 1
  have hm := mapComp_cost_two_mul_le tlPrfMk (prfMkRecvInitLegC S b)
  have hhm : (mapComp tlPrfMk (prfMkRecvInitLegC S b)).cost ≤ 200 + 2 * Nat.log 2 S.N_sess_tot := by omega
  have he := emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod authM5StateTy m5SlotMetaTy), .unit])
  unfold prfMkRecvKindInitC; simp only [Comp.cost, Expr.cost, Expr.v0]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hhm _) 1) (by omega)

theorem prfMkRecvKindInitC_queries_prim_eq (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have hm := mapComp_queries_le tlPrfMk mkPrimW mkWS authChalIfacePrimQueryWeight tlPrfMk_mkPrimW (prfMkRecvInitLegC S b)
  have hq : (prfMkRecvInitLegC S b).queries mkPrimW mkWS = 0 := by
    simp [prfMkRecvInitLegC, bindV, sampleChal, Comp.queries, mkWS]
  unfold prfMkRecvKindInitC; simp only [Comp.queries, Nat.add_zero]
  exact Nat.le_zero.mp (hm.trans (by omega))

theorem prfMkRecvKindInitC_size_le (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_recv_tot) := by
  have hs : (prfMkRecvInitLegC S b).size ≤ 120 + 2 * bits (min b.q_total S.N_recv_tot) := by
    simp only [prfMkRecvInitLegC, bindV, emptyAuthM5StateE, emptyM5SlotMetaE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
      sampleChal, litB, Comp.size, Expr.size, v_size, bits_0]
    simp only [pqxdhOps, _root_.ReductionDsl.Ops.sum, _root_.SignalPqxdh.LegacyCosted.pqBytesOps, Sum.elim_inl]; omega
  have hl : compLitSize (prfMkRecvInitLegC S b) = 0 := by
    simp [prfMkRecvInitLegC, bindV, emptyAuthM5StateE, emptyM5SlotMetaE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
      sampleChal, litB, compLitSize, exprLitSize, pqOpLitSize, v_litSize]
  have hm := mapComp_size_le tlPrfMk tlPrfMk_sizeLe (prfMkRecvInitLegC S b)
  have hhm : (mapComp tlPrfMk (prfMkRecvInitLegC S b)).size ≤ 1200 + 20 * bits (min b.q_total S.N_recv_tot) := by omega
  have he := emptyRoBothAvlE_size_le (Γ := [embedTy (.prod authM5StateTy m5SlotMetaTy), .unit])
  unfold prfMkRecvKindInitC; simp only [Comp.size, Expr.size, Expr.v0]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hhm _) 1) (by omega)

theorem prfMkRecvKindFinishC_cost_le : prfMkRecvKindFinishC.cost ≤ 10 := by
  simp [prfMkRecvKindFinishC, slotForgedAtomE, Comp.cost, Expr.cost, Expr.v0]
theorem prfMkRecvKindFinishC_queries_eq :
    prfMkRecvKindFinishC.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := rfl
theorem prfMkRecvKindFinishC_size_le : prfMkRecvKindFinishC.size ≤ 10 := by
  simp [prfMkRecvKindFinishC, slotForgedAtomE, Comp.size, Expr.size, Expr.v0]

private theorem mkRecvKindHandleC_all (S : Setup) (F : AuthKindFuels) :
    (∀ s q, authQueryKind q = 1 → (prfMkRecvKindHandleC S F).costAt (.cons s (.cons
        ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1650) ∧
    (∀ s q, authQueryKind q = 0 → (prfMkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)) ∧
    (prfMkRecvKindHandleC S F).cost ≤ 232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (prfMkRecvKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 26 + 18 ∧
    (prfMkRecvKindHandleC S F).size ≤ 290000 + 500 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 160 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap) := by
  rcases slotBaseArmChalC_bounds (fun mst u => m5InitPrin1KeyB false F.K_on mst u) (m5InitPrin1KeyB_cost_le false F.K_on _ _) (by rw [m5InitPrin1KeyB_r64_eq]) (m5InitPrin1KeyB_prim_le false F.K_on _ _) (m5InitPrin1KeyB_size_le false F.K_on _ _) (Γ := [(authCodec S).Q]) with ⟨h1C, h1Q, h1S⟩
  rcases slotBaseArmChalC_bounds (fun mst u => m5CorruptB false F.K_on mst u) (m5CorruptB_cost_le false F.K_on _ _) (by rw [m5CorruptB_r64_eq]) (m5CorruptB_prim_eq false F.K_on _ _).le (m5CorruptB_size_le false F.K_on _ _) (Γ := [(authCodec S).Q]) with ⟨h2C, h2Q, h2S⟩
  rcases slotBaseArmChalC_bounds (fun mst x => m5GenSpkB false F.K_on mst x) (m5GenSpkB_cost_le false F.K_on _ _) (m5GenSpkB_r64_le false F.K_on _ _) (m5GenSpkB_prim_le false F.K_on _ _) (m5GenSpkB_size_le false F.K_on _ _) (Γ := [(authCodec S).Q]) with ⟨h3C, h3Q, h3S⟩
  rcases slotBaseArmChalC_bounds (fun mst x => m5GenOpkB false F.K_on mst x) (m5GenOpkB_cost_le false F.K_on _ _) (by rw [m5GenOpkB_r64_eq]) (m5GenOpkB_prim_le false F.K_on _ _) (m5GenOpkB_size_le false F.K_on _ _) (Γ := [(authCodec S).Q]) with ⟨h4C, h4Q, h4S⟩
  rcases slotBaseArmChalC_bounds (fun mst sk => m5RegisterB false mst sk) (m5RegisterB_cost_le false _ _) (by rw [m5RegisterB_r64_eq]) (m5RegisterB_prim_le false _ _) (m5RegisterB_size_le false _ _) (Γ := [(authCodec S).Q]) with ⟨h12C, h12Q, h12S⟩
  have hSend (opk : Bool) :=
    let ⟨hc, hr, hp, hs, hl⟩ := m5SlotSendKC_bounds S F.K_on F.K_ro opk
      (Δ := [sendQTy, m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) sendQTy])
      (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) sendQTy] _)
      (.zero : Var [m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) sendQTy] _)
      (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) sendQTy] _)
    let arg : Expr pqAtomicOps [authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q] _ := .pair (.pair (.fst
        (.fst .v1)) (.snd .v1)) .v0
    let hmC := liftM5PrimChal1_cost_two_mul_le tlPrfMk (m5SlotSendClosedKC S F.K_on F.K_ro opk) arg
    let hmQ := liftM5PrimChal1_queries_le tlPrfMk mkPrimW mkWS authChalIfacePrimQueryWeight tlPrfMk_mkPrimW (m5SlotSendClosedKC S F.K_on F.K_ro opk) arg
    let hmS := liftM5PrimChal1_size_le tlPrfMk tlPrfMk_sizeLe (m5SlotSendClosedKC S F.K_on F.K_ro opk) arg
    slotSyncBind_bounds aiPrfMk authChalIfacePrimQueryWeight S F (liftM5PrimChal1 tlPrfMk
        (m5SlotSendClosedKC S F.K_on F.K_ro opk) arg)
      (BC := 197000 + 5400 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro)
      (BQ := min F.K_on S.N_dh * 20 + 18)
      (BS := 44085 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
      (by
        have hCost : (m5SlotSendClosedKC S F.K_on F.K_ro opk).cost ≤
            131000 + F.K_on * 3600 + min F.K_on S.N_dh * 1900 + F.K_ro * 550 + 20 := by
          simp only [m5SlotSendClosedKC, letV, cost_letC, Expr.cost] at hc ⊢; omega
        have hR64 : (m5SlotSendClosedKC S F.K_on F.K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 := by
          simp only [m5SlotSendClosedKC, letV, queries_letC]; exact hr
        have hArg : arg.cost = 8 := rfl
        refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
        calc 2 * _ ≤ 2 * arg.cost + 4 + 3 * (m5SlotSendClosedKC S F.K_on F.K_ro opk).cost +
              78 * (m5SlotSendClosedKC S F.K_on F.K_ro opk).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) :=
                hmC
          _ ≤ _ := by rw [hArg, hR64]; omega)
      (by rw [samplerZeroQueryWeight_eq]; exact hmQ.trans (by change (m5SlotSendClosedKC S F.K_on F.K_ro opk).queries primW primWS ≤ _; simp only [m5SlotSendClosedKC, letV, queries_letC]; exact hp))
      (hmS.trans (by simp only [m5SlotSendClosedKC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize, arg, Expr.v0, Expr.v1] at hs hl ⊢; omega))
  have hRecv (opk : Bool) :=
    let ⟨hc, hr, hp, hs, hl⟩ := m5SlotRecvChalKC_bounds S F.K_on F.K_ro opk
      (Δ := [recvQTy, m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) recvQTy])
      (.zero : Var [authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) recvQTy] _)
      (.zero : Var [m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) recvQTy] _)
      (.zero : Var [recvQTy, m5SlotMetaTy, authM5StateTy, .prod (.prod authM5StateTy m5SlotMetaTy) recvQTy] _)
    let arg : Expr pqAtomicOps [authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q] _ := .pair (.pair (.fst
        (.fst .v1)) (.snd .v1)) .v0
    let hmC := liftM5Comp1_cost_two_mul_le tlPrfMk (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk) arg
    let hmQ := liftM5Comp1_queries_le tlPrfMk mkPrimW mkWS authChalIfacePrimQueryWeight tlPrfMk_mkPrimW (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk) arg
    let hmS := liftM5Comp1_size_le tlPrfMk tlPrfMk_sizeLe (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk) arg
    slotSyncBind_bounds aiPrfMk authChalIfacePrimQueryWeight S F (liftM5Comp1 tlPrfMk
        (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk) arg)
      (BC := 231500 + 1125 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro)
      (BQ := min F.K_on S.N_dh * 26 + 18)
      (BS := 78085 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 60 * bits F.K_ro)
      (by
        have hCost : (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk).cost ≤
            154000 + F.K_on * 750 + min F.K_on S.N_dh * 28200 + F.K_ro * 650 + 20 := by
          simp only [m5SlotRecvChalClosedKC, letV, cost_letC, Expr.cost] at hc ⊢; omega
        have hR64 : (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 := by
          simp only [m5SlotRecvChalClosedKC, letV, queries_letC]; exact hr
        have hArg : arg.cost = 8 := rfl
        refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
        calc 2 * _ ≤ 2 * arg.cost + 4 + 3 * (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk).cost +
              78 * (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) := hmC
          _ ≤ _ := by rw [hArg, hR64]; omega)
      (by rw [samplerZeroQueryWeight_eq]; exact hmQ.trans (by simp only [m5SlotRecvChalClosedKC, letV, queries_letC]; exact hp))
      (hmS.trans (by simp only [m5SlotRecvChalClosedKC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize, arg, Expr.v0, Expr.v1] at hs hl ⊢; omega))
  rcases hSend true with ⟨hSTC, hSTQ, hSTS⟩; rcases hSend false with ⟨hSFC, hSFQ, hSFS⟩
  rcases hRecv true with ⟨hRTC, hRTQ, hRTS⟩; rcases hRecv false with ⟨hRFC, hRFQ, hRFS⟩
  unfold prfMkRecvKindHandleC; dsimp only
  exact slotHandle_all_bounds aiPrfMk authChalIfacePrimQueryWeight S F (min F.K_on S.N_dh * 26 + 18)
    (h1C.trans (by omega)) (h2C.trans (by omega)) (h3C.trans (by omega)) (h4C.trans (by omega))
    (hSTC.trans (by omega)) (hSFC.trans (by omega)) (hRTC.trans (by omega)) (hRFC.trans (by omega)) (h12C.trans (by omega))
    (h1Q.trans (by omega)) (h2Q.trans (by omega)) (h3Q.trans (by omega)) (h4Q.trans (by omega))
    (hSTQ.trans (by omega)) (hSFQ.trans (by omega)) (hRTQ.trans (by omega)) (hRFQ.trans (by omega)) (h12Q.trans (by omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1S h2S) h3S) h4S) hSTS) hSFS) hRTS) hRFS) h12S) (by omega))

theorem prfMkRecvKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5SlotShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (prfMkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1650 :=
  (mkRecvKindHandleC_all S F).1 s q hk

theorem prfMkRecvKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5SlotShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (prfMkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  (mkRecvKindHandleC_all S F).2.1 s q hk

theorem prfMkRecvKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfMkRecvKindHandleC S F).cost ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  (mkRecvKindHandleC_all S F).2.2.1

theorem prfMkRecvKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfMkRecvKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 26 + 18 :=
  (mkRecvKindHandleC_all S F).2.2.2.1

theorem prfMkRecv1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_slot_size_bits S b with ⟨hkon, hkro, hrecv, hmdh, havl⟩
  have hInit := prfMkRecvKindInitC_size_le S b
  have hHandle := (mkRecvKindHandleC_all S (AuthKindFuels.ofBudget S b)).2.2.2.2
  have hFin := prfMkRecvKindFinishC_size_le
  refine atomicSize_le_budget (C₀ := 295000) (C₁ := 1200) S b (by decide) (by decide) ?_
  change (prfMkRecvKindInitC S b).size + (prfMkRecvKindHandleC S
      (AuthKindFuels.ofBudget S b)).size + prfMkRecvKindFinishC.size ≤ _
  omega

theorem prfMkRecv1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  slotProg_totalCost_le_of rfl S b (prfMkRecv1KeyKindProg S b)
    (prfMkRecvKindInitC_cost_le S b) (prfMkRecvKindHandleC_cost_le S _) prfMkRecvKindFinishC_cost_le

theorem prfMkRecv1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  have hI := prfMkRecvKindInitC_queries_prim_eq S b
  have hH := prfMkRecvKindHandleC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hF := prfMkRecvKindFinishC_queries_eq
  have hMin : min (AuthKindFuels.ofBudget S b).K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  dsimp only [prfMkRecv1KeyKindProg, CostedReduction.totalQueries]; unfold primQueryBudget; nlinarith

theorem prfMkRecv1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfMkRecv1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    (one_le_pqAuthChalIface_qCost one_le_msgKeyPrfOracle_qCost) one_le_pqAtomicSamplers_sCost
    S b ℓ (prfMkRecv1KeyKindProg S b)
    (prfMkRecv1KeyKindProg_totalCost_le_stepCostBudget S b) (prfMkRecv1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_msgKeyPrf S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (prfMkRecv1KeyKindProg_fix S b)

theorem prfMkRecv1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  slotProg_costByKind_of rfl S b (prfMkRecv1KeyKindProg S b)
    (prfMkRecvKindInitC_cost_le S b) (prfMkRecvKindHandleC_costAt_kind0_le S _)
    (prfMkRecvKindHandleC_costAt_kind1_le S _) prfMkRecvKindFinishC_cost_le

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost
