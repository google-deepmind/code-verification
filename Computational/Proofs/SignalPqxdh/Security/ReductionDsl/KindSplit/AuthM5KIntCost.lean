/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntFix

/-!
# Cost, Query, Size, Block, and Per-Kind Bounds for `prfHmacM5_1KeyKindProg`

Proves total step-cost (`stepCostBudget`), primitive-query (`primQueryBudget`), syntax-tree size
(`reductionSizeBudget + 2^12 * bits (stepCostBudget S b)`), block-boundedness (`GRedBlockBounded`),
and per-query-kind step-cost (`CostBoundedByKind` against `stepCostBudgetSplit`) for the 3-arm
Audit M5 `PrfHmac` kind-split reduction `prfHmacM5_1KeyKindProg S b`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost

open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface PTag PSamp B
  hmacPrfOracle)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded authQueryKind authKindCounts authChalIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Env CostedReduction pqAtomicSig pqAtomicOps PB bits
  reductionSizeBudget pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy tlPrfHmac aiPrfHmac mapComp compLitSize exprLitSize pqOpLitSize
  exprRename_cost exprRename_size mapExpr_size
  mapComp_cost_two_mul_le mapComp_size_le mapComp_queries_le
  tlPrfHmac_primW tlPrfHmac_sizeLe
  bits_le_bits_stepCostBudget gredBlockBounded_atomic_of_totalCost_le
  one_le_pqAtomicSamplers_sCost one_le_pqAuthChalIface_qCost one_le_hmacPrfOracle_qCost
  sampR64W r64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV eLet eCaseOpt eCaseSum eFind eAny eMap
  litB bytesLen bytesBeq boolOr natEq natLt isSomeE catB takeKB widenB
  samplePrim sampleChal queryPrim liftPrimComp primW primWS chalPrimW
  sendQTy recvQTy drKeyTy msgKeysTy authStateTy authHybridStateTy idealAuthSessionTy
  peIkAPk pkbIkB pkbOpkB? pkmPqRatchetMsg pkmAeadCt iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1
  asRoCache asRootRoCache ahsBase aNone saltBytesE sameSaltKeyE hkdfRoC rootRoC
  bits_0 authMaxMsgLen_val authMaxWireLen_val
  cost_boolOr cost_bytesLen cost_bytesBeq cost_catB cost_takeKB cost_litB
  cost_samplePrim cost_sampleChal cost_queryPrim cost_letC cost_liftPrimComp
  firstMsgADE_cost sidEq_cost hkdfRoC_cost rootRoC_cost queries_letC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  muStTy muKeys muChal muPend muBad muMk muKeyIdEq emptyMuE natLe bytesTake bytesDrop
  etmBodyE etmBody24E etmTagE macInputE queryHmacEval
  pendFilterE pendHitE dedupE hmKeyIdC hmEncPreIdC hmEncPreC encPostC hmForgeIdC hmForgeC mapMV
  bits_8 bits_24 bits_8184 bits_firstMsgHdrLen
  cost_bytesTake cost_bytesDrop cost_widenB_ct cost_queryHmacEval cost_natLe
  etmBodyE_cost etmBodyE_widenB_cost etmBody24E_cost etmTagE_cost macInputE_cost
  pendFilterE_cost pendHitE_cost dedupE_cost hmEncPreC_cost encPostC_cost hmForgeC_cost)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels emptyRoBothAvlE aNoneAtomicE liftExpr2 authSendQAtomicTy authRecvQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_cost_le dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_queries_le
  dispatchAuthQ_size_le avl_split_budget_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  roCacheLegTy rootRoCacheLegTy idealRootCacheTy m5RecvSchedResTy
  authM5StateTy preparedM5SendTy preparedM5RecvTy mkKeyTy
  m5Irc m5Mkc m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsDrKey pmsCk1_0 pmsSpqrCoins pmsEphAPk pmsMsgPlain
  pmrSecrets pmrDhR pmrAd pmrMsg pmrMatched? pmrSameEph pmrHstDec pmrIsUncorr pmrTag
  iasAd iasAeadCt iasMsgPlainWire emptyAuthM5StateE dummyMsgKeysE
  roM5ShadowArmC roRootM5ShadowArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  liftPrimComp_size liftPrimComp_litSize liftPrimComp_queries
  liftM5Comp1_cost_two_mul_le liftM5Comp1_size_le liftM5Comp1_queries_le
  liftM5PrimChal1_cost_two_mul_le liftM5PrimChal1_size_le liftM5PrimChal1_queries_le
  roM5ShadowArmC_cost_le roM5ShadowArmC_size_le roM5ShadowArmC_queries_zero
  roRootM5ShadowArmC_cost_le roRootM5ShadowArmC_size_le roRootM5ShadowArmC_queries_zero
  syncM5ShadowRespC_cost_le syncM5ShadowRespC_size_le syncM5ShadowRespC_queries_zero
  m5InitPrin1KeyB_cost_le m5InitPrin1KeyB_r64_eq m5InitPrin1KeyB_prim_le m5InitPrin1KeyB_size_le
  m5CorruptB_cost_le m5CorruptB_r64_eq m5CorruptB_prim_eq m5CorruptB_size_le
  m5GenSpkB_cost_le m5GenSpkB_r64_le m5GenSpkB_prim_le m5GenSpkB_size_le
  m5GenOpkB_cost_le m5GenOpkB_r64_eq m5GenOpkB_prim_le m5GenOpkB_size_le
  m5RegisterB_cost_le m5RegisterB_r64_eq m5RegisterB_prim_le m5RegisterB_size_le
  mkKeyEq_cost mkKeyEq_size_le m5PersistPreparedSendE_cost m5PersistPreparedSendE_size_le
  finishAuthM5SendNoPE_cost finishAuthM5SendNoPE_size_le
  prepareAuthM5SendKC_cost_le prepareAuthM5SendKC_r64_eq prepareAuthM5SendKC_prim_le
  prepareAuthM5SendKC_size_le
  finishNonIdealSendKC_cost_le finishNonIdealSendKC_r64_eq finishNonIdealSendKC_prim_le
  finishNonIdealSendKC_size_le
  finishUnifSendKC_cost_le finishUnifSendKC_r64_eq finishUnifSendKC_prim_le
  finishUnifSendKC_size_le
  prepareAuthM5RecvKC_cost_le prepareAuthM5RecvKC_r64_eq prepareAuthM5RecvKC_prim_le
  prepareAuthM5RecvKC_size_le
  finishAuthM5RecvKC_cost_le finishAuthM5RecvKC_r64_eq finishAuthM5RecvKC_prim_le
  finishAuthM5RecvKC_size_le
  evalIdealRootCacheKC_cost_le evalIdealRootCacheKC_r64_eq evalIdealRootCacheKC_prim_eq
  evalIdealRootCacheKC_size_le
  evalCorruptedTailKC_cost_le evalCorruptedTailKC_r64_eq evalCorruptedTailKC_prim_le
  evalCorruptedTailKC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  intArmMA intArmMS intArmMB saltKeysTy
  armAStTy armSStTy armBStTy intArmStateTy intArmAtomicTy intShadowStTy
  armAJt armASendKeys armASaltKeys armANextKey armAMuSt armAMk
  armSSIdx armSSendCount armSNonB2 armSForged armSMk
  armBJmk armBNonB2 armBBornMk armBTargetMk? armBForged armBMk
  bumpSendCountIfSE addNonB2IfSBE addNonB2IfSBAtomicE
  m5IntASendTailC m5IntARecvSchedC m5IntAFinishC
  m5IntSSendTailC m5IntSCheckDecC m5IntSRecvSchedC
  m5IntBSendTailC m5IntBTagChalC m5IntBRecvPreC m5IntBRecvSchedC
  m5IntSendKC m5IntRecvKC m5IntInitLegC m5IntFinishLegC
  prfHmacM5InitC m5IntBaseArmC m5IntSendArmC m5IntRecvArmC prfHmacM5HandleC prfHmacM5FinishC
  prfHmacM5_1KeyKindProg)

/-! ## Section 1: Small Helpers, `chalPrimW` / `r64` Bridges, and Budget Inequalities -/

local notation "chalWS" => _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight

@[local simp] private theorem v_cost {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).cost = 1 := rfl
@[local simp] private theorem v_size {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).size = 1 := rfl
@[local simp] private theorem v_litSize {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    exprLitSize (v (Δ := Δ) x) = 0 := rfl

@[local simp] private theorem samplePrim_r64 {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = r64W s := rfl
@[local simp] private theorem queryPrim_r64 {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := rfl
@[local simp] private theorem sampleChal_r64 {Γ : List PT} (s : PSamp) :
    (sampleChal (C := hmacPrfOracle) (Γ := Γ) s).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) =
      r64W s := rfl
@[local simp] private theorem queryHmacEval_r64 {Γ : List PT} (e : Expr pqxdhOps Γ (B 24839)) :
    (queryHmacEval e).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := rfl

@[local simp] private theorem samplePrim_prim {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl
@[local simp] private theorem queryPrim_prim {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries primW primWS = 1 := rfl
@[local simp] private theorem sampleChal_chalPrim {Γ : List PT} (s : PSamp) :
    (sampleChal (C := hmacPrfOracle) (Γ := Γ) s).queries chalPrimW chalWS = 0 := rfl
@[local simp] private theorem queryHmacEval_chalPrim {Γ : List PT} (e : Expr pqxdhOps Γ (B 24839)) :
    (queryHmacEval e).queries chalPrimW chalWS = 0 := rfl

@[local simp] private theorem liftPrimComp_hm_cost {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := hmacPrfOracle) c :
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t).cost = c.cost :=
  cost_liftPrimComp c

@[local simp] private theorem liftPrimComp_hm_size {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := hmacPrfOracle) c :
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t).size = c.size :=
  liftPrimComp_size c

@[local simp] private theorem liftPrimComp_hm_litSize {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (liftPrimComp (C := hmacPrfOracle) c :
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t) = compLitSize c :=
  liftPrimComp_litSize c

@[local simp] private theorem liftPrimComp_query_size {Γ : List PT} (g : PTag)
    (e : Expr pqxdhOps Γ g.dom) :
    (liftPrimComp (C := hmacPrfOracle) (queryPrim g e)).size = e.size + 1 := rfl

@[local simp] private theorem liftPrimComp_query_litSize {Γ : List PT} (g : PTag)
    (e : Expr pqxdhOps Γ g.dom) :
    compLitSize (liftPrimComp (C := hmacPrfOracle) (queryPrim g e)) = exprLitSize e := rfl

@[local simp] private theorem liftPrimComp_r64 {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := hmacPrfOracle) c :
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t).queries
      (fun _ => 0) (sampR64W tlPrfHmac.hsmp) =
      c.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) :=
  liftPrimComp_queries (C := hmacPrfOracle) (fun _ => 0) (sampR64W tlPrfHmac.hsmp) c

@[local simp] private theorem liftPrimComp_chalPrim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := hmacPrfOracle) c :
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t).queries chalPrimW chalWS =
      c.queries primW primWS :=
  liftPrimComp_queries (C := hmacPrfOracle) chalPrimW chalWS c

private theorem tlPrfHmac_chalPrimW {Γ : List (Ty pqAtomicSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.dom g))) :
    (tlPrfHmac.mapQuery g e).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ chalPrimW g := by
  rcases g with g | g <;> exact tlPrfHmac_primW _ e

private theorem letC_cost_le {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqSig T} {a r : PT} {Γ : List PT}
    (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps I (a :: Γ) r) {M : ℕ} (hk : k.cost ≤ M) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k).cost ≤ e.cost + M + 2 := by
  rw [cost_letC]; omega

@[local simp] private theorem letC_queries_any {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqSig T} {a r : PT} {Γ : List PT}
    (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps I (a :: Γ) r) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k).queries w ws =
      k.queries w ws := by
  simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]

private theorem letC_size_le {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqSig T} {a r : PT} {Γ : List PT}
    (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps I (a :: Γ) r) {M : ℕ} (hk : k.size ≤ M) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k).size ≤ e.size + M + 2 := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size]; omega

private theorem letC_litSize_le {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqSig T} {a r : PT} {Γ : List PT}
    (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps I (a :: Γ) r) {M : ℕ} (hk : compLitSize k ≤ M) :
    compLitSize (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) ≤
      exprLitSize e + M := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize]; omega

@[local simp] private theorem hkdfRoC_r64 (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, r64W]

@[local simp] private theorem rootRoC_r64 (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, r64W]

@[local simp] private theorem hkdfRoC_prim (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries primW primWS = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries]

@[local simp] private theorem rootRoC_prim (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries primW primWS = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries]

@[local simp] private theorem hmEncPreC_r64 (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreC K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [hmEncPreC, hmEncPreIdC, hmKeyIdC, letV, bindV, caseOptV, queries_letC, Comp.queries, r64W]

@[local simp] private theorem encPostC_r64 (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encContTy (B 32))) :
    (encPostC K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [encPostC, letV, queries_letC, Comp.queries]

@[local simp] private theorem hmForgeC_r64 (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy))))) :
    (hmForgeC K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [hmForgeC, hmForgeIdC, hmKeyIdC, letV, bindV, caseOptV, queries_letC, Comp.queries, r64W]

@[local simp] private theorem hmEncPreC_prim (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreC K a).queries primW primWS ≤ 1 := by
  simp [hmEncPreC, hmEncPreIdC, hmKeyIdC, letV, bindV, caseOptV, queries_letC, Comp.queries]

@[local simp] private theorem encPostC_prim (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encContTy (B 32))) :
    (encPostC K a).queries primW primWS = 0 := by
  simp [encPostC, letV, queries_letC, Comp.queries]

@[local simp] private theorem hmForgeC_prim (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy))))) :
    (hmForgeC K a).queries primW primWS ≤ 1 := by
  simp [hmForgeC, hmForgeIdC, hmKeyIdC, letV, bindV, caseOptV, queries_letC, Comp.queries]

private theorem saltBytesE_cost {Γ : List PT} (s? : Expr pqxdhOps Γ (.opt (B 32))) :
    (saltBytesE s?).cost ≤ s?.cost + 300 := by
  simp only [saltBytesE, eCaseOpt, takeKB, catB, litB, List.length_replicate,
    v, Expr.cost, pqxdhOps, _root_.ReductionDsl.Ops.sum,
    _root_.SignalPqxdh.LegacyCosted.pqBytesOps, Sum.elim_inl, PNat.val_ofNat]; omega

private theorem sameSaltKeyE_cost {Γ : List PT} (a b : Expr pqxdhOps Γ (.opt (B 32))) :
    (sameSaltKeyE a b).cost ≤ a.cost + b.cost + 700 := by
  have ha := saltBytesE_cost a
  have hb := saltBytesE_cost b
  simp only [sameSaltKeyE, cost_bytesBeq, PNat.val_ofNat]; omega

theorem dummyMsgKeysE_cost {Γ : List PT} :
    (dummyMsgKeysE (Γ := Γ)).cost ≤ 100 := by
  simp only [dummyMsgKeysE, cost_litB, List.length_nil, Expr.cost, PNat.val_ofNat]; omega

theorem cost_widenB_8184_8 {Γ : List PT} (x : Expr pqxdhOps Γ (B 8184)) :
    (widenB 8184 8 x).cost = x.cost + 8192 := by
  dsimp only [widenB, Expr.cost]
  simp only [pqxdhOps, _root_.ReductionDsl.Ops.sum,
    _root_.SignalPqxdh.LegacyCosted.pqBytesOps, Sum.elim_inl, PNat.val_ofNat]

private theorem iasMsgPlainWire_cost {Γ : List PT} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    (iasMsgPlainWire s).cost ≤ s.cost + 8220 := by
  simp only [iasMsgPlainWire, _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.iasMsgPlain,
    widenB, Expr.cost, pqxdhOps, _root_.ReductionDsl.Ops.sum,
    _root_.SignalPqxdh.LegacyCosted.pqBytesOps, Sum.elim_inl, PNat.val_ofNat, authMaxMsgLen_val]
  omega

theorem bumpSendCountIfSE_cost {Γ : List PT} (arm : Expr pqxdhOps Γ intArmStateTy) :
    (bumpSendCountIfSE arm).cost ≤ arm.cost + 40 := by
  simp only [bumpSendCountIfSE, armSMk, armSSIdx, armSSendCount, armSNonB2, armSForged,
    eCaseSum, v_cost, Expr.cost]
  have : bits 1 = 1 := by decide
  omega

theorem addNonB2IfSBAtomicE_cost {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ intArmAtomicTy) (rkE : Expr pqAtomicOps Γ (PB 32)) :
    (addNonB2IfSBAtomicE armE rkE).cost ≤ armE.cost + rkE.cost + 70 := by
  unfold addNonB2IfSBAtomicE
  simp only [liftExpr2, Expr.cost, exprRename_cost]
  have h : (_root_.Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr
      (addNonB2IfSBE (Γ := [intArmStateTy, B 32]) (.var .zero) (.var (.succ .zero)))).cost ≤ 65 := by
    decide
  omega

theorem addNonB2IfSBAtomicE_size {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ intArmAtomicTy) (rkE : Expr pqAtomicOps Γ (PB 32)) :
    (addNonB2IfSBAtomicE armE rkE).size ≤ armE.size + rkE.size + 70 := by
  unfold addNonB2IfSBAtomicE
  simp only [liftExpr2, Expr.size, exprRename_size, mapExpr_size]
  have h : (addNonB2IfSBE (Γ := [intArmStateTy, B 32]) (.var .zero) (.var (.succ .zero))).size +
      exprLitSize (addNonB2IfSBE (Γ := [intArmStateTy, B 32]) (.var .zero) (.var (.succ .zero))) ≤ 65 := by
    decide
  omega

private theorem emptyRoBothAvlE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).cost ≤ 500 := by
  change (emptyRoBothAvlE (Γ := [])).cost ≤ 500; decide

theorem emptyRoBothAvlE_size_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).size ≤ 500 := by
  change (emptyRoBothAvlE (Γ := [])).size ≤ 500; decide

private theorem aNoneAtomicE_size_le {Γ : List (Ty pqAtomicSig)} :
    (aNoneAtomicE (Γ := Γ)).size ≤ 30 := by
  change (aNoneAtomicE (Γ := [])).size ≤ 30; decide

theorem ofBudget_bits_K_cap_le (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ b.q_total + 3 := by
  have hcap : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    dsimp [AuthKindFuels.ofBudget]
    have h1 : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
    have h2 : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
    omega
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hk : (AuthKindFuels.ofBudget S b).K_cap ≤ 1 := by omega
    have hlog := Nat.log_mono_right (b := 2) hk
    have h1 : Nat.log 2 1 = 0 := by decide
    unfold bits; omega
  · have h4 : (AuthKindFuels.ofBudget S b).K_cap ≤ 4 * b.q_total := by omega
    have hlog1 := Nat.log_mono_right (b := 2) h4
    have hlog2 : Nat.log 2 (4 * b.q_total) = Nat.log 2 b.q_total + 2 := by
      have h4eq : 4 * b.q_total = b.q_total * 2 * 2 := by ring
      rw [h4eq, Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) (by omega)]
    have hself : Nat.log 2 b.q_total < b.q_total := Nat.log_lt_self 2 (by omega)
    unfold bits; omega

private theorem bits_le_log_two_add_two {x y : ℕ} (h : x ≤ 2 * y) :
    bits x ≤ Nat.log 2 y + 2 := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have hx : x = 0 := by omega
    subst hx; simp [bits]
  · have h1 : Nat.log 2 x ≤ Nat.log 2 (y * 2) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (y * 2) = Nat.log 2 y + 1 := Nat.log_mul_base (by decide) (by omega)
    unfold bits; omega

theorem ofBudget_int_size_bits (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧
      bits (avlHeightCap F.K_cap) ≤ B ∧
      bits (intArmMA S b) ≤ B ∧
      bits (intArmMS S b) ≤ B ∧
      bits (intArmMA S b + intArmMS S b) ≤ B ∧
      bits (intArmMA S b + intArmMS S b + intArmMB S b) ≤ B := by
  dsimp only
  have hq : bits b.q_total ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by omega)
  have hkon : bits (AuthKindFuels.ofBudget S b).K_on ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (AuthKindFuels.K_on_le_q_total S b)).trans hq
  have hkro : bits (AuthKindFuels.ofBudget S b).K_ro ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (AuthKindFuels.K_ro_le_q_total S b)).trans hq
  have hmdh : bits (min (AuthKindFuels.ofBudget S b).K_on S.N_dh) ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)).trans hkon
  have havl : bits (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) ≤
      bits (stepCostBudget S b) := by
    have h1 : 65536 * (b.q_total + 1) ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) :=
      Nat.le_mul_of_pos_right (2 ^ 16 * (b.q_total + 1)) (Nat.succ_pos b.q_total)
    have h2 : 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) ≤ stepCostBudget S b := by
      refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
        _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
      exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have hbk := ofBudget_bits_K_cap_le S b
    apply _root_.ReductionDsl.bits_mono
    unfold avlHeightCap; omega
  have hMA : intArmMA S b ≤ min b.q_total S.N_sess_tot := le_rfl
  have hMS : intArmMS S b ≤ b.q_total := Nat.min_le_left _ _
  have hMB : intArmMB S b ≤ b.q_total := Nat.min_le_left _ _
  refine ⟨hkon, hkro, hmdh, havl,
    bits_le_bits_stepCostBudget S b (by omega),
    bits_le_bits_stepCostBudget S b (by omega),
    bits_le_bits_stepCostBudget S b (by omega),
    bits_le_bits_stepCostBudget S b (by omega)⟩

/-! ## Section 2: `pqxdhOps` Cost, `r64`, and Primitive-Query Bounds by Arm -/

section LegCostQueries

variable {Γ₁ Γ₂ Γ₃ Δ : List PT}

private theorem m5IntASendTailC_cost_le (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntASendTailC K_on p mst aSt (Δ := Δ)).cost ≤ 375000 + K_on * 99700 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: B 32 :: B 32 :: Δ
  let Γep : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPreTy ::
    .nat :: B 8318 :: Γsp
  let Γct : List PT := .prod (.opt (B authMaxWireLen)) muStTy :: Γep
  have hPers1 := m5PersistPreparedSendE_cost (Γ := .opt spTy :: B 32 :: B 32 :: Δ) (v mst) (v p)
  have hPers2 := m5PersistPreparedSendE_cost (Γ := Γct) (v mst) (v p)
  have hFin := finishAuthM5SendNoPE_cost (Γ := B authMaxWireLen :: Γct)
    (v p) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    dummyMsgKeysE (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero) (pmsMsgPlain (v p)) (v mst)
  have hDum := dummyMsgKeysE_cost (Γ := B authMaxWireLen :: Γct)
  have hNon := finishNonIdealSendKC_cost_le (Δ := Δ) p mst
  have hB1 : bits 1 = 1 := by decide
  simp only [m5IntASendTailC, bindV, letV, caseOptV, caseSumV,
    hmEncPreC_cost, encPostC_cost, firstMsgADE_cost, macInputE_cost, etmBodyE_widenB_cost,
    armAJt, armASendKeys, armASaltKeys, armANextKey, armAMuSt, armAMk,
    pmsIsIdeal, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain, pmsSid,
    peIkAPk, pkbIkB, aNone, cost_letC, liftPrimComp_hm_cost, cost_sampleChal, cost_queryPrim,
    cost_queryHmacEval, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxWireLen_val, hB1]
    at hPers1 hPers2 hFin hDum hNon ⊢
  grw [hPers1, hPers2, hFin, hDum, hNon]
  clear * -
  omega

private theorem m5IntASendTailC_r64_eq (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntASendTailC K_on p mst aSt (Δ := Δ)).queries
      (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  simp [m5IntASendTailC, bindV, letV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    liftPrimComp_r64, finishNonIdealSendKC_r64_eq, r64W]

private theorem m5IntASendTailC_prim_le (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntASendTailC K_on p mst aSt (Δ := Δ)).queries chalPrimW chalWS ≤ 5 := by
  have hNon := finishNonIdealSendKC_prim_le (Δ := Δ) p mst
  have hEnc := hmEncPreC_prim K_on
    (Δ := .nat :: B 8318 :: .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen)) ::
      .opt (.prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))) :: B 32 :: B 32 :: Δ)
    (.pair (armAJt (v aSt)) (.pair (.var .zero)
      (.pair (.var (.succ .zero)) (.pair (pmsMsgPlain (v p)) (armAMuSt (v aSt))))))
  simp only [m5IntASendTailC, bindV, letV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    liftPrimComp_chalPrim, sampleChal_chalPrim, queryHmacEval_chalPrim, queryPrim_prim,
    encPostC_prim, v, Ext.wk] at hNon hEnc ⊢
  omega

theorem m5IntARecvSchedC_cost_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).cost ≤
      355000 + K_on * 400 + K_ro * 550 := by
  have hB1 : bits 1 = 1 := by decide
  have hC := evalCorruptedTailKC_cost_le
    (Γ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hI := evalIdealRootCacheKC_cost_le K_on
    (Γ := idealAuthSessionTy :: authStateTy :: Δ) (m5Irc (v mst)) (iasSid (.var .zero)) (pmrDhR (v p))
  have hS1 := sameSaltKeyE_cost
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.var .zero)) (iasSpqrSalt? (.var (.succ (.succ .zero))))
  have hS2 := saltBytesE_cost
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.var .zero))
  have hW := iasMsgPlainWire_cost
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.var (.succ (.succ .zero)))
  simp only [m5IntARecvSchedC, bindV, letV, caseOptV, eCaseOpt, eFind, eLet,
    hkdfRoC_cost, rootRoC_cost, hmForgeC_cost, sidEq_cost,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrIsUncorr, pmrAd, pmrMsg, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasDrKey, iasRk1, iasCk1_1, iasSpqrSalt?, iasAd, iasAeadCt,
    asRoCache, asRootRoCache, m5Irc, m5Mkc,
    armAJt, armASendKeys, armASaltKeys, armANextKey, armAMuSt, armAMk,
    cost_letC, cost_queryPrim, cost_bytesBeq, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxWireLen_val, hB1] at hC hI hS1 hS2 hW ⊢
  grw [hC, hI, hS1, hS2, hW]
  clear * -
  omega

theorem m5IntARecvSchedC_r64_eq (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [m5IntARecvSchedC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    evalCorruptedTailKC_r64_eq, evalIdealRootCacheKC_r64_eq]

theorem m5IntARecvSchedC_prim_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 5 := by
  change (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).queries primW primWS ≤ 5
  have hC := evalCorruptedTailKC_prim_le
    (Γ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hF := hmForgeC_prim K_on
    (Δ := .prod .nat (.prod saltKeysTy .nat) :: .opt (.prod .nat (.prod saltKeysTy .nat)) ::
      .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.pair (armAJt (v aSt)) (.pair (.fst (.var .zero))
      (.pair (pmrAd (v p)) (.pair (pkmAeadCt (pmrMsg (v p))) (armAMuSt (v aSt))))))
  simp only [m5IntARecvSchedC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    hkdfRoC_prim, rootRoC_prim, evalIdealRootCacheKC_prim_eq, queryPrim_prim, v, Ext.wk] at hC hF ⊢
  omega

private theorem m5IntAFinishC_cost_le (K_on : ℕ) (aSt : Expr pqxdhOps Δ armAStTy) :
    (m5IntAFinishC K_on aSt).cost ≤ aSt.cost + 70 + K_on * 25000 + K_on ^ 2 * 99495 := by
  simp only [m5IntAFinishC, letV, bindV, mapMV, eMap, eAny,
    dedupE_cost, pendHitE_cost, natLt, armAJt, armAMuSt, muPend, muBad,
    cost_letC, cost_sampleChal, cost_queryHmacEval, cost_boolOr,
    PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
  nlinarith

private theorem m5IntAFinishC_r64_eq (K_on : ℕ) (aSt : Expr pqxdhOps Δ armAStTy) :
    (m5IntAFinishC K_on aSt).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  simp [m5IntAFinishC, letV, bindV, mapMV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries, r64W]

private theorem m5IntAFinishC_prim_eq (K_on : ℕ) (aSt : Expr pqxdhOps Δ armAStTy) :
    (m5IntAFinishC K_on aSt).queries chalPrimW chalWS = 0 := by
  simp [m5IntAFinishC, letV, bindV, mapMV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]

private theorem m5IntSSendTailC_cost_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSSendTailC p mst sSt (Δ := Δ)).cost ≤ 235000 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck : List PT := .prod (B 32) (B 32) :: .nat :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: spTy :: .opt spTy :: Γck
  have hPers := m5PersistPreparedSendE_cost (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin1 := finishAuthM5SendNoPE_cost (Γ := B (8184 + 8) :: B 8184 :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero)))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst)
  have hFin2 := finishAuthM5SendNoPE_cost (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst)
  have hB1 : bits 1 = 1 := by decide
  simp only [m5IntSSendTailC, bindV, letV, caseOptV, firstMsgADE_cost,
    macInputE_cost, etmBodyE_widenB_cost, etmBody24E_cost, cost_catB, cost_takeKB,
    cost_widenB_8184_8,
    pmsIsIdeal, pmsDrKey, pmsCk1_0, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
    peIkAPk, pkbIkB, aNone,
    armSSIdx, armSSendCount, armSNonB2, armSForged, armSMk, natLt, natEq,
    cost_letC, liftPrimComp_hm_cost, cost_sampleChal, cost_queryPrim, cost_queryHmacEval,
    PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val,
    hB1] at hPers hFin1 hFin2 ⊢
  grw [hPers, hFin1, hFin2]
  clear * -
  omega

private theorem m5IntSSendTailC_r64_eq (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSSendTailC p mst sSt (Δ := Δ)).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  simp [m5IntSSendTailC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries, liftPrimComp_r64, r64W]

private theorem m5IntSSendTailC_prim_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSSendTailC p mst sSt (Δ := Δ)).queries chalPrimW chalWS ≤ 5 := by
  simp only [m5IntSSendTailC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    liftPrimComp_chalPrim, sampleChal_chalPrim, queryHmacEval_chalPrim, queryPrim_prim]
  omega

private theorem m5IntSCheckDecC_cost_le (pqrKey ck0 : Expr pqxdhOps Δ (B 32))
    (ad : Expr pqxdhOps Δ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) :
    (m5IntSCheckDecC pqrKey ck0 ad pqMsg aeadCt).cost ≤
      pqrKey.cost + ck0.cost + ad.cost + pqMsg.cost + aeadCt.cost + 50000 := by
  simp only [m5IntSCheckDecC, letV, bindV, caseOptV, isSomeE, cost_letC, cost_queryPrim,
    _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat,
    authMaxWireLen_val]
  omega

private theorem m5IntSCheckDecC_r64_eq (pqrKey ck0 : Expr pqxdhOps Δ (B 32))
    (ad : Expr pqxdhOps Δ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) :
    (m5IntSCheckDecC pqrKey ck0 ad pqMsg aeadCt).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [m5IntSCheckDecC, letV, bindV, caseOptV, queries_letC, Comp.queries]

private theorem m5IntSCheckDecC_prim_le (pqrKey ck0 : Expr pqxdhOps Δ (B 32))
    (ad : Expr pqxdhOps Δ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) :
    (m5IntSCheckDecC pqrKey ck0 ad pqMsg aeadCt).queries primW primWS ≤ 4 := by
  simp [m5IntSCheckDecC, letV, bindV, caseOptV, queries_letC, Comp.queries]

private theorem add_max_eq (a b c : ℕ) : a + max b c = max (a + b) (a + c) := by omega
private theorem max_add_eq (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega

theorem m5IntSRecvSchedC_cost_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).cost ≤
      55000 + K_on * 160 + K_ro * 630 := by
  have hD1 := m5IntSCheckDecC_cost_le
    (Δ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.snd (.snd (.fst (.var (.succ .zero))))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hC := evalCorruptedTailKC_cost_le
    (Γ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hI := evalIdealRootCacheKC_cost_le K_on
    (Γ := idealAuthSessionTy :: authStateTy :: Δ) (m5Irc (v mst)) (iasSid (.var .zero)) (pmrDhR (v p))
  have hD2 := m5IntSCheckDecC_cost_le
    (Δ := .prod (.prod (B 32) (B 32)) idealRootCacheTy :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.snd (iasDrKey (.var (.succ .zero))))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hS := sameSaltKeyE_cost
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.var .zero)) (iasSpqrSalt? (.var (.succ (.succ .zero))))
  have hW := iasMsgPlainWire_cost
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.var (.succ (.succ .zero)))
  simp only [m5IntSRecvSchedC, bindV, letV, caseOptV, eAny,
    hkdfRoC_cost, rootRoC_cost,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrIsUncorr, pmrAd, pmrMsg, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasDrKey, iasRk1, iasCk1_1, iasSpqrSalt?, iasAd, iasAeadCt,
    asRoCache, asRootRoCache, m5Irc, m5Mkc,
    armSSIdx, armSSendCount, armSNonB2, armSForged, armSMk,
    cost_letC, cost_queryPrim, cost_bytesBeq, cost_boolOr, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxWireLen_val] at hD1 hC hI hD2 hS hW ⊢
  grw [hD1, hC, hI, hD2, hS, hW]
  clear * -
  omega

theorem m5IntSRecvSchedC_r64_eq (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [m5IntSRecvSchedC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    m5IntSCheckDecC_r64_eq, evalCorruptedTailKC_r64_eq, evalIdealRootCacheKC_r64_eq]

theorem m5IntSRecvSchedC_prim_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 5 := by
  change (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).queries primW primWS ≤ 5
  have hD1 := m5IntSCheckDecC_prim_le
    (Δ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.snd (.snd (.fst (.var (.succ .zero))))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hC := evalCorruptedTailKC_prim_le
    (Γ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hD2 := m5IntSCheckDecC_prim_le
    (Δ := .prod (.prod (B 32) (B 32)) idealRootCacheTy :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.snd (iasDrKey (.var (.succ .zero))))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  simp only [m5IntSRecvSchedC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    hkdfRoC_prim, rootRoC_prim, evalIdealRootCacheKC_prim_eq, queryPrim_prim, v, Ext.wk] at hD1 hC hD2 ⊢
  omega

private theorem m5IntBSendTailC_cost_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBSendTailC p mst bSt (Δ := Δ)).cost ≤ 96000 := by
  have hU := finishUnifSendKC_cost_le (Δ := .list (B 32) :: Δ) p mst
    (.zero : Var (.list (B 32) :: Δ) (.list (B 32)))
  simp only [m5IntBSendTailC, letV, bindV, armBJmk, armBNonB2, armBBornMk, armBTargetMk?,
    armBForged, armBMk, cost_letC, v_cost, Comp.cost, Expr.cost] at hU ⊢
  omega

private theorem m5IntBSendTailC_r64_eq (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBSendTailC p mst bSt (Δ := Δ)).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [m5IntBSendTailC, letV, bindV, queries_letC, Comp.queries, finishUnifSendKC_r64_eq]

private theorem m5IntBSendTailC_prim_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBSendTailC p mst bSt (Δ := Δ)).queries primW primWS ≤ 5 := by
  have hU := finishUnifSendKC_prim_le (Δ := .list (B 32) :: Δ) p mst
    (.zero : Var (.list (B 32) :: Δ) (.list (B 32)))
  simp only [m5IntBSendTailC, letV, bindV, queries_letC, Comp.queries] at hU ⊢
  omega

private theorem m5IntBTagChalC_cost_le (K_on : ℕ) (bSt : Var Γ₁ armBStTy)
    (mkKey : Expr pqxdhOps Δ mkKeyTy) (ad : Expr pqxdhOps Δ (B 8318))
    (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) [Ext Γ₁ Δ] :
    (m5IntBTagChalC K_on bSt mkKey ad aeadCt).cost ≤
      mkKey.cost + ad.cost + aeadCt.cost + 135000 + K_on * 320 := by
  let Γ6 : List PT := .opt mkKeyTy :: .list mkKeyTy :: B authMaxWireLen :: B 8318 :: mkKeyTy ::
    .prod mkKeyTy (.prod (B 8318) (B authMaxWireLen)) :: Δ
  have hEq1 := mkKeyEq_cost (Γ := mkKeyTy :: Γ6) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
  have hEq2 := mkKeyEq_cost (Γ := mkKeyTy :: Γ6) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
  have hB8192 : bits 8192 = 14 := by decide
  simp only [m5IntBTagChalC, letV, bindV, eAny, eCaseOpt, natEq,
    cost_natLe, cost_queryHmacEval, macInputE_cost, etmBodyE_cost, etmTagE_cost,
    cost_bytesTake, cost_bytesBeq, cost_bytesLen, cost_boolOr,
    armBJmk, armBNonB2, armBBornMk, armBTargetMk?, armBForged, armBMk,
    cost_letC, v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat,
    bits_8, bits_24, hB8192, authMaxWireLen_val] at hEq1 hEq2 ⊢
  have hMul : K_on * ((_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.mkKeyEq
      (Γ := mkKeyTy :: Γ6) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))).cost + 1) ≤
      K_on * 305 := Nat.mul_le_mul_left K_on (by omega)
  omega

private theorem m5IntBTagChalC_r64_eq (K_on : ℕ) (bSt : Var Γ₁ armBStTy)
    (mkKey : Expr pqxdhOps Δ mkKeyTy) (ad : Expr pqxdhOps Δ (B 8318))
    (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) [Ext Γ₁ Δ] :
    (m5IntBTagChalC K_on bSt mkKey ad aeadCt).queries
      (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  simp [m5IntBTagChalC, letV, bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]

private theorem m5IntBTagChalC_prim_eq (K_on : ℕ) (bSt : Var Γ₁ armBStTy)
    (mkKey : Expr pqxdhOps Δ mkKeyTy) (ad : Expr pqxdhOps Δ (B 8318))
    (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) [Ext Γ₁ Δ] :
    (m5IntBTagChalC K_on bSt mkKey ad aeadCt).queries chalPrimW chalWS = 0 := by
  simp [m5IntBTagChalC, letV, bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]

private theorem m5IntBRecvPreC_cost_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvPreC K_on K_ro mst p bSt (Δ := Δ)).cost ≤
      55000 + K_on * 160 + K_ro * 630 := by
  have hC := evalCorruptedTailKC_cost_le
    (Γ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hI := evalIdealRootCacheKC_cost_le K_on
    (Γ := idealAuthSessionTy :: authStateTy :: Δ) (m5Irc (v mst)) (iasSid (.var .zero)) (pmrDhR (v p))
  have hS1 := saltBytesE_cost
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) ::
      .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ) (.snd (.var .zero))
  have hS2 := sameSaltKeyE_cost
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.var .zero)) (iasSpqrSalt? (.var (.succ (.succ .zero))))
  have hS3 := saltBytesE_cost
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) ::
      .prod (.prod (B 32) (B 32)) idealRootCacheTy :: idealAuthSessionTy :: authStateTy :: Δ) (.snd (.var .zero))
  have hW := iasMsgPlainWire_cost
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.var (.succ (.succ .zero)))
  simp only [m5IntBRecvPreC, bindV, letV, caseOptV, eAny,
    hkdfRoC_cost, rootRoC_cost,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrIsUncorr, pmrAd, pmrMsg, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasDrKey, iasRk1, iasCk1_1, iasSpqrSalt?, iasAd, iasAeadCt,
    asRoCache, asRootRoCache, m5Irc, m5Mkc, armBNonB2,
    cost_letC, cost_queryPrim, cost_bytesBeq, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxWireLen_val] at hC hI hS1 hS2 hS3 hW ⊢
  grw [hC, hI, hS1, hS2, hS3, hW]
  clear * -
  omega

private theorem m5IntBRecvPreC_r64_eq (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvPreC K_on K_ro mst p bSt (Δ := Δ)).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [m5IntBRecvPreC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    evalCorruptedTailKC_r64_eq, evalIdealRootCacheKC_r64_eq]

private theorem m5IntBRecvPreC_prim_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvPreC K_on K_ro mst p bSt (Δ := Δ)).queries primW primWS ≤ 5 := by
  have hC := evalCorruptedTailKC_prim_le
    (Γ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  simp only [m5IntBRecvPreC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    hkdfRoC_prim, rootRoC_prim, evalIdealRootCacheKC_prim_eq, queryPrim_prim, v, Ext.wk] at hC ⊢
  omega

theorem m5IntBRecvSchedC_cost_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).cost ≤
      195000 + K_on * 480 + K_ro * 630 := by
  have hPre := m5IntBRecvPreC_cost_le K_on K_ro (Δ := Δ) mst p bSt
  have hTag := m5IntBTagChalC_cost_le K_on
    (Δ := mkKeyTy :: .prod m5RecvSchedResTy (.prod (.list (B 32)) (.opt mkKeyTy)) :: Δ)
    bSt (.var .zero) (pmrAd (v p)) (pkmAeadCt (pmrMsg (v p)))
  simp only [m5IntBRecvSchedC, bindV, caseOptV, liftPrimComp_hm_cost,
    pmrAd, pmrMsg, pkmAeadCt, armBJmk, armBBornMk, armBTargetMk?, armBForged, armBMk,
    v, Ext.wk, Comp.cost, Expr.cost] at hPre hTag ⊢
  omega

theorem m5IntBRecvSchedC_r64_eq (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).queries
      (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  simp [m5IntBRecvSchedC, bindV, caseOptV, Comp.queries, liftPrimComp_r64,
    m5IntBRecvPreC_r64_eq, m5IntBTagChalC_r64_eq]

private theorem m5IntBRecvSchedC_prim_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).queries chalPrimW chalWS ≤ 5 := by
  have hPre := m5IntBRecvPreC_prim_le K_on K_ro (Δ := Δ) mst p bSt
  simp only [m5IntBRecvSchedC, bindV, caseOptV, Comp.queries, liftPrimComp_chalPrim,
    m5IntBTagChalC_prim_eq] at hPre ⊢
  omega

theorem m5IntBRecvSchedC_prim_le_w (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (w : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag → ℕ)
    (hw : w = _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight ∨
      ∀ g, w g = _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g) :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).queries w (fun _ => 0) ≤ 5 := by
  have hweq : w = chalPrimW := by
    funext g
    rcases hw with rfl | h
    · cases g <;> rfl
    · rw [h]; cases g <;> rfl
  rw [hweq]
  exact m5IntBRecvSchedC_prim_le K_on K_ro mst p bSt

private theorem m5IntSendKC_wrap_cost_le {Γ0 : List PT}
    (eMst : Expr pqxdhOps Γ0 authM5StateTy)
    (eArm : Expr pqxdhOps (authM5StateTy :: Γ0) intArmStateTy)
    (eX : Expr pqxdhOps (intArmStateTy :: authM5StateTy :: Γ0) sendQTy)
    (eBu : Expr pqxdhOps (sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy)
    (eCond : Expr pqxdhOps (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
      sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) .bool)
    (eNone1 : Expr pqxdhOps (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
      sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm)
    (cPrep : Comp pqxdhOps pqPrimIface (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
      sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) (.opt preparedM5SendTy))
    (eNone2 : Expr pqxdhOps (.opt preparedM5SendTy ::
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
      sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm)
    (cA : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy ::
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
        sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5 armAStTy))
    (cS : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy ::
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
        sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5 armSStTy))
    (cB : Comp pqxdhOps pqPrimIface
      (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy ::
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
        sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5 armBStTy))
    {cP cAv cSv cBv cB1 cB2 cC B : ℕ}
    (hP : cPrep.cost ≤ cP) (hA : cA.cost ≤ cAv) (hS : cS.cost ≤ cSv) (hB : cB.cost ≤ cBv)
    (hN1 : eNone1.cost ≤ cB1) (hN2 : eNone2.cost ≤ cB2) (hCond : eCond.cost ≤ cC)
    (hE : eMst.cost + eArm.cost + eX.cost + eBu.cost ≤ 20)
    (hTot : 50 + cC + max cB1 (cP + max cB2 (max cAv (max cSv cBv))) ≤ B) :
    (letV eMst fun _ =>
      letV eArm fun arm =>
      letV eX fun _ =>
      letV eBu fun _ =>
      Comp.ite eCond (.ret eNone1) <|
        bindV (liftPrimComp cPrep) fun p? =>
        caseOptV (v p?) (.ret eNone2) fun _ =>
        caseSumV (v arm)
          (fun _ => bindV cA fun r => .ret (.pair (.fst (v r)) (.inl (.snd (v r)))))
          (fun sb => caseSumV (v sb)
            (fun _ => bindV cS fun r => .ret (.pair (.fst (v r)) (.inr (.inl (.snd (v r))))))
            (fun _ => bindV (liftPrimComp cB) fun r => .ret (.pair (.fst (v r)) (.inr (.inr (.snd (v r)))))))).cost ≤ B := by
  simp only [letV, bindV, caseOptV, caseSumV, cost_letC, liftPrimComp_hm_cost, v, Ext.wk,
    Comp.cost, Expr.cost]
  omega

private theorem m5IntSendKC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendKC S F opk).cost ≤
      415000 + 103400 * F.K_on + 1900 * min F.K_on S.N_dh + 550 * F.K_ro := by
  let Γ0 : List PT := [.prod (.prod authM5StateTy intArmStateTy) sendQTy]
  let Γ4 : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
    sendQTy :: intArmStateTy :: authM5StateTy :: Γ0
  have hPrep := prepareAuthM5SendKC_cost_le false S F.K_on F.K_ro opk (Δ := Γ4) (.bool false)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) sendQTy)
  have hA := m5IntASendTailC_cost_le F.K_on
    (Δ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armAStTy)
  have hS := m5IntSSendTailC_cost_le
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armSStTy)
  have hB := m5IntBSendTailC_cost_le
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armBStTy)
  have hBump1 := bumpSendCountIfSE_cost (Γ := Γ4)
    (v (Δ := Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) intArmStateTy))
  have hBump2 := bumpSendCountIfSE_cost (Γ := .opt preparedM5SendTy :: Γ4)
    (v (Δ := .opt preparedM5SendTy :: Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) intArmStateTy))
  have hN1 : (Expr.pair (.pair aNone (v (Δ := Γ4) (.zero : Var (authM5StateTy :: Γ0) _)))
      (bumpSendCountIfSE (v (Δ := Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) _)))).cost ≤ 60 := by
    simp only [aNone, Expr.cost, v, Ext.wk] at hBump1 ⊢; omega
  have hN2 : (Expr.pair (.pair aNone (v (Δ := .opt preparedM5SendTy :: Γ4) (.zero : Var (authM5StateTy :: Γ0) _)))
      (bumpSendCountIfSE (v (Δ := .opt preparedM5SendTy :: Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) _)))).cost ≤ 60 := by
    simp only [aNone, Expr.cost, v, Ext.wk] at hBump2 ⊢; omega
  have hCond : (if opk then Expr.not (isSomeE (pkbOpkB? (v (Δ := Γ4) (.zero : Var Γ4 _))))
      else isSomeE (pkbOpkB? (v (Δ := Γ4) (.zero : Var Γ4 _)))).cost ≤ 30 := by
    cases opk <;> (simp only [isSomeE, pkbOpkB?, Expr.cost, v, Ext.wk, ite_true, ite_false, Bool.false_eq_true]; omega)
  have hPrep' : (AuthM5KBase.prepareAuthM5SendKC false S F.K_on F.K_ro opk (Δ := Γ4) (.bool false)
      (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
      (.zero : Var (sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) sendQTy)).cost ≤
      36000 + 3600 * F.K_on + 1900 * min F.K_on S.N_dh + 550 * F.K_ro := by
    simp only [Expr.cost] at hPrep; omega
  exact m5IntSendKC_wrap_cost_le _ _ _ _ _ _ _ _ _ _ _ hPrep' hA hS hB hN1 hN2 hCond
    (by simp only [Expr.cost, v, Ext.wk]; omega)
    (by clear * -; omega)

private theorem m5IntSendKC_r64_eq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendKC S F opk).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  let Γ0 : List PT := [.prod (.prod authM5StateTy intArmStateTy) sendQTy]
  let Γ4 : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
    sendQTy :: intArmStateTy :: authM5StateTy :: Γ0
  have hPrep := prepareAuthM5SendKC_r64_eq false S F.K_on F.K_ro opk (Δ := Γ4) (.bool false)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) sendQTy)
  have hA := m5IntASendTailC_r64_eq F.K_on
    (Δ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armAStTy)
  have hS := m5IntSSendTailC_r64_eq
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armSStTy)
  have hB := m5IntBSendTailC_r64_eq
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armBStTy)
  unfold m5IntSendKC
  cases opk <;>
    simp only [letV, bindV, caseOptV, caseSumV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
      liftPrimComp_r64, v, Ext.wk, ite_false, Bool.false_eq_true,
      hPrep, hA, hS, hB, Nat.add_zero, Nat.max_self]

private theorem m5IntSendKC_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendKC S F opk).queries chalPrimW chalWS ≤ 20 * min F.K_on S.N_dh + 18 := by
  let Γ0 : List PT := [.prod (.prod authM5StateTy intArmStateTy) sendQTy]
  let Γ4 : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
    sendQTy :: intArmStateTy :: authM5StateTy :: Γ0
  have hPrep := prepareAuthM5SendKC_prim_le false S F.K_on F.K_ro opk (Δ := Γ4) (.bool false)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) sendQTy)
  have hA := m5IntASendTailC_prim_le F.K_on
    (Δ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armAStTy)
  have hS := m5IntSSendTailC_prim_le
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armSStTy)
  have hB := m5IntBSendTailC_prim_le
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armBStTy)
  unfold m5IntSendKC
  cases opk <;>
    (simp only [letV, bindV, caseOptV, caseSumV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
      liftPrimComp_chalPrim, v, Ext.wk, ite_false, Bool.false_eq_true,
      Nat.add_zero, Nat.zero_add];
     refine Nat.max_le.mpr ⟨Nat.zero_le _, ?_⟩;
     exact (Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
       Nat.max_le.mpr ⟨hA, Nat.max_le.mpr ⟨hS, hB⟩⟩⟩)).trans (by omega))

private theorem m5IntRecvKC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvKC S F opk).cost ≤
      395000 + 800 * F.K_on + 28200 * min F.K_on S.N_dh + 630 * F.K_ro := by
  let Γ0 : List PT := [.prod (.prod authM5StateTy intArmStateTy) recvQTy]
  let Γ3 : List PT := recvQTy :: intArmStateTy :: authM5StateTy :: Γ0
  have hPrep := prepareAuthM5RecvKC_cost_le false S F.K_on opk (Δ := Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var Γ3 recvQTy)
  have hA := m5IntARecvSchedC_cost_le F.K_on F.K_ro
    (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armAStTy)
  have hS := m5IntSRecvSchedC_cost_le F.K_on F.K_ro
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armSStTy)
  have hB := m5IntBRecvSchedC_cost_le F.K_on F.K_ro
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armBStTy)
  let Γfin : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy ::
    .prod m5RecvSchedResTy intArmStateTy ::
    preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3
  have hFin := finishAuthM5RecvKC_cost_le false S F.K_on (Δ := Γfin)
    (.zero : Var Γfin _) (.fst (.var (.succ .zero)))
  unfold m5IntRecvKC
  simp only [letV, bindV, caseOptV, caseSumV, pmrTag, aNone,
    cost_letC, liftPrimComp_hm_cost, v, Ext.wk, Comp.cost, Expr.cost] at hPrep hA hS hB hFin ⊢
  grw [hPrep, hA, hS, hB, hFin]
  clear * -
  omega

private theorem m5IntRecvKC_r64_eq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvKC S F opk).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  let Γ0 : List PT := [.prod (.prod authM5StateTy intArmStateTy) recvQTy]
  let Γ3 : List PT := recvQTy :: intArmStateTy :: authM5StateTy :: Γ0
  have hPrep := prepareAuthM5RecvKC_r64_eq false S F.K_on opk (Δ := Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var Γ3 recvQTy)
  have hA := m5IntARecvSchedC_r64_eq F.K_on F.K_ro
    (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armAStTy)
  have hS := m5IntSRecvSchedC_r64_eq F.K_on F.K_ro
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armSStTy)
  have hB := m5IntBRecvSchedC_r64_eq F.K_on F.K_ro
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armBStTy)
  let Γfin : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy ::
    .prod m5RecvSchedResTy intArmStateTy ::
    preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3
  have hFin := finishAuthM5RecvKC_r64_eq false S F.K_on (Δ := Γfin)
    (.zero : Var Γfin _) (.fst (.var (.succ .zero)))
  unfold m5IntRecvKC
  simp only [letV, bindV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    liftPrimComp_r64, v, Ext.wk, hPrep, hA, hS, hB, hFin, Nat.add_zero, Nat.max_self]

private theorem m5IntRecvKC_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvKC S F opk).queries chalPrimW chalWS ≤ 26 * min F.K_on S.N_dh + 16 := by
  let Γ0 : List PT := [.prod (.prod authM5StateTy intArmStateTy) recvQTy]
  let Γ3 : List PT := recvQTy :: intArmStateTy :: authM5StateTy :: Γ0
  have hPrep := prepareAuthM5RecvKC_prim_le false S F.K_on opk (Δ := Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var Γ3 recvQTy)
  have hA := m5IntARecvSchedC_prim_le F.K_on F.K_ro
    (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armAStTy)
  have hS := m5IntSRecvSchedC_prim_le F.K_on F.K_ro
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armSStTy)
  have hB := m5IntBRecvSchedC_prim_le F.K_on F.K_ro
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armBStTy)
  let Γfin : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy ::
    .prod m5RecvSchedResTy intArmStateTy ::
    preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3
  have hFin := finishAuthM5RecvKC_prim_le false S F.K_on (Δ := Γfin)
    (.zero : Var Γfin _) (.fst (.var (.succ .zero)))
  unfold m5IntRecvKC
  simp only [letV, bindV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    liftPrimComp_chalPrim, v, Ext.wk, Nat.add_zero, Nat.zero_add]
  refine (Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
    Nat.add_le_add (Nat.max_le.mpr ⟨hA, Nat.max_le.mpr ⟨hS, hB⟩⟩) hFin⟩)).trans ?_
  omega

private theorem m5IntInitLegC_cost_le (S : Setup) (b : QueryBudget) :
    (m5IntInitLegC S b).cost ≤ 150 + 6 * Nat.log 2 S.N_sess_tot := by
  have hMA : intArmMA S b ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hMS : intArmMS S b ≤ S.N_send_tot := Nat.min_le_right _ _
  have hMB : intArmMB S b ≤ S.N_recv_tot := Nat.min_le_right _ _
  have hSum : S.N_send_tot + S.N_recv_tot = S.N_sess_tot := rfl
  have hbA : bits (intArmMA S b) ≤ Nat.log 2 S.N_sess_tot + 2 :=
    bits_le_log_two_add_two (by omega)
  have hbS : bits (intArmMS S b) ≤ Nat.log 2 S.N_sess_tot + 2 :=
    bits_le_log_two_add_two (by omega)
  have hbAS : bits (intArmMA S b + intArmMS S b) ≤ Nat.log 2 S.N_sess_tot + 2 :=
    bits_le_log_two_add_two (by omega)
  have hbAll : bits (intArmMA S b + intArmMS S b + intArmMB S b) ≤ Nat.log 2 S.N_sess_tot + 2 :=
    bits_le_log_two_add_two (by omega)
  simp only [m5IntInitLegC, bindV, letV, natLt,
    armAMk, armSMk, armBMk, emptyMuE, muMk, emptyAuthM5StateE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
    cost_letC, cost_sampleChal, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v_cost, Comp.cost, Expr.cost, bits_0]
  omega

private theorem m5IntInitLegC_r64_eq (S : Setup) (b : QueryBudget) :
    (m5IntInitLegC S b).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  simp [m5IntInitLegC, bindV, letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries, r64W]

private theorem m5IntInitLegC_prim_eq (S : Setup) (b : QueryBudget) :
    (m5IntInitLegC S b).queries chalPrimW chalWS = 0 := by
  simp [m5IntInitLegC, bindV, letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]

private theorem m5IntFinishLegC_cost_le (K_on : ℕ) :
    (m5IntFinishLegC K_on).cost ≤ 80 + K_on * 25000 + K_on ^ 2 * 99495 := by
  have hA := m5IntAFinishC_cost_le K_on (Δ := [armAStTy, intArmStateTy]) (.var .zero)
  simp only [m5IntFinishLegC, caseSumV, armSForged, armBForged, v, Ext.wk,
    Comp.cost, Expr.cost] at hA ⊢
  omega

private theorem m5IntFinishLegC_r64_eq (K_on : ℕ) :
    (m5IntFinishLegC K_on).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  simp [m5IntFinishLegC, caseSumV, Comp.queries, m5IntAFinishC_r64_eq]

private theorem m5IntFinishLegC_prim_eq (K_on : ℕ) :
    (m5IntFinishLegC K_on).queries chalPrimW chalWS = 0 := by
  simp [m5IntFinishLegC, caseSumV, Comp.queries, m5IntAFinishC_prim_eq]

end LegCostQueries

/-! ## Section 3: `pqxdhOps` Size and Literal-Size Bounds by Arm -/

section LegSize

variable {Γ₁ Γ₂ Γ₃ Δ : List PT}

@[local simp] private theorem pqxdhOps_opSize_inl (o : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

private theorem saltBytesE_size_le {Γ : List PT} (s? : Expr pqxdhOps Γ (.opt (B 32))) :
    (saltBytesE s?).size ≤ s?.size + 25 ∧
    exprLitSize (saltBytesE s?) ≤ exprLitSize s? + 100 := by
  simp [saltBytesE, eCaseOpt, takeKB, catB, litB,
    Expr.size, exprLitSize, pqOpLitSize, v]

private theorem sameSaltKeyE_size_le {Γ : List PT} (a b : Expr pqxdhOps Γ (.opt (B 32))) :
    (sameSaltKeyE a b).size ≤ a.size + b.size + 60 ∧
    exprLitSize (sameSaltKeyE a b) ≤ exprLitSize a + exprLitSize b + 200 := by
  have ha := saltBytesE_size_le a
  have hb := saltBytesE_size_le b
  simp [sameSaltKeyE, bytesBeq, Expr.size, exprLitSize, pqOpLitSize]; omega

theorem dummyMsgKeysE_size_le {Γ : List PT} :
    (dummyMsgKeysE (Γ := Γ)).size ≤ 30 ∧ exprLitSize (dummyMsgKeysE (Γ := Γ)) ≤ 5 := by
  simp [dummyMsgKeysE, litB, Expr.size, exprLitSize, pqOpLitSize]

private theorem iasMsgPlainWire_size_le {Γ : List PT} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    (iasMsgPlainWire s).size ≤ s.size + 25 ∧
    exprLitSize (iasMsgPlainWire s) = exprLitSize s := by
  simp only [iasMsgPlainWire,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.iasMsgPlain,
    widenB, Expr.size, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl]
  refine ⟨?_, rfl⟩
  change s.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0 + 1 ≤ s.size + 25
  omega

theorem bumpSendCountIfSE_size_le {Γ : List PT} (arm : Expr pqxdhOps Γ intArmStateTy) :
    (bumpSendCountIfSE arm).size ≤ arm.size + 40 ∧
    exprLitSize (bumpSendCountIfSE arm) = exprLitSize arm := by
  have hB1 : bits 1 = 1 := by decide
  simp [bumpSendCountIfSE, armSMk, armSSIdx, armSSendCount, armSNonB2, armSForged,
    eCaseSum, Expr.size, exprLitSize, v, hB1]

theorem hmEncPreC_size_le (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreC K a).size ≤ a.size + 500 + 2 * bits K ∧
    compLitSize (hmEncPreC K a) ≤ exprLitSize a + 30 := by
  simp only [hmEncPreC, hmEncPreIdC, hmKeyIdC, muKeyIdEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    natEq, natLt, widenB, muKeys, muChal, muPend, muBad, muMk,
    letV, bindV, caseOptV, eFind, eLet, eCaseSum, samplePrim, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    v, Ext.wk]
  omega

theorem encPostC_size_le (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encContTy (B 32))) :
    (encPostC K a).size ≤ a.size + 500 + 2 * bits K ∧
    compLitSize (encPostC K a) ≤ exprLitSize a + 200 := by
  simp only [encPostC, macInputE, etmBodyE, etmBody24E, pendFilterE, pendHitE,
    widenB, catB, takeKB, bytesTake, bytesDrop, bytesLen, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    natEq, boolOr, muKeys, muChal, muPend, muBad, muMk,
    letV, eAny, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    bits_8, bits_firstMsgHdrLen, v, Ext.wk]
  omega

private theorem hmForgeC_size_le (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy))))) :
    (hmForgeC K a).size ≤ a.size + 1200 + 3 * bits K ∧
    compLitSize (hmForgeC K a) ≤ exprLitSize a + 500 := by
  simp only [hmForgeC, hmForgeIdC, hmKeyIdC, muKeyIdEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    macInputE, etmBodyE, etmTagE,
    catB, takeKB, bytesTake, bytesDrop, bytesLen, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    natEq, natLe, boolOr, isSomeE, muKeys, muChal, muPend, muBad, muMk,
    letV, bindV, caseOptV, eFind, eLet, eCaseOpt, eCaseSum, samplePrim, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    bits_8, bits_24, bits_firstMsgHdrLen, v, Ext.wk]
  omega

private theorem m5IntASendTailC_size_le (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntASendTailC K_on p mst aSt (Δ := Δ)).size ≤ 4800 + 4 * bits K_on ∧
    compLitSize (m5IntASendTailC K_on p mst aSt (Δ := Δ)) ≤ 600 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: B 32 :: B 32 :: Δ
  let Γep : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPreTy ::
    .nat :: B 8318 :: Γsp
  let Γct : List PT := .prod (.opt (B authMaxWireLen)) muStTy :: Γep
  have hP1 := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: B 32 :: B 32 :: Δ) (v mst) (v p)
  have hP2 := m5PersistPreparedSendE_size_le (Γ := Γct) (v mst) (v p)
  have hF := finishAuthM5SendNoPE_size_le (Γ := B authMaxWireLen :: Γct)
    (v p) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    dummyMsgKeysE (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero) (pmsMsgPlain (v p)) (v mst)
  have hD := dummyMsgKeysE_size_le (Γ := B authMaxWireLen :: Γct)
  have hEnc := hmEncPreC_size_le K_on (Δ := .nat :: B 8318 :: Γsp)
    (.pair (armAJt (v aSt)) (.pair (.var .zero)
      (.pair (.var (.succ .zero)) (.pair (pmsMsgPlain (v p)) (armAMuSt (v aSt))))))
  have hPost := encPostC_size_le K_on
    (Δ := B 32 :: .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encContTy (.opt (B 32)) :: Γep)
    (.pair (.fst (.var (.succ .zero))) (.var .zero))
  have hNon := finishNonIdealSendKC_size_le (Δ := Δ) p mst
  have hB1 : bits 1 = 1 := by decide
  simp only [m5IntASendTailC, bindV, letV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    macInputE, etmBodyE, widenB, catB, litB, bytesTake, bytesDrop, bytesLen, natEq,
    armAJt, armASendKeys, armASaltKeys, armANextKey, armAMuSt, armAMk,
    pmsIsIdeal, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain, pmsSid,
    peIkAPk, pkbIkB, aNone, sampleChal, queryHmacEval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    liftPrimComp_size, liftPrimComp_litSize,
    Comp.size, Expr.size, compLitSize, exprLitSize,
    pqOpLitSize, pqxdhOps_opSize_inl, List.length_cons, List.length_nil,
    bits_0, bits_8, bits_firstMsgHdrLen, hB1, v, Ext.wk]
    at hP1 hP2 hF hD hEnc hPost hNon ⊢
  simp only [queryPrim, _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsKeys7,
    Comp.size, Expr.size, compLitSize, exprLitSize]
  constructor
  · grw [hP1.1, hP2.1, hF.1, hD.1, hEnc.1, hPost.1, hNon.1]; clear * -; omega
  · grw [hP1.2, hP2.2, hF.2, hD.2, hEnc.2, hPost.2, hNon.2]; clear * -; omega

theorem m5IntARecvSchedC_size_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).size ≤
      2800 + 6 * bits K_on + 2 * bits K_ro ∧
    compLitSize (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)) ≤ 1000 := by
  have hC := evalCorruptedTailKC_size_le
    (Γ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hI := evalIdealRootCacheKC_size_le K_on
    (Γ := idealAuthSessionTy :: authStateTy :: Δ) (m5Irc (v mst)) (iasSid (.var .zero)) (pmrDhR (v p))
  have hF := hmForgeC_size_le K_on
    (Δ := .prod .nat (.prod saltKeysTy .nat) :: .opt (.prod .nat (.prod saltKeysTy .nat)) ::
      .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.pair (armAJt (v aSt)) (.pair (.fst (.var .zero))
      (.pair (pmrAd (v p)) (.pair (pkmAeadCt (pmrMsg (v p))) (armAMuSt (v aSt))))))
  have hS1 := sameSaltKeyE_size_le
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.var .zero)) (iasSpqrSalt? (.var (.succ (.succ .zero))))
  have hS2 := saltBytesE_size_le
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.var .zero))
  have hW := iasMsgPlainWire_size_le
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.var (.succ (.succ .zero)))
  have hB1 : bits 1 = 1 := by decide
  simp only [m5IntARecvSchedC, bindV, letV, caseOptV, eCaseOpt, eCaseSum, eFind, eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
    natEq, bytesBeq, samplePrim, queryPrim,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrIsUncorr, pmrAd, pmrMsg, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasDrKey, iasRk1, iasCk1_1, iasSpqrSalt?, iasAd, iasAeadCt,
    asRoCache, asRootRoCache, m5Irc, m5Mkc,
    armAJt, armASendKeys, armASaltKeys, armANextKey, armAMuSt, armAMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    hB1, v, Ext.wk] at hC hI hF hS1 hS2 hW ⊢
  constructor
  · grw [hC.1, hI.1, hF.1, hS1.1, hS2.1, hW.1]; clear * -; omega
  · grw [hC.2, hI.2, hF.2, hS1.2, hS2.2, hW.2]

private theorem m5IntAFinishC_size_le (K_on : ℕ) (aSt : Expr pqxdhOps Δ armAStTy) :
    (m5IntAFinishC K_on aSt).size ≤ aSt.size + 400 + 6 * bits K_on ∧
    compLitSize (m5IntAFinishC K_on aSt) ≤ exprLitSize aSt + 50 := by
  simp only [m5IntAFinishC, dedupE, pendHitE, natEq, natLt, boolOr, bytesBeq, bytesTake,
    armAJt, armAMuSt, muPend, muBad, letV, bindV, mapMV, eMap, eAny, sampleChal, queryHmacEval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    bits_8, v, Ext.wk]
  omega

private theorem m5IntSSendTailC_size_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSSendTailC p mst sSt (Δ := Δ)).size ≤ 3500 ∧
    compLitSize (m5IntSSendTailC p mst sSt (Δ := Δ)) ≤ 300 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck : List PT := .prod (B 32) (B 32) :: .nat :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: spTy :: .opt spTy :: Γck
  have hP := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hF1 := finishAuthM5SendNoPE_size_le (Γ := B (8184 + 8) :: B 8184 :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero)))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst)
  have hF2 := finishAuthM5SendNoPE_size_le (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst)
  have hB1 : bits 1 = 1 := by decide
  simp only [m5IntSSendTailC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    macInputE, etmBodyE, etmBody24E, widenB, catB, takeKB, litB, bytesTake, bytesDrop, bytesLen,
    natEq, natLt,
    pmsIsIdeal, pmsDrKey, pmsCk1_0,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsRkCk,
    pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
    peIkAPk, pkbIkB, aNone,
    armSSIdx, armSSendCount, armSNonB2, armSForged, armSMk,
    sampleChal, queryHmacEval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    liftPrimComp_query_size, liftPrimComp_query_litSize, Comp.size, Expr.size, compLitSize, exprLitSize,
    pqOpLitSize, pqxdhOps_opSize_inl, List.length_cons, List.length_nil,
    bits_0, bits_8, bits_firstMsgHdrLen, hB1, v, Ext.wk] at hP hF1 hF2 ⊢
  constructor
  · grw [hP.1, hF1.1, hF2.1]; clear * -; omega
  · grw [hP.2, hF1.2, hF2.2]; clear * -; omega

private theorem m5IntSCheckDecC_size_le (pqrKey ck0 : Expr pqxdhOps Δ (B 32))
    (ad : Expr pqxdhOps Δ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) :
    (m5IntSCheckDecC pqrKey ck0 ad pqMsg aeadCt).size ≤
      pqrKey.size + ck0.size + ad.size + pqMsg.size + aeadCt.size + 120 ∧
    compLitSize (m5IntSCheckDecC pqrKey ck0 ad pqMsg aeadCt) =
      exprLitSize pqrKey + exprLitSize ck0 + exprLitSize ad +
      exprLitSize pqMsg + exprLitSize aeadCt := by
  simp [m5IntSCheckDecC, letV, bindV, caseOptV, isSomeE, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, v]; omega

theorem m5IntSRecvSchedC_size_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).size ≤
      1600 + bits K_on + 3 * bits K_ro ∧
    compLitSize (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)) ≤ 250 := by
  have hD1 := m5IntSCheckDecC_size_le
    (Δ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.snd (.snd (.fst (.var (.succ .zero))))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hC := evalCorruptedTailKC_size_le
    (Γ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hI := evalIdealRootCacheKC_size_le K_on
    (Γ := idealAuthSessionTy :: authStateTy :: Δ) (m5Irc (v mst)) (iasSid (.var .zero)) (pmrDhR (v p))
  have hD2 := m5IntSCheckDecC_size_le
    (Δ := .prod (.prod (B 32) (B 32)) idealRootCacheTy :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.snd (iasDrKey (.var (.succ .zero))))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hS := sameSaltKeyE_size_le
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.var .zero)) (iasSpqrSalt? (.var (.succ (.succ .zero))))
  have hW := iasMsgPlainWire_size_le
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.var (.succ (.succ .zero)))
  simp only [m5IntSRecvSchedC, bindV, letV, caseOptV, eAny, eFind,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
    bytesBeq, boolOr, samplePrim, queryPrim,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrIsUncorr, pmrAd, pmrMsg, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasDrKey, iasRk1, iasCk1_1, iasSpqrSalt?, iasAd, iasAeadCt,
    asRoCache, asRootRoCache, m5Irc, m5Mkc,
    armSSIdx, armSSendCount, armSNonB2, armSForged, armSMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    v, Ext.wk] at hD1 hC hI hD2 hS hW ⊢
  constructor
  · grw [hD1.1, hC.1, hI.1, hD2.1, hS.1, hW.1]; clear * -; omega
  · grw [hD1.2, hC.2, hI.2, hD2.2, hS.2, hW.2]; clear * -; omega

private theorem m5IntBSendTailC_size_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBSendTailC p mst bSt (Δ := Δ)).size ≤ 2800 ∧
    compLitSize (m5IntBSendTailC p mst bSt (Δ := Δ)) ≤ 60 := by
  have hU := finishUnifSendKC_size_le (Δ := .list (B 32) :: Δ) p mst
    (.zero : Var (.list (B 32) :: Δ) (.list (B 32)))
  simp only [m5IntBSendTailC, letV, bindV, armBJmk, armBNonB2, armBBornMk, armBTargetMk?,
    armBForged, armBMk, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, v, Ext.wk] at hU ⊢
  omega

private theorem m5IntBTagChalC_size_le (K_on : ℕ) (bSt : Var Γ₁ armBStTy)
    (mkKey : Expr pqxdhOps Δ mkKeyTy) (ad : Expr pqxdhOps Δ (B 8318))
    (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) [Ext Γ₁ Δ] :
    (m5IntBTagChalC K_on bSt mkKey ad aeadCt).size ≤
      mkKey.size + ad.size + aeadCt.size + 800 + bits K_on ∧
    compLitSize (m5IntBTagChalC K_on bSt mkKey ad aeadCt) ≤
      exprLitSize mkKey + exprLitSize ad + exprLitSize aeadCt + 250 := by
  let Γ6 : List PT := .opt mkKeyTy :: .list mkKeyTy :: B authMaxWireLen :: B 8318 :: mkKeyTy ::
    .prod mkKeyTy (.prod (B 8318) (B authMaxWireLen)) :: Δ
  have hEq1 := mkKeyEq_size_le (Γ := mkKeyTy :: Γ6) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
  have hEq2 := mkKeyEq_size_le (Γ := mkKeyTy :: Γ6) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
  simp only [m5IntBTagChalC, letV, bindV, eAny, eCaseOpt, natEq, natLe, boolOr,
    macInputE, etmBodyE, etmTagE, catB, takeKB, bytesTake, bytesDrop, bytesLen, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    armBJmk, armBNonB2, armBBornMk, armBTargetMk?, armBForged, armBMk,
    queryHmacEval, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    bits_8, bits_24, bits_firstMsgHdrLen, v, Ext.wk] at hEq1 hEq2 ⊢
  omega

private theorem m5IntBRecvPreC_size_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvPreC K_on K_ro mst p bSt (Δ := Δ)).size ≤
      1600 + bits K_on + 3 * bits K_ro ∧
    compLitSize (m5IntBRecvPreC K_on K_ro mst p bSt (Δ := Δ)) ≤ 450 := by
  have hC := evalCorruptedTailKC_size_le
    (Γ := .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ)
    (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))) (.snd (.fst (.var .zero)))
    (pmrAd (v p)) (pkmPqRatchetMsg (pmrMsg (v p))) (pkmAeadCt (pmrMsg (v p)))
  have hI := evalIdealRootCacheKC_size_le K_on
    (Γ := idealAuthSessionTy :: authStateTy :: Δ) (m5Irc (v mst)) (iasSid (.var .zero)) (pmrDhR (v p))
  have hS1 := saltBytesE_size_le
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) ::
      .prod (.prod (B 32) (B 32)) rootRoCacheLegTy :: .prod drKeyTy roCacheLegTy :: authStateTy :: Δ) (.snd (.var .zero))
  have hS2 := sameSaltKeyE_size_le
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.snd (.var .zero)) (iasSpqrSalt? (.var (.succ (.succ .zero))))
  have hS3 := saltBytesE_size_le
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) ::
      .prod (.prod (B 32) (B 32)) idealRootCacheTy :: idealAuthSessionTy :: authStateTy :: Δ) (.snd (.var .zero))
  have hW := iasMsgPlainWire_size_le
    (Γ := .prod (B 32) (.opt (B 32)) :: .opt (.prod (B 32) (.opt (B 32))) :: idealAuthSessionTy :: authStateTy :: Δ)
    (.var (.succ (.succ .zero)))
  simp only [m5IntBRecvPreC, bindV, letV, caseOptV, eAny, eFind,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
    bytesBeq, samplePrim, queryPrim,
    ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrIsUncorr, pmrAd, pmrMsg, pmrSameEph,
    pkmPqRatchetMsg, pkmAeadCt, iasSid, iasDrKey, iasRk1, iasCk1_1, iasSpqrSalt?, iasAd, iasAeadCt,
    asRoCache, asRootRoCache, m5Irc, m5Mkc, armBNonB2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    v, Ext.wk] at hC hI hS1 hS2 hS3 hW ⊢
  constructor
  · grw [hC.1, hI.1, hS1.1, hS2.1, hS3.1, hW.1]; clear * -; omega
  · grw [hC.2, hI.2, hS1.2, hS2.2, hS3.2, hW.2]; clear * -; omega

theorem m5IntBRecvSchedC_size_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).size ≤
      2500 + 2 * bits K_on + 3 * bits K_ro ∧
    compLitSize (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)) ≤ 720 := by
  have hPre := m5IntBRecvPreC_size_le K_on K_ro (Δ := Δ) mst p bSt
  have hTag := m5IntBTagChalC_size_le K_on
    (Δ := mkKeyTy :: .prod m5RecvSchedResTy (.prod (.list (B 32)) (.opt mkKeyTy)) :: Δ)
    bSt (.var .zero) (pmrAd (v p)) (pkmAeadCt (pmrMsg (v p)))
  simp only [m5IntBRecvSchedC, bindV, caseOptV, liftPrimComp_hm_size, liftPrimComp_hm_litSize,
    pmrAd, pmrMsg, pkmAeadCt, armBJmk, armBBornMk, armBTargetMk?, armBForged, armBMk,
    Comp.size, Expr.size, compLitSize, exprLitSize, v, Ext.wk] at hPre hTag ⊢
  omega

private theorem m5IntSendKC_wrap_size_le {Γ0 : List PT}
    (eMst : Expr pqxdhOps Γ0 authM5StateTy)
    (eArm : Expr pqxdhOps (authM5StateTy :: Γ0) intArmStateTy)
    (eX : Expr pqxdhOps (intArmStateTy :: authM5StateTy :: Γ0) sendQTy)
    (eBu : Expr pqxdhOps (sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy)
    (eCond : Expr pqxdhOps (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
      sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) .bool)
    (eNone1 : Expr pqxdhOps (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
      sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm)
    (cPrep : Comp pqxdhOps pqPrimIface (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
      sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) (.opt preparedM5SendTy))
    (eNone2 : Expr pqxdhOps (.opt preparedM5SendTy ::
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
      sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm)
    (cA : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy ::
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
        sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5 armAStTy))
    (cS : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy ::
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
        sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5 armSStTy))
    (cB : Comp pqxdhOps pqPrimIface
      (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy ::
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
        sendQTy :: intArmStateTy :: authM5StateTy :: Γ0)
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5 armBStTy))
    {sP lP sA lA sS lS sB lB sN1 lN1 sN2 lN2 sC lC S_B L_B : ℕ}
    (hP : cPrep.size ≤ sP ∧ compLitSize cPrep ≤ lP)
    (hA : cA.size ≤ sA ∧ compLitSize cA ≤ lA)
    (hS : cS.size ≤ sS ∧ compLitSize cS ≤ lS)
    (hB : cB.size ≤ sB ∧ compLitSize cB ≤ lB)
    (hN1 : eNone1.size ≤ sN1 ∧ exprLitSize eNone1 ≤ lN1)
    (hN2 : eNone2.size ≤ sN2 ∧ exprLitSize eNone2 ≤ lN2)
    (hCond : eCond.size ≤ sC ∧ exprLitSize eCond ≤ lC)
    (hE : eMst.size + eArm.size + eX.size + eBu.size ≤ 15 ∧
      exprLitSize eMst + exprLitSize eArm + exprLitSize eX + exprLitSize eBu = 0)
    (hTotS : 65 + sC + sN1 + sP + sN2 + sA + sS + sB ≤ S_B)
    (hTotL : lC + lN1 + lP + lN2 + lA + lS + lB ≤ L_B) :
    (letV eMst fun _ =>
      letV eArm fun arm =>
      letV eX fun _ =>
      letV eBu fun _ =>
      Comp.ite eCond (.ret eNone1) <|
        bindV (liftPrimComp cPrep) fun p? =>
        caseOptV (v p?) (.ret eNone2) fun _ =>
        caseSumV (v arm)
          (fun _ => bindV cA fun r => .ret (.pair (.fst (v r)) (.inl (.snd (v r)))))
          (fun sb => caseSumV (v sb)
            (fun _ => bindV cS fun r => .ret (.pair (.fst (v r)) (.inr (.inl (.snd (v r))))))
            (fun _ => bindV (liftPrimComp cB) fun r => .ret (.pair (.fst (v r)) (.inr (.inr (.snd (v r)))))))).size ≤ S_B ∧
    compLitSize (letV eMst fun _ =>
      letV eArm fun arm =>
      letV eX fun _ =>
      letV eBu fun _ =>
      Comp.ite eCond (.ret eNone1) <|
        bindV (liftPrimComp cPrep) fun p? =>
        caseOptV (v p?) (.ret eNone2) fun _ =>
        caseSumV (v arm)
          (fun _ => bindV cA fun r => .ret (.pair (.fst (v r)) (.inl (.snd (v r)))))
          (fun sb => caseSumV (v sb)
            (fun _ => bindV cS fun r => .ret (.pair (.fst (v r)) (.inr (.inl (.snd (v r))))))
            (fun _ => bindV (liftPrimComp cB) fun r => .ret (.pair (.fst (v r)) (.inr (.inr (.snd (v r)))))))) ≤ L_B := by
  simp only [letV, bindV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    liftPrimComp_hm_size, liftPrimComp_hm_litSize, Comp.size, Expr.size, compLitSize, exprLitSize,
    v, Ext.wk]
  omega

private theorem m5IntSendKC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendKC S F opk).size ≤
      12700 + 12 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro ∧
    compLitSize (m5IntSendKC S F opk) ≤ 1070 := by
  let Γ0 : List PT := [.prod (.prod authM5StateTy intArmStateTy) sendQTy]
  let Γ4 : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy ::
    sendQTy :: intArmStateTy :: authM5StateTy :: Γ0
  have hPrep := prepareAuthM5SendKC_size_le false S F.K_on F.K_ro opk (Δ := Γ4) (.bool false)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) sendQTy)
  have hA := m5IntASendTailC_size_le F.K_on
    (Δ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armAStTy)
  have hS := m5IntSSendTailC_size_le
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armSStTy)
  have hB := m5IntBSendTailC_size_le
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) preparedM5SendTy)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ4) armBStTy)
  have hB1 := bumpSendCountIfSE_size_le (Γ := Γ4)
    (v (Δ := Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) intArmStateTy))
  have hB2 := bumpSendCountIfSE_size_le (Γ := .opt preparedM5SendTy :: Γ4)
    (v (Δ := .opt preparedM5SendTy :: Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) intArmStateTy))
  have hN1 : (Expr.pair (.pair aNone (v (Δ := Γ4) (.zero : Var (authM5StateTy :: Γ0) _)))
      (bumpSendCountIfSE (v (Δ := Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) _)))).size ≤ 50 ∧
      exprLitSize (Expr.pair (.pair aNone (v (Δ := Γ4) (.zero : Var (authM5StateTy :: Γ0) _)))
      (bumpSendCountIfSE (v (Δ := Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) _)))) ≤ 0 := by
    simp only [aNone, Expr.size, exprLitSize, v, Ext.wk] at hB1 ⊢; omega
  have hN2 : (Expr.pair (.pair aNone (v (Δ := .opt preparedM5SendTy :: Γ4) (.zero : Var (authM5StateTy :: Γ0) _)))
      (bumpSendCountIfSE (v (Δ := .opt preparedM5SendTy :: Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) _)))).size ≤ 50 ∧
      exprLitSize (Expr.pair (.pair aNone (v (Δ := .opt preparedM5SendTy :: Γ4) (.zero : Var (authM5StateTy :: Γ0) _)))
      (bumpSendCountIfSE (v (Δ := .opt preparedM5SendTy :: Γ4) (.zero : Var (intArmStateTy :: authM5StateTy :: Γ0) _)))) ≤ 0 := by
    simp only [aNone, Expr.size, exprLitSize, v, Ext.wk] at hB2 ⊢; omega
  have hCond : (if opk then Expr.not (isSomeE (pkbOpkB? (v (Δ := Γ4) (.zero : Var Γ4 _))))
      else isSomeE (pkbOpkB? (v (Δ := Γ4) (.zero : Var Γ4 _)))).size ≤ 15 ∧
      exprLitSize (if opk then Expr.not (isSomeE (pkbOpkB? (v (Δ := Γ4) (.zero : Var Γ4 _))))
      else isSomeE (pkbOpkB? (v (Δ := Γ4) (.zero : Var Γ4 _)))) ≤ 0 := by
    cases opk <;> (
      simp only [isSomeE, pkbOpkB?, v, Ext.wk, ite_true, ite_false, Bool.false_eq_true]
      simp only [Expr.size, exprLitSize]; omega)
  have hPrep' : (AuthM5KBase.prepareAuthM5SendKC false S F.K_on F.K_ro opk (Δ := Γ4) (.bool false)
      (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
      (.zero : Var (sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) sendQTy)).size ≤
      1355 + 8 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro ∧
      compLitSize (AuthM5KBase.prepareAuthM5SendKC false S F.K_on F.K_ro opk (Δ := Γ4) (.bool false)
        (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
        (.zero : Var (sendQTy :: intArmStateTy :: authM5StateTy :: Γ0) sendQTy)) ≤ 100 := by
    simp only [Expr.size, exprLitSize] at hPrep; omega
  exact m5IntSendKC_wrap_size_le _ _ _ _ _ _ _ _ _ _ _ hPrep' hA hS hB hN1 hN2 hCond
    ⟨by simp only [Expr.size, v, Ext.wk]; omega, by simp only [exprLitSize, v, Ext.wk]⟩
    (by clear * -; omega) (by clear * -; omega)

private theorem m5IntRecvKC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvKC S F opk).size ≤
      10800 + 19 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 8 * bits F.K_ro ∧
    compLitSize (m5IntRecvKC S F opk) ≤ 2200 := by
  let Γ0 : List PT := [.prod (.prod authM5StateTy intArmStateTy) recvQTy]
  let Γ3 : List PT := recvQTy :: intArmStateTy :: authM5StateTy :: Γ0
  have hPrep := prepareAuthM5RecvKC_size_le false S F.K_on opk (Δ := Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var Γ3 recvQTy)
  have hA := m5IntARecvSchedC_size_le F.K_on F.K_ro
    (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armAStTy)
  have hS := m5IntSRecvSchedC_size_le F.K_on F.K_ro
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armSStTy)
  have hB := m5IntBRecvSchedC_size_le F.K_on F.K_ro
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3)
    (.zero : Var (authM5StateTy :: Γ0) authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) preparedM5RecvTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3) armBStTy)
  let Γfin : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy ::
    .prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RecvSchedResTy intArmStateTy ::
    preparedM5RecvTy :: .opt preparedM5RecvTy :: Γ3
  have hFin := finishAuthM5RecvKC_size_le false S F.K_on (Δ := Γfin)
    (.zero : Var Γfin _) (.fst (.var (.succ .zero)))
  unfold m5IntRecvKC
  simp only [letV, bindV, caseOptV, caseSumV, pmrTag, aNone,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    liftPrimComp_hm_size, liftPrimComp_hm_litSize, Comp.size, Expr.size, compLitSize, exprLitSize,
    v, Ext.wk] at hPrep hA hS hB hFin ⊢
  omega

private theorem m5IntInitLegC_size_le (S : Setup) (b : QueryBudget) :
    (m5IntInitLegC S b).size ≤
      200 + 3 * bits (intArmMA S b) + bits (intArmMS S b) +
        bits (intArmMA S b + intArmMS S b) + bits (intArmMA S b + intArmMS S b + intArmMB S b) ∧
    compLitSize (m5IntInitLegC S b) ≤ 10 := by
  simp only [m5IntInitLegC, bindV, letV, natLt,
    armAMk, armSMk, armBMk, emptyMuE, muMk, emptyAuthM5StateE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
    sampleChal, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, bits_0, v, Ext.wk]
  omega

private theorem m5IntFinishLegC_size_le (K_on : ℕ) :
    (m5IntFinishLegC K_on).size ≤ 450 + 6 * bits K_on ∧
    compLitSize (m5IntFinishLegC K_on) ≤ 50 := by
  have hA := m5IntAFinishC_size_le K_on (Δ := [armAStTy, intArmStateTy]) (.var .zero)
  simp only [m5IntFinishLegC, caseSumV, armSForged, armBForged,
    Comp.size, Expr.size, compLitSize, exprLitSize, v, Ext.wk] at hA ⊢
  omega

end LegSize

/-! ## Section 4: Atomic Component Bounds (`prfHmacM5{Init,Handle,Finish}C`) -/

theorem prfHmacM5InitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitC S b).cost ≤ 800 + 9 * Nat.log 2 S.N_sess_tot := by
  have hc := m5IntInitLegC_cost_le S b
  have hr := m5IntInitLegC_r64_eq S b
  have hm := mapComp_cost_two_mul_le tlPrfHmac (m5IntInitLegC S b)
  have he := emptyRoBothAvlE_cost_le
    (Γ := [embedTy (.prod .unit (.prod authM5StateTy intArmStateTy)), .unit])
  have hm' : (mapComp tlPrfHmac (m5IntInitLegC S b)).cost ≤ 270 + 9 * Nat.log 2 S.N_sess_tot := by omega
  dsimp only [prfHmacM5InitC]
  simp only [Comp.cost, Expr.cost, Expr.v0]
  exact (Nat.add_le_add_right (Nat.add_le_add hm' (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left he _) _) _) _) _)) _).trans (by omega)

theorem prfHmacM5InitC_queries_prim (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have hq := m5IntInitLegC_prim_eq S b
  have hm := mapComp_queries_le tlPrfHmac chalPrimW chalWS authChalIfacePrimQueryWeight
    tlPrfHmac_chalPrimW (m5IntInitLegC S b)
  apply Nat.eq_zero_of_le_zero
  dsimp only [prfHmacM5InitC]
  simp only [Comp.queries, Nat.add_zero]
  exact hm.trans (le_of_eq hq)

theorem m5IntBaseArmC_cost_le (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
        _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    {Γ : List (Ty pqAtomicSig)} {C R : ℕ}
    (hc : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).cost ≤ C)
    (hr : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries
        (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) ≤ R) :
    2 * (m5IntBaseArmC S step (Γ := Γ)).cost ≤ 3 * C + 78 * R + 120 := by
  let leg : Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] _ :=
    letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  have hL : 2 * (AuthM5KBase.liftM5PrimChal1 tlPrfHmac leg
      (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero) :
        Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _) :
      Comp pqAtomicOps pqPrfHmacIface (embedTy arg :: intShadowStTy :: Γ) _).cost ≤
      2 * (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero) :
        Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _).cost + 4 +
      3 * leg.cost + 78 * leg.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) :=
    liftM5PrimChal1_cost_two_mul_le tlPrfHmac leg _
  have hc' : leg.cost ≤ C + 8 := by
    dsimp only [leg, letV]
    refine le_trans (letC_cost_le _ _ (letC_cost_le _ _ hc)) ?_
    simp only [Expr.cost]; omega
  have hr' : leg.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) ≤ R := by
    dsimp only [leg, letV]; rw [queries_letC, queries_letC]; exact hr
  have hArg : (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero) :
      Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _).cost = 5 := rfl
  change 2 * (Comp.bind (AuthM5KBase.liftM5PrimChal1 tlPrfHmac leg
      (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero) :
        Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _) :
      Comp pqAtomicOps pqPrfHmacIface (embedTy arg :: intShadowStTy :: Γ) _)
      (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2))))).cost ≤ _
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2]
  omega

theorem m5IntBaseArmC_queries_le (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
        _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    {Γ : List (Ty pqAtomicSig)} {Q : ℕ}
    (hq : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    (m5IntBaseArmC S step (Γ := Γ)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  let leg : Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] _ :=
    letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  have hL := liftM5PrimChal1_queries_le tlPrfHmac chalPrimW chalWS authChalIfacePrimQueryWeight
    tlPrfHmac_chalPrimW leg
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _)
  have hq' : leg.queries primW primWS ≤ Q := by
    dsimp only [leg, letV]; rw [queries_letC, queries_letC]; exact hq
  change (Comp.bind (AuthM5KBase.liftM5PrimChal1 tlPrfHmac leg
      (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _))
      (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2))))).queries
        authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q
  simp only [Comp.queries, Nat.add_zero]
  exact hL.trans hq'

theorem m5IntBaseArmC_size_le (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
        _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    {Γ : List (Ty pqAtomicSig)} {S0 L0 : ℕ}
    (hs : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).size ≤ S0)
    (hl : compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)) ≤ L0) :
    (m5IntBaseArmC S step (Γ := Γ)).size ≤ 10 * S0 + L0 + 130 := by
  let leg : Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] _ :=
    letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  have hL : (AuthM5KBase.liftM5PrimChal1 tlPrfHmac leg
      (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero) :
        Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _) :
      Comp pqAtomicOps pqPrfHmacIface (embedTy arg :: intShadowStTy :: Γ) _).size ≤
      (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero) :
        Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _).size + 2 +
      10 * leg.size + compLitSize leg :=
    liftM5PrimChal1_size_le tlPrfHmac tlPrfHmac_sizeLe leg _
  have hs' : leg.size ≤ S0 + 10 := by
    dsimp only [leg, letV]
    refine le_trans (letC_size_le _ _ (letC_size_le _ _ hs)) ?_
    simp only [Expr.size]; omega
  have hl' : compLitSize leg ≤ L0 := by
    dsimp only [leg, letV]
    refine le_trans (letC_litSize_le _ _ (letC_litSize_le _ _ hl)) ?_
    simp only [exprLitSize]; omega
  have hArg : (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero) :
      Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _).size = 5 := rfl
  change (Comp.bind (AuthM5KBase.liftM5PrimChal1 tlPrfHmac leg
      (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero) :
        Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _) :
      Comp pqAtomicOps pqPrfHmacIface (embedTy arg :: intShadowStTy :: Γ) _)
      (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2))))).size ≤ _
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v2]
  omega

private theorem m5IntSendArmC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendArmC S F opk).cost ≤
      624000 + 155100 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2070) := by
  have hL := liftM5Comp1_cost_two_mul_le tlPrfHmac (m5IntSendKC S F opk)
    (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
      Expr pqAtomicOps [authSendQAtomicTy, intShadowStTy, (authCodec S).Q] _)
  have hc := m5IntSendKC_cost_le S F opk
  have hr := m5IntSendKC_r64_eq S F opk
  have hSy := syncM5ShadowRespC_cost_le (I := pqPrfHmacIface) F.K_cap
    (Γ := [embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm,
      authSendQAtomicTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
  have hArg : (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
      Expr pqAtomicOps [authSendQAtomicTy, intShadowStTy, (authCodec S).Q] _).cost = 8 := rfl
  simp only [Expr.cost, Expr.v0, Expr.v2] at hSy
  have hL' : (AuthM5KBase.liftM5Comp1 tlPrfHmac (m5IntSendKC S F opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
        Expr pqAtomicOps [authSendQAtomicTy, intShadowStTy, (authCodec S).Q] _)).cost ≤
      622510 + 155100 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro := by omega
  dsimp only [m5IntSendArmC]
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  exact (Nat.add_le_add_right (Nat.add_le_add hL' (Nat.add_le_add_right (Nat.add_le_add_right hSy _) _)) _).trans (by omega)

private theorem m5IntRecvArmC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvArmC S F opk).cost ≤
      593000 + 1200 * F.K_on + 42300 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2070) := by
  have hL := liftM5Comp1_cost_two_mul_le tlPrfHmac (m5IntRecvKC S F opk)
    (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
      Expr pqAtomicOps [authRecvQAtomicTy, intShadowStTy, (authCodec S).Q] _)
  have hc := m5IntRecvKC_cost_le S F opk
  have hr := m5IntRecvKC_r64_eq S F opk
  have hSy := syncM5ShadowRespC_cost_le (I := pqPrfHmacIface) F.K_cap
    (Γ := [embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm,
      authRecvQAtomicTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
  have hArg : (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
      Expr pqAtomicOps [authRecvQAtomicTy, intShadowStTy, (authCodec S).Q] _).cost = 8 := rfl
  simp only [Expr.cost, Expr.v0, Expr.v2] at hSy
  have hL' : (AuthM5KBase.liftM5Comp1 tlPrfHmac (m5IntRecvKC S F opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
        Expr pqAtomicOps [authRecvQAtomicTy, intShadowStTy, (authCodec S).Q] _)).cost ≤
      592510 + 1200 * F.K_on + 42300 * min F.K_on S.N_dh + 945 * F.K_ro := by omega
  dsimp only [m5IntRecvArmC]
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  exact (Nat.add_le_add_right (Nat.add_le_add hL' (Nat.add_le_add_right (Nat.add_le_add_right hSy _) _)) _).trans (by omega)

theorem m5IntRoArm_cost_le (S : Setup) (F : AuthKindFuels) :
    (Comp.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).cost ≤
      4420 * bits F.K_cap + 1570 := by
  have hR := roM5ShadowArmC_cost_le aiPrfHmac false F.K_cap
    (Γ := [PB 192, intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hR ⊢
  exact (Nat.add_le_add_right (Nat.add_le_add_right hR _) _).trans (by omega)

theorem m5IntRoRootArm_cost_le (S : Setup) (F : AuthKindFuels) :
    (Comp.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).cost ≤
      4420 * bits F.K_cap + 1570 := by
  have hR := roRootM5ShadowArmC_cost_le aiPrfHmac false F.K_cap
    (Γ := [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0
  have hAdd := addNonB2IfSBAtomicE_cost
    (Γ := [.prod (authCodec S).R _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5ShadowStTy,
      .prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.snd .v2) (.fst .v1)
  have h1 := _root_.ReductionDsl.one_le_bits F.K_cap
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hR hAdd ⊢
  exact (Nat.add_le_add_right (Nat.add_le_add hR (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hAdd _) _) _) _) _)) _).trans (by omega)

theorem prfHmacM5HandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacM5HandleC S F).cost ≤
      625000 + 155100 * F.K_on + 42300 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2095) := by
  unfold prfHmacM5HandleC
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _
    (B := 625000 + 155100 * F.K_on + 42300 * min F.K_on S.N_dh + 945 * F.K_ro +
      (8500 * bits F.K_cap + 2070))
    ?_ ?_ ?_ ?_
    (le_trans (m5IntSendArmC_cost_le S F true) (by omega))
    (le_trans (m5IntSendArmC_cost_le S F false) (by omega))
    (le_trans (m5IntRecvArmC_cost_le S F true) (by omega))
    (le_trans (m5IntRecvArmC_cost_le S F false) (by omega))
    (le_trans (m5IntRoArm_cost_le S F) (by omega))
    (le_trans (m5IntRoRootArm_cost_le S F) (by omega))
    ?_ ?_) ?_
  · have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst u => m5InitPrin1KeyB false F.K_on mst u)
      (m5InitPrin1KeyB_cost_le false F.K_on _ _) (le_of_eq (m5InitPrin1KeyB_r64_eq false F.K_on _ _))
    omega
  · have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst u => m5CorruptB false F.K_on mst u)
      (m5CorruptB_cost_le false F.K_on _ _) (le_of_eq (m5CorruptB_r64_eq false F.K_on _ _))
    omega
  · have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenSpkB false F.K_on mst x)
      (m5GenSpkB_cost_le false F.K_on _ _) (m5GenSpkB_r64_le false F.K_on _ _)
    omega
  · have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenOpkB false F.K_on mst x)
      (m5GenOpkB_cost_le false F.K_on _ _) (le_of_eq (m5GenOpkB_r64_eq false F.K_on _ _))
    omega
  · simp only [Comp.cost, Expr.cost, Expr.v1]
    have hNone : (aNoneAtomicE (Γ := [])).cost ≤ 30 := by decide
    change (aNoneAtomicE (Γ := [])).cost + 1 + 1 + 1 ≤ _
    omega
  · have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst sk => m5RegisterB false mst sk)
      (m5RegisterB_cost_le false _ _) (le_of_eq (m5RegisterB_r64_eq false _ _))
    omega
  · simp only [Expr.cost]; omega

theorem prfHmacM5HandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : intShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (prfHmacM5HandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      625000 + 155100 * F.K_on + 42300 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2095) := by
  let _ := hk; exact (Comp.costAt_le_cost _ _).trans (prfHmacM5HandleC_cost_le S F)

theorem prfHmacM5HandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : intShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (prfHmacM5HandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 := by
  unfold prfHmacM5HandleC
  exact le_trans (dispatchAuthQ_v1_costAt_kind1_le
    _ _ _ _ _ _ _ _ _ _ _ _ s q .nil (B₁ := 4420 * bits F.K_cap + 1570) hk
    (m5IntRoArm_cost_le S F) (m5IntRoRootArm_cost_le S F)) (by omega)

private theorem m5IntWrapSync_queries_le {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (cap : ℕ)
    (c : Comp pqAtomicOps pqPrfHmacIface (a :: intShadowStTy :: Γ)
      (embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm))
    {B : ℕ} (hc : c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ B) :
    (Comp.bind c (.bind (AuthM5KBase.syncM5ShadowRespC (I := pqPrfHmacIface) cap (.fst .v0) (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ B := by
  simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero]; exact hc

theorem prfHmacM5HandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacM5HandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * S.N_dh + 20 := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSend : ∀ opk : Bool,
      (m5IntSendArmC S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
        26 * S.N_dh + 20 := fun opk =>
    m5IntWrapSync_queries_le F.K_cap _
      ((liftM5Comp1_queries_le tlPrfHmac chalPrimW chalWS authChalIfacePrimQueryWeight
        tlPrfHmac_chalPrimW (m5IntSendKC S F opk) _).trans
        ((m5IntSendKC_prim_le S F opk).trans (by omega)))
  have hRecv : ∀ opk : Bool,
      (m5IntRecvArmC S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
        26 * S.N_dh + 20 := fun opk =>
    m5IntWrapSync_queries_le F.K_cap _
      ((liftM5Comp1_queries_le tlPrfHmac chalPrimW chalWS authChalIfacePrimQueryWeight
        tlPrfHmac_chalPrimW (m5IntRecvKC S F opk) _).trans
        ((m5IntRecvKC_prim_le S F opk).trans (by omega)))
  unfold prfHmacM5HandleC
  refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ (hSend true) (hSend false) (hRecv true) (hRecv false) ?_ ?_ ?_ ?_
  · exact (m5IntBaseArmC_queries_le S _ (m5InitPrin1KeyB_prim_le false F.K_on _ _)).trans (by omega)
  · exact (m5IntBaseArmC_queries_le S _ (Q := 0) (by change Comp.queries primW primWS _ ≤ 0; rw [m5CorruptB_prim_eq])).trans (by omega)
  · exact (m5IntBaseArmC_queries_le S _ (m5GenSpkB_prim_le false F.K_on _ _)).trans (by omega)
  · exact (m5IntBaseArmC_queries_le S _ (m5GenOpkB_prim_le false F.K_on _ _)).trans (by omega)
  · simp only [Comp.queries, Nat.add_zero]
    exact (le_of_eq (roM5ShadowArmC_queries_zero aiPrfHmac false authChalIfacePrimQueryWeight F.K_cap
      (Γ := [PB 192, intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0)).trans (Nat.zero_le _)
  · simp only [Comp.queries, Nat.add_zero]
    exact (le_of_eq (roRootM5ShadowArmC_queries_zero aiPrfHmac false authChalIfacePrimQueryWeight F.K_cap
      (Γ := [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0)).trans (Nat.zero_le _)
  · simp only [Comp.queries]; omega
  · exact (m5IntBaseArmC_queries_le S _ (m5RegisterB_prim_le false _ _)).trans (by omega)

theorem prfHmacM5FinishC_cost_le (F : AuthKindFuels) :
    (prfHmacM5FinishC F).cost ≤ 200 + 37500 * F.K_on + 149243 * F.K_on ^ 2 := by
  have hL : 2 * (prfHmacM5FinishC F).cost ≤
      2 * (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).cost + 4 +
      3 * (m5IntFinishLegC F.K_on).cost +
      78 * (m5IntFinishLegC F.K_on).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) :=
    liftM5Comp1_cost_two_mul_le tlPrfHmac (m5IntFinishLegC F.K_on)
      (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _)
  have hc := m5IntFinishLegC_cost_le F.K_on
  have hr := m5IntFinishLegC_r64_eq F.K_on
  have hArg : (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).cost = 2 := rfl
  omega

theorem prfHmacM5FinishC_queries_prim (F : AuthKindFuels) :
    (prfHmacM5FinishC F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have hL : (prfHmacM5FinishC F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      (m5IntFinishLegC F.K_on).queries chalPrimW chalWS :=
    liftM5Comp1_queries_le tlPrfHmac chalPrimW chalWS authChalIfacePrimQueryWeight
      tlPrfHmac_chalPrimW (m5IntFinishLegC F.K_on)
      (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _)
  have hq := m5IntFinishLegC_prim_eq F.K_on
  exact Nat.eq_zero_of_le_zero (hL.trans (le_of_eq hq))

/-! ## Section 5: Exported Program Bounds (`totalCost`, `q_prim`, `size`, `blocks`, `costByKind`) -/

theorem stepCostBudget_ge_floor (S : Setup) (b : QueryBudget) :
    498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot ≤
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
        1024 * Nat.log 2 S.N_sess_tot) +
      (32768 * (b.q_total * min b.q_total S.N_sess_tot) + 32768 * min b.q_total S.N_sess_tot +
        1024 * (b.q_total * Nat.log 2 S.N_dh) + 1024 * Nat.log 2 S.N_dh +
        1024 * (b.q_total * Nat.log 2 S.N_sess_tot) +
        2048 * min b.q_total S.N_dh ^ 2 +
        256 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot)) := by ring
  rw [hEq]; exact Nat.le_add_right _ _

theorem prfHmacM5_1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [prfHmacM5_1KeyKindProg, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfHmacM5InitC_cost_le S b
  have hHandle0 := prfHmacM5HandleC_cost_le S F
  have hFinish0 := prfHmacM5FinishC_cost_le F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hStep : (prfHmacM5HandleC S F).cost + 32 ≤
      653000 + 174100 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * ((prfHmacM5HandleC S F).cost + 32) ≤
      653000 * b.q_total + 174100 * b.q_total ^ 2 +
        32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * ((prfHmacM5HandleC S F).cost + 32)
      _ ≤ b.q_total * (653000 + 174100 * b.q_total + 32768 * min b.q_total S.N_dh) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 653000 * b.q_total + 174100 * b.q_total ^ 2 +
            32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  clear hHandle0 hStep hKro hKdh hMdQ hCap hCodec
  refine le_trans ?_ (stepCostBudget_ge_floor S b)
  omega

theorem prfHmacM5_1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  let F := AuthKindFuels.ofBudget S b
  have hI := prfHmacM5InitC_queries_prim S b
  have hH := prfHmacM5HandleC_queries_prim_le S F
  have hF := prfHmacM5FinishC_queries_prim F
  dsimp only [prfHmacM5_1KeyKindProg, CostedReduction.totalQueries]
  unfold primQueryBudget
  nlinarith

theorem m5IntShared_size_le (S : Setup) (b : QueryBudget) (F : AuthKindFuels)
    (hbOn : bits F.K_on ≤ bits (stepCostBudget S b))
    (hbAvl : bits (avlHeightCap F.K_cap) ≤ bits (stepCostBudget S b)) :
    (prfHmacM5InitC S b).size ≤ 3000 + 60 * bits (stepCostBudget S b) ∧
    (prfHmacM5FinishC F).size ≤ 5000 + 60 * bits (stepCostBudget S b) ∧
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst u => m5InitPrin1KeyB false F.K_on mst u)).size ≤
      3200 + 10 * bits (stepCostBudget S b) ∧
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst u => m5CorruptB false F.K_on mst u)).size ≤
      3700 + 20 * bits (stepCostBudget S b) ∧
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenSpkB false F.K_on mst x)).size ≤
      4700 + 20 * bits (stepCostBudget S b) ∧
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenOpkB false F.K_on mst x)).size ≤
      3700 + 10 * bits (stepCostBudget S b) ∧
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst sk => m5RegisterB false mst sk)).size ≤ 3200 ∧
    (Comp.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).size ≤
      2400 + 2 * bits (stepCostBudget S b) ∧
    (Comp.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).size ≤
      2550 + 2 * bits (stepCostBudget S b) := by
  rcases ofBudget_int_size_bits S b with ⟨_, _, _, _, hbMA, hbMS, hbMAS, hbMAll⟩
  have hInit : (prfHmacM5InitC S b).size ≤ 3000 + 60 * bits (stepCostBudget S b) := by
    have hLeg := m5IntInitLegC_size_le S b
    have hM := mapComp_size_le tlPrfHmac tlPrfHmac_sizeLe (m5IntInitLegC S b)
    have hE := emptyRoBothAvlE_size_le
      (Γ := [embedTy (.prod .unit (.prod authM5StateTy intArmStateTy)), .unit])
    dsimp only [prfHmacM5InitC]; simp only [Comp.size, Expr.size, Expr.v0]
    exact (Nat.add_le_add_right (Nat.add_le_add hM (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.add_le_add_left hE _) _) _) _) _)) _).trans (by omega)
  have hFin : (prfHmacM5FinishC F).size ≤ 5000 + 60 * bits (stepCostBudget S b) := by
    have hLeg := m5IntFinishLegC_size_le F.K_on
    have hL : (prfHmacM5FinishC F).size ≤
        (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).size + 2 +
        10 * (m5IntFinishLegC F.K_on).size + compLitSize (m5IntFinishLegC F.K_on) :=
      liftM5Comp1_size_le tlPrfHmac tlPrfHmac_sizeLe (m5IntFinishLegC F.K_on)
        (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _)
    have hArg : (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).size = 2 := rfl
    omega
  have hB1 : (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst u => m5InitPrin1KeyB false F.K_on mst u)).size ≤
      3200 + 10 * bits (stepCostBudget S b) := by
    have h := m5InitPrin1KeyB_size_le false F.K_on
      (Δ := [.nat, authM5StateTy, .prod authM5StateTy .nat])
      (.zero : Var [authM5StateTy, .prod authM5StateTy .nat] _)
      (.zero : Var [.nat, authM5StateTy, .prod authM5StateTy .nat] _)
    have hM := m5IntBaseArmC_size_le S (Γ := [(authCodec S).Q])
      (fun mst u => m5InitPrin1KeyB false F.K_on mst u) h.1 h.2
    omega
  have hB2 : (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst u => m5CorruptB false F.K_on mst u)).size ≤
      3700 + 20 * bits (stepCostBudget S b) := by
    have h := m5CorruptB_size_le false F.K_on
      (Δ := [.nat, authM5StateTy, .prod authM5StateTy .nat])
      (.zero : Var [authM5StateTy, .prod authM5StateTy .nat] _)
      (.zero : Var [.nat, authM5StateTy, .prod authM5StateTy .nat] _)
    have hM := m5IntBaseArmC_size_le S (Γ := [(authCodec S).Q])
      (fun mst u => m5CorruptB false F.K_on mst u) h.1 h.2
    omega
  have hB3 : (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenSpkB false F.K_on mst x)).size ≤
      4700 + 20 * bits (stepCostBudget S b) := by
    have h := m5GenSpkB_size_le false F.K_on
      (Δ := [.prod .nat .nat, authM5StateTy, .prod authM5StateTy (.prod .nat .nat)])
      (.zero : Var [authM5StateTy, .prod authM5StateTy (.prod .nat .nat)] _)
      (.zero : Var [.prod .nat .nat, authM5StateTy, .prod authM5StateTy (.prod .nat .nat)] _)
    have hM := m5IntBaseArmC_size_le S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenSpkB false F.K_on mst x) h.1 h.2
    omega
  have hB4 : (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenOpkB false F.K_on mst x)).size ≤
      3700 + 10 * bits (stepCostBudget S b) := by
    have h := m5GenOpkB_size_le false F.K_on
      (Δ := [.prod .nat (.prod .nat .nat), authM5StateTy, .prod authM5StateTy (.prod .nat (.prod .nat .nat))])
      (.zero : Var [authM5StateTy, .prod authM5StateTy (.prod .nat (.prod .nat .nat))] _)
      (.zero : Var [.prod .nat (.prod .nat .nat), authM5StateTy, .prod authM5StateTy (.prod .nat (.prod .nat .nat))] _)
    have hM := m5IntBaseArmC_size_le S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenOpkB false F.K_on mst x) h.1 h.2
    omega
  have hB12 : (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst sk => m5RegisterB false mst sk)).size ≤ 3200 := by
    have h := m5RegisterB_size_le false
      (Δ := [B 32, authM5StateTy, .prod authM5StateTy (B 32)])
      (.zero : Var [authM5StateTy, .prod authM5StateTy (B 32)] _)
      (.zero : Var [B 32, authM5StateTy, .prod authM5StateTy (B 32)] _)
    have hM := m5IntBaseArmC_size_le S (Γ := [(authCodec S).Q])
      (fun mst sk => m5RegisterB false mst sk) h.1 h.2
    omega
  have hRo : (Comp.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).size ≤
      2400 + 2 * bits (stepCostBudget S b) := by
    have h := roM5ShadowArmC_size_le aiPrfHmac false F.K_cap
      (Γ := [PB 192, intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0
    change (Comp.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
      Comp pqAtomicOps aiPrfHmac.toIface [PB 192, intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).size ≤ _
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at h ⊢; omega
  have hRoR : (Comp.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).size ≤
      2550 + 2 * bits (stepCostBudget S b) := by
    have h := roRootM5ShadowArmC_size_le aiPrfHmac false F.K_cap
      (Γ := [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0
    have hA := addNonB2IfSBAtomicE_size
      (Γ := [.prod (authCodec S).R _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5ShadowStTy,
        .prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.snd .v2) (.fst .v1)
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at h hA ⊢
    exact (Nat.add_le_add_right (Nat.add_le_add h (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hA _) _) _) _) _)) _).trans (by omega)
  exact ⟨hInit, hFin, hB1, hB2, hB3, hB4, hB12, hRo, hRoR⟩

theorem prfHmacM5_1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  set F := AuthKindFuels.ofBudget S b
  rcases ofBudget_int_size_bits S b with ⟨hbOn, hbRo, hbMdh, hbAvl, _, _, _, _⟩
  change bits F.K_on ≤ bits (stepCostBudget S b) at hbOn
  change bits F.K_ro ≤ bits (stepCostBudget S b) at hbRo
  change bits (min F.K_on S.N_dh) ≤ bits (stepCostBudget S b) at hbMdh
  change bits (avlHeightCap F.K_cap) ≤ bits (stepCostBudget S b) at hbAvl
  obtain ⟨hInit, hFin, hB1, hB2, hB3, hB4, hB12, hRo, hRoR⟩ :=
    m5IntShared_size_le S b F hbOn hbAvl
  have hSend : ∀ opk : Bool,
      (m5IntSendArmC S F opk).size ≤ 133000 + 270 * bits (stepCostBudget S b) := by
    intro opk
    have hK := m5IntSendKC_size_le S F opk
    have hL := liftM5Comp1_size_le tlPrfHmac tlPrfHmac_sizeLe (m5IntSendKC S F opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
        Expr pqAtomicOps [authSendQAtomicTy, intShadowStTy, (authCodec S).Q] _)
    have hSy := syncM5ShadowRespC_size_le (I := pqPrfHmacIface) F.K_cap
      (Γ := [embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm,
        authSendQAtomicTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
    simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hL hSy
    dsimp only [m5IntSendArmC]; simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
    exact (Nat.add_le_add_right (Nat.add_le_add hL (Nat.add_le_add_right (Nat.add_le_add_right hSy _) _)) _).trans (by omega)
  have hRecv : ∀ opk : Bool,
      (m5IntRecvArmC S F opk).size ≤ 118000 + 380 * bits (stepCostBudget S b) := by
    intro opk
    have hK := m5IntRecvKC_size_le S F opk
    have hL := liftM5Comp1_size_le tlPrfHmac tlPrfHmac_sizeLe (m5IntRecvKC S F opk)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
        Expr pqAtomicOps [authRecvQAtomicTy, intShadowStTy, (authCodec S).Q] _)
    have hSy := syncM5ShadowRespC_size_le (I := pqPrfHmacIface) F.K_cap
      (Γ := [embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm,
        authRecvQAtomicTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
    simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hL hSy
    dsimp only [m5IntRecvArmC]; simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
    exact (Nat.add_le_add_right (Nat.add_le_add hL (Nat.add_le_add_right (Nat.add_le_add_right hSy _) _)) _).trans (by omega)
  have hRev : (Comp.ret (.pair aNoneAtomicE .v1) :
      Comp pqAtomicOps pqPrfHmacIface [.unit, intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).size ≤ 50 := by
    have hN : (aNoneAtomicE (Γ := [])).size ≤ 30 := by decide
    simp only [Comp.size, Expr.size, Expr.v1]
    change (aNoneAtomicE (Γ := [])).size + 1 + 1 + 1 ≤ 50
    omega
  have hHandle : (prfHmacM5HandleC S F).size ≤
      540000 + 1400 * bits (stepCostBudget S b) := by
    unfold prfHmacM5HandleC
    refine le_trans (dispatchAuthQ_size_le (I := pqPrfHmacIface)
      (.var (.succ .zero) : Expr pqAtomicOps [intShadowStTy, (authCodec S).Q] _)
      (m5IntBaseArmC S (fun mst u => m5InitPrin1KeyB false F.K_on mst u))
      (m5IntBaseArmC S (fun mst u => m5CorruptB false F.K_on mst u))
      (m5IntBaseArmC S (fun mst x => m5GenSpkB false F.K_on mst x))
      (m5IntBaseArmC S (fun mst x => m5GenOpkB false F.K_on mst x))
      (m5IntSendArmC S F true) (m5IntSendArmC S F false)
      (m5IntRecvArmC S F true) (m5IntRecvArmC S F false)
      (.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))
      (.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))))
      (.ret (.pair aNoneAtomicE .v1))
      (m5IntBaseArmC S (fun mst sk => m5RegisterB false mst sk))) ?_
    have hS1 := hSend true; have hS2 := hSend false
    have hR1 := hRecv true; have hR2 := hRecv false
    simp only [Expr.size]
    omega
  have hBudget : reductionSizeBudget = 2 ^ 24 := rfl
  rw [hBudget]
  change (prfHmacM5InitC S b).size + (prfHmacM5HandleC S F).size + (prfHmacM5FinishC F).size ≤
    2 ^ 24 + 2 ^ 12 * bits (stepCostBudget S b)
  omega

theorem prfHmacM5_1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfHmacM5_1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    (one_le_pqAuthChalIface_qCost one_le_hmacPrfOracle_qCost) one_le_pqAtomicSamplers_sCost
    S b ℓ (prfHmacM5_1KeyKindProg S b)
    (prfHmacM5_1KeyKindProg_totalCost_le_stepCostBudget S b)
    (prfHmacM5_1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_hmacPrf S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (AuthM5KIntFix.prfHmacM5_1KeyKindProg_fix S b)

theorem prfHmacM5_1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine costBoundedByKind_fin2_of_armCosts (prfHmacM5_1KeyKindProg S b) authQueryKind
    (authKindCounts b)
    (prfHmacM5HandleC_costAt_kind0_le S (AuthKindFuels.ofBudget S b))
    (prfHmacM5HandleC_costAt_kind1_le S (AuthKindFuels.ofBudget S b)) ?_
  dsimp only [prfHmacM5_1KeyKindProg]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfHmacM5InitC_cost_le S b
  have hFin := prfHmacM5FinishC_cost_le F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhOn : F.M_dh ≤ F.M_on := Nat.min_le_left _ _
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
      F.M_on * (8500 * bits F.K_cap + 2100) ≤
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
    avl_split_budget_le F.M_on F.M_off
  have hQ0 : authKindCounts b 0 = F.M_on := rfl
  have hQ1 : authKindCounts b 1 = F.M_off := rfl
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hQ0, hQ1, hCodec, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
  rw [hKon] at hFin
  rw [hKdh, hKon]
  have hOn : F.M_on * (625000 + 155100 * F.M_on + 42300 * F.M_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2095) + 32) ≤
      F.M_on * (625027 + 165577 * F.M_on + 32768 * F.M_dh + 945 * F.M_off +
        (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤
      F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by omega)
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
  change (prfHmacM5InitC S b).cost + _ + _ + (prfHmacM5FinishC F).cost ≤
    498016 * (F.M_on + 1) * (F.M_on + 1) +
      2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      2 ^ 13 * F.M_off * F.M_on +
      2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  nlinarith

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost
