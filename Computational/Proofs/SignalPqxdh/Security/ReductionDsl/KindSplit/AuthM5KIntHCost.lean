/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHFix

/-!
# Cost, Query, Size, Block, and Per-Kind Bounds for `prfHmacM5_1KeyKindProgH`

Proves total step-cost (`stepCostBudget`), primitive-query (`primQueryBudget`), semantic
primitive-query boundedness (`IsQueryBoundP`), syntax-tree size
(`reductionSizeBudget + 2^12 * bits (stepCostBudget S b)`), block-boundedness (`GRedBlockBounded`),
and per-query-kind step-cost (`CostBoundedByKind` against `stepCostBudgetSplit`) for the hoisted
3-arm Audit M5 `PrfHmac` kind-split reduction `prfHmacM5_1KeyKindProgH S b`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost

open OracleSpec
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery AuthAdversary BoundedAdv
  authMaxMsgLen authMaxWireLen isPrimQuery)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface PTag PSamp B hmacPrfOracle)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded authQueryKind authKindCounts authChalIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface CostedReduction pqAtomicSig pqAtomicOps PB bits
  reductionSizeBudget pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy tlPrfHmac aiPrfHmac compLitSize exprLitSize pqOpLitSize
  tlPrfHmac_primW tlPrfHmac_sizeLe
  gredBlockBounded_atomic_of_totalCost_le
  one_le_pqAtomicSamplers_sCost one_le_pqAuthChalIface_qCost one_le_hmacPrfOracle_qCost
  sampR64W r64W samplerZeroQueryWeight_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV
  litB bytesLen natEq natLt isSomeE catB takeKB widenB
  sampleChal queryPrim liftPrimComp primW primWS chalPrimW chalWS
  sendQTy recvQTy msgKeysTy idealShadowTy
  peIkAPk pkbIkB pkbOpkB? aNone
  bits_0 authMaxMsgLen_val authMaxWireLen_val
  cost_catB cost_takeKB cost_sampleChal cost_queryPrim cost_letC cost_liftPrimComp
  firstMsgADE_cost queries_letC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  muStTy bytesTake bytesDrop etmBodyE etmBody24E macInputE queryHmacEval
  hmEncPreC encPostC bits_8 bits_firstMsgHdrLen
  cost_queryHmacEval etmBodyE_widenB_cost etmBody24E_cost macInputE_cost
  hmEncPreC_cost encPostC_cost)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels aNoneAtomicE authSendQAtomicTy authRecvQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_cost_le dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_queries_le
  dispatchAuthQ_size_le avl_split_budget_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost (
  shadowArmC_cost shadowArmC_size shadowArmC_queries
  shadowFstC_cost shadowFstC_size shadowFstC_queries
  shadowInitC_cost shadowInitC_size shadowInitC_queries
  shadowBindC_cost shadowBindC_size shadowBindC_queries)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  m5RecvSchedResTy authM5StateTy preparedM5SendTy preparedM5RecvTy
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  pmsSid pmsUEntry pmsIsIdeal pmsBundle pmsDrKey pmsCk1_0 pmsSpqrCoins pmsEphAPk pmsMsgPlain
  pmrTag dummyMsgKeysE roM5ShadowArmC roRootM5ShadowArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  liftPrimComp_size liftPrimComp_litSize liftPrimComp_queries
  liftM5Comp1_cost_two_mul_le liftM5Comp1_size_le liftM5Comp1_queries_le
  roM5ShadowArmC_queries_zero roRootM5ShadowArmC_queries_zero
  syncM5ShadowRespC_cost_le syncM5ShadowRespC_size_le syncM5ShadowRespC_queries_zero
  m5InitPrin1KeyB_cost_le m5InitPrin1KeyB_r64_eq m5InitPrin1KeyB_prim_le
  m5CorruptB_cost_le m5CorruptB_r64_eq m5CorruptB_prim_eq
  m5GenSpkB_cost_le m5GenSpkB_r64_le m5GenSpkB_prim_le
  m5GenOpkB_cost_le m5GenOpkB_r64_eq m5GenOpkB_prim_le
  m5RegisterB_cost_le m5RegisterB_r64_eq m5RegisterB_prim_le
  m5PersistPreparedSendE_cost m5PersistPreparedSendE_size_le
  finishAuthM5RecvKC_cost_le finishAuthM5RecvKC_r64_eq finishAuthM5RecvKC_prim_le
  finishAuthM5RecvKC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost (
  prepareAuthM5SendHC_cost_le prepareAuthM5SendHC_r64_eq prepareAuthM5SendHC_prim_le
  prepareAuthM5SendHC_size_le
  finishAuthM5SendNoPHC_cost_le finishAuthM5SendNoPHC_r64_eq finishAuthM5SendNoPHC_prim_le
  finishAuthM5SendNoPHC_size_le
  finishNonIdealSendHC_cost_le finishNonIdealSendHC_r64_eq finishNonIdealSendHC_prim_le
  finishNonIdealSendHC_size_le
  finishUnifSendHC_cost_le finishUnifSendHC_r64_eq finishUnifSendHC_prim_le
  finishUnifSendHC_size_le
  prepareAuthM5RecvHC_cost_le prepareAuthM5RecvHC_r64_eq prepareAuthM5RecvHC_prim_le
  prepareAuthM5RecvHC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  armAStTy armSStTy armBStTy intArmStateTy intShadowStTy
  armAJt armASendKeys armASaltKeys armANextKey armAMuSt armAMk
  armSSIdx armSSendCount armSNonB2 armSForged armSMk
  armBJmk armBNonB2 armBBornMk armBTargetMk? armBForged armBMk
  addNonB2IfSBAtomicE m5IntBaseArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost (
  dummyMsgKeysE_cost cost_widenB_8184_8 bumpSendCountIfSE_cost
  ofBudget_bits_K_cap_le ofBudget_int_size_bits
  m5IntARecvSchedC_cost_le m5IntARecvSchedC_r64_eq m5IntARecvSchedC_prim_le
  m5IntSRecvSchedC_cost_le m5IntSRecvSchedC_r64_eq m5IntSRecvSchedC_prim_le
  m5IntBRecvSchedC_cost_le m5IntBRecvSchedC_r64_eq m5IntBRecvSchedC_prim_le_w
  dummyMsgKeysE_size_le bumpSendCountIfSE_size_le hmEncPreC_size_le encPostC_size_le
  m5IntARecvSchedC_size_le m5IntSRecvSchedC_size_le m5IntBRecvSchedC_size_le
  prfHmacM5InitC_cost_le prfHmacM5InitC_queries_prim
  m5IntBaseArmC_cost_le m5IntBaseArmC_queries_le
  m5IntRoArm_cost_le m5IntRoRootArm_cost_le
  prfHmacM5FinishC_cost_le prfHmacM5FinishC_queries_prim
  stepCostBudget_ge_floor m5IntShared_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (
  intShadowStHTy
  m5IntASendTailHC m5IntSSendTailHC m5IntBSendTailHC
  m5IntSendHC m5IntRecvHC
  prfHmacM5InitHC m5IntSendArmHC m5IntRecvArmHC prfHmacM5HandleHC prfHmacM5FinishHC
  prfHmacM5_1KeyKindProgH)

/-! ## Section 1: Small Local `simp` Bridges -/

@[local simp] private theorem v_cost {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).cost = 1 := rfl
@[local simp] private theorem samplePrim_r64 {Γ : List PT} (s : PSamp) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim (Γ := Γ) s).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = r64W s := rfl
@[local simp] private theorem queryPrim_r64 {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := rfl
@[local simp] private theorem sampleChal_r64 {Γ : List PT} (s : PSamp) :
    (sampleChal (C := hmacPrfOracle) (Γ := Γ) s).queries
      (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = r64W s := by
  cases s <;> rfl
@[local simp] private theorem queryHmacEval_r64 {Γ : List PT} (e : Expr pqxdhOps Γ (B 24839)) :
    (queryHmacEval e).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := rfl
@[local simp] private theorem samplePrim_prim {Γ : List PT} (s : PSamp) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl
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

@[local simp] private theorem hmEncPreC_r64 (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreC K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [hmEncPreC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmEncPreIdC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmKeyIdC,
    letV, bindV, caseOptV, queries_letC, Comp.queries, r64W]

@[local simp] private theorem encPostC_r64 (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encContTy (B 32))) :
    (encPostC K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [encPostC, letV, queries_letC, Comp.queries]

@[local simp] private theorem hmEncPreC_prim (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreC K a).queries primW primWS ≤ 1 := by
  simp [hmEncPreC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmEncPreIdC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmKeyIdC,
    letV, bindV, caseOptV, queries_letC, Comp.queries]

@[local simp] private theorem encPostC_prim (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encContTy (B 32))) :
    (encPostC K a).queries primW primWS = 0 := by
  simp [encPostC, letV, queries_letC, Comp.queries]

private theorem add_max_eq (a b c : ℕ) : a + max b c = max (a + b) (a + c) := by omega
private theorem max_add_eq (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega

private theorem opk_cond_cost_le (opk : Bool) {Γ : List PT} (e : Expr pqxdhOps Γ .bool) :
    (if opk then Expr.not e else e).cost ≤ e.cost + 1 := by
  cases opk <;> simp [Expr.cost]

private theorem opk_cond_size_le (opk : Bool) {Γ : List PT} (e : Expr pqxdhOps Γ .bool) :
    (if opk then Expr.not e else e).size ≤ e.size + 1 := by
  cases opk <;> simp [Expr.size]

private theorem opk_cond_litSize_eq (opk : Bool) {Γ : List PT} (e : Expr pqxdhOps Γ .bool) :
    exprLitSize (if opk then Expr.not e else e) = exprLitSize e := by
  cases opk <;> rfl

private theorem comp_bind_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b : PT} {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    {B1 B2 : ℕ} (hc : c.cost ≤ B1) (hk : k.cost ≤ B2) :
    (Comp.bind c k).cost ≤ B1 + B2 + 1 := by
  change c.cost + k.cost + 1 ≤ B1 + B2 + 1; omega

private theorem comp_ite_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a : PT} {e : Expr pqxdhOps Γ .bool} {t f : Comp pqxdhOps I Γ a}
    {Be Bt Bf : ℕ} (he : e.cost ≤ Be) (ht : t.cost ≤ Bt) (hf : f.cost ≤ Bf) :
    (Comp.ite e t f).cost ≤ Be + max Bt Bf + 1 := by
  change e.cost + max t.cost f.cost + 1 ≤ Be + max Bt Bf + 1; omega

private theorem comp_caseOpt_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps I Γ b}
    {s : Comp pqxdhOps I (a :: Γ) b} {Be Bn Bs : ℕ}
    (he : e.cost ≤ Be) (hn : n.cost ≤ Bn) (hs : s.cost ≤ Bs) :
    (Comp.caseOpt e n s).cost ≤ Be + max Bn Bs + 1 := by
  change e.cost + max n.cost s.cost + 1 ≤ Be + max Bn Bs + 1; omega

private theorem comp_caseSum_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b r : PT} {e : Expr pqxdhOps Γ (.sum a b)}
    {l : Comp pqxdhOps I (a :: Γ) r} {rr : Comp pqxdhOps I (b :: Γ) r} {Be Bl Br : ℕ}
    (he : e.cost ≤ Be) (hl : l.cost ≤ Bl) (hr : rr.cost ≤ Br) :
    (Comp.caseSum e l rr).cost ≤ Be + max Bl Br + 1 := by
  change e.cost + max l.cost rr.cost + 1 ≤ Be + max Bl Br + 1; omega

private theorem comp_bind_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b : PT} {c : Comp pqxdhOps I Γ a} {k : Comp pqxdhOps I (a :: Γ) b}
    {B1 B2 L1 L2 : ℕ} (hc : c.size ≤ B1 ∧ compLitSize c ≤ L1) (hk : k.size ≤ B2 ∧ compLitSize k ≤ L2) :
    (Comp.bind c k).size ≤ B1 + B2 + 1 ∧ compLitSize (Comp.bind c k) ≤ L1 + L2 := by
  change c.size + k.size + 1 ≤ B1 + B2 + 1 ∧ compLitSize c + compLitSize k ≤ L1 + L2; omega

private theorem comp_ite_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a : PT} {e : Expr pqxdhOps Γ .bool} {t f : Comp pqxdhOps I Γ a}
    {Be Bt Bf Le Lt Lf : ℕ} (he : e.size ≤ Be ∧ exprLitSize e ≤ Le)
    (ht : t.size ≤ Bt ∧ compLitSize t ≤ Lt) (hf : f.size ≤ Bf ∧ compLitSize f ≤ Lf) :
    (Comp.ite e t f).size ≤ Be + Bt + Bf + 1 ∧ compLitSize (Comp.ite e t f) ≤ Le + Lt + Lf := by
  change e.size + t.size + f.size + 1 ≤ Be + Bt + Bf + 1 ∧
    exprLitSize e + compLitSize t + compLitSize f ≤ Le + Lt + Lf; omega

private theorem comp_caseOpt_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps I Γ b}
    {s : Comp pqxdhOps I (a :: Γ) b} {Be Bn Bs Le Ln Ls : ℕ}
    (he : e.size ≤ Be ∧ exprLitSize e ≤ Le)
    (hn : n.size ≤ Bn ∧ compLitSize n ≤ Ln) (hs : s.size ≤ Bs ∧ compLitSize s ≤ Ls) :
    (Comp.caseOpt e n s).size ≤ Be + Bn + Bs + 1 ∧ compLitSize (Comp.caseOpt e n s) ≤ Le + Ln + Ls := by
  change e.size + n.size + s.size + 1 ≤ Be + Bn + Bs + 1 ∧
    exprLitSize e + compLitSize n + compLitSize s ≤ Le + Ln + Ls; omega

private theorem comp_caseSum_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b r : PT} {e : Expr pqxdhOps Γ (.sum a b)}
    {l : Comp pqxdhOps I (a :: Γ) r} {rr : Comp pqxdhOps I (b :: Γ) r} {Be Bl Br Le Ll Lr : ℕ}
    (he : e.size ≤ Be ∧ exprLitSize e ≤ Le)
    (hl : l.size ≤ Bl ∧ compLitSize l ≤ Ll) (hr : rr.size ≤ Br ∧ compLitSize rr ≤ Lr) :
    (Comp.caseSum e l rr).size ≤ Be + Bl + Br + 1 ∧ compLitSize (Comp.caseSum e l rr) ≤ Le + Ll + Lr := by
  change e.size + l.size + rr.size + 1 ≤ Be + Bl + Br + 1 ∧
    exprLitSize e + compLitSize l + compLitSize rr ≤ Le + Ll + Lr; omega

private theorem liftPrimComp_hm_size_le {Γ : List PT} {t : PT}
    {c : Comp pqxdhOps pqPrimIface Γ t} {B L : ℕ} (hc : c.size ≤ B ∧ compLitSize c ≤ L) :
    (liftPrimComp (C := hmacPrfOracle) c :
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t).size ≤ B ∧
    compLitSize (liftPrimComp (C := hmacPrfOracle) c :
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t) ≤ L := by
  rw [liftPrimComp_hm_size, liftPrimComp_hm_litSize]; exact hc

private theorem liftPrimComp_hm_cost_le {Γ : List PT} {t : PT}
    {c : Comp pqxdhOps pqPrimIface Γ t} {B : ℕ} (hc : c.cost ≤ B) :
    (liftPrimComp (C := hmacPrfOracle) c :
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t).cost ≤ B := by
  rw [liftPrimComp_hm_cost]; exact hc

@[local simp] private theorem pqxdhOps_opSize_inl (o : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

/-! ## Section 2: Hoisted `pqxdhOps` Cost, `r64`, and Primitive-Query Bounds -/

section LegCostQueries

variable {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}

private theorem m5IntASendTailHC_cost_le (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)).cost ≤ 378000 + K_on * 99700 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: B 32 :: B 32 :: Δ
  let Γep : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPreTy ::
    .nat :: B 8318 :: Γsp
  let Γct : List PT := .prod (.opt (B authMaxWireLen)) muStTy :: Γep
  have hPers1 := m5PersistPreparedSendE_cost (Γ := .opt spTy :: B 32 :: B 32 :: Δ) (v mst) (v p)
  have hPers2 := m5PersistPreparedSendE_cost (Γ := Γct) (v mst) (v p)
  have hFin := finishAuthM5SendNoPHC_cost_le (Γ := B authMaxWireLen :: Γct)
    (v p) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    dummyMsgKeysE (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst) (v sh)
  have hDum := dummyMsgKeysE_cost (Γ := B authMaxWireLen :: Γct)
  have hNon := finishNonIdealSendHC_cost_le (Δ := Δ) p mst sh
  have hB1 : bits 1 = 1 := by decide
  simp only [m5IntASendTailHC, bindV, letV, caseOptV, caseSumV,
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

private theorem m5IntASendTailHC_r64_eq (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)).queries
      (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  simp [m5IntASendTailHC, bindV, letV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    liftPrimComp_r64, finishAuthM5SendNoPHC_r64_eq, finishNonIdealSendHC_r64_eq, r64W]

private theorem m5IntASendTailHC_prim_le (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)).queries chalPrimW chalWS ≤ 8 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: B 32 :: B 32 :: Δ
  let Γep : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPreTy ::
    .nat :: B 8318 :: Γsp
  let Γct : List PT := .prod (.opt (B authMaxWireLen)) muStTy :: Γep
  have hNon := finishNonIdealSendHC_prim_le (Δ := Δ) p mst sh
  have hFin := finishAuthM5SendNoPHC_prim_le (Γ := B authMaxWireLen :: Γct)
    (v p) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    dummyMsgKeysE (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst) (v sh)
  have hEnc := hmEncPreC_prim K_on (Δ := .nat :: B 8318 :: Γsp)
    (.pair (armAJt (v aSt)) (.pair (.var .zero)
      (.pair (.var (.succ .zero)) (.pair (pmsMsgPlain (v p)) (armAMuSt (v aSt))))))
  simp only [m5IntASendTailHC, bindV, letV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    liftPrimComp_chalPrim, sampleChal_chalPrim, queryHmacEval_chalPrim, queryPrim_prim,
    encPostC_prim, v, Ext.wk] at hNon hFin hEnc ⊢
  omega

private theorem m5IntSSendTailHC_cost_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntSSendTailHC p mst sSt sh (Δ := Δ)).cost ≤ 242000 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck : List PT := .prod (B 32) (B 32) :: .nat :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: spTy :: .opt spTy :: Γck
  have hPers := m5PersistPreparedSendE_cost (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin1 := finishAuthM5SendNoPHC_cost_le (Γ := B (8184 + 8) :: B 8184 :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero)))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst) (v sh)
  have hFin2 := finishAuthM5SendNoPHC_cost_le (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst) (v sh)
  have hB1 : bits 1 = 1 := by decide
  simp only [m5IntSSendTailHC, bindV, letV, caseOptV, firstMsgADE_cost,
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

private theorem m5IntSSendTailHC_r64_eq (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntSSendTailHC p mst sSt sh (Δ := Δ)).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  simp [m5IntSSendTailHC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    liftPrimComp_r64, finishAuthM5SendNoPHC_r64_eq, r64W]

private theorem m5IntSSendTailHC_prim_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntSSendTailHC p mst sSt sh (Δ := Δ)).queries chalPrimW chalWS ≤ 8 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck : List PT := .prod (B 32) (B 32) :: .nat :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: spTy :: .opt spTy :: Γck
  have hFin1 := finishAuthM5SendNoPHC_prim_le (Γ := B (8184 + 8) :: B 8184 :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero)))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst) (v sh)
  have hFin2 := finishAuthM5SendNoPHC_prim_le (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst) (v sh)
  simp only [m5IntSSendTailHC, bindV, letV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries,
    liftPrimComp_chalPrim, sampleChal_chalPrim, queryHmacEval_chalPrim, queryPrim_prim,
    v, Ext.wk] at hFin1 hFin2 ⊢
  omega

private theorem m5IntBSendTailHC_cost_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (bSt : Var Γ₃ armBStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntBSendTailHC p mst bSt sh (Δ := Δ)).cost ≤ 103000 := by
  have hU := finishUnifSendHC_cost_le (Δ := .list (B 32) :: Δ) p mst
    (.zero : Var (.list (B 32) :: Δ) (.list (B 32))) sh
  simp only [m5IntBSendTailHC, letV, bindV, armBJmk, armBNonB2, armBBornMk, armBTargetMk?,
    armBForged, armBMk, cost_letC, v_cost, Comp.cost, Expr.cost] at hU ⊢
  omega

private theorem m5IntBSendTailHC_r64_eq (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (bSt : Var Γ₃ armBStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntBSendTailHC p mst bSt sh (Δ := Δ)).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  simp [m5IntBSendTailHC, letV, bindV, queries_letC, Comp.queries, finishUnifSendHC_r64_eq]

private theorem m5IntBSendTailHC_prim_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (bSt : Var Γ₃ armBStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntBSendTailHC p mst bSt sh (Δ := Δ)).queries primW primWS ≤ 8 := by
  have hU := finishUnifSendHC_prim_le (Δ := .list (B 32) :: Δ) p mst
    (.zero : Var (.list (B 32) :: Δ) (.list (B 32))) sh
  simp only [m5IntBSendTailHC, letV, bindV, queries_letC, Comp.queries] at hU ⊢
  omega

private theorem m5IntSendHC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendHC S F opk).cost ≤
      415000 + 103400 * F.K_on + 1400 * min F.K_on S.N_dh + 550 * F.K_ro := by
  let Γ0 : List PT := [.prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]
  let Γm : List PT := authM5StateTy :: Γ0
  let Γa : List PT := intArmStateTy :: Γm
  let Γx : List PT := sendQTy :: Γa
  let Γsh : List PT := idealShadowTy :: Γx
  let Γ5 : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Γsh
  have hPrep := prepareAuthM5SendHC_cost_le false S F.K_on F.K_ro opk (Δ := Γ5) (.bool false)
    (.zero : Var Γm authM5StateTy) (.zero : Var Γx sendQTy)
  have hA := m5IntASendTailHC_cost_le F.K_on
    (Δ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armAStTy)
    (.zero : Var Γsh idealShadowTy)
  have hS := m5IntSSendTailHC_cost_le
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armSStTy)
    (.zero : Var Γsh idealShadowTy)
  have hB := m5IntBSendTailHC_cost_le
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armBStTy)
    (.zero : Var Γsh idealShadowTy)
  have hBump1 := bumpSendCountIfSE_cost (Γ := Γ5) (v (Δ := Γ5) (.zero : Var Γa intArmStateTy))
  have hBump2 := bumpSendCountIfSE_cost (Γ := .opt preparedM5SendTy :: Γ5)
    (v (Δ := .opt preparedM5SendTy :: Γ5) (.zero : Var Γa intArmStateTy))
  unfold m5IntSendHC
  dsimp only [letV, bindV, caseOptV, caseSumV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  refine le_trans (comp_bind_cost_le (B1 := 6) (by decide) <|
    comp_bind_cost_le (B1 := 6) (by decide) <|
    comp_bind_cost_le (B1 := 5) (by decide) <|
    comp_bind_cost_le (B1 := 4) (by decide) <|
    comp_bind_cost_le (B1 := 6) (by decide) <|
    comp_ite_cost_le (Be := 12) (Bt := 60)
      ((opk_cond_cost_le opk _).trans (by simp only [isSomeE, pkbOpkB?, Expr.cost, v_cost]; omega))
      (by simp only [Comp.cost, Expr.cost, aNone, v_cost]; grw [hBump1]; simp only [v_cost]; clear * -; omega)
      (comp_bind_cost_le (liftPrimComp_hm_cost_le hPrep) <|
       comp_caseOpt_cost_le (Be := 1) (Bn := 60) (by decide)
         (by simp only [Comp.cost, Expr.cost, aNone, v_cost]; grw [hBump2]; simp only [v_cost]; clear * -; omega)
         (comp_caseSum_cost_le (Be := 1) (by decide)
           (comp_bind_cost_le hA (B2 := 20) (by simp only [Comp.cost, Expr.cost, v_cost]; omega))
           (comp_caseSum_cost_le (Be := 1) (by decide)
             (comp_bind_cost_le hS (B2 := 20) (by simp only [Comp.cost, Expr.cost, v_cost]; omega))
             (comp_bind_cost_le (liftPrimComp_hm_cost_le hB) (B2 := 20)
               (by simp only [Comp.cost, Expr.cost, v_cost]; omega)))))) ?_
  simp only [Expr.cost]; clear * -; omega

private theorem m5IntSendHC_r64_eq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendHC S F opk).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  let Γ0 : List PT := [.prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]
  let Γm : List PT := authM5StateTy :: Γ0
  let Γa : List PT := intArmStateTy :: Γm
  let Γx : List PT := sendQTy :: Γa
  let Γsh : List PT := idealShadowTy :: Γx
  let Γ5 : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Γsh
  have hPrep := prepareAuthM5SendHC_r64_eq false S F.K_on F.K_ro opk (Δ := Γ5) (.bool false)
    (.zero : Var Γm authM5StateTy) (.zero : Var Γx sendQTy)
  have hA := m5IntASendTailHC_r64_eq F.K_on
    (Δ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armAStTy)
    (.zero : Var Γsh idealShadowTy)
  have hS := m5IntSSendTailHC_r64_eq
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armSStTy)
    (.zero : Var Γsh idealShadowTy)
  have hB := m5IntBSendTailHC_r64_eq
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armBStTy)
    (.zero : Var Γsh idealShadowTy)
  unfold m5IntSendHC
  simp only [letV, bindV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.queries, liftPrimComp_r64, hPrep, hA, hS, hB, Nat.max_self, Nat.add_zero]

private theorem m5IntSendHC_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendHC S F opk).queries chalPrimW chalWS ≤ 9 * min F.K_on S.N_dh + 33 := by
  let Γ0 : List PT := [.prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]
  let Γm : List PT := authM5StateTy :: Γ0
  let Γa : List PT := intArmStateTy :: Γm
  let Γx : List PT := sendQTy :: Γa
  let Γsh : List PT := idealShadowTy :: Γx
  let Γ5 : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Γsh
  have hPrep := prepareAuthM5SendHC_prim_le false S F.K_on F.K_ro opk (Δ := Γ5) (.bool false)
    (.zero : Var Γm authM5StateTy) (.zero : Var Γx sendQTy)
  have hA := m5IntASendTailHC_prim_le F.K_on
    (Δ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armAStTy)
    (.zero : Var Γsh idealShadowTy)
  have hS := m5IntSSendTailHC_prim_le
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armSStTy)
    (.zero : Var Γsh idealShadowTy)
  have hB := m5IntBSendTailHC_prim_le
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armBStTy)
    (.zero : Var Γsh idealShadowTy)
  unfold m5IntSendHC
  simp only [letV, bindV, caseOptV, caseSumV, queries_letC,
    Comp.queries, liftPrimComp_chalPrim, v, Ext.wk, Nat.add_zero] at hPrep hA hS hB ⊢
  refine Nat.max_le.mpr ⟨Nat.zero_le _, ?_⟩
  exact le_trans (Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
    Nat.max_le.mpr ⟨hA, Nat.max_le.mpr ⟨hS, hB⟩⟩⟩)) (by clear * -; omega)

private theorem m5IntRecvHC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvHC S F opk).cost ≤
      396000 + 850 * F.K_on + 28300 * min F.K_on S.N_dh + 630 * F.K_ro := by
  let Γ0 : List PT := [.prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]
  let Γm : List PT := authM5StateTy :: Γ0
  let Γa : List PT := intArmStateTy :: Γm
  let Γx : List PT := recvQTy :: Γa
  let Γsh : List PT := idealShadowTy :: Γx
  have hPrep := prepareAuthM5RecvHC_cost_le false S F.K_on opk (Δ := Γsh)
    (.zero : Var Γm authM5StateTy) (.zero : Var Γx recvQTy) (.zero : Var Γsh idealShadowTy)
  have hA := m5IntARecvSchedC_cost_le F.K_on F.K_ro
    (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
    (.zero : Var (armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armAStTy)
  have hS := m5IntSRecvSchedC_cost_le F.K_on F.K_ro
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armSStTy)
  have hB := m5IntBRecvSchedC_cost_le F.K_on F.K_ro
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armBStTy)
  let Γfin : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy ::
    .prod m5RecvSchedResTy intArmStateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh
  have hFin := finishAuthM5RecvKC_cost_le false S F.K_on (Δ := Γfin)
    (.zero : Var Γfin _) (.fst (.var (.succ .zero)))
  unfold m5IntRecvHC
  simp only [letV, bindV, caseOptV, caseSumV, pmrTag, aNone,
    cost_letC, liftPrimComp_hm_cost, v, Ext.wk, Comp.cost, Expr.cost,
    add_max_eq, max_add_eq] at hPrep hA hS hB hFin ⊢
  repeat' (first | (refine Nat.max_le.mpr ⟨?_, ?_⟩) | omega)

private theorem m5IntRecvHC_r64_eq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvHC S F opk).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  let Γ0 : List PT := [.prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]
  let Γm : List PT := authM5StateTy :: Γ0
  let Γa : List PT := intArmStateTy :: Γm
  let Γx : List PT := recvQTy :: Γa
  let Γsh : List PT := idealShadowTy :: Γx
  have hPrep := prepareAuthM5RecvHC_r64_eq false S F.K_on opk (Δ := Γsh)
    (.zero : Var Γm authM5StateTy) (.zero : Var Γx recvQTy) (.zero : Var Γsh idealShadowTy)
  have hA := m5IntARecvSchedC_r64_eq F.K_on F.K_ro
    (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
    (.zero : Var (armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armAStTy)
  have hS := m5IntSRecvSchedC_r64_eq F.K_on F.K_ro
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armSStTy)
  have hB := m5IntBRecvSchedC_r64_eq F.K_on F.K_ro
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armBStTy)
  let Γfin : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy ::
    .prod m5RecvSchedResTy intArmStateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh
  have hFin := finishAuthM5RecvKC_r64_eq false S F.K_on (Δ := Γfin)
    (.zero : Var Γfin _) (.fst (.var (.succ .zero)))
  unfold m5IntRecvHC
  simp only [letV, bindV, caseOptV, caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.queries, liftPrimComp_r64, v, Ext.wk, hPrep, hA, hS, hB, hFin, Nat.max_self, Nat.add_zero]

private theorem m5IntRecvHC_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvHC S F opk).queries chalPrimW chalWS ≤ 23 * min F.K_on S.N_dh + 18 := by
  let Γ0 : List PT := [.prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]
  let Γm : List PT := authM5StateTy :: Γ0
  let Γa : List PT := intArmStateTy :: Γm
  let Γx : List PT := recvQTy :: Γa
  let Γsh : List PT := idealShadowTy :: Γx
  have hPrep := prepareAuthM5RecvHC_prim_le false S F.K_on opk (Δ := Γsh)
    (.zero : Var Γm authM5StateTy) (.zero : Var Γx recvQTy) (.zero : Var Γsh idealShadowTy)
  have hA : (AuthM5KInt.m5IntARecvSchedC F.K_on F.K_ro
      (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
      (.zero : Var Γm authM5StateTy)
      (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
      (.zero : Var (armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armAStTy)).queries
      primW primWS ≤ 5 :=
    m5IntARecvSchedC_prim_le F.K_on F.K_ro
      (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) _ _ _
  have hS : (AuthM5KInt.m5IntSRecvSchedC F.K_on F.K_ro
      (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
      (.zero : Var Γm authM5StateTy)
      (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
      (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armSStTy)).queries
      primW primWS ≤ 5 :=
    m5IntSRecvSchedC_prim_le F.K_on F.K_ro
      (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) _ _ _
  have hB : (AuthM5KInt.m5IntBRecvSchedC F.K_on F.K_ro
      (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
      (.zero : Var Γm authM5StateTy)
      (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
      (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armBStTy)).queries
      chalPrimW chalWS ≤ 5 :=
    m5IntBRecvSchedC_prim_le_w F.K_on F.K_ro
      (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
      _ _ _ chalPrimW (Or.inr fun g => by cases g <;> rfl)
  let Γfin : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy ::
    .prod m5RecvSchedResTy intArmStateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh
  have hFin := finishAuthM5RecvKC_prim_le false S F.K_on (Δ := Γfin)
    (.zero : Var Γfin _) (.fst (.var (.succ .zero)))
  unfold m5IntRecvHC
  simp only [letV, bindV, caseOptV, caseSumV, queries_letC,
    Comp.queries, liftPrimComp_chalPrim, v, Ext.wk, Nat.add_zero] at hPrep hA hS hB hFin ⊢
  exact le_trans (Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
    Nat.add_le_add (Nat.max_le.mpr ⟨hA, Nat.max_le.mpr ⟨hS, hB⟩⟩) hFin⟩)) (by omega)

end LegCostQueries

/-! ## Section 3: Hoisted `pqxdhOps` Size and Literal-Size Bounds -/

section LegSize

variable {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}

private theorem m5IntASendTailHC_size_le (K_on : ℕ) (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)).size ≤ 6200 + 4 * bits K_on ∧
    compLitSize (m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)) ≤ 650 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: B 32 :: B 32 :: Δ
  let Γep : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPreTy ::
    .nat :: B 8318 :: Γsp
  let Γct : List PT := .prod (.opt (B authMaxWireLen)) muStTy :: Γep
  have hP1 := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: B 32 :: B 32 :: Δ) (v mst) (v p)
  have hP2 := m5PersistPreparedSendE_size_le (Γ := Γct) (v mst) (v p)
  have hF := finishAuthM5SendNoPHC_size_le (Γ := B authMaxWireLen :: Γct)
    (v p) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    dummyMsgKeysE (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst) (v sh)
  have hD := dummyMsgKeysE_size_le (Γ := B authMaxWireLen :: Γct)
  have hEnc := hmEncPreC_size_le K_on (Δ := .nat :: B 8318 :: Γsp)
    (.pair (armAJt (v aSt)) (.pair (.var .zero)
      (.pair (.var (.succ .zero)) (.pair (pmsMsgPlain (v p)) (armAMuSt (v aSt))))))
  have hPost := encPostC_size_le K_on
    (Δ := B 32 :: .prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encContTy (.opt (B 32)) :: Γep)
    (.pair (.fst (.var (.succ .zero))) (.var .zero))
  have hNon := finishNonIdealSendHC_size_le (Δ := Δ) p mst sh
  have hB1 : bits 1 = 1 := by decide
  simp only [m5IntASendTailHC, bindV, letV, caseOptV, caseSumV,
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
  simp only [queryPrim,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsKeys7,
    Comp.size, Expr.size, compLitSize, exprLitSize]
  refine ⟨?_, ?_⟩
  · grw [hP1.1, hP2.1, hF.1, hD.1, hEnc.1, hPost.1, hNon.1]; clear * -; omega
  · grw [hP1.2, hP2.2, hF.2, hD.2, hEnc.2, hPost.2, hNon.2]; clear * -; omega

private theorem m5IntSSendTailHC_size_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntSSendTailHC p mst sSt sh (Δ := Δ)).size ≤ 5600 ∧
    compLitSize (m5IntSSendTailHC p mst sSt sh (Δ := Δ)) ≤ 350 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck : List PT := .prod (B 32) (B 32) :: .nat :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: spTy :: .opt spTy :: Γck
  have hP := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hF1 := finishAuthM5SendNoPHC_size_le (Γ := B (8184 + 8) :: B 8184 :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero)))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst) (v sh)
  have hF2 := finishAuthM5SendNoPHC_size_le (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero)
    (pmsMsgPlain (v p)) (v mst) (v sh)
  have hB1 : bits 1 = 1 := by decide
  simp only [m5IntSSendTailHC, bindV, letV, caseOptV,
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
    liftPrimComp_size, liftPrimComp_litSize,
    Comp.size, Expr.size, compLitSize, exprLitSize,
    pqOpLitSize, pqxdhOps_opSize_inl, List.length_cons, List.length_nil,
    bits_0, bits_8, bits_firstMsgHdrLen, hB1, v, Ext.wk] at hP hF1 hF2 ⊢
  simp only [queryPrim,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.pmsKeys7,
    Comp.size, Expr.size, compLitSize, exprLitSize]
  refine ⟨?_, ?_⟩
  · grw [hP.1, hF1.1, hF2.1]; clear * -; omega
  · grw [hP.2, hF1.2, hF2.2]; clear * -; omega

private theorem m5IntBSendTailHC_size_le (p : Var Γ₁ preparedM5SendTy)
    (mst : Var Γ₂ authM5StateTy) (bSt : Var Γ₃ armBStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntBSendTailHC p mst bSt sh (Δ := Δ)).size ≤ 4300 ∧
    compLitSize (m5IntBSendTailHC p mst bSt sh (Δ := Δ)) ≤ 80 := by
  have hU := finishUnifSendHC_size_le (Δ := .list (B 32) :: Δ) p mst
    (.zero : Var (.list (B 32) :: Δ) (.list (B 32))) sh
  simp only [m5IntBSendTailHC, letV, bindV, armBJmk, armBNonB2, armBBornMk, armBTargetMk?,
    armBForged, armBMk, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, v, Ext.wk] at hU ⊢
  omega

private theorem m5IntSendHC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendHC S F opk).size ≤
      18500 + 12 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro ∧
    compLitSize (m5IntSendHC S F opk) ≤ 1250 := by
  let Γ0 : List PT := [.prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]
  let Γm : List PT := authM5StateTy :: Γ0
  let Γa : List PT := intArmStateTy :: Γm
  let Γx : List PT := sendQTy :: Γa
  let Γsh : List PT := idealShadowTy :: Γx
  let Γ5 : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Γsh
  have hPrep := prepareAuthM5SendHC_size_le false S F.K_on F.K_ro opk (Δ := Γ5) (.bool false)
    (.zero : Var Γm authM5StateTy) (.zero : Var Γx sendQTy)
  have hA := m5IntASendTailHC_size_le F.K_on
    (Δ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armAStTy)
    (.zero : Var Γsh idealShadowTy)
  have hS := m5IntSSendTailHC_size_le
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armSStTy)
    (.zero : Var Γsh idealShadowTy)
  have hB := m5IntBSendTailHC_size_le
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5)
    (.zero : Var (preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) preparedM5SendTy)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: Γ5) armBStTy)
    (.zero : Var Γsh idealShadowTy)
  have hB1 := bumpSendCountIfSE_size_le (Γ := Γ5) (v (Δ := Γ5) (.zero : Var Γa intArmStateTy))
  have hB2 := bumpSendCountIfSE_size_le (Γ := .opt preparedM5SendTy :: Γ5)
    (v (Δ := .opt preparedM5SendTy :: Γ5) (.zero : Var Γa intArmStateTy))
  unfold m5IntSendHC
  dsimp only [letV, bindV, caseOptV, caseSumV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  refine And.imp (fun h => h.trans (by simp only [Expr.size]; clear * -; omega))
    (fun h => h.trans (by simp only [exprLitSize]; clear * -; omega))
    (comp_bind_size_le (B1 := 6) (L1 := 0) (by decide) <|
     comp_bind_size_le (B1 := 6) (L1 := 0) (by decide) <|
     comp_bind_size_le (B1 := 5) (L1 := 0) (by decide) <|
     comp_bind_size_le (B1 := 4) (L1 := 0) (by decide) <|
     comp_bind_size_le (B1 := 6) (L1 := 0) (by decide) <|
     comp_ite_size_le (Be := 12) (Le := 0) (Bt := 60) (Lt := 0)
       ⟨(opk_cond_size_le opk _).trans (by simp only [isSomeE, pkbOpkB?, Expr.size, v]; omega),
        (le_of_eq (opk_cond_litSize_eq opk _)).trans (by simp only [isSomeE, pkbOpkB?, exprLitSize, v]; omega)⟩
       (by simp only [Comp.size, Expr.size, compLitSize, exprLitSize, aNone, v] at hB1 ⊢
           exact ⟨by grw [hB1.1]; clear * -; omega, by rw [hB1.2]⟩)
       (comp_bind_size_le (liftPrimComp_hm_size_le hPrep) <|
        comp_caseOpt_size_le (Be := 1) (Le := 0) (Bn := 60) (Ln := 0) (by decide)
          (by simp only [Comp.size, Expr.size, compLitSize, exprLitSize, aNone, v] at hB2 ⊢
              exact ⟨by grw [hB2.1]; clear * -; omega, by rw [hB2.2]⟩)
          (comp_caseSum_size_le (Be := 1) (Le := 0) (by decide)
            (comp_bind_size_le hA (B2 := 20) (L2 := 0)
              (by simp only [Comp.size, Expr.size, compLitSize, exprLitSize, v]; omega))
            (comp_caseSum_size_le (Be := 1) (Le := 0) (by decide)
              (comp_bind_size_le hS (B2 := 20) (L2 := 0)
                (by simp only [Comp.size, Expr.size, compLitSize, exprLitSize, v]; omega))
              (comp_bind_size_le (liftPrimComp_hm_size_le hB) (B2 := 20) (L2 := 0)
                (by simp only [Comp.size, Expr.size, compLitSize, exprLitSize, v]; omega))))))

private theorem m5IntRecvHC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvHC S F opk).size ≤
      11900 + 19 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 8 * bits F.K_ro ∧
    compLitSize (m5IntRecvHC S F opk) ≤ 2300 := by
  let Γ0 : List PT := [.prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]
  let Γm : List PT := authM5StateTy :: Γ0
  let Γa : List PT := intArmStateTy :: Γm
  let Γx : List PT := recvQTy :: Γa
  let Γsh : List PT := idealShadowTy :: Γx
  have hPrep := prepareAuthM5RecvHC_size_le false S F.K_on opk (Δ := Γsh)
    (.zero : Var Γm authM5StateTy) (.zero : Var Γx recvQTy) (.zero : Var Γsh idealShadowTy)
  have hA := m5IntARecvSchedC_size_le F.K_on F.K_ro
    (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
    (.zero : Var (armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armAStTy)
  have hS := m5IntSRecvSchedC_size_le F.K_on F.K_ro
    (Δ := armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
    (.zero : Var (armSStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armSStTy)
  have hB := m5IntBRecvSchedC_size_le F.K_on F.K_ro
    (Δ := armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh)
    (.zero : Var Γm authM5StateTy)
    (.zero : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) preparedM5RecvTy)
    (.zero : Var (armBStTy :: .sum armSStTy armBStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh) armBStTy)
  let Γfin : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy ::
    .prod m5RecvSchedResTy intArmStateTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Γsh
  have hFin := finishAuthM5RecvKC_size_le false S F.K_on (Δ := Γfin)
    (.zero : Var Γfin _) (.fst (.var (.succ .zero)))
  unfold m5IntRecvHC
  simp only [letV, bindV, caseOptV, caseSumV, pmrTag, aNone,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    liftPrimComp_hm_size, liftPrimComp_hm_litSize, Comp.size, Expr.size, compLitSize, exprLitSize,
    v, Ext.wk] at hPrep hA hS hB hFin ⊢
  omega

end LegSize

/-! ## Section 4: Atomic Component Bounds (`prfHmacM5{Init,Handle,Finish}HC`) -/

theorem prfHmacM5InitHC_cost_le (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitHC S b).cost ≤ 815 + 9 * Nat.log 2 S.N_sess_tot := by
  unfold prfHmacM5InitHC
  rw [shadowInitC_cost]
  have h := prfHmacM5InitC_cost_le S b
  simp only [Expr.cost]; omega

theorem prfHmacM5InitHC_queries_prim (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitHC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  unfold prfHmacM5InitHC
  rw [shadowInitC_queries]
  exact prfHmacM5InitC_queries_prim S b

private theorem m5IntSendArmHC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendArmHC S F opk).cost ≤
      624500 + 155100 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  have hL := liftM5Comp1_cost_two_mul_le tlPrfHmac (m5IntSendHC S F opk)
    (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
      Expr pqAtomicOps [authSendQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _)
  have hc := m5IntSendHC_cost_le S F opk
  have hr := m5IntSendHC_r64_eq S F opk
  have hSy := syncM5ShadowRespC_cost_le (I := pqPrfHmacIface) F.K_cap
    (Γ := [embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm,
      authSendQAtomicTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
  have hArg : (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
      Expr pqAtomicOps [authSendQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _).cost = 10 := rfl
  simp only [Expr.cost, Expr.v0, Expr.v2] at hSy
  have hL' : (AuthM5KBase.liftM5Comp1 tlPrfHmac (m5IntSendHC S F opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
        Expr pqAtomicOps [authSendQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _)).cost ≤
      622515 + 155100 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro := by omega
  unfold m5IntSendArmHC
  refine le_trans (le_of_eq (shadowBindC_cost (I := pqPrfHmacIface) _ _)) ?_
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  exact (Nat.add_le_add_right (Nat.add_le_add hL' (Nat.add_le_add_right (Nat.add_le_add_right hSy _) _)) _).trans (by omega)

private theorem m5IntRecvArmHC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvArmHC S F opk).cost ≤
      595000 + 1275 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  have hL := liftM5Comp1_cost_two_mul_le tlPrfHmac (m5IntRecvHC S F opk)
    (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
      Expr pqAtomicOps [authRecvQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _)
  have hc := m5IntRecvHC_cost_le S F opk
  have hr := m5IntRecvHC_r64_eq S F opk
  have hSy := syncM5ShadowRespC_cost_le (I := pqPrfHmacIface) F.K_cap
    (Γ := [embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm,
      authRecvQAtomicTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
  have hArg : (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
      Expr pqAtomicOps [authRecvQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _).cost = 10 := rfl
  simp only [Expr.cost, Expr.v0, Expr.v2] at hSy
  have hL' : (AuthM5KBase.liftM5Comp1 tlPrfHmac (m5IntRecvHC S F opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
        Expr pqAtomicOps [authRecvQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _)).cost ≤
      594015 + 1275 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro := by omega
  unfold m5IntRecvArmHC
  refine le_trans (le_of_eq (shadowBindC_cost (I := pqPrfHmacIface) _ _)) ?_
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  exact (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right hL' _) _)
    (Nat.add_le_add_right (Nat.add_le_add_right hSy _) _)) _).trans (by omega)

theorem m5IntRoArmHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shadowArmC (sh := shA)
      (Comp.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStHTy)).cost ≤
      4420 * bits F.K_cap + 1590 := by
  rw [shadowArmC_cost]
  have h := m5IntRoArm_cost_le S F
  omega

theorem m5IntRoRootArmHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shadowArmC (sh := shA)
      (Comp.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)))))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStHTy)).cost ≤
      4420 * bits F.K_cap + 1590 := by
  rw [shadowArmC_cost]
  have h := m5IntRoRootArm_cost_le S F
  omega

theorem prfHmacM5HandleHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacM5HandleHC S F).cost ≤
      625500 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  unfold prfHmacM5HandleHC
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _
    (B := 625000 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
      (8500 * bits F.K_cap + 2100))
    ?_ ?_ ?_ ?_
    (le_trans (m5IntSendArmHC_cost_le S F true) (by omega))
    (le_trans (m5IntSendArmHC_cost_le S F false) (by omega))
    (le_trans (m5IntRecvArmHC_cost_le S F true) (by omega))
    (le_trans (m5IntRecvArmHC_cost_le S F false) (by omega))
    (le_trans (m5IntRoArmHC_cost_le S F) (by omega))
    (le_trans (m5IntRoRootArmHC_cost_le S F) (by omega))
    ?_ ?_) ?_
  · rw [shadowArmC_cost]
    have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst u => m5InitPrin1KeyB false F.K_on mst u)
      (m5InitPrin1KeyB_cost_le false F.K_on _ _) (le_of_eq (m5InitPrin1KeyB_r64_eq false F.K_on _ _))
    omega
  · rw [shadowArmC_cost]
    have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst u => m5CorruptB false F.K_on mst u)
      (m5CorruptB_cost_le false F.K_on _ _) (le_of_eq (m5CorruptB_r64_eq false F.K_on _ _))
    omega
  · rw [shadowArmC_cost]
    have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenSpkB false F.K_on mst x)
      (m5GenSpkB_cost_le false F.K_on _ _) (m5GenSpkB_r64_le false F.K_on _ _)
    omega
  · rw [shadowArmC_cost]
    have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenOpkB false F.K_on mst x)
      (m5GenOpkB_cost_le false F.K_on _ _) (le_of_eq (m5GenOpkB_r64_eq false F.K_on _ _))
    omega
  · simp only [Comp.cost, Expr.cost, Expr.v1]
    have hNone : (aNoneAtomicE (Γ := [])).cost ≤ 30 := by decide
    change (aNoneAtomicE (Γ := [])).cost + 1 + 1 + 1 ≤ _
    omega
  · rw [shadowArmC_cost]
    have h := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q])
      (fun mst sk => m5RegisterB false mst sk)
      (m5RegisterB_cost_le false _ _) (le_of_eq (m5RegisterB_r64_eq false _ _))
    omega
  · simp only [Expr.cost]; omega

theorem prfHmacM5HandleHC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : intShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (prfHmacM5HandleHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      625500 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  let _ := hk; exact (Comp.costAt_le_cost _ _).trans (prfHmacM5HandleHC_cost_le S F)

theorem prfHmacM5HandleHC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : intShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (prfHmacM5HandleHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1670 := by
  unfold prfHmacM5HandleHC
  exact le_trans (dispatchAuthQ_v1_costAt_kind1_le
    _ _ _ _ _ _ _ _ _ _ _ _ s q .nil (B₁ := 4420 * bits F.K_cap + 1590) hk
    (m5IntRoArmHC_cost_le S F) (m5IntRoRootArmHC_cost_le S F)) (by omega)

private theorem liftM5Comp1_pqPrfHmac_prod_queries_le {a r1 r2 : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] (.prod r1 r2))
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (AuthM5KBase.liftM5Comp1 tlPrfHmac c e :
      Comp pqAtomicOps pqPrfHmacIface Γ (.prod (embedTy r1) (embedTy r2))).queries
        authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      c.queries chalPrimW chalWS := by
  rw [samplerZeroQueryWeight_eq]
  exact liftM5Comp1_queries_le tlPrfHmac chalPrimW chalWS authChalIfacePrimQueryWeight
    tlPrfHmac_chalPrimW c e

private theorem liftM5Comp1_pqPrfHmac_queries_le {a r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (AuthM5KBase.liftM5Comp1 tlPrfHmac c e :
      Comp pqAtomicOps pqPrfHmacIface Γ (embedTy r)).queries
        authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      c.queries chalPrimW chalWS := by
  rw [samplerZeroQueryWeight_eq]
  exact liftM5Comp1_queries_le tlPrfHmac chalPrimW chalWS authChalIfacePrimQueryWeight
    tlPrfHmac_chalPrimW c e

private theorem m5IntSendArmHC_queries_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendArmHC S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * S.N_dh + 35 := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  unfold m5IntSendArmHC
  refine le_trans (le_of_eq (shadowBindC_queries (I := pqPrfHmacIface) _ _ _ _)) ?_
  refine (Nat.add_le_add ((liftM5Comp1_pqPrfHmac_prod_queries_le (m5IntSendHC S F opk) _).trans
      (m5IntSendHC_prim_le S F opk))
    (le_of_eq (b := 0) (by simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero]))).trans ?_
  clear * - hmin; omega

private theorem comp_bind_ret_queries_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} (e : Expr pqAtomicOps (a :: Γ) b)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Q : ℕ} (hc : c.queries w ws ≤ Q) :
    (Comp.bind c (.ret e)).queries w ws ≤ Q := by
  change c.queries w ws + 0 ≤ Q; omega

private theorem m5IntRecvArmHC_queries_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvArmHC S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * S.N_dh + 35 := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  unfold m5IntRecvArmHC
  refine le_trans (le_of_eq (shadowBindC_queries (I := pqPrfHmacIface) _ _ _ _)) ?_
  refine (Nat.add_le_add
    (comp_bind_ret_queries_le _ _ _
      ((liftM5Comp1_pqPrfHmac_queries_le (m5IntRecvHC S F opk) _).trans (m5IntRecvHC_prim_le S F opk)))
    (le_of_eq (b := 0) (by simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero]))).trans ?_
  clear * - hmin; omega

theorem prfHmacM5HandleHC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacM5HandleHC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * S.N_dh + 35 := by
  unfold prfHmacM5HandleHC
  refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ (m5IntSendArmHC_queries_prim_le S F true) (m5IntSendArmHC_queries_prim_le S F false)
    (m5IntRecvArmHC_queries_prim_le S F true) (m5IntRecvArmHC_queries_prim_le S F false) ?_ ?_ ?_ ?_
  · rw [shadowArmC_queries]
    exact (m5IntBaseArmC_queries_le S _ (m5InitPrin1KeyB_prim_le false F.K_on _ _)).trans (by omega)
  · rw [shadowArmC_queries]
    exact (m5IntBaseArmC_queries_le S _ (Q := 0) (by change Comp.queries primW primWS _ ≤ 0; rw [m5CorruptB_prim_eq])).trans (by omega)
  · rw [shadowArmC_queries]
    exact (m5IntBaseArmC_queries_le S _ (m5GenSpkB_prim_le false F.K_on _ _)).trans (by omega)
  · rw [shadowArmC_queries]
    exact (m5IntBaseArmC_queries_le S _ (m5GenOpkB_prim_le false F.K_on _ _)).trans (by omega)
  · rw [shadowArmC_queries]
    simp only [Comp.queries, Nat.add_zero]
    exact (le_of_eq (roM5ShadowArmC_queries_zero aiPrfHmac false authChalIfacePrimQueryWeight F.K_cap
      (Γ := [PB 192, intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0)).trans (Nat.zero_le _)
  · rw [shadowArmC_queries]
    simp only [Comp.queries, Nat.add_zero]
    exact (le_of_eq (roRootM5ShadowArmC_queries_zero aiPrfHmac false authChalIfacePrimQueryWeight F.K_cap
      (Γ := [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0)).trans (Nat.zero_le _)
  · simp only [Comp.queries]; omega
  · rw [shadowArmC_queries]
    exact (m5IntBaseArmC_queries_le S _ (m5RegisterB_prim_le false _ _)).trans (by omega)

theorem prfHmacM5FinishHC_cost_le (F : AuthKindFuels) :
    (prfHmacM5FinishHC F).cost ≤ 210 + 37500 * F.K_on + 149243 * F.K_on ^ 2 := by
  unfold prfHmacM5FinishHC
  rw [shadowFstC_cost]
  have h := prfHmacM5FinishC_cost_le F
  omega

theorem prfHmacM5FinishHC_queries_prim (F : AuthKindFuels) :
    (prfHmacM5FinishHC F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  unfold prfHmacM5FinishHC
  rw [shadowFstC_queries]
  exact prfHmacM5FinishC_queries_prim F

/-! ## Section 5: Exported Program Bounds (`totalCost`, `q_prim`, `size`, `blocks`, `costByKind`) -/

theorem prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [prfHmacM5_1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfHmacM5InitHC_cost_le S b
  have hHandle0 := prfHmacM5HandleHC_cost_le S F
  have hFinish0 := prfHmacM5FinishHC_cost_le F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hStep : (prfHmacM5HandleHC S F).cost + 32 ≤
      653500 + 174300 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * ((prfHmacM5HandleHC S F).cost + 32) ≤
      653500 * b.q_total + 174300 * b.q_total ^ 2 +
        32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * ((prfHmacM5HandleHC S F).cost + 32)
      _ ≤ b.q_total * (653500 + 174300 * b.q_total + 32768 * min b.q_total S.N_dh) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 653500 * b.q_total + 174300 * b.q_total ^ 2 +
            32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  clear hHandle0 hStep hKro hKdh hMdQ hCap hCodec
  refine le_trans ?_ (stepCostBudget_ge_floor S b)
  omega

theorem prfHmacM5_1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).totalQueries authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  let F := AuthKindFuels.ofBudget S b
  have hI := prfHmacM5InitHC_queries_prim S b
  have hH := prfHmacM5HandleHC_queries_prim_le S F
  have hF := prfHmacM5FinishHC_queries_prim F
  dsimp only [prfHmacM5_1KeyKindProgH, CostedReduction.totalQueries]
  unfold primQueryBudget
  nlinarith

/-- Semantic primitive-query bound for `prfHmacM5_1KeyKindProgH S b`, directly from its syntactic
query count `prfHmacM5_1KeyKindProgH_q_prim`. -/
theorem prfHmacM5_1KeyKindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    OracleComp.IsQueryBoundP ((prfHmacM5_1KeyKindProgH S b).eval (fun _ => A.1.run) ())
      (fun q => isPrimQuery q = true) (primQueryBudget S b) := by
  refine (CostedReduction.queryBound_eval (R := prfHmacM5_1KeyKindProgH S b)
    (fun q => isPrimQuery q = true) authChalIfacePrimQueryWeight samplerZeroQueryWeight
    ?_ ?_ (fun _ => A.1.run) b.q_total ?_ ()).mono
    (prfHmacM5_1KeyKindProgH_q_prim S b)
  · intro g x hx
    cases g with
    | inl t => simp [authChalIfacePrimQueryWeight]
    | inr t => simp [isPrimQuery] at hx
  · intro n
    change OracleComp.IsQueryBoundP
      (spec := _root_.SignalPqxdh.PrimBaseSpec + _root_.SignalPqxdh.prfHmacSpec)
      (liftM (OracleSpec.query
        (spec := _root_.SignalPqxdh.PrimBaseSpec + _root_.SignalPqxdh.prfHmacSpec)
        (Sum.inl (Sum.inl n))))
      (fun q => isPrimQuery q = true) 0
    rw [OracleComp.isQueryBoundP_query_iff]
    simp [isPrimQuery]
  · intro _
    have h := _root_.SignalPqxdh.QueryBounded.auth_total A.2
    convert h using 1
    funext q; cases q <;> simp [_root_.ReductionDsl.isGameQuery, _root_.SignalPqxdh.isGameQuery]

theorem prfHmacM5_1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  set F := AuthKindFuels.ofBudget S b
  rcases ofBudget_int_size_bits S b with ⟨hbOn, hbRo, hbMdh, hbAvl, _, _, _, _⟩
  change bits F.K_on ≤ bits (stepCostBudget S b) at hbOn
  change bits F.K_ro ≤ bits (stepCostBudget S b) at hbRo
  change bits (min F.K_on S.N_dh) ≤ bits (stepCostBudget S b) at hbMdh
  change bits (avlHeightCap F.K_cap) ≤ bits (stepCostBudget S b) at hbAvl
  obtain ⟨hInit0, hFin0, hB1_0, hB2_0, hB3_0, hB4_0, hB12_0, hRo_0, hRoR_0⟩ :=
    m5IntShared_size_le S b F hbOn hbAvl
  have hInit : (prfHmacM5InitHC S b).size ≤ 3100 + 60 * bits (stepCostBudget S b) := by
    unfold prfHmacM5InitHC; rw [shadowInitC_size]; simp only [Expr.size]; omega
  have hFin : (prfHmacM5FinishHC F).size ≤ 5100 + 60 * bits (stepCostBudget S b) := by
    unfold prfHmacM5FinishHC; rw [shadowFstC_size]; omega
  have hSend : ∀ opk : Bool,
      (m5IntSendArmHC S F opk).size ≤ 192000 + 270 * bits (stepCostBudget S b) := by
    intro opk
    have hK := m5IntSendHC_size_le S F opk
    have hL := liftM5Comp1_size_le tlPrfHmac tlPrfHmac_sizeLe (m5IntSendHC S F opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
        Expr pqAtomicOps [authSendQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _)
    have hSy := syncM5ShadowRespC_size_le (I := pqPrfHmacIface) F.K_cap
      (Γ := [embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm,
        authSendQAtomicTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
    simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hL hSy
    unfold m5IntSendArmHC
    refine le_trans (le_of_eq (shadowBindC_size (I := pqPrfHmacIface) _ _)) ?_
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
    exact (Nat.add_le_add_right (Nat.add_le_add hL (Nat.add_le_add_right (Nat.add_le_add_right hSy _) _)) _).trans (by omega)
  have hRecv : ∀ opk : Bool,
      (m5IntRecvArmHC S F opk).size ≤ 130000 + 380 * bits (stepCostBudget S b) := by
    intro opk
    have hK := m5IntRecvHC_size_le S F opk
    have hL := liftM5Comp1_size_le tlPrfHmac tlPrfHmac_sizeLe (m5IntRecvHC S F opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
        Expr pqAtomicOps [authRecvQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _)
    have hSy := syncM5ShadowRespC_size_le (I := pqPrfHmacIface) F.K_cap
      (Γ := [embedTy _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm,
        authRecvQAtomicTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
    simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hL hSy
    unfold m5IntRecvArmHC
    refine le_trans (le_of_eq (shadowBindC_size (I := pqPrfHmacIface) _ _)) ?_
    simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    exact (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right hL _) _)
      (Nat.add_le_add_right (Nat.add_le_add_right hSy _) _)) _).trans (by omega)
  have hB1 : (shadowArmC (sh := shA) (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst u => m5InitPrin1KeyB false F.K_on mst u))).size ≤
      3250 + 10 * bits (stepCostBudget S b) := by rw [shadowArmC_size]; omega
  have hB2 : (shadowArmC (sh := shA) (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst u => m5CorruptB false F.K_on mst u))).size ≤
      3750 + 20 * bits (stepCostBudget S b) := by rw [shadowArmC_size]; omega
  have hB3 : (shadowArmC (sh := shA) (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenSpkB false F.K_on mst x))).size ≤
      4750 + 20 * bits (stepCostBudget S b) := by rw [shadowArmC_size]; omega
  have hB4 : (shadowArmC (sh := shA) (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenOpkB false F.K_on mst x))).size ≤
      3750 + 10 * bits (stepCostBudget S b) := by rw [shadowArmC_size]; omega
  have hB12 : (shadowArmC (sh := shA) (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst sk => m5RegisterB false mst sk))).size ≤ 3250 := by rw [shadowArmC_size]; omega
  have hRo : (shadowArmC (sh := shA)
      (Comp.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStHTy)).size ≤
      2450 + 2 * bits (stepCostBudget S b) := by rw [shadowArmC_size]; omega
  have hRoR : (shadowArmC (sh := shA)
      (Comp.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)))))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStHTy)).size ≤
      2600 + 2 * bits (stepCostBudget S b) := by rw [shadowArmC_size]; omega
  have hRev : (Comp.ret (.pair aNoneAtomicE .v1) :
      Comp pqAtomicOps pqPrfHmacIface [.unit, intShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStHTy)).size ≤ 50 := by
    have hN : (aNoneAtomicE (Γ := [])).size ≤ 30 := by decide
    simp only [Comp.size, Expr.size, Expr.v1]
    change (aNoneAtomicE (Γ := [])).size + 1 + 1 + 1 ≤ 50
    omega
  have hHandle : (prfHmacM5HandleHC S F).size ≤
      700000 + 1400 * bits (stepCostBudget S b) := by
    unfold prfHmacM5HandleHC
    refine le_trans (dispatchAuthQ_size_le (I := pqPrfHmacIface)
      (.var (.succ .zero) : Expr pqAtomicOps [intShadowStHTy, (authCodec S).Q] _)
      _ _ _ _ _ _ _ _ _ _ _ _) ?_
    have hS1 := hSend true; have hS2 := hSend false
    have hR1 := hRecv true; have hR2 := hRecv false
    simp only [Expr.size]
    omega
  have hBudget : reductionSizeBudget = 2 ^ 24 := rfl
  rw [hBudget]
  change (prfHmacM5InitHC S b).size + (prfHmacM5HandleHC S F).size + (prfHmacM5FinishHC F).size ≤
    2 ^ 24 + 2 ^ 12 * bits (stepCostBudget S b)
  omega

theorem prfHmacM5_1KeyKindProgH_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfHmacM5_1KeyKindProgH S b) :=
  gredBlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    (one_le_pqAuthChalIface_qCost one_le_hmacPrfOracle_qCost) one_le_pqAtomicSamplers_sCost
    S b ℓ (prfHmacM5_1KeyKindProgH S b)
    (prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget S b)
    (prfHmacM5_1KeyKindProgH_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_hmacPrf S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (AuthM5KIntHFix.prfHmacM5_1KeyKindProgH_fix S b)

theorem prfHmacM5_1KeyKindProgH_costByKind (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine costBoundedByKind_fin2_of_armCosts (prfHmacM5_1KeyKindProgH S b) authQueryKind
    (authKindCounts b)
    (prfHmacM5HandleHC_costAt_kind0_le S (AuthKindFuels.ofBudget S b))
    (prfHmacM5HandleHC_costAt_kind1_le S (AuthKindFuels.ofBudget S b)) ?_
  dsimp only [prfHmacM5_1KeyKindProgH]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfHmacM5InitHC_cost_le S b
  have hFin := prfHmacM5FinishHC_cost_le F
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
  have hOn : F.M_on * (625500 + 155100 * F.M_on + 42450 * F.M_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2100) + 32) ≤
      F.M_on * (625532 + 165727 * F.M_on + 32768 * F.M_dh + 945 * F.M_off +
        (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  have hOff : F.M_off * (4420 * bits F.K_cap + 1670 + 32) ≤
      F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by omega)
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
  change (prfHmacM5InitHC S b).cost + _ + _ + (prfHmacM5FinishHC F).cost ≤
    498016 * (F.M_on + 1) * (F.M_on + 1) +
      2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      2 ^ 13 * F.M_off * F.M_on +
      2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  nlinarith

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
