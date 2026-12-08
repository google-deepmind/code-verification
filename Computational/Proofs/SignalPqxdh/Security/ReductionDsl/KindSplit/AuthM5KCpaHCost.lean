/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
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
# Cost, Query, Size, Block, and Per-Kind Bounds for `aeadCpaM5_1KeyKindProgH`

Proves all syntactic two-stage cost, query, size, block-boundedness, and per-kind cost bounds for
the `pow8`-hoisted Audit M5 `AeadIndCpa` reduction `aeadCpaM5_1KeyKindProgH`:
- per-phase `cost`, `queries`, and `size` bounds for all 6 stages,
- `aeadCpaM5_1KeyKindProgH_size_le`,
- `aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget`,
- `aeadCpaM5_1KeyKindProgH_q_prim`,
- `aeadCpaM5_1KeyKindProgH_blocks` (`GRed2BlockBounded`),
- `aeadCpaM5_1KeyKindProgH_costByKind` (`CostBoundedByKind`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost

open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface PTag PSamp B)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetSplit primQueryBudget GRed2BlockBounded
  authQueryKind authKindCounts authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp pqAtomicSig pqAtomicOps pqAtomicSamplers_sizeHonest
  PB bits reductionSizeBudget)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (
  twoStageCostBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy exprLitSize compLitSize pqOpLitSize tlAuthPrim
  tlAuthPrim_primW tlAuthPrim_sizeLe
  gred2BlockBounded_atomic_of_totalCost_le
  one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost
  sampR64W r64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels aNoneAtomicE authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_cost_le dispatchAuthQ_queries_le
  dispatchAuthQ_size_le avl_split_budget_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (
  ofBudget_bits_K_cap_le ofBudget_M_dh_le_M_on)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost (
  shadowArmC_cost shadowArmC_size shadowArmC_queries
  shadowFstC_cost shadowFstC_size shadowFstC_queries
  shadowInitC_cost shadowInitC_size shadowInitC_queries
  shadowBindC_cost shadowBindC_size shadowBindC_queries)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV
  litB natEq natLt isSomeE firstMsgADE
  samplePrim queryPrim primW primWS
  idealShadowTy sendQTy recvQTy
  peIkAPk pkbIkB pkbOpkB? aNone
  bits_0 authMaxMsgLen_val authMaxWireLen_val
  cost_litB cost_samplePrim cost_queryPrim cost_letC firstMsgADE_cost queries_letC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Irc m5Mkc m5Upd dummyMsgKeysE
  preparedM5SendTy pmsUEntry pmsIsFresh pmsIsIdeal pmsFlags pmsBundle pmsM01 pmsKeys7
  pmsEphAPk pmsSpqrCoins pmsDrKey pmsRkCk pmsCk1_0 pmsMsgPlain
  preparedM5RecvTy pmrHstDec pmrTag
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  liftM5Comp1_cost_two_mul_le liftM5Comp1_size_le liftM5Comp1_queries_le
  syncM5ShadowRespC_queries_zero syncM5ShadowRespC_cost_le syncM5ShadowRespC_size_le
  m5InitPrin1KeyB_cost_le m5InitPrin1KeyB_r64_eq m5InitPrin1KeyB_prim_le m5InitPrin1KeyB_size_le
  m5CorruptB_cost_le m5CorruptB_r64_eq m5CorruptB_prim_eq m5CorruptB_size_le
  m5GenSpkB_cost_le m5GenSpkB_r64_le m5GenSpkB_prim_le m5GenSpkB_size_le
  m5GenOpkB_cost_le m5GenOpkB_r64_eq m5GenOpkB_prim_le m5GenOpkB_size_le
  m5RegisterB_cost_le m5RegisterB_r64_eq m5RegisterB_prim_le m5RegisterB_size_le
  m5PersistPreparedSendE_cost m5PersistPreparedSendE_size_le
  finishAuthM5RecvKC_cost_le finishAuthM5RecvKC_r64_eq finishAuthM5RecvKC_prim_le
  finishAuthM5RecvKC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost (
  prepareAuthM5SendHC_cost_le prepareAuthM5SendHC_r64_eq prepareAuthM5SendHC_prim_le
  prepareAuthM5SendHC_size_le
  finishAuthM5SendNoPHC_cost_le finishAuthM5SendNoPHC_r64_eq finishAuthM5SendNoPHC_prim_le
  finishAuthM5SendNoPHC_size_le
  prepareAuthM5RecvHC_cost_le prepareAuthM5RecvHC_r64_eq prepareAuthM5RecvHC_prim_le
  prepareAuthM5RecvHC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  m5CpaMetaTy m5CpaShadowStTy m5CpaPayloadTy m5CpaPayloadAtomTy m5CpaResLegTy
  cmIdx cmSendCount cmSecb cmIncSend
  cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost (
  ofBudget_cpa_size_bits m5CpaEraseEventsE_cost m5CpaEraseEventsE_size_le
  m5GetDBytesE_cost m5GetDBytesE_size_le dummyMsgKeysE_cost dummyMsgKeysE_size_le
  m5CpaSampleCkKC_cost_le m5CpaSampleCkKC_r64_eq m5CpaSampleCkKC_prim_le m5CpaSampleCkKC_size_le
  evalRecvScheduleForcedNoneKC_cost_le evalRecvScheduleForcedNoneKC_r64_eq
  evalRecvScheduleForcedNoneKC_prim_le evalRecvScheduleForcedNoneKC_size_le
  cpaM5BaseArmC_cost_two_mul_le cpaM5BaseArmC_queries_le_raw
  cpaM5RoArmC_cost_le cpaM5RoArmC_queries_zero cpaM5RoArmC_size_le
  cpaM5RoRootArmC_cost_le cpaM5RoRootArmC_queries_zero cpaM5RoRootArmC_size_le
  cpaM5KindInitC_cost_le cpaM5KindInitC_queries_eq cpaM5KindInitC_size_le
  cpaM5KindChDoneC_cost_le cpaM5KindChDoneC_queries_eq cpaM5KindChDoneC_size_le
  cpaM5KindFinishC_cost_le cpaM5KindFinishC_queries_le cpaM5KindFinishC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  m5CpaShadowStHTy m5CpaResLegHTy m5CpaPreLegHTy m5CpaPreAtomHTy
  m5CpaRecvHC m5CpaRecvClosedHC
  m5CpaFinishNormalSendHC m5CpaFinishPreSendHC m5CpaSendPreHC m5CpaSendPostHC
  m5CpaSendPreClosedHC m5CpaSendPostClosedHC m5CpaResumeLegHC
  cpaM5WrapInlH cpaM5RecvArmHC cpaM5SendPostArmHC cpaM5SendPreArmHC
  cpaM5KindInitHC cpaM5KindHandlePreHC cpaM5KindChDoneHC cpaM5KindResumeHC
  cpaM5KindHandlePostHC cpaM5KindFinishHC aeadCpaM5_1KeyKindProgH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHFix (
  aeadCpaM5_1KeyKindProgH_fix)

/-! ## Section 1: Small Local `simp` Bridges -/

@[local simp] private theorem v_cost {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) {h : Ext Γ₁ Δ} :
    (@v Γ₁ Δ t h x).cost = 1 := rfl
@[local simp] private theorem v_size {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) {h : Ext Γ₁ Δ} :
    (@v Γ₁ Δ t h x).size = 1 := rfl
@[local simp] private theorem v_litSize {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) {h : Ext Γ₁ Δ} :
    exprLitSize (@v Γ₁ Δ t h x) = 0 := rfl

@[local simp] private theorem samplePrim_r64_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries (fun _ => 0) (sampR64W rfl) = r64W s := rfl
@[local simp] private theorem queryPrim_r64_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries (fun _ => 0) (sampR64W rfl) = 0 := rfl
@[local simp] private theorem samplePrim_prim_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl
@[local simp] private theorem queryPrim_prim_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries primW primWS = 1 := rfl

private theorem sampR64W_tlAuthPrim (s : PSamp) : sampR64W tlAuthPrim.hsmp s = r64W s := by
  cases s <;> rfl
private theorem bits_1_eq : bits 1 = 1 := by decide
private theorem pqxdhOps_opSize_inl (op : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp op) = 0 := rfl

/-! ## Section 2: Hoisted `pqxdhOps` Subroutines -/

private theorem m5CpaRecvClosedHC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedHC S K_on K_ro opk).cost ≤
      88500 + K_on * 480 + min K_on S.N_dh * 28250 + K_ro * 550 := by
  let ΔBase : List PT := [.prod (.prod authM5StateTy recvQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δx := recvQTy :: Δm
  let Δ0 := idealShadowTy :: Δx
  let Δ1 := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ0
  let Δ2 := authM5StateTy :: Δ1
  let Δ3 := _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RecvSchedResTy :: Δ2
  let Δ4 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Δ3
  have hP := prepareAuthM5RecvHC_cost_le false S K_on opk
    (.zero : Var Δm _) (.zero : Var Δx _) (.zero : Var Δ0 _) (Δ := Δ0)
  have hS := evalRecvScheduleForcedNoneKC_cost_le K_on K_ro
    (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hF := finishAuthM5RecvKC_cost_le false S K_on
    (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  have hE := m5CpaEraseEventsE_cost (Γ := RSM5 :: Δ4) (.snd (v (.zero : Var (RSM5 :: Δ4) _)))
  unfold m5CpaRecvClosedHC m5CpaRecvHC
  simp only [letV, bindV, caseOptV, cost_letC, m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone,
    v_cost, Comp.cost, Expr.cost] at hP hS hF hE ⊢
  omega

private theorem m5CpaRecvClosedHC_r64_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedHC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [m5CpaRecvClosedHC, m5CpaRecvHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    prepareAuthM5RecvHC_r64_eq, evalRecvScheduleForcedNoneKC_r64_eq, finishAuthM5RecvKC_r64_eq]

private theorem m5CpaRecvClosedHC_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedHC S K_on K_ro opk).queries primW primWS ≤
      min K_on S.N_dh * 23 + 16 := by
  let ΔBase : List PT := [.prod (.prod authM5StateTy recvQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δx := recvQTy :: Δm
  let Δ0 := idealShadowTy :: Δx
  let Δ1 := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ0
  let Δ2 := authM5StateTy :: Δ1
  let Δ3 := _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RecvSchedResTy :: Δ2
  let Δ4 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Δ3
  have hP := prepareAuthM5RecvHC_prim_le false S K_on opk
    (.zero : Var Δm _) (.zero : Var Δx _) (.zero : Var Δ0 _) (Δ := Δ0)
  have hS : (AuthM5KCpa.evalRecvScheduleForcedNoneKC K_on K_ro
      (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)).queries primW primWS ≤ 5 :=
    evalRecvScheduleForcedNoneKC_prim_le K_on K_ro (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hF := finishAuthM5RecvKC_prim_le false S K_on
    (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  unfold m5CpaRecvClosedHC m5CpaRecvHC
  simp only [letV, bindV, caseOptV, queries_letC, Comp.queries] at hP hS hF ⊢
  omega

private theorem m5CpaRecvClosedHC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedHC S K_on K_ro opk).size ≤
      6200 + 11 * bits K_on + 10 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (m5CpaRecvClosedHC S K_on K_ro opk) ≤ 320 := by
  let ΔBase : List PT := [.prod (.prod authM5StateTy recvQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δx := recvQTy :: Δm
  let Δ0 := idealShadowTy :: Δx
  let Δ1 := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ0
  let Δ2 := authM5StateTy :: Δ1
  let Δ3 := _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RecvSchedResTy :: Δ2
  let Δ4 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: Δ3
  have hP := prepareAuthM5RecvHC_size_le false S K_on opk
    (.zero : Var Δm _) (.zero : Var Δx _) (.zero : Var Δ0 _) (Δ := Δ0)
  have hS := evalRecvScheduleForcedNoneKC_size_le K_on K_ro
    (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hF := finishAuthM5RecvKC_size_le false S K_on
    (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  have hE := m5CpaEraseEventsE_size_le (Γ := RSM5 :: Δ4) (.snd (v (.zero : Var (RSM5 :: Δ4) _)))
  unfold m5CpaRecvClosedHC m5CpaRecvHC
  simp only [letV, bindV, caseOptV, m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, v_size, v_litSize] at hP hS hF hE ⊢
  omega

private theorem m5CpaFinishNormalSendHC_cost_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishNormalSendHC p mst metaV sh (Δ := Δ)).cost ≤ 81000 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γsp
  let Γad := B 8318 :: Γmk
  let Γct := B authMaxWireLen :: Γad
  have hCk := m5CpaSampleCkKC_cost_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hPers := m5PersistPreparedSendE_cost (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin := finishAuthM5SendNoPHC_cost_le (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen [])
    (v mst) (v sh)
  have hDum := dummyMsgKeysE_cost (Γ := Γct)
  have hEr := m5CpaEraseEventsE_cost (Γ := .prod RSM5 idealShadowTy :: Γct)
    (.snd (.fst (v (.zero : Var (.prod RSM5 idealShadowTy :: Γct) _))))
  unfold m5CpaFinishNormalSendHC
  simp only [letV, bindV, caseOptV, cost_letC, cost_samplePrim, cost_queryPrim, cost_litB,
    firstMsgADE_cost, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    aNone, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val,
    List.length_nil, bits_1_eq] at hCk hPers hFin hDum hEr ⊢
  omega

private theorem m5CpaFinishNormalSendHC_r64_eq {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishNormalSendHC p mst metaV sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [m5CpaFinishNormalSendHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    m5CpaSampleCkKC_r64_eq, finishAuthM5SendNoPHC_r64_eq, samplePrim_r64_eq, queryPrim_r64_eq, r64W]

private theorem m5CpaFinishNormalSendHC_prim_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishNormalSendHC p mst metaV sh (Δ := Δ)).queries primW primWS ≤ 8 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γsp
  let Γad := B 8318 :: Γmk
  let Γct := B authMaxWireLen :: Γad
  have hCk : (AuthM5KCpa.m5CpaSampleCkKC (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))).queries
      primW primWS ≤ 2 := m5CpaSampleCkKC_prim_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hFin := finishAuthM5SendNoPHC_prim_le (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen [])
    (v mst) (v sh)
  simp only [m5CpaFinishNormalSendHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    samplePrim_prim_eq, queryPrim_prim_eq] at hCk hFin ⊢
  omega

private theorem m5CpaFinishNormalSendHC_size_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishNormalSendHC p mst metaV sh (Δ := Δ)).size ≤ 2600 ∧
    compLitSize (m5CpaFinishNormalSendHC p mst metaV sh (Δ := Δ)) ≤ 80 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γsp
  let Γad := B 8318 :: Γmk
  let Γct := B authMaxWireLen :: Γad
  have hCk := m5CpaSampleCkKC_size_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hPers := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin := finishAuthM5SendNoPHC_size_le (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen [])
    (v mst) (v sh)
  have hDum := dummyMsgKeysE_size_le (Γ := Γct)
  have hEr := m5CpaEraseEventsE_size_le (Γ := .prod RSM5 idealShadowTy :: Γct)
    (.snd (.fst (v (.zero : Var (.prod RSM5 idealShadowTy :: Γct) _))))
  unfold m5CpaFinishNormalSendHC
  simp only [letV, bindV, caseOptV, firstMsgADE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    litB, natEq, bits_0, bits_1_eq, aNone, samplePrim, queryPrim,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    List.length_cons, List.length_nil, v] at hCk hPers hFin hDum hEr ⊢
  omega

private theorem m5CpaFinishPreSendHC_cost_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishPreSendHC p mst metaV sh (Δ := Δ)).cost ≤ 81000 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γad := B 8318 :: Γsp
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γad
  let Γct := B authMaxWireLen :: Γmk
  have hCk := m5CpaSampleCkKC_cost_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hPers := m5PersistPreparedSendE_cost (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin := finishAuthM5SendNoPHC_cost_le (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen [])
    (v mst) (v sh)
  have hDum := dummyMsgKeysE_cost (Γ := Γct)
  have hEr := m5CpaEraseEventsE_cost (Γ := .prod RSM5 idealShadowTy :: Γct)
    (.snd (.fst (v (.zero : Var (.prod RSM5 idealShadowTy :: Γct) _))))
  unfold m5CpaFinishPreSendHC
  simp only [letV, bindV, caseOptV, cost_letC, cost_samplePrim, cost_queryPrim, cost_litB,
    firstMsgADE_cost, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    pmsIsFresh, pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsM01, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    natEq, aNone, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val,
    List.length_nil, bits_1_eq] at hCk hPers hFin hDum hEr ⊢
  omega

private theorem m5CpaFinishPreSendHC_r64_eq {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishPreSendHC p mst metaV sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [m5CpaFinishPreSendHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    m5CpaSampleCkKC_r64_eq, finishAuthM5SendNoPHC_r64_eq, samplePrim_r64_eq, queryPrim_r64_eq, r64W]

private theorem m5CpaFinishPreSendHC_prim_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishPreSendHC p mst metaV sh (Δ := Δ)).queries primW primWS ≤ 8 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γad := B 8318 :: Γsp
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γad
  let Γct := B authMaxWireLen :: Γmk
  have hCk : (AuthM5KCpa.m5CpaSampleCkKC (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))).queries
      primW primWS ≤ 2 := m5CpaSampleCkKC_prim_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hFin := finishAuthM5SendNoPHC_prim_le (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen [])
    (v mst) (v sh)
  simp only [m5CpaFinishPreSendHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
    samplePrim_prim_eq, queryPrim_prim_eq] at hCk hFin ⊢
  omega

private theorem m5CpaFinishPreSendHC_size_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishPreSendHC p mst metaV sh (Δ := Δ)).size ≤ 2700 ∧
    compLitSize (m5CpaFinishPreSendHC p mst metaV sh (Δ := Δ)) ≤ 80 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γck := .prod (B 32) (B 32) :: Δ
  let Γsp := spTy :: .opt spTy :: Γck
  let Γad := B 8318 :: Γsp
  let Γmk := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy :: Γad
  let Γct := B authMaxWireLen :: Γmk
  have hCk := m5CpaSampleCkKC_size_le (Γ := Δ) (pmsIsIdeal (v p)) (pmsCk1_0 (v p))
  have hPers := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: Γck) (v mst) (v p)
  have hFin := finishAuthM5SendNoPHC_size_le (Γ := Γct)
    (v p) (.fst (v (.zero : Var Γck _))) (.snd (v (.zero : Var Γck _)))
    (.fst (.snd (v (.zero : Var Γsp _)))) (.snd (.snd (v (.zero : Var Γsp _))))
    dummyMsgKeysE (v (.zero : Var Γad _)) (v (.zero : Var Γct _)) (litB authMaxMsgLen [])
    (v mst) (v sh)
  have hDum := dummyMsgKeysE_size_le (Γ := Γct)
  have hEr := m5CpaEraseEventsE_size_le (Γ := .prod RSM5 idealShadowTy :: Γct)
    (.snd (.fst (v (.zero : Var (.prod RSM5 idealShadowTy :: Γct) _))))
  unfold m5CpaFinishPreSendHC
  simp only [letV, bindV, caseOptV, firstMsgADE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    litB, natEq, bits_0, bits_1_eq, aNone, samplePrim, queryPrim,
    pmsIsFresh, pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsM01, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    List.length_cons, List.length_nil, v] at hCk hPers hFin hDum hEr ⊢
  omega

private theorem m5CpaSendPreClosedHC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedHC S K_on K_ro opk).cost ≤
      118000 + K_on * 3600 + min K_on S.N_dh * 1400 + K_ro * 550 := by
  let ΔBase : List PT := [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δmt := m5CpaMetaTy :: Δm
  let Δx := sendQTy :: Δmt
  let Δ0 := idealShadowTy :: Δx
  let Δ1 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ0
  let Δ2 := preparedM5SendTy :: .opt preparedM5SendTy :: Δ1
  have hP := prepareAuthM5SendHC_cost_le false S K_on K_ro opk (Δ := Δ1)
    (natLt (cmSendCount (v (.zero : Var Δmt _))) (cmIdx (v (.zero : Var Δmt _))))
    (.zero : Var Δm _) (.zero : Var Δx _)
  have hF := m5CpaFinishPreSendHC_cost_le (Δ := Δ2)
    (.zero : Var Δ2 _) (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _)
  unfold m5CpaSendPreClosedHC m5CpaSendPreHC
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV, cost_letC, isSomeE,
      pkbOpkB?, natLt, cmIncSend, cmIdx, cmSendCount, cmSecb, aNone, v_cost, Comp.cost, Expr.cost,
      bits_1_eq] at hP hF ⊢;
     omega)

private theorem m5CpaSendPreClosedHC_r64_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedHC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  cases opk <;>
    simp [m5CpaSendPreClosedHC, m5CpaSendPreHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      prepareAuthM5SendHC_r64_eq, m5CpaFinishPreSendHC_r64_eq]

private theorem m5CpaSendPreClosedHC_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedHC S K_on K_ro opk).queries primW primWS ≤
      min K_on S.N_dh * 9 + 33 := by
  let ΔBase : List PT := [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δmt := m5CpaMetaTy :: Δm
  let Δx := sendQTy :: Δmt
  let Δ0 := idealShadowTy :: Δx
  let Δ1 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ0
  let Δ2 := preparedM5SendTy :: .opt preparedM5SendTy :: Δ1
  have hP := prepareAuthM5SendHC_prim_le false S K_on K_ro opk (Δ := Δ1)
    (natLt (cmSendCount (v (.zero : Var Δmt _))) (cmIdx (v (.zero : Var Δmt _))))
    (.zero : Var Δm _) (.zero : Var Δx _)
  have hF := m5CpaFinishPreSendHC_prim_le (Δ := Δ2)
    (.zero : Var Δ2 _) (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _)
  cases opk <;>
    (simp only [m5CpaSendPreClosedHC, m5CpaSendPreHC, letV, bindV, caseOptV, queries_letC,
      Comp.queries] at hP hF ⊢;
     omega)

private theorem m5CpaSendPreClosedHC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedHC S K_on K_ro opk).size ≤
      4400 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (m5CpaSendPreClosedHC S K_on K_ro opk) ≤ 200 := by
  let ΔBase : List PT := [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δmt := m5CpaMetaTy :: Δm
  let Δx := sendQTy :: Δmt
  let Δ0 := idealShadowTy :: Δx
  let Δ1 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ0
  let Δ2 := preparedM5SendTy :: .opt preparedM5SendTy :: Δ1
  have hP := prepareAuthM5SendHC_size_le false S K_on K_ro opk (Δ := Δ1)
    (natLt (cmSendCount (v (.zero : Var Δmt _))) (cmIdx (v (.zero : Var Δmt _))))
    (.zero : Var Δm _) (.zero : Var Δx _)
  have hF := m5CpaFinishPreSendHC_size_le (Δ := Δ2)
    (.zero : Var Δ2 _) (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _)
  unfold m5CpaSendPreClosedHC m5CpaSendPreHC
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV, isSomeE, pkbOpkB?,
      natLt, cmIncSend, cmIdx, cmSendCount, cmSecb, aNone,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size, compLitSize, exprLitSize, bits_1_eq, v_size, v_litSize] at hP hF ⊢;
     omega)

private theorem m5CpaSendPostClosedHC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedHC S K_on K_ro opk).cost ≤
      118000 + K_on * 3600 + min K_on S.N_dh * 1400 + K_ro * 550 := by
  let ΔBase : List PT := [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δmt := m5CpaMetaTy :: Δm
  let Δx := sendQTy :: Δmt
  let Δ0 := idealShadowTy :: Δx
  let Δ1 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ0
  let Δ2 := preparedM5SendTy :: .opt preparedM5SendTy :: Δ1
  have hP := prepareAuthM5SendHC_cost_le false S K_on K_ro opk (Δ := Δ1)
    (natLt (cmSendCount (v (.zero : Var Δmt _))) (cmIdx (v (.zero : Var Δmt _))))
    (.zero : Var Δm _) (.zero : Var Δx _)
  have hF := m5CpaFinishNormalSendHC_cost_le (Δ := Δ2)
    (.zero : Var Δ2 _) (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _)
  unfold m5CpaSendPostClosedHC m5CpaSendPostHC
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV, cost_letC, isSomeE,
      pkbOpkB?, natLt, cmIncSend, cmIdx, cmSendCount, cmSecb, aNone, v_cost, Comp.cost, Expr.cost,
      bits_1_eq] at hP hF ⊢;
     omega)

private theorem m5CpaSendPostClosedHC_r64_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedHC S K_on K_ro opk).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  cases opk <;>
    simp [m5CpaSendPostClosedHC, m5CpaSendPostHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      prepareAuthM5SendHC_r64_eq, m5CpaFinishNormalSendHC_r64_eq]

private theorem m5CpaSendPostClosedHC_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedHC S K_on K_ro opk).queries primW primWS ≤
      min K_on S.N_dh * 9 + 33 := by
  let ΔBase : List PT := [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δmt := m5CpaMetaTy :: Δm
  let Δx := sendQTy :: Δmt
  let Δ0 := idealShadowTy :: Δx
  let Δ1 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ0
  let Δ2 := preparedM5SendTy :: .opt preparedM5SendTy :: Δ1
  have hP := prepareAuthM5SendHC_prim_le false S K_on K_ro opk (Δ := Δ1)
    (natLt (cmSendCount (v (.zero : Var Δmt _))) (cmIdx (v (.zero : Var Δmt _))))
    (.zero : Var Δm _) (.zero : Var Δx _)
  have hF := m5CpaFinishNormalSendHC_prim_le (Δ := Δ2)
    (.zero : Var Δ2 _) (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _)
  cases opk <;>
    (simp only [m5CpaSendPostClosedHC, m5CpaSendPostHC, letV, bindV, caseOptV, queries_letC,
      Comp.queries] at hP hF ⊢;
     omega)

private theorem m5CpaSendPostClosedHC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedHC S K_on K_ro opk).size ≤
      4300 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (m5CpaSendPostClosedHC S K_on K_ro opk) ≤ 200 := by
  let ΔBase : List PT := [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δmt := m5CpaMetaTy :: Δm
  let Δx := sendQTy :: Δmt
  let Δ0 := idealShadowTy :: Δx
  let Δ1 := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ0
  let Δ2 := preparedM5SendTy :: .opt preparedM5SendTy :: Δ1
  have hP := prepareAuthM5SendHC_size_le false S K_on K_ro opk (Δ := Δ1)
    (natLt (cmSendCount (v (.zero : Var Δmt _))) (cmIdx (v (.zero : Var Δmt _))))
    (.zero : Var Δm _) (.zero : Var Δx _)
  have hF := m5CpaFinishNormalSendHC_size_le (Δ := Δ2)
    (.zero : Var Δ2 _) (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _)
  unfold m5CpaSendPostClosedHC m5CpaSendPostHC
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV, isSomeE, pkbOpkB?,
      natLt, cmIncSend, cmIdx, cmSendCount, cmSecb, aNone,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size, compLitSize, exprLitSize, bits_1_eq, v_size, v_litSize] at hP hF ⊢;
     omega)

private theorem m5CpaResumeLegHC_cost_le : m5CpaResumeLegHC.cost ≤ 28000 := by
  let ΔBase : List PT :=
    [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen))))
      idealShadowTy]
  let Δmst : List PT := authM5StateTy :: ΔBase
  let Δmeta : List PT := m5CpaMetaTy :: Δmst
  let Δpd : List PT := m5CpaPayloadTy :: Δmeta
  let Δ0 : List PT := .opt (B authMaxWireLen) :: Δpd
  let Δsh : List PT := idealShadowTy :: Δ0
  let Δct : List PT := B authMaxWireLen :: Δsh
  let Δp : List PT := preparedM5SendTy :: Δct
  let Δms : List PT := B 32 :: Δp
  let Δc1 : List PT := B 32 :: Δms
  let Δsa : List PT := .opt (B 32) :: Δc1
  let Δpq : List PT := B authMaxWireLen :: Δsa
  let Δ1 : List PT := B 8318 :: Δpq
  have hGd := m5GetDBytesE_cost (Γ := Δsh) (v (.zero : Var Δ0 _))
  have hFin := finishAuthM5SendNoPHC_cost_le (Γ := Δ1)
    (v (.zero : Var Δp _)) (v (.zero : Var Δms _)) (v (.zero : Var Δc1 _))
    (v (.zero : Var Δsa _)) (v (.zero : Var Δpq _))
    dummyMsgKeysE (v (.zero : Var Δ1 _)) (v (.zero : Var Δct _))
    (litB authMaxMsgLen []) (v (.zero : Var Δmst _)) (v (.zero : Var Δsh _))
  have hDum := dummyMsgKeysE_cost (Γ := Δ1)
  have hEr := m5CpaEraseEventsE_cost (Γ := .prod RSM5 idealShadowTy :: Δ1)
    (.snd (.fst (v (.zero : Var (.prod RSM5 idealShadowTy :: Δ1) _))))
  unfold m5CpaResumeLegHC
  simp only [letV, bindV, cost_letC, cost_litB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    v_cost, Comp.cost, Expr.cost, authMaxMsgLen_val, authMaxWireLen_val,
    List.length_nil, bits_1_eq] at hGd hFin hDum hEr ⊢
  omega

private theorem m5CpaResumeLegHC_r64_eq :
    m5CpaResumeLegHC.queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [m5CpaResumeLegHC, letV, bindV, queries_letC, Comp.queries, finishAuthM5SendNoPHC_r64_eq]

private theorem m5CpaResumeLegHC_prim_le :
    m5CpaResumeLegHC.queries primW primWS ≤ 3 := by
  let ΔBase : List PT :=
    [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen))))
      idealShadowTy]
  let Δmst : List PT := authM5StateTy :: ΔBase
  let Δmeta : List PT := m5CpaMetaTy :: Δmst
  let Δpd : List PT := m5CpaPayloadTy :: Δmeta
  let Δ0 : List PT := .opt (B authMaxWireLen) :: Δpd
  let Δsh : List PT := idealShadowTy :: Δ0
  let Δct : List PT := B authMaxWireLen :: Δsh
  let Δp : List PT := preparedM5SendTy :: Δct
  let Δms : List PT := B 32 :: Δp
  let Δc1 : List PT := B 32 :: Δms
  let Δsa : List PT := .opt (B 32) :: Δc1
  let Δpq : List PT := B authMaxWireLen :: Δsa
  let Δ1 : List PT := B 8318 :: Δpq
  have hFin := finishAuthM5SendNoPHC_prim_le (Γ := Δ1)
    (v (.zero : Var Δp _)) (v (.zero : Var Δms _)) (v (.zero : Var Δc1 _))
    (v (.zero : Var Δsa _)) (v (.zero : Var Δpq _))
    dummyMsgKeysE (v (.zero : Var Δ1 _)) (v (.zero : Var Δct _))
    (litB authMaxMsgLen []) (v (.zero : Var Δmst _)) (v (.zero : Var Δsh _))
  unfold m5CpaResumeLegHC
  simp only [letV, bindV, queries_letC, Comp.queries] at hFin ⊢
  omega

private theorem m5CpaResumeLegHC_size_le :
    m5CpaResumeLegHC.size ≤ 2100 ∧ compLitSize m5CpaResumeLegHC ≤ 50 := by
  let ΔBase : List PT :=
    [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen))))
      idealShadowTy]
  let Δmst : List PT := authM5StateTy :: ΔBase
  let Δmeta : List PT := m5CpaMetaTy :: Δmst
  let Δpd : List PT := m5CpaPayloadTy :: Δmeta
  let Δ0 : List PT := .opt (B authMaxWireLen) :: Δpd
  let Δsh : List PT := idealShadowTy :: Δ0
  let Δct : List PT := B authMaxWireLen :: Δsh
  let Δp : List PT := preparedM5SendTy :: Δct
  let Δms : List PT := B 32 :: Δp
  let Δc1 : List PT := B 32 :: Δms
  let Δsa : List PT := .opt (B 32) :: Δc1
  let Δpq : List PT := B authMaxWireLen :: Δsa
  let Δ1 : List PT := B 8318 :: Δpq
  have hGd := m5GetDBytesE_size_le (Γ := Δsh) (v (.zero : Var Δ0 _))
  have hFin := finishAuthM5SendNoPHC_size_le (Γ := Δ1)
    (v (.zero : Var Δp _)) (v (.zero : Var Δms _)) (v (.zero : Var Δc1 _))
    (v (.zero : Var Δsa _)) (v (.zero : Var Δpq _))
    dummyMsgKeysE (v (.zero : Var Δ1 _)) (v (.zero : Var Δct _))
    (litB authMaxMsgLen []) (v (.zero : Var Δmst _)) (v (.zero : Var Δsh _))
  have hDum := dummyMsgKeysE_size_le (Γ := Δ1)
  have hEr := m5CpaEraseEventsE_size_le (Γ := .prod RSM5 idealShadowTy :: Δ1)
    (.snd (.fst (v (.zero : Var (.prod RSM5 idealShadowTy :: Δ1) _))))
  unfold m5CpaResumeLegHC
  simp only [letV, bindV, litB, cmIncSend, cmIdx, cmSendCount, cmSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, pqxdhOps_opSize_inl,
    List.length_nil, bits_1_eq, v] at hGd hFin hDum hEr ⊢
  omega

/-! ## Section 3: Hoisted Atomic Arm & Stage Component Bounds -/

private abbrev cpaM5ArmBH0 (S : Setup) (F : AuthKindFuels) : ℕ :=
  178000 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100)

private abbrev cpaM5ArmQH0 (S : Setup) (F : AuthKindFuels) : ℕ :=
  23 * min F.K_on S.N_dh + 33

private theorem cpaM5WrapInlH_cost_le {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy)} {B : ℕ} (hm : m.cost ≤ B) :
    (cpaM5WrapInlH m).cost ≤ B + 4 := by
  simp only [cpaM5WrapInlH, Comp.cost, Expr.cost, Expr.v0]; omega

private theorem cpaM5WrapInlH_queries_le {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy)} {Q : ℕ}
    (hm : m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q) :
    (cpaM5WrapInlH m).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  simpa [cpaM5WrapInlH, Comp.queries] using hm

private theorem cpaM5WrapInlH_size_le {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy)} {Z : ℕ} (hm : m.size ≤ Z) :
    (cpaM5WrapInlH m).size ≤ Z + 4 := by
  simp only [cpaM5WrapInlH, Comp.size, Expr.size, Expr.v0]; omega

private theorem cpaM5BaseArmC_cost_le (S : Setup) (F : AuthKindFuels) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {C R : ℕ}
    (hc : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).cost ≤ C)
    (hr : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries
      (fun _ => 0) (sampR64W rfl) ≤ R)
    (hCR : 140 + 3 * C + 78 * R ≤ 2 * cpaM5ArmBH0 S F) :
    (shadowArmC (sh := shA) (cpaM5BaseArmC step (Γ := Γ))).cost ≤ cpaM5ArmBH0 S F := by
  rw [shadowArmC_cost]
  have h := cpaM5BaseArmC_cost_two_mul_le step (Γ := Γ) hc hr
  omega

private theorem cpaM5BaseArmC_queries_le (S : Setup) (F : AuthKindFuels) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} (Q : ℕ)
    (hq : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hQ : Q ≤ cpaM5ArmQH0 S F) :
    (shadowArmC (sh := shA) (cpaM5BaseArmC step (Γ := Γ))).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaM5ArmQH0 S F := by
  rw [shadowArmC_queries]
  exact (cpaM5BaseArmC_queries_le_raw step Q hq).trans hQ

private theorem cpaM5BaseArmC_size_le {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {Z L : ℕ}
    (hz : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).size ≤ Z)
    (hl : compLitSize (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero) ≤ L) :
    (shadowArmC (sh := shA) (cpaM5BaseArmC step (Γ := Γ))).size ≤ 140 + 10 * Z + L := by
  rw [shadowArmC_size]
  have h := AuthM5KCpaCost.cpaM5BaseArmC_size_le step (Γ := Γ) hz hl
  omega

theorem cpaM5RoArmHC_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (shadowArmC (sh := shA) (cpaM5RoArmC cap (Γ := Γ))).cost ≤ 4420 * bits cap + 1590 := by
  rw [shadowArmC_cost]; have h := cpaM5RoArmC_cost_le cap (Γ := Γ); omega

private theorem cpaM5RoArmHC_queries_zero (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (shadowArmC (sh := shA) (cpaM5RoArmC cap (Γ := Γ))).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [shadowArmC_queries]; exact cpaM5RoArmC_queries_zero cap (Γ := Γ)

private theorem cpaM5RoArmHC_size_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (shadowArmC (sh := shA) (cpaM5RoArmC cap (Γ := Γ))).size ≤ 2420 + 2 * bits (avlHeightCap cap) := by
  rw [shadowArmC_size]; have h := cpaM5RoArmC_size_le cap (Γ := Γ); omega

theorem cpaM5RoRootArmHC_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (shadowArmC (sh := shA) (cpaM5RoRootArmC cap (Γ := Γ))).cost ≤ 4420 * bits cap + 1590 := by
  rw [shadowArmC_cost]; have h := cpaM5RoRootArmC_cost_le cap (Γ := Γ); omega

private theorem cpaM5RoRootArmHC_queries_zero (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (shadowArmC (sh := shA) (cpaM5RoRootArmC cap (Γ := Γ))).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [shadowArmC_queries]; exact cpaM5RoRootArmC_queries_zero cap (Γ := Γ)

private theorem cpaM5RoRootArmHC_size_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (shadowArmC (sh := shA) (cpaM5RoRootArmC cap (Γ := Γ))).size ≤ 2470 + 2 * bits (avlHeightCap cap) := by
  rw [shadowArmC_size]; have h := cpaM5RoRootArmC_size_le cap (Γ := Γ); omega

private theorem cpaM5RecvArmHC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RecvArmHC S F opk (Γ := Γ)).cost ≤ cpaM5ArmBH0 S F := by
  have hl := liftM5Comp1_cost_two_mul_le tlAuthPrim (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
    (.pair (.pair (.fst (.fst .v1)) .v0) .v2 :
      Expr pqAtomicOps (authRecvQAtomicTy :: m5CpaShadowStTy :: shA :: Γ) _)
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp] at hl
  have hc := m5CpaRecvClosedHC_cost_le S F.K_on F.K_ro opk
  have hr := m5CpaRecvClosedHC_r64_eq S F.K_on F.K_ro opk
  have hs := syncM5ShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap
    (.v0 : Expr pqAtomicOps (embedTy RSM5 :: authRecvQAtomicTy :: m5CpaShadowStTy :: Γ) _)
    (.snd (.fst .v2))
  unfold cpaM5RecvArmHC cpaM5ArmBH0
  rw [shadowBindC_cost]
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hl hs ⊢
  omega

private theorem cpaM5RecvArmHC_queries_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RecvArmHC S F opk (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaM5ArmQH0 S F := by
  have hl := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
    (.pair (.pair (.fst (.fst .v1)) .v0) .v2 :
      Expr pqAtomicOps (authRecvQAtomicTy :: m5CpaShadowStTy :: shA :: Γ) _)
  have hq := m5CpaRecvClosedHC_prim_le S F.K_on F.K_ro opk
  unfold cpaM5RecvArmHC cpaM5ArmQH0 samplerZeroQueryWeight
  rw [shadowBindC_queries]
  simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero] at hl ⊢
  omega

private theorem cpaM5RecvArmHC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RecvArmHC S F opk (Γ := Γ)).size ≤
      67000 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  have hl := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
    (.pair (.pair (.fst (.fst .v1)) .v0) .v2 :
      Expr pqAtomicOps (authRecvQAtomicTy :: m5CpaShadowStTy :: shA :: Γ) _)
  have hz := m5CpaRecvClosedHC_size_le S F.K_on F.K_ro opk
  have hs := syncM5ShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap
    (.v0 : Expr pqAtomicOps (embedTy RSM5 :: authRecvQAtomicTy :: m5CpaShadowStTy :: Γ) _)
    (.snd (.fst .v2))
  unfold cpaM5RecvArmHC
  rw [shadowBindC_size]
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hl hs ⊢
  omega

private theorem cpaM5SendPreArmHC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPreArmHC S F opk (Γ := Γ)).cost ≤ cpaM5ArmBH0 S F + 4 := by
  have hl := liftM5Comp1_cost_two_mul_le tlAuthPrim (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
    (.pair (.pair (.pair (.fst (.fst (.fst .v1))) (.snd (.fst .v1))) .v0) (.snd .v1) :
      Expr pqAtomicOps (authSendQAtomicTy :: m5CpaShadowStHTy :: Γ) _)
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp] at hl
  have hc := m5CpaSendPreClosedHC_cost_le S F.K_on F.K_ro opk
  have hr := m5CpaSendPreClosedHC_r64_eq S F.K_on F.K_ro opk
  have hs := syncM5ShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap
    (.fst (.fst .v0) : Expr pqAtomicOps (embedTy m5CpaResLegHTy :: embedTy m5CpaPreLegHTy ::
      authSendQAtomicTy :: m5CpaShadowStHTy :: Γ) _)
    (.snd (.fst (.fst .v3)))
  unfold cpaM5SendPreArmHC cpaM5ArmBH0
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v3] at hl hs ⊢
  omega

private theorem cpaM5SendPreArmHC_queries_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPreArmHC S F opk (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaM5ArmQH0 S F := by
  have hl := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
    (.pair (.pair (.pair (.fst (.fst (.fst .v1))) (.snd (.fst .v1))) .v0) (.snd .v1) :
      Expr pqAtomicOps (authSendQAtomicTy :: m5CpaShadowStHTy :: Γ) _)
  have hq := m5CpaSendPreClosedHC_prim_le S F.K_on F.K_ro opk
  unfold cpaM5SendPreArmHC cpaM5ArmQH0 samplerZeroQueryWeight
  simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero, Nat.max_self] at hl ⊢
  omega

private theorem cpaM5SendPreArmHC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPreArmHC S F opk (Γ := Γ)).size ≤
      49000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  have hl := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
    (.pair (.pair (.pair (.fst (.fst (.fst .v1))) (.snd (.fst .v1))) .v0) (.snd .v1) :
      Expr pqAtomicOps (authSendQAtomicTy :: m5CpaShadowStHTy :: Γ) _)
  have hz := m5CpaSendPreClosedHC_size_le S F.K_on F.K_ro opk
  have hs := syncM5ShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap
    (.fst (.fst .v0) : Expr pqAtomicOps (embedTy m5CpaResLegHTy :: embedTy m5CpaPreLegHTy ::
      authSendQAtomicTy :: m5CpaShadowStHTy :: Γ) _)
    (.snd (.fst (.fst .v3)))
  unfold cpaM5SendPreArmHC
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v3] at hl hs ⊢
  omega

private theorem cpaM5SendPostArmHC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPostArmHC S F opk (Γ := Γ)).cost ≤ cpaM5ArmBH0 S F := by
  have hl := liftM5Comp1_cost_two_mul_le tlAuthPrim (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
    (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
      Expr pqAtomicOps (authSendQAtomicTy :: m5CpaShadowStTy :: shA :: Γ) _)
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp] at hl
  have hc := m5CpaSendPostClosedHC_cost_le S F.K_on F.K_ro opk
  have hr := m5CpaSendPostClosedHC_r64_eq S F.K_on F.K_ro opk
  have hs := syncM5ShadowRespC_cost_le (I := pqAuthPrimIface) F.K_cap
    (.fst .v0 : Expr pqAtomicOps (embedTy m5CpaResLegTy ::
      authSendQAtomicTy :: m5CpaShadowStTy :: Γ) _)
    (.snd (.fst .v2))
  unfold cpaM5SendPostArmHC cpaM5ArmBH0
  rw [shadowBindC_cost]
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hl hs ⊢
  omega

private theorem cpaM5SendPostArmHC_queries_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPostArmHC S F opk (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      cpaM5ArmQH0 S F := by
  have hl := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
    (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
      Expr pqAtomicOps (authSendQAtomicTy :: m5CpaShadowStTy :: shA :: Γ) _)
  have hq := m5CpaSendPostClosedHC_prim_le S F.K_on F.K_ro opk
  unfold cpaM5SendPostArmHC cpaM5ArmQH0 samplerZeroQueryWeight
  rw [shadowBindC_queries]
  simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero] at hl ⊢
  omega

private theorem cpaM5SendPostArmHC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPostArmHC S F opk (Γ := Γ)).size ≤
      48000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  have hl := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
    (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
      Expr pqAtomicOps (authSendQAtomicTy :: m5CpaShadowStTy :: shA :: Γ) _)
  have hz := m5CpaSendPostClosedHC_size_le S F.K_on F.K_ro opk
  have hs := syncM5ShadowRespC_size_le (I := pqAuthPrimIface) F.K_cap
    (.fst .v0 : Expr pqAtomicOps (embedTy m5CpaResLegTy ::
      authSendQAtomicTy :: m5CpaShadowStTy :: Γ) _)
    (.snd (.fst .v2))
  unfold cpaM5SendPostArmHC
  rw [shadowBindC_size]
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hl hs ⊢
  omega

/-! ### Stage-Level Cost, Query, and Size Bounds -/

theorem cpaM5KindInitHC_cost_le (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitHC S b).cost ≤ 820 + 2 * Nat.log 2 S.N_sess_tot := by
  have h := cpaM5KindInitC_cost_le S b
  unfold cpaM5KindInitHC; rw [shadowInitC_cost]; simp only [Expr.cost]; omega

theorem cpaM5KindInitHC_queries_eq (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitHC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  unfold cpaM5KindInitHC; rw [shadowInitC_queries]; exact cpaM5KindInitC_queries_eq S b

theorem cpaM5KindInitHC_size_le (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitHC S b).size ≤ 1820 + 10 * bits (min b.q_total S.N_send_tot) := by
  have h := cpaM5KindInitC_size_le S b
  unfold cpaM5KindInitHC; rw [shadowInitC_size]; simp only [Expr.size]; omega

theorem cpaM5KindChDoneHC_cost_le : cpaM5KindChDoneHC.cost ≤ 25010 := by
  have h := cpaM5KindChDoneC_cost_le
  unfold cpaM5KindChDoneHC; rw [shadowFstC_cost]; omega

theorem cpaM5KindChDoneHC_queries_eq :
    cpaM5KindChDoneHC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  unfold cpaM5KindChDoneHC; rw [shadowFstC_queries]; exact cpaM5KindChDoneC_queries_eq

theorem cpaM5KindChDoneHC_size_le : cpaM5KindChDoneHC.size ≤ 410 := by
  have h := cpaM5KindChDoneC_size_le
  unfold cpaM5KindChDoneHC; rw [shadowFstC_size]; omega

theorem cpaM5KindResumeHC_cost_le (S : Setup) : (cpaM5KindResumeHC S).cost ≤ 43000 := by
  have hl := liftM5Comp1_cost_two_mul_le tlAuthPrim m5CpaResumeLegHC
    (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0) :
      Expr pqAtomicOps [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)] _)
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp] at hl
  have hc := m5CpaResumeLegHC_cost_le
  have hr := m5CpaResumeLegHC_r64_eq
  unfold cpaM5KindResumeHC
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hl ⊢
  omega

theorem cpaM5KindResumeHC_queries_le (S : Setup) :
    (cpaM5KindResumeHC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ 3 := by
  have hl := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW m5CpaResumeLegHC
    (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0) :
      Expr pqAtomicOps [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)] _)
  have hq := m5CpaResumeLegHC_prim_le
  unfold cpaM5KindResumeHC samplerZeroQueryWeight
  simp only [Comp.queries, Nat.add_zero] at hl ⊢
  omega

theorem cpaM5KindResumeHC_size_le (S : Setup) : (cpaM5KindResumeHC S).size ≤ 22000 := by
  have hl := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe m5CpaResumeLegHC
    (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0) :
      Expr pqAtomicOps [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)] _)
  have hz := m5CpaResumeLegHC_size_le
  unfold cpaM5KindResumeHC
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hl ⊢
  omega

theorem cpaM5KindFinishHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishHC S F).cost ≤
      310 + 630 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 := by
  have h := cpaM5KindFinishC_cost_le S F
  unfold cpaM5KindFinishHC; rw [shadowFstC_cost]; omega

theorem cpaM5KindFinishHC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 := by
  unfold cpaM5KindFinishHC; rw [shadowFstC_queries]; exact cpaM5KindFinishC_queries_le S F

theorem cpaM5KindFinishHC_size_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishHC S F).size ≤
      6610 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  have h := cpaM5KindFinishC_size_le S F
  unfold cpaM5KindFinishHC; rw [shadowFstC_size]; omega

theorem cpaM5KindHandlePreHC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (cpaM5KindHandlePreHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1680 := by
  unfold cpaM5KindHandlePreHC
  refine le_trans (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₁ := 4420 * bits F.K_cap + 1620) hk
    ((cpaM5WrapInlH_cost_le (cpaM5RoArmHC_cost_le F.K_cap)).trans (by omega))
    ((cpaM5WrapInlH_cost_le (cpaM5RoRootArmHC_cost_le F.K_cap)).trans (by omega))) (by omega)

theorem cpaM5KindHandlePreHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreHC S F).cost ≤
      178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  unfold cpaM5KindHandlePreHC
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := cpaM5ArmBH0 S F + 4)
    (cpaM5WrapInlH_cost_le (cpaM5BaseArmC_cost_le S F _ (m5InitPrin1KeyB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5InitPrin1KeyB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmBH0; omega)))
    (cpaM5WrapInlH_cost_le (cpaM5BaseArmC_cost_le S F _ (m5CorruptB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5CorruptB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmBH0; omega)))
    (cpaM5WrapInlH_cost_le (cpaM5BaseArmC_cost_le S F _ (m5GenSpkB_cost_le false F.K_on _ _)
      (m5GenSpkB_r64_le false F.K_on _ _) (by unfold cpaM5ArmBH0; omega)))
    (cpaM5WrapInlH_cost_le (cpaM5BaseArmC_cost_le S F _ (m5GenOpkB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5GenOpkB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmBH0; omega)))
    (cpaM5SendPreArmHC_cost_le S F true)
    (cpaM5SendPreArmHC_cost_le S F false)
    (cpaM5WrapInlH_cost_le (cpaM5RecvArmHC_cost_le S F true))
    (cpaM5WrapInlH_cost_le (cpaM5RecvArmHC_cost_le S F false))
    ((cpaM5WrapInlH_cost_le (cpaM5RoArmHC_cost_le F.K_cap)).trans (by unfold cpaM5ArmBH0; omega))
    ((cpaM5WrapInlH_cost_le (cpaM5RoRootArmHC_cost_le F.K_cap)).trans (by unfold cpaM5ArmBH0; omega))
    (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; unfold cpaM5ArmBH0; omega)
    (cpaM5WrapInlH_cost_le (cpaM5BaseArmC_cost_le S F _ (m5RegisterB_cost_le false _ _)
      (Nat.le_of_eq (m5RegisterB_r64_eq false _ _)) (by unfold cpaM5ArmBH0; omega))))
    (by simp only [Expr.cost]; unfold cpaM5ArmBH0; omega)

theorem cpaM5KindHandlePreHC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (cpaM5KindHandlePreHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  let _ := hk; exact (Comp.costAt_le_cost _ _).trans (cpaM5KindHandlePreHC_cost_le S F)

theorem cpaM5KindHandlePreHC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      23 * min F.K_on S.N_dh + 33 := by
  change _ ≤ cpaM5ArmQH0 S F
  unfold cpaM5KindHandlePreHC
  exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cpaM5WrapInlH_queries_le (cpaM5BaseArmC_queries_le S F _ 1
      (m5InitPrin1KeyB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQH0; omega)))
    (cpaM5WrapInlH_queries_le (cpaM5BaseArmC_queries_le S F _ 0
      (by change Comp.queries primW primWS _ ≤ 0; rw [m5CorruptB_prim_eq]) (by unfold cpaM5ArmQH0; omega)))
    (cpaM5WrapInlH_queries_le (cpaM5BaseArmC_queries_le S F _ 4
      (m5GenSpkB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQH0; omega)))
    (cpaM5WrapInlH_queries_le (cpaM5BaseArmC_queries_le S F _ 1
      (m5GenOpkB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQH0; omega)))
    (cpaM5SendPreArmHC_queries_le S F true)
    (cpaM5SendPreArmHC_queries_le S F false)
    (cpaM5WrapInlH_queries_le (cpaM5RecvArmHC_queries_le S F true))
    (cpaM5WrapInlH_queries_le (cpaM5RecvArmHC_queries_le S F false))
    (cpaM5WrapInlH_queries_le (by rw [cpaM5RoArmHC_queries_zero]; exact Nat.zero_le _))
    (cpaM5WrapInlH_queries_le (by rw [cpaM5RoRootArmHC_queries_zero]; exact Nat.zero_le _))
    (by simp only [Comp.queries]; exact Nat.zero_le _)
    (cpaM5WrapInlH_queries_le (cpaM5BaseArmC_queries_le S F _ 2
      (m5RegisterB_prim_le false _ _) (by unfold cpaM5ArmQH0; omega)))

theorem cpaM5KindHandlePostHC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (cpaM5KindHandlePostHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1680 := by
  unfold cpaM5KindHandlePostHC
  refine le_trans (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
    (B₁ := 4420 * bits F.K_cap + 1620) hk
    ((cpaM5RoArmHC_cost_le F.K_cap).trans (by omega))
    ((cpaM5RoRootArmHC_cost_le F.K_cap).trans (by omega))) (by omega)

theorem cpaM5KindHandlePostHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostHC S F).cost ≤
      178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  unfold cpaM5KindHandlePostHC
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := cpaM5ArmBH0 S F)
    (cpaM5BaseArmC_cost_le S F _ (m5InitPrin1KeyB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5InitPrin1KeyB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmBH0; omega))
    (cpaM5BaseArmC_cost_le S F _ (m5CorruptB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5CorruptB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmBH0; omega))
    (cpaM5BaseArmC_cost_le S F _ (m5GenSpkB_cost_le false F.K_on _ _)
      (m5GenSpkB_r64_le false F.K_on _ _) (by unfold cpaM5ArmBH0; omega))
    (cpaM5BaseArmC_cost_le S F _ (m5GenOpkB_cost_le false F.K_on _ _)
      (Nat.le_of_eq (m5GenOpkB_r64_eq false F.K_on _ _)) (by unfold cpaM5ArmBH0; omega))
    (cpaM5SendPostArmHC_cost_le S F true)
    (cpaM5SendPostArmHC_cost_le S F false)
    (cpaM5RecvArmHC_cost_le S F true)
    (cpaM5RecvArmHC_cost_le S F false)
    ((cpaM5RoArmHC_cost_le F.K_cap).trans (by unfold cpaM5ArmBH0; omega))
    ((cpaM5RoRootArmHC_cost_le F.K_cap).trans (by unfold cpaM5ArmBH0; omega))
    (by simp only [Comp.cost, Expr.cost, Expr.v1, aNoneAtomicE]; unfold cpaM5ArmBH0; omega)
    (cpaM5BaseArmC_cost_le S F _ (m5RegisterB_cost_le false _ _)
      (Nat.le_of_eq (m5RegisterB_r64_eq false _ _)) (by unfold cpaM5ArmBH0; omega)))
    (by simp only [Expr.cost]; unfold cpaM5ArmBH0; omega)

theorem cpaM5KindHandlePostHC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (cpaM5KindHandlePostHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  let _ := hk; exact (Comp.costAt_le_cost _ _).trans (cpaM5KindHandlePostHC_cost_le S F)

theorem cpaM5KindHandlePostHC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      23 * min F.K_on S.N_dh + 33 := by
  change _ ≤ cpaM5ArmQH0 S F
  unfold cpaM5KindHandlePostHC
  exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cpaM5BaseArmC_queries_le S F _ 1
      (m5InitPrin1KeyB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQH0; omega))
    (cpaM5BaseArmC_queries_le S F _ 0
      (by change Comp.queries primW primWS _ ≤ 0; rw [m5CorruptB_prim_eq]) (by unfold cpaM5ArmQH0; omega))
    (cpaM5BaseArmC_queries_le S F _ 4
      (m5GenSpkB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQH0; omega))
    (cpaM5BaseArmC_queries_le S F _ 1
      (m5GenOpkB_prim_le false F.K_on _ _) (by unfold cpaM5ArmQH0; omega))
    (cpaM5SendPostArmHC_queries_le S F true)
    (cpaM5SendPostArmHC_queries_le S F false)
    (cpaM5RecvArmHC_queries_le S F true)
    (cpaM5RecvArmHC_queries_le S F false)
    (by
      have h := cpaM5RoArmHC_queries_zero F.K_cap (Γ := [(authCodec S).Q])
      change (shadowArmC (sh := shA) (cpaM5RoArmC F.K_cap (Γ := [(authCodec S).Q]))).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
      rw [h]; exact Nat.zero_le _)
    (by
      have h := cpaM5RoRootArmHC_queries_zero F.K_cap (Γ := [(authCodec S).Q])
      change (shadowArmC (sh := shA) (cpaM5RoRootArmC F.K_cap (Γ := [(authCodec S).Q]))).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
      rw [h]; exact Nat.zero_le _)
    (by simp only [Comp.queries]; exact Nat.zero_le _)
    (cpaM5BaseArmC_queries_le S F _ 2
      (m5RegisterB_prim_le false _ _) (by unfold cpaM5ArmQH0; omega))

/-! ## Section 4: Top-Level `aeadCpaM5_1KeyKindProgH` Exported Theorems -/

theorem aeadCpaM5_1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  obtain ⟨hbOn, hbRo, hbSend, hbDh, hbAvl⟩ := ofBudget_cpa_size_bits S b
  have hB1 := cpaM5BaseArmC_size_le (fun mst u => m5InitPrin1KeyB false F.K_on mst u)
    (Γ := [authQueryAtomicTy])
    (m5InitPrin1KeyB_size_le false F.K_on _ _).1 (m5InitPrin1KeyB_size_le false F.K_on _ _).2
  have hB2 := cpaM5BaseArmC_size_le (fun mst u => m5CorruptB false F.K_on mst u)
    (Γ := [authQueryAtomicTy])
    (m5CorruptB_size_le false F.K_on _ _).1 (m5CorruptB_size_le false F.K_on _ _).2
  have hB3 := cpaM5BaseArmC_size_le (fun mst x => m5GenSpkB false F.K_on mst x)
    (Γ := [authQueryAtomicTy])
    (m5GenSpkB_size_le false F.K_on _ _).1 (m5GenSpkB_size_le false F.K_on _ _).2
  have hB4 := cpaM5BaseArmC_size_le (fun mst x => m5GenOpkB false F.K_on mst x)
    (Γ := [authQueryAtomicTy])
    (m5GenOpkB_size_le false F.K_on _ _).1 (m5GenOpkB_size_le false F.K_on _ _).2
  have hB12 := cpaM5BaseArmC_size_le (fun mst sk => m5RegisterB false mst sk)
    (Γ := [authQueryAtomicTy])
    (m5RegisterB_size_le false _ _).1 (m5RegisterB_size_le false _ _).2
  have hRcvT := cpaM5RecvArmHC_size_le S F true (Γ := [authQueryAtomicTy])
  have hRcvF := cpaM5RecvArmHC_size_le S F false (Γ := [authQueryAtomicTy])
  have hRo := cpaM5RoArmHC_size_le F.K_cap (Γ := [authQueryAtomicTy])
  have hRoR := cpaM5RoRootArmHC_size_le F.K_cap (Γ := [authQueryAtomicTy])
  have hqE : (Expr.var (.succ .zero) :
      Expr pqAtomicOps [m5CpaShadowStHTy, (authCodec S).Q] _).size = 1 := rfl
  have hPost : (cpaM5KindHandlePostHC S F).size ≤
      266000 + 440 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
    have hRev : (Comp.ret (.pair aNoneAtomicE .v1) :
        Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStHTy, (authCodec S).Q]
          (.prod (authCodec S).R m5CpaShadowStHTy)).size ≤ 35 := by
      simp only [aNoneAtomicE, Comp.size, Expr.size, Expr.v1]; omega
    unfold cpaM5KindHandlePostHC
    refine le_trans (dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.le_of_eq hqE) hB1) hB2) hB3) hB4)
      (cpaM5SendPostArmHC_size_le S F true)) (cpaM5SendPostArmHC_size_le S F false))
      hRcvT) hRcvF) hRo) hRoR) hRev) hB12) 21) (by omega)
  have hPre : (cpaM5KindHandlePreHC S F).size ≤
      268000 + 440 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
    have hRev : (Comp.ret (.inl (.pair aNoneAtomicE .v1)) :
        Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStHTy, (authCodec S).Q]
          m5CpaPreAtomHTy).size ≤ 36 := by
      simp only [aNoneAtomicE, Comp.size, Expr.size, Expr.v1]; omega
    unfold cpaM5KindHandlePreHC
    refine le_trans (dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.le_of_eq hqE) (cpaM5WrapInlH_size_le hB1))
      (cpaM5WrapInlH_size_le hB2)) (cpaM5WrapInlH_size_le hB3))
      (cpaM5WrapInlH_size_le hB4))
      (cpaM5SendPreArmHC_size_le S F true)) (cpaM5SendPreArmHC_size_le S F false))
      (cpaM5WrapInlH_size_le hRcvT)) (cpaM5WrapInlH_size_le hRcvF))
      (cpaM5WrapInlH_size_le hRo)) (cpaM5WrapInlH_size_le hRoR)) hRev)
      (cpaM5WrapInlH_size_le hB12)) 21) (by omega)
  have hInit := cpaM5KindInitHC_size_le S b
  have hDone := cpaM5KindChDoneHC_size_le
  have hRes := cpaM5KindResumeHC_size_le S
  have hFin := cpaM5KindFinishHC_size_le S F
  have hBud : reductionSizeBudget = 2 ^ 24 := rfl
  change (cpaM5KindInitHC S b).size + (cpaM5KindHandlePreHC S F).size +
      cpaM5KindChDoneHC.size + (cpaM5KindResumeHC S).size +
      (cpaM5KindHandlePostHC S F).size + (cpaM5KindFinishHC S F).size ≤
    reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)
  dsimp only [F] at *
  rw [hBud]
  omega

theorem aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  set F := AuthKindFuels.ofBudget S b
  have hInit := cpaM5KindInitHC_cost_le S b
  have hPre := cpaM5KindHandlePreHC_cost_le S F
  have hPost := cpaM5KindHandlePostHC_cost_le S F
  have hDone := cpaM5KindChDoneHC_cost_le
  have hRes := cpaM5KindResumeHC_cost_le S
  have hFin := cpaM5KindFinishHC_cost_le S F
  have hBits := ofBudget_bits_K_cap_le S b
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hMdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdhQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hMdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 :=
    Nat.pow_le_pow_left hMdh 2
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _)
  change (cpaM5KindInitHC S b).cost +
      b.q_total * max 1 (max (cpaM5KindHandlePreHC S F).cost (cpaM5KindHandlePostHC S F).cost + 32) +
      max cpaM5KindChDoneHC.cost (cpaM5KindResumeHC S).cost +
      (cpaM5KindFinishHC S F).cost ≤
    498016 * (b.q_total + 1) * (b.q_total + 1) +
      2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
      2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 11 * (min b.q_total S.N_dh) ^ 2 +
      2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot
  generalize (cpaM5KindInitHC S b).cost = cInit at hInit ⊢
  generalize (cpaM5KindHandlePreHC S F).cost = cPre at hPre ⊢
  generalize (cpaM5KindHandlePostHC S F).cost = cPost at hPost ⊢
  generalize cpaM5KindChDoneHC.cost = cDone at hDone ⊢
  generalize (cpaM5KindResumeHC S).cost = cRes at hRes ⊢
  generalize (cpaM5KindFinishHC S F).cost = cFin at hFin ⊢
  generalize bits F.K_cap = bCap at hBits hPre hPost
  generalize min F.K_on S.N_dh = kMdh at hMdh hMdhSq hPre hPost hFin
  generalize F.K_on = kOn at hKon hKonSq hPre hPost hFin
  generalize F.K_ro = kRo at hKro hPre hPost
  generalize min b.q_total S.N_dh = mDh at hMdh hMdhQ hMdhSq ⊢
  generalize min b.q_total S.N_sess_tot = mSess
  generalize Nat.log 2 S.N_dh = lDh
  generalize Nat.log 2 S.N_sess_tot = lSess at hInit ⊢
  have hMax1 : max 1 (max cPre cPost + 32) ≤
      205682 + 24457 * b.q_total + 32768 * mDh := by omega
  have hMulH := Nat.mul_le_mul_left b.q_total hMax1
  have hMaxDR : max cDone cRes ≤ 43000 := by omega
  generalize max 1 (max cPre cPost + 32) = mArm at hMulH ⊢
  generalize max cDone cRes = mDR at hMaxDR ⊢
  have hLog : 2 * lSess ≤ 2 ^ 10 * (b.q_total + 1) * (lDh + lSess) := by nlinarith
  have hSessNonneg : 0 ≤ 2 ^ 8 * mDh * mSess := Nat.zero_le _
  nlinarith

theorem aeadCpaM5_1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  set F := AuthKindFuels.ofBudget S b
  have hInit := cpaM5KindInitHC_queries_eq S b
  have hPre := cpaM5KindHandlePreHC_queries_le S F
  have hPost := cpaM5KindHandlePostHC_queries_le S F
  have hDone := cpaM5KindChDoneHC_queries_eq
  have hRes := cpaM5KindResumeHC_queries_le S
  have hFin := cpaM5KindFinishHC_queries_le S F
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  change (cpaM5KindInitHC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight +
      b.q_total * max
        ((cpaM5KindHandlePreHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        ((cpaM5KindHandlePostHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) +
      max (cpaM5KindChDoneHC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        ((cpaM5KindResumeHC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) +
      (cpaM5KindFinishHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
    16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12)
  rw [hInit, hDone]
  have hMaxDR : max 0
      ((cpaM5KindResumeHC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) ≤ 3 := by
    omega
  have hMaxH : max
      ((cpaM5KindHandlePreHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
      ((cpaM5KindHandlePostHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) ≤
      23 * S.N_dh + 33 := by omega
  have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
  nlinarith

theorem aeadCpaM5_1KeyKindProgH_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRed2BlockBounded S b ℓ (aeadCpaM5_1KeyKindProgH S b) :=
  gred2BlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost S b ℓ (aeadCpaM5_1KeyKindProgH S b)
    (aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b)
    (aeadCpaM5_1KeyKindProgH_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (aeadCpaM5_1KeyKindProgH_fix S b)

theorem aeadCpaM5_1KeyKindProgH_costByKind (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine twoStageCostBoundedByKind_fin2_of_armCosts (aeadCpaM5_1KeyKindProgH S b)
    authQueryKind (authKindCounts b)
    (cpaM5KindHandlePreHC_costAt_kind0_le S (AuthKindFuels.ofBudget S b))
    (cpaM5KindHandlePostHC_costAt_kind0_le S (AuthKindFuels.ofBudget S b))
    (cpaM5KindHandlePreHC_costAt_kind1_le S (AuthKindFuels.ofBudget S b))
    (cpaM5KindHandlePostHC_costAt_kind1_le S (AuthKindFuels.ofBudget S b))
    ?_
  dsimp only [aeadCpaM5_1KeyKindProgH]
  set F := AuthKindFuels.ofBudget S b
  have hInit := cpaM5KindInitHC_cost_le S b
  have hDone := cpaM5KindChDoneHC_cost_le
  have hRes := cpaM5KindResumeHC_cost_le S
  have hFin := cpaM5KindFinishHC_cost_le S F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
  have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
      F.M_on * (8500 * bits F.K_cap + 2100) ≤
    2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      924 * F.M_on ^ 2 + 308 * F.M_on := avl_split_budget_le F.M_on F.M_off
  have hQ0 : authKindCounts b 0 = F.M_on := rfl
  have hQ1 : authKindCounts b 1 = F.M_off := rfl
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hQ0, hQ1, hCodec, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
  rw [hMdh, hKon] at hFin ⊢
  have hOn : F.M_on * (178050 + 5400 * F.M_on + 42500 * F.M_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) + 32) ≤
      F.M_on * (178082 + 15957 * F.M_on + 32768 * F.M_dh + 825 * F.M_off +
        (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  have hOff : F.M_off * (4420 * bits F.K_cap + 1680 + 32) ≤
      F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by omega)
  have hMaxDR : max cpaM5KindChDoneHC.cost (cpaM5KindResumeHC S).cost ≤ 43000 := by omega
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
  change (cpaM5KindInitHC S b).cost + _ + _ + max cpaM5KindChDoneHC.cost (cpaM5KindResumeHC S).cost +
      (cpaM5KindFinishHC S F).cost ≤
    498016 * (F.M_on + 1) * (F.M_on + 1) +
      2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      2 ^ 13 * F.M_off * F.M_on +
      2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  have hLog : 2 * Nat.log 2 S.N_sess_tot ≤
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by nlinarith
  have hSessNonneg : 0 ≤ 2 ^ 8 * F.M_dh * F.M_sess := Nat.zero_le _
  nlinarith

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
