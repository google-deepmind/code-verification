/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixG
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixS
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigTotals
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigWire
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost, Query, and Size Assembly for `a1g2KindProg` and `a1s2KindProg`

Proves per-kind and unsplit cost, query, size, and `GRedBlockBounded` bounds for
the shadow-indexed one-key `Auth` reductions `a1g2KindProg` and `a1s2KindProg`.
Combines `init` and `finish` bounds with the 12-arm `dispatchAuthQ` certificates
to close `stepCostBudgetSplit` and `stepCostBudget`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost

open _root_.SignalPqxdh (Setup QueryBudget AuthQuery primQueryBudget)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight B)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetSplit GRedBlockBounded authQueryKind authKindCounts
  authChalIfaceSigQueryWeight authChalIfaceDdhQueryWeight
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (
  Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB bits bits_mono reductionSizeBudget)
open _root_.ReductionDsl.Expr (litBytes)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  aiAuthSigDdh embedTy embedCtx mapExpr mapComp tlAuthSigDdh exprRename_cost exprRename_size
  mapExpr_size mapComp_cost_eleven_mul_le mapComp_size_le tlAuthSigDdh_sizeLe mapComp_queries_le
  tlAuthSigDdh_sigW tlAuthSigDdh_ddhW tlAuthSigDdh_primW
  one_le_pqAuthChalIface_qCost one_le_sigAndDdhOracle_qCost one_le_pqAtomicSamplers_sCost
  gredBlockBounded_atomic_of_totalCost_le exprLitSize compLitSize pqOpLitSize)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (
  pqFixOkE pqIoF_auth_sigAndDdh pqAtomicSamplers_fixHonest)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  v bindV letV caseOptV findMV mapMV foldMV eCaseOpt eCaseSum eFind eMap natEq nat2Eq
  bytesEmpty slice32 zero32 stPrin stSpks stSess seSid sePeerSpk seEkASk peIkAPk
  sbSpkSk sbSpkPk fsBase fsLog fsResp fsPows pa2U pa2V pa2Dh1
  logScan2C findMap2C initDh1Cand2C respCand2C fgAuth1KeyGapDhProg sigAuth1KeyProg
  sigAuth1KeyDslProg fgAuth1KeyGapDhProg_size_le_stepCostBudget
  sigAuth1KeyDslProg_size_le_stepCostBudget
  fgInit2Dsl sampleRole2C sampleSpkPair2C bernoulliRatioC
  a1g2StTy a1sStTy a1g2InitDsl a1sInit2Dsl a1sDummyPa a1sMk emptySimE emptyAuthStE fsMk stMk
  a1g_init_cost_le_v2 a1s_init_queries
  costUB_bytesTakeK costUB_bytesDrop costUB_bytesBeq costUB_litBytes
  costUB_queryPrimC costUB_queryDdh costUB_sampleIndexC costUB_sampleBoolC
  bits_0 bits_32 bits_96)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  aop avlEmptyE dfltB192E dfltPair32E dfltDrKeyE dfltPbytesPair32E)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels liftExpr1 emptyRoAvlE dispatchAuthQ
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_v1_costAt_kind0_le
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  fgAuxMkE emptyFgRoAvlE emptyFgRootRoAvlE emptyFgAuthShadowAuxE fgExtract2K
  a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK
  a1gArm_send a1gArm_recv a1gArm_roQuery a1gArm_roRootQuery
  a1gArm_revealDh a1gArm_registerKey
  a1sArm_initPrin a1sArm_corrupt a1sArm_genSPK a1sArm_genOPK
  a1sArm_send a1sArm_recv a1sArm_roQuery a1sArm_roRootQuery
  a1sArm_revealDh a1sArm_registerKey
  a1g2KindInit a1g2KindFinish a1g2KindProg a1s2KindInit a1s2KindFinish a1s2KindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  ArmBnd authKind1ArmCostBound authKind1RoRootArmCostBound authKind1ArmSizeBound
  liftCs1_cost liftGdh1_queries liftGdh1_size
  mapComp_liftGdhComp_size_le_astM astM_atomicSize_liftBase astM_atomicSize_liftChal
  mapComp_liftGdhComp_queries_eq_astW astW_q_liftBase astW_q_liftChal
  liftGdhComp_atomic_sig_zero a1gRoArmBnds a1sRoArmBnds)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (
  a1g2Kind0ArmCostBound a1s2Kind0ArmCostBound authKind0ArmSizeBound
  a1gOnlineArmBnds a1sOnlineArmBnds)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  litSpec expr_lit_eq_astM comp_lit_le_astM
  ofBudget_K_cap_le ofBudget_bits_K_cap_le bits_le_bits_stepCostBudget)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astExprM astCompM)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.sigAndDdhOracle

private theorem comp_cost_ai_eq {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (x : Comp pqAtomicOps aiAuthSigDdh.toIface Γ τ) :
    Comp.cost (I := pqAuthSigAndDdhIface) x = x.cost := rfl

private theorem comp_size_ai_eq {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (x : Comp pqAtomicOps aiAuthSigDdh.toIface Γ τ) :
    Comp.size (I := pqAuthSigAndDdhIface) x = x.size := rfl

private theorem comp_queries_ai_eq {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (x : Comp pqAtomicOps aiAuthSigDdh.toIface Γ τ) (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    Comp.queries (I := pqAuthSigAndDdhIface) wq samplerZeroQueryWeight x =
      x.queries wq (fun _ => 0) := rfl

private theorem bits_le_log2_add_one {n D : ℕ} (h : n ≤ D) :
    bits n ≤ Nat.log 2 D + 1 := by
  unfold bits
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

private theorem one_le_bits (n : ℕ) : 1 ≤ bits n := by
  unfold bits
  omega

theorem emptyFgAuthShadowAuxE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (emptyFgAuthShadowAuxE (Γ := Γ)).cost ≤ 900 := by
  simp only [emptyFgAuthShadowAuxE, fgAuxMkE, emptyFgRoAvlE, emptyFgRootRoAvlE, emptyRoAvlE,
    avlEmptyE, dfltB192E, dfltPair32E, dfltDrKeyE, dfltPbytesPair32E, aop,
    Expr.cost, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.cost, bits]
  decide

theorem emptyFgAuthShadowAuxE_size_le {Γ : List (Ty pqAtomicSig)} :
    (emptyFgAuthShadowAuxE (Γ := Γ)).size ≤ 120 := by
  simp only [emptyFgAuthShadowAuxE, fgAuxMkE, emptyFgRoAvlE, emptyFgRootRoAvlE, emptyRoAvlE,
    avlEmptyE, dfltB192E, dfltPair32E, dfltDrKeyE, dfltPbytesPair32E, aop,
    Expr.size, pqAtomicOps, bits]
  decide

private theorem a1sInit2Dsl_cost_le_log (S : Setup) (K : ℕ) :
    (a1sInit2Dsl S K).cost ≤ 300 + 4 * Nat.log 2 S.N_dh := by
  have hb1 : bits S.N_id ≤ Nat.log 2 S.N_dh + 1 :=
    bits_le_log2_add_one (by
      unfold Setup.N_dh
      omega)
  have hb3 : bits (min K (min S.N_spk_tot S.N_recv)) ≤ Nat.log 2 S.N_dh + 1 := by
    apply bits_le_log2_add_one
    have h1 : min K (min S.N_spk_tot S.N_recv) ≤ S.N_spk_tot :=
      le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    unfold Setup.N_dh
    omega
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  simp only [a1sInit2Dsl, a1sDummyPa, a1sMk, emptySimE, emptyAuthStE, fsMk, stMk,
    bindV, letV, Comp.costUB_letC, costUB_sampleIndexC, costUB_sampleBoolC,
    v, Comp.costUB, Expr.costUB, bits_0]
  omega

private theorem bind_ret_queries_zero {Δ : List (Ty pqSig)} {a : Ty pqSig}
    {b_ty : Ty pqAtomicSig} (c : Comp pqxdhOps pqSigAndDdhIface Δ a)
    (e : Expr pqAtomicOps (embedTy a :: embedCtx Δ) b_ty)
    (w : pqAuthSigAndDdhIface.Tag → ℕ) (wLeg : pqSigAndDdhIface.Tag → ℕ)
    (hw : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqSigAndDdhIface.Tag)
      (arg : Expr pqAtomicOps Γ (embedTy (pqSigAndDdhIface.dom g))),
      (tlAuthSigDdh.mapQuery g arg).queries w (fun _ => 0) ≤ wLeg g)
    (hZ : c.queries wLeg _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0) :
    (Comp.bind (I := pqAuthSigAndDdhIface) (mapComp tlAuthSigDdh c) (.ret e)).queries
      w samplerZeroQueryWeight = 0 := by
  have h0 := mapComp_queries_le tlAuthSigDdh wLeg
    _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight w hw c
  rw [hZ] at h0
  exact ((Nat.add_zero _).trans (comp_queries_ai_eq (mapComp tlAuthSigDdh c) w)).trans
    (Nat.eq_zero_of_le_zero h0)

theorem a1g2KindInit_cost_le (S : Setup) (b : QueryBudget) :
    (a1g2KindInit S b).cost ≤ 1800 + 25 * Nat.log 2 S.N_dh := by
  have hLeg : (a1g2InitDsl S b.q_total).cost ≤ 280 + 10 * Nat.log 2 S.N_dh :=
    a1g_init_cost_le_v2 S b.q_total
  have hMap := mapComp_cost_eleven_mul_le tlAuthSigDdh (a1g2InitDsl S b.q_total)
  have hAux := emptyFgAuthShadowAuxE_cost_le
    (Γ := [.prod .unit (embedTy a1g2StTy), embedTy (.prod (B 32) (B 32))])
  simp only [a1g2KindInit, Expr.v0, Comp.cost, Expr.cost, comp_cost_ai_eq]
  omega

theorem a1s2KindInit_cost_le (S : Setup) (b : QueryBudget) :
    (a1s2KindInit S b).cost ≤ 1800 + 25 * Nat.log 2 S.N_dh := by
  have hLeg := a1sInit2Dsl_cost_le_log S b.q_total
  have hMap := mapComp_cost_eleven_mul_le tlAuthSigDdh (a1sInit2Dsl S b.q_total)
  have hAux := emptyFgAuthShadowAuxE_cost_le
    (Γ := [.prod .unit (embedTy a1sStTy), embedTy (B 32)])
  simp only [a1s2KindInit, Expr.v0, Comp.cost, Expr.cost, comp_cost_ai_eq]
  omega

private theorem a1g2InitDsl_queries_zero (S : Setup) (K : ℕ) (w : pqSigAndDdhIface.Tag → ℕ) :
    (a1g2InitDsl S K).queries w _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := by
  unfold a1g2InitDsl fgInit2Dsl sampleRole2C sampleSpkPair2C bernoulliRatioC
  by_cases h0 : S.N_id = 0
  all_goals
    split_ifs
    all_goals
      simp [liftGdhComp, bindV, Comp.iteC, Comp.sampleIndexC, Comp.sampleBoolC,
        _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight, Comp.queries]

theorem a1g2KindInit_sig_eq (S : Setup) (b : QueryBudget) :
    (a1g2KindInit S b).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  bind_ret_queries_zero _ _ _ chalIfaceSigQueryWeight tlAuthSigDdh_sigW
    (a1g2InitDsl_queries_zero S b.q_total _)

theorem a1g2KindInit_ddh_eq (S : Setup) (b : QueryBudget) :
    (a1g2KindInit S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
  bind_ret_queries_zero _ _ _ chalIfaceDdhQueryWeight tlAuthSigDdh_ddhW
    (a1g2InitDsl_queries_zero S b.q_total _)

theorem a1g2KindInit_prim_eq (S : Setup) (b : QueryBudget) :
    (a1g2KindInit S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  bind_ret_queries_zero _ _ _ chalIfacePrimQueryWeight tlAuthSigDdh_primW
    (a1g2InitDsl_queries_zero S b.q_total _)

theorem a1s2KindInit_sig_eq (S : Setup) (b : QueryBudget) :
    (a1s2KindInit S b).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  bind_ret_queries_zero _ _ _ chalIfaceSigQueryWeight tlAuthSigDdh_sigW
    (a1s_init_queries S b.q_total _)

theorem a1s2KindInit_ddh_eq (S : Setup) (b : QueryBudget) :
    (a1s2KindInit S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
  bind_ret_queries_zero _ _ _ chalIfaceDdhQueryWeight tlAuthSigDdh_ddhW
    (a1s_init_queries S b.q_total _)

theorem a1s2KindInit_prim_eq (S : Setup) (b : QueryBudget) :
    (a1s2KindInit S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  bind_ret_queries_zero _ _ _ chalIfacePrimQueryWeight tlAuthSigDdh_primW
    (a1s_init_queries S b.q_total _)

private theorem astM_lit_liftGdhComp {Δ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ t) :
    astCompM (litSpec pqSigAndDdhIface) (liftGdhComp c) = astCompM (litSpec pqGapDhIface) c := by
  have he : ∀ {Δ' u} (e : Expr pqxdhOps Δ' u),
      astExprM (litSpec pqSigAndDdhIface) e = astExprM (litSpec pqGapDhIface) e := fun e =>
    (expr_lit_eq_astM pqSigAndDdhIface e).symm.trans (expr_lit_eq_astM pqGapDhIface e)
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompM, *]
      rfl
    · cases u
      simp only [liftGdhComp, astCompM, *]
      rfl
  | _ =>
    simp only [liftGdhComp, astCompM, *]
    rfl

theorem a1g2KindInit_size_le (S : Setup) (b : QueryBudget) :
    (a1g2KindInit S b).size ≤ 216000 + 2090 * bits (stepCostBudget S b) := by
  have hMap := mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe (a1g2InitDsl S b.q_total)
  have hP := fgAuth1KeyGapDhProg_size_le_stepCostBudget S b
  have hInit : (a1g2InitDsl S b.q_total).size ≤ (fgAuth1KeyGapDhProg S b.q_total).size := by
    dsimp only [CostedReduction.size, fgAuth1KeyGapDhProg]
    omega
  have hLit : compLitSize (a1g2InitDsl S b.q_total) ≤ 250 := by
    refine (comp_lit_le_astM (a1g2InitDsl S b.q_total)).trans ?_
    have _hL := @astM_lit_liftGdhComp
    unfold a1g2InitDsl fgInit2Dsl sampleRole2C sampleSpkPair2C bernoulliRatioC
    by_cases h0 : S.N_id = 0
    all_goals
      split_ifs
      all_goals auto_ast
  have hAux := emptyFgAuthShadowAuxE_size_le
    (Γ := [.prod .unit (embedTy a1g2StTy), embedTy (.prod (B 32) (B 32))])
  simp only [a1g2KindInit, Expr.v0, Comp.size, Expr.size, comp_size_ai_eq]
  omega

theorem a1s2KindInit_size_le (S : Setup) (b : QueryBudget) :
    (a1s2KindInit S b).size ≤ 215000 + 1950 * bits (stepCostBudget S b) := by
  have hMap := mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe (a1sInit2Dsl S b.q_total)
  have hP := sigAuth1KeyDslProg_size_le_stepCostBudget S b
  have hInit : (a1sInit2Dsl S b.q_total).size ≤ (sigAuth1KeyDslProg S b).size := by
    dsimp only [CostedReduction.size, sigAuth1KeyDslProg, sigAuth1KeyProg]
    omega
  have hLit : compLitSize (a1sInit2Dsl S b.q_total) ≤ 200 := by
    refine (comp_lit_le_astM (a1sInit2Dsl S b.q_total)).trans ?_
    auto_ast
  have hAux := emptyFgAuthShadowAuxE_size_le
    (Γ := [.prod .unit (embedTy a1sStTy), embedTy (B 32)])
  simp only [a1s2KindInit, Expr.v0, Comp.size, Expr.size, comp_size_ai_eq]
  omega

theorem fgExtract2K_cost_le (S : Setup) (F : AuthKindFuels) :
    (liftGdhComp (fgExtract2K S F)).cost ≤
      1100 + 1100 * F.M_off + 1000 * F.M_dh + 1000 * F.M_sess +
        200 * (F.K_on * F.M_dh) + 200 * (F.K_on * F.M_sess) +
        200 * (F.M_dh * min F.K_on S.N_dh) +
        50 * (min F.K_on S.N_dh * F.M_sess) := by
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  rw [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_costUB]
  simp only [fgExtract2K, findMap2C, logScan2C, respCand2C, initDh1Cand2C, bindV, letV,
    caseOptV, findMV, mapMV, foldMV, eCaseOpt, eCaseSum, eFind, eMap, natEq, nat2Eq,
    bytesEmpty, slice32, zero32, stPrin, stSpks, stSess, seSid, sePeerSpk, seEkASk, peIkAPk,
    sbSpkSk, sbSpkPk, fsBase, fsLog, fsResp, fsPows, pa2U, pa2V, pa2Dh1, Comp.letC,
    costUB_bytesTakeK, costUB_bytesDrop, costUB_bytesBeq, costUB_litBytes,
    costUB_queryPrimC, costUB_queryDdh, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v,
    Comp.costUB, Expr.costUB, PNat.val_ofNat, List.length_nil, List.length_replicate,
    bits_32, bits_96]
  generalize min F.K_on S.N_dh = md
  ring_nf
  omega

theorem a1g2KindFinish_cost_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    (a1g2KindFinish S b).cost ≤
      2400 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess +
        420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
        420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess) := by
  intro F
  have hLeg := fgExtract2K_cost_le S F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  rw [hMdh, hKon] at hLeg
  have hMap := mapComp_cost_eleven_mul_le tlAuthSigDdh (liftGdhComp (fgExtract2K S F))
  have hLift : (a1g2KindFinish S b).cost =
      2 + (Expr.fst (.fst (.v0 : Expr pqAtomicOps [AuthGapDhK.a1g2ShadowStTy, .bool] _))).cost +
        (mapComp tlAuthSigDdh (liftGdhComp (fgExtract2K S F))).cost :=
    liftCs1_cost (liftGdhComp (fgExtract2K S F)) (.fst (.fst .v0))
  rw [hLift]
  dsimp only [Expr.v0, Expr.cost]
  rw [(sq F.M_dh).symm] at hLeg
  omega

theorem a1s2KindFinish_cost_le : a1s2KindFinish.cost ≤ 4000 := by
  simp only [a1s2KindFinish, liftExpr1, eCaseOpt, litBytes, v, Var.vz, mapExpr,
    _root_.Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr, exprRename_cost,
    Comp.cost, Expr.cost, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.cost,
    PNat.val_ofNat, List.length_nil]
  decide

theorem a1g2KindFinish_sig_eq (S : Setup) (b : QueryBudget) :
    (a1g2KindFinish S b).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  (liftGdh1_queries (fgExtract2K S (AuthKindFuels.ofBudget S b))
    (.fst (.fst (.v0 : Expr pqAtomicOps [AuthGapDhK.a1g2ShadowStTy, .bool] _))) _).trans
    (liftGdhComp_atomic_sig_zero _)

theorem a1g2KindFinish_ddh_le (S : Setup) (b : QueryBudget) :
    (a1g2KindFinish S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      b.q_total + S.N_dh + S.N_sess_tot := by
  let F := AuthKindFuels.ofBudget S b
  have hLift := liftGdh1_queries (fgExtract2K S F)
    (.fst (.fst (.v0 : Expr pqAtomicOps [AuthGapDhK.a1g2ShadowStTy, .bool] _)))
    authChalIfaceDdhQueryWeight
  have hQ : (mapComp tlAuthSigDdh (liftGdhComp (fgExtract2K S F))).queries
      authChalIfaceDdhQueryWeight (fun _ => 0) ≤ F.M_off + F.M_dh + F.M_sess := by
    refine (mapComp_liftGdhComp_queries_eq_astW authChalIfaceDdhQueryWeight
      (fgExtract2K S F)).trans_le ?_
    have _h1 := @astW_q_liftBase
    have _h2 := @astW_q_liftChal
    auto_ast
  have hOff : F.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDh : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSess : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  exact hLift.le.trans (hQ.trans (by omega))

theorem a1g2KindFinish_prim_le (S : Setup) (b : QueryBudget) :
    (a1g2KindFinish S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      4 * S.N_dh + 2 * S.N_sess_tot := by
  let F := AuthKindFuels.ofBudget S b
  have hLift := liftGdh1_queries (fgExtract2K S F)
    (.fst (.fst (.v0 : Expr pqAtomicOps [AuthGapDhK.a1g2ShadowStTy, .bool] _)))
    authChalIfacePrimQueryWeight
  have hQ : (mapComp tlAuthSigDdh (liftGdhComp (fgExtract2K S F))).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤ 4 * F.M_dh + 2 * F.M_sess := by
    refine (mapComp_liftGdhComp_queries_eq_astW authChalIfacePrimQueryWeight
      (fgExtract2K S F)).trans_le ?_
    have _h1 := @astW_q_liftBase
    have _h2 := @astW_q_liftChal
    auto_ast
  have hDh : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSess : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  exact hLift.le.trans (hQ.trans (by omega))

theorem a1s2KindFinish_sig_eq :
    a1s2KindFinish.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := rfl
theorem a1s2KindFinish_ddh_eq :
    a1s2KindFinish.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := rfl
theorem a1s2KindFinish_prim_eq :
    a1s2KindFinish.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := rfl

theorem a1s2KindFinish_size_le : a1s2KindFinish.size ≤ 3500 := by
  dsimp only [a1s2KindFinish, liftExpr1, Expr.v0, Comp.size, Expr.size]
  rw [exprRename_size, mapExpr_size]
  simp only [eCaseOpt, litBytes, v, Var.vz, exprLitSize, pqOpLitSize, Expr.size,
    pqxdhOps, _root_.ReductionDsl.Ops.sum,
    _root_.SignalPqxdh.LegacyCosted.pqBytesOps, _root_.SignalPqxdh.LegacyCosted.pqU32Ops,
    Sum.elim, List.length_nil]
  decide

theorem a1g2KindFinish_size_le (S : Setup) (b : QueryBudget) :
    (a1g2KindFinish S b).size ≤ 14000 + 240 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hSz : (mapComp tlAuthSigDdh (liftGdhComp (fgExtract2K S F))).size ≤
      13000 + 4 * bits F.M_off + 4 * bits F.M_dh + 4 * bits F.M_sess +
        8 * bits F.K_on + 4 * bits (min F.K_on S.N_dh) := by
    refine (mapComp_liftGdhComp_size_le_astM _).trans ?_
    have _h1 := @astM_atomicSize_liftBase
    have _h2 := @astM_atomicSize_liftChal
    have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
    auto_ast
  have hLift : (a1g2KindFinish S b).size =
      2 + (Expr.fst (.fst (.v0 : Expr pqAtomicOps [AuthGapDhK.a1g2ShadowStTy, .bool] _))).size +
        (mapComp tlAuthSigDdh (liftGdhComp (fgExtract2K S F))).size :=
    liftGdh1_size (fgExtract2K S F) (.fst (.fst .v0))
  have hB : bits (3 * b.q_total + 1) ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by omega)
  have hKon : bits F.K_on ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (AuthKindFuels.K_on_le_q_total S b) (by omega))
  have hMoff : bits F.M_off ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (Nat.min_le_right _ _) (by omega))
  have hMdh : bits F.M_dh ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (by omega)))
  have hMsess : bits F.M_sess ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (by omega)))
  have hMinDh : bits (min F.K_on S.N_dh) ≤ bits F.K_on := bits_mono (Nat.min_le_left _ _)
  rw [hLift]
  dsimp only [Expr.v0, Expr.size]
  omega

/-- Split-budget polynomial inequality for `a1g2KindProg` and `a1s2KindProg`. -/
theorem auth_kind_split_budget_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    (1800 + 25 * Nat.log 2 S.N_dh) +
      F.M_on * (1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 + 58) +
      F.M_off * (4500 * bits F.K_cap + 1375 * F.K_on + 6000 + 58) +
      (4000 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess +
        420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
        420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess)) ≤
      stepCostBudgetSplit S b (b.q_ro + b.q_roRoot) := by
  intro F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hKcap : F.K_cap = F.M_off + 2 * F.M_on + 1 := rfl
  have hBitsPos : 1 ≤ bits (F.M_off + 2 * F.M_on + 1) := one_le_bits _
  rw [hMdh, hKon, hKcap]
  have hOnMul := Nat.mul_le_mul_left F.M_on (show 1800 * F.K_ro + 40000 * F.M_on + 30000 * F.M_dh + 200000 + 58 ≤
      1800 * (F.M_off + F.M_on) + 40000 * F.M_on + 30000 * F.M_dh + 200058 by omega)
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _ _)
  change (1800 + 25 * Nat.log 2 S.N_dh) +
      F.M_on * (1800 * F.K_ro + 40000 * F.M_on + 30000 * F.M_dh + 200000 + 58) +
      F.M_off * (4500 * bits (F.M_off + 2 * F.M_on + 1) + 1375 * F.M_on + 6000 + 58) +
      (4000 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess + 420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
        420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess)) ≤
    2 ^ 16 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits (F.M_off + 2 * F.M_on + 1) + 4) +
      2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  generalize bits (F.M_off + 2 * F.M_on + 1) = bk at hBitsPos ⊢
  generalize Nat.log 2 S.N_dh = ld
  generalize Nat.log 2 S.N_sess_tot = ls
  have hM2 : 2 * F.M_on ≤ F.M_on ^ 2 + 1 := by
    zify
    nlinarith [sq_nonneg ((F.M_on : ℤ) - 1)]
  nlinarith [Nat.zero_le (F.M_on * ld), Nat.zero_le (F.M_off * ld),
    Nat.zero_le (F.M_on * ls), Nat.zero_le (F.M_off * ls), Nat.zero_le (F.M_on * bk),
    Nat.zero_le (F.M_off * bk), Nat.zero_le (F.M_off * F.M_on), Nat.zero_le (F.M_on * F.M_dh),
    Nat.zero_le (F.M_on * F.M_sess), Nat.zero_le (F.M_dh * F.M_sess), Nat.zero_le (F.M_dh ^ 2)]

/-- Unsplit `stepCostBudget` polynomial inequality for `a1g2KindProg` and `a1s2KindProg`. -/
theorem auth_kind_totalCost_budget_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    (1800 + 25 * Nat.log 2 S.N_dh) +
      b.q_total * (42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209058) +
      (4000 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess +
        420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
        420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess)) ≤
      stepCostBudget S b := by
  intro F
  have hOn : F.M_on ≤ b.q_total := Nat.min_le_right _ _
  have hOff : F.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDh : F.M_dh ≤ min b.q_total S.N_dh := by
    change min F.M_on S.N_dh ≤ min b.q_total S.N_dh
    omega
  have hSess : F.M_sess ≤ min b.q_total S.N_sess_tot := by
    change min F.M_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot
    omega
  have hFinLe :
      4000 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess +
        420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
        420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess) ≤
      4000 + 2400 * b.q_total + 2100 * min b.q_total S.N_dh + 2100 * min b.q_total S.N_sess_tot +
        420 * (b.q_total * min b.q_total S.N_dh) +
        420 * (b.q_total * min b.q_total S.N_sess_tot) +
        420 * (min b.q_total S.N_dh) ^ 2 +
        105 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot) := by
    have h1 := Nat.mul_le_mul hOn hDh
    have h2 := Nat.mul_le_mul hOn hSess
    have h3 : F.M_dh ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 := by
      simpa only [sq] using Nat.mul_le_mul hDh hDh
    have h4 := Nat.mul_le_mul hDh hSess
    omega
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _)
  generalize min b.q_total S.N_dh = md at hFinLe ⊢
  generalize min b.q_total S.N_sess_tot = ms at hFinLe ⊢
  generalize Nat.log 2 S.N_dh = ld
  generalize Nat.log 2 S.N_sess_tot = ls
  generalize b.q_total = q at hFinLe ⊢
  nlinarith [Nat.zero_le (q * ld), Nat.zero_le (q * ls),
    Nat.zero_le (md ^ 2), Nat.zero_le (md * ms)]

private theorem costBoundedByKind_of_parts (S : Setup) (b : QueryBudget)
    {inpTy auxTy advOutTy outTy : Ty pqAtomicSig}
    (P : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (_root_.SignalPqxdh.authSpec S)
      (authCodec S) inpTy auxTy advOutTy outTy)
    (h0 : ∀ s (q : AuthQuery S), authQueryKind q = 0 →
      P.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        let F := AuthKindFuels.ofBudget S b
        1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026)
    (h1 : ∀ s (q : AuthQuery S), authQueryKind q = 1 →
      P.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        let F := AuthKindFuels.ofBudget S b
        4500 * bits F.K_cap + 1375 * F.K_on + 6026)
    (hI : P.init.cost ≤ 1800 + 25 * Nat.log 2 S.N_dh)
    (hF : P.finish.cost ≤
      let F := AuthKindFuels.ofBudget S b
      4000 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess +
        420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
        420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess)) :
    P.CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine costBoundedByKind_fin2_of_armCosts P authQueryKind (authKindCounts b) h0 h1 ?_
  have hB := auth_kind_split_budget_le S b
  change P.init.cost +
      (AuthKindFuels.ofBudget S b).M_on * max 1 ((1800 * (AuthKindFuels.ofBudget S b).K_ro +
        40000 * (AuthKindFuels.ofBudget S b).K_on +
        30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026) + 32) +
      (AuthKindFuels.ofBudget S b).M_off * max 1 ((4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
        1375 * (AuthKindFuels.ofBudget S b).K_on + 6026) + 32) + P.finish.cost ≤
    stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)
  dsimp only at hF hB
  generalize AuthKindFuels.ofBudget S b = F at hF hB ⊢
  rw [Nat.max_eq_right (Nat.le_add_left 1 _), Nat.max_eq_right (Nat.le_add_left 1 _)]
  nlinarith

theorem a1g2KindProg_costBoundedByKind_of_arms (S : Setup) (b : QueryBudget)
    (h0 : ∀ s (q : AuthQuery S), authQueryKind q = 0 →
      (a1g2KindProg S b).handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        let F := AuthKindFuels.ofBudget S b
        1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026)
    (h1 : ∀ s (q : AuthQuery S), authQueryKind q = 1 →
      (a1g2KindProg S b).handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        let F := AuthKindFuels.ofBudget S b
        4500 * bits F.K_cap + 1375 * F.K_on + 6026) :
    (a1g2KindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  costBoundedByKind_of_parts S b (a1g2KindProg S b) h0 h1 (a1g2KindInit_cost_le S b) (by
    have hF := a1g2KindFinish_cost_le S b
    dsimp only [a1g2KindProg] at hF ⊢
    omega)

theorem a1s2KindProg_costBoundedByKind_of_arms (S : Setup) (b : QueryBudget)
    (h0 : ∀ s (q : AuthQuery S), authQueryKind q = 0 →
      (a1s2KindProg S b).handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        let F := AuthKindFuels.ofBudget S b
        1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026)
    (h1 : ∀ s (q : AuthQuery S), authQueryKind q = 1 →
      (a1s2KindProg S b).handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        let F := AuthKindFuels.ofBudget S b
        4500 * bits F.K_cap + 1375 * F.K_on + 6026) :
    (a1s2KindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  costBoundedByKind_of_parts S b (a1s2KindProg S b) h0 h1 (a1s2KindInit_cost_le S b) (by
    have hF := a1s2KindFinish_cost_le
    dsimp only [a1s2KindProg]
    omega)

/-- Generic `totalCost ≤ stepCostBudget` assembly from init, handle, and finish bounds
(reused by `AuthGapDhKHCost`). -/
theorem totalCost_le_stepCostBudget_of_parts (S : Setup) (b : QueryBudget)
    {cInit cHandle cFin : ℕ}
    (hI : cInit ≤ 1800 + 25 * Nat.log 2 S.N_dh)
    (hH : cHandle ≤ 42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026)
    (hF : cFin ≤
      let F := AuthKindFuels.ofBudget S b
      4000 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess +
        420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
        420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess)) :
    cInit + b.q_total * max 1 (cHandle + 32) + cFin ≤ stepCostBudget S b := by
  have hB := auth_kind_totalCost_budget_le S b
  have hMax : max 1 (cHandle + 32) ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209058 := by
    rw [Nat.max_eq_right (Nat.le_add_left 1 _)]
    omega
  have hMul := Nat.mul_le_mul_left b.q_total hMax
  dsimp only at hF hB
  omega

theorem a1g2KindProg_totalCost_le_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1g2KindProg S b).handle.cost ≤ 42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026) :
    (a1g2KindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  totalCost_le_stepCostBudget_of_parts S b (a1g2KindInit_cost_le S b) hH (by
    have hF := a1g2KindFinish_cost_le S b
    dsimp only [a1g2KindProg] at hF ⊢
    omega)

theorem a1s2KindProg_totalCost_le_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1s2KindProg S b).handle.cost ≤ 42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026) :
    (a1s2KindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  totalCost_le_stepCostBudget_of_parts S b (a1s2KindInit_cost_le S b) hH (by
    have hF := a1s2KindFinish_cost_le
    dsimp only [a1s2KindProg]
    omega)

theorem handle_cost_le_unsplit_of_bounds (S : Setup) (b : QueryBudget) {c : ℕ}
    (hc : c ≤ max
      (let F := AuthKindFuels.ofBudget S b
       1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000)
      (let F := AuthKindFuels.ofBudget S b
       4500 * bits F.K_cap + 1375 * F.K_on + 6000) + 26) :
    c ≤ 42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 := by
  let F := AuthKindFuels.ofBudget S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hMdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hBits : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  change c ≤ max (1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000)
      (4500 * bits F.K_cap + 1375 * F.K_on + 6000) + 26 at hc
  omega

/-- Generic total signature-query bound assembly from init/handle/finish bounds
(reused by `AuthGapDhKRecvCost`). -/
theorem totalSig_of_parts {q cI cH cF : ℕ}
    (hI : cI = 0) (hH : cH ≤ 2) (hF : cF = 0) :
    cI + q * cH + cF ≤ 2 * q := by
  have hMul := Nat.mul_le_mul_left q hH
  omega

/-- Generic total DDH-query bound assembly from init/handle/finish bounds
(reused by `AuthGapDhKRecvCost`). -/
theorem totalDdh_of_parts {q cI cH cF Nd Ns : ℕ}
    (hI : cI = 0) (hH : cH ≤ 5 * q) (hF : cF ≤ q + Nd + Ns) :
    cI + q * cH + cF ≤ 5 * q ^ 2 + q + Nd + Ns := by
  have hMul := Nat.mul_le_mul_left q hH
  nlinarith

/-- Generic total primitive-query bound assembly from init/handle/finish bounds
(reused by `AuthGapDhKRecvCost`). -/
theorem totalPrim_of_parts (S : Setup) (b : QueryBudget) {cI cH cF : ℕ}
    (hI : cI = 0) (hH : cH ≤ 176 + 32 * S.N_dh + 16 * S.N_sess_tot)
    (hF : cF ≤ 4 * S.N_dh + 2 * S.N_sess_tot + 2) :
    cI + b.q_total * cH + cF ≤ primQueryBudget S b := by
  have hMul := Nat.mul_le_mul_left b.q_total hH
  unfold primQueryBudget
  nlinarith

theorem a1g2KindProg_totalSigQueries_le_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1g2KindProg S b).handle.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2) :
    (a1g2KindProg S b).totalQueries authChalIfaceSigQueryWeight samplerZeroQueryWeight b.q_total ≤
      2 * b.q_total :=
  totalSig_of_parts (a1g2KindInit_sig_eq S b) hH (a1g2KindFinish_sig_eq S b)

theorem a1g2KindProg_totalDdhQueries_le_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1g2KindProg S b).handle.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * b.q_total) :
    (a1g2KindProg S b).totalQueries authChalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
      5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  totalDdh_of_parts (a1g2KindInit_ddh_eq S b) hH (a1g2KindFinish_ddh_le S b)

theorem a1g2KindProg_totalPrimQueries_le_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1g2KindProg S b).handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh) :
    (a1g2KindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  totalPrim_of_parts S b (a1g2KindInit_prim_eq S b) (hH.trans (by omega))
    ((a1g2KindFinish_prim_le S b).trans (by omega))

theorem a1s2KindProg_totalSigQueries_le_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1s2KindProg S b).handle.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2) :
    (a1s2KindProg S b).totalQueries authChalIfaceSigQueryWeight samplerZeroQueryWeight b.q_total ≤
      2 * b.q_total :=
  totalSig_of_parts (a1s2KindInit_sig_eq S b) hH a1s2KindFinish_sig_eq

theorem a1s2KindProg_totalDdhQueries_le_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1s2KindProg S b).handle.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * b.q_total) :
    (a1s2KindProg S b).totalQueries authChalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
      5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  totalDdh_of_parts (a1s2KindInit_ddh_eq S b) hH
    (a1s2KindFinish_ddh_eq.le.trans (Nat.zero_le _))

theorem a1s2KindProg_totalPrimQueries_le_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1s2KindProg S b).handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh) :
    (a1s2KindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  totalPrim_of_parts S b (a1s2KindInit_prim_eq S b) (hH.trans (by omega))
    (a1s2KindFinish_prim_eq.le.trans (Nat.zero_le _))

theorem a1g2KindProg_size_le_budget_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1g2KindProg S b).handle.size ≤ 16000000 + 1700 * bits (stepCostBudget S b)) :
    (a1g2KindProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hI := a1g2KindInit_size_le S b
  have hF := a1g2KindFinish_size_le S b
  unfold reductionSizeBudget
  dsimp only [CostedReduction.size, a1g2KindProg] at hH ⊢
  omega

theorem a1s2KindProg_size_le_budget_of_handle (S : Setup) (b : QueryBudget)
    (hH : (a1s2KindProg S b).handle.size ≤ 16000000 + 1800 * bits (stepCostBudget S b)) :
    (a1s2KindProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hI := a1s2KindInit_size_le S b
  have hF := a1s2KindFinish_size_le
  unfold reductionSizeBudget
  dsimp only [CostedReduction.size, a1s2KindProg] at hH ⊢
  omega

theorem handle_ddh_le_five_q_total (S : Setup) (b : QueryBudget) {q : ℕ}
    (hq : q ≤ 4 * (AuthKindFuels.ofBudget S b).K_on + (AuthKindFuels.ofBudget S b).K_ro) :
    q ≤ 5 * b.q_total := by
  have h1 := AuthKindFuels.K_on_le_q_total S b
  have h2 := AuthKindFuels.K_ro_le_q_total S b
  omega

/-- Generic `GRedBlockBounded` assembly for atomic `pqAuthSigAndDdhIface` reductions
(reused by `AuthGapDhKRecvCost`). -/
theorem blockBounded_of_parts (S : Setup) (b : QueryBudget) (ℓ : ℕ)
    {inpTy outTy : Ty pqAtomicSig}
    (P : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (_root_.SignalPqxdh.authSpec S)
      (authCodec S) inpTy .unit .bool outTy)
    (hCost : P.totalCost b.q_total ≤ stepCostBudget S b)
    (hSize : P.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b))
    (hFix : P.allOpsE pqFixOkE = true) :
    GRedBlockBounded S b ℓ P :=
  gredBlockBounded_atomic_of_totalCost_le
    ((rfl : pqAuthSigAndDdhIface.smp = _root_.ReductionDsl.pqAtomicSamplers) ▸
      pqAtomicSamplers_sizeHonest)
    (one_le_pqAuthChalIface_qCost one_le_sigAndDdhOracle_qCost)
    one_le_pqAtomicSamplers_sCost S b ℓ P hCost hSize
    (pqIoF_auth_sigAndDdh S)
    (pqAtomicSamplers_fixHonest S b) hFix

theorem a1g2KindProg_blockBounded_of_cost_size (S : Setup) (b : QueryBudget) (ℓ : ℕ)
    (hCost : (a1g2KindProg S b).totalCost b.q_total ≤ stepCostBudget S b)
    (hSize : (a1g2KindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)) :
    GRedBlockBounded S b ℓ (a1g2KindProg S b) :=
  blockBounded_of_parts S b ℓ (a1g2KindProg S b) hCost hSize
    (AuthGapDhKFixG.a1g2KindProg_fix S b)

theorem a1s2KindProg_blockBounded_of_cost_size (S : Setup) (b : QueryBudget) (ℓ : ℕ)
    (hCost : (a1s2KindProg S b).totalCost b.q_total ≤ stepCostBudget S b)
    (hSize : (a1s2KindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)) :
    GRedBlockBounded S b ℓ (a1s2KindProg S b) :=
  blockBounded_of_parts S b ℓ (a1s2KindProg S b) hCost hSize
    (AuthGapDhKFixS.a1s2KindProg_fix S b)

structure SingleArmCert {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out) (B Qsig Qddh Qprim Sz : ℕ) : Prop where
  cost_le : arm.cost ≤ B
  sig_le  : arm.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ Qsig
  ddh_le  : arm.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ Qddh
  prim_le : arm.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Qprim
  size_le : arm.size ≤ Sz

abbrev Kind0LightArmCert (S : Setup) (b : QueryBudget) {Γ : List (Ty pqAtomicSig)}
    {out : Ty pqAtomicSig} (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out) : Prop :=
  let F := AuthKindFuels.ofBudget S b
  SingleArmCert arm (1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000)
    2 (5 * F.K_ro) (176 + 32 * S.N_dh)
    (15000 + 42 * bits F.K_on)

abbrev Kind0ArmCert (S : Setup) (b : QueryBudget) {Γ : List (Ty pqAtomicSig)}
    {out : Ty pqAtomicSig} (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out) : Prop :=
  let F := AuthKindFuels.ofBudget S b
  SingleArmCert arm (1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000)
    2 (5 * F.K_ro) (176 + 32 * S.N_dh)
    (60000 + 105 * bits F.K_on + 25 * bits F.K_ro + 75 * bits (min F.K_on S.N_dh))

abbrev Kind1ArmCert (S : Setup) (b : QueryBudget) {Γ : List (Ty pqAtomicSig)}
    {out : Ty pqAtomicSig} (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out) : Prop :=
  let F := AuthKindFuels.ofBudget S b
  SingleArmCert arm (4500 * bits F.K_cap + 1375 * F.K_on + 6000)
    2 (4 * F.K_on + F.K_ro) (176 + 32 * S.N_dh)
    (10000 + 10 * bits F.K_cap + 10 * bits F.K_on)

structure DispatchArmCert (S : Setup) (b : QueryBudget) {sTy out : Ty pqAtomicSig}
    (armInitPrin  : Comp pqAtomicOps pqAuthSigAndDdhIface [.nat, sTy, authQueryAtomicTy] out)
    (armCorrupt   : Comp pqAtomicOps pqAuthSigAndDdhIface [.nat, sTy, authQueryAtomicTy] out)
    (armGenSpk    : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat .nat, sTy, authQueryAtomicTy] out)
    (armGenOpk    : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat (.prod .nat .nat), sTy, authQueryAtomicTy] out)
    (armSendOpk   : Comp pqAtomicOps pqAuthSigAndDdhIface [authSendQAtomicTy, sTy, authQueryAtomicTy] out)
    (armSendNoOpk : Comp pqAtomicOps pqAuthSigAndDdhIface [authSendQAtomicTy, sTy, authQueryAtomicTy] out)
    (armRecvOpk   : Comp pqAtomicOps pqAuthSigAndDdhIface [authRecvQAtomicTy, sTy, authQueryAtomicTy] out)
    (armRecvNoOpk : Comp pqAtomicOps pqAuthSigAndDdhIface [authRecvQAtomicTy, sTy, authQueryAtomicTy] out)
    (armRo        : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 192, sTy, authQueryAtomicTy] out)
    (armRoRoot    : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32), sTy, authQueryAtomicTy] out)
    (armRevealDh  : Comp pqAtomicOps pqAuthSigAndDdhIface [.unit, sTy, authQueryAtomicTy] out)
    (armRegister  : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 32, sTy, authQueryAtomicTy] out) : Prop where
  initPrin  : Kind0LightArmCert S b armInitPrin
  corrupt   : Kind0LightArmCert S b armCorrupt
  genSpk    : Kind0LightArmCert S b armGenSpk
  genOpk    : Kind0LightArmCert S b armGenOpk
  sendOpk   : Kind0ArmCert S b armSendOpk
  sendNoOpk : Kind0ArmCert S b armSendNoOpk
  recvOpk   : Kind0ArmCert S b armRecvOpk
  recvNoOpk : Kind0ArmCert S b armRecvNoOpk
  ro        : Kind1ArmCert S b armRo
  roRoot    : Kind1ArmCert S b armRoRoot
  revealDh  : Kind0LightArmCert S b armRevealDh
  register  : Kind0LightArmCert S b armRegister

section DispatchRollup

variable {S : Setup} {b : QueryBudget} {sTy out : Ty pqAtomicSig}
  {armInitPrin  : Comp pqAtomicOps pqAuthSigAndDdhIface [.nat, sTy, authQueryAtomicTy] out}
  {armCorrupt   : Comp pqAtomicOps pqAuthSigAndDdhIface [.nat, sTy, authQueryAtomicTy] out}
  {armGenSpk    : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat .nat, sTy, authQueryAtomicTy] out}
  {armGenOpk    : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat (.prod .nat .nat), sTy, authQueryAtomicTy] out}
  {armSendOpk   : Comp pqAtomicOps pqAuthSigAndDdhIface [authSendQAtomicTy, sTy, authQueryAtomicTy] out}
  {armSendNoOpk : Comp pqAtomicOps pqAuthSigAndDdhIface [authSendQAtomicTy, sTy, authQueryAtomicTy] out}
  {armRecvOpk   : Comp pqAtomicOps pqAuthSigAndDdhIface [authRecvQAtomicTy, sTy, authQueryAtomicTy] out}
  {armRecvNoOpk : Comp pqAtomicOps pqAuthSigAndDdhIface [authRecvQAtomicTy, sTy, authQueryAtomicTy] out}
  {armRo        : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 192, sTy, authQueryAtomicTy] out}
  {armRoRoot    : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32), sTy, authQueryAtomicTy] out}
  {armRevealDh  : Comp pqAtomicOps pqAuthSigAndDdhIface [.unit, sTy, authQueryAtomicTy] out}
  {armRegister  : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 32, sTy, authQueryAtomicTy] out}

theorem DispatchArmCert.costAt_kind0_le
    (C : DispatchArmCert S b armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister)
    (s : sTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister).costAt
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      let F := AuthKindFuels.ofBudget S b
      1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026 := by
  refine (dispatchAuthQ_v1_costAt_kind0_le _ _ _ _ _ _ _ _ _ _ _ _
    s q .nil hk C.initPrin.cost_le C.corrupt.cost_le C.genSpk.cost_le C.genOpk.cost_le
    C.sendOpk.cost_le C.sendNoOpk.cost_le C.recvOpk.cost_le C.recvNoOpk.cost_le
    C.revealDh.cost_le C.register.cost_le).trans ?_
  dsimp only
  omega

theorem DispatchArmCert.costAt_kind1_le
    (C : DispatchArmCert S b armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister)
    (s : sTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister).costAt
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      let F := AuthKindFuels.ofBudget S b
      4500 * bits F.K_cap + 1375 * F.K_on + 6026 := by
  refine (dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _
    s q .nil hk C.ro.cost_le C.roRoot.cost_le).trans ?_
  dsimp only
  omega

/-- Unsplit handle-cost assembly from the 12 per-arm cost bounds (reused by `AuthGapDhKHCost`). -/
theorem dispatchAuthQ_cost_le_unsplit_of
    {B₀ B₁ : ℕ}
    (hB₀ : B₀ ≤
      let F := AuthKindFuels.ofBudget S b
      1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000)
    (hB₁ : B₁ ≤
      let F := AuthKindFuels.ofBudget S b
      4500 * bits F.K_cap + 1375 * F.K_on + 6000)
    (h1 : armInitPrin.cost ≤ B₀) (h2 : armCorrupt.cost ≤ B₀)
    (h3 : armGenSpk.cost ≤ B₀) (h4 : armGenOpk.cost ≤ B₀)
    (h5 : armSendOpk.cost ≤ B₀) (h6 : armSendNoOpk.cost ≤ B₀)
    (h7 : armRecvOpk.cost ≤ B₀) (h8 : armRecvNoOpk.cost ≤ B₀)
    (h9 : armRo.cost ≤ B₁) (h10 : armRoRoot.cost ≤ B₁)
    (h11 : armRevealDh.cost ≤ B₀) (h12 : armRegister.cost ≤ B₀) :
    (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister).cost ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 := by
  refine handle_cost_le_unsplit_of_bounds S b ?_
  have h := dispatchAuthQ_cost_le (qE := .v1) _ _ _ _ _ _ _ _ _ _ _ _ (B := max B₀ B₁)
    (h1.trans (Nat.le_max_left _ _)) (h2.trans (Nat.le_max_left _ _))
    (h3.trans (Nat.le_max_left _ _)) (h4.trans (Nat.le_max_left _ _))
    (h5.trans (Nat.le_max_left _ _)) (h6.trans (Nat.le_max_left _ _))
    (h7.trans (Nat.le_max_left _ _)) (h8.trans (Nat.le_max_left _ _))
    (h9.trans (Nat.le_max_right _ _)) (h10.trans (Nat.le_max_right _ _))
    (h11.trans (Nat.le_max_left _ _)) (h12.trans (Nat.le_max_left _ _))
  dsimp only [Expr.v1, Expr.cost] at h
  exact h.trans ((Nat.add_assoc (max B₀ B₁) 1 21).le.trans
    (Nat.add_le_add (max_le_max hB₀ hB₁) (show 1 + 21 ≤ 26 by decide)))

theorem DispatchArmCert.cost_le_unsplit
    (C : DispatchArmCert S b armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) :
    (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister).cost ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 :=
  dispatchAuthQ_cost_le_unsplit_of le_rfl le_rfl C.initPrin.cost_le C.corrupt.cost_le
    C.genSpk.cost_le C.genOpk.cost_le C.sendOpk.cost_le C.sendNoOpk.cost_le
    C.recvOpk.cost_le C.recvNoOpk.cost_le C.ro.cost_le C.roRoot.cost_le
    C.revealDh.cost_le C.register.cost_le

theorem DispatchArmCert.sig_le
    (C : DispatchArmCert S b armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) :
    (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister).queries
        authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 :=
  dispatchAuthQ_queries_le (qE := .v1) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    C.initPrin.sig_le C.corrupt.sig_le C.genSpk.sig_le C.genOpk.sig_le
    C.sendOpk.sig_le C.sendNoOpk.sig_le C.recvOpk.sig_le C.recvNoOpk.sig_le
    C.ro.sig_le C.roRoot.sig_le C.revealDh.sig_le C.register.sig_le

private theorem ddh_le_five_q_of_kro (S : Setup) (b : QueryBudget) {q : ℕ}
    (hq : q ≤ 5 * (AuthKindFuels.ofBudget S b).K_ro) : q ≤ 5 * b.q_total := by
  have h := AuthKindFuels.K_ro_le_q_total S b
  omega

theorem DispatchArmCert.ddh_le
    (C : DispatchArmCert S b armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) :
    (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister).queries
        authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * b.q_total :=
  dispatchAuthQ_queries_le (qE := .v1) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (ddh_le_five_q_of_kro S b C.initPrin.ddh_le) (ddh_le_five_q_of_kro S b C.corrupt.ddh_le)
    (ddh_le_five_q_of_kro S b C.genSpk.ddh_le) (ddh_le_five_q_of_kro S b C.genOpk.ddh_le)
    (ddh_le_five_q_of_kro S b C.sendOpk.ddh_le) (ddh_le_five_q_of_kro S b C.sendNoOpk.ddh_le)
    (ddh_le_five_q_of_kro S b C.recvOpk.ddh_le) (ddh_le_five_q_of_kro S b C.recvNoOpk.ddh_le)
    (handle_ddh_le_five_q_total S b C.ro.ddh_le) (handle_ddh_le_five_q_total S b C.roRoot.ddh_le)
    (ddh_le_five_q_of_kro S b C.revealDh.ddh_le) (ddh_le_five_q_of_kro S b C.register.ddh_le)

theorem DispatchArmCert.prim_le
    (C : DispatchArmCert S b armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) :
    (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister).queries
        authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * S.N_dh :=
  dispatchAuthQ_queries_le (qE := .v1) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    C.initPrin.prim_le C.corrupt.prim_le C.genSpk.prim_le C.genOpk.prim_le
    C.sendOpk.prim_le C.sendNoOpk.prim_le C.recvOpk.prim_le C.recvNoOpk.prim_le
    C.ro.prim_le C.roRoot.prim_le C.revealDh.prim_le C.register.prim_le

private theorem handle_size_le_of_sum_v2 (S : Setup) (b : QueryBudget) {sz : ℕ}
    (hsz : sz ≤ let F := AuthKindFuels.ofBudget S b
      15000000 + 1100 * bits F.K_on + 250 * bits F.K_ro +
        50 * bits F.K_cap + 300 * bits (min F.K_on S.N_dh)) :
    sz ≤ 16000000 + 1700 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hBudget : bits (3 * b.q_total + 1) ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by omega)
  have hKon : bits F.K_on ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (AuthKindFuels.K_on_le_q_total S b) (by omega))
  have hKro : bits F.K_ro ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (AuthKindFuels.K_ro_le_q_total S b) (by omega))
  have hKcap : bits F.K_cap ≤ bits (3 * b.q_total + 1) := bits_mono (ofBudget_K_cap_le S b)
  have hMdh : bits (min F.K_on S.N_dh) ≤ bits F.K_on := bits_mono (Nat.min_le_left _ _)
  change sz ≤ 15000000 + 1100 * bits F.K_on + 250 * bits F.K_ro +
    50 * bits F.K_cap + 300 * bits (min F.K_on S.N_dh) at hsz
  omega

theorem DispatchArmCert.size_le_budget
    (C : DispatchArmCert S b armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) :
    (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister).size ≤
      16000000 + 1700 * bits (stepCostBudget S b) := by
  refine handle_size_le_of_sum_v2 S b ?_
  have h := dispatchAuthQ_size_le (qE := .v1) armInitPrin armCorrupt armGenSpk armGenOpk
    armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister
  have h1 := C.initPrin.size_le
  have h2 := C.corrupt.size_le
  have h3 := C.genSpk.size_le
  have h4 := C.genOpk.size_le
  have h5 := C.sendOpk.size_le
  have h6 := C.sendNoOpk.size_le
  have h7 := C.recvOpk.size_le
  have h8 := C.recvNoOpk.size_le
  have h9 := C.ro.size_le
  have h10 := C.roRoot.size_le
  have h11 := C.revealDh.size_le
  have h12 := C.register.size_le
  dsimp only [Expr.v1, Expr.size] at h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  omega

end DispatchRollup

private theorem mkKind0LightCert_of_bnd (S : Setup) (b : QueryBudget)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out} {cB k : ℕ}
    (h : ArmBnd arm cB (5 * (AuthKindFuels.ofBudget S b).K_ro) 2 4
      (k * bits (AuthKindFuels.ofBudget S b).K_on + 15000))
    (hcLe : cB ≤ 1800 * (AuthKindFuels.ofBudget S b).K_ro +
      40000 * (AuthKindFuels.ofBudget S b).K_on +
      30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200000)
    (hk : k ≤ 42) :
    Kind0LightArmCert S b arm := by
  refine ⟨h.1.trans hcLe, h.2.2.1, h.2.1, h.2.2.2.1.trans (by omega), h.2.2.2.2.trans ?_⟩
  have hm := Nat.mul_le_mul_right (bits (AuthKindFuels.ofBudget S b).K_on) hk
  omega

private theorem mkKind0Cert_of_bnd (S : Setup) (b : QueryBudget)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out} {cB pB : ℕ}
    (h : ArmBnd arm cB (5 * (AuthKindFuels.ofBudget S b).K_ro) 2 pB
      (authKind0ArmSizeBound S (AuthKindFuels.ofBudget S b)))
    (hcLe : cB ≤
      let F := AuthKindFuels.ofBudget S b
      1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000)
    (hpLe : pB ≤ 176 + 32 * S.N_dh) :
    Kind0ArmCert S b arm := by
  refine ⟨h.1.trans hcLe, h.2.2.1, h.2.1, h.2.2.2.1.trans hpLe, h.2.2.2.2.trans ?_⟩
  dsimp only [authKind0ArmSizeBound]
  omega

private theorem mkKind1Cert_of_bnd (S : Setup) (b : QueryBudget)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out} {cB dB pB : ℕ}
    (h : ArmBnd arm cB dB 0 pB (authKind1ArmSizeBound (AuthKindFuels.ofBudget S b)))
    (hcLe : cB ≤ 4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
      1375 * (AuthKindFuels.ofBudget S b).K_on + 6000)
    (hdLe : dB ≤ 4 * (AuthKindFuels.ofBudget S b).K_on + (AuthKindFuels.ofBudget S b).K_ro)
    (hpLe : pB ≤ 176 + 32 * S.N_dh) :
    Kind1ArmCert S b arm := by
  refine ⟨h.1.trans hcLe, h.2.2.1.trans (by omega), h.2.1.trans hdLe, h.2.2.2.1.trans hpLe,
    h.2.2.2.2.trans ?_⟩
  dsimp only [authKind1ArmSizeBound]
  omega

private theorem dispatchArmCert_of_bnds (S : Setup) (b : QueryBudget) {sTy out : Ty pqAtomicSig}
    {a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface [.nat, sTy, authQueryAtomicTy] out}
    {a3 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat .nat, sTy, authQueryAtomicTy] out}
    {a4 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat (.prod .nat .nat), sTy, authQueryAtomicTy] out}
    {a5 a6 : Comp pqAtomicOps pqAuthSigAndDdhIface [authSendQAtomicTy, sTy, authQueryAtomicTy] out}
    {a7 a8 : Comp pqAtomicOps pqAuthSigAndDdhIface [authRecvQAtomicTy, sTy, authQueryAtomicTy] out}
    {a9 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 192, sTy, authQueryAtomicTy] out}
    {a10 : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32), sTy, authQueryAtomicTy] out}
    {a11 : Comp pqAtomicOps pqAuthSigAndDdhIface [.unit, sTy, authQueryAtomicTy] out}
    {a12 : Comp pqAtomicOps pqAuthSigAndDdhIface [PB 32, sTy, authQueryAtomicTy] out}
    {c1 c2 c3 c4 cS c11 c12 pS : ℕ}
    (hOn : let F := AuthKindFuels.ofBudget S b
      ArmBnd a1 c1 (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
      ArmBnd a2 c2 (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
      ArmBnd a3 c3 (5 * F.K_ro) 2 4 (42 * bits F.K_on + 15000) ∧
      ArmBnd a4 c4 (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
      ArmBnd a5 cS (5 * F.K_ro) 2 pS (authKind0ArmSizeBound S F) ∧
      ArmBnd a6 cS (5 * F.K_ro) 2 pS (authKind0ArmSizeBound S F) ∧
      ArmBnd a7 cS (5 * F.K_ro) 2 pS (authKind0ArmSizeBound S F) ∧
      ArmBnd a8 cS (5 * F.K_ro) 2 pS (authKind0ArmSizeBound S F) ∧
      ArmBnd a11 c11 (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
      ArmBnd a12 c12 (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000))
    (hRo : let F := AuthKindFuels.ofBudget S b
      ArmBnd a9 (authKind1ArmCostBound F) (4 * F.K_on) 0 4 (authKind1ArmSizeBound F) ∧
      ArmBnd a10 (authKind1RoRootArmCostBound F) F.K_on 0 1 (authKind1ArmSizeBound F))
    (hLe : let F := AuthKindFuels.ofBudget S b
      let B0 := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000
      c1 ≤ B0 ∧ c2 ≤ B0 ∧ c3 ≤ B0 ∧ c4 ≤ B0 ∧ cS ≤ B0 ∧ c11 ≤ B0 ∧ c12 ≤ B0 ∧
        pS ≤ 176 + 32 * S.N_dh) :
    DispatchArmCert S b a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 := by
  rcases hOn with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h11, h12⟩
  rcases hRo with ⟨h9, h10⟩
  rcases hLe with ⟨hc1, hc2, hc3, hc4, hcS, hc11, hc12, hpS⟩
  exact
    ⟨mkKind0LightCert_of_bnd S b h1 hc1 (by decide),
     mkKind0LightCert_of_bnd S b h2 hc2 (by decide),
     mkKind0LightCert_of_bnd S b h3 hc3 (by decide),
     mkKind0LightCert_of_bnd S b h4 hc4 (by decide),
     mkKind0Cert_of_bnd S b h5 hcS hpS, mkKind0Cert_of_bnd S b h6 hcS hpS,
     mkKind0Cert_of_bnd S b h7 hcS hpS, mkKind0Cert_of_bnd S b h8 hcS hpS,
     mkKind1Cert_of_bnd S b h9 (by
       dsimp only [authKind1ArmCostBound]
       omega) (by omega) (by omega),
     mkKind1Cert_of_bnd S b h10 (by
       dsimp only [authKind1RoRootArmCostBound]
       omega) (by omega) (by omega),
     mkKind0LightCert_of_bnd S b h11 hc11 (by decide),
     mkKind0LightCert_of_bnd S b h12 hc12 (by decide)⟩

private theorem a1gArmCert (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    DispatchArmCert S b (a1gArm_initPrin F) (a1gArm_corrupt F) (a1gArm_genSPK F)
      (a1gArm_genOPK F) (a1gArm_send S F true) (a1gArm_send S F false)
      (a1gArm_recv S F true) (a1gArm_recv S F false)
      (a1gArm_roQuery F) (a1gArm_roRootQuery F) (a1gArm_revealDh F) (a1gArm_registerKey F) :=
  dispatchArmCert_of_bnds S b (a1gOnlineArmBnds S _) (a1gRoArmBnds _) (by
    have := Nat.min_le_right (AuthKindFuels.ofBudget S b).K_on S.N_dh
    dsimp only [a1g2Kind0ArmCostBound]
    omega)

private theorem a1sArmCert (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    DispatchArmCert S b (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPK F)
      (a1sArm_genOPK F) (a1sArm_send S F true) (a1sArm_send S F false)
      (a1sArm_recv S F true) (a1sArm_recv S F false)
      (a1sArm_roQuery F) (a1sArm_roRootQuery F) (a1sArm_revealDh F) (a1sArm_registerKey F) :=
  dispatchArmCert_of_bnds S b (a1sOnlineArmBnds S _) (a1sRoArmBnds _) (by
    have := Nat.min_le_right (AuthKindFuels.ofBudget S b).K_on S.N_dh
    dsimp only [a1s2Kind0ArmCostBound]
    omega)

/-- Per-kind cost bound for `a1g2KindProg` under `stepCostBudgetSplit`. -/
theorem a1g2KindProg_costBoundedByKind (S : Setup) (b : QueryBudget) :
    (a1g2KindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  a1g2KindProg_costBoundedByKind_of_arms S b (a1gArmCert S b).costAt_kind0_le (a1gArmCert S b).costAt_kind1_le

theorem a1g2KindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1g2KindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  a1g2KindProg_totalCost_le_of_handle S b (a1gArmCert S b).cost_le_unsplit

theorem a1g2KindProg_totalSigQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2KindProg S b).totalQueries authChalIfaceSigQueryWeight samplerZeroQueryWeight b.q_total ≤
      2 * b.q_total :=
  a1g2KindProg_totalSigQueries_le_of_handle S b (a1gArmCert S b).sig_le

theorem a1g2KindProg_totalDdhQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2KindProg S b).totalQueries authChalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
      5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  a1g2KindProg_totalDdhQueries_le_of_handle S b (a1gArmCert S b).ddh_le

theorem a1g2KindProg_totalPrimQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2KindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  a1g2KindProg_totalPrimQueries_le_of_handle S b (a1gArmCert S b).prim_le

theorem a1g2KindProg_size_le_budget (S : Setup) (b : QueryBudget) :
    (a1g2KindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  a1g2KindProg_size_le_budget_of_handle S b (a1gArmCert S b).size_le_budget

theorem a1g2KindProg_blockBounded (S : Setup) (b : QueryBudget) (ℓ : ℕ) :
    GRedBlockBounded S b ℓ (a1g2KindProg S b) :=
  a1g2KindProg_blockBounded_of_cost_size S b ℓ
    (a1g2KindProg_totalCost_le_stepCostBudget S b)
    (a1g2KindProg_size_le_budget S b)

/-- Per-kind cost bound for `a1s2KindProg` under `stepCostBudgetSplit`. -/
theorem a1s2KindProg_costBoundedByKind (S : Setup) (b : QueryBudget) :
    (a1s2KindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  a1s2KindProg_costBoundedByKind_of_arms S b (a1sArmCert S b).costAt_kind0_le (a1sArmCert S b).costAt_kind1_le

theorem a1s2KindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1s2KindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  a1s2KindProg_totalCost_le_of_handle S b (a1sArmCert S b).cost_le_unsplit

theorem a1s2KindProg_totalSigQueries_le (S : Setup) (b : QueryBudget) :
    (a1s2KindProg S b).totalQueries authChalIfaceSigQueryWeight samplerZeroQueryWeight b.q_total ≤
      2 * b.q_total :=
  a1s2KindProg_totalSigQueries_le_of_handle S b (a1sArmCert S b).sig_le

theorem a1s2KindProg_totalDdhQueries_le (S : Setup) (b : QueryBudget) :
    (a1s2KindProg S b).totalQueries authChalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
      5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  a1s2KindProg_totalDdhQueries_le_of_handle S b (a1sArmCert S b).ddh_le

theorem a1s2KindProg_totalPrimQueries_le (S : Setup) (b : QueryBudget) :
    (a1s2KindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  a1s2KindProg_totalPrimQueries_le_of_handle S b (a1sArmCert S b).prim_le

theorem a1s2KindProg_size_le_budget (S : Setup) (b : QueryBudget) :
    (a1s2KindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  a1s2KindProg_size_le_budget_of_handle S b ((a1sArmCert S b).size_le_budget.trans (by omega))

theorem a1s2KindProg_blockBounded (S : Setup) (b : QueryBudget) (ℓ : ℕ) :
    GRedBlockBounded S b ℓ (a1s2KindProg S b) :=
  a1s2KindProg_blockBounded_of_cost_size S b ℓ
    (a1s2KindProg_totalCost_le_stepCostBudget S b)
    (a1s2KindProg_size_le_budget S b)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
