/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
-- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Syntactic Cost, Query, Size, and Per-Kind Bounds for `a1g2RecvKindProg`

Proves all six `Auth1KeyCostedReductionBounds` obligations (`totalCost`, `q_sig`, `q_ddh`,
`q_prim`, `GRedBlockBounded`, and `CostBoundedByKind`) for `a1g2RecvKindProg`, using the
exact `AstCostSpec` atomic-lift bridges from `AuthGapDhKCostRo`. Also exports shared
lift/wrapper/total-cost helpers reused by `AuthGapDhKRecvHCost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost

open _root_.SignalPqxdh (Setup QueryBudget primQueryBudget)
open _root_.SignalPqxdh.LegacyCosted (
  B pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface
  chalIfaceDdhQueryWeight chalIfaceSigQueryWeight chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetSplit GRedBlockBounded authQueryKind authKindCounts
  authChalIfaceSigQueryWeight authChalIfaceDdhQueryWeight
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (
  Ty Var Expr Comp bits bits_mono reductionSizeBudget pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy mapComp tlAuthSigDdh compRename_cost compRename_queries compRename_size
  mapComp_queries_le tlAuthSigDdh_primW tlAuthSigDdh_sigW tlAuthSigDdh_ddhW)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v bindV caseOptV foldMV fgSimTy a1gParams2Ty respRecTy pa2U pa2V findMap2C
  respCand2C sampleRole2C sampleSpkPair2C fgInit2Dsl a1g2InitDsl)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp (queryDdh)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authRespAtomicTy aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_v1_costAt_kind0_le
  dispatchAuthQ_queries_le dispatchAuthQ_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  a1g2ShadowStTy auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE
  auxRawAvlE fgAuxMkE auxSessSliceE auxPutSessSliceE liftGdh1 a1gHaltGuard2E
  a1gHaltGuard2E_cost_le a1gHaltGuard2E_size_le a1gArm_roRootQuery a1g2KindInit)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  ArmBnd authKind1ArmCostBound authKind1ArmSizeBound GdhLegBnd liftGdh_bounds_of
  astW_atomicLift_liftBase_gen astW_atomicLift_liftChal_gen mapComp_liftGdhComp_cost_le_astW
  astM_atomicSize_liftBase astM_atomicSize_liftChal mapComp_liftGdhComp_size_le_astM
  astW_q_liftBase astW_q_liftChal mapComp_liftGdhComp_queries_eq_astW
  liftGdhComp_atomic_sig_zero liftGdh1_cost liftGdh1_queries liftGdh1_size
  a1gRoArmBnds)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (
  a1gOnlineArmBnds)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost (
  a1g2KindInit_cost_le a1g2KindInit_size_le auth_kind_split_budget_le
  dispatchAuthQ_cost_le_unsplit_of totalSig_of_parts totalDdh_of_parts
  totalPrim_of_parts blockBounded_of_parts)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (
  a1g2RecvShadowStTy a1gRecvLiftA1gArm
  sampleRoleRecv2C fgInitRecv2Dsl a1g2RecvInitDsl
  fgM5RecvSendShadowLegC fgM5RecvShadowB fgExtractM5RecvK
  a1gRecvArm_send a1gRecvArm_recv
  a1g2RecvKindInit a1g2RecvKindHandle a1g2RecvKindFinish a1g2RecvKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix (
  a1g2RecvKindProg_fix)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  gdhAtomicSpec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  ofBudget_K_cap_le bits_le_bits_stepCostBudget)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astExprW astCompW)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## §1. Shared `a1gRecvLiftA1gArm` & Fuel Helpers (Reused by `AuthGapDhKRecvHCost`) -/

/-- Step-cost bound for `a1gRecvLiftA1gArm` (reused by `AuthGapDhKRecvHCost`). -/
theorem a1gRecvLiftA1gArm_cost_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) :
    (a1gRecvLiftA1gArm arm).cost ≤ arm.cost + 15 := by
  simp only [a1gRecvLiftA1gArm, Comp.cost, Expr.cost, Expr.v0, Expr.v1, compRename_cost]
  omega

/-- Syntax-tree size bound for `a1gRecvLiftA1gArm`. -/
private theorem a1gRecvLiftA1gArm_size_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) :
    (a1gRecvLiftA1gArm arm).size ≤ arm.size + 15 := by
  simp only [a1gRecvLiftA1gArm, Comp.size, Expr.size, Expr.v0, Expr.v1, compRename_size]
  omega

/-- Exact query-count preservation for `a1gRecvLiftA1gArm` (reused by `AuthGapDhKRecvHCost`). -/
theorem a1gRecvLiftA1gArm_queries {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1gRecvLiftA1gArm arm).queries wq samplerZeroQueryWeight =
      arm.queries wq samplerZeroQueryWeight := by
  simp only [a1gRecvLiftA1gArm, Comp.queries, compRename_queries, Nat.zero_add, Nat.add_zero]

/-- Monotonicity `min F.K_on S.N_send_tot ≤ F.M_sess` (reused by `AuthGapDhKRecvHCost`). -/
theorem min_K_on_N_send_tot_le_M_sess (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    min F.K_on S.N_send_tot ≤ F.M_sess := by
  intro F
  change min F.K_on S.N_send_tot ≤ min F.M_on S.N_sess_tot
  have hK : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hS : S.N_send_tot ≤ S.N_sess_tot := by
    unfold Setup.N_sess_tot
    omega
  omega

/-- Shared cost, query, and size wrapper for the `a1gRecvArm_{send,recv,sendH,recvH}` arms
(reused by `AuthGapDhKRecvHCost`). -/
theorem a1gRecvArm_wrap_bounds (K_on : ℕ) {qTy out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface
      [.prod fgSimTy (.prod AuthGapDhK.sessAuxLegTy (.prod AuthGapDhKRecv.m5RecvExtraTy qTy))]
      out)
    (retE : Expr pqAtomicOps
      [embedTy out, embedTy qTy, a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy))
    {Bc Bd Bp Bs retS Bc' Bd' Bp' Bs' : ℕ}
    (hLeg : GdhLegBnd c Bc Bd Bp Bs)
    (hRetC : retE.cost ≤ 90) (hRetS : retE.size ≤ retS)
    (hBc : Bc + 60 * K_on + 200 ≤ Bc') (hBd : Bd ≤ Bd')
    (hBp : Bp ≤ Bp') (hBs : Bs + 4 * bits K_on + retS + 210 ≤ Bs') :
    let arm : Comp pqAtomicOps pqAuthSigAndDdhIface
        [embedTy qTy, a1g2RecvShadowStTy, authQueryAtomicTy]
        (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
      .ite (a1gHaltGuard2E K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
        (.ret (.pair aNoneAtomicE .v1))
        (.bind
          (liftGdh1 c
            (.pair (.snd (.fst (.fst (.fst .v1))))
              (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))))
          (.ret retE))
    arm.cost ≤ Bc' ∧
    arm.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ Bd' ∧
    arm.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    arm.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Bp' ∧
    arm.size ≤ Bs' := by
  intro arm
  rcases hLeg with ⟨hC, hQd, hQs, hQp, hS⟩
  let Γ0 : List (Ty pqAtomicSig) := [embedTy qTy, a1g2RecvShadowStTy, authQueryAtomicTy]
  have hHaltC := a1gHaltGuard2E_cost_le K_on (Γ := Γ0)
    (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1))))
  have hHaltS := a1gHaltGuard2E_size_le K_on (Γ := Γ0)
    (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1))))
  let argE : Expr pqAtomicOps Γ0 _ :=
    .pair (.snd (.fst (.fst (.fst .v1))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))
  have hLiftC := liftGdh1_cost c argE
  have hLiftS := liftGdh1_size c argE
  have hLiftQd := liftGdh1_queries c argE authChalIfaceDdhQueryWeight
  have hLiftQs := liftGdh1_queries c argE authChalIfaceSigQueryWeight
  have hLiftQp := liftGdh1_queries c argE authChalIfacePrimQueryWeight
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [arm, Comp.cost]
    rw [hLiftC]
    simp only [argE, aNoneAtomicE, auxSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      Expr.cost, Expr.v0, Expr.v1] at hHaltC ⊢
    omega
  · dsimp only [arm, Comp.queries]
    rw [hLiftQd, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]
    exact hQd.trans hBd
  · dsimp only [arm, Comp.queries]
    rw [hLiftQs, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]
    exact hQs
  · dsimp only [arm, Comp.queries]
    rw [hLiftQp, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]
    exact hQp.trans hBp
  · dsimp only [arm, Comp.size]
    rw [hLiftS]
    simp only [argE, aNoneAtomicE, auxSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      Expr.size, Expr.v0, Expr.v1] at hHaltS ⊢
    omega

/-! ## §2. Init Bounds -/

private theorem mapComp_sampleIndex_cost {Δ : List (Ty pqSig)} (N : ℕ) :
    (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := Δ) N))).cost =
      (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := []) N))).cost := rfl

private theorem mapComp_sampleIndex_size {Δ : List (Ty pqSig)} (N : ℕ) :
    (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := Δ) N))).size =
      (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := []) N))).size := rfl

private theorem sampleRoleRecv2C_map_cost_le (S : Setup) {Δ : List (Ty pqSig)} :
    (mapComp tlAuthSigDdh (liftGdhComp (sampleRoleRecv2C S (Δ := Δ)))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (sampleRole2C S (Δ := Δ)))).cost := by
  unfold sampleRoleRecv2C sampleRole2C
  by_cases hId : S.N_id = 0
  · simp [hId, liftGdhComp, mapComp, AtomicLift.mapExpr, Comp.cost, Expr.cost, Expr.litNat]
  · simp only [hId, ↓reduceIte, bindV, Comp.iteC, liftGdhComp, mapComp,
      AtomicLift.mapExpr, Comp.cost, Expr.cost, v, mapComp_sampleIndex_cost]
    omega

private theorem sampleRoleRecv2C_map_size_le (S : Setup) {Δ : List (Ty pqSig)} :
    (mapComp tlAuthSigDdh (liftGdhComp (sampleRoleRecv2C S (Δ := Δ)))).size ≤
      (mapComp tlAuthSigDdh (liftGdhComp (sampleRole2C S (Δ := Δ)))).size := by
  unfold sampleRoleRecv2C sampleRole2C
  by_cases hId : S.N_id = 0
  · simp [hId, liftGdhComp, mapComp, AtomicLift.mapExpr, Comp.size, Expr.size, Expr.litNat]
  · simp only [hId, ↓reduceIte, bindV, Comp.iteC, liftGdhComp, mapComp,
      AtomicLift.mapExpr, Comp.size, Expr.size, v, mapComp_sampleIndex_size]
    omega

theorem a1g2RecvKindInit_cost_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindInit S b).cost ≤ 1820 + 25 * Nat.log 2 S.N_dh := by
  have hInit := a1g2KindInit_cost_le S b
  have hR := sampleRoleRecv2C_map_cost_le S (Δ := [.prod (B 32) (B 32)])
  have hLe : (a1g2RecvKindInit S b).cost ≤ (a1g2KindInit S b).cost + 8 := by
    change (mapComp tlAuthSigDdh (a1g2RecvInitDsl S b.q_total)).cost + _ + 1 ≤
      (mapComp tlAuthSigDdh (a1g2InitDsl S b.q_total)).cost + _ + 1 + 8
    simp only [a1g2RecvInitDsl, a1g2InitDsl, fgInitRecv2Dsl, fgInit2Dsl,
      bindV, liftGdhComp, mapComp, Comp.cost, Expr.cost]
    omega
  omega

theorem a1g2RecvKindInit_size_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindInit S b).size ≤ 216010 + 2090 * bits (stepCostBudget S b) := by
  have hInit := a1g2KindInit_size_le S b
  have hR := sampleRoleRecv2C_map_size_le S (Δ := [.prod (B 32) (B 32)])
  have hLe : (a1g2RecvKindInit S b).size ≤ (a1g2KindInit S b).size + 8 := by
    change (mapComp tlAuthSigDdh (a1g2RecvInitDsl S b.q_total)).size + _ + 1 ≤
      (mapComp tlAuthSigDdh (a1g2InitDsl S b.q_total)).size + _ + 1 + 8
    simp only [a1g2RecvInitDsl, a1g2InitDsl, fgInitRecv2Dsl, fgInit2Dsl,
      bindV, liftGdhComp, mapComp, Comp.size, Expr.size]
    omega
  omega

private theorem a1g2RecvInitDsl_queries_zero (S : Setup) (K : ℕ) (w : pqSigAndDdhIface.Tag → ℕ) :
    (a1g2RecvInitDsl S K).queries w (fun _ => 0) = 0 := by
  simp only [a1g2RecvInitDsl, fgInitRecv2Dsl, sampleRoleRecv2C, sampleSpkPair2C, bindV]
  repeat' split
  all_goals simp [liftGdhComp, Comp.sampleIndexC, Comp.sampleBoolC, Comp.queries]

theorem a1g2RecvKindInit_queries_zero (S : Setup) (b : QueryBudget)
    (w : pqAuthSigAndDdhIface.Tag → ℕ)
    (wLeg : pqSigAndDdhIface.Tag → ℕ)
    (hw : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (pqSigAndDdhIface.dom g))),
      (tlAuthSigDdh.mapQuery g e).queries w (fun _ => 0) ≤ wLeg g) :
    (a1g2RecvKindInit S b).queries w samplerZeroQueryWeight = 0 := by
  have h0 := mapComp_queries_le tlAuthSigDdh wLeg (fun _ => 0) w hw (a1g2RecvInitDsl S b.q_total)
  rw [a1g2RecvInitDsl_queries_zero] at h0
  simp only [a1g2RecvKindInit, Comp.queries, Nat.add_zero]
  exact Nat.eq_zero_of_le_zero h0

/-! ## §3. `send` and `recv` Arm Bounds (`auto_ast` via `gdhAtomicSpec`) -/

private theorem fgM5Recv_legs_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    GdhLegBnd (fgM5RecvSendShadowLegC S F opk)
      (1733 * F.K_ro + 9000 * F.K_on + 12000 * min F.K_on S.N_dh + 12000 * F.M_dh + 185000)
      (5 * F.K_ro) (30 + 18 * min F.K_on S.N_dh + 6 * F.M_dh)
      (95000 + 120 * bits F.K_on + 20 * bits F.K_ro + 100 * bits (min F.K_on S.N_dh) +
        40 * bits F.M_dh) ∧
    GdhLegBnd (fgM5RecvShadowB S F opk)
      (1733 * F.K_ro + 7000 * F.K_on + 12000 * min F.K_on S.N_dh +
        7000 * min F.K_on S.N_send_tot + 185000)
      (5 * F.K_ro) (30 + 6 * min F.K_on S.N_dh + 10 * min F.K_on S.N_send_tot)
      (95000 + 120 * bits F.K_on + 20 * bits F.K_ro + 40 * bits (min F.K_on S.N_dh) +
        20 * bits (min F.K_on S.N_send_tot)) := by
  have _hm1 : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  have _hm2 : F.K_on.min S.N_send_tot = min F.K_on S.N_send_tot := rfl
  have _h1 := @astW_atomicLift_liftBase_gen
  have _h2 := @astW_atomicLift_liftChal_gen
  have _h3 := @astW_q_liftBase
  have _h4 := @astW_q_liftChal
  have _h5 := @astM_atomicSize_liftBase
  have _h6 := @astM_atomicSize_liftChal
  cases opk
  all_goals
    exact
      ⟨liftGdh_bounds_of _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast),
       liftGdh_bounds_of _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)⟩

private theorem a1gRecvArm_send_bounds (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_send S F opk).cost ≤
      1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ∧
    (a1gRecvArm_send S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * F.K_ro ∧
    (a1gRecvArm_send S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (a1gRecvArm_send S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot ∧
    (a1gRecvArm_send S F opk).size ≤
      150 * bits F.K_on + 25 * bits F.K_ro + 150 * bits F.M_dh + 100000 := by
  intro F
  have hLeg := (fgM5Recv_legs_bounds S F opk).1
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhLe : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  rw [hMdh] at hLeg
  refine a1gRecvArm_wrap_bounds F.K_on (fgM5RecvSendShadowLegC S F opk) _ (retS := 90)
    hLeg ?_ ?_ (by omega) le_rfl (by omega) (by omega)
  · simp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
      Expr.cost, Expr.v0, Expr.v2]
    decide
  · simp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
      Expr.size, Expr.v0, Expr.v2]
    decide

private theorem a1gRecvArm_recv_bounds (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_recv S F opk).cost ≤
      1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ∧
    (a1gRecvArm_recv S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * F.K_ro ∧
    (a1gRecvArm_recv S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (a1gRecvArm_recv S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot ∧
    (a1gRecvArm_recv S F opk).size ≤
      150 * bits F.K_on + 25 * bits F.K_ro + 150 * bits F.M_dh + 100000 := by
  intro F
  have hLeg := (fgM5Recv_legs_bounds S F opk).2
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhLe : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSendLe : min F.K_on S.N_send_tot ≤ F.M_sess := min_K_on_N_send_tot_le_M_sess S b
  have hMsessLe : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hSendBits : bits (min F.K_on S.N_send_tot) ≤ bits F.K_on := bits_mono (Nat.min_le_left _ _)
  rw [hMdh] at hLeg
  refine a1gRecvArm_wrap_bounds F.K_on (fgM5RecvShadowB S F opk) _ (retS := 90)
    hLeg ?_ ?_ (by omega) le_rfl (by omega) (by omega)
  · simp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
      Expr.cost, Expr.v0, Expr.v2]
    decide
  · simp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
      Expr.size, Expr.v0, Expr.v2]
    decide

/-! ## §4. Finish Bounds (`fgExtractM5RecvK`) -/

private theorem astW_findMap2C_le {Γ₁ Δ : List (Ty pqSig)} {τ : Ty pqSig}
    (pa : Var Γ₁ a1gParams2Ty) [Ext Γ₁ Δ] (N : ℕ) (xs : Expr pqxdhOps Δ (.list τ))
    (f : (x : Var (τ :: .opt (B 32) :: Δ) τ) →
      Comp pqxdhOps pqGapDhIface (τ :: .opt (B 32) :: Δ) (B 32))
    {B : ℕ} (hf : astCompW gdhAtomicSpec (f .vz) ≤ B) :
    astCompW gdhAtomicSpec (findMap2C pa N xs f) ≤
      astExprW gdhAtomicSpec xs + (N * B + 280 * N + 2) := by
  dsimp only [findMap2C, foldMV, caseOptV, bindV, Comp.caseOptC,
    queryDdh, Comp.queryChal,
    pa2U, pa2V, Expr.noneE, Expr.someE, v, astCompW, astExprW]
  have hQ : gdhAtomicSpec.cQuery (.inr ()) ≤ 250 := by decide
  have hBody : gdhAtomicSpec.cCCaseOpt + gdhAtomicSpec.cVar +
      max (gdhAtomicSpec.cBind + astCompW gdhAtomicSpec (f .vz) +
        (gdhAtomicSpec.cBind +
          (gdhAtomicSpec.cQuery (.inr ()) +
            (gdhAtomicSpec.cPair + (gdhAtomicSpec.cFst + gdhAtomicSpec.cVar) +
              (gdhAtomicSpec.cPair +
                (gdhAtomicSpec.cFst + (gdhAtomicSpec.cSnd + gdhAtomicSpec.cVar)) +
                gdhAtomicSpec.cVar))) +
          (gdhAtomicSpec.cRet +
            (gdhAtomicSpec.cIte + gdhAtomicSpec.cVar +
              max (gdhAtomicSpec.cSome + gdhAtomicSpec.cVar) gdhAtomicSpec.cNone))))
        (gdhAtomicSpec.cRet + gdhAtomicSpec.cVar) ≤ B + 279 := by
    have hc : gdhAtomicSpec.cCCaseOpt = 1 ∧ gdhAtomicSpec.cVar = 1 ∧ gdhAtomicSpec.cBind = 1 ∧
        gdhAtomicSpec.cPair = 1 ∧ gdhAtomicSpec.cFst = 1 ∧ gdhAtomicSpec.cSnd = 1 ∧
        gdhAtomicSpec.cIte = 1 ∧ gdhAtomicSpec.cRet = 1 ∧ gdhAtomicSpec.cSome = 1 ∧
        gdhAtomicSpec.cNone = 1 := by decide
    omega
  have hMul := Nat.mul_le_mul_left N hBody
  have hMul2 : N * (B + 279) = N * B + 279 * N := by ring
  have hFold : gdhAtomicSpec.cFoldM N = N + 1 ∧ gdhAtomicSpec.cNone = 1 := ⟨rfl, rfl⟩
  omega

theorem a1g2RecvKindFinish_cost_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    (a1g2RecvKindFinish S b).cost ≤
      600 + 400 * F.M_on + 900 * F.M_off + 800 * F.M_dh + 500 * F.M_sess +
        130 * (F.M_on * F.M_dh) + 280 * F.M_dh ^ 2 + 40 * (F.M_dh * F.M_sess) := by
  intro F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMap : (mapComp tlAuthSigDdh (liftGdhComp (fgExtractM5RecvK S F))).cost ≤
      550 + 400 * F.K_on + 900 * F.M_off + 800 * F.M_dh + 500 * F.M_sess +
        130 * (F.M_dh * F.K_on) + 280 * (F.M_dh * F.M_dh) +
        40 * (F.M_sess * min F.K_on S.N_dh) := by
    refine (mapComp_liftGdhComp_cost_le_astW _).trans ?_
    have _h1 := @astW_atomicLift_liftBase_gen
    have _h2 := @astW_atomicLift_liftChal_gen
    have _hF1 := fun {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
        [Ext Γ₁ Δ]
        [Ext Γ₂ (.prod .nat (B 32) :: .opt (B 32) :: Δ)]
        [Ext Γ₃ (.prod .nat (B 32) :: .opt (B 32) :: Δ)]
        (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy)
        (spkPows : Var Γ₃ (.list (.prod (B 32) (B 32))))
        (xs : Expr pqxdhOps Δ (.list (.prod .nat (B 32)))) =>
      (astW_findMap2C_le pa F.M_dh xs
        (fun rec => AuthGapDhKRecv.initSendRecDh1CandK F sim spkPows rec)
        (B := 130 * F.K_on + 280 * F.M_dh + 260) (by auto_ast)).trans
        (show _ ≤ astExprW gdhAtomicSpec xs +
            (130 * (F.M_dh * F.K_on) + 280 * (F.M_dh * F.M_dh) + 540 * F.M_dh + 2) by
          have hMul : F.M_dh * (130 * F.K_on + 280 * F.M_dh + 260) =
              130 * (F.M_dh * F.K_on) + 280 * (F.M_dh * F.M_dh) + 260 * F.M_dh := by ring
          omega)
    have _hF2 := fun {Γ₁ Γ₂ Δ : List (Ty pqSig)}
        [Ext Γ₁ Δ]
        [Ext Γ₂ (respRecTy :: .opt (B 32) :: Δ)]
        (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy)
        (xs : Expr pqxdhOps Δ (.list respRecTy)) =>
      (astW_findMap2C_le pa F.M_sess xs
        (fun r => respCand2C S F.K_on sim r (.fst (.snd (v r))))
        (B := 40 * min F.K_on S.N_dh + 180)
        (by
          have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
          auto_ast)).trans
        (show _ ≤ astExprW gdhAtomicSpec xs +
            (40 * (F.M_sess * min F.K_on S.N_dh) + 460 * F.M_sess + 2) by
          have hMul : F.M_sess * (40 * min F.K_on S.N_dh + 180) =
              40 * (F.M_sess * min F.K_on S.N_dh) + 180 * F.M_sess := by ring
          omega)
    auto_ast
  have hLift := liftGdh1_cost (fgExtractM5RecvK S F)
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _)))) (.snd (.snd .v0)))
  change (liftGdh1 (fgExtractM5RecvK S F) _).cost ≤ _
  rw [hLift]
  dsimp only [Expr.v0, Expr.cost]
  rw [hMdh, hKon, Nat.mul_comm F.M_dh F.M_on, ← sq F.M_dh, Nat.mul_comm F.M_sess F.M_dh] at hMap
  omega

theorem a1g2RecvKindFinish_sig_eq (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindFinish S b).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  (liftGdh1_queries (fgExtractM5RecvK S (AuthKindFuels.ofBudget S b))
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _))))
      (.snd (.snd .v0)))
    authChalIfaceSigQueryWeight).trans (liftGdhComp_atomic_sig_zero _)

theorem a1g2RecvKindFinish_ddh_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindFinish S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      b.q_total + S.N_dh + S.N_sess_tot := by
  let F := AuthKindFuels.ofBudget S b
  have hLift := liftGdh1_queries (fgExtractM5RecvK S F)
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _))))
      (.snd (.snd .v0)))
    authChalIfaceDdhQueryWeight
  have hQ : (mapComp tlAuthSigDdh (liftGdhComp (fgExtractM5RecvK S F))).queries
      authChalIfaceDdhQueryWeight (fun _ => 0) ≤ F.M_off + F.M_dh + F.M_sess := by
    refine (mapComp_liftGdhComp_queries_eq_astW authChalIfaceDdhQueryWeight _).trans_le ?_
    have _h1 := @astW_q_liftBase
    have _h2 := @astW_q_liftChal
    auto_ast
  have hOff : F.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDh : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSess : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  exact hLift.le.trans (hQ.trans (by omega))

theorem a1g2RecvKindFinish_prim_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindFinish S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      4 * S.N_dh + 2 * S.N_sess_tot + 2 := by
  let F := AuthKindFuels.ofBudget S b
  have hLift := liftGdh1_queries (fgExtractM5RecvK S F)
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _))))
      (.snd (.snd .v0)))
    authChalIfacePrimQueryWeight
  have hQ : (mapComp tlAuthSigDdh (liftGdhComp (fgExtractM5RecvK S F))).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤ 4 * F.M_dh + 2 * F.M_sess + 2 := by
    refine (mapComp_liftGdhComp_queries_eq_astW authChalIfacePrimQueryWeight _).trans_le ?_
    have _h1 := @astW_q_liftBase
    have _h2 := @astW_q_liftChal
    auto_ast
  have hDh : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSess : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  exact hLift.le.trans (hQ.trans (by omega))

theorem a1g2RecvKindFinish_size_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindFinish S b).size ≤ 17000 + 300 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hS : (mapComp tlAuthSigDdh (liftGdhComp (fgExtractM5RecvK S F))).size ≤
      16000 + 40 * bits F.M_off + 60 * bits F.M_dh + 40 * bits F.M_sess +
        100 * bits F.K_on + 40 * bits (min F.K_on S.N_dh) := by
    refine (mapComp_liftGdhComp_size_le_astM _).trans ?_
    have _h1 := @astM_atomicSize_liftBase
    have _h2 := @astM_atomicSize_liftChal
    have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
    auto_ast
  have hLift := liftGdh1_size (fgExtractM5RecvK S F)
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _))))
      (.snd (.snd .v0)))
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
  change (liftGdh1 (fgExtractM5RecvK S F) _).size ≤ _
  rw [hLift]
  dsimp only [Expr.v0, Expr.size]
  omega

/-! ## §5. Handle & Whole-Program Assembly -/

private theorem a1gRecvLiftA1gArm_bnd {qTy : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)} {cb db sb pb szb : ℕ}
    (h : ArmBnd arm cb db sb pb szb) :
    ArmBnd (a1gRecvLiftA1gArm arm) (cb + 15) db sb pb (szb + 15) :=
  ⟨(a1gRecvLiftA1gArm_cost_le arm).trans (Nat.add_le_add_right h.1 15),
   (a1gRecvLiftA1gArm_queries arm _).le.trans h.2.1,
   (a1gRecvLiftA1gArm_queries arm _).le.trans h.2.2.1,
   (a1gRecvLiftA1gArm_queries arm _).le.trans h.2.2.2.1,
   (a1gRecvLiftA1gArm_size_le arm).trans (Nat.add_le_add_right h.2.2.2.2 15)⟩

private theorem lifted_online_bounds (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B0 := 1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000
    let B1 := authKind1ArmCostBound F + 15
    (∀ (s : a1g2RecvShadowStTy.denote) (q : _root_.SignalPqxdh.AuthQuery S),
      authQueryKind q = 0 →
      (a1g2RecvKindProg S b).handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        B0 + 22) ∧
    (∀ (s : a1g2RecvShadowStTy.denote) (q : _root_.SignalPqxdh.AuthQuery S),
      authQueryKind q = 1 →
      (a1g2RecvKindProg S b).handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        B1 + 20) ∧
    (a1g2RecvKindProg S b).handle.cost ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 ∧
    (a1g2RecvKindProg S b).handle.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 ∧
    (a1g2RecvKindProg S b).handle.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * b.q_total ∧
    (a1g2RecvKindProg S b).handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot ∧
    (a1g2RecvKindProg S b).handle.size ≤ 16000000 + 1500 * bits (stepCostBudget S b) := by
  intro F B0 B1
  have hF : AuthKindFuels.ofBudget S b = F := rfl
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMsess : F.M_sess ≤ F.K_on := by
    rw [hKon]
    exact Nat.min_le_left _ _
  have hKroLe : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKonLe : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  rcases a1gOnlineArmBnds S F with ⟨o1, o2, o3, o4, _, _, _, _, o11, o12⟩
  rcases a1gRoArmBnds F with ⟨o9, o10⟩
  have l1 := a1gRecvLiftA1gArm_bnd o1
  have l2 := a1gRecvLiftA1gArm_bnd o2
  have l3 := a1gRecvLiftA1gArm_bnd o3
  have l4 := a1gRecvLiftA1gArm_bnd o4
  have l9 := a1gRecvLiftA1gArm_bnd o9
  have l10 := a1gRecvLiftA1gArm_bnd o10
  have l11 := a1gRecvLiftA1gArm_bnd o11
  have l12 := a1gRecvLiftA1gArm_bnd o12
  have h5 := a1gRecvArm_send_bounds S b true
  have h6 := a1gRecvArm_send_bounds S b false
  have h7 := a1gRecvArm_recv_bounds S b true
  have h8 := a1gRecvArm_recv_bounds S b false
  dsimp only at h5 h6 h7 h8
  rw [hF] at h5 h6 h7 h8
  have h10c : (a1gRecvLiftA1gArm (a1gArm_roRootQuery F)).cost ≤ B1 :=
    l10.1.trans (Nat.add_le_add_right (AuthGapDhKCostRo.authKind1RoRootArmCostBound_le F) 15)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s q hk
    dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]
    rw [hF]
    exact dispatchAuthQ_v1_costAt_kind0_le (S := S) (B₀ := B0)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk
      (l1.1.trans (by omega)) (l2.1.trans (by omega))
      (l3.1.trans (by omega)) (l4.1.trans (by omega))
      h5.1 h6.1 h7.1 h8.1 (l11.1.trans (by omega)) (l12.1.trans (by omega))
  · intro s q hk
    dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]
    rw [hF]
    exact dispatchAuthQ_v1_costAt_kind1_le (S := S) (B₁ := B1)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk l9.1 h10c
  · dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]
    rw [hF]
    exact dispatchAuthQ_cost_le_unsplit_of (S := S) (b := b) (B₀ := B0) (B₁ := B1)
      (by
        dsimp only [B0, F] at hMdh hMsess ⊢
        omega)
      (by
        dsimp only [B1, authKind1ArmCostBound, F]
        omega)
      (l1.1.trans (by omega)) (l2.1.trans (by omega))
      (l3.1.trans (by omega)) (l4.1.trans (by omega))
      h5.1 h6.1 h7.1 h8.1 l9.1 h10c
      (l11.1.trans (by omega)) (l12.1.trans (by omega))
  · dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]
    rw [hF]
    exact dispatchAuthQ_queries_le (qE := .v1)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _
      l1.2.2.1 l2.2.2.1 l3.2.2.1 l4.2.2.1
      (h5.2.2.1.le.trans (Nat.zero_le 2)) (h6.2.2.1.le.trans (Nat.zero_le 2))
      (h7.2.2.1.le.trans (Nat.zero_le 2)) (h8.2.2.1.le.trans (Nat.zero_le 2))
      (l9.2.2.1.trans (Nat.zero_le 2)) (l10.2.2.1.trans (Nat.zero_le 2))
      l11.2.2.1 l12.2.2.1
  · dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]
    rw [hF]
    exact dispatchAuthQ_queries_le (qE := .v1)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (l1.2.1.trans (by omega)) (l2.2.1.trans (by omega))
      (l3.2.1.trans (by omega)) (l4.2.1.trans (by omega))
      (h5.2.1.trans (by omega)) (h6.2.1.trans (by omega))
      (h7.2.1.trans (by omega)) (h8.2.1.trans (by omega))
      (l9.2.1.trans (by omega)) (l10.2.1.trans (by omega))
      (l11.2.1.trans (by omega)) (l12.2.1.trans (by omega))
  · dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]
    rw [hF]
    exact dispatchAuthQ_queries_le (qE := .v1)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (l1.2.2.2.1.trans (by omega)) (l2.2.2.2.1.trans (by omega))
      (l3.2.2.2.1.trans (by omega)) (l4.2.2.2.1.trans (by omega))
      h5.2.2.2.1 h6.2.2.2.1 h7.2.2.2.1 h8.2.2.2.1
      (l9.2.2.2.1.trans (by omega)) (l10.2.2.2.1.trans (by omega))
      (l11.2.2.2.1.trans (by omega)) (l12.2.2.2.1.trans (by omega))
  · change (a1g2RecvKindHandle S b).size ≤ _
    dsimp only [a1g2RecvKindHandle]
    rw [hF]
    refine (dispatchAuthQ_size_le (qE := .v1) _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    have hBudget : bits (3 * b.q_total + 1) ≤ bits (stepCostBudget S b) :=
      bits_le_bits_stepCostBudget S b (by omega)
    have hKonB : bits F.K_on ≤ bits (3 * b.q_total + 1) := bits_mono (by omega)
    have hKroB : bits F.K_ro ≤ bits (3 * b.q_total + 1) := bits_mono (by omega)
    have hKcapB : bits F.K_cap ≤ bits (3 * b.q_total + 1) := bits_mono (ofBudget_K_cap_le S b)
    have hMdhB : bits F.M_dh ≤ bits F.K_on := by
      rw [← hMdh]
      exact bits_mono (Nat.min_le_left _ _)
    dsimp only [ArmBnd, authKind1ArmSizeBound, Expr.v1, Expr.size]
      at l1 l2 l3 l4 l9 l10 l11 l12 h5 h6 h7 h8 ⊢
    omega

theorem a1g2RecvKindProg_costBoundedByKind (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  have hInit := a1g2RecvKindInit_cost_le S b
  have hH := lifted_online_bounds S b
  have hFin := a1g2RecvKindFinish_cost_le S b
  have hB := auth_kind_split_budget_le S b
  refine costBoundedByKind_fin2_of_armCosts (a1g2RecvKindProg S b) authQueryKind (authKindCounts b)
    hH.1 hH.2.1 ?_
  have hKon : (AuthKindFuels.ofBudget S b).K_on = (AuthKindFuels.ofBudget S b).M_on :=
    AuthKindFuels.K_on_eq_M_on S b
  have hMdh : min (AuthKindFuels.ofBudget S b).K_on S.N_dh = (AuthKindFuels.ofBudget S b).M_dh :=
    AuthKindFuels.min_K_on_N_dh S b
  have hMsess : (AuthKindFuels.ofBudget S b).M_sess ≤ (AuthKindFuels.ofBudget S b).K_on := by
    rw [hKon]
    exact Nat.min_le_left _ _
  change (a1g2RecvKindInit S b).cost +
      (AuthKindFuels.ofBudget S b).M_on *
        max 1 ((1733 * (AuthKindFuels.ofBudget S b).K_ro +
          9500 * (AuthKindFuels.ofBudget S b).K_on +
          24000 * (AuthKindFuels.ofBudget S b).M_dh +
          7000 * (AuthKindFuels.ofBudget S b).M_sess + 190000 + 22) + 32) +
      (AuthKindFuels.ofBudget S b).M_off *
        max 1 ((authKind1ArmCostBound (AuthKindFuels.ofBudget S b) + 15 + 20) + 32) +
      (a1g2RecvKindFinish S b).cost ≤
    stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)
  rw [Nat.max_eq_right (Nat.le_add_left 1 _), Nat.max_eq_right (Nat.le_add_left 1 _)]
  dsimp only [authKind1ArmCostBound] at hFin hB ⊢
  generalize AuthKindFuels.ofBudget S b = F at hFin hB hKon hMdh hMsess ⊢
  have hOnMul := Nat.mul_le_mul_left F.M_on (show 1733 * F.K_ro + 9500 * F.K_on +
      24000 * F.M_dh + 7000 * F.M_sess + 190000 + 22 + 32 + 400 ≤
      1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 + 58 by omega)
  have hOffMul := Nat.mul_le_mul_left F.M_off (show 4420 * bits F.K_cap + 1364 * F.K_on +
      5150 + 15 + 20 + 32 ≤ 4500 * bits F.K_cap + 1375 * F.K_on + 6000 + 58 by omega)
  have hMul400 : F.M_on * (1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess +
      190000 + 22 + 32 + 400) = F.M_on * (1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh +
      7000 * F.M_sess + 190000 + 22 + 32) + 400 * F.M_on := by ring
  nlinarith

/-- Shared `totalCost ≤ stepCostBudget` assembly for any `a1g2RecvKind*` program sharing
`a1g2RecvKindInit` and `a1g2RecvKindFinish` (reused by `AuthGapDhKRecvHCost`). -/
theorem a1g2RecvKindProg_totalCost_le_of_handle (S : Setup) (b : QueryBudget) {cHandle : ℕ}
    (hH : cHandle ≤ 42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026) :
    (a1g2RecvKindInit S b).cost + b.q_total * max 1 (cHandle + 32) +
      (a1g2RecvKindFinish S b).cost ≤ stepCostBudget S b := by
  have hInit := a1g2RecvKindInit_cost_le S b
  have hFin := a1g2RecvKindFinish_cost_le S b
  dsimp only at hFin
  have hOn : (AuthKindFuels.ofBudget S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have hOff : (AuthKindFuels.ofBudget S b).M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDh : (AuthKindFuels.ofBudget S b).M_dh ≤ min b.q_total S.N_dh := by
    change min (AuthKindFuels.ofBudget S b).M_on S.N_dh ≤ min b.q_total S.N_dh
    omega
  have hSess : (AuthKindFuels.ofBudget S b).M_sess ≤ min b.q_total S.N_sess_tot := by
    change min (AuthKindFuels.ofBudget S b).M_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot
    omega
  have hHStep : max 1 (cHandle + 32) ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209058 := by
    rw [Nat.max_eq_right (Nat.le_add_left 1 _)]
    omega
  have hHMul := Nat.mul_le_mul_left b.q_total hHStep
  have hFinLe : (a1g2RecvKindFinish S b).cost ≤
      600 + 1300 * b.q_total + 800 * min b.q_total S.N_dh + 500 * min b.q_total S.N_sess_tot +
        130 * (b.q_total * min b.q_total S.N_dh) +
        280 * (min b.q_total S.N_dh) ^ 2 +
        40 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot) := by
    have h1 := Nat.mul_le_mul_left 130 (Nat.mul_le_mul hOn hDh)
    have h3 : 280 * (AuthKindFuels.ofBudget S b).M_dh ^ 2 ≤ 280 * (min b.q_total S.N_dh) ^ 2 :=
      Nat.mul_le_mul_left 280 (by simpa only [sq] using Nat.mul_le_mul hDh hDh)
    have h4 := Nat.mul_le_mul_left 40 (Nat.mul_le_mul hDh hSess)
    omega
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _)
  generalize min b.q_total S.N_dh = md at hHMul hFinLe ⊢
  generalize min b.q_total S.N_sess_tot = ms at hHMul hFinLe ⊢
  generalize Nat.log 2 S.N_dh = ld at hInit ⊢
  generalize Nat.log 2 S.N_sess_tot = ls
  generalize b.q_total = q at hHMul hFinLe ⊢
  nlinarith [Nat.zero_le (q * ld), Nat.zero_le (q * ls),
    Nat.zero_le (md ^ 2), Nat.zero_le (md * ms)]

theorem a1g2RecvKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  a1g2RecvKindProg_totalCost_le_of_handle S b (lifted_online_bounds S b).2.2.1

theorem a1g2RecvKindProg_totalSigQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).totalQueries authChalIfaceSigQueryWeight samplerZeroQueryWeight
      b.q_total ≤ 2 * b.q_total :=
  totalSig_of_parts
    (a1g2RecvKindInit_queries_zero S b authChalIfaceSigQueryWeight
      chalIfaceSigQueryWeight tlAuthSigDdh_sigW)
    (lifted_online_bounds S b).2.2.2.1 (a1g2RecvKindFinish_sig_eq S b)

theorem a1g2RecvKindProg_totalDdhQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).totalQueries authChalIfaceDdhQueryWeight samplerZeroQueryWeight
      b.q_total ≤ 5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  totalDdh_of_parts
    (a1g2RecvKindInit_queries_zero S b authChalIfaceDdhQueryWeight
      chalIfaceDdhQueryWeight tlAuthSigDdh_ddhW)
    (lifted_online_bounds S b).2.2.2.2.1 (a1g2RecvKindFinish_ddh_le S b)

theorem a1g2RecvKindProg_totalPrimQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight
      b.q_total ≤ primQueryBudget S b :=
  totalPrim_of_parts S b
    (a1g2RecvKindInit_queries_zero S b authChalIfacePrimQueryWeight
      chalIfacePrimQueryWeight tlAuthSigDdh_primW)
    (lifted_online_bounds S b).2.2.2.2.2.1 (a1g2RecvKindFinish_prim_le S b)

theorem a1g2RecvKindProg_size_le_budget (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hInit := a1g2RecvKindInit_size_le S b
  have hH := (lifted_online_bounds S b).2.2.2.2.2.2
  have hFin := a1g2RecvKindFinish_size_le S b
  unfold reductionSizeBudget
  change (a1g2RecvKindInit S b).size + (a1g2RecvKindProg S b).handle.size +
      (a1g2RecvKindFinish S b).size ≤ _
  omega

theorem a1g2RecvKindProg_blockBounded (S : Setup) (b : QueryBudget) (ℓ : ℕ) :
    GRedBlockBounded S b ℓ (a1g2RecvKindProg S b) :=
  blockBounded_of_parts S b ℓ (a1g2RecvKindProg S b)
    (a1g2RecvKindProg_totalCost_le_stepCostBudget S b)
    (a1g2RecvKindProg_size_le_budget S b)
    (a1g2RecvKindProg_fix S b)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
