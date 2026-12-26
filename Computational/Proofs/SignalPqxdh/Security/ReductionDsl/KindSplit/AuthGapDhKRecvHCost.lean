/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.SoundnessTwoClass
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Syntactic Cost, Query, Size, and Structural Primitive-Query Bounds for `a1g2RecvKindProgH`

Proves per-arm cost and query bounds for the hoisted M5 `gdhRecv` arms `a1gRecvArm_sendH` and
`a1gRecvArm_recvH`, whole-handle cost/query bounds, `a1g2RecvKindProgH_totalCost_le_stepCostBudget`,
and the structural two-class primitive query cap `a1g2RecvKindProgH_primBounded`
(`≤ gdhPrimQueryBudget S b`), reusing the exact `AstCostSpec` bridges from `AuthGapDhKCostRo`
and the arm-wrapper and total-cost lemmas from `AuthGapDhKRecvCost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost

open OracleComp (IsQueryBoundP)
open _root_.SignalPqxdh (
  Setup QueryBudget AuthQuery AuthAdversary BoundedAdv Bytes PrimBaseSpec
  sigAndDdhSpec isPrimQuery)
open _root_.SignalPqxdh.LegacyCosted (chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (
  stepCostBudget gdhPrimQueryBudget authChalIfaceSigQueryWeight
  authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (
  Ty Expr Comp CostedReduction bits isGameQuery onGame pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  mapComp tlAuthSigDdh compRename_queries tlAuthSigDdh_primW authQenc_eq)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  isAuthSessionQ authAdv_gameBound authAdv_sessionBound_on a1g_split_prim_eq_gdhPrimQueryBudget)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy
  aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  a1g2ShadowStTy auxFgRoAvlE auxFgRootRoAvlE auxRawAvlE fgAuxMkE auxPutSessSliceE
  a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_roQuery a1gArm_revealDh a1gArm_registerKey)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  a1gArm_genSPKH a1gArm_roRootQueryH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  authKind1ArmCostBound GdhLegBnd
  astW_atomicLift_liftBase_gen astW_atomicLift_liftChal_gen mapComp_liftGdhComp_cost_le_astW
  astW_q_liftBase astW_q_liftChal mapComp_liftGdhComp_queries_eq_astW
  liftGdhComp_atomic_sig_zero a1gArm_roQuery_cost_le a1gArm_roQuery_ddh_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (
  a1gOnlineArmBnds)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost (
  handle_cost_le_unsplit_of_bounds)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost (
  a1gArm_roRootQueryH_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn (
  a1g2Kind0ArmCostBoundH a1gArm_genSPKH_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (
  a1g2RecvShadowStTy a1gRecvLiftA1gArm a1g2RecvKindInit)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost (
  a1g2RecvKindInit_queries_zero a1g2RecvKindFinish_prim_le
  min_K_on_N_send_tot_le_M_sess a1gRecvArm_wrap_bounds
  a1g2RecvKindProg_totalCost_le_of_handle)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH (
  fgM5RecvSendShadowLegCH fgM5RecvShadowBH a1gRecvArm_sendH a1gRecvArm_recvH
  a1g2RecvKindHandleH a1g2RecvKindProgH)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH (
  a1g2KindHandleNS_primQueries_le
  pqAuthSigAndDdhIface_primW_hw pqAuthSigAndDdhIface_fwdU_primBound split_arith_kind)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH (
  a1gArm_genSPKH_ddh_le a1gArm_roRootQueryH_ddh_le)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## §1. Delegated Lift Lemmas & Hoisted `sendH` / `recvH` Arm Bounds -/

theorem a1gRecvLiftA1gArm_cost_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) :
    (a1gRecvLiftA1gArm arm).cost ≤ arm.cost + 15 :=
  AuthGapDhKRecvCost.a1gRecvLiftA1gArm_cost_le arm

theorem a1gRecvLiftA1gArm_queries {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1gRecvLiftA1gArm arm).queries wq samplerZeroQueryWeight =
      arm.queries wq samplerZeroQueryWeight :=
  AuthGapDhKRecvCost.a1gRecvLiftA1gArm_queries arm wq

private theorem fgM5RecvH_legs_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    GdhLegBnd (fgM5RecvSendShadowLegCH S F opk)
      (1733 * F.K_ro + 9000 * F.K_on + 12000 * min F.K_on S.N_dh + 12000 * F.M_dh + 185000)
      (5 * F.K_ro) (45 + 18 * min F.K_on S.N_dh + 6 * F.M_dh)
      (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))).size ∧
    GdhLegBnd (fgM5RecvShadowBH S F opk)
      (1733 * F.K_ro + 7000 * F.K_on + 12000 * min F.K_on S.N_dh +
        7000 * min F.K_on S.N_send_tot + 185000)
      (5 * F.K_ro) (45 + 6 * min F.K_on S.N_dh + 10 * min F.K_on S.N_send_tot)
      (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))).size := by
  have _hm1 : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  have _hm2 : F.K_on.min S.N_send_tot = min F.K_on S.N_send_tot := rfl
  have _h1 := @astW_atomicLift_liftBase_gen
  have _h2 := @astW_atomicLift_liftChal_gen
  have _h3 := @astW_q_liftBase
  have _h4 := @astW_q_liftChal
  cases opk
  all_goals
    exact
      ⟨⟨(mapComp_liftGdhComp_cost_le_astW _).trans (by auto_ast),
        (mapComp_liftGdhComp_queries_eq_astW authChalIfaceDdhQueryWeight _).trans_le (by auto_ast),
        liftGdhComp_atomic_sig_zero _,
        (mapComp_liftGdhComp_queries_eq_astW authChalIfacePrimQueryWeight _).trans_le (by auto_ast),
        le_rfl⟩,
       ⟨(mapComp_liftGdhComp_cost_le_astW _).trans (by auto_ast),
        (mapComp_liftGdhComp_queries_eq_astW authChalIfaceDdhQueryWeight _).trans_le (by auto_ast),
        liftGdhComp_atomic_sig_zero _,
        (mapComp_liftGdhComp_queries_eq_astW authChalIfacePrimQueryWeight _).trans_le (by auto_ast),
        le_rfl⟩⟩

private theorem drop_size {P₁ P₂ P₃ P₄ : Prop} {sz Bsz : ℕ}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ sz ≤ Bsz) : P₁ ∧ P₂ ∧ P₃ ∧ P₄ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem a1gRecvArm_sendH_bounds (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_sendH S F opk).cost ≤
      1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ∧
    (a1gRecvArm_sendH S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * F.K_ro ∧
    (a1gRecvArm_sendH S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (a1gRecvArm_sendH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot := by
  intro F
  have hLeg := (fgM5RecvH_legs_bounds S F opk).1
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhLe : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  rw [hMdh] at hLeg
  refine drop_size (a1gRecvArm_wrap_bounds F.K_on (fgM5RecvSendShadowLegCH S F opk) _ hLeg ?_
    le_rfl (by omega) le_rfl (by omega) le_rfl)
  simp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
    Expr.cost, Expr.v0, Expr.v2]
  decide

theorem a1gRecvArm_recvH_bounds (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_recvH S F opk).cost ≤
      1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ∧
    (a1gRecvArm_recvH S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * F.K_ro ∧
    (a1gRecvArm_recvH S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (a1gRecvArm_recvH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot := by
  intro F
  have hLeg := (fgM5RecvH_legs_bounds S F opk).2
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhLe : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSendLe : min F.K_on S.N_send_tot ≤ F.M_sess := min_K_on_N_send_tot_le_M_sess S b
  have hMsessLe : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  rw [hMdh] at hLeg
  refine drop_size (a1gRecvArm_wrap_bounds F.K_on (fgM5RecvShadowBH S F opk) _ hLeg ?_
    le_rfl (by omega) le_rfl (by omega) le_rfl)
  simp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
    Expr.cost, Expr.v0, Expr.v2]
  decide

/-! ## §2. Non-Session Arm Prim Projection & Whole-Handle Bounds -/

private theorem dispatchAuthQ_queries_arm_le {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: Γ) out}
    {a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: Γ) out}
    {a4 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5 a6 : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: Γ) out}
    {a7 a8 : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: Γ) out}
    {a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: Γ) out}
    {a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: Γ) out}
    {a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: Γ) out}
    {a12 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: Γ) out}
    {Q : ℕ}
    (h : (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q) :
    a1.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a2.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a3.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a4.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a9.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a10.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a11.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a12.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  simp only [dispatchAuthQ, Comp.queries, compRename_queries, max_le_iff] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Non-session-only clone of `a1g2RecvKindHandleH` (session arms replaced by trivial `ret`). -/
@[expose] def a1g2RecvKindHandleNS (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1
    (a1gRecvLiftA1gArm (a1gArm_initPrin F))
    (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F))
    (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (a1gRecvLiftA1gArm (a1gArm_roQuery F))
    (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F))
    (a1gRecvLiftA1gArm (a1gArm_registerKey F))

private theorem dispatchAuthQEval_eq_of_not_session {S : Setup} {Γ : List (Ty pqAtomicSig)}
    {out : Ty pqAtomicSig} (ρ : _root_.ReductionDsl.Env Γ) (t : AuthQuery S)
    (ht : isAuthSessionQ t = false)
    (a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 a5' a6' : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: Γ) out)
    (a7 a8 a7' a8' : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: Γ) out) :
    dispatchAuthQEval ρ t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
      dispatchAuthQEval ρ t a1 a2 a3 a4 a5' a6' a7' a8' a9 a10 a11 a12 := by
  dsimp only [dispatchAuthQEval]
  rw [authQenc_eq t]
  cases t
  all_goals
    first
    | rfl
    | simp [isAuthSessionQ] at ht

theorem a1g2RecvKindHandleH_eval_NS (S : Setup) (b : QueryBudget)
    (s : a1g2RecvShadowStTy.denote) (t : AuthQuery S) (ht : isAuthSessionQ t = false) :
    (a1g2RecvKindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      (a1g2RecvKindHandleNS S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [a1g2RecvKindHandleH, a1g2RecvKindHandleNS]
  rw [dispatchAuthQ_eval_qenc .v1 (.cons s (.cons ((authCodec S).qenc t) .nil)) t rfl,
    dispatchAuthQ_eval_qenc .v1 (.cons s (.cons ((authCodec S).qenc t) .nil)) t rfl]
  exact dispatchAuthQEval_eq_of_not_session _ t ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem liftQ_le {qTy : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)}
    {wq : pqAuthSigAndDdhIface.Tag → ℕ} {N : ℕ}
    (hN : arm.queries wq samplerZeroQueryWeight ≤ N) :
    (a1gRecvLiftA1gArm arm).queries wq samplerZeroQueryWeight ≤ N :=
  (a1gRecvLiftA1gArm_queries arm wq).le.trans hN

theorem a1g2RecvKindHandleNS_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindHandleNS S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  let F := AuthKindFuels.ofBudget S b
  obtain ⟨h1, h2, h3, h4, h9, h10, h11, h12⟩ :=
    dispatchAuthQ_queries_arm_le (a1g2KindHandleNS_primQueries_le S b)
  exact dispatchAuthQ_queries_le (qE := .v1)
    (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (.ret (.pair aNoneAtomicE .v1)) (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1)) (.ret (.pair aNoneAtomicE .v1))
    (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    authChalIfacePrimQueryWeight samplerZeroQueryWeight
    (liftQ_le h1) (liftQ_le h2) (liftQ_le h3) (liftQ_le h4)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (liftQ_le h9) (liftQ_le h10) (liftQ_le h11) (liftQ_le h12)

theorem a1g2RecvKindHandleH_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindHandleH S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot := by
  let F := AuthKindFuels.ofBudget S b
  obtain ⟨h1, h2, h3, h4, h9, h10, h11, h12⟩ :=
    dispatchAuthQ_queries_arm_le (a1g2KindHandleNS_primQueries_le S b)
  exact dispatchAuthQ_queries_le (qE := .v1)
    (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (a1gRecvArm_sendH S F true) (a1gRecvArm_sendH S F false)
    (a1gRecvArm_recvH S F true) (a1gRecvArm_recvH S F false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    authChalIfacePrimQueryWeight samplerZeroQueryWeight
    (liftQ_le (h1.trans (by omega))) (liftQ_le (h2.trans (by omega)))
    (liftQ_le (h3.trans (by omega))) (liftQ_le (h4.trans (by omega)))
    (a1gRecvArm_sendH_bounds S b true).2.2.2 (a1gRecvArm_sendH_bounds S b false).2.2.2
    (a1gRecvArm_recvH_bounds S b true).2.2.2 (a1gRecvArm_recvH_bounds S b false).2.2.2
    (liftQ_le (h9.trans (by omega))) (liftQ_le (h10.trans (by omega)))
    (liftQ_le (h11.trans (by omega))) (liftQ_le (h12.trans (by omega)))

theorem a1g2RecvKindHandleH_ddhQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindHandleH S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * b.q_total := by
  let F := AuthKindFuels.ofBudget S b
  have hKroLe : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKroLe' : (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total := hKroLe
  have hKonLe : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  rcases a1gOnlineArmBnds S F with ⟨o1, o2, _, o4, _, _, _, _, o11, o12⟩
  exact dispatchAuthQ_queries_le (qE := .v1)
    (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (a1gRecvArm_sendH S F true) (a1gRecvArm_sendH S F false)
    (a1gRecvArm_recvH S F true) (a1gRecvArm_recvH S F false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    authChalIfaceDdhQueryWeight samplerZeroQueryWeight
    (liftQ_le (o1.2.1.trans (by omega))) (liftQ_le (o2.2.1.trans (by omega)))
    (liftQ_le ((a1gArm_genSPKH_ddh_le F).trans (by omega))) (liftQ_le (o4.2.1.trans (by omega)))
    ((a1gRecvArm_sendH_bounds S b true).2.1.trans (by omega))
    ((a1gRecvArm_sendH_bounds S b false).2.1.trans (by omega))
    ((a1gRecvArm_recvH_bounds S b true).2.1.trans (by omega))
    ((a1gRecvArm_recvH_bounds S b false).2.1.trans (by omega))
    (liftQ_le ((a1gArm_roQuery_ddh_le F).trans (by omega)))
    (liftQ_le ((a1gArm_roRootQueryH_ddh_le F).trans (by omega)))
    (liftQ_le (o11.2.1.trans (by omega))) (liftQ_le (o12.2.1.trans (by omega)))

theorem a1g2RecvKindHandleH_cost_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B₀ := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000
    let B₁ := 4500 * bits F.K_cap + 1375 * F.K_on + 6000
    (a1g2RecvKindHandleH S b).cost ≤ max B₀ B₁ + 26 := by
  intro F B₀ B₁
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMsessLe : F.M_sess ≤ F.K_on := by
    have hK : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
    rw [hK]
    exact Nat.min_le_left _ _
  rcases a1gOnlineArmBnds S F with ⟨o1, o2, _, o4, _, _, _, _, o11, o12⟩
  have h0H : a1g2Kind0ArmCostBoundH S F + 15 ≤ max B₀ B₁ :=
    le_trans (by
      dsimp only [a1g2Kind0ArmCostBoundH, B₀]
      omega) (Nat.le_max_left _ _)
  have h0R : 1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ≤
      max B₀ B₁ :=
    le_trans (by
      dsimp only [B₀]
      rw [hMdh]
      omega) (Nat.le_max_left _ _)
  have h1 : authKind1ArmCostBound F + 15 ≤ max B₀ B₁ :=
    le_trans (by
      dsimp only [authKind1ArmCostBound, B₁]
      omega) (Nat.le_max_right _ _)
  have h := dispatchAuthQ_cost_le (qE := .v1) (B := max B₀ B₁)
    (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (a1gRecvArm_sendH S F true) (a1gRecvArm_sendH S F false)
    (a1gRecvArm_recvH S F true) (a1gRecvArm_recvH S F false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right o1.1 15).trans (by omega)))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right o2.1 15).trans (by omega)))
    ((a1gRecvLiftA1gArm_cost_le _).trans
      ((Nat.add_le_add_right (a1gArm_genSPKH_cost_le S F) 15).trans h0H))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right o4.1 15).trans (by omega)))
    ((a1gRecvArm_sendH_bounds S b true).1.trans h0R)
    ((a1gRecvArm_sendH_bounds S b false).1.trans h0R)
    ((a1gRecvArm_recvH_bounds S b true).1.trans h0R)
    ((a1gRecvArm_recvH_bounds S b false).1.trans h0R)
    ((a1gRecvLiftA1gArm_cost_le _).trans
      ((Nat.add_le_add_right (a1gArm_roQuery_cost_le F) 15).trans h1))
    ((a1gRecvLiftA1gArm_cost_le _).trans
      ((Nat.add_le_add_right (a1gArm_roRootQueryH_cost_le F) 15).trans h1))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right o11.1 15).trans (by omega)))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right o12.1 15).trans (by omega)))
  dsimp only [a1g2RecvKindHandleH, Expr.v1, Expr.cost] at h ⊢
  exact h.trans ((Nat.add_assoc (max B₀ B₁) 1 21).le.trans
    (Nat.add_le_add_left (show 1 + 21 ≤ 26 by decide) _))

theorem a1g2RecvKindHandleH_cost_unsplit_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindHandleH S b).cost ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 :=
  handle_cost_le_unsplit_of_bounds S b (a1g2RecvKindHandleH_cost_le S b)

theorem a1g2RecvKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b :=
  a1g2RecvKindProg_totalCost_le_of_handle S b (a1g2RecvKindHandleH_cost_unsplit_le S b)

/-! ## §3. Structural Two-Class `isPrimQuery` Cap (`gdhPrimQueryBudget S b`) -/

theorem a1g2RecvKindProgH_primBounded_split (S : Setup) (b : QueryBudget) (q m : ℕ)
    (A : Unit → OracleComp (unifSpec + _root_.SignalPqxdh.authSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := _root_.SignalPqxdh.authSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP
      (onGame (G := _root_.SignalPqxdh.authSpec S) (fun t => isAuthSessionQ t = true)) m)
    (uv : Bytes × Bytes) :
    ((a1g2RecvKindProgH S b).eval A uv).IsQueryBoundP (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  have hInit : (a1g2RecvKindInit S b).queries authChalIfacePrimQueryWeight
      samplerZeroQueryWeight = 0 :=
    a1g2RecvKindInit_queries_zero S b authChalIfacePrimQueryWeight
      chalIfacePrimQueryWeight tlAuthSigDdh_primW
  refine (CostedReduction.queryBound_eval₂ (a1g2RecvKindProgH S b)
    (fun q => isPrimQuery q = true) authChalIfacePrimQueryWeight samplerZeroQueryWeight
    pqAuthSigAndDdhIface_primW_hw pqAuthSigAndDdhIface_fwdU_primBound
    (fun t => isAuthSessionQ t = true) (kL := 32)
    (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
      pqAuthSigAndDdhIface_fwdU_primBound _ _).mono
        ((a1g2RecvKindHandleH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      change ((a1g2RecvKindHandleH S b).eval
        (.cons s (.cons ((authCodec S).qenc t) .nil))).IsQueryBoundP
        (fun q => isPrimQuery q = true) 32
      rw [a1g2RecvKindHandleH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
        pqAuthSigAndDdhIface_fwdU_primBound _ _).mono (a1g2RecvKindHandleNS_primQueries_le S b))
    A q m hA hAH uv).mono ?_
  dsimp only [a1g2RecvKindProgH]
  rw [hInit]
  have hFin := a1g2RecvKindFinish_prim_le S b
  exact split_arith_kind q (min q m) _ _ (min_le_left _ _) (by omega) (by omega)

theorem a1g2RecvKindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (uv : Bytes × Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1g2RecvKindProgH S b).eval (fun _ => A.1.run) uv)
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  (a1g2RecvKindProgH_primBounded_split S b b.q_total (min b.q_on S.N_sess_tot)
    (fun _ => A.1.run) (authAdv_gameBound S b A) (fun _ => authAdv_sessionBound_on S b A) uv).mono
    (le_of_eq (a1g_split_prim_eq_gdhPrimQueryBudget S b))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost
