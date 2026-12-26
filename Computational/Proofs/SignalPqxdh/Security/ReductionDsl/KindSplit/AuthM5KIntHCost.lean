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
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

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
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac
  gredBlockBounded_atomic_of_totalCost_le one_le_hmacPrfOracle_qCost one_le_pqAtomicSamplers_sCost
  one_le_pqAuthChalIface_qCost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authSendQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le
  dispatchAuthQ_v1_costAt_kind1_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (m5CorruptB
  roM5ShadowArmC roRootM5ShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  m5CorruptB_prim_eq m5GenOpkB_prim_le m5GenSpkB_prim_le m5InitPrin1KeyB_prim_le
  m5RegisterB_prim_le roM5ShadowArmC_queries_zero roRootM5ShadowArmC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost (
  prepareAuthM5RecvHC_cost_le prepareAuthM5RecvHC_prim_le prepareAuthM5RecvHC_r64_eq
  prepareAuthM5RecvHC_size_le prepareAuthM5SendHC_cost_le prepareAuthM5SendHC_prim_le
  prepareAuthM5SendHC_r64_eq prepareAuthM5SendHC_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  addNonB2IfSBAtomicE intShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost (HmCsq
  m5IntBaseArmC_queries_le m5IntBaseArms_cost_le m5IntProg_costByKind m5IntProg_q_prim
  m5IntProg_totalCost_le_stepCostBudget m5IntRecvBody_hmCsq m5IntRoArm_cost_le
  m5IntRoRootArm_cost_le m5IntShared_size_le m5IntSyncTail_csq ofBudget_int_size_bits
  prfHmacM5FinishC_cost_le prfHmacM5FinishC_queries_prim prfHmacM5InitC_cost_le
  prfHmacM5InitC_queries_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (intShadowStHTy
  m5IntRecvArmHC m5IntRecvHC m5IntSendArmHC m5IntSendHC prfHmacM5FinishHC prfHmacM5HandleHC
  prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost (
  shadowArmC_cost shadowArmC_queries shadowArmC_size shadowBindC_cost shadowBindC_queries
  shadowBindC_size shadowFstC_cost shadowFstC_queries shadowFstC_size shadowInitC_cost
  shadowInitC_queries shadowInitC_size)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  astM_lit_liftPrimComp astM_size_liftPrimComp astW_cost_liftPrimComp astW_q_liftPrimComp_chalPrim
  astW_q_liftPrimComp_r64 comp_cost_eq_astW comp_lit_le_astM comp_queries_eq_astW
  comp_size_eq_astM)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open _root_.ReductionDsl (Comp CostedReduction Expr PB bits pqAtomicOps
  pqAtomicSamplers_sizeHonest reductionSizeBudget)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv QueryBudget Setup isPrimQuery)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (hmacPrfOracle)
open _root_.SignalPqxdh.Security (GRedBlockBounded authChalIfacePrimQueryWeight authKindCounts
  authQueryKind primQueryBudget samplerZeroQueryWeight stepCostBudget stepCostBudgetSplit)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## Section 1: Hoisted Atomic Component Bounds (`prfHmacM5{Init,Handle,Finish}HC`) -/

theorem prfHmacM5InitHC_cost_le (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitHC S b).cost ≤ 815 + 9 * Nat.log 2 S.N_sess_tot := by
  unfold prfHmacM5InitHC
  rw [shadowInitC_cost]
  have h := prfHmacM5InitC_cost_le S b
  simp only [ReductionDsl.Expr.cost]
  omega

theorem prfHmacM5InitHC_queries_prim (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitHC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  unfold prfHmacM5InitHC
  rw [shadowInitC_queries]
  exact prfHmacM5InitC_queries_prim S b

theorem m5IntRoArmHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shadowArmC (sh := shA)
      (ReductionDsl.Comp.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStHTy)).cost ≤
      4420 * bits F.K_cap + 1590 := by
  rw [shadowArmC_cost]
  have h := m5IntRoArm_cost_le S F
  omega

theorem m5IntRoRootArmHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shadowArmC (sh := shA)
      (ReductionDsl.Comp.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)))))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStHTy)).cost ≤
      4420 * bits F.K_cap + 1590 := by
  rw [shadowArmC_cost]
  have h := m5IntRoRootArm_cost_le S F
  omega

private theorem m5IntSendArmHC_csq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendArmHC S F opk).cost ≤
      624500 + 155100 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) ∧
    (m5IntSendArmHC S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      9 * min F.K_on S.N_dh + 33 ∧
    (m5IntSendArmHC S F opk).size ≤
      191000 + 120 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  have hLeg : HmCsq (m5IntSendHC S F opk)
      (415500 + 103400 * F.K_on + 1400 * min F.K_on S.N_dh + 550 * F.K_ro)
      (9 * min F.K_on S.N_dh + 33)
      (18500 + 12 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
      1250 := by
    unfold m5IntSendHC
    refine (HmCsq.letC <| HmCsq.letC <| HmCsq.letC <| HmCsq.letC <| HmCsq.letC <|
      (HmCsq.sendShell
        (cP := 36001 + F.K_on * 3600 + min F.K_on S.N_dh * 1400 + F.K_ro * 550)
        (sP := 1501 + 8 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
        (lP := 100)
        (cK := 379000 + 99800 * F.K_on) (qK := 8)
        (sK := 16850 + 4 * bits F.K_on) (lK := 1150)
        (by cases opk <;> decide)
        (by cases opk <;> decide)
        (by cases opk <;> decide)
        (prepareAuthM5SendHC_cost_le false S F.K_on F.K_ro opk (.bool false) _ _)
        (prepareAuthM5SendHC_r64_eq false S F.K_on F.K_ro opk (.bool false) _ _)
        (prepareAuthM5SendHC_prim_le false S F.K_on F.K_ro opk (.bool false) _ _)
        (prepareAuthM5SendHC_size_le false S F.K_on F.K_ro opk (.bool false) _ _).1
        (prepareAuthM5SendHC_size_le false S F.K_on F.K_ro opk (.bool false) _ _).2
        ?_)).mono (by omega) (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [comp_cost_eq_astW]
      have _hLift := @astW_cost_liftPrimComp
      auto_ast
    · rw [comp_queries_eq_astW]
      have _hLift := @astW_q_liftPrimComp_r64 hmacPrfOracle
      auto_ast
    · rw [comp_queries_eq_astW]
      have _hLift := @astW_q_liftPrimComp_chalPrim hmacPrfOracle
      auto_ast
    · rw [comp_size_eq_astM]
      have _hLift := @astM_size_liftPrimComp
      auto_ast
    · refine (comp_lit_le_astM _).trans ?_
      have _hLift := @astM_lit_liftPrimComp
      auto_ast
  obtain ⟨hLC, hLQ, hLS⟩ := hLeg.toLiftM5
    (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
      Expr pqAtomicOps [authSendQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _)
  obtain ⟨hTC, hTQ, hTS⟩ := m5IntSyncTail_csq S F.K_cap (qTy := authSendQAtomicTy)
  unfold m5IntSendArmHC
  exact ⟨(shadowBindC_cost (I := pqPrfHmacIface) _ _).trans_le
      ((Nat.add_le_add_right (Nat.add_le_add hLC hTC) _).trans (by omega)),
    (shadowBindC_queries (I := pqPrfHmacIface) _ _ _ _).trans_le
      ((Nat.add_le_add hLQ (le_of_eq hTQ)).trans (by omega)),
    (shadowBindC_size (I := pqPrfHmacIface) _ _).trans_le
      ((Nat.add_le_add_right (Nat.add_le_add hLS hTS) _).trans (by omega))⟩

private theorem m5IntRecvArmHC_csq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvArmHC S F opk).cost ≤
      595000 + 1275 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2100) ∧
    (m5IntRecvArmHC S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      23 * min F.K_on S.N_dh + 18 ∧
    (m5IntRecvArmHC S F opk).size ≤
      127000 + 190 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  have hLeg : HmCsq (m5IntRecvHC S F opk)
      (396000 + 850 * F.K_on + 28300 * min F.K_on S.N_dh + 630 * F.K_ro)
      (23 * min F.K_on S.N_dh + 18)
      (11900 + 19 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 8 * bits F.K_ro)
      2300 := by
    unfold m5IntRecvHC
    exact (HmCsq.letC <| HmCsq.letC <| HmCsq.letC <| HmCsq.letC <|
      (m5IntRecvBody_hmCsq S F _ _ _
        (prepareAuthM5RecvHC_cost_le false S F.K_on opk _ _ _)
        (prepareAuthM5RecvHC_r64_eq false S F.K_on opk _ _ _)
        (prepareAuthM5RecvHC_prim_le false S F.K_on opk _ _ _)
        (prepareAuthM5RecvHC_size_le false S F.K_on opk _ _ _).1
        (prepareAuthM5RecvHC_size_le false S F.K_on opk _ _ _).2)).mono
      (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hLC, hLQ, hLS⟩ := hLeg.toLiftM5
    (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2 :
      Expr pqAtomicOps [authRecvQAtomicTy, intShadowStTy, shA, (authCodec S).Q] _)
  obtain ⟨hTC, hTQ, hTS⟩ := m5IntSyncTail_csq S F.K_cap (qTy := authRecvQAtomicTy)
  unfold m5IntRecvArmHC
  rw [shadowBindC_cost (I := pqPrfHmacIface), shadowBindC_queries (I := pqPrfHmacIface),
    shadowBindC_size (I := pqPrfHmacIface)]
  dsimp only [ReductionDsl.Comp.cost, ReductionDsl.Comp.queries, ReductionDsl.Comp.size, ReductionDsl.Expr.cost, ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v3]
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hLC _) _) hTC) _).trans (by omega),
    (Nat.add_le_add (Nat.add_le_add_right hLQ 0) (le_of_eq hTQ)).trans (by omega),
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hLS _) _) hTS) _).trans (by omega)⟩

theorem prfHmacM5HandleHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacM5HandleHC S F).cost ≤
      625500 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := m5IntBaseArms_cost_le S F
  unfold prfHmacM5HandleHC
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _
    (B := 625000 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
      (8500 * bits F.K_cap + 2100))
    ((shadowArmC_cost _).trans_le (by omega))
    ((shadowArmC_cost _).trans_le (by omega))
    ((shadowArmC_cost _).trans_le (by omega))
    ((shadowArmC_cost _).trans_le (by omega))
    ((m5IntSendArmHC_csq S F true).1.trans (by omega))
    ((m5IntSendArmHC_csq S F false).1.trans (by omega))
    ((m5IntRecvArmHC_csq S F true).1.trans (by omega))
    ((m5IntRecvArmHC_csq S F false).1.trans (by omega))
    ((m5IntRoArmHC_cost_le S F).trans (by omega)) ((m5IntRoRootArmHC_cost_le S F).trans (by omega))
    (by
      simp only [aNoneAtomicE, ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, ReductionDsl.Expr.v1]
      omega)
    ((shadowArmC_cost _).trans_le (by omega))) ?_
  simp only [ReductionDsl.Expr.cost]
  omega

theorem prfHmacM5HandleHC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : intShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (prfHmacM5HandleHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      625500 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  let _ := hk
  exact (ReductionDsl.Comp.costAt_le_cost _ _).trans (prfHmacM5HandleHC_cost_le S F)

theorem prfHmacM5HandleHC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : intShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (prfHmacM5HandleHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1670 := by
  unfold prfHmacM5HandleHC
  exact le_trans (dispatchAuthQ_v1_costAt_kind1_le
    _ _ _ _ _ _ _ _ _ _ _ _ s q .nil (B₁ := 4420 * bits F.K_cap + 1590) hk
    (m5IntRoArmHC_cost_le S F) (m5IntRoRootArmHC_cost_le S F)) (by omega)

theorem prfHmacM5HandleHC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacM5HandleHC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * S.N_dh + 35 := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  unfold prfHmacM5HandleHC
  refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((shadowArmC_queries _ _ _).trans_le
      ((m5IntBaseArmC_queries_le S _ (m5InitPrin1KeyB_prim_le false F.K_on _ _)).trans (by omega)))
    ((shadowArmC_queries _ _ _).trans_le
      ((m5IntBaseArmC_queries_le S (fun mst u => m5CorruptB false F.K_on mst u) (Q := 0)
        (le_of_eq (m5CorruptB_prim_eq false F.K_on _ _))).trans (by omega)))
    ((shadowArmC_queries _ _ _).trans_le
      ((m5IntBaseArmC_queries_le S _ (m5GenSpkB_prim_le false F.K_on _ _)).trans (by omega)))
    ((shadowArmC_queries _ _ _).trans_le
      ((m5IntBaseArmC_queries_le S _ (m5GenOpkB_prim_le false F.K_on _ _)).trans (by omega)))
    ((m5IntSendArmHC_csq S F true).2.1.trans (by omega))
    ((m5IntSendArmHC_csq S F false).2.1.trans (by omega))
    ((m5IntRecvArmHC_csq S F true).2.1.trans (by omega))
    ((m5IntRecvArmHC_csq S F false).2.1.trans (by omega)) ?_ ?_
    (by
      simp only [ReductionDsl.Comp.queries]
      omega)
    ((shadowArmC_queries _ _ _).trans_le
      ((m5IntBaseArmC_queries_le S _ (m5RegisterB_prim_le false _ _)).trans (by omega)))
  · rw [shadowArmC_queries]
    simp only [ReductionDsl.Comp.queries, Nat.add_zero]
    exact (le_of_eq (roM5ShadowArmC_queries_zero aiPrfHmac false authChalIfacePrimQueryWeight F.K_cap
      (Γ := [PB 192, intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0)).trans (Nat.zero_le _)
  · rw [shadowArmC_queries]
    simp only [ReductionDsl.Comp.queries, Nat.add_zero]
    exact (le_of_eq (roRootM5ShadowArmC_queries_zero aiPrfHmac false authChalIfacePrimQueryWeight F.K_cap
      (Γ := [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0)).trans (Nat.zero_le _)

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

/-! ## Section 2: Exported Hoisted Program Bounds (`totalCost`, `q_prim`, `size`, `blocks`, `costByKind`) -/

theorem prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b :=
  m5IntProg_totalCost_le_stepCostBudget S b (prfHmacM5_1KeyKindProgH S b)
    (prfHmacM5InitHC_cost_le S b)
    (prfHmacM5HandleHC_cost_le S (AuthKindFuels.ofBudget S b))
    (prfHmacM5FinishHC_cost_le (AuthKindFuels.ofBudget S b))

theorem prfHmacM5_1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).totalQueries authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
  m5IntProg_q_prim S b (prfHmacM5_1KeyKindProgH S b) (prfHmacM5InitHC_queries_prim S b)
    (prfHmacM5HandleHC_queries_prim_le S (AuthKindFuels.ofBudget S b))
    (prfHmacM5FinishHC_queries_prim (AuthKindFuels.ofBudget S b))

/-- Semantic primitive-query bound for `prfHmacM5_1KeyKindProgH S b`, directly from its syntactic
query count `prfHmacM5_1KeyKindProgH_q_prim`. -/
theorem prfHmacM5_1KeyKindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    OracleComp.IsQueryBoundP ((prfHmacM5_1KeyKindProgH S b).eval (fun _ => A.1.run) ())
      (fun q => isPrimQuery q = true) (primQueryBudget S b) := by
  refine (ReductionDsl.CostedReduction.queryBound_eval (R := prfHmacM5_1KeyKindProgH S b)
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
    funext q
    cases q <;> simp [_root_.ReductionDsl.isGameQuery, _root_.SignalPqxdh.isGameQuery]

theorem prfHmacM5_1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_int_size_bits S b with ⟨hbOn, hbRo, hbMdh, hbAvl, _, _, _, _⟩
  set F := AuthKindFuels.ofBudget S b
  obtain ⟨hInit0, hFin0, hB1_0, hB2_0, hB3_0, hB4_0, hB12_0, hRo_0, hRoR_0⟩ :=
    m5IntShared_size_le S b F hbOn hbAvl
  have hInit : (prfHmacM5InitHC S b).size ≤ 3100 + 60 * bits (stepCostBudget S b) := by
    unfold prfHmacM5InitHC
    rw [shadowInitC_size]
    simp only [ReductionDsl.Expr.size]
    omega
  have hFin : (prfHmacM5FinishHC F).size ≤ 5100 + 60 * bits (stepCostBudget S b) := by
    unfold prfHmacM5FinishHC
    rw [shadowFstC_size]
    omega
  have hHandle : (prfHmacM5HandleHC S F).size ≤
      700000 + 1400 * bits (stepCostBudget S b) := by
    unfold prfHmacM5HandleHC
    refine le_trans (dispatchAuthQ_size_le (I := pqPrfHmacIface)
      (.var (.succ .zero) : Expr pqAtomicOps [intShadowStHTy, (authCodec S).Q] _)
      _ _ _ _ _ _ _ _ _ _ _ _) ?_
    have hS1 := (m5IntSendArmHC_csq S F true).2.2
    have hS2 := (m5IntSendArmHC_csq S F false).2.2
    have hR1 := (m5IntRecvArmHC_csq S F true).2.2
    have hR2 := (m5IntRecvArmHC_csq S F false).2.2
    have hRev : (ReductionDsl.Comp.ret (I := pqPrfHmacIface) (.pair aNoneAtomicE .v1) :
        Comp pqAtomicOps pqPrfHmacIface [.unit, intShadowStHTy, (authCodec S).Q]
          (.prod (authCodec S).R intShadowStHTy)).size = 5 := rfl
    rw [hRev]
    dsimp only [ReductionDsl.Expr.size]
    simp only [shadowArmC_size]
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
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  m5IntProg_costByKind S b (prfHmacM5_1KeyKindProgH S b)
    (prfHmacM5InitHC_cost_le S b)
    (prfHmacM5FinishHC_cost_le (AuthKindFuels.ofBudget S b))
    (prfHmacM5HandleHC_costAt_kind0_le S (AuthKindFuels.ofBudget S b))
    (prfHmacM5HandleHC_costAt_kind1_le S (AuthKindFuels.ofBudget S b))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
