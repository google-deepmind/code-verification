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
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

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

open Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac compLitSize embedTy exprLitSize
  exprRename_cost exprRename_size gredBlockBounded_atomic_of_totalCost_le mapComp
  mapComp_cost_two_mul_le mapComp_queries_le mapComp_size_le mapExpr mapExpr_size
  one_le_hmacPrfOracle_qCost one_le_pqAtomicSamplers_sCost one_le_pqAuthChalIface_qCost sampR64W
  samplerZeroQueryWeight_eq tlPrfHmac tlPrfHmac_primW tlPrfHmac_sizeLe)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE emptyRoBothAvlE liftExpr2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  avl_split_budget_le dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le
  dispatchAuthQ_v1_costAt_kind1_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5ShadowStTy authM5StateTy dummyMsgKeysE finishAuthM5RecvKC liftM5Comp1 liftM5PrimChal1
  m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RecvSchedResTy m5RegisterB pmrTag
  preparedM5RecvTy roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  finishAuthM5RecvKC_cost_le finishAuthM5RecvKC_prim_le finishAuthM5RecvKC_r64_eq
  finishAuthM5RecvKC_size_le liftM5Comp1_cost_two_mul_le liftM5Comp1_queries_le
  liftM5Comp1_size_le liftM5PrimChal1_cost_two_mul_le liftM5PrimChal1_queries_le
  liftM5PrimChal1_size_le m5CorruptB_cost_le m5CorruptB_prim_eq m5CorruptB_r64_eq
  m5CorruptB_size_le m5GenOpkB_cost_le m5GenOpkB_prim_le m5GenOpkB_r64_eq m5GenOpkB_size_le
  m5GenSpkB_cost_le m5GenSpkB_prim_le m5GenSpkB_r64_le m5GenSpkB_size_le m5InitPrin1KeyB_cost_le
  m5InitPrin1KeyB_prim_le m5InitPrin1KeyB_r64_eq m5InitPrin1KeyB_size_le m5RegisterB_cost_le
  m5RegisterB_prim_le m5RegisterB_r64_eq m5RegisterB_size_le prepareAuthM5RecvKC_cost_le
  prepareAuthM5RecvKC_prim_le prepareAuthM5RecvKC_r64_eq prepareAuthM5RecvKC_size_le
  prepareAuthM5SendKC_cost_le prepareAuthM5SendKC_prim_le prepareAuthM5SendKC_r64_eq
  prepareAuthM5SendKC_size_le roM5ShadowArmC_cost_le roM5ShadowArmC_queries_zero
  roM5ShadowArmC_size_le roRootM5ShadowArmC_cost_le roRootM5ShadowArmC_queries_zero
  roRootM5ShadowArmC_size_le syncM5ShadowRespC_cost_le syncM5ShadowRespC_queries_zero
  syncM5ShadowRespC_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (RSIntArm
  addNonB2IfSBAtomicE addNonB2IfSBE armAJt armAMuSt armAStTy armBForged armBStTy armSForged armSMk
  armSNonB2 armSSIdx armSSendCount armSStTy bumpSendCountIfSE intArmAtomicTy intArmMA intArmMB
  intArmMS intArmStateTy intShadowStTy m5IntAFinishC m5IntARecvSchedC m5IntBRecvSchedC
  m5IntBaseArmC m5IntFinishLegC m5IntInitLegC m5IntRecvArmC m5IntRecvKC m5IntSRecvSchedC
  m5IntSendArmC m5IntSendKC prfHmacM5FinishC prfHmacM5HandleC prfHmacM5InitC
  prfHmacM5_1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  astM_lit_liftPrimComp astM_size_liftPrimComp astW_cost_liftPrimComp astW_q_liftPrimComp_chalPrim
  astW_q_liftPrimComp_r64 comp_cost_eq_astW comp_lit_le_astM comp_queries_eq_astW
  comp_size_eq_astM expr_cost_eq_astW expr_lit_eq_astM expr_size_eq_astM litSpec
  ofBudget_size_bits_m5 sampR64W_tlPrfHmac stepCostBudget_ge_lead tlPrfHmac_chalPrimW v_cost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM astExprM)
open _root_.ReductionDsl (Comp CostedReduction Expr PB Ty Var bits pqAtomicOps
  pqAtomicSamplers_sizeHonest pqAtomicSig reductionSizeBudget)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup authMaxMsgLen authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (B PSamp chalIfacePrimQueryWeight hmacPrfOracle pqChalIface
  pqPrimIface pqxdhOps)
open _root_.SignalPqxdh.Security (GRedBlockBounded authChalIfacePrimQueryWeight authKindCounts
  authQueryKind primQueryBudget samplerZeroQueryWeight stepCostBudget stepCostBudgetSplit)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT aNone bindV caseOptV caseSumV
  chalPrimW chalWS cost_boolOr cost_letC cost_liftPrimComp cost_sampleChal eAny eCaseSum eMap letV
  liftPrimComp natLt primW primWS queries_letC v widenB)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (cost_queryHmacEval dedupE_cost encPostC
  hmEncPreC mapMV muBad muPend muStTy pendHitE_cost)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## Section 1: Exported Expression, Atomic, and Budget Helpers -/

theorem dummyMsgKeysE_cost {Γ : List PT} :
    (dummyMsgKeysE (Γ := Γ)).cost ≤ 100 := by
  rw [expr_cost_eq_astW pqPrimIface]
  auto_ast

theorem cost_widenB_8184_8 {Γ : List PT} (x : Expr pqxdhOps Γ (B 8184)) :
    (widenB 8184 8 x).cost = x.cost + 8192 :=
  rfl

theorem bumpSendCountIfSE_cost {Γ : List PT} (arm : Expr pqxdhOps Γ intArmStateTy) :
    (bumpSendCountIfSE arm).cost ≤ arm.cost + 40 := by
  rw [expr_cost_eq_astW pqPrimIface, expr_cost_eq_astW pqPrimIface arm]
  auto_ast

theorem addNonB2IfSBAtomicE_cost {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ intArmAtomicTy) (rkE : Expr pqAtomicOps Γ (PB 32)) :
    (addNonB2IfSBAtomicE armE rkE).cost ≤ armE.cost + rkE.cost + 70 := by
  unfold addNonB2IfSBAtomicE
  simp only [liftExpr2, ReductionDsl.Expr.cost, exprRename_cost]
  have h : (mapExpr
      (addNonB2IfSBE (Γ := [intArmStateTy, B 32]) (.var .zero) (.var (.succ .zero)))).cost ≤ 65 := by
    decide
  omega

theorem addNonB2IfSBAtomicE_size {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ intArmAtomicTy) (rkE : Expr pqAtomicOps Γ (PB 32)) :
    (addNonB2IfSBAtomicE armE rkE).size ≤ armE.size + rkE.size + 70 := by
  unfold addNonB2IfSBAtomicE
  simp only [liftExpr2, ReductionDsl.Expr.size, exprRename_size, mapExpr_size]
  have h : (addNonB2IfSBE (Γ := [intArmStateTy, B 32]) (.var .zero) (.var (.succ .zero))).size +
      exprLitSize (addNonB2IfSBE (Γ := [intArmStateTy, B 32]) (.var .zero) (.var (.succ .zero))) ≤ 65 := by
    decide
  omega

theorem emptyRoBothAvlE_size_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).size ≤ 500 :=
  PqAstSpecs.emptyRoBothAvlE_size_le

theorem ofBudget_bits_K_cap_le (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ b.q_total + 3 :=
  PqAstSpecs.ofBudget_bits_K_cap_le S b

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
  obtain ⟨hkon, hkro, _, hmdh, havl⟩ := ofBudget_size_bits_m5 S b
  have hMA : intArmMA S b ≤ b.q_total := Nat.min_le_left _ _
  have hMS : intArmMS S b ≤ b.q_total := Nat.min_le_left _ _
  have hMB : intArmMB S b ≤ b.q_total := Nat.min_le_left _ _
  exact ⟨hkon, hkro, hmdh, havl,
    PqAstSpecs.bits_le_bits_stepCostBudget S b (by omega),
    PqAstSpecs.bits_le_bits_stepCostBudget S b (by omega),
    PqAstSpecs.bits_le_bits_stepCostBudget S b (by omega),
    PqAstSpecs.bits_le_bits_stepCostBudget S b (by omega)⟩

theorem dummyMsgKeysE_size_le {Γ : List PT} :
    (dummyMsgKeysE (Γ := Γ)).size ≤ 30 ∧ exprLitSize (dummyMsgKeysE (Γ := Γ)) ≤ 5 := by
  constructor
  · rw [expr_size_eq_astM pqPrimIface]
    auto_ast
  · rw [expr_lit_eq_astM pqPrimIface]
    auto_ast

theorem bumpSendCountIfSE_size_le {Γ : List PT} (arm : Expr pqxdhOps Γ intArmStateTy) :
    (bumpSendCountIfSE arm).size ≤ arm.size + 40 ∧
    exprLitSize (bumpSendCountIfSE arm) = exprLitSize arm := by
  have hB1 : bits 1 = 1 := by decide
  simp [bumpSendCountIfSE, armSMk, armSSIdx, armSSendCount, armSNonB2, armSForged,
    eCaseSum, ReductionDsl.Expr.size, exprLitSize, v, hB1]

theorem hmEncPreC_size_le (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreC K a).size ≤ a.size + 500 + 2 * bits K ∧
    compLitSize (hmEncPreC K a) ≤ exprLitSize a + 30 := by
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface a]
    auto_ast
  · rw [expr_lit_eq_astM pqPrimIface a]
    exact (comp_lit_le_astM _).trans (by auto_ast)

theorem encPostC_size_le (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encContTy (B 32))) :
    (encPostC K a).size ≤ a.size + 500 + 2 * bits K ∧
    compLitSize (encPostC K a) ≤ exprLitSize a + 200 := by
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface a]
    auto_ast
  · rw [expr_lit_eq_astM pqPrimIface a]
    exact (comp_lit_le_astM _).trans (by auto_ast)

/-! ## Section 2: Exported Receive Schedule Cost, Query, and Size Bounds -/

section RecvSchedBounds

variable {Γ₁ Γ₂ Γ₃ Δ : List PT}

theorem m5IntARecvSchedC_cost_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).cost ≤
      355000 + K_on * 400 + K_ro * 550 := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem m5IntARecvSchedC_r64_eq (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem m5IntARecvSchedC_prim_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 5 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem m5IntARecvSchedC_size_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).size ≤
      2800 + 6 * bits K_on + 2 * bits K_ro ∧
    compLitSize (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)) ≤ 1000 := by
  constructor
  · rw [comp_size_eq_astM]
    auto_ast
  · exact (comp_lit_le_astM _).trans (by auto_ast)

theorem m5IntSRecvSchedC_cost_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).cost ≤
      55000 + K_on * 160 + K_ro * 630 := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem m5IntSRecvSchedC_r64_eq (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem m5IntSRecvSchedC_prim_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 5 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem m5IntSRecvSchedC_size_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).size ≤
      1600 + bits K_on + 3 * bits K_ro ∧
    compLitSize (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)) ≤ 250 := by
  constructor
  · rw [comp_size_eq_astM]
    auto_ast
  · exact (comp_lit_le_astM _).trans (by auto_ast)

theorem m5IntBRecvSchedC_cost_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).cost ≤
      195000 + K_on * 480 + K_ro * 630 := by
  rw [comp_cost_eq_astW]
  have _hLift := @astW_cost_liftPrimComp
  auto_ast

theorem m5IntBRecvSchedC_r64_eq (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).queries
      (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
  have hWs : sampR64W tlPrfHmac.hsmp = sampR64W (I := pqChalIface hmacPrfOracle) rfl :=
    funext sampR64W_tlPrfHmac
  rw [hWs, comp_queries_eq_astW]
  have _hLift := @astW_q_liftPrimComp_r64 hmacPrfOracle
  auto_ast

theorem m5IntBRecvSchedC_prim_le_w (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (w : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag → ℕ)
    (hw : w = _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight ∨
      ∀ g, w g = _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g) :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).queries w (fun _ => 0) ≤ 5 := by
  have hweq : w = chalIfacePrimQueryWeight := by
    rcases hw with rfl | h
    · rfl
    · exact funext h
  rw [hweq, comp_queries_eq_astW]
  have _hLift := @astW_q_liftPrimComp_chalPrim hmacPrfOracle
  auto_ast

theorem m5IntBRecvSchedC_size_le (K_on K_ro : ℕ) (mst : Var Γ₁ authM5StateTy)
    (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).size ≤
      2500 + 2 * bits K_on + 3 * bits K_ro ∧
    compLitSize (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)) ≤ 720 := by
  constructor
  · rw [comp_size_eq_astM]
    have _hLift := @astM_size_liftPrimComp
    auto_ast
  · refine (comp_lit_le_astM _).trans ?_
    have _hLift := @astM_lit_liftPrimComp
    auto_ast

end RecvSchedBounds

/-! ## Section 3: Shared `HmCsq`, Shadow-Sync, Send-Shell, and Recv-Body Factorings -/

/-- Bundled 5-metric upper bound (`cost`, `.random64`-free, primitive queries, `size`, `compLitSize`)
on a `pqPrfHmacIface` computation, shared across `AuthM5KIntCost` and `AuthM5KIntHCost`. -/
@[expose] def HmCsq {Γ : List PT} {r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ r)
    (C Q S0 L0 : ℕ) : Prop :=
  c.cost ≤ C ∧
  c.queries (fun _ => 0) (sampR64W (I := pqChalIface hmacPrfOracle) rfl) = 0 ∧
  c.queries chalIfacePrimQueryWeight (fun _ => 0) ≤ Q ∧
  c.size ≤ S0 ∧
  compLitSize c ≤ L0

/-- Monotonicity of `HmCsq` bounds. -/
theorem HmCsq.mono {Γ : List PT} {r : PT}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ r}
    {C Q S0 L0 C' Q' S0' L0' : ℕ}
    (h : HmCsq c C Q S0 L0) (hC : C ≤ C') (hQ : Q ≤ Q') (hS : S0 ≤ S0') (hL : L0 ≤ L0') :
    HmCsq c C' Q' S0' L0' :=
  ⟨h.1.trans hC, h.2.1, h.2.2.1.trans hQ, h.2.2.2.1.trans hS, h.2.2.2.2.trans hL⟩

/-- Lifts an `HmCsq` bound across a small `letV`/`Comp.letC` binding `.bind (.ret e) body`. -/
theorem HmCsq.letC {Γ : List PT} {t r : PT}
    {e : Expr pqxdhOps Γ t}
    {body : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (t :: Γ) r}
    {C Q S0 L0 : ℕ} (hb : HmCsq body C Q S0 L0)
    (hcE : e.cost ≤ 8 := by decide) (hsE : e.size ≤ 8 := by decide)
    (hlE : exprLitSize e = 0 := by decide) :
    HmCsq (.bind (.ret e) body) (C + 10) Q (S0 + 10) L0 := by
  obtain ⟨hC, hR, hQ, hS, hL⟩ := hb
  simp only [HmCsq, ReductionDsl.Comp.cost, ReductionDsl.Comp.queries, ReductionDsl.Comp.size, compLitSize, Nat.zero_add]
  exact ⟨by omega, hR, hQ, by omega, by omega⟩

/-- Lifts a `pqPrimIface` prefix `cPrep` and `HmCsq` continuation `k` across
`.bind (liftPrimComp cPrep) k`. -/
theorem HmCsq.bindLiftPrim {Γ : List PT} {a r : PT}
    {cPrep : Comp pqxdhOps pqPrimIface Γ a}
    {k : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) r}
    {cP qP sP lP cK qK sK lK : ℕ}
    (hcP : cPrep.cost ≤ cP)
    (hrP : cPrep.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0)
    (hqP : cPrep.queries (fun _ => 1) (fun _ => 0) ≤ qP)
    (hsP : cPrep.size ≤ sP) (hlP : compLitSize cPrep ≤ lP)
    (hk : HmCsq k cK qK sK lK) :
    HmCsq (.bind (liftPrimComp (C := hmacPrfOracle) cPrep) k)
      (cP + cK + 1) (qP + qK) (sP + sK + 1) (lP + lK) := by
  obtain ⟨hcK, hrK, hqK, hsK, hlK⟩ := hk
  simp only [HmCsq, ReductionDsl.Comp.cost, ReductionDsl.Comp.queries, ReductionDsl.Comp.size, compLitSize, cost_liftPrimComp,
    PqAstSpecs.liftPrimComp_queries, PqAstSpecs.liftPrimComp_size, PqAstSpecs.liftPrimComp_litSize,
    hrK, Nat.add_zero]
  exact ⟨by omega, hrP, Nat.add_le_add hqP hqK, by omega, by omega⟩

/-- Lifts `cond`, fallback `fb`, `pqPrimIface` prepare step `cPrep`, and continuation `k` across the
shared send-handler shell `.ite cond (.ret fb) (.bind (liftPrimComp cPrep) k)`. -/
theorem HmCsq.sendShell {Γ : List PT} {a r : PT}
    {cond : Expr pqxdhOps Γ .bool} {fb : Expr pqxdhOps Γ r}
    {cPrep : Comp pqxdhOps pqPrimIface Γ a}
    {k : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) r}
    {cP qP sP lP cK qK sK lK : ℕ}
    (hcC : cond.cost ≤ 10) (hsC : cond.size ≤ 10) (hlC : exprLitSize cond = 0)
    (hcP : cPrep.cost ≤ cP)
    (hrP : cPrep.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0)
    (hqP : cPrep.queries (fun _ => 1) (fun _ => 0) ≤ qP)
    (hsP : cPrep.size ≤ sP) (hlP : compLitSize cPrep ≤ lP)
    (hk : HmCsq k cK qK sK lK)
    (hcF : fb.cost ≤ 55 := by decide) (hsF : fb.size ≤ 55 := by decide)
    (hlF : exprLitSize fb = 0 := by decide) :
    HmCsq (.ite cond (.ret fb) (.bind (liftPrimComp (C := hmacPrfOracle) cPrep) k))
      (max 56 (cP + cK + 1) + 11) (qP + qK) (sP + sK + 69) (lP + lK) := by
  obtain ⟨hcB, hrB, hqB, hsB, hlB⟩ := HmCsq.bindLiftPrim hcP hrP hqP hsP hlP hk
  simp only [ReductionDsl.Comp.cost, ReductionDsl.Comp.queries, ReductionDsl.Comp.size, compLitSize] at hcB hrB hqB hsB hlB
  simp only [HmCsq, ReductionDsl.Comp.cost, ReductionDsl.Comp.queries, ReductionDsl.Comp.size, compLitSize, hlC, hlF, hrB, Nat.max_self]
  exact ⟨by omega, trivial, by omega, by omega, by omega⟩

/-- Transfers an `HmCsq` bound through `liftM5Comp1 tlPrfHmac` for a small projection argument. -/
theorem HmCsq.toLiftM5 {a r : PT} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r}
    {C Q S0 L0 : ℕ} (h : HmCsq c C Q S0 L0)
    (arg : Expr pqAtomicOps Γ (embedTy a))
    (hcA : arg.cost ≤ 10 := by simp [ReductionDsl.Expr.cost, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2])
    (hsA : arg.size ≤ 10 := by simp [ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2]) :
    (liftM5Comp1 tlPrfHmac c arg).cost ≤ 12 + 3 * C / 2 ∧
    (liftM5Comp1 tlPrfHmac c arg).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (liftM5Comp1 tlPrfHmac c arg).size ≤ 12 + 10 * S0 + L0 := by
  obtain ⟨hc, hr, hq, hs, hl⟩ := h
  have hWs : sampR64W tlPrfHmac.hsmp = sampR64W (I := pqChalIface hmacPrfOracle) rfl :=
    funext sampR64W_tlPrfHmac
  have hC := liftM5Comp1_cost_two_mul_le tlPrfHmac c arg
  have hQ := liftM5Comp1_queries_le tlPrfHmac chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight (fun g e => tlPrfHmac_primW g e) c arg
  have hS := liftM5Comp1_size_le tlPrfHmac tlPrfHmac_sizeLe c arg
  rw [hWs, hr] at hC
  refine ⟨by omega, ?_, hS.trans (by omega)⟩
  rw [samplerZeroQueryWeight_eq]
  exact hQ.trans hq

/-- Combined step-cost, primitive-query, and syntax-tree size bounds for the shared AVL
shadow-sync response tail used by `m5IntSendArmC`, `m5IntRecvArmC`, `m5IntSendArmHC`, and
`m5IntRecvArmHC`. -/
theorem m5IntSyncTail_csq (S : Setup) (cap : ℕ) {qTy : Ty pqAtomicSig} :
    let t : Comp pqAtomicOps pqPrfHmacIface
        [embedTy RSIntArm, qTy, intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy) :=
      ReductionDsl.Comp.bind (syncM5ShadowRespC (I := pqPrfHmacIface) cap (.fst .v0) (.snd (.fst .v2)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))
    t.cost ≤ 8500 * bits cap + 2065 ∧
    t.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    t.size ≤ 3880 + 4 * bits (avlHeightCap cap) := by
  have hC := syncM5ShadowRespC_cost_le (I := pqPrfHmacIface) cap
    (Γ := [embedTy RSIntArm, qTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
  have hS := syncM5ShadowRespC_size_le (I := pqPrfHmacIface) cap
    (Γ := [embedTy RSIntArm, qTy, intShadowStTy, (authCodec S).Q]) (.fst .v0) (.snd (.fst .v2))
  simp only [ReductionDsl.Comp.cost, ReductionDsl.Comp.queries, ReductionDsl.Comp.size, ReductionDsl.Expr.cost, ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2,
    syncM5ShadowRespC_queries_zero] at hC hS ⊢
  exact ⟨by omega, trivial, by omega⟩

/-- Combines an `HmCsq` leg bound with `liftM5Comp1` and the shared AVL shadow-sync response tail
for `m5IntSendArmC` and `m5IntRecvArmC`. -/
theorem HmCsq.toSyncArm (S : Setup) (cap : ℕ) {qTy : PT}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod authM5StateTy intArmStateTy) qTy] RSIntArm}
    {C Q S0 L0 : ℕ} (h : HmCsq c C Q S0 L0) :
    let arm : Comp pqAtomicOps pqPrfHmacIface [embedTy qTy, intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy) :=
      .bind (liftM5Comp1 tlPrfHmac c (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (.bind (syncM5ShadowRespC cap (.fst .v0) (.snd (.fst .v2)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))
    arm.cost ≤ 3 * C / 2 + 8500 * bits cap + 2080 ∧
    arm.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    arm.size ≤ 10 * S0 + L0 + 3895 + 4 * bits (avlHeightCap cap) := by
  obtain ⟨hLC, hLQ, hLS⟩ := h.toLiftM5
    (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 :
      Expr pqAtomicOps [embedTy qTy, intShadowStTy, (authCodec S).Q] _)
  obtain ⟨hTC, hTQ, hTS⟩ := m5IntSyncTail_csq S cap (qTy := embedTy qTy)
  dsimp only [ReductionDsl.Comp.cost, ReductionDsl.Comp.queries, ReductionDsl.Comp.size]
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add hLC hTC) _).trans (by omega),
    (Nat.add_le_add hLQ (le_of_eq hTQ)).trans (by omega),
    (Nat.add_le_add_right (Nat.add_le_add hLS hTS) _).trans (by omega)⟩

/-- Shared post-prepare 3-arm receive continuation (`caseOptV` + 3-arm schedule + `finishAuthM5RecvKC`),
definitionally matching the continuations of `m5IntRecvKC` and `m5IntRecvHC`. -/
abbrev m5IntRecvCont (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (arm : Var Γ₂ intArmStateTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      (.opt preparedM5RecvTy :: Δ) RSIntArm :=
  caseOptV (v (.zero : Var (.opt preparedM5RecvTy :: Δ) _))
    (.ret (.pair (.pair aNone (v mst)) (v arm))) fun p =>
  bindV (caseSumV (v arm)
      (fun aSt =>
        bindV (liftPrimComp (m5IntARecvSchedC F.K_on F.K_ro mst p aSt)) fun r =>
        .ret (.pair (.fst (v r)) (.inl (.snd (v r)))))
      (fun sb => caseSumV (v sb)
        (fun sSt =>
          bindV (liftPrimComp (m5IntSRecvSchedC F.K_on F.K_ro mst p sSt)) fun r =>
          .ret (.pair (.fst (v r)) (.inr (.inl (.snd (v r))))))
        (fun bSt =>
          bindV (m5IntBRecvSchedC F.K_on F.K_ro mst p bSt) fun r =>
          .ret (.pair (.fst (v r)) (.inr (.inr (.snd (v r)))))))) fun schedArm =>
  letV (pmrTag (v p)) fun fTag =>
  bindV (liftPrimComp (finishAuthM5RecvKC false S F.K_on fTag (.fst (v schedArm)))) fun rsm =>
  .ret (.pair (v rsm) (.snd (v schedArm)))

private theorem m5IntRecvCont_cq (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (arm : Var Γ₂ intArmStateTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5IntRecvCont S F (Δ := Δ) mst arm).cost ≤
      355990 + 530 * F.K_on + 20100 * min F.K_on S.N_dh + 630 * F.K_ro ∧
    (m5IntRecvCont S F (Δ := Δ) mst arm).queries
      (fun _ => 0) (sampR64W (I := pqChalIface hmacPrfOracle) rfl) = 0 ∧
    (m5IntRecvCont S F (Δ := Δ) mst arm).queries chalIfacePrimQueryWeight (fun _ => 0) ≤
      12 * min F.K_on S.N_dh + 5 := by
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [comp_cost_eq_astW]
    have _hLift := @astW_cost_liftPrimComp
    have _hFin := fun {Γ₁ Δ} (tag : Var Γ₁ _) (sr : Expr pqxdhOps Δ _) [Ext Γ₁ Δ] =>
      le_of_eq_of_le (comp_cost_eq_astW _).symm
        ((finishAuthM5RecvKC_cost_le false S F.K_on tag sr).trans_eq
          (by rw [expr_cost_eq_astW pqPrimIface sr]))
    auto_ast
  · rw [comp_queries_eq_astW]
    have _hLift := @astW_q_liftPrimComp_r64 hmacPrfOracle
    have _hFin := fun {Γ₁ Δ} (tag : Var Γ₁ _) (sr : Expr pqxdhOps Δ _) [Ext Γ₁ Δ] =>
      (comp_queries_eq_astW _ _ _).symm.trans (finishAuthM5RecvKC_r64_eq false S F.K_on tag sr)
    auto_ast
  · rw [comp_queries_eq_astW]
    have _hLift := @astW_q_liftPrimComp_chalPrim hmacPrfOracle
    have _hFin := fun {Γ₁ Δ} (tag : Var Γ₁ _) (sr : Expr pqxdhOps Δ _) [Ext Γ₁ Δ] =>
      le_of_eq_of_le (comp_queries_eq_astW primW primWS _).symm
        (finishAuthM5RecvKC_prim_le false S F.K_on tag sr)
    auto_ast

private theorem m5IntRecvCont_size (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (arm : Var Γ₂ intArmStateTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5IntRecvCont S F (Δ := Δ) mst arm).size ≤
      9290 + 11 * bits F.K_on + 6 * bits (min F.K_on S.N_dh) + 8 * bits F.K_ro ∧
    compLitSize (m5IntRecvCont S F (Δ := Δ) mst arm) ≤ 2050 := by
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  constructor
  · rw [comp_size_eq_astM]
    have _hLift := @astM_size_liftPrimComp
    have _hFin := fun {Γ₁ Δ} (tag : Var Γ₁ _) (sr : Expr pqxdhOps Δ _) [Ext Γ₁ Δ] =>
      le_of_eq_of_le (comp_size_eq_astM _).symm
        ((finishAuthM5RecvKC_size_le false S F.K_on tag sr).1.trans_eq
          (by rw [expr_size_eq_astM pqPrimIface sr]))
    auto_ast
  · refine (comp_lit_le_astM _).trans ?_
    have _hLift := @astM_lit_liftPrimComp
    have _hFin : ∀ {Γ₁ Δ : List PT}
        (tag : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy)
        (sr : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ],
        astCompM (litSpec pqPrimIface) (finishAuthM5RecvKC false S F.K_on tag sr) ≤
          astExprM (litSpec pqPrimIface) sr + 20 := by
      intro _ _ tag sr _
      unfold finishAuthM5RecvKC
      simp only [Bool.false_eq_true, ↓reduceIte]
      auto_ast
    auto_ast

/-- Shared 5-metric `HmCsq` bound for `.bind (liftPrimComp cPrep) (m5IntRecvCont S F mst arm)`,
reused by both `m5IntRecvKC` (`AuthM5KIntCost`) and `m5IntRecvHC` (`AuthM5KIntHCost`). -/
theorem m5IntRecvBody_hmCsq (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (arm : Var Γ₂ intArmStateTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (cPrep : Comp pqxdhOps pqPrimIface Δ (.opt preparedM5RecvTy))
    {cP qP sP lP : ℕ}
    (hcP : cPrep.cost ≤ cP)
    (hrP : cPrep.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0)
    (hqP : cPrep.queries (fun _ => 1) (fun _ => 0) ≤ qP)
    (hsP : cPrep.size ≤ sP) (hlP : compLitSize cPrep ≤ lP) :
    HmCsq (.bind (liftPrimComp (C := hmacPrfOracle) cPrep) (m5IntRecvCont S F (Δ := Δ) mst arm))
      (cP + 356000 + 530 * F.K_on + 20100 * min F.K_on S.N_dh + 630 * F.K_ro)
      (qP + 12 * min F.K_on S.N_dh + 5)
      (sP + 9300 + 11 * bits F.K_on + 6 * bits (min F.K_on S.N_dh) + 8 * bits F.K_ro)
      (lP + 2050) := by
  obtain ⟨hc, hr, hq⟩ := m5IntRecvCont_cq S F (Δ := Δ) mst arm
  obtain ⟨hs, hl⟩ := m5IntRecvCont_size S F (Δ := Δ) mst arm
  exact (HmCsq.bindLiftPrim hcP hrP hqP hsP hlP ⟨hc, hr, hq, hs, hl⟩).mono
    (by omega) (by omega) (by omega) (by omega)

/-! ## Section 4: Atomic Component Bounds (`prfHmacM5{Init,Handle,Finish}C`) -/

theorem prfHmacM5InitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitC S b).cost ≤ 800 + 9 * Nat.log 2 S.N_sess_tot := by
  have hLog : ∀ {x : ℕ}, x ≤ 2 * S.N_sess_tot → Nat.log 2 x ≤ Nat.log 2 S.N_sess_tot + 1 := by
    intro x hx
    rcases Nat.eq_zero_or_pos S.N_sess_tot with h0 | hy
    · have : x = 0 := by omega
      subst this
      simp
    · exact (Nat.log_mono_right (by omega : x ≤ S.N_sess_tot * 2)).trans_eq
        (Nat.log_mul_base (by decide) (by omega))
  have hMA : intArmMA S b ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hMS : intArmMS S b ≤ S.N_send_tot := Nat.min_le_right _ _
  have hMB : intArmMB S b ≤ S.N_recv_tot := Nat.min_le_right _ _
  have hSum : S.N_send_tot + S.N_recv_tot = S.N_sess_tot := rfl
  have _hlA : Nat.log 2 (intArmMA S b) ≤ Nat.log 2 S.N_sess_tot + 1 := hLog (by omega)
  have _hlS : Nat.log 2 (intArmMS S b) ≤ Nat.log 2 S.N_sess_tot + 1 := hLog (by omega)
  have _hlAS : Nat.log 2 (intArmMA S b + intArmMS S b) ≤ Nat.log 2 S.N_sess_tot + 1 := hLog (by omega)
  have _hbAll : bits (intArmMA S b + intArmMS S b + intArmMB S b) ≤ Nat.log 2 S.N_sess_tot + 2 := by
    have := hLog (x := intArmMA S b + intArmMS S b + intArmMB S b) (by omega)
    unfold bits
    omega
  have hc : (m5IntInitLegC S b).cost ≤ 120 + 6 * Nat.log 2 S.N_sess_tot := by
    rw [comp_cost_eq_astW]
    auto_ast
  have hr : (m5IntInitLegC S b).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
    rw [comp_queries_eq_astW]
    auto_ast
  have hm := mapComp_cost_two_mul_le tlPrfHmac (m5IntInitLegC S b)
  have hm' : (mapComp tlPrfHmac (m5IntInitLegC S b)).cost ≤ 180 + 9 * Nat.log 2 S.N_sess_tot := by
    omega
  have he := PqAstSpecs.emptyRoBothAvlE_cost_le
    (Γ := [embedTy (.prod .unit (.prod authM5StateTy intArmStateTy)), .unit])
  dsimp only [prfHmacM5InitC]
  simp only [ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, ReductionDsl.Expr.v0]
  exact (Nat.add_le_add_right (Nat.add_le_add hm' (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left he _) _) _) _) _)) _).trans (by omega)

theorem prfHmacM5InitC_queries_prim (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have hq : (m5IntInitLegC S b).queries chalPrimW (chalWS (C := hmacPrfOracle)) = 0 := by
    rw [comp_queries_eq_astW]
    auto_ast
  have hm := mapComp_queries_le tlPrfHmac chalPrimW (chalWS (C := hmacPrfOracle))
    authChalIfacePrimQueryWeight tlPrfHmac_chalPrimW (m5IntInitLegC S b)
  apply Nat.eq_zero_of_le_zero
  dsimp only [prfHmacM5InitC]
  simp only [ReductionDsl.Comp.queries, Nat.add_zero]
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
  have hL := liftM5PrimChal1_cost_two_mul_le tlPrfHmac leg
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _)
  have hc' : leg.cost ≤ C + 8 := by
    dsimp only [leg, letV]
    simp only [cost_letC, ReductionDsl.Expr.cost]
    omega
  have hr' : leg.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) ≤ R := by
    dsimp only [leg, letV]
    rw [queries_letC, queries_letC]
    exact hr
  have hL2 : 2 * (liftM5PrimChal1 tlPrfHmac leg
      (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _)).cost ≤
      3 * C + 78 * R + 40 := by
    simp only [ReductionDsl.Expr.cost, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1] at hL ⊢
    omega
  dsimp only [m5IntBaseArmC]
  simp only [ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2]
  rw [Nat.mul_add, Nat.mul_add]
  exact (Nat.add_le_add_right (Nat.add_le_add_right hL2 _) _).trans (by omega)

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
  have hL := liftM5PrimChal1_queries_le tlPrfHmac chalPrimW (chalWS (C := hmacPrfOracle))
    authChalIfacePrimQueryWeight tlPrfHmac_chalPrimW leg
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _)
  have hq' : leg.queries primW primWS ≤ Q := by
    dsimp only [leg, letV]
    rw [queries_letC, queries_letC]
    exact hq
  dsimp only [m5IntBaseArmC]
  simp only [ReductionDsl.Comp.queries, Nat.add_zero]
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
  have hL := liftM5PrimChal1_size_le tlPrfHmac tlPrfHmac_sizeLe leg
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: intShadowStTy :: Γ) _)
  have hs' : leg.size ≤ S0 + 10 := by
    dsimp only [leg, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
    simp only [ReductionDsl.Comp.size, ReductionDsl.Expr.size]
    omega
  have hl' : compLitSize leg ≤ L0 := by
    dsimp only [leg, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
    simp only [compLitSize, exprLitSize]
    omega
  dsimp only [m5IntBaseArmC]
  simp only [ReductionDsl.Comp.size, ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2] at hL ⊢
  exact (Nat.add_le_add_right (Nat.add_le_add_right hL _) _).trans (by omega)

/-- Bundled step-cost bounds for the five shared `m5IntBaseArmC` handlers (`initPrin`, `corruptIK`,
`genSPK`, `genOPK`, `registerKey`), reused by both `AuthM5KIntCost` and `AuthM5KIntHCost`. -/
theorem m5IntBaseArms_cost_le (S : Setup) (F : AuthKindFuels) :
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst u => m5InitPrin1KeyB false F.K_on mst u)).cost ≤ 1000 + 30 * F.K_on ∧
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst u => m5CorruptB false F.K_on mst u)).cost ≤ 1000 + 90 * F.K_on ∧
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenSpkB false F.K_on mst x)).cost ≤ 18200 + 60 * F.K_on ∧
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst x => m5GenOpkB false F.K_on mst x)).cost ≤ 1000 + 60 * F.K_on ∧
    (m5IntBaseArmC S (Γ := [(authCodec S).Q])
      (fun mst sk => m5RegisterB false mst sk)).cost ≤ 1000 := by
  have hc1 := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q]) (fun mst u => m5InitPrin1KeyB false F.K_on mst u)
    (m5InitPrin1KeyB_cost_le false F.K_on _ _) (le_of_eq (m5InitPrin1KeyB_r64_eq false F.K_on _ _))
  have hc2 := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q]) (fun mst u => m5CorruptB false F.K_on mst u)
    (m5CorruptB_cost_le false F.K_on _ _) (le_of_eq (m5CorruptB_r64_eq false F.K_on _ _))
  have hc3 := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q]) (fun mst x => m5GenSpkB false F.K_on mst x)
    (m5GenSpkB_cost_le false F.K_on _ _) (m5GenSpkB_r64_le false F.K_on _ _)
  have hc4 := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q]) (fun mst x => m5GenOpkB false F.K_on mst x)
    (m5GenOpkB_cost_le false F.K_on _ _) (le_of_eq (m5GenOpkB_r64_eq false F.K_on _ _))
  have hc5 := m5IntBaseArmC_cost_le S (Γ := [(authCodec S).Q]) (fun mst sk => m5RegisterB false mst sk)
    (m5RegisterB_cost_le false _ _) (le_of_eq (m5RegisterB_r64_eq false _ _))
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem m5IntRoArm_cost_le (S : Setup) (F : AuthKindFuels) :
    (ReductionDsl.Comp.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).cost ≤
      4420 * bits F.K_cap + 1570 := by
  have hR := roM5ShadowArmC_cost_le aiPrfHmac false F.K_cap
    (Γ := [PB 192, intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0
  simp only [ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2] at hR ⊢
  exact (Nat.add_le_add_right (Nat.add_le_add_right hR _) _).trans (by omega)

theorem m5IntRoRootArm_cost_le (S : Setup) (F : AuthKindFuels) :
    (ReductionDsl.Comp.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).cost ≤
      4420 * bits F.K_cap + 1570 := by
  have hR := roRootM5ShadowArmC_cost_le aiPrfHmac false F.K_cap
    (Γ := [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0
  have hAdd := addNonB2IfSBAtomicE_cost
    (Γ := [.prod (authCodec S).R authM5ShadowStTy,
      .prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.snd .v2) (.fst .v1)
  have h1 := _root_.ReductionDsl.one_le_bits F.K_cap
  simp only [ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2] at hR hAdd ⊢
  exact (Nat.add_le_add_right (Nat.add_le_add hR (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hAdd _) _) _) _) _)) _).trans (by omega)

private theorem m5IntSendArmC_csq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendArmC S F opk).cost ≤
      624000 + 155100 * F.K_on + 2850 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2070) ∧
    (m5IntSendArmC S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 * min F.K_on S.N_dh + 18 ∧
    (m5IntSendArmC S F opk).size ≤
      132500 + 120 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  have hLeg : HmCsq (m5IntSendKC S F opk)
      (415000 + 103400 * F.K_on + 1900 * min F.K_on S.N_dh + 550 * F.K_ro)
      (20 * min F.K_on S.N_dh + 18)
      (12700 + 12 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
      1070 := by
    unfold m5IntSendKC
    refine (HmCsq.letC (HmCsq.letC (HmCsq.letC (HmCsq.letC
      (HmCsq.sendShell
        (cP := 35001 + F.K_on * 3600 + min F.K_on S.N_dh * 1900 + F.K_ro * 550)
        (sP := 1351 + 8 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
        (lP := 100)
        (cK := 379000 + 99800 * F.K_on) (qK := 5)
        (sK := 11200 + 4 * bits F.K_on) (lK := 970)
        (by cases opk <;> decide)
        (by cases opk <;> decide)
        (by cases opk <;> decide)
        (prepareAuthM5SendKC_cost_le false S F.K_on F.K_ro opk (.bool false) _ _)
        (prepareAuthM5SendKC_r64_eq false S F.K_on F.K_ro opk (.bool false) _ _)
        (prepareAuthM5SendKC_prim_le false S F.K_on F.K_ro opk (.bool false) _ _)
        (prepareAuthM5SendKC_size_le false S F.K_on F.K_ro opk (.bool false) _ _).1
        (prepareAuthM5SendKC_size_le false S F.K_on F.K_ro opk (.bool false) _ _).2
        ?_))))).mono (by omega) (by omega) (by omega) (by omega)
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
  obtain ⟨hC, hQ, hS⟩ := hLeg.toSyncArm S F.K_cap
  exact ⟨hC.trans (by omega), hQ, hS.trans (by omega)⟩

private theorem m5IntRecvArmC_csq (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvArmC S F opk).cost ≤
      593000 + 1200 * F.K_on + 42300 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2070) ∧
    (m5IntRecvArmC S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * min F.K_on S.N_dh + 16 ∧
    (m5IntRecvArmC S F opk).size ≤
      115000 + 190 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  have hLeg : HmCsq (m5IntRecvKC S F opk)
      (395000 + 800 * F.K_on + 28200 * min F.K_on S.N_dh + 630 * F.K_ro)
      (26 * min F.K_on S.N_dh + 16)
      (10800 + 19 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 8 * bits F.K_ro)
      2200 := by
    unfold m5IntRecvKC
    exact (HmCsq.letC (HmCsq.letC (HmCsq.letC
      (m5IntRecvBody_hmCsq S F _ _ _
        (prepareAuthM5RecvKC_cost_le false S F.K_on opk _ _)
        (prepareAuthM5RecvKC_r64_eq false S F.K_on opk _ _)
        (prepareAuthM5RecvKC_prim_le false S F.K_on opk _ _)
        (prepareAuthM5RecvKC_size_le false S F.K_on opk _ _).1
        (prepareAuthM5RecvKC_size_le false S F.K_on opk _ _).2)))).mono
      (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hC, hQ, hS⟩ := hLeg.toSyncArm S F.K_cap
  exact ⟨hC.trans (by omega), hQ, hS.trans (by omega)⟩

theorem prfHmacM5HandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacM5HandleC S F).cost ≤
      625000 + 155100 * F.K_on + 42300 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2095) := by
  obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := m5IntBaseArms_cost_le S F
  unfold prfHmacM5HandleC
  refine le_trans (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _
    (B := 625000 + 155100 * F.K_on + 42300 * min F.K_on S.N_dh + 945 * F.K_ro +
      (8500 * bits F.K_cap + 2070))
    (hB1.trans (by omega)) (hB2.trans (by omega)) (hB3.trans (by omega)) (hB4.trans (by omega))
    ((m5IntSendArmC_csq S F true).1.trans (by omega))
    ((m5IntSendArmC_csq S F false).1.trans (by omega))
    ((m5IntRecvArmC_csq S F true).1.trans (by omega))
    ((m5IntRecvArmC_csq S F false).1.trans (by omega))
    ((m5IntRoArm_cost_le S F).trans (by omega)) ((m5IntRoRootArm_cost_le S F).trans (by omega))
    (by
      simp only [aNoneAtomicE, ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, ReductionDsl.Expr.v1]
      omega)
    (hB5.trans (by omega))) ?_
  simp only [ReductionDsl.Expr.cost]
  omega

theorem prfHmacM5HandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : intShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (prfHmacM5HandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      625000 + 155100 * F.K_on + 42300 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2095) := by
  let _ := hk
  exact (ReductionDsl.Comp.costAt_le_cost _ _).trans (prfHmacM5HandleC_cost_le S F)

theorem prfHmacM5HandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : intShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (prfHmacM5HandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 := by
  unfold prfHmacM5HandleC
  exact le_trans (dispatchAuthQ_v1_costAt_kind1_le
    _ _ _ _ _ _ _ _ _ _ _ _ s q .nil (B₁ := 4420 * bits F.K_cap + 1570) hk
    (m5IntRoArm_cost_le S F) (m5IntRoRootArm_cost_le S F)) (by omega)

theorem prfHmacM5HandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacM5HandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * S.N_dh + 20 := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  unfold prfHmacM5HandleC
  refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((m5IntBaseArmC_queries_le S _ (m5InitPrin1KeyB_prim_le false F.K_on _ _)).trans (by omega))
    ((m5IntBaseArmC_queries_le S (fun mst u => m5CorruptB false F.K_on mst u) (Q := 0)
      (le_of_eq (m5CorruptB_prim_eq false F.K_on _ _))).trans (by omega))
    ((m5IntBaseArmC_queries_le S _ (m5GenSpkB_prim_le false F.K_on _ _)).trans (by omega))
    ((m5IntBaseArmC_queries_le S _ (m5GenOpkB_prim_le false F.K_on _ _)).trans (by omega))
    ((m5IntSendArmC_csq S F true).2.1.trans (by omega))
    ((m5IntSendArmC_csq S F false).2.1.trans (by omega))
    ((m5IntRecvArmC_csq S F true).2.1.trans (by omega))
    ((m5IntRecvArmC_csq S F false).2.1.trans (by omega)) ?_ ?_
    (by
      simp only [ReductionDsl.Comp.queries]
      omega)
    ((m5IntBaseArmC_queries_le S _ (m5RegisterB_prim_le false _ _)).trans (by omega))
  · simp only [ReductionDsl.Comp.queries, Nat.add_zero]
    exact (le_of_eq (roM5ShadowArmC_queries_zero aiPrfHmac false authChalIfacePrimQueryWeight F.K_cap
      (Γ := [PB 192, intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0)).trans (Nat.zero_le _)
  · simp only [ReductionDsl.Comp.queries, Nat.add_zero]
    exact (le_of_eq (roRootM5ShadowArmC_queries_zero aiPrfHmac false authChalIfacePrimQueryWeight F.K_cap
      (Γ := [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0)).trans (Nat.zero_le _)

theorem prfHmacM5FinishC_cost_le (F : AuthKindFuels) :
    (prfHmacM5FinishC F).cost ≤ 200 + 37500 * F.K_on + 149243 * F.K_on ^ 2 := by
  have hL : 2 * (prfHmacM5FinishC F).cost ≤
      2 * (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).cost + 4 +
      3 * (m5IntFinishLegC F.K_on).cost +
      78 * (m5IntFinishLegC F.K_on).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) :=
    liftM5Comp1_cost_two_mul_le tlPrfHmac (m5IntFinishLegC F.K_on)
      (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _)
  have hc : (m5IntFinishLegC F.K_on).cost ≤ 80 + F.K_on * 25000 + F.K_on ^ 2 * 99495 := by
    have hA : (m5IntAFinishC F.K_on (Δ := [armAStTy, intArmStateTy]) (.var .zero)).cost ≤
        71 + F.K_on * 25000 + F.K_on ^ 2 * 99495 := by
      simp only [m5IntAFinishC, letV, bindV, mapMV, eMap, eAny, dedupE_cost, pendHitE_cost,
        natLt, armAJt, armAMuSt, muPend, muBad, cost_letC, cost_sampleChal, cost_queryHmacEval,
        cost_boolOr, SignalPqxdh.LegacyCosted.PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost,
        ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, PNat.val_ofNat]
      simp (discharger :=
        clear * -
        omega) only [Nat.max_eq_right]
      nlinarith
    simp only [m5IntFinishLegC, caseSumV, armSForged, armBForged, v, SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
      ReductionDsl.Comp.cost, ReductionDsl.Expr.cost] at hA ⊢
    omega
  have hr : (m5IntFinishLegC F.K_on).queries (fun _ => 0) (sampR64W tlPrfHmac.hsmp) = 0 := by
    rw [comp_queries_eq_astW]
    auto_ast
  have hArg : (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).cost = 2 := rfl
  omega

theorem prfHmacM5FinishC_queries_prim (F : AuthKindFuels) :
    (prfHmacM5FinishC F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have hL : (prfHmacM5FinishC F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      (m5IntFinishLegC F.K_on).queries chalPrimW (chalWS (C := hmacPrfOracle)) :=
    liftM5Comp1_queries_le tlPrfHmac chalPrimW (chalWS (C := hmacPrfOracle))
      authChalIfacePrimQueryWeight tlPrfHmac_chalPrimW (m5IntFinishLegC F.K_on)
      (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _)
  have hq : (m5IntFinishLegC F.K_on).queries chalPrimW (chalWS (C := hmacPrfOracle)) = 0 := by
    rw [comp_queries_eq_astW]
    auto_ast
  exact Nat.eq_zero_of_le_zero (hL.trans (le_of_eq hq))

/-! ## Section 5: Exported Program Bounds & Shared `Prog`/`ProgH` Closers -/

theorem stepCostBudget_ge_floor (S : Setup) (b : QueryBudget) :
    498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot ≤
      stepCostBudget S b :=
  le_trans (Nat.le_add_right _ _) (stepCostBudget_ge_lead S b)

/-- Shared closer proving `P.totalCost b.q_total ≤ stepCostBudget S b` for any `prfHmacM5`
reduction (`prfHmacM5_1KeyKindProg` or `prfHmacM5_1KeyKindProgH`) meeting the shared init,
handle, and finish step-cost envelopes. -/
theorem m5IntProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget)
    (P : CostedReduction pqAtomicOps pqPrfHmacIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool)
    (hInit : P.init.cost ≤ 815 + 9 * Nat.log 2 S.N_sess_tot)
    (hHandle0 : P.handle.cost ≤
      625500 + 155100 * (AuthKindFuels.ofBudget S b).K_on +
        42450 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        945 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100))
    (hFinish0 : P.finish.cost ≤
      210 + 37500 * (AuthKindFuels.ofBudget S b).K_on +
        149243 * (AuthKindFuels.ofBudget S b).K_on ^ 2) :
    P.totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [ReductionDsl.CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hStep : P.handle.cost + 32 ≤
      653500 + 174300 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * (P.handle.cost + 32) ≤
      653500 * b.q_total + 174300 * b.q_total ^ 2 +
        32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * (P.handle.cost + 32)
      _ ≤ b.q_total * (653500 + 174300 * b.q_total + 32768 * min b.q_total S.N_dh) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 653500 * b.q_total + 174300 * b.q_total ^ 2 +
            32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  clear hHandle0 hStep hKro hKdh hMdQ hCap hCodec
  refine le_trans ?_ (stepCostBudget_ge_floor S b)
  omega

/-- Shared closer proving `P.totalQueries ... b.q_total ≤ primQueryBudget S b` for any `prfHmacM5`
reduction (`prfHmacM5_1KeyKindProg` or `prfHmacM5_1KeyKindProgH`). -/
theorem m5IntProg_q_prim (S : Setup) (b : QueryBudget)
    (P : CostedReduction pqAtomicOps pqPrfHmacIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool)
    (hI : P.init.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0)
    (hH : P.handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 26 * S.N_dh + 35)
    (hF : P.finish.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0) :
    P.totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  dsimp only [ReductionDsl.CostedReduction.totalQueries]
  unfold primQueryBudget
  nlinarith

/-- Shared closer proving `CostBoundedByKind` against `stepCostBudgetSplit` for any `prfHmacM5`
reduction (`prfHmacM5_1KeyKindProg` or `prfHmacM5_1KeyKindProgH`) meeting the shared init,
finish, kind-0, and kind-1 step-cost envelopes. -/
theorem m5IntProg_costByKind (S : Setup) (b : QueryBudget)
    (P : CostedReduction pqAtomicOps pqPrfHmacIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool)
    (hInit : P.init.cost ≤ 815 + 9 * Nat.log 2 S.N_sess_tot)
    (hFin : P.finish.cost ≤
      210 + 37500 * (AuthKindFuels.ofBudget S b).K_on +
        149243 * (AuthKindFuels.ofBudget S b).K_on ^ 2)
    (hK0 : ∀ s q, authQueryKind q = 0 →
      P.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        625500 + 155100 * (AuthKindFuels.ofBudget S b).K_on +
          42450 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
          945 * (AuthKindFuels.ofBudget S b).K_ro +
          (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100))
    (hK1 : ∀ s q, authQueryKind q = 1 →
      P.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1670) :
    P.CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine costBoundedByKind_fin2_of_armCosts P authQueryKind (authKindCounts b) hK0 hK1 ?_
  set F := AuthKindFuels.ofBudget S b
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
  have hUCost : pqPrfHmacIface.uCost = 1 := rfl
  rw [hQ0, hQ1, hCodec, hUCost, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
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
  change P.init.cost + _ + _ + P.finish.cost ≤
    498016 * (F.M_on + 1) * (F.M_on + 1) +
      2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      2 ^ 13 * F.M_off * F.M_on +
      2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  nlinarith

theorem prfHmacM5_1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  m5IntProg_totalCost_le_stepCostBudget S b (prfHmacM5_1KeyKindProg S b)
    ((prfHmacM5InitC_cost_le S b).trans (by omega))
    ((prfHmacM5HandleC_cost_le S (AuthKindFuels.ofBudget S b)).trans (by omega))
    ((prfHmacM5FinishC_cost_le (AuthKindFuels.ofBudget S b)).trans (by omega))

theorem prfHmacM5_1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
  m5IntProg_q_prim S b (prfHmacM5_1KeyKindProg S b) (prfHmacM5InitC_queries_prim S b)
    ((prfHmacM5HandleC_queries_prim_le S (AuthKindFuels.ofBudget S b)).trans (by omega))
    (prfHmacM5FinishC_queries_prim (AuthKindFuels.ofBudget S b))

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
    (ReductionDsl.Comp.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
      Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).size ≤
      2400 + 2 * bits (stepCostBudget S b) ∧
    (ReductionDsl.Comp.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))) :
      Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStTy)).size ≤
      2550 + 2 * bits (stepCostBudget S b) := by
  rcases ofBudget_int_size_bits S b with ⟨_, _, _, _, hbMA, hbMS, hbMAS, hbMAll⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hLegS : (m5IntInitLegC S b).size ≤
        200 + 3 * bits (intArmMA S b) + bits (intArmMS S b) +
          bits (intArmMA S b + intArmMS S b) + bits (intArmMA S b + intArmMS S b + intArmMB S b) := by
      have _h1 : Nat.log 2 (intArmMA S b) + 1 = bits (intArmMA S b) := rfl
      have _h2 : Nat.log 2 (intArmMS S b) + 1 = bits (intArmMS S b) := rfl
      have _h3 : Nat.log 2 (intArmMA S b + intArmMS S b) + 1 =
          bits (intArmMA S b + intArmMS S b) := rfl
      rw [comp_size_eq_astM]
      auto_ast
    have hLegL : compLitSize (m5IntInitLegC S b) ≤ 10 :=
      (comp_lit_le_astM _).trans (by auto_ast)
    have hM := mapComp_size_le tlPrfHmac tlPrfHmac_sizeLe (m5IntInitLegC S b)
    have hE := emptyRoBothAvlE_size_le
      (Γ := [embedTy (.prod .unit (.prod authM5StateTy intArmStateTy)), .unit])
    dsimp only [prfHmacM5InitC]
    simp only [ReductionDsl.Comp.size, ReductionDsl.Expr.size, ReductionDsl.Expr.v0]
    exact (Nat.add_le_add_right (Nat.add_le_add hM (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.add_le_add_left hE _) _) _) _) _)) _).trans (by omega)
  · have hLegS : (m5IntFinishLegC F.K_on).size ≤ 450 + 6 * bits F.K_on := by
      rw [comp_size_eq_astM]
      auto_ast
    have hLegL : compLitSize (m5IntFinishLegC F.K_on) ≤ 50 :=
      (comp_lit_le_astM _).trans (by auto_ast)
    have hL : (prfHmacM5FinishC F).size ≤
        (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).size + 2 +
        10 * (m5IntFinishLegC F.K_on).size + compLitSize (m5IntFinishLegC F.K_on) :=
      liftM5Comp1_size_le tlPrfHmac tlPrfHmac_sizeLe (m5IntFinishLegC F.K_on)
        (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _)
    have hArg : (.snd .v0 : Expr pqAtomicOps [intShadowStTy, .bool] _).size = 2 := rfl
    omega
  · exact (m5IntBaseArmC_size_le S _ (m5InitPrin1KeyB_size_le false F.K_on _ _).1
      (m5InitPrin1KeyB_size_le false F.K_on _ _).2).trans (by omega)
  · exact (m5IntBaseArmC_size_le S _ (m5CorruptB_size_le false F.K_on _ _).1
      (m5CorruptB_size_le false F.K_on _ _).2).trans (by omega)
  · exact (m5IntBaseArmC_size_le S _ (m5GenSpkB_size_le false F.K_on _ _).1
      (m5GenSpkB_size_le false F.K_on _ _).2).trans (by omega)
  · exact (m5IntBaseArmC_size_le S _ (m5GenOpkB_size_le false F.K_on _ _).1
      (m5GenOpkB_size_le false F.K_on _ _).2).trans (by omega)
  · exact (m5IntBaseArmC_size_le S _ (m5RegisterB_size_le false _ _).1
      (m5RegisterB_size_le false _ _).2).trans (by omega)
  · have h := roM5ShadowArmC_size_le aiPrfHmac false F.K_cap
      (Γ := [PB 192, intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0
    simp only [ReductionDsl.Comp.size, ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2] at h ⊢
    exact (Nat.add_le_add_right (Nat.add_le_add_right h _) _).trans (by omega)
  · have h := roRootM5ShadowArmC_size_le aiPrfHmac false F.K_cap
      (Γ := [.prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.fst .v1) .v0
    have hA := addNonB2IfSBAtomicE_size
      (Γ := [.prod (authCodec S).R authM5ShadowStTy,
        .prod (PB 32) (PB 32), intShadowStTy, (authCodec S).Q]) (.snd .v2) (.fst .v1)
    simp only [ReductionDsl.Comp.size, ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2] at h hA ⊢
    exact (Nat.add_le_add_right (Nat.add_le_add h (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hA _) _) _) _) _)) _).trans (by omega)

theorem prfHmacM5_1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_int_size_bits S b with ⟨hbOn, hbRo, hbMdh, hbAvl, _, _, _, _⟩
  set F := AuthKindFuels.ofBudget S b
  obtain ⟨hInit, hFin, hB1, hB2, hB3, hB4, hB12, hRo, hRoR⟩ :=
    m5IntShared_size_le S b F hbOn hbAvl
  have hHandle : (prfHmacM5HandleC S F).size ≤
      540000 + 1400 * bits (stepCostBudget S b) := by
    unfold prfHmacM5HandleC
    refine le_trans (dispatchAuthQ_size_le (I := pqPrfHmacIface)
      (.var (.succ .zero) : Expr pqAtomicOps [intShadowStTy, (authCodec S).Q] _)
      _ _ _ _ _ _ _ _ _ _ _ _) ?_
    have hS1 := (m5IntSendArmC_csq S F true).2.2
    have hS2 := (m5IntSendArmC_csq S F false).2.2
    have hR1 := (m5IntRecvArmC_csq S F true).2.2
    have hR2 := (m5IntRecvArmC_csq S F false).2.2
    have hRev : (ReductionDsl.Comp.ret (I := pqPrfHmacIface) (.pair aNoneAtomicE .v1) :
        Comp pqAtomicOps pqPrfHmacIface [.unit, intShadowStTy, (authCodec S).Q]
          (.prod (authCodec S).R intShadowStTy)).size = 5 := rfl
    rw [hRev]
    dsimp only [ReductionDsl.Expr.size]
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
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  m5IntProg_costByKind S b (prfHmacM5_1KeyKindProg S b)
    ((prfHmacM5InitC_cost_le S b).trans (by omega))
    ((prfHmacM5FinishC_cost_le (AuthKindFuels.ofBudget S b)).trans (by omega))
    (fun s q hk => (prfHmacM5HandleC_costAt_kind0_le S (AuthKindFuels.ofBudget S b) s q hk).trans (by omega))
    (fun s q hk => (prfHmacM5HandleC_costAt_kind1_le S (AuthKindFuels.ofBudget S b) s q hk).trans (by omega))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost
