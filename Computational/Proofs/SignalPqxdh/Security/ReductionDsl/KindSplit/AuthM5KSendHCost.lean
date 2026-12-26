/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.BoundsNative -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost, Query, and Size Bounds for Hoisted `ckSend` and `mkSend` (`AuthM5KSendHCost`)

Exports step-cost, `stepCostBudgetRAM`, `primQueryBudget`, and `reductionSizeBudget` bounds for
both hoisted send-side PRF reductions `prfCkSend1KeyKindProgH` and `prfMkSend1KeyKindProgH`,
plus the per-arm RO cost bounds consumed by `SplitCost1Cert` and `PqMFAuthM5Prf*`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost

open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift compLitSize embedTy sampR64W
  tlAuthPrim tlAuthPrim_primW tlAuthPrim_sizeLe tlPrfMk tlPrfMk_primW tlPrfMk_sizeLe)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy liftM5Comp1 m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  liftM5Comp1_cost_two_mul_le liftM5Comp1_queries_le liftM5Comp1_size_le m5CorruptB_cost_le
  m5CorruptB_prim_eq m5CorruptB_r64_eq m5CorruptB_size_le m5GenOpkB_cost_le m5GenOpkB_prim_le
  m5GenOpkB_r64_eq m5GenOpkB_size_le m5GenSpkB_cost_le m5GenSpkB_prim_le m5GenSpkB_r64_le
  m5GenSpkB_size_le m5InitPrin1KeyB_cost_le m5InitPrin1KeyB_prim_le m5InitPrin1KeyB_r64_eq
  m5InitPrin1KeyB_size_le m5RegisterB_cost_le m5RegisterB_prim_le m5RegisterB_r64_eq
  m5RegisterB_size_le syncM5ShadowRespC_cost_le syncM5ShadowRespC_queries_zero
  syncM5ShadowRespC_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  prepareAuthM5RecvHC prepareAuthM5SendHC shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost (
  prepareAuthM5RecvHC_cost_le prepareAuthM5RecvHC_prim_le prepareAuthM5RecvHC_r64_eq
  prepareAuthM5RecvHC_size_le prepareAuthM5SendHC_cost_le prepareAuthM5SendHC_prim_le
  prepareAuthM5SendHC_r64_eq prepareAuthM5SendHC_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckAtomMstE
  ckAtomRebuildShadowE ckSendArm_roQuery ckSendArm_roRootQuery ckSendBaseArmC ckSendShadowStTy
  mkSendArm_roQuery mkSendArm_roRootQuery mkSendBaseArmC mkSendShadowStTy syncCkSendShadowRespC
  syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost (
  ckSendArm_ro_bounds ckSendBaseArmC_bounds ckSendKindFinishC_bounds ckSendKindInitC_bounds
  mkSendArm_ro_bounds mkSendBaseArmC_bounds mkSendKindFinishC_bounds mkSendKindInitC_bounds
  syncCkSendShadowRespC_bounds syncMkSendShadowRespC_bounds)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (
  ckSendArm_recvH ckSendArm_sendH ckSendKindFinishCH ckSendKindHandleCH ckSendKindInitCH
  ckSendLegRecvHC ckSendLegSendHC mkSendArm_recvH mkSendArm_sendH mkSendKindFinishCH
  mkSendKindHandleCH mkSendKindInitCH mkSendLegRecvHC mkSendLegSendHC prfCkSend1KeyKindProgH
  prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost (
  shadowArmC_cost shadowArmC_queries shadowArmC_size shadowBindC_cost shadowBindC_queries
  shadowBindC_size shadowFstC_cost shadowFstC_queries shadowFstC_size shadowInitC_cost
  shadowInitC_queries shadowInitC_size)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  aNoneAtomicE_cost_le aNoneAtomicE_size_le astM_let2_guard_le astM_lit_liftPrimComp
  astM_size_liftPrimComp astW_cost_liftPrimComp astW_q_liftPrimComp_chalPrim
  astW_q_liftPrimComp_r64 bits_min_send_le_log_sess comp_cost_eq_astW comp_lit_le_astM
  comp_queries_eq_astW comp_size_eq_astM dslCostSpec dslSizeSpec litSpec ofBudget_bits_K_cap_le
  ofBudget_size_bits_m5 stepCostBudget_ge_lead)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM astCompW sqWeightSpec)
open _root_.ReductionDsl (Comp CostedReduction Expr Iface PB Ty Var bits pqAtomicOps pqAtomicSig
  reductionSizeBudget)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (chalIfacePrimQueryWeight pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authChalIfacePrimQueryWeight authPrimIfacePrimQueryWeight
  primQueryBudget samplerZeroQueryWeight stepCostBudget stepCostBudgetRAM)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT idealShadowTy primW primWS recvQTy
  sendQTy)

/-! ## Section 0: Shared Helper Lemmas -/

private theorem shadowBind_liftM5_bounds
    {ι : Type} {T : OracleSpec ι} {IL : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift IL A) (htl : tl.QuerySizeLe)
    (wL : IL.Tag → ℕ) (wsL : IL.smp.Samp → ℕ) (wA : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : IL.Tag) (e : Expr pqAtomicOps Γ (embedTy (IL.dom g))),
      (tl.mapQuery g e).queries wA (fun _ => 0) ≤ wL g)
    {argT σ0 out : Ty pqAtomicSig} {Γ₀ : List (Ty pqAtomicSig)} {a r : PT}
    (arm : Comp pqAtomicOps A.toIface (argT :: .prod σ0 shA :: Γ₀) (.prod out (.prod σ0 shA)))
    (leg : Comp pqxdhOps IL [a] (.prod r idealShadowTy))
    (eArg : Expr pqAtomicOps (argT :: σ0 :: shA :: Γ₀) (embedTy a))
    (post : Comp pqAtomicOps A.toIface (embedTy r :: argT :: σ0 :: Γ₀) (.prod out σ0))
    (hEq : arm = AuthShadowWrapH.shadowBindC (liftM5Comp1 tl leg eArg) post)
    {C Q Sz Lt BPost SzPost COut SzOut : ℕ}
    (hLegC : astCompW (dslCostSpec IL) leg ≤ C)
    (hLegR : astCompW (sqWeightSpec IL (sampR64W tl.hsmp) (fun _ => 0)) leg ≤ 0)
    (hLegQ : astCompW (sqWeightSpec IL wsL wL) leg ≤ Q)
    (hLegS : astCompM (dslSizeSpec IL) leg ≤ Sz)
    (hLegL : astCompM (litSpec IL) leg ≤ Lt)
    (hArg : eArg.cost ≤ 25 ∧ eArg.size ≤ 25)
    (hPost : post.cost ≤ BPost ∧
      post.queries wA samplerZeroQueryWeight = 0 ∧
      post.size ≤ SzPost)
    (hBound : (3 * C) / 2 + BPost + 50 ≤ COut ∧ 10 * Sz + Lt + SzPost + 50 ≤ SzOut) :
    arm.cost ≤ COut ∧
    arm.queries wA samplerZeroQueryWeight ≤ Q ∧
    arm.size ≤ SzOut := by
  rw [hEq]
  rcases hArg with ⟨hArgC, hArgS⟩
  rcases hPost with ⟨hPostC, hPostQ, hPostS⟩
  rcases hBound with ⟨hCout, hSout⟩
  rw [← comp_cost_eq_astW] at hLegC
  rw [← comp_queries_eq_astW] at hLegR hLegQ
  rw [← comp_size_eq_astM] at hLegS
  have hLL := (comp_lit_le_astM leg).trans hLegL
  have hlC := liftM5Comp1_cost_two_mul_le tl leg eArg
  have hlQ := liftM5Comp1_queries_le tl wL wsL wA hw leg eArg
  have hlS := liftM5Comp1_size_le tl htl leg eArg
  rw [Nat.eq_zero_of_le_zero hLegR] at hlC
  rw [shadowBindC_cost, shadowBindC_queries, shadowBindC_size]
  refine ⟨by omega, ?_, by omega⟩
  rw [hPostQ, Nat.add_zero]
  exact hlQ.trans hLegQ

private theorem m5SendH_prep_ast_blocks (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompW (dslCostSpec pqPrimIface)
        (prepareAuthM5SendHC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
        36001 + K_on * 3600 + min K_on S.N_dh * 1400 + K_ro * 550) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0))
        (prepareAuthM5SendHC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤ 0) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompW (sqWeightSpec pqPrimIface primWS primW)
        (prepareAuthM5SendHC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
        min K_on S.N_dh * 9 + 25) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompM (dslSizeSpec pqPrimIface)
        (prepareAuthM5SendHC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
        1501 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompM (litSpec pqPrimIface)
        (prepareAuthM5SendHC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤ 100) ∧
    (∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy),
      astCompW (dslCostSpec pqPrimIface) (prepareAuthM5RecvHC true S K_on opk mst x sh (Δ := Δ)) ≤
        34000 + K_on * 260 + min K_on S.N_dh * 8100) ∧
    (∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy),
      astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0))
        (prepareAuthM5RecvHC true S K_on opk mst x sh (Δ := Δ)) ≤ 0) ∧
    (∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy),
      astCompW (sqWeightSpec pqPrimIface primWS primW)
        (prepareAuthM5RecvHC true S K_on opk mst x sh (Δ := Δ)) ≤ min K_on S.N_dh * 11 + 11) ∧
    (∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy),
      astCompM (dslSizeSpec pqPrimIface) (prepareAuthM5RecvHC true S K_on opk mst x sh (Δ := Δ)) ≤
        2200 + 8 * bits K_on + 4 * bits (min K_on S.N_dh)) ∧
    (∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy),
      astCompM (litSpec pqPrimIface) (prepareAuthM5RecvHC true S K_on opk mst x sh (Δ := Δ)) ≤ 100) := by
  refine ⟨fun mst x => ?_, fun mst x => ?_, fun mst x => ?_, fun mst x => ?_, fun mst x => ?_,
    fun mst x sh => ?_, fun mst x sh => ?_, fun mst x sh => ?_, fun mst x sh => ?_,
    fun mst x sh => ?_⟩
  · rw [← comp_cost_eq_astW]
    exact (prepareAuthM5SendHC_cost_le true S K_on K_ro opk (.bool false) mst x).trans (by
      dsimp only [ReductionDsl.Expr.cost]
      omega)
  · rw [← comp_queries_eq_astW, prepareAuthM5SendHC_r64_eq]
  · rw [← comp_queries_eq_astW]
    exact prepareAuthM5SendHC_prim_le true S K_on K_ro opk (.bool false) mst x
  · rw [← comp_size_eq_astM]
    exact (prepareAuthM5SendHC_size_le true S K_on K_ro opk (.bool false) mst x).1.trans (by
      dsimp only [ReductionDsl.Expr.size]
      omega)
  · refine (astM_let2_guard_le _ _ _ _ _ _ _).trans ?_
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      auto_ast
    · simp only [↓reduceIte]
      auto_ast
  · rw [← comp_cost_eq_astW]
    exact prepareAuthM5RecvHC_cost_le true S K_on opk mst x sh
  · rw [← comp_queries_eq_astW, prepareAuthM5RecvHC_r64_eq]
  · rw [← comp_queries_eq_astW]
    exact prepareAuthM5RecvHC_prim_le true S K_on opk mst x sh
  · rw [← comp_size_eq_astM]
    exact (prepareAuthM5RecvHC_size_le true S K_on opk mst x sh).1
  · refine (astM_let2_guard_le _ _ _ _ _ _ _).trans ?_
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      auto_ast
    · simp only [↓reduceIte]
      auto_ast

private theorem m5SendKindHandleCH_bounds
    {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) (σ0 : Ty pqAtomicSig)
    (w : I.Tag → ℕ) (S : Setup) (F : AuthKindFuels)
    (h : Comp pqAtomicOps I [.prod σ0 shA, authQueryAtomicTy] (.prod (authCodec S).R (.prod σ0 shA)))
    (baseArm : ∀ {arg : PT},
      (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) →
      Comp pqAtomicOps I [embedTy arg, σ0, authQueryAtomicTy] (.prod (authCodec S).R σ0))
    (hBase : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      {C R Q Sz Lt : ℕ},
      let step0 := step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
        (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
        (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)
      step0.cost ≤ C →
      step0.queries (fun _ => 0) (sampR64W rfl) ≤ R →
      step0.queries (fun _ => 1) (fun _ => 0) ≤ Q →
      step0.size ≤ Sz →
      compLitSize step0 ≤ Lt →
      2 * (baseArm step).cost ≤ 3 * C + 78 * R + 120 ∧
      (baseArm step).queries w samplerZeroQueryWeight ≤ Q ∧
      (baseArm step).size ≤ 10 * Sz + Lt + 150)
    (armSend : Bool → Comp pqAtomicOps I [authSendQAtomicTy, .prod σ0 shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σ0 shA)))
    (armRecv : Bool → Comp pqAtomicOps I [authRecvQAtomicTy, .prod σ0 shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σ0 shA)))
    (armRo : Comp pqAtomicOps I [PB 192, σ0, authQueryAtomicTy] (.prod (authCodec S).R σ0))
    (armRoRoot : Comp pqAtomicOps I [.prod (PB 32) (PB 32), σ0, authQueryAtomicTy]
      (.prod (authCodec S).R σ0))
    (hEq : h = AuthCoreK.dispatchAuthQ
      (.var (.succ .zero) : Expr pqAtomicOps [.prod σ0 shA, authQueryAtomicTy] _)
      (AuthShadowWrapH.shadowArmC (sh := shA) (baseArm (fun mst u => m5InitPrin1KeyB true F.K_on mst u)))
      (AuthShadowWrapH.shadowArmC (sh := shA) (baseArm (fun mst u => m5CorruptB true F.K_on mst u)))
      (AuthShadowWrapH.shadowArmC (sh := shA) (baseArm (fun mst x => m5GenSpkB true F.K_on mst x)))
      (AuthShadowWrapH.shadowArmC (sh := shA) (baseArm (fun mst x => m5GenOpkB true F.K_on mst x)))
      (armSend true) (armSend false) (armRecv true) (armRecv false)
      (AuthShadowWrapH.shadowArmC (sh := shA) armRo)
      (AuthShadowWrapH.shadowArmC (sh := shA) armRoRoot)
      (AuthShadowWrapH.shadowArmC (sh := shA) (.ret (.pair aNoneAtomicE .v1)))
      (AuthShadowWrapH.shadowArmC (sh := shA) (baseArm (fun mst sk => m5RegisterB true mst sk))))
    (C0 S0 R0 RK RR Sz0 SzK SzR : ℕ)
    (hSend : ∀ opk,
      (armSend opk).cost ≤
        (C0 - 1000) + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
      (armSend opk).queries w samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 9 + 33 ∧
      (armSend opk).size ≤
        S0 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
          4 * bits (avlHeightCap F.K_cap))
    (hRecv : ∀ opk,
      (armRecv opk).cost ≤
        (C0 - 1000) + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
      (armRecv opk).queries w samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 23 + 17 ∧
      (armRecv opk).size ≤
        R0 + RK * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + RR * bits F.K_ro +
          4 * bits (avlHeightCap F.K_cap))
    (hRo : armRo.cost ≤ 4420 * bits F.K_cap + 1600 ∧
      armRoRoot.cost ≤ 4420 * bits F.K_cap + 1600 ∧
      armRo.queries w samplerZeroQueryWeight = 0 ∧
      armRoRoot.queries w samplerZeroQueryWeight = 0 ∧
      armRo.size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) ∧
      armRoRoot.size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap))
    (hConst : 21000 ≤ C0 ∧ 24000 + 2 * S0 + 2 * R0 ≤ Sz0 ∧ 220 + 2 * RK ≤ SzK ∧ 40 + 2 * RR ≤ SzR) :
    h.cost ≤ C0 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    h.queries w samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 23 + 33 ∧
    h.size ≤
      Sz0 + SzK * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + SzR * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
  rcases hConst with ⟨hC0, hSz, hSzK, hSzR⟩
  let B0 := (C0 - 1000) + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
  let Q0 := min F.K_on S.N_dh * 23 + 33
  have wrapArm := fun {arg : Ty pqAtomicSig}
      (a : Comp pqAtomicOps I [arg, σ0, authQueryAtomicTy] (.prod (authCodec S).R σ0))
      {C Q Sz : ℕ} (hC : a.cost ≤ C) (hQ : a.queries w samplerZeroQueryWeight ≤ Q) (hSz : a.size ≤ Sz)
      (hCB : C + 14 ≤ B0) (hQB : Q ≤ Q0) => by
    show (AuthShadowWrapH.shadowArmC (sh := shA) a).cost ≤ B0 ∧
      (AuthShadowWrapH.shadowArmC (sh := shA) a).queries w samplerZeroQueryWeight ≤ Q0 ∧
      (AuthShadowWrapH.shadowArmC (sh := shA) a).size ≤ Sz + 14
    rw [shadowArmC_cost, shadowArmC_queries, shadowArmC_size]
    exact ⟨by omega, hQ.trans hQB, by omega⟩
  have wrapBase := fun {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      {C R Q Sz Lt : ℕ} hC hR hQ hSz hLt (hCB : (3 * C + 78 * R + 120) / 2 + 14 ≤ B0) (hQB : Q ≤ Q0) =>
    let ⟨hbC, hbQ, hbS⟩ := hBase (arg := arg) step (C := C) (R := R) (Q := Q) (Sz := Sz) (Lt := Lt) hC hR hQ hSz hLt
    wrapArm (baseArm step) (C := (3 * C + 78 * R + 120) / 2) (by omega) hbQ hbS hCB hQB
  rcases wrapBase (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
    (m5InitPrin1KeyB_cost_le true F.K_on _ _) (le_of_eq (m5InitPrin1KeyB_r64_eq true F.K_on _ _))
    (m5InitPrin1KeyB_prim_le true F.K_on _ _) (m5InitPrin1KeyB_size_le true F.K_on _ _).1
    (m5InitPrin1KeyB_size_le true F.K_on _ _).2 (by omega) (by omega) with ⟨w1C, w1Q, w1S⟩
  rcases wrapBase (fun mst u => m5CorruptB true F.K_on mst u)
    (m5CorruptB_cost_le true F.K_on _ _) (le_of_eq (m5CorruptB_r64_eq true F.K_on _ _))
    (le_of_eq (m5CorruptB_prim_eq true F.K_on _ _))
    (m5CorruptB_size_le true F.K_on _ _).1 (m5CorruptB_size_le true F.K_on _ _).2
    (by omega) (by omega) with ⟨w2C, w2Q, w2S⟩
  rcases wrapBase (fun mst x => m5GenSpkB true F.K_on mst x)
    (m5GenSpkB_cost_le true F.K_on _ _) (m5GenSpkB_r64_le true F.K_on _ _)
    (m5GenSpkB_prim_le true F.K_on _ _) (m5GenSpkB_size_le true F.K_on _ _).1
    (m5GenSpkB_size_le true F.K_on _ _).2 (by omega) (by omega) with ⟨w3C, w3Q, w3S⟩
  rcases wrapBase (fun mst x => m5GenOpkB true F.K_on mst x)
    (m5GenOpkB_cost_le true F.K_on _ _) (le_of_eq (m5GenOpkB_r64_eq true F.K_on _ _))
    (m5GenOpkB_prim_le true F.K_on _ _) (m5GenOpkB_size_le true F.K_on _ _).1
    (m5GenOpkB_size_le true F.K_on _ _).2 (by omega) (by omega) with ⟨w4C, w4Q, w4S⟩
  rcases wrapBase (fun mst sk => m5RegisterB true mst sk)
    (m5RegisterB_cost_le true _ _) (le_of_eq (m5RegisterB_r64_eq true _ _))
    (m5RegisterB_prim_le true _ _) (m5RegisterB_size_le true _ _).1
    (m5RegisterB_size_le true _ _).2 (by omega) (by omega) with ⟨w12C, w12Q, w12S⟩
  rcases hSend true with ⟨hSTC, hSTQ, hSTS⟩
  rcases hSend false with ⟨hSFC, hSFQ, hSFS⟩
  rcases hRecv true with ⟨hRTC, hRTQ, hRTS⟩
  rcases hRecv false with ⟨hRFC, hRFQ, hRFS⟩
  rcases hRo with ⟨hRoC, hRtC, hRoQ, hRtQ, hRoS, hRtS⟩
  rcases wrapArm armRo hRoC (le_of_eq hRoQ) hRoS (by omega) (by omega) with ⟨wRoC, wRoQ, wRoS⟩
  rcases wrapArm armRoRoot hRtC (le_of_eq hRtQ) hRtS (by omega) (by omega) with ⟨wRtC, wRtQ, wRtS⟩
  have hAC := aNoneAtomicE_cost_le (Γ := [.unit, σ0, authQueryAtomicTy])
  have hAS := aNoneAtomicE_size_le (Γ := [.unit, σ0, authQueryAtomicTy])
  rcases wrapArm (ReductionDsl.Comp.ret (I := I)
      (.pair aNoneAtomicE (.v1 : Expr pqAtomicOps [.unit, σ0, authQueryAtomicTy] _) :
        Expr pqAtomicOps [.unit, σ0, authQueryAtomicTy] (.prod (authCodec S).R σ0)))
    (C := 30) (by
      change (aNoneAtomicE (Γ := [.unit, σ0, authQueryAtomicTy])).cost + 1 + 1 + 1 ≤ 30
      omega)
    (Q := 0) (by simp [ReductionDsl.Comp.queries])
    (Sz := 30) (by
      change (aNoneAtomicE (Γ := [.unit, σ0, authQueryAtomicTy])).size + 1 + 1 + 1 ≤ 30
      omega) (by omega) (by omega) with ⟨wRevC, wRevQ, wRevS⟩
  have hK : (220 + 2 * RK) * bits F.K_on ≤ SzK * bits F.K_on := Nat.mul_le_mul_right _ hSzK
  have hR : (40 + 2 * RR) * bits F.K_ro ≤ SzR * bits F.K_ro := Nat.mul_le_mul_right _ hSzR
  rw [Nat.add_mul, Nat.mul_assoc] at hK hR
  rw [hEq]
  refine ⟨?_, ?_, ?_⟩
  · refine (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := B0)
      w1C w2C w3C w4C hSTC hSFC hRTC hRFC wRoC wRtC wRevC w12C).trans ?_
    simp only [ReductionDsl.Expr.cost]
    omega
  · exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ w samplerZeroQueryWeight (Q := Q0)
      w1Q w2Q w3Q w4Q (hSTQ.trans (by omega)) (hSFQ.trans (by omega))
      (hRTQ.trans (by omega)) (hRFQ.trans (by omega)) wRoQ wRtQ wRevQ w12Q
  · refine (dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    simp only [ReductionDsl.Expr.size]
    omega

private theorem m5SendProgH_budget_bounds (S : Setup) (b : QueryBudget)
    {C₀ Sz₀ SzKon SzKro cInit cHandle cFin qInit qHandle qFin sInit sHandle sFin : ℕ}
    (hInit : cInit ≤ 820 + 2 * bits (min b.q_total S.N_send_tot) ∧
      qInit = 0 ∧
      sInit ≤ 2020 + 20 * bits (min b.q_total S.N_send_tot))
    (hHandle : let F := AuthKindFuels.ofBudget S b
      cHandle ≤
        C₀ + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
      qHandle ≤ min F.K_on S.N_dh * 23 + 33 ∧
      sHandle ≤
        Sz₀ + SzKon * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + SzKro * bits F.K_ro +
          20 * bits (avlHeightCap F.K_cap))
    (hFin : let F := AuthKindFuels.ofBudget S b
      cFin ≤
        320 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
          F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
      qFin ≤ min F.K_on S.N_dh * 5 ∧
      sFin ≤ 6620 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh))
    (hConst : C₀ ≤ 181500 ∧ Sz₀ ≤ 330000 ∧ SzKon ≤ 540 ∧ SzKro ≤ 120) :
    cHandle ≤ stepCostBudgetRAM S b ∧
    cInit + b.q_total * max 1 (cHandle + 32) + cFin ≤ stepCostBudgetRAM S b ∧
    qInit + b.q_total * qHandle + qFin ≤ primQueryBudget S b ∧
    sInit + sHandle + sFin ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases hConst with ⟨hC₀, hSz₀, hSzKon, hSzKro⟩
  rcases ofBudget_size_bits_m5 S b with ⟨hkon, hkro, hsend, hmdh, havl⟩
  set F := AuthKindFuels.ofBudget S b
  rcases hInit with ⟨hInitC, hInitQ, hInitS⟩
  rcases hHandle with ⟨hHC, hHQ, hHS⟩
  rcases hFin with ⟨hFinC, hFinQ, hFinS⟩
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq2 : b.q_total ≤ b.q_total ^ 2 := Nat.le_self_pow (by decide) _
    have hMinQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
    refine le_trans ?_ (stepCostBudget_ge_lead S b)
    omega
  · have hLog := bits_min_send_le_log_sess S b
    rw [Nat.max_eq_right (by omega)]
    have hStep : cHandle + 32 ≤
        207100 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
    have hMul : b.q_total * (cHandle + 32) ≤
        207100 * b.q_total + 24325 * b.q_total ^ 2 +
          32768 * (b.q_total * min b.q_total S.N_dh) := by
      calc b.q_total * (cHandle + 32)
        _ ≤ b.q_total * (207100 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh) :=
          Nat.mul_le_mul_left b.q_total hStep
        _ = 207100 * b.q_total + 24325 * b.q_total ^ 2 +
              32768 * (b.q_total * min b.q_total S.N_dh) := by ring
    have hKdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 :=
      Nat.pow_le_pow_left hKdh 2
    have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
    refine le_trans ?_ (stepCostBudget_ge_lead S b)
    omega
  · have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
    have hMul : b.q_total * qHandle ≤ 23 * (b.q_total * S.N_dh) + 33 * b.q_total := by
      calc b.q_total * qHandle
        _ ≤ b.q_total * (S.N_dh * 23 + 33) := Nat.mul_le_mul_left b.q_total (by omega)
        _ = 23 * (b.q_total * S.N_dh) + 33 * b.q_total := by ring
    have hBud : primQueryBudget S b =
        80 * (b.q_total * S.N_dh) + 80 * S.N_dh + 16 * (b.q_total * S.N_sess_tot) +
          16 * S.N_sess_tot + 192 * b.q_total + 192 := by
      unfold primQueryBudget
      ring
    rw [hBud]
    omega
  · have hSzK : SzKon * bits F.K_on ≤ 540 * bits F.K_on := Nat.mul_le_mul_right _ hSzKon
    have hSzR : SzKro * bits F.K_ro ≤ 120 * bits F.K_ro := Nat.mul_le_mul_right _ hSzKro
    unfold reductionSizeBudget
    omega

/-! ## Section 1: Hoisted `ckSend` (`prfCkSend1KeyKindProgH`) Bounds -/

section CkSendHBounds

theorem ckSendKindInitCH_bounds (S : Setup) (b : QueryBudget) :
    (ckSendKindInitCH S b).cost ≤ 820 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (ckSendKindInitCH S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendKindInitCH S b).size ≤ 2020 + 20 * bits (min b.q_total S.N_send_tot) := by
  rcases ckSendKindInitC_bounds S b with ⟨hC, hQ, hS⟩
  unfold ckSendKindInitCH
  rw [shadowInitC_cost, shadowInitC_queries, shadowInitC_size]
  simp only [ReductionDsl.Expr.cost, ReductionDsl.Expr.size]
  exact ⟨by omega, hQ, by omega⟩

theorem ckSendArm_roQuery_cost_le (S : Setup) (F : AuthKindFuels) :
    (ckSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 :=
  (ckSendArm_ro_bounds S F).1

theorem ckSendArm_roRootQuery_cost_le (S : Setup) (F : AuthKindFuels) :
    (ckSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 :=
  (ckSendArm_ro_bounds S F).2.1

theorem ckSendKindFinishCH_bounds (S : Setup) (F : AuthKindFuels) :
    (ckSendKindFinishCH S F).cost ≤
      320 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
    (ckSendKindFinishCH S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 ∧
    (ckSendKindFinishCH S F).size ≤
      6620 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  rcases ckSendKindFinishC_bounds S F with ⟨hC, hQ, hS⟩
  unfold ckSendKindFinishCH
  rw [shadowFstC_cost, shadowFstC_queries, shadowFstC_size]
  exact ⟨by omega, hQ, by omega⟩

theorem ckSendKindHandleCH_bounds (S : Setup) (F : AuthKindFuels) :
    (ckSendKindHandleCH S F).cost ≤
      180000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (ckSendKindHandleCH S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 33 ∧
    (ckSendKindHandleCH S F).size ≤
      275000 + 480 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  refine m5SendKindHandleCH_bounds pqAuthPrimIface ckSendShadowStTy authPrimIfacePrimQueryWeight
    S F (ckSendKindHandleCH S F) (ckSendBaseArmC S)
    (fun {arg} step {_ _ _ _ _} hC hR hQ hSz hLt => ckSendBaseArmC_bounds S step hC hR hQ hSz hLt)
    (ckSendArm_sendH S F) (ckSendArm_recvH S F)
    (ckSendArm_roQuery S F) (ckSendArm_roRootQuery S F) rfl
    180000 56000 63000 110 20 275000 480 80 ?_ ?_ (ckSendArm_ro_bounds S F) (by norm_num)
  · intro opk
    rcases m5SendH_prep_ast_blocks S F.K_on F.K_ro opk with ⟨_hPc, _hPr, _hPp, _hPs, _hPl, _⟩
    refine shadowBind_liftM5_bounds tlAuthPrim tlAuthPrim_sizeLe primW primWS
      authPrimIfacePrimQueryWeight tlAuthPrim_primW (ckSendArm_sendH S F opk)
      (ckSendLegSendHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2)
      (syncCkSendShadowRespC F.K_cap .v0 (.snd .v2)) rfl
      (C := 117000 + F.K_on * 3600 + min F.K_on S.N_dh * 1400 + F.K_ro * 550)
      (by auto_ast) (by auto_ast) (by auto_ast)
      (Sz := 5100 + 8 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
      (by auto_ast) (Lt := 180) (by auto_ast) (by decide)
      (syncCkSendShadowRespC_bounds F.K_cap .v0 (.snd .v2))
      (by
        simp only [ReductionDsl.Expr.cost, ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v2]
        omega)
  · intro opk
    rcases m5SendH_prep_ast_blocks S F.K_on F.K_ro opk with
      ⟨_, _, _, _, _, _hPc, _hPr, _hPp, _hPs, _hPl⟩
    let Γr := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]
    have hSyC := syncM5ShadowRespC_cost_le (I := pqAuthPrimIface) (Γ := Γr) F.K_cap .v0 (.snd .v2)
    have hSyQ := syncM5ShadowRespC_queries_zero (I := pqAuthPrimIface) (Γ := Γr)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight F.K_cap .v0 (.snd .v2)
    have hSyS := syncM5ShadowRespC_size_le (I := pqAuthPrimIface) (Γ := Γr) F.K_cap .v0 (.snd .v2)
    refine shadowBind_liftM5_bounds tlAuthPrim tlAuthPrim_sizeLe primW primWS
      authPrimIfacePrimQueryWeight tlAuthPrim_primW (ckSendArm_recvH S F opk)
      (ckSendLegRecvHC S F.K_on F.K_ro opk) (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2)
      (.bind (AuthM5KBase.syncM5ShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0))))) rfl
      (C := 87500 + F.K_on * 470 + min F.K_on S.N_dh * 28200 + F.K_ro * 550)
      (by auto_ast) (by auto_ast) (by auto_ast)
      (Sz := 5800 + 11 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
      (by auto_ast) (Lt := 170) (by auto_ast) (by decide)
      (BPost := 8500 * bits F.K_cap + 2200) (SzPost := 4000 + 4 * bits (avlHeightCap F.K_cap))
      ⟨by
        simp only [ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, ReductionDsl.Expr.v0, ReductionDsl.Expr.v2, ReductionDsl.Expr.v3] at hSyC ⊢
        omega,
      by
        simp only [ReductionDsl.Comp.queries, Nat.add_zero]
        exact hSyQ,
      by
        simp only [ReductionDsl.Comp.size, ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v2, ReductionDsl.Expr.v3] at hSyS ⊢
        omega⟩
      (by omega)

theorem prfCkSend1KeyKindProgH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b :=
  (m5SendProgH_budget_bounds S b (ckSendKindInitCH_bounds S b)
    (ckSendKindHandleCH_bounds S _) (ckSendKindFinishCH_bounds S _) (by norm_num)).1

theorem prfCkSend1KeyKindProgH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  (m5SendProgH_budget_bounds S b (ckSendKindInitCH_bounds S b)
    (ckSendKindHandleCH_bounds S _) (ckSendKindFinishCH_bounds S _) (by norm_num)).2.1

theorem prfCkSend1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  (m5SendProgH_budget_bounds S b (ckSendKindInitCH_bounds S b)
    (ckSendKindHandleCH_bounds S _) (ckSendKindFinishCH_bounds S _) (by norm_num)).2.2.1

theorem prfCkSend1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (m5SendProgH_budget_bounds S b (ckSendKindInitCH_bounds S b)
    (ckSendKindHandleCH_bounds S _) (ckSendKindFinishCH_bounds S _) (by norm_num)).2.2.2

end CkSendHBounds

/-! ## Section 2: Hoisted `mkSend` (`prfMkSend1KeyKindProgH`) Bounds -/

section MkSendHBounds

theorem mkSendKindInitCH_bounds (S : Setup) (b : QueryBudget) :
    (mkSendKindInitCH S b).cost ≤ 820 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (mkSendKindInitCH S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendKindInitCH S b).size ≤ 2020 + 20 * bits (min b.q_total S.N_send_tot) := by
  rcases mkSendKindInitC_bounds S b with ⟨hC, hQ, hS⟩
  unfold mkSendKindInitCH
  rw [shadowInitC_cost, shadowInitC_queries, shadowInitC_size]
  simp only [ReductionDsl.Expr.cost, ReductionDsl.Expr.size]
  exact ⟨by omega, hQ, by omega⟩

theorem mkSendArm_roQuery_cost_le (S : Setup) (F : AuthKindFuels) :
    (mkSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 :=
  (mkSendArm_ro_bounds S F).1

theorem mkSendArm_roRootQuery_cost_le (S : Setup) (F : AuthKindFuels) :
    (mkSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 :=
  (mkSendArm_ro_bounds S F).2.1

theorem mkSendKindFinishCH_bounds (S : Setup) (F : AuthKindFuels) :
    (mkSendKindFinishCH S F).cost ≤
      320 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
    (mkSendKindFinishCH S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 ∧
    (mkSendKindFinishCH S F).size ≤
      6620 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  rcases mkSendKindFinishC_bounds S F with ⟨hC, hQ, hS⟩
  unfold mkSendKindFinishCH
  rw [shadowFstC_cost, shadowFstC_queries, shadowFstC_size]
  exact ⟨by omega, hQ, by omega⟩

theorem mkSendKindHandleCH_bounds (S : Setup) (F : AuthKindFuels) :
    (mkSendKindHandleCH S F).cost ≤
      181500 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap ∧
    (mkSendKindHandleCH S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 33 ∧
    (mkSendKindHandleCH S F).size ≤
      330000 + 540 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 120 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  have _hLc := @astW_cost_liftPrimComp
  have _hLr := @astW_q_liftPrimComp_r64
  have _hLq := @astW_q_liftPrimComp_chalPrim
  have _hLs := @astM_size_liftPrimComp
  have _hLl := @astM_lit_liftPrimComp
  refine m5SendKindHandleCH_bounds pqPrfMkIface mkSendShadowStTy authChalIfacePrimQueryWeight
    S F (mkSendKindHandleCH S F) (mkSendBaseArmC S)
    (fun {arg} step {_ _ _ _ _} hC hR hQ hSz hLt => mkSendBaseArmC_bounds S step hC hR hQ hSz hLt)
    (mkSendArm_sendH S F) (mkSendArm_recvH S F)
    (mkSendArm_roQuery S F) (mkSendArm_roRootQuery S F) rfl
    181500 58000 87000 140 40 330000 540 120 ?_ ?_ (mkSendArm_ro_bounds S F) (by norm_num)
  · intro opk
    rcases m5SendH_prep_ast_blocks S F.K_on F.K_ro opk with ⟨_hPc, _hPr, _hPp, _hPs, _hPl, _⟩
    refine shadowBind_liftM5_bounds tlPrfMk tlPrfMk_sizeLe chalIfacePrimQueryWeight (fun _ => 0)
      authChalIfacePrimQueryWeight tlPrfMk_primW (mkSendArm_sendH S F opk)
      (mkSendLegSendHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2)
      (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2)) rfl
      (C := 118000 + F.K_on * 3600 + min F.K_on S.N_dh * 1400 + F.K_ro * 550)
      (by auto_ast) (by auto_ast) (by auto_ast)
      (Sz := 5300 + 8 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
      (by auto_ast) (Lt := 180) (by auto_ast) (by decide)
      (syncMkSendShadowRespC_bounds F.K_cap .v0 (.snd .v2))
      (by
        simp only [ReductionDsl.Expr.cost, ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v2]
        omega)
  · intro opk
    rcases m5SendH_prep_ast_blocks S F.K_on F.K_ro opk with
      ⟨_, _, _, _, _, _hPc, _hPr, _hPp, _hPs, _hPl⟩
    refine shadowBind_liftM5_bounds tlPrfMk tlPrfMk_sizeLe chalIfacePrimQueryWeight (fun _ => 0)
      authChalIfacePrimQueryWeight tlPrfMk_primW (mkSendArm_recvH S F opk)
      (mkSendLegRecvHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2)
      (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2)) rfl
      (C := 88500 + F.K_on * 560 + min F.K_on S.N_dh * 28200 + F.K_ro * 550)
      (by auto_ast) (by auto_ast) (by auto_ast)
      (Sz := 8100 + 14 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 4 * bits F.K_ro)
      (by auto_ast) (Lt := 420) (by auto_ast) (by decide)
      (syncMkSendShadowRespC_bounds F.K_cap .v0 (.snd .v2))
      (by
        simp only [ReductionDsl.Expr.cost, ReductionDsl.Expr.size, ReductionDsl.Expr.v0, ReductionDsl.Expr.v2]
        omega)

theorem prfMkSend1KeyKindProgH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b :=
  (m5SendProgH_budget_bounds S b (mkSendKindInitCH_bounds S b)
    (mkSendKindHandleCH_bounds S _) (mkSendKindFinishCH_bounds S _) (by norm_num)).1

theorem prfMkSend1KeyKindProgH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  (m5SendProgH_budget_bounds S b (mkSendKindInitCH_bounds S b)
    (mkSendKindHandleCH_bounds S _) (mkSendKindFinishCH_bounds S _) (by norm_num)).2.1

theorem prfMkSend1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProgH S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  (m5SendProgH_budget_bounds S b (mkSendKindInitCH_bounds S b)
    (mkSendKindHandleCH_bounds S _) (mkSendKindFinishCH_bounds S _) (by norm_num)).2.2.1

theorem prfMkSend1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (m5SendProgH_budget_bounds S b (mkSendKindInitCH_bounds S b)
    (mkSendKindHandleCH_bounds S _) (mkSendKindFinishCH_bounds S _) (by norm_num)).2.2.2

end MkSendHBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
