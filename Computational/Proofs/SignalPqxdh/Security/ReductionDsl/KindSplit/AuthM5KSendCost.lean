/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Syntactic Cost, Query, Size, Block, and Per-Kind Bounds for `ckSend` and `mkSend`

Proves all `Auth1KeyCostedReductionBounds` obligations (`totalCost`, `q_prim`, `size`,
`GRedBlockBounded`, and `CostBoundedByKind` against `stepCostBudgetSplit`) for
`prfCkSend1KeyKindProg` and `prfMkSend1KeyKindProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost

open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM astCompW sqWeightSpec)
open _root_.SignalPqxdh (Setup QueryBudget authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded authQueryKind authKindCounts
  authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Iface bits reductionSizeBudget
  pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface TagLift embedTy mapComp tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk sampR64W
  mapComp_cost_two_mul_le mapComp_queries_le mapComp_size_le samplerZeroQueryWeight_eq
  tlAuthPrim_primW tlAuthPrim_sizeLe tlPrfMk_primW tlPrfMk_sizeLe exprLitSize compLitSize
  one_le_pqAuthPrimIface_qCost one_le_pqAuthChalIface_qCost
  one_le_msgKeyPrfOracle_qCost one_le_pqAtomicSamplers_sCost
  gredBlockBounded_atomic_of_totalCost_le)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext letV firstMsgADE primW primWS sendQTy recvQTy idealAuthSessionTy)
open AuthCoreK (AuthKindFuels roBothAvlTy emptyRoBothAvlE aNoneAtomicE dispatchAuthQ syncRoBothC
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy)
open AuthCoreKCostBase (dispatchAuthQ_v1_costAt_kind1_le
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le
  syncRoBothC_queries_zero syncRoBothC_cost_le syncRoBothC_size_le avl_split_budget_le)
open AuthM5KBase (authM5StateTy authM5AtomicTy authM5ShadowStTy RSM5 m5RoCacheE m5RootRoCacheE
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy prepareAuthM5SendKC preparedM5RecvTy prepareAuthM5RecvKC finalizeAuthM5ClosedKC)
open AuthM5KBaseCost (liftM5Comp1_cost_two_mul_le liftM5Comp1_size_le liftM5Comp1_queries_le
  liftM5PrimChal1_cost_two_mul_le liftM5PrimChal1_size_le liftM5PrimChal1_queries_le
  m5RoCacheE_cost m5RootRoCacheE_cost m5RoCacheE_size m5RootRoCacheE_size
  roM5ShadowArmC_queries_zero roM5ShadowArmC_cost_le roM5ShadowArmC_size_le
  roRootM5ShadowArmC_queries_zero roRootM5ShadowArmC_cost_le roRootM5ShadowArmC_size_le
  syncM5ShadowRespC_queries_zero syncM5ShadowRespC_cost_le syncM5ShadowRespC_size_le
  m5InitPrin1KeyB_cost_le m5CorruptB_cost_le m5GenSpkB_cost_le m5GenOpkB_cost_le m5RegisterB_cost_le
  m5InitPrin1KeyB_r64_eq m5CorruptB_r64_eq m5GenSpkB_r64_le m5GenOpkB_r64_eq m5RegisterB_r64_eq
  m5InitPrin1KeyB_prim_le m5CorruptB_prim_eq m5GenSpkB_prim_le m5GenOpkB_prim_le m5RegisterB_prim_le
  m5InitPrin1KeyB_size_le m5CorruptB_size_le m5GenSpkB_size_le m5GenOpkB_size_le m5RegisterB_size_le
  prepareAuthM5SendKC_cost_le prepareAuthM5SendKC_r64_eq prepareAuthM5SendKC_prim_le
  prepareAuthM5SendKC_size_le prepareAuthM5RecvKC_cost_le prepareAuthM5RecvKC_r64_eq
  prepareAuthM5RecvKC_prim_le prepareAuthM5RecvKC_size_le finalizeAuthM5ClosedKC_cost_le
  finalizeAuthM5ClosedKC_r64_eq finalizeAuthM5ClosedKC_prim_le finalizeAuthM5ClosedKC_size_le)
open AuthM5KSend (ckSendStTy ckSendShadowStTy ckAtomMstE ckAtomRebuildShadowE
  sampleCkSendKC ckSendLegSendC ckSendLegRecvC ckSendInitDslK ckSendKindInitC
  syncCkSendShadowRespC ckSendBaseArmC ckSendArm_send ckSendArm_recv ckSendArm_roQuery
  ckSendArm_roRootQuery ckSendKindHandleC ckSendKindFinishC prfCkSend1KeyKindProg
  slotOfSidTy mkSendStTy mkSendShadowStTy mkAtomMstE
  sampleCkG3_7KC sampleMkSendChalKC evalTypeAMkChalKC evalRecvScheduleMkChalKC
  mkSendLegSendC mkSendLegRecvC mkSendInitDslK mkSendKindInitC syncMkSendShadowRespC
  mkSendBaseArmC mkSendArm_send mkSendArm_recv mkSendArm_roQuery mkSendArm_roRootQuery
  mkSendKindHandleC mkSendKindFinishC prfMkSend1KeyKindProg)
open AuthM5KSendFix (prfCkSend1KeyKindProg_fix prfMkSend1KeyKindProg_fix)
open PqAstSpecs (dslSizeSpec dslCostSpec litSpec expr_size_eq_astM comp_size_eq_astM comp_cost_eq_astW
  comp_queries_eq_astW expr_lit_eq_astM comp_lit_le_astM astM_let2_guard_le
  astW_cost_liftPrimComp astM_size_liftPrimComp astM_lit_liftPrimComp
  astW_q_liftPrimComp_r64 astW_q_liftPrimComp_chalPrim sampR64W_tlAuthPrim ofBudget_bits_K_cap_le)

/-! ## Section 0: Shared Re-exports & Parametric Send/Recv Combinators -/

theorem emptyRoBothAvlE_size_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).size ≤ 500 :=
  PqAstSpecs.emptyRoBothAvlE_size_le

theorem emptyRoBothAvlE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).cost ≤ 600 :=
  PqAstSpecs.emptyRoBothAvlE_cost_le

theorem aNoneAtomicE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (aNoneAtomicE (Γ := Γ)).cost ≤ 20 :=
  PqAstSpecs.aNoneAtomicE_cost_le

theorem aNoneAtomicE_size_le {Γ : List (Ty pqAtomicSig)} :
    (aNoneAtomicE (Γ := Γ)).size ≤ 20 :=
  PqAstSpecs.aNoneAtomicE_size_le

theorem bits_le_bits_stepCostBudget (S : Setup) (b : QueryBudget) {n : ℕ}
    (hn : n ≤ 65536 * (b.q_total + 1)) : bits n ≤ bits (stepCostBudget S b) :=
  PqAstSpecs.bits_le_bits_stepCostBudget S b hn

theorem ofBudget_size_bits_m5 (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧
      bits (min b.q_total S.N_send_tot) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧
      bits (avlHeightCap F.K_cap) ≤ B :=
  PqAstSpecs.ofBudget_size_bits_m5 S b

theorem stepCostBudget_ge_lead (S : Setup) (b : QueryBudget) :
    498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2 ≤
      stepCostBudget S b :=
  PqAstSpecs.stepCostBudget_ge_lead S b

theorem bits_min_send_le_log_sess (S : Setup) (b : QueryBudget) :
    bits (min b.q_total S.N_send_tot) ≤ Nat.log 2 S.N_sess_tot + 2 :=
  PqAstSpecs.bits_min_send_le_log_sess S b

theorem firstMsgADE_size_le {Γ : List PT}
    (ikA ikB eph : Expr pqxdhOps Γ (B 32)) (pq : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (firstMsgADE ikA ikB eph pq).size ≤ ikA.size + ikB.size + eph.size + 3 * pq.size + 120 ∧
    exprLitSize (firstMsgADE ikA ikB eph pq) ≤
      exprLitSize ikA + exprLitSize ikB + exprLitSize eph + 3 * exprLitSize pq + 20 := by
  constructor
  · rw [expr_size_eq_astM pqPrimIface, expr_size_eq_astM pqPrimIface ikA,
      expr_size_eq_astM pqPrimIface ikB, expr_size_eq_astM pqPrimIface eph,
      expr_size_eq_astM pqPrimIface pq]
    auto_ast
  · rw [expr_lit_eq_astM pqPrimIface, expr_lit_eq_astM pqPrimIface ikA,
      expr_lit_eq_astM pqPrimIface ikB, expr_lit_eq_astM pqPrimIface eph,
      expr_lit_eq_astM pqPrimIface pq]
    auto_ast

/-- Polymorphic base-step handler signature shared by `ckSendBaseArmC` and `mkSendBaseArmC`. -/
private abbrev M5BaseStep (arg : PT) :=
  ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
    Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5

/-- Canonical instantiation of a base step inside `[arg, authM5StateTy, .prod authM5StateTy arg]`. -/
private abbrev m5BaseStep0 {arg : PT} (step : M5BaseStep arg) :
    Comp pqxdhOps pqPrimIface [arg, authM5StateTy, .prod authM5StateTy arg] RSM5 :=
  step (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
    (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)

/-- Bundled cost, primitive-query, and size bounds for an atomic `Comp`. -/
private abbrev AtomBounds {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (w : I.Tag → ℕ) {Γ : List (Ty pqAtomicSig)} {r : Ty pqAtomicSig}
    (m : Comp pqAtomicOps I Γ r) (B Q Z : ℕ) : Prop :=
  m.cost ≤ B ∧ m.queries w samplerZeroQueryWeight ≤ Q ∧ m.size ≤ Z

/-- Polymorphic cost, query, and size bounds for a 1-arg `pqPrimIface` atomic lifter. -/
private abbrev PrimLiftBounds {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (w : I.Tag → ℕ) {a r : PT} {Γ : List (Ty pqAtomicSig)}
    (lift : Comp pqxdhOps pqPrimIface [a] r → Expr pqAtomicOps Γ (embedTy a) →
      Comp pqAtomicOps I Γ (embedTy r)) : Prop :=
  ∀ c e,
    2 * (lift c e).cost ≤ 2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W rfl) ∧
    (lift c e).queries w samplerZeroQueryWeight ≤ c.queries (fun _ => 1) (fun _ => 0) ∧
    (lift c e).size ≤ e.size + 2 + 10 * c.size + compLitSize c

/-- Combined kind-1 `costAt` and `AtomBounds` for a send-side `dispatchAuthQ` handler. -/
private abbrev HandleBounds {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (w : I.Tag → ℕ) (S : Setup) (F : AuthKindFuels) {σ : Ty pqAtomicSig}
    (h : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ)) : Prop :=
  (∀ s q, authQueryKind q = 1 →
    h.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1650) ∧
  AtomBounds w h
    (162100 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap)
    (min F.K_on S.N_dh * 26 + 18)
    (275000 + 540 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 120 * bits F.K_ro +
      20 * bits (avlHeightCap F.K_cap))

/-- Shared `auto_ast` sub-block bounds for `prepareAuthM5SendKC` and `prepareAuthM5RecvKC`. -/
private theorem m5Send_prep_ast_blocks (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompW (dslCostSpec pqPrimIface)
        (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
        35001 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0))
        (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤ 0) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompW (sqWeightSpec pqPrimIface primWS primW)
        (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
        min K_on S.N_dh * 20 + 13) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompM (dslSizeSpec pqPrimIface)
        (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤
        1351 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy),
      astCompM (litSpec pqPrimIface)
        (prepareAuthM5SendKC true S K_on K_ro opk (.bool false) (Δ := Δ) mst x) ≤ 100) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy),
      astCompW (dslCostSpec pqPrimIface) (prepareAuthM5RecvKC true S K_on opk mst x (Δ := Δ)) ≤
        34000 + K_on * 260 + min K_on S.N_dh * 8100) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy),
      astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0))
        (prepareAuthM5RecvKC true S K_on opk mst x (Δ := Δ)) ≤ 0) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy),
      astCompW (sqWeightSpec pqPrimIface primWS primW)
        (prepareAuthM5RecvKC true S K_on opk mst x (Δ := Δ)) ≤ min K_on S.N_dh * 14 + 11) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy),
      astCompM (dslSizeSpec pqPrimIface) (prepareAuthM5RecvKC true S K_on opk mst x (Δ := Δ)) ≤
        1400 + 8 * bits K_on + 4 * bits (min K_on S.N_dh)) ∧
    (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy),
      astCompM (litSpec pqPrimIface) (prepareAuthM5RecvKC true S K_on opk mst x (Δ := Δ)) ≤ 100) := by
  refine ⟨
    fun mst x => ?_,
    fun mst x => (comp_queries_eq_astW _ _ _).symm ▸
      (prepareAuthM5SendKC_r64_eq true S K_on K_ro opk (.bool false) mst x).le,
    fun mst x => (comp_queries_eq_astW _ _ _).symm ▸
      prepareAuthM5SendKC_prim_le true S K_on K_ro opk (.bool false) mst x,
    fun mst x => ?_,
    fun mst x => ?_,
    fun mst x => (comp_cost_eq_astW _).symm ▸ prepareAuthM5RecvKC_cost_le true S K_on opk mst x,
    fun mst x => (comp_queries_eq_astW _ _ _).symm ▸ (prepareAuthM5RecvKC_r64_eq true S K_on opk mst x).le,
    fun mst x => (comp_queries_eq_astW _ _ _).symm ▸ prepareAuthM5RecvKC_prim_le true S K_on opk mst x,
    fun mst x => (comp_size_eq_astM _).symm ▸ (prepareAuthM5RecvKC_size_le true S K_on opk mst x).1,
    fun mst x => ?_⟩
  · rw [← comp_cost_eq_astW]
    exact (prepareAuthM5SendKC_cost_le true S K_on K_ro opk (.bool false) mst x).trans (by
      dsimp only [Expr.cost]
      omega)
  · rw [← comp_size_eq_astM]
    exact (prepareAuthM5SendKC_size_le true S K_on K_ro opk (.bool false) mst x).1.trans (by
      dsimp only [Expr.size]
      omega)
  all_goals
    refine (astM_let2_guard_le _ _ _ _ _ _ _).trans ?_
    cases opk
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte]
      auto_ast

/-- Shared cost, query, and size bounds for `.bind (liftM5Comp1 tl leg eArg) post`. -/
private theorem bind_liftM5_bounds
    {ι : Type} {T : OracleSpec ι} {IL : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift IL A) (htl : tl.QuerySizeLe)
    (wL : IL.Tag → ℕ) (wsL : IL.smp.Samp → ℕ) (wA : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : IL.Tag) (e : Expr pqAtomicOps Γ (embedTy (IL.dom g))),
      (tl.mapQuery g e).queries wA (fun _ => 0) ≤ wL g)
    {Γ₀ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} {a r : PT}
    (arm : Comp pqAtomicOps A.toIface Γ₀ out) (leg : Comp pqxdhOps IL [a] r)
    (eArg : Expr pqAtomicOps Γ₀ (embedTy a))
    (post : Comp pqAtomicOps A.toIface (embedTy r :: Γ₀) out)
    (hEq : arm = .bind (liftM5Comp1 tl leg eArg) post)
    {C Q Sz Lt BPost SzPost COut SzOut : ℕ}
    (hLegC : astCompW (dslCostSpec IL) leg ≤ C)
    (hLegR : astCompW (sqWeightSpec IL (sampR64W tl.hsmp) (fun _ => 0)) leg ≤ 0)
    (hLegQ : astCompW (sqWeightSpec IL wsL wL) leg ≤ Q)
    (hLegS : astCompM (dslSizeSpec IL) leg ≤ Sz)
    (hLegL : astCompM (litSpec IL) leg ≤ Lt)
    (hPost : post.cost ≤ BPost ∧
      post.queries wA samplerZeroQueryWeight = 0 ∧
      post.size ≤ SzPost)
    (hBound : (3 * C) / 2 + BPost + 50 ≤ COut ∧ 10 * Sz + Lt + SzPost + 50 ≤ SzOut := by
      try dsimp only [Expr.cost, Expr.size, Expr.v0, Expr.v2]
      omega)
    (hArg : eArg.cost ≤ 25 ∧ eArg.size ≤ 25 := by
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩) :
    AtomBounds wA arm COut Q SzOut := by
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
  dsimp only [AtomBounds, Comp.cost, Comp.queries, Comp.size]
  refine ⟨by omega, ?_, by omega⟩
  rw [hPostQ, Nat.add_zero]
  exact hlQ.trans hLegQ

/-- Shared cost, query, and size bounds for `ckSendKindInitC` and `mkSendKindInitC`. -/
private theorem m5SendKindInitC_bounds
    {ι : Type} {T : OracleSpec ι} {IL : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift IL A) (htl : tl.QuerySizeLe)
    (wL : IL.Tag → ℕ) (wsL : IL.smp.Samp → ℕ) (wA : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : IL.Tag) (e : Expr pqAtomicOps Γ (embedTy (IL.dom g))),
      (tl.mapQuery g e).queries wA (fun _ => 0) ≤ wL g)
    {arg st : PT} (S : Setup) (b : QueryBudget)
    (leg : Comp pqxdhOps IL [arg] (.prod .unit st))
    (hC : astCompW (dslCostSpec IL) leg ≤ 80 + bits (min b.q_total S.N_send_tot))
    (hR : astCompW (sqWeightSpec IL (sampR64W tl.hsmp) (fun _ => 0)) leg ≤ 0)
    (hQ : astCompW (sqWeightSpec IL wsL wL) leg ≤ 0)
    (hS : astCompM (dslSizeSpec IL) leg ≤ 140 + 2 * bits (min b.q_total S.N_send_tot))
    (hL : astCompM (litSpec IL) leg ≤ 0) :
    let init : Comp pqAtomicOps A.toIface [embedTy arg]
        (.prod .unit (.prod (embedTy st) roBothAvlTy)) :=
      .bind (mapComp tl leg) (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE)))
    init.cost ≤ 800 + 2 * bits (min b.q_total S.N_send_tot) ∧
    init.queries wA samplerZeroQueryWeight = 0 ∧
    init.size ≤ 2000 + 20 * bits (min b.q_total S.N_send_tot) := by
  rw [← comp_cost_eq_astW] at hC
  rw [← comp_queries_eq_astW] at hR hQ
  rw [← comp_size_eq_astM] at hS
  have hLL := Nat.eq_zero_of_le_zero ((comp_lit_le_astM leg).trans hL)
  have hmC := mapComp_cost_two_mul_le tl leg
  have hmQ := mapComp_queries_le tl wL wsL wA hw leg
  have hmS := mapComp_size_le tl htl leg
  have heC := emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod .unit st), embedTy arg])
  have heS := emptyRoBothAvlE_size_le (Γ := [embedTy (.prod .unit st), embedTy arg])
  rw [Nat.eq_zero_of_le_zero hR] at hmC
  dsimp only [Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0]
  refine ⟨by omega, ?_, by omega⟩
  rw [Nat.add_zero]
  exact Nat.eq_zero_of_le_zero (hmQ.trans hQ)

/-- Shared cost, query, and size bounds for `syncCkSendShadowRespC` and `syncMkSendShadowRespC`. -/
private theorem syncSendShadowRespC_bounds
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (w : I.Tag → ℕ)
    {st : PT} (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (mE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy (embedTy st)) roBothAvlTy :: Γ)
      authM5AtomicTy)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy st)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hMstC : mE.cost = 7) (hMstS : mE.size = 7) :
    let c : Comp pqAtomicOps I Γ (.prod authRespAtomicTy (.prod (embedTy st) roBothAvlTy)) :=
      .bind (.ret (.pair rsE roE))
        (.bind (syncRoBothC cap (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0))
          (.ret (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) .v0))))
    c.cost ≤ 8500 * bits cap + 2100 + rsE.cost + roE.cost ∧
    c.queries w samplerZeroQueryWeight = 0 ∧
    c.size ≤ 3900 + 4 * bits (avlHeightCap cap) + rsE.size + roE.size := by
  have hSC := syncRoBothC_cost_le (I := I) cap (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0)
  have hSQ := syncRoBothC_queries_zero (I := I) w samplerZeroQueryWeight cap
    (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0)
  have hSS := syncRoBothC_size_le (I := I) cap (m5RoCacheE mE) (m5RootRoCacheE mE) (.snd .v0)
  have hRC := m5RoCacheE_cost mE
  have hRtC := m5RootRoCacheE_cost mE
  have hRS := m5RoCacheE_size mE
  have hRtS := m5RootRoCacheE_size mE
  rw [hMstC] at hRC hRtC
  rw [hMstS] at hRS hRtS
  dsimp only [Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0, Expr.v1]
    at hSC hSQ hSS hRC hRtC hRS hRtS ⊢
  refine ⟨by omega, ?_, by omega⟩
  rw [Nat.zero_add, Nat.add_zero]
  exact hSQ

/-- Bundled cost, query, and size lift bounds for `liftM5Comp1 tlAuthPrim`. -/
private theorem liftM5Comp1_tlAuthPrim_all {a r : PT} {Γ : List (Ty pqAtomicSig)} :
    PrimLiftBounds (I := pqAuthPrimIface) authPrimIfacePrimQueryWeight
      (fun (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a)) =>
        liftM5Comp1 tlAuthPrim c e) := by
  intro c e
  have hC := liftM5Comp1_cost_two_mul_le tlAuthPrim c e
  have hQ := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW c e
  have hS := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe c e
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp] at hC
  rw [← samplerZeroQueryWeight_eq] at hQ
  exact ⟨hC, hQ, hS⟩

/-- Shared cost, query, and size bounds for `ckSendBaseArmC` and `mkSendBaseArmC`. -/
private theorem m5SendBaseArmC_bounds
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (w : I.Tag → ℕ)
    {σ : Ty pqAtomicSig} {arg : PT} (step : M5BaseStep arg)
    (lift : Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 →
      Expr pqAtomicOps [embedTy arg, σ, authQueryAtomicTy] (embedTy (.prod authM5StateTy arg)) →
      Comp pqAtomicOps I [embedTy arg, σ, authQueryAtomicTy] (embedTy RSM5))
    (hLift : PrimLiftBounds w lift)
    (argE : Expr pqAtomicOps [embedTy arg, σ, authQueryAtomicTy] (embedTy (.prod authM5StateTy arg)))
    (retE : Expr pqAtomicOps [embedTy RSM5, embedTy arg, σ, authQueryAtomicTy]
      (.prod authRespAtomicTy σ))
    {C R Q Sz Lt : ℕ}
    (hC : (m5BaseStep0 step).cost ≤ C)
    (hR : (m5BaseStep0 step).queries (fun _ => 0) (sampR64W rfl) ≤ R)
    (hQ : (m5BaseStep0 step).queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hSz : (m5BaseStep0 step).size ≤ Sz) (hLt : compLitSize (m5BaseStep0 step) ≤ Lt)
    (hArg : argE.cost ≤ 8 ∧ argE.size ≤ 8 := by
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)
    (hRet : retE.cost ≤ 36 ∧ retE.size ≤ 36 := by
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩) :
    let body : Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
      letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
    2 * (Comp.bind (lift body argE) (.ret retE)).cost ≤ 3 * C + 78 * R + 120 ∧
    (Comp.bind (lift body argE) (.ret retE)).queries w samplerZeroQueryWeight ≤ Q ∧
    (Comp.bind (lift body argE) (.ret retE)).size ≤ 10 * Sz + Lt + 150 := by
  let body : Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
    letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  rcases hLift body argE with ⟨hLiftC, hLiftQ, hLiftS⟩
  dsimp only [body, m5BaseStep0, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize]
    at hC hR hQ hSz hLt hLiftC hLiftQ hLiftS ⊢
  refine ⟨by omega, ?_, by omega⟩
  rw [Nat.add_zero]
  rw [Nat.zero_add, Nat.zero_add] at hLiftQ
  exact hLiftQ.trans hQ

/-- Shared cost, query, and size bounds for the RO and root-RO arms of `ckSend` and `mkSend`. -/
private theorem m5SendArm_ro_bounds
    {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (w : A.toIface.Tag → ℕ)
    {σ : Ty pqAtomicSig} (F : AuthKindFuels)
    (st1 : Expr pqAtomicOps [PB 192, σ, authQueryAtomicTy] authM5ShadowStTy)
    (st2 : Expr pqAtomicOps [.prod (PB 32) (PB 32), σ, authQueryAtomicTy] authM5ShadowStTy)
    (ret1 : Expr pqAtomicOps [.prod authRespAtomicTy authM5ShadowStTy, PB 192, σ, authQueryAtomicTy]
      (.prod authRespAtomicTy σ))
    (ret2 : Expr pqAtomicOps
      [.prod authRespAtomicTy authM5ShadowStTy, .prod (PB 32) (PB 32), σ, authQueryAtomicTy]
      (.prod authRespAtomicTy σ))
    (hE : st1.cost ≤ 10 ∧ st1.size ≤ 10 ∧ st2.cost ≤ 10 ∧ st2.size ≤ 10 ∧
      ret1.cost ≤ 40 ∧ ret1.size ≤ 40 ∧ ret2.cost ≤ 40 ∧ ret2.size ≤ 40 := by
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
        Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
        Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩) :
    (Comp.bind (roM5ShadowArmC A true F.K_cap st1 .v0) (.ret ret1)).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (Comp.bind (roRootM5ShadowArmC A true F.K_cap st2 .v0) (.ret ret2)).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (Comp.bind (roM5ShadowArmC A true F.K_cap st1 .v0) (.ret ret1)).queries w samplerZeroQueryWeight = 0 ∧
    (Comp.bind (roRootM5ShadowArmC A true F.K_cap st2 .v0) (.ret ret2)).queries w samplerZeroQueryWeight = 0 ∧
    (Comp.bind (roM5ShadowArmC A true F.K_cap st1 .v0) (.ret ret1)).size ≤
      2500 + 2 * bits (avlHeightCap F.K_cap) ∧
    (Comp.bind (roRootM5ShadowArmC A true F.K_cap st2 .v0) (.ret ret2)).size ≤
      2500 + 2 * bits (avlHeightCap F.K_cap) := by
  have h1C := roM5ShadowArmC_cost_le A true F.K_cap st1 .v0
  have h2C := roRootM5ShadowArmC_cost_le A true F.K_cap st2 .v0
  have h1Q := roM5ShadowArmC_queries_zero A true w F.K_cap st1 .v0
  have h2Q := roRootM5ShadowArmC_queries_zero A true w F.K_cap st2 .v0
  have h1S := roM5ShadowArmC_size_le A true F.K_cap st1 .v0
  have h2S := roRootM5ShadowArmC_size_le A true F.K_cap st2 .v0
  dsimp only [Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0]
    at h1C h2C h1Q h2Q h1S h2S ⊢
  refine ⟨by omega, by omega, ?_, ?_, by omega, by omega⟩
  · rw [Nat.add_zero]
    exact h1Q
  · rw [Nat.add_zero]
    exact h2Q

/-- Shared cost, query, and size bounds for `ckSendKindFinishC` and `mkSendKindFinishC`. -/
private theorem m5SendKindFinishC_bounds
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (w : I.Tag → ℕ)
    {Γ : List (Ty pqAtomicSig)} (S : Setup) (F : AuthKindFuels)
    (lift : Comp pqxdhOps pqPrimIface [.prod authM5StateTy (.prod .bool .bool)] .bool →
      Expr pqAtomicOps Γ (embedTy (.prod authM5StateTy (.prod .bool .bool))) →
      Comp pqAtomicOps I Γ (embedTy .bool))
    (hLift : PrimLiftBounds w lift)
    (argE : Expr pqAtomicOps Γ (embedTy (.prod authM5StateTy (.prod .bool .bool))))
    (hArg : argE.cost ≤ 13 ∧ argE.size ≤ 13 := by
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩) :
    AtomBounds w (lift (finalizeAuthM5ClosedKC true S F.K_on) argE)
      (300 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267)
      (min F.K_on S.N_dh * 5)
      (6600 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh)) := by
  rcases hLift (finalizeAuthM5ClosedKC true S F.K_on) argE with ⟨hC, hQ, hS⟩
  have hFC := finalizeAuthM5ClosedKC_cost_le true S F.K_on
  have hFR := finalizeAuthM5ClosedKC_r64_eq true S F.K_on
  have hFP := finalizeAuthM5ClosedKC_prim_le true S F.K_on
  have hFS := finalizeAuthM5ClosedKC_size_le true S F.K_on
  rw [hFR] at hC
  exact ⟨by omega, hQ.trans hFP, by omega⟩

/-- Shared 12-arm `dispatchAuthQ` `HandleBounds` for `ckSendKindHandleC` and `mkSendKindHandleC`. -/
private theorem m5SendKindHandleC_allBounds
    {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) (σ : Ty pqAtomicSig)
    (w : I.Tag → ℕ) (S : Setup) (F : AuthKindFuels)
    (baseArm : ∀ {arg : PT}, M5BaseStep arg →
      Comp pqAtomicOps I [embedTy arg, σ, authQueryAtomicTy] (.prod (authCodec S).R σ))
    (hBase : ∀ {arg : PT} (step : M5BaseStep arg) {C R Q Sz Lt : ℕ},
      (m5BaseStep0 step).cost ≤ C → (m5BaseStep0 step).queries (fun _ => 0) (sampR64W rfl) ≤ R →
      (m5BaseStep0 step).queries (fun _ => 1) (fun _ => 0) ≤ Q → (m5BaseStep0 step).size ≤ Sz →
      compLitSize (m5BaseStep0 step) ≤ Lt →
      2 * (baseArm step).cost ≤ 3 * C + 78 * R + 120 ∧
      (baseArm step).queries w samplerZeroQueryWeight ≤ Q ∧
      (baseArm step).size ≤ 10 * Sz + Lt + 150)
    (armSend : Bool → Comp pqAtomicOps I [authSendQAtomicTy, σ, authQueryAtomicTy]
      (.prod (authCodec S).R σ))
    (armRecv : Bool → Comp pqAtomicOps I [authRecvQAtomicTy, σ, authQueryAtomicTy]
      (.prod (authCodec S).R σ))
    (armRo : Comp pqAtomicOps I [PB 192, σ, authQueryAtomicTy] (.prod (authCodec S).R σ))
    (armRoRoot : Comp pqAtomicOps I [.prod (PB 32) (PB 32), σ, authQueryAtomicTy]
      (.prod (authCodec S).R σ))
    (hSend : ∀ opk, AtomBounds w (armSend opk)
      (162000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap)
      (min F.K_on S.N_dh * 20 + 18)
      (41000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap)))
    (hRecv : ∀ opk, AtomBounds w (armRecv opk)
      (162000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap)
      (min F.K_on S.N_dh * 26 + 16)
      (80000 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 40 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap)))
    (hRo : armRo.cost ≤ 4420 * bits F.K_cap + 1600 ∧
      armRoRoot.cost ≤ 4420 * bits F.K_cap + 1600 ∧
      armRo.queries w samplerZeroQueryWeight = 0 ∧
      armRoRoot.queries w samplerZeroQueryWeight = 0 ∧
      armRo.size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) ∧
      armRoRoot.size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap)) :
    HandleBounds w S F
      (dispatchAuthQ (.var (.succ .zero) : Expr pqAtomicOps [σ, (authCodec S).Q] _)
        (baseArm (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
        (baseArm (fun mst u => m5CorruptB true F.K_on mst u))
        (baseArm (fun mst x => m5GenSpkB true F.K_on mst x))
        (baseArm (fun mst x => m5GenOpkB true F.K_on mst x))
        (armSend true) (armSend false) (armRecv true) (armRecv false)
        armRo armRoRoot (.ret (.pair aNoneAtomicE .v1))
        (baseArm (fun mst sk => m5RegisterB true mst sk))) := by
  let B0 := 162000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
  let Q0 := min F.K_on S.N_dh * 26 + 18
  have wrapBase := fun {arg : PT} (step : M5BaseStep arg) {C R Q Sz Lt : ℕ}
      hC hR hQ (hSzLt : (m5BaseStep0 step).size ≤ Sz ∧ compLitSize (m5BaseStep0 step) ≤ Lt)
      (hCB : (3 * C + 78 * R + 120) / 2 ≤ B0) (hQB : Q ≤ Q0) =>
    let ⟨hbC, hbQ, hbS⟩ := hBase step (C := C) (R := R) (Q := Q) (Sz := Sz) (Lt := Lt)
      hC hR hQ hSzLt.1 hSzLt.2
    (⟨by omega, hbQ.trans hQB, hbS⟩ : AtomBounds w (baseArm step) B0 Q0 (10 * Sz + Lt + 150))
  rcases wrapBase (fun mst u => m5InitPrin1KeyB true F.K_on mst u)
    (m5InitPrin1KeyB_cost_le true F.K_on _ _) (le_of_eq (m5InitPrin1KeyB_r64_eq true F.K_on _ _))
    (m5InitPrin1KeyB_prim_le true F.K_on _ _) (m5InitPrin1KeyB_size_le true F.K_on _ _)
    (by omega) (by omega) with ⟨w1C, w1Q, w1S⟩
  rcases wrapBase (fun mst u => m5CorruptB true F.K_on mst u)
    (m5CorruptB_cost_le true F.K_on _ _) (le_of_eq (m5CorruptB_r64_eq true F.K_on _ _))
    (le_of_eq (m5CorruptB_prim_eq true F.K_on _ _)) (m5CorruptB_size_le true F.K_on _ _)
    (by omega) (by omega) with ⟨w2C, w2Q, w2S⟩
  rcases wrapBase (fun mst x => m5GenSpkB true F.K_on mst x)
    (m5GenSpkB_cost_le true F.K_on _ _) (m5GenSpkB_r64_le true F.K_on _ _)
    (m5GenSpkB_prim_le true F.K_on _ _) (m5GenSpkB_size_le true F.K_on _ _)
    (by omega) (by omega) with ⟨w3C, w3Q, w3S⟩
  rcases wrapBase (fun mst x => m5GenOpkB true F.K_on mst x)
    (m5GenOpkB_cost_le true F.K_on _ _) (le_of_eq (m5GenOpkB_r64_eq true F.K_on _ _))
    (m5GenOpkB_prim_le true F.K_on _ _) (m5GenOpkB_size_le true F.K_on _ _)
    (by omega) (by omega) with ⟨w4C, w4Q, w4S⟩
  rcases wrapBase (fun mst sk => m5RegisterB true mst sk)
    (m5RegisterB_cost_le true _ _) (le_of_eq (m5RegisterB_r64_eq true _ _))
    (m5RegisterB_prim_le true _ _) (m5RegisterB_size_le true _ _)
    (by omega) (by omega) with ⟨w12C, w12Q, w12S⟩
  rcases hSend true with ⟨hSTC, hSTQ, hSTS⟩
  rcases hSend false with ⟨hSFC, hSFQ, hSFS⟩
  rcases hRecv true with ⟨hRTC, hRTQ, hRTS⟩
  rcases hRecv false with ⟨hRFC, hRFQ, hRFS⟩
  rcases hRo with ⟨hRoC, hRtC, hRoQ, hRtQ, hRoS, hRtS⟩
  have hAC := aNoneAtomicE_cost_le (Γ := [.unit, σ, authQueryAtomicTy])
  have hAS := aNoneAtomicE_size_le (Γ := [.unit, σ, authQueryAtomicTy])
  have hRev : AtomBounds w (Comp.ret (I := I)
      (.pair aNoneAtomicE (.v1 : Expr pqAtomicOps [.unit, σ, authQueryAtomicTy] _) :
        Expr pqAtomicOps [.unit, σ, authQueryAtomicTy] (.prod (authCodec S).R σ))) B0 Q0 30 := by
    refine ⟨?_, Nat.zero_le _, ?_⟩
    · change (aNoneAtomicE (Γ := [.unit, σ, authQueryAtomicTy])).cost + 1 + 1 + 1 ≤ B0
      omega
    · change (aNoneAtomicE (Γ := [.unit, σ, authQueryAtomicTy])).size + 1 + 1 + 1 ≤ 30
      omega
  dsimp only [HandleBounds, AtomBounds, authCodec] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s q hk
    exact (dispatchAuthQ_v1_costAt_kind1_le (S := S) (B₁ := 4420 * bits F.K_cap + 1600)
      _ _ _ _ _ _ _ _ _ _ _ _ s q .nil hk hRoC hRtC).trans (by omega)
  · refine (dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := B0)
      w1C w2C w3C w4C hSTC hSFC hRTC hRFC (by omega) (by omega) hRev.1 w12C).trans ?_
    simp only [Expr.cost]
    omega
  · exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ w samplerZeroQueryWeight (Q := Q0)
      w1Q w2Q w3Q w4Q (hSTQ.trans (by omega)) (hSFQ.trans (by omega))
      (hRTQ.trans (by omega)) (hRFQ.trans (by omega)) (by omega) (by omega) hRev.2.1 w12Q
  · refine (dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    simp only [Expr.size]
    omega

/-- Pure-`ℕ` top-level budget closer for `prfCkSend1KeyKindProg` and `prfMkSend1KeyKindProg`. -/
private theorem m5SendProg_budget_bounds (S : Setup) (b : QueryBudget)
    {cInit cHandle cFin qInit qHandle qFin sInit sHandle sFin : ℕ}
    (hInit : cInit ≤ 800 + 2 * bits (min b.q_total S.N_send_tot) ∧
      qInit = 0 ∧ sInit ≤ 2000 + 20 * bits (min b.q_total S.N_send_tot))
    (hHandle : let F := AuthKindFuels.ofBudget S b
      cHandle ≤ 162100 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro +
        8500 * bits F.K_cap ∧
      qHandle ≤ min F.K_on S.N_dh * 26 + 18 ∧
      sHandle ≤ 275000 + 540 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 120 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap))
    (hFin : let F := AuthKindFuels.ofBudget S b
      cFin ≤ 300 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
      qFin ≤ min F.K_on S.N_dh * 5 ∧
      sFin ≤ 6600 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh)) :
    let F := AuthKindFuels.ofBudget S b
    cInit + b.q_total * max 1 (cHandle + 32) + cFin ≤ stepCostBudget S b ∧
    qInit + b.q_total * qHandle + qFin ≤ primQueryBudget S b ∧
    sInit + sHandle + sFin ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) ∧
    cInit +
      authKindCounts b 0 * max 1 (162100 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh +
        825 * F.K_ro + 8500 * bits F.K_cap + 32) +
      authKindCounts b 1 * max 1 (4420 * bits F.K_cap + 1650 + 32) + cFin ≤
      stepCostBudgetSplit S b (b.q_ro + b.q_roRoot) := by
  rcases hInit with ⟨hInitC, hInitQ, hInitS⟩
  rcases hHandle with ⟨hHC, hHQ, hHS⟩
  rcases hFin with ⟨hFinC, hFinQ, hFinS⟩
  have hBits := ofBudget_size_bits_m5 S b
  dsimp only at hBits hHC hHQ hHS hFinC hFinQ hFinS ⊢
  set F := AuthKindFuels.ofBudget S b
  have hLog := bits_min_send_le_log_sess S b
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
    have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
    have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
    have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
    rw [Nat.max_eq_right (by omega)]
    have hStep : cHandle + 32 ≤
        187700 + 24325 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
    have hMul : b.q_total * (cHandle + 32) ≤
        187700 * b.q_total + 24325 * b.q_total ^ 2 +
          32768 * (b.q_total * min b.q_total S.N_dh) :=
      (Nat.mul_le_mul_left b.q_total hStep).trans (le_of_eq (by ring))
    have hKdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 :=
      Nat.pow_le_pow_left hKdh 2
    have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
    refine le_trans ?_ (stepCostBudget_ge_lead S b)
    omega
  · have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
    have hMul : b.q_total * qHandle ≤ b.q_total * (S.N_dh * 26 + 18) :=
      Nat.mul_le_mul_left b.q_total (by omega)
    unfold primQueryBudget
    clear * - hInitQ hHQ hFinQ hMin hMul
    nlinarith
  · rcases hBits with ⟨hkon, hkro, hsend, hmdh, havl⟩
    unfold reductionSizeBudget
    omega
  · have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
    have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
    have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
    have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
        F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
      avl_split_budget_le F.M_on F.M_off
    have hQ0 : authKindCounts b 0 = F.M_on := rfl
    have hQ1 : authKindCounts b 1 = F.M_off := rfl
    rw [hQ0, hQ1, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
    rw [hKdh, hKon] at hFinC ⊢
    have hOn : F.M_on * (162100 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro +
          8500 * bits F.K_cap + 32) ≤
        F.M_on * (160032 + 15825 * F.M_on + 32768 * F.M_dh + 825 * F.M_off +
          (8500 * bits F.K_cap + 2100)) :=
      Nat.mul_le_mul_left F.M_on (by omega)
    have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤
        F.M_off * (4420 * bits F.K_cap + 1750) :=
      Nat.mul_le_mul_left F.M_off (by omega)
    have hInitLog : cInit ≤ 804 + 2 * Nat.log 2 S.N_sess_tot := by omega
    refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
      _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
    change cInit + _ + _ + cFin ≤
      498016 * (F.M_on + 1) * (F.M_on + 1) +
        2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
        2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
        2 ^ 13 * F.M_off * F.M_on +
        2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
    clear * - hInitLog hFinC hAvl hOn hOff
    nlinarith

/-! ## Section 1: `prfCkSend1KeyKindProg` Cost, Query, Size, Block, and Per-Kind Bounds -/

section CkSendBounds

theorem sampleCkSendKC_cost_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).cost ≤ 600 := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem sampleCkSendKC_r64_eq {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  exact Nat.eq_zero_of_le_zero (by auto_ast)

theorem sampleCkSendKC_prim_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem sampleCkSendKC_size_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (chalP : Var Γ₃ (.prod (B 32) (B 32)))
    (p : Var Γ₄ preparedM5SendTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (sampleCkSendKC idx sc chalP p (Δ := Δ)).size ≤ 120 ∧
    compLitSize (sampleCkSendKC idx sc chalP p (Δ := Δ)) = 0 := by
  refine ⟨?_, Nat.eq_zero_of_le_zero ((comp_lit_le_astM _).trans (by auto_ast))⟩
  rw [comp_size_eq_astM]
  auto_ast

theorem ckSendKindInitC_bounds (S : Setup) (b : QueryBudget) :
    (ckSendKindInitC S b).cost ≤ 800 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (ckSendKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_send_tot) :=
  m5SendKindInitC_bounds tlAuthPrim tlAuthPrim_sizeLe primW primWS
    authPrimIfacePrimQueryWeight tlAuthPrim_primW S b (ckSendInitDslK S b.q_total)
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem syncCkSendShadowRespC_bounds (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy ckSendStTy)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncCkSendShadowRespC cap rsE roE).cost ≤ 8500 * bits cap + 2100 + rsE.cost + roE.cost ∧
    (syncCkSendShadowRespC cap rsE roE).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (syncCkSendShadowRespC cap rsE roE).size ≤ 3900 + 4 * bits (avlHeightCap cap) + rsE.size + roE.size :=
  syncSendShadowRespC_bounds authPrimIfacePrimQueryWeight cap
    (ckAtomMstE (.snd (.fst .v0))) rsE roE rfl rfl

theorem ckSendBaseArmC_bounds (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {C R Q Sz Lt : ℕ}
    (hC : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).cost ≤ C)
    (hR : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).queries
      (fun _ => 0) (sampR64W rfl) ≤ R)
    (hQ : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).queries
      (fun _ => 1) (fun _ => 0) ≤ Q)
    (hSz : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).size ≤ Sz)
    (hLt : compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)) ≤ Lt) :
    2 * (ckSendBaseArmC S step).cost ≤ 3 * C + 78 * R + 120 ∧
    (ckSendBaseArmC S step).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (ckSendBaseArmC S step).size ≤ 10 * Sz + Lt + 150 := by
  unfold ckSendBaseArmC
  exact m5SendBaseArmC_bounds (I := pqAuthPrimIface) authPrimIfacePrimQueryWeight step
    (fun c e => liftM5Comp1 tlAuthPrim c e) liftM5Comp1_tlAuthPrim_all _ _ hC hR hQ hSz hLt

theorem ckSendArm_ro_bounds (S : Setup) (F : AuthKindFuels) :
    (ckSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (ckSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (ckSendArm_roQuery S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendArm_roRootQuery S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (ckSendArm_roQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) ∧
    (ckSendArm_roRootQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) := by
  unfold ckSendArm_roQuery ckSendArm_roRootQuery
  exact m5SendArm_ro_bounds aiAuthPrim authPrimIfacePrimQueryWeight F _ _ _ _

theorem ckSendKindFinishC_bounds (S : Setup) (F : AuthKindFuels) :
    (ckSendKindFinishC S F).cost ≤
      300 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
    (ckSendKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 ∧
    (ckSendKindFinishC S F).size ≤
      6600 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  unfold ckSendKindFinishC
  exact m5SendKindFinishC_bounds (I := pqAuthPrimIface) authPrimIfacePrimQueryWeight S F
    (fun c e => liftM5Comp1 tlAuthPrim c e) liftM5Comp1_tlAuthPrim_all _

/-- Combined `HandleBounds` for `ckSendKindHandleC`. -/
private theorem ckSendKindHandleC_allBounds (S : Setup) (F : AuthKindFuels) :
    HandleBounds authPrimIfacePrimQueryWeight S F (ckSendKindHandleC S F) := by
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  unfold ckSendKindHandleC
  refine m5SendKindHandleC_allBounds pqAuthPrimIface ckSendShadowStTy authPrimIfacePrimQueryWeight
    S F (ckSendBaseArmC S)
    (fun {arg} step {_ _ _ _ _} hC hR hQ hSz hLt => ckSendBaseArmC_bounds S step hC hR hQ hSz hLt)
    (ckSendArm_send S F) (ckSendArm_recv S F)
    (ckSendArm_roQuery S F) (ckSendArm_roRootQuery S F)
    ?_ ?_ (ckSendArm_ro_bounds S F)
  · intro opk
    rcases m5Send_prep_ast_blocks S F.K_on F.K_ro opk with ⟨_hPc, _hPr, _hPp, _hPs, _hPl, _⟩
    exact bind_liftM5_bounds tlAuthPrim tlAuthPrim_sizeLe primW primWS
      authPrimIfacePrimQueryWeight tlAuthPrim_primW (ckSendArm_send S F opk)
      (ckSendLegSendC S F.K_on F.K_ro opk) (.pair (.fst .v1) .v0)
      (syncCkSendShadowRespC F.K_cap .v0 (.snd .v2)) rfl
      (C := 105000 + F.K_on * 3600 + min F.K_on S.N_dh * 1900 + F.K_ro * 550)
      (by auto_ast) (by auto_ast) (by auto_ast)
      (Sz := 3400 + 8 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
      (by auto_ast) (Lt := 180) (by auto_ast)
      (syncCkSendShadowRespC_bounds F.K_cap .v0 (.snd .v2))
  · intro opk
    rcases m5Send_prep_ast_blocks S F.K_on F.K_ro opk with
      ⟨_, _, _, _, _, _hPc, _hPr, _hPp, _hPs, _hPl⟩
    let Γr := [embedTy RSM5, authRecvQAtomicTy, ckSendShadowStTy, authQueryAtomicTy]
    have hSyC := syncM5ShadowRespC_cost_le (I := pqAuthPrimIface) (Γ := Γr) F.K_cap .v0 (.snd .v2)
    have hSyQ := syncM5ShadowRespC_queries_zero (I := pqAuthPrimIface) (Γ := Γr)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight F.K_cap .v0 (.snd .v2)
    have hSyS := syncM5ShadowRespC_size_le (I := pqAuthPrimIface) (Γ := Γr) F.K_cap .v0 (.snd .v2)
    refine bind_liftM5_bounds tlAuthPrim tlAuthPrim_sizeLe primW primWS
      authPrimIfacePrimQueryWeight tlAuthPrim_primW (ckSendArm_recv S F opk)
      (ckSendLegRecvC S F.K_on F.K_ro opk) (.pair (ckAtomMstE (.fst .v1)) .v0)
      (.bind (syncM5ShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0))))) rfl
      (C := 87000 + F.K_on * 470 + min F.K_on S.N_dh * 28200 + F.K_ro * 550)
      (by auto_ast) (by auto_ast) (by auto_ast)
      (Sz := 5100 + 11 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
      (by auto_ast) (Lt := 150) (by auto_ast)
      (BPost := 8500 * bits F.K_cap + 2200) (SzPost := 4000 + 4 * bits (avlHeightCap F.K_cap)) ?_
    dsimp only [Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0, Expr.v2, Expr.v3]
      at hSyC hSyS ⊢
    exact ⟨by omega, (Nat.add_zero _).trans hSyQ, by omega⟩

theorem prfCkSend1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  (m5SendProg_budget_bounds S b (ckSendKindInitC_bounds S b)
    (ckSendKindHandleC_allBounds S _).2 (ckSendKindFinishC_bounds S _)).1

theorem prfCkSend1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  (m5SendProg_budget_bounds S b (ckSendKindInitC_bounds S b)
    (ckSendKindHandleC_allBounds S _).2 (ckSendKindFinishC_bounds S _)).2.1

theorem prfCkSend1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (m5SendProg_budget_bounds S b (ckSendKindInitC_bounds S b)
    (ckSendKindHandleC_allBounds S _).2 (ckSendKindFinishC_bounds S _)).2.2.1

theorem prfCkSend1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : ℕ) :
    GRedBlockBounded S b ℓ (prfCkSend1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le
    ((rfl : pqAuthPrimIface.smp = _root_.ReductionDsl.pqAtomicSamplers) ▸
      pqAtomicSamplers_sizeHonest)
    one_le_pqAuthPrimIface_qCost one_le_pqAtomicSamplers_sCost S b ℓ (prfCkSend1KeyKindProg S b)
    (prfCkSend1KeyKindProg_totalCost_le_stepCostBudget S b)
    (prfCkSend1KeyKindProg_size_le S b)
    (_root_.Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (_root_.Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (prfCkSend1KeyKindProg_fix S b)

theorem prfCkSend1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  costBoundedByKind_fin2_of_armCosts (prfCkSend1KeyKindProg S b) authQueryKind (authKindCounts b)
    (fun _ _ _ => (Comp.costAt_le_cost _ _).trans (ckSendKindHandleC_allBounds S _).2.1)
    (ckSendKindHandleC_allBounds S _).1
    (m5SendProg_budget_bounds S b (ckSendKindInitC_bounds S b)
      (ckSendKindHandleC_allBounds S _).2 (ckSendKindFinishC_bounds S _)).2.2.2

end CkSendBounds

/-! ## Section 2: `prfMkSend1KeyKindProg` Cost, Query, Size, Block, and Per-Kind Bounds -/

section MkSendBounds

/-- Builds a 5-part `pqSig` leg metric bundle from `astCompW`/`astCompM` bounds. -/
private theorem legBounds_of_ast {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers)
    (w : I.Tag → ℕ) {Γ : List PT} {r : PT} (c : Comp pqxdhOps I Γ r) {C Q Sz Lt : ℕ}
    (hC : astCompW (dslCostSpec I) c ≤ C)
    (hR : astCompW (sqWeightSpec I (sampR64W hsmp) (fun _ => 0)) c ≤ 0)
    (hQ : astCompW (sqWeightSpec I (fun _ => 0) w) c ≤ Q)
    (hS : astCompM (dslSizeSpec I) c ≤ Sz)
    (hL : astCompM (litSpec I) c ≤ Lt) :
    c.cost ≤ C ∧ c.queries (fun _ => 0) (sampR64W hsmp) = 0 ∧
      c.queries w (fun _ => 0) ≤ Q ∧ c.size ≤ Sz ∧ compLitSize c ≤ Lt := by
  rw [comp_cost_eq_astW, comp_queries_eq_astW, comp_size_eq_astM]
  refine ⟨hC, Nat.eq_zero_of_le_zero hR, ?_, hS, (comp_lit_le_astM c).trans hL⟩
  erw [comp_queries_eq_astW]
  exact hQ

theorem mapComp_tlPrfMk_cost_le {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    2 * (Comp.cost (O := pqAtomicOps) (I := pqPrfMkIface) (mapComp tlPrfMk c)) ≤
      3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W rfl) :=
  mapComp_cost_two_mul_le tlPrfMk c

theorem mapComp_tlPrfMk_queries_le {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    (Comp.queries (O := pqAtomicOps) (I := pqPrfMkIface)
      authChalIfacePrimQueryWeight samplerZeroQueryWeight (mapComp tlPrfMk c)) ≤
      c.queries chalIfacePrimQueryWeight (fun _ => 0) :=
  mapComp_queries_le tlPrfMk chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlPrfMk_primW c

theorem mapComp_tlPrfMk_size_le {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    (Comp.size (O := pqAtomicOps) (I := pqPrfMkIface) (mapComp tlPrfMk c)) ≤
      10 * c.size + compLitSize c :=
  mapComp_size_le tlPrfMk tlPrfMk_sizeLe c

theorem liftM5Comp1_tlPrfMk_cost_le {a r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (@Comp.cost _ _ _ _ pqPrfMkIface Γ (embedTy r) (liftM5Comp1 tlPrfMk c e)) ≤
      2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W rfl) :=
  liftM5Comp1_cost_two_mul_le tlPrfMk c e

theorem liftM5Comp1_tlPrfMk_queries_le {a r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.queries _ _ _ _ pqPrfMkIface authChalIfacePrimQueryWeight samplerZeroQueryWeight
      Γ (embedTy r) (liftM5Comp1 tlPrfMk c e)) ≤
      c.queries chalIfacePrimQueryWeight (fun _ => 0) :=
  liftM5Comp1_queries_le tlPrfMk chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlPrfMk_primW c e

theorem liftM5Comp1_tlPrfMk_size_le {a r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.size _ _ _ _ pqPrfMkIface Γ (embedTy r) (liftM5Comp1 tlPrfMk c e)) ≤
      e.size + 2 + 10 * c.size + compLitSize c :=
  liftM5Comp1_size_le tlPrfMk tlPrfMk_sizeLe c e

theorem liftM5PrimChal1_tlPrfMk_cost_le {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (@Comp.cost _ _ _ _ pqPrfMkIface Γ (embedTy r) (liftM5PrimChal1 tlPrfMk c e)) ≤
      2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W rfl) :=
  liftM5PrimChal1_cost_two_mul_le tlPrfMk c e

theorem liftM5PrimChal1_tlPrfMk_queries_le {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.queries _ _ _ _ pqPrfMkIface authChalIfacePrimQueryWeight samplerZeroQueryWeight
      Γ (embedTy r) (liftM5PrimChal1 tlPrfMk c e)) ≤
      c.queries (fun _ => 1) (fun _ => 0) :=
  liftM5PrimChal1_queries_le tlPrfMk chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlPrfMk_primW c e

theorem liftM5PrimChal1_tlPrfMk_size_le {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (@Comp.size _ _ _ _ pqPrfMkIface Γ (embedTy r) (liftM5PrimChal1 tlPrfMk c e)) ≤
      e.size + 2 + 10 * c.size + compLitSize c :=
  liftM5PrimChal1_size_le tlPrfMk tlPrfMk_sizeLe c e

theorem sampleCkG3_7KC_bounds {Γ₁ Γ₂ Δ : List PT}
    (isIdeal : Var Γ₁ .bool) (ck1_0 : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)).cost ≤ 600 ∧
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)).size ≤ 60 ∧
    compLitSize (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)) = 0 := by
  have h := legBounds_of_ast (I := pqPrimIface) rfl (fun _ => 1)
    (sampleCkG3_7KC isIdeal ck1_0 (Δ := Δ)) (C := 600) (Q := 2) (Sz := 60) (Lt := 0)
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Nat.eq_zero_of_le_zero h.2.2.2.2⟩

theorem sampleMkSendChalKC_bounds {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (sc : Var Γ₂ .nat) (isIdeal : Var Γ₃ .bool)
    (mkSeed : Var Γ₄ (B 32)) (salt? : Var Γ₅ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)).cost ≤ 700 ∧
    (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 1 ∧
    (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)).size ≤ 80 ∧
    compLitSize (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ)) = 0 := by
  have _hLc := @astW_cost_liftPrimComp
  have _hLr := @astW_q_liftPrimComp_r64
  have _hLq := @astW_q_liftPrimComp_chalPrim
  have _hLs := @astM_size_liftPrimComp
  have _hLl := @astM_lit_liftPrimComp
  have h := legBounds_of_ast (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) rfl
    chalIfacePrimQueryWeight (sampleMkSendChalKC idx sc isIdeal mkSeed salt? (Δ := Δ))
    (C := 700) (Q := 1) (Sz := 80) (Lt := 0)
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Nat.eq_zero_of_le_zero h.2.2.2.2⟩

theorem evalTypeAMkChalKC_bounds (K_on : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy) (mst : Var Γ₃ authM5StateTy)
    (sess : Var Γ₄ idealAuthSessionTy) (salt? : Var Γ₅ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).cost ≤ 1200 + K_on * 240 ∧
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 1 ∧
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).size ≤ 650 + 2 * bits K_on ∧
    compLitSize (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)) ≤ 200 := by
  have _hLc := @astW_cost_liftPrimComp
  have _hLr := @astW_q_liftPrimComp_r64
  have _hLq := @astW_q_liftPrimComp_chalPrim
  have _hLs := @astM_size_liftPrimComp
  have _hLl := @astM_lit_liftPrimComp
  exact legBounds_of_ast (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) rfl
    chalIfacePrimQueryWeight _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem evalRecvScheduleMkChalKC_bounds (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy)
    (mst : Var Γ₃ authM5StateTy) (p : Var Γ₄ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).cost ≤
      52500 + K_on * 250 + K_ro * 550 ∧
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤ 5 ∧
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).size ≤
      3500 + 4 * bits K_on + 4 * bits K_ro ∧
    compLitSize (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)) ≤ 240 := by
  have _hLc := @astW_cost_liftPrimComp
  have _hLr := @astW_q_liftPrimComp_r64
  have _hLq := @astW_q_liftPrimComp_chalPrim
  have _hLs := @astM_size_liftPrimComp
  have _hLl := @astM_lit_liftPrimComp
  exact legBounds_of_ast (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) rfl
    chalIfacePrimQueryWeight _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem mkSendKindInitC_bounds (S : Setup) (b : QueryBudget) :
    (mkSendKindInitC S b).cost ≤ 800 + 2 * bits (min b.q_total S.N_send_tot) ∧
    (mkSendKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_send_tot) :=
  m5SendKindInitC_bounds tlPrfMk tlPrfMk_sizeLe chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlPrfMk_primW S b (mkSendInitDslK S b.q_total)
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem syncMkSendShadowRespC_bounds (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy mkSendStTy)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncMkSendShadowRespC cap rsE roE).cost ≤ 8500 * bits cap + 2100 + rsE.cost + roE.cost ∧
    (syncMkSendShadowRespC cap rsE roE).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (syncMkSendShadowRespC cap rsE roE).size ≤ 3900 + 4 * bits (avlHeightCap cap) + rsE.size + roE.size :=
  syncSendShadowRespC_bounds authChalIfacePrimQueryWeight cap
    (mkAtomMstE (.snd (.fst .v0))) rsE roE rfl rfl

theorem mkSendBaseArmC_bounds (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {C R Q Sz Lt : ℕ}
    (hC : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).cost ≤ C)
    (hR : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).queries
      (fun _ => 0) (sampR64W rfl) ≤ R)
    (hQ : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).queries
      (fun _ => 1) (fun _ => 0) ≤ Q)
    (hSz : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)).size ≤ Sz)
    (hLt : compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] authM5StateTy)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] arg)) ≤ Lt) :
    2 * (mkSendBaseArmC S step).cost ≤ 3 * C + 78 * R + 120 ∧
    (mkSendBaseArmC S step).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (mkSendBaseArmC S step).size ≤ 10 * Sz + Lt + 150 := by
  unfold mkSendBaseArmC
  exact m5SendBaseArmC_bounds (I := pqPrfMkIface) authChalIfacePrimQueryWeight step
    (fun c e => liftM5PrimChal1 tlPrfMk c e)
    (fun c e => ⟨liftM5PrimChal1_tlPrfMk_cost_le c e, liftM5PrimChal1_tlPrfMk_queries_le c e,
      liftM5PrimChal1_tlPrfMk_size_le c e⟩)
    _ _ hC hR hQ hSz hLt

theorem mkSendArm_ro_bounds (S : Setup) (F : AuthKindFuels) :
    (mkSendArm_roQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (mkSendArm_roRootQuery S F).cost ≤ 4420 * bits F.K_cap + 1600 ∧
    (mkSendArm_roQuery S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendArm_roRootQuery S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
    (mkSendArm_roQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) ∧
    (mkSendArm_roRootQuery S F).size ≤ 2500 + 2 * bits (avlHeightCap F.K_cap) := by
  unfold mkSendArm_roQuery mkSendArm_roRootQuery
  exact m5SendArm_ro_bounds aiPrfMk authChalIfacePrimQueryWeight F _ _ _ _

theorem mkSendKindFinishC_bounds (S : Setup) (F : AuthKindFuels) :
    (mkSendKindFinishC S F).cost ≤
      300 + min F.K_on S.N_dh * 630 + min F.K_on S.N_dh ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267 ∧
    (mkSendKindFinishC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 ∧
    (mkSendKindFinishC S F).size ≤
      6600 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  unfold mkSendKindFinishC
  exact m5SendKindFinishC_bounds (I := pqPrfMkIface) authChalIfacePrimQueryWeight S F
    (fun c e => liftM5PrimChal1 tlPrfMk c e)
    (fun c e => ⟨liftM5PrimChal1_tlPrfMk_cost_le c e, liftM5PrimChal1_tlPrfMk_queries_le c e,
      liftM5PrimChal1_tlPrfMk_size_le c e⟩) _

/-- Combined `HandleBounds` for `mkSendKindHandleC`. -/
private theorem mkSendKindHandleC_allBounds (S : Setup) (F : AuthKindFuels) :
    HandleBounds authChalIfacePrimQueryWeight S F (mkSendKindHandleC S F) := by
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  have hMd : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  have _hLc := @astW_cost_liftPrimComp
  have _hLr := @astW_q_liftPrimComp_r64
  have _hLq := @astW_q_liftPrimComp_chalPrim
  have _hLs := @astM_size_liftPrimComp
  have _hLl := @astM_lit_liftPrimComp
  unfold mkSendKindHandleC
  refine m5SendKindHandleC_allBounds pqPrfMkIface mkSendShadowStTy authChalIfacePrimQueryWeight
    S F (mkSendBaseArmC S)
    (fun {arg} step {_ _ _ _ _} hC hR hQ hSz hLt => mkSendBaseArmC_bounds S step hC hR hQ hSz hLt)
    (mkSendArm_send S F) (mkSendArm_recv S F)
    (mkSendArm_roQuery S F) (mkSendArm_roRootQuery S F)
    ?_ ?_ (mkSendArm_ro_bounds S F)
  · intro opk
    rcases m5Send_prep_ast_blocks S F.K_on F.K_ro opk with ⟨_hPc, _hPr, _hPp, _hPs, _hPl, _⟩
    exact bind_liftM5_bounds tlPrfMk tlPrfMk_sizeLe chalIfacePrimQueryWeight (fun _ => 0)
      authChalIfacePrimQueryWeight tlPrfMk_primW (mkSendArm_send S F opk)
      (mkSendLegSendC S F.K_on F.K_ro opk) (.pair (.fst .v1) .v0)
      (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2)) rfl
      (C := 106000 + F.K_on * 3600 + min F.K_on S.N_dh * 1900 + F.K_ro * 550)
      (by auto_ast) (by auto_ast) (by auto_ast)
      (Sz := 3600 + 8 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro)
      (by auto_ast) (Lt := 180) (by auto_ast)
      (syncMkSendShadowRespC_bounds F.K_cap .v0 (.snd .v2))
  · intro opk
    rcases m5Send_prep_ast_blocks S F.K_on F.K_ro opk with
      ⟨_, _, _, _, _, _hPc, _hPr, _hPp, _hPs, _hPl⟩
    exact bind_liftM5_bounds tlPrfMk tlPrfMk_sizeLe chalIfacePrimQueryWeight (fun _ => 0)
      authChalIfacePrimQueryWeight tlPrfMk_primW (mkSendArm_recv S F opk)
      (mkSendLegRecvC S F.K_on F.K_ro opk) (.pair (.fst .v1) .v0)
      (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2)) rfl
      (C := 88000 + F.K_on * 570 + min F.K_on S.N_dh * 28200 + F.K_ro * 550)
      (by auto_ast) (by auto_ast) (by auto_ast)
      (Sz := 7500 + 14 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 4 * bits F.K_ro)
      (by auto_ast) (Lt := 400) (by auto_ast)
      (syncMkSendShadowRespC_bounds F.K_cap .v0 (.snd .v2))

theorem prfMkSend1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  (m5SendProg_budget_bounds S b (mkSendKindInitC_bounds S b)
    (mkSendKindHandleC_allBounds S _).2 (mkSendKindFinishC_bounds S _)).1

theorem prfMkSend1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  (m5SendProg_budget_bounds S b (mkSendKindInitC_bounds S b)
    (mkSendKindHandleC_allBounds S _).2 (mkSendKindFinishC_bounds S _)).2.1

theorem prfMkSend1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (m5SendProg_budget_bounds S b (mkSendKindInitC_bounds S b)
    (mkSendKindHandleC_allBounds S _).2 (mkSendKindFinishC_bounds S _)).2.2.1

theorem prfMkSend1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : ℕ) :
    GRedBlockBounded S b ℓ (prfMkSend1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le
    ((rfl : pqPrfMkIface.smp = _root_.ReductionDsl.pqAtomicSamplers) ▸
      pqAtomicSamplers_sizeHonest)
    (one_le_pqAuthChalIface_qCost one_le_msgKeyPrfOracle_qCost)
    one_le_pqAtomicSamplers_sCost S b ℓ (prfMkSend1KeyKindProg S b)
    (prfMkSend1KeyKindProg_totalCost_le_stepCostBudget S b)
    (prfMkSend1KeyKindProg_size_le S b)
    (_root_.Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_msgKeyPrf S)
    (_root_.Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (prfMkSend1KeyKindProg_fix S b)

theorem prfMkSend1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  costBoundedByKind_fin2_of_armCosts (prfMkSend1KeyKindProg S b) authQueryKind (authKindCounts b)
    (fun _ _ _ => (Comp.costAt_le_cost _ _).trans (mkSendKindHandleC_allBounds S _).2.1)
    (mkSendKindHandleC_allBounds S _).1
    (m5SendProg_budget_bounds S b (mkSendKindInitC_bounds S b)
      (mkSendKindHandleC_allBounds S _).2 (mkSendKindFinishC_bounds S _)).2.2.2

end MkSendBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost
