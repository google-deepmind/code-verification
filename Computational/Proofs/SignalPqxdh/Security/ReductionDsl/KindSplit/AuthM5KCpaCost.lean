/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost, Query, Size, Block, and Per-Kind Bounds for `aeadCpaM5_1KeyKindProg`

Proves all syntactic two-stage `Auth1KeyCostedReductionBounds` obligations for the Audit M5
`AeadIndCpa` reduction `aeadCpaM5_1KeyKindProg`:
- `aeadCpaM5_1KeyKindProg_size_le`,
- `aeadCpaM5_1KeyKindProg_totalCost_le_stepCostBudget`,
- `aeadCpaM5_1KeyKindProg_q_prim`,
- `aeadCpaM5_1KeyKindProg_blocks` (`GRed2BlockBounded`),
- `aeadCpaM5_1KeyKindProg_costByKind` (`CostBoundedByKind`).

Also exports shared lifting, recv/send body, dispatch, and two-stage closer lemmas reused by
`AuthM5KCpaHCost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost

open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authSpec authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetSplit primQueryBudget GRed2BlockBounded
  authQueryKind authKindCounts authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp TwoStageCostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers_sizeHonest PB bits reductionSizeBudget)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (twoStageCostBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy exprLitSize compLitSize pqOpLitSize tlAuthPrim aiAuthPrim
  tlAuthPrim_primW tlAuthPrim_sizeLe gred2BlockBounded_atomic_of_totalCost_le
  one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost sampR64W samplerZeroQueryWeight_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV eLet eCaseOpt litB natLt isSomeE pkbOpkB? aNone
  samplePrim queryPrim primW primWS preKeyBundleTy sendQTy recvQTy recvFinishTagTy
  cost_litB cost_letC queries_letC)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompW astCompM sqWeightSpec)
open AuthCoreK (AuthKindFuels roBothAvlTy aNoneAtomicE
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy dispatchAuthQ)
open AuthM5KBase (authM5StateTy RSM5 authM5ShadowStTy syncM5ShadowRespC
  preparedM5SendTy preparedM5RecvTy m5RecvSchedResTy m5Upd m5Irc m5Mkc pmrHstDec pmrTag
  dummyMsgKeysE prepareAuthM5SendKC prepareAuthM5RecvKC finishAuthM5RecvKC)
open AuthM5KCpa (m5CpaMetaTy m5CpaShadowStTy m5CpaPayloadAtomTy
  m5CpaEraseEventsE m5GetDBytesE cmIdx cmSendCount m5CpaSampleCkKC
  evalRecvScheduleForcedNoneKC m5CpaRecvKC m5CpaRecvClosedKC m5CpaFinishNormalSendKC
  m5CpaFinishPreSendKC m5CpaSendPreKC m5CpaSendPostKC m5CpaInitLegC m5CpaChDoneLegC
  m5CpaResumeLegC cpaM5WrapInl cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC cpaM5RecvArmC
  cpaM5SendPreArmC cpaM5SendPostArmC cpaM5KindInitC cpaM5KindHandlePreC cpaM5KindChDoneC
  cpaM5KindResumeC cpaM5KindHandlePostC cpaM5KindFinishC aeadCpaM5_1KeyKindProg)
open PqAstSpecs (dslSizeSpec dslCostSpec litSpec expr_size_eq_astM comp_size_eq_astM
  expr_cost_eq_astW comp_cost_eq_astW comp_queries_eq_astW expr_lit_eq_astM comp_lit_le_astM
  v_cost v_size v_litSize pqxdhOps_opSize_inl sampR64W_tlAuthPrim
  emptyRoBothAvlE_cost_le emptyRoBothAvlE_size_le aNoneAtomicE_cost_le aNoneAtomicE_size_le
  ofBudget_size_bits_m5 stepCostBudget_ge_lead bits_min_send_le_log_sess)

/-! ## Section 1: Shared Predicates, Budget, and Atomic Lifting Helpers -/

/-- Two-stage costed reduction type shared by `aeadCpaM5_1KeyKindProg` and `aeadCpaM5_1KeyKindProgH`. -/
abbrev CpaM5TwoStageRed (S : Setup) :=
  TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
    .unit .unit .bool
    (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
    (.opt (PB authMaxWireLen)) .bool

/-- Bundled cost, zero-`.random64`, primitive-query, size, and literal-size bounds on a legacy `pqxdhOps` `Comp`. -/
abbrev LegBounds {Γ : List PT} {r : PT} (c : Comp pqxdhOps pqPrimIface Γ r) (C Q Z L : ℕ) : Prop :=
  c.cost ≤ C ∧ c.queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    c.queries (fun _ => 1) (fun _ => 0) ≤ Q ∧ c.size ≤ Z ∧ compLitSize c ≤ L

/-- Bundled cost, primitive-query, and size bounds on an atomic `pqAtomicOps` `Comp`. -/
abbrev AtomBounds {Γ : List (Ty pqAtomicSig)} {r : Ty pqAtomicSig}
    (m : Comp pqAtomicOps pqAuthPrimIface Γ r) (B Q Z : ℕ) : Prop :=
  m.cost ≤ B ∧ m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧ m.size ≤ Z

/-- Builds a `LegBounds` bundle from `astCompW`/`astCompM` bounds proved via `auto_ast`. -/
theorem legBounds_of_ast {Γ : List PT} {r : PT} (c : Comp pqxdhOps pqPrimIface Γ r)
    {C Q Z L : ℕ}
    (hC : astCompW (dslCostSpec pqPrimIface) c ≤ C)
    (hR : astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0)) c = 0)
    (hQ : astCompW (sqWeightSpec pqPrimIface (fun _ => 0) (fun _ => 1)) c ≤ Q)
    (hZ : astCompM (dslSizeSpec pqPrimIface) c ≤ Z)
    (hL : astCompM (litSpec pqPrimIface) c ≤ L) :
    LegBounds c C Q Z L := by
  rw [LegBounds, comp_cost_eq_astW, comp_queries_eq_astW, comp_queries_eq_astW, comp_size_eq_astM]
  exact ⟨hC, hR, hQ, hZ, (comp_lit_le_astM c).trans hL⟩

theorem ofBudget_cpa_size_bits (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧
      bits (min b.q_total S.N_send_tot) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧
      bits (avlHeightCap F.K_cap) ≤ B :=
  ofBudget_size_bits_m5 S b

/-- Shared variable size-tail expression for per-query handlers (`handlePre`/`handlePost`). -/
abbrev CpaM5HandleSizeTail (S : Setup) (F : AuthKindFuels) : ℕ :=
  440 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) + 80 * bits F.K_ro +
    20 * bits (avlHeightCap F.K_cap)

/-- Bundled atomic cost, query, and size bounds for `liftM5Comp1 tlAuthPrim c e`. -/
theorem cpaM5_lift_bounds {a r : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a)) (E : ℕ)
    {C Q Z L B Q' Z' : ℕ} (hc : LegBounds c C Q Z L)
    (hB : 2 * E + 3 * C + 6 ≤ 2 * B) (hQ : Q ≤ Q') (hZ : E + 10 * Z + L + 20 ≤ Z')
    (he : e.cost ≤ E ∧ e.size ≤ E := by exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩) :
    AtomBounds (AuthM5KBase.liftM5Comp1 tlAuthPrim c e :
      Comp pqAtomicOps pqAuthPrimIface Γ (embedTy r)) B Q' Z' := by
  have hC := AuthM5KBaseCost.liftM5Comp1_cost_two_mul_le tlAuthPrim c e
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp, hc.2.1] at hC
  have hQm : (AuthM5KBase.liftM5Comp1 tlAuthPrim c e :
      Comp pqAtomicOps pqAuthPrimIface Γ (embedTy r)).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
    rw [samplerZeroQueryWeight_eq]
    exact le_trans (AuthM5KBaseCost.liftM5Comp1_queries_le tlAuthPrim primW primWS
      authPrimIfacePrimQueryWeight tlAuthPrim_primW c e) hc.2.2.1
  have hSz := AuthM5KBaseCost.liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe c e
  exact ⟨by omega, hQm.trans hQ, by omega⟩

/-- Shared `AtomBounds` for `.bind (syncM5ShadowRespC cap rsmE roE) (.ret retE)`. -/
theorem cpaM5_syncPost_bounds {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (cap : ℕ)
    (rsmE : Expr pqAtomicOps Γ (embedTy RSM5)) (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (retE : Expr pqAtomicOps (.prod authRespAtomicTy authM5ShadowStTy :: Γ) out)
    (hrsm : rsmE.cost ≤ 4 ∧ rsmE.size ≤ 4 := by exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)
    (hro : roE.cost ≤ 5 ∧ roE.size ≤ 5 := by exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)
    (hret : retE.cost ≤ 15 ∧ retE.size ≤ 15 := by exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩) :
    AtomBounds (.bind (syncM5ShadowRespC (I := pqAuthPrimIface) cap rsmE roE) (.ret retE) :
      Comp pqAtomicOps pqAuthPrimIface Γ out)
      (8500 * bits cap + 2076) 0 (3886 + 4 * bits (avlHeightCap cap)) := by
  have hC := AuthM5KBaseCost.syncM5ShadowRespC_cost_le (I := pqAuthPrimIface) cap rsmE roE
  have hQ := AuthM5KBaseCost.syncM5ShadowRespC_queries_zero (I := pqAuthPrimIface)
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight cap rsmE roE
  have hZ := AuthM5KBaseCost.syncM5ShadowRespC_size_le (I := pqAuthPrimIface) cap rsmE roE
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size]
  omega

private theorem cpaM5_syncLift_bounds {a r : PT} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (cap : ℕ) (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a)) (E : ℕ)
    (post : Comp pqAtomicOps pqAuthPrimIface (embedTy r :: Γ) out)
    {C Q Z L B Q' Z' : ℕ} (hc : LegBounds c C Q Z L)
    (hP : AtomBounds post (8500 * bits cap + 2076) 0 (3886 + 4 * bits (avlHeightCap cap)))
    (hB : 2 * E + 3 * C + 17000 * bits cap + 4160 ≤ 2 * B) (hQ : Q ≤ Q')
    (hZ : E + 10 * Z + L + 4 * bits (avlHeightCap cap) + 3907 ≤ Z')
    (he : e.cost ≤ E ∧ e.size ≤ E := by exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩) :
    AtomBounds (.bind (AuthM5KBase.liftM5Comp1 tlAuthPrim c e) post :
      Comp pqAtomicOps pqAuthPrimIface Γ out) B Q' Z' := by
  have hL := cpaM5_lift_bounds c e E hc (B := E + (3 * C + 7) / 2) (Q' := Q) (Z' := E + 10 * Z + L + 20)
    (by omega) le_rfl (by omega) he
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size] at hL hP ⊢
  omega

/-- Shared `AtomBounds` for `.bind (liftM5Comp1 tlAuthPrim c e) (.caseSum .v0 postL (.ret retR))`. -/
theorem cpaM5_caseSumSyncLift_bounds {a rL rR : PT} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (cap : ℕ) (c : Comp pqxdhOps pqPrimIface [a] (.sum rL rR)) (e : Expr pqAtomicOps Γ (embedTy a)) (E : ℕ)
    (postL : Comp pqAtomicOps pqAuthPrimIface (embedTy rL :: embedTy (.sum rL rR) :: Γ) out)
    (retR : Expr pqAtomicOps (embedTy rR :: embedTy (.sum rL rR) :: Γ) out)
    {C Q Z L B Q' Z' : ℕ} (hc : LegBounds c C Q Z L)
    (hL : AtomBounds postL (8500 * bits cap + 2076) 0 (3886 + 4 * bits (avlHeightCap cap)))
    (hB : 2 * E + 3 * C + 17000 * bits cap + 4192 ≤ 2 * B) (hQ : Q ≤ Q')
    (hZ : E + 10 * Z + L + 4 * bits (avlHeightCap cap) + 3924 ≤ Z')
    (he : e.cost ≤ E ∧ e.size ≤ E := by exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)
    (hR : retR.cost ≤ 12 ∧ retR.size ≤ 12 := by exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩) :
    AtomBounds (.bind (AuthM5KBase.liftM5Comp1 tlAuthPrim c e) (.caseSum .v0 postL (.ret retR)) :
      Comp pqAtomicOps pqAuthPrimIface Γ out) B Q' Z' := by
  have hLift := cpaM5_lift_bounds c e E hc (B := E + (3 * C + 7) / 2) (Q' := Q) (Z' := E + 10 * Z + L + 20)
    (by omega) le_rfl (by omega) he
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0] at hLift hL ⊢
  omega

private theorem cpaM5_wrapInl_bounds {a r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqAuthPrimIface Γ a) :
    (Comp.bind m (.ret (.inl .v0)) : Comp pqAtomicOps pqAuthPrimIface Γ (.sum a r)).cost ≤ m.cost + 4 ∧
    (Comp.bind m (.ret (.inl .v0)) : Comp pqAtomicOps pqAuthPrimIface Γ (.sum a r)).queries
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ∧
    (Comp.bind m (.ret (.inl .v0)) : Comp pqAtomicOps pqAuthPrimIface Γ (.sum a r)).size ≤ m.size + 4 := by
  simp only [Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0, Nat.add_zero]
  exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- Shared `AtomBounds` transfer through `.bind m (.ret (.inl .v0))`. -/
theorem cpaM5_wrapInl_atomBounds {a r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface Γ a} {B Q Z B' Z' : ℕ}
    (hm : AtomBounds m B Q Z) (hB : B + 4 ≤ B') (hZ : Z + 4 ≤ Z') :
    AtomBounds (Comp.bind m (.ret (.inl .v0)) : Comp pqAtomicOps pqAuthPrimIface Γ (.sum a r)) B' Q Z' := by
  have hw := cpaM5_wrapInl_bounds (r := r) m
  exact ⟨by omega, by omega, by omega⟩

/-- Shared `AtomBounds` for the post-stage reveal arm `.ret (.pair aNoneAtomicE .v1)`. -/
theorem cpaM5_revArm_bounds {σ : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {B Q : ℕ}
    (hB : 25 ≤ B) :
    AtomBounds (.ret (.pair aNoneAtomicE .v1) :
      Comp pqAtomicOps pqAuthPrimIface (.unit :: σ :: Γ) (.prod authRespAtomicTy σ)) B Q 25 := by
  have hNC := aNoneAtomicE_cost_le (Γ := .unit :: σ :: Γ)
  have hNZ := aNoneAtomicE_size_le (Γ := .unit :: σ :: Γ)
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v1]
  omega

/-- Shared `AtomBounds` for the pre-stage reveal arm `.ret (.inl (.pair aNoneAtomicE .v1))`. -/
theorem cpaM5_revInlArm_bounds {σ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {B Q : ℕ}
    (hB : 26 ≤ B) :
    AtomBounds (.ret (.inl (.pair aNoneAtomicE .v1)) :
      Comp pqAtomicOps pqAuthPrimIface (.unit :: σ :: Γ) (.sum (.prod authRespAtomicTy σ) r)) B Q 26 := by
  have hNC := aNoneAtomicE_cost_le (Γ := .unit :: σ :: Γ)
  have hNZ := aNoneAtomicE_size_le (Γ := .unit :: σ :: Γ)
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v1]
  omega

/-! ## Section 2: Exported `pqxdhOps` Subroutines -/

theorem m5CpaEraseEventsE_cost {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    (m5CpaEraseEventsE m).cost ≤ m.cost + 400 := by
  rw [expr_cost_eq_astW pqPrimIface, expr_cost_eq_astW pqPrimIface m]
  auto_ast

theorem m5CpaEraseEventsE_size_le {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy) :
    (m5CpaEraseEventsE m).size ≤ m.size + 320 ∧
    exprLitSize (m5CpaEraseEventsE m) = exprLitSize m := by
  constructor
  · rw [expr_size_eq_astM pqPrimIface, expr_size_eq_astM pqPrimIface m]
    auto_ast
  · unfold m5CpaEraseEventsE eLet
    rw [exprLitSize]
    refine (congrArg (exprLitSize m + ·) ?_).trans (Nat.add_zero _)
    rw [expr_lit_eq_astM pqPrimIface]
    auto_ast

theorem m5GetDBytesE_cost {w : ℕ+} {Γ : List PT} (o : Expr pqxdhOps Γ (.opt (B w))) :
    (m5GetDBytesE o).cost ≤ o.cost + w.val + 10 := by
  simp only [m5GetDBytesE, eCaseOpt, cost_litB, List.length_nil, v_cost, Expr.cost]
  omega

theorem m5GetDBytesE_size_le {w : ℕ+} {Γ : List PT} (o : Expr pqxdhOps Γ (.opt (B w))) :
    (m5GetDBytesE o).size ≤ o.size + 10 ∧
    exprLitSize (m5GetDBytesE o) ≤ exprLitSize o + 10 := by
  simp only [m5GetDBytesE, eCaseOpt, litB, Expr.size, exprLitSize, pqOpLitSize,
    pqxdhOps_opSize_inl, List.length_nil, v_size, v_litSize]
  omega

theorem dummyMsgKeysE_cost {Γ : List PT} :
    (dummyMsgKeysE (Γ := Γ)).cost ≤ 100 := by
  rw [expr_cost_eq_astW pqPrimIface]
  auto_ast

theorem dummyMsgKeysE_size_le {Γ : List PT} :
    (dummyMsgKeysE (Γ := Γ)).size ≤ 20 ∧
    exprLitSize (dummyMsgKeysE (Γ := Γ)) ≤ 10 := by
  constructor
  · rw [expr_size_eq_astM pqPrimIface]
    auto_ast
  · rw [expr_lit_eq_astM pqPrimIface]
    auto_ast

theorem m5CpaSampleCkKC_cost_le {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32)) :
    (m5CpaSampleCkKC isIdeal ck1_0).cost ≤ isIdeal.cost + ck1_0.cost + 200 := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqPrimIface isIdeal, expr_cost_eq_astW pqPrimIface ck1_0]
  auto_ast

theorem m5CpaSampleCkKC_r64_eq {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32)) :
    (m5CpaSampleCkKC isIdeal ck1_0).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem m5CpaSampleCkKC_prim_le {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32)) :
    (m5CpaSampleCkKC isIdeal ck1_0).queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem m5CpaSampleCkKC_size_le {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32)) :
    (m5CpaSampleCkKC isIdeal ck1_0).size ≤ isIdeal.size + ck1_0.size + 40 ∧
    compLitSize (m5CpaSampleCkKC isIdeal ck1_0) = exprLitSize isIdeal + exprLitSize ck1_0 := by
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface isIdeal, expr_size_eq_astM pqPrimIface ck1_0]
    auto_ast
  · simp [m5CpaSampleCkKC, letV, bindV, samplePrim, queryPrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      compLitSize, exprLitSize, v]

theorem evalRecvScheduleForcedNoneKC_cost_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).cost ≤
      53000 + K_on * 160 + K_ro * 550 := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem evalRecvScheduleForcedNoneKC_r64_eq (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem evalRecvScheduleForcedNoneKC_prim_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 5 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem evalRecvScheduleForcedNoneKC_size_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).size ≤
      1300 + bits K_on + 2 * bits K_ro ∧
    compLitSize (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)) ≤ 160 := by
  constructor
  · rw [comp_size_eq_astM]
    auto_ast
  · exact (comp_lit_le_astM _).trans (by auto_ast)

/-! ## Section 3: Shared Recv & Send Body Bounds (Reused by `AuthM5KCpaHCost`) -/

/-- Shared `LegBounds` for the CPA M5 recv body parameterized by its `prepare` computation. -/
theorem cpaM5_recvBody_bounds (S : Setup) (K_on K_ro : ℕ) {Γ₁ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) [Ext Γ₁ Δ]
    (prep : Comp pqxdhOps pqPrimIface Δ (.opt preparedM5RecvTy))
    {Cp Qp Zp Lp : ℕ} (hP : LegBounds prep Cp Qp Zp Lp) :
    LegBounds
      (bindV prep fun prep? =>
       caseOptV (v prep?) (.ret (.pair aNone (v mst))) fun p =>
       letV (m5Upd (v mst) (hyb := pmrHstDec (v p))) fun mstDec =>
       bindV (evalRecvScheduleForcedNoneKC K_on K_ro mstDec p) fun sr =>
       letV (pmrTag (v p)) fun tag =>
       bindV (finishAuthM5RecvKC false S K_on tag (v sr)) fun res =>
       .ret (.pair (.fst (v res)) (m5CpaEraseEventsE (.snd (v res)))))
      (Cp + 54400 + K_on * 220 + min K_on S.N_dh * 20150 + K_ro * 550)
      (Qp + min K_on S.N_dh * 12 + 5)
      (Zp + 3975 + 3 * bits K_on + 6 * bits (min K_on S.N_dh) + 2 * bits K_ro)
      (Lp + 180) := by
  let Δ1 := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ
  let Δ2 := authM5StateTy :: Δ1
  let Δ3 := m5RecvSchedResTy :: Δ2
  let Δ4 := recvFinishTagTy :: Δ3
  have hSC := evalRecvScheduleForcedNoneKC_cost_le K_on K_ro (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hSR := evalRecvScheduleForcedNoneKC_r64_eq K_on K_ro (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hSQ := evalRecvScheduleForcedNoneKC_prim_le K_on K_ro (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hSZ := evalRecvScheduleForcedNoneKC_size_le K_on K_ro (.zero : Var Δ2 _) (.zero : Var Δ1 _) (Δ := Δ2)
  have hFC := AuthM5KBaseCost.finishAuthM5RecvKC_cost_le false S K_on (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  have hFR := AuthM5KBaseCost.finishAuthM5RecvKC_r64_eq false S K_on (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  have hFQ : (finishAuthM5RecvKC false S K_on (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)).queries
      (fun _ => 1) (fun _ => 0) ≤ min K_on S.N_dh * 12 :=
    AuthM5KBaseCost.finishAuthM5RecvKC_prim_le false S K_on (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  have hFZ := AuthM5KBaseCost.finishAuthM5RecvKC_size_le false S K_on (.zero : Var Δ4 _) (v (.zero : Var Δ3 _)) (Δ := Δ4)
  have hEC := m5CpaEraseEventsE_cost (Γ := RSM5 :: Δ4) (.snd (v (.zero : Var (RSM5 :: Δ4) _)))
  have hEZ := m5CpaEraseEventsE_size_le (Γ := RSM5 :: Δ4) (.snd (v (.zero : Var (RSM5 :: Δ4) _)))
  simp only [LegBounds, letV, bindV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    m5Upd, m5Irc, m5Mkc, pmrHstDec, pmrTag, aNone,
    Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize,
    v_cost, v_size, v_litSize] at hP hFC hFZ hEC hEZ ⊢
  omega

/-- Shared `LegBounds` for CPA M5 send wrappers parameterized by `rNone`, `prepare`, and `finish`. -/
theorem cpaM5_sendWrap_bounds {out : PT} (opk : Bool) {Γ₃ Δ : List PT}
    (x : Var Γ₃ sendQTy) [Ext Γ₃ Δ]
    (rNone₁ : Expr pqxdhOps (preKeyBundleTy :: Δ) out)
    (rNone₂ : Expr pqxdhOps (.opt preparedM5SendTy :: preKeyBundleTy :: Δ) out)
    (prep : Comp pqxdhOps pqPrimIface (preKeyBundleTy :: Δ) (.opt preparedM5SendTy))
    (fin : Comp pqxdhOps pqPrimIface (preparedM5SendTy :: .opt preparedM5SendTy :: preKeyBundleTy :: Δ) out)
    {Cp Qp Zp Lp Cf Qf Zf Lf : ℕ}
    (hP : LegBounds prep Cp Qp Zp Lp) (hF : LegBounds fin Cf Qf Zf Lf)
    (hr₁ : rNone₁.cost ≤ 50 ∧ rNone₁.size ≤ 50 ∧ exprLitSize rNone₁ = 0 := by
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩)
    (hr₂ : rNone₂.cost ≤ 50 ∧ rNone₂.size ≤ 50 ∧ exprLitSize rNone₂ = 0 := by
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩) :
    LegBounds
      (letV (.fst (.snd (.snd (v x)))) fun bu =>
       .ite (if opk then .not (isSomeE (pkbOpkB? (v bu))) else isSomeE (pkbOpkB? (v bu)))
         (.ret rNone₁) <|
       bindV prep fun p? =>
       caseOptV (v p?) (.ret rNone₂) fun _ => fin)
      (Cp + Cf + 80) (Qp + Qf) (Zp + Zf + 130) (Lp + Lf) := by
  cases opk
  all_goals
    simp only [LegBounds, Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      isSomeE, pkbOpkB?, Comp.cost, Comp.queries, Comp.size, compLitSize,
      Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize] at hP hF ⊢
    omega

/-- Bounds on the `natLt (cmSendCount (v metaV)) (cmIdx (v metaV))` flag passed to `prepareAuthM5Send*`. -/
theorem cpaM5_idealFreshFlag_bounds {Γ Δ : List PT} (metaV : Var Γ m5CpaMetaTy) [Ext Γ Δ] :
    let e := natLt (cmSendCount (v (Δ := Δ) metaV)) (cmIdx (v (Δ := Δ) metaV))
    e.cost ≤ 10 ∧ e.size ≤ 10 ∧ exprLitSize e = 0 := by
  dsimp only
  simp only [natLt, cmSendCount, cmIdx, Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize]
  exact ⟨by decide, by decide, trivial⟩

/-! ## Section 4: Atomic Base, RO, Dispatch, and Two-Stage Closers -/

theorem cpaM5BaseArmC_cost_two_mul_le {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {C R : ℕ}
    (hc : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).cost ≤ C)
    (hr : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries
      (fun _ => 0) (sampR64W rfl) ≤ R) :
    2 * (cpaM5BaseArmC step (Γ := Γ)).cost ≤ 100 + 3 * C + 78 * R := by
  have hl := AuthM5KBaseCost.liftM5Comp1_cost_two_mul_le tlAuthPrim
    (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x)
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: m5CpaShadowStTy :: Γ) _)
  have hSmp : sampR64W tlAuthPrim.hsmp = sampR64W rfl := funext sampR64W_tlAuthPrim
  rw [hSmp] at hl
  unfold cpaM5BaseArmC
  simp only [letV, cost_letC, queries_letC, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hl ⊢
  omega

theorem cpaM5BaseArmC_queries_le_raw {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} (Q : ℕ)
    (hq : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    (cpaM5BaseArmC step (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  have hl := AuthM5KBaseCost.liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
    tlAuthPrim_primW
    (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x)
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: m5CpaShadowStTy :: Γ) _)
  unfold cpaM5BaseArmC samplerZeroQueryWeight
  simp only [letV, queries_letC, Comp.queries, Nat.add_zero] at hl ⊢
  exact le_trans hl hq

theorem cpaM5BaseArmC_size_le {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {Z L : ℕ}
    (hz : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).size ≤ Z)
    (hl : compLitSize (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero) ≤ L) :
    (cpaM5BaseArmC step (Γ := Γ)).size ≤ 120 + 10 * Z + L := by
  have hm := AuthM5KBaseCost.liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe
    (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x)
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: m5CpaShadowStTy :: Γ) _)
  unfold cpaM5BaseArmC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2, Nat.zero_add] at hm ⊢
  omega

theorem cpaM5RoArmC_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoArmC cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  have h := AuthM5KBaseCost.roM5ShadowArmC_cost_le aiAuthPrim false cap
    (.fst .v1 : Expr pqAtomicOps (PB 192 :: m5CpaShadowStTy :: Γ) _) .v0
  unfold cpaM5RoArmC
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at h ⊢
  omega

theorem cpaM5RoArmC_queries_zero (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoArmC cap (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  unfold cpaM5RoArmC samplerZeroQueryWeight
  simp only [Comp.queries, Nat.add_zero]
  exact AuthM5KBaseCost.roM5ShadowArmC_queries_zero aiAuthPrim false authPrimIfacePrimQueryWeight cap
    (.fst .v1 : Expr pqAtomicOps (PB 192 :: m5CpaShadowStTy :: Γ) _) .v0

theorem cpaM5RoArmC_size_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoArmC cap (Γ := Γ)).size ≤ 2400 + 2 * bits (avlHeightCap cap) := by
  have h := AuthM5KBaseCost.roM5ShadowArmC_size_le aiAuthPrim false cap
    (.fst .v1 : Expr pqAtomicOps (PB 192 :: m5CpaShadowStTy :: Γ) _) .v0
  unfold cpaM5RoArmC
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at h ⊢
  omega

theorem cpaM5RoRootArmC_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoRootArmC cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  have h := AuthM5KBaseCost.roRootM5ShadowArmC_cost_le aiAuthPrim false cap
    (.fst .v1 : Expr pqAtomicOps (.prod (PB 32) (PB 32) :: m5CpaShadowStTy :: Γ) _) .v0
  have hb := _root_.ReductionDsl.one_le_bits cap
  unfold cpaM5RoRootArmC
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at h ⊢
  omega

theorem cpaM5RoRootArmC_queries_zero (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoRootArmC cap (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  unfold cpaM5RoRootArmC samplerZeroQueryWeight
  simp only [Comp.queries, Nat.add_zero]
  exact AuthM5KBaseCost.roRootM5ShadowArmC_queries_zero aiAuthPrim false authPrimIfacePrimQueryWeight cap
    (.fst .v1 : Expr pqAtomicOps (.prod (PB 32) (PB 32) :: m5CpaShadowStTy :: Γ) _) .v0

theorem cpaM5RoRootArmC_size_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoRootArmC cap (Γ := Γ)).size ≤ 2450 + 2 * bits (avlHeightCap cap) := by
  have h := AuthM5KBaseCost.roRootM5ShadowArmC_size_le aiAuthPrim false cap
    (.fst .v1 : Expr pqAtomicOps (.prod (PB 32) (PB 32) :: m5CpaShadowStTy :: Γ) _) .v0
  unfold cpaM5RoRootArmC
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at h ⊢
  omega

/-- Shared 12-arm `dispatchAuthQ` skeleton parameterized by base-arm wrapper and send/recv/reveal arms. -/
abbrev cpaM5DispatchC {σ out : Ty pqAtomicSig} (F : AuthKindFuels)
    (wrap : ∀ {a : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: [authQueryAtomicTy])
        (.prod authRespAtomicTy m5CpaShadowStTy) →
      Comp pqAtomicOps pqAuthPrimIface (a :: σ :: [authQueryAtomicTy]) out)
    (armSO armSN : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: σ :: [authQueryAtomicTy]) out)
    (armRO armRN : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: σ :: [authQueryAtomicTy]) out)
    (armRev : Comp pqAtomicOps pqAuthPrimIface (.unit :: σ :: [authQueryAtomicTy]) out) :
    Comp pqAtomicOps pqAuthPrimIface [σ, authQueryAtomicTy] out :=
  dispatchAuthQ (.var (.succ .zero))
    (wrap (cpaM5BaseArmC (fun mst u => AuthM5KBase.m5InitPrin1KeyB false F.K_on mst u)))
    (wrap (cpaM5BaseArmC (fun mst u => AuthM5KBase.m5CorruptB false F.K_on mst u)))
    (wrap (cpaM5BaseArmC (fun mst x => AuthM5KBase.m5GenSpkB false F.K_on mst x)))
    (wrap (cpaM5BaseArmC (fun mst x => AuthM5KBase.m5GenOpkB false F.K_on mst x)))
    armSO armSN armRO armRN
    (wrap (cpaM5RoArmC F.K_cap))
    (wrap (cpaM5RoRootArmC F.K_cap))
    armRev
    (wrap (cpaM5BaseArmC (fun mst sk => AuthM5KBase.m5RegisterB false mst sk)))

/-- Combined `dispatchAuthQ` `AtomBounds` and kind-1 `costAt` bound covering all 7 shared base/RO arms. -/
theorem cpaM5_dispatch_bounds {σ out : Ty pqAtomicSig} (S : Setup) (F : AuthKindFuels)
    (wrap : ∀ {a : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: [authQueryAtomicTy])
        (.prod authRespAtomicTy m5CpaShadowStTy) →
      Comp pqAtomicOps pqAuthPrimIface (a :: σ :: [authQueryAtomicTy]) out)
    (W : ℕ)
    (hwrap : ∀ {a : Ty pqAtomicSig}
      (m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: [authQueryAtomicTy])
        (.prod authRespAtomicTy m5CpaShadowStTy)),
      (wrap m).cost ≤ m.cost + W ∧
      (wrap m).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
        m.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ∧
      (wrap m).size ≤ m.size + W)
    {armSO armSN : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: σ :: [authQueryAtomicTy]) out}
    {armRO armRN : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: σ :: [authQueryAtomicTy]) out}
    {armRev : Comp pqAtomicOps pqAuthPrimIface (.unit :: σ :: [authQueryAtomicTy]) out}
    {B Q B' Z' K1 ZSO ZSN ZRO ZRN ZRev : ℕ}
    (hSO : AtomBounds armSO B Q ZSO) (hSN : AtomBounds armSN B Q ZSN)
    (hRO : AtomBounds armRO B Q ZRO) (hRN : AtomBounds armRN B Q ZRN)
    (hRev : AtomBounds armRev B Q ZRev)
    (hW : W ≤ 24) (hBase : 18500 + 90 * F.K_on ≤ B) (hRo : 4420 * bits F.K_cap + 1600 ≤ B)
    (hQ : 4 ≤ Q) (hBB' : B + 22 ≤ B') (hK1 : 1590 + W ≤ K1)
    (hZZ' : ZSO + ZSN + ZRO + ZRN + ZRev +
      24000 + 60 * bits F.K_on + 4 * bits (avlHeightCap F.K_cap) ≤ Z') :
    let d := cpaM5DispatchC F wrap armSO armSN armRO armRN armRev
    AtomBounds d B' Q Z' ∧
    (∀ (s : σ.denote) (q : AuthQuery S), authQueryKind q = 1 →
      d.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + K1) := by
  have baseB : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      {C R Qs Z L : ℕ},
      let s := step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
        (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
        (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero
      s.cost ≤ C → s.queries (fun _ => 0) (sampR64W rfl) ≤ R →
      s.queries (fun _ => 1) (fun _ => 0) ≤ Qs → (s.size ≤ Z ∧ compLitSize s ≤ L) →
      148 + 3 * C + 78 * R ≤ 2 * B → Qs ≤ Q →
      AtomBounds (wrap (cpaM5BaseArmC step)) B Q (144 + 10 * Z + L) := by
    intro arg step C R Qs Z L _ hc hr hq hz hCB hQB
    have h1 := cpaM5BaseArmC_cost_two_mul_le step (Γ := [authQueryAtomicTy]) hc hr
    have h2 := cpaM5BaseArmC_queries_le_raw step (Γ := [authQueryAtomicTy]) Qs hq
    have h3 := cpaM5BaseArmC_size_le step (Γ := [authQueryAtomicTy]) hz.1 hz.2
    have hw := hwrap (cpaM5BaseArmC step)
    exact ⟨by omega, by omega, by omega⟩
  have h1 := baseB (fun mst u => AuthM5KBase.m5InitPrin1KeyB false F.K_on mst u)
    (AuthM5KBaseCost.m5InitPrin1KeyB_cost_le false F.K_on _ _) (AuthM5KBaseCost.m5InitPrin1KeyB_r64_eq false F.K_on _ _).le
    (AuthM5KBaseCost.m5InitPrin1KeyB_prim_le false F.K_on _ _) (AuthM5KBaseCost.m5InitPrin1KeyB_size_le false F.K_on _ _) (by omega) (by omega)
  have h2 := baseB (fun mst u => AuthM5KBase.m5CorruptB false F.K_on mst u)
    (AuthM5KBaseCost.m5CorruptB_cost_le false F.K_on _ _) (AuthM5KBaseCost.m5CorruptB_r64_eq false F.K_on _ _).le
    (AuthM5KBaseCost.m5CorruptB_prim_eq false F.K_on _ _).le (AuthM5KBaseCost.m5CorruptB_size_le false F.K_on _ _) (by omega) (by omega)
  have h3 := baseB (fun mst x => AuthM5KBase.m5GenSpkB false F.K_on mst x)
    (AuthM5KBaseCost.m5GenSpkB_cost_le false F.K_on _ _) (AuthM5KBaseCost.m5GenSpkB_r64_le false F.K_on _ _)
    (AuthM5KBaseCost.m5GenSpkB_prim_le false F.K_on _ _) (AuthM5KBaseCost.m5GenSpkB_size_le false F.K_on _ _) (by omega) (by omega)
  have h4 := baseB (fun mst x => AuthM5KBase.m5GenOpkB false F.K_on mst x)
    (AuthM5KBaseCost.m5GenOpkB_cost_le false F.K_on _ _) (AuthM5KBaseCost.m5GenOpkB_r64_eq false F.K_on _ _).le
    (AuthM5KBaseCost.m5GenOpkB_prim_le false F.K_on _ _) (AuthM5KBaseCost.m5GenOpkB_size_le false F.K_on _ _) (by omega) (by omega)
  have h12 := baseB (fun mst sk => AuthM5KBase.m5RegisterB false mst sk)
    (AuthM5KBaseCost.m5RegisterB_cost_le false _ _) (AuthM5KBaseCost.m5RegisterB_r64_eq false _ _).le
    (AuthM5KBaseCost.m5RegisterB_prim_le false _ _) (AuthM5KBaseCost.m5RegisterB_size_le false _ _) (by omega) (by omega)
  have h9w := hwrap (cpaM5RoArmC F.K_cap)
  have h9c := cpaM5RoArmC_cost_le F.K_cap (Γ := [authQueryAtomicTy])
  have h9q := cpaM5RoArmC_queries_zero F.K_cap (Γ := [authQueryAtomicTy])
  have h9z := cpaM5RoArmC_size_le F.K_cap (Γ := [authQueryAtomicTy])
  have h10w := hwrap (cpaM5RoRootArmC F.K_cap)
  have h10c := cpaM5RoRootArmC_cost_le F.K_cap (Γ := [authQueryAtomicTy])
  have h10q := cpaM5RoRootArmC_queries_zero F.K_cap (Γ := [authQueryAtomicTy])
  have h10z := cpaM5RoRootArmC_size_le F.K_cap (Γ := [authQueryAtomicTy])
  dsimp only [cpaM5DispatchC]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine (AuthCoreKCostBase.dispatchAuthQ_cost_le _ _ _ _ _ _ _ _ _ _ _ _ _ (B := B)
      h1.1 h2.1 h3.1 h4.1 hSO.1 hSN.1 hRO.1 hRN.1
      (by omega) (by omega) hRev.1 h12.1).trans ?_
    simp only [Expr.cost]
    omega
  · exact AuthCoreKCostBase.dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h1.2.1 h2.2.1 h3.2.1 h4.2.1 hSO.2.1 hSN.2.1 hRO.2.1 hRN.2.1
      (by omega) (by omega) hRev.2.1 h12.2.1
  · refine (AuthCoreKCostBase.dispatchAuthQ_size_le _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    have hq : (Expr.var (.succ .zero) : Expr pqAtomicOps [σ, authQueryAtomicTy] _).size = 1 := rfl
    omega
  · intro s q hk
    exact (AuthCoreKCostBase.dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
      (B₁ := 4420 * bits F.K_cap + 1570 + W) hk (by omega) (by omega)).trans (by omega)

/-- Shared two-stage size, `totalCost`, `totalQueries`, and `CostBoundedByKind` closer for CPA M5 reductions. -/
theorem cpaM5_twoStage_all_bounds (S : Setup) (b : QueryBudget) (F : AuthKindFuels)
    (hF : F = AuthKindFuels.ofBudget S b) (R : CpaM5TwoStageRed S)
    (hInit : AtomBounds R.init (820 + 2 * Nat.log 2 S.N_sess_tot) 0
      (1820 + 10 * bits (min b.q_total S.N_send_tot)))
    (hDone : AtomBounds R.chDone 25010 0 410)
    (hRes : AtomBounds R.resume 43000 3 22000)
    (hFin : AtomBounds R.finish
      (310 + 630 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 + 150 * F.K_on + 14267 * F.K_on ^ 2)
      (min F.K_on S.N_dh * 5) (6610 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh)))
    (hPre : AtomBounds R.handlePre
      (178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100))
      (26 * min F.K_on S.N_dh + 33) (268000 + CpaM5HandleSizeTail S F))
    (hPost : AtomBounds R.handlePost
      (178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100))
      (26 * min F.K_on S.N_dh + 33) (266000 + CpaM5HandleSizeTail S F))
    (hPre1 : ∀ (s : R.σ.denote) (q : AuthQuery S), authQueryKind q = 1 →
      R.handlePre.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1680)
    (hPost1 : ∀ (s : R.σ.denote) (q : AuthQuery S), authQueryKind q = 1 →
      R.handlePost.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1680) :
    R.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) ∧
    R.totalCost b.q_total ≤ stepCostBudget S b ∧
    R.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b ∧
    R.CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  subst hF
  have hSB := ofBudget_cpa_size_bits S b
  dsimp only at hSB
  set F := AuthKindFuels.ofBudget S b
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [TwoStageCostedReduction.size, reductionSizeBudget, CpaM5HandleSizeTail] at hPre hPost ⊢
    omega
  · have hBits : bits F.K_cap ≤ b.q_total + 3 := PqAstSpecs.ofBudget_bits_K_cap_le S b
    have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
    have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
    have hMdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
    have hMdhQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
    have hMdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 := Nat.pow_le_pow_left hMdh 2
    have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
    have hArm : max 1 (max R.handlePre.cost R.handlePost.cost + 32) ≤
        205682 + 24457 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
    have hMul : b.q_total * max 1 (max R.handlePre.cost R.handlePost.cost + 32) ≤
        205682 * b.q_total + 24457 * b.q_total ^ 2 + 32768 * (b.q_total * min b.q_total S.N_dh) :=
      (Nat.mul_le_mul_left b.q_total hArm).trans (le_of_eq (by ring))
    have hDR : max R.chDone.cost R.resume.cost ≤ 43000 := by omega
    refine le_trans ?_ (stepCostBudget_ge_lead S b)
    change R.init.cost +
        b.q_total * max 1 (max R.handlePre.cost R.handlePost.cost + 32) +
        max R.chDone.cost R.resume.cost + R.finish.cost ≤ _
    omega
  · have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
    have hIQ := hInit.2.1
    have hFQ := hFin.2.1
    have hMaxDR : max (R.chDone.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        (R.resume.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) ≤ 3 := by omega
    have hMaxH : max
        (R.handlePre.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        (R.handlePost.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) ≤
        26 * S.N_dh + 33 := by omega
    have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
    dsimp only [TwoStageCostedReduction.totalQueries, primQueryBudget]
    clear * - hIQ hFQ hMaxDR hMulH hMin
    nlinarith
  · refine twoStageCostBoundedByKind_fin2_of_armCosts R authQueryKind (authKindCounts b)
      (fun s q _ => (Comp.costAt_le_cost _ _).trans hPre.1)
      (fun s q _ => (Comp.costAt_le_cost _ _).trans hPost.1)
      hPre1 hPost1 ?_
    have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
    have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
    have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
    have hMdhOn : F.M_dh ≤ F.M_on := by omega
    have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
        F.M_on * (8500 * bits F.K_cap + 2100) ≤
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
        924 * F.M_on ^ 2 + 308 * F.M_on := AuthCoreKCostBase.avl_split_budget_le F.M_on F.M_off
    have hQ0 : authKindCounts b 0 = F.M_on := rfl
    have hQ1 : authKindCounts b 1 = F.M_off := rfl
    have hCodec : (authCodec S).codecCost = 32 := rfl
    have hU : pqAuthPrimIface.uCost = 1 := rfl
    rw [hQ0, hQ1, hCodec, hU, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
    have hFinC := hFin.1
    rw [hMdh, hKon] at hFinC ⊢
    have hOn : F.M_on * (178050 + 5400 * F.M_on + 42500 * F.M_dh + 825 * F.K_ro +
          (8500 * bits F.K_cap + 2100) + 32) ≤
        F.M_on * (178082 + 15957 * F.M_on + 32768 * F.M_dh + 825 * F.M_off +
          (8500 * bits F.K_cap + 2100)) :=
      Nat.mul_le_mul_left F.M_on (by omega)
    have hOff : F.M_off * (4420 * bits F.K_cap + 1680 + 32) ≤
        F.M_off * (4420 * bits F.K_cap + 1750) :=
      Nat.mul_le_mul_left F.M_off (by omega)
    have hMaxDR : max R.chDone.cost R.resume.cost ≤ 43000 :=
      Nat.max_le.mpr ⟨hDone.1.trans (by omega), hRes.1⟩
    refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
      _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
    change R.init.cost + _ + _ + max R.chDone.cost R.resume.cost + R.finish.cost ≤
      498016 * (F.M_on + 1) * (F.M_on + 1) +
        2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
        2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
        2 ^ 13 * F.M_off * F.M_on +
        2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
    have hLog : 2 * Nat.log 2 S.N_sess_tot ≤
        2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by nlinarith
    have hSessNonneg : 0 ≤ 2 ^ 8 * F.M_dh * F.M_sess := Nat.zero_le _
    grw [hInit.1, hMaxDR, hFinC]
    clear * - hAvl hOn hOff hLog hSessNonneg
    nlinarith

/-! ## Section 5: Stage-Level Cost, Query, and Size Bounds -/

private theorem cpaM5ArmsC_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    let B := 172000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100)
    let Q := 26 * min F.K_on S.N_dh + 18
    let ZS := 40000 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
      4 * bits (avlHeightCap F.K_cap)
    AtomBounds (cpaM5RecvArmC S F opk (Γ := Γ)) B Q
      (59000 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap)) ∧
    AtomBounds (cpaM5SendPreArmC S F opk (Γ := Γ)) (B + 4) Q ZS ∧
    AtomBounds (cpaM5SendPostArmC S F opk (Γ := Γ)) B Q ZS := by
  dsimp only
  let ΔBase : List PT := [.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy]
  let Δm := authM5StateTy :: ΔBase
  let Δmt := m5CpaMetaTy :: Δm
  let Δ0 := sendQTy :: Δmt
  let Δp := preparedM5SendTy :: .opt preparedM5SendTy :: preKeyBundleTy :: Δ0
  let flag : Expr pqxdhOps (preKeyBundleTy :: Δ0) .bool :=
    natLt (cmSendCount (v (.zero : Var Δmt _))) (cmIdx (v (.zero : Var Δmt _)))
  have hFlag : flag.cost ≤ 10 ∧ flag.size ≤ 10 ∧ exprLitSize flag = 0 :=
    cpaM5_idealFreshFlag_bounds (Δ := preKeyBundleTy :: Δ0) (.zero : Var Δmt _)
  have hPrep : LegBounds (prepareAuthM5SendKC false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δ0 _))
      (35010 + F.K_on * 3600 + min F.K_on S.N_dh * 1900 + F.K_ro * 550) (min F.K_on S.N_dh * 20 + 13)
      (1360 + 8 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro) 100 :=
    ⟨(AuthM5KBaseCost.prepareAuthM5SendKC_cost_le false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δ0 _)).trans (by omega),
     AuthM5KBaseCost.prepareAuthM5SendKC_r64_eq false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δ0 _),
     AuthM5KBaseCost.prepareAuthM5SendKC_prim_le false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δ0 _),
     (AuthM5KBaseCost.prepareAuthM5SendKC_size_le false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δ0 _)).1.trans (by omega),
     (AuthM5KBaseCost.prepareAuthM5SendKC_size_le false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δ0 _)).2.trans (by omega)⟩
  have hLet3 : ∀ {out : PT} (body : Comp pqxdhOps pqPrimIface Δ0 out) {C Q Z L : ℕ},
      LegBounds body C Q Z L →
      LegBounds (letV (.fst (.fst (.var .zero))) fun _ =>
        letV (.snd (.fst (.var (.succ .zero)))) fun _ =>
        letV (.snd (.var (.succ (.succ .zero)))) fun _ => body) (C + 20) Q (Z + 20) L := by
    intro out body C Q Z L hB
    simp only [LegBounds, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize] at hB ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · let ΔR1 : List PT := [authM5StateTy, .prod authM5StateTy recvQTy]
    let ΔR2 : List PT := recvQTy :: ΔR1
    have hB : LegBounds (m5CpaRecvKC S F.K_on F.K_ro opk (.zero : Var ΔR1 _) (.zero : Var ΔR2 _))
        _ _ _ _ :=
      cpaM5_recvBody_bounds S F.K_on F.K_ro (.zero : Var ΔR1 _) (Δ := ΔR2)
        (prepareAuthM5RecvKC false S F.K_on opk (.zero : Var ΔR1 _) (.zero : Var ΔR2 _))
        ⟨AuthM5KBaseCost.prepareAuthM5RecvKC_cost_le false S F.K_on opk _ _,
         AuthM5KBaseCost.prepareAuthM5RecvKC_r64_eq false S F.K_on opk _ _,
         AuthM5KBaseCost.prepareAuthM5RecvKC_prim_le false S F.K_on opk _ _,
         AuthM5KBaseCost.prepareAuthM5RecvKC_size_le false S F.K_on opk _ _⟩
    have hCl : LegBounds (m5CpaRecvClosedKC S F.K_on F.K_ro opk)
        (88500 + F.K_on * 480 + min F.K_on S.N_dh * 28250 + F.K_ro * 550) (26 * min F.K_on S.N_dh + 18)
        (5400 + 11 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro) 320 := by
      unfold m5CpaRecvClosedKC
      simp only [LegBounds, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize] at hB ⊢
      omega
    unfold cpaM5RecvArmC
    refine cpaM5_syncLift_bounds F.K_cap _ _ 5 _ hCl ?_ ?_ ?_ ?_
    · exact cpaM5_syncPost_bounds F.K_cap _ _ _
    all_goals omega
  · have hCl := hLet3 (m5CpaSendPreKC S F.K_on F.K_ro opk (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _))
      (cpaM5_sendWrap_bounds opk (.zero : Var Δ0 _) _ _ _
        (m5CpaFinishPreSendKC (.zero : Var Δp _) (.zero : Var Δm _) (.zero : Var Δmt _))
        hPrep (legBounds_of_ast _ (C := 78000) (Q := 5) (Z := 1900) (L := 80)
          (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)))
    unfold cpaM5SendPreArmC
    refine cpaM5_caseSumSyncLift_bounds F.K_cap _ _ 8 _ _ hCl ?_ ?_ ?_ ?_
    · exact cpaM5_syncPost_bounds F.K_cap _ _ _
    all_goals omega
  · have hCl := hLet3 (m5CpaSendPostKC S F.K_on F.K_ro opk (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _))
      (cpaM5_sendWrap_bounds opk (.zero : Var Δ0 _) _ _ _
        (m5CpaFinishNormalSendKC (.zero : Var Δp _) (.zero : Var Δm _) (.zero : Var Δmt _))
        hPrep (legBounds_of_ast _ (C := 78000) (Q := 5) (Z := 1900) (L := 80)
          (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)))
    unfold cpaM5SendPostArmC
    refine cpaM5_syncLift_bounds F.K_cap _ _ 8 _ hCl ?_ ?_ ?_ ?_
    · exact cpaM5_syncPost_bounds F.K_cap _ _ _
    all_goals omega

private theorem cpaM5KindInitC_bounds (S : Setup) (b : QueryBudget) :
    AtomBounds (cpaM5KindInitC S b) (800 + 2 * Nat.log 2 S.N_sess_tot) 0
      (1800 + 10 * bits (min b.q_total S.N_send_tot)) := by
  have hLog := bits_min_send_le_log_sess S b
  have hL := cpaM5_lift_bounds (m5CpaInitLegC S b.q_total) (.v0 : Expr pqAtomicOps [.unit] _) 1
    (legBounds_of_ast _ (C := 100 + bits (min b.q_total S.N_send_tot)) (Q := 0)
      (Z := 120 + bits (min b.q_total S.N_send_tot)) (L := 20)
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (B := 180 + 2 * Nat.log 2 S.N_sess_tot) (Q' := 0) (Z' := 1250 + 10 * bits (min b.q_total S.N_send_tot))
    (by omega) le_rfl (by omega)
  have hEC := emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod .unit (.prod authM5StateTy m5CpaMetaTy)), .unit])
  have hEZ := emptyRoBothAvlE_size_le (Γ := [embedTy (.prod .unit (.prod authM5StateTy m5CpaMetaTy)), .unit])
  unfold cpaM5KindInitC
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0] at hL ⊢
  omega

theorem cpaM5KindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitC S b).cost ≤ 800 + 2 * Nat.log 2 S.N_sess_tot :=
  (cpaM5KindInitC_bounds S b).1

theorem cpaM5KindInitC_queries_eq (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (cpaM5KindInitC_bounds S b).2.1

theorem cpaM5KindInitC_size_le (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitC S b).size ≤ 1800 + 10 * bits (min b.q_total S.N_send_tot) :=
  (cpaM5KindInitC_bounds S b).2.2

private theorem cpaM5KindChDoneC_bounds : AtomBounds cpaM5KindChDoneC 25000 0 400 := by
  unfold cpaM5KindChDoneC
  exact cpaM5_lift_bounds m5CpaChDoneLegC (.unit : Expr pqAtomicOps [m5CpaShadowStTy, .bool] _) 1
    (legBounds_of_ast _ (C := 16600) (Q := 0) (Z := 30) (L := 20)
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (by omega) le_rfl (by omega)

theorem cpaM5KindChDoneC_cost_le : cpaM5KindChDoneC.cost ≤ 25000 := cpaM5KindChDoneC_bounds.1

theorem cpaM5KindChDoneC_queries_eq :
    cpaM5KindChDoneC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero cpaM5KindChDoneC_bounds.2.1

theorem cpaM5KindChDoneC_size_le : cpaM5KindChDoneC.size ≤ 400 := cpaM5KindChDoneC_bounds.2.2

private theorem cpaM5KindResumeC_bounds (S : Setup) : AtomBounds (cpaM5KindResumeC S) 37000 0 15000 := by
  have hL := cpaM5_lift_bounds m5CpaResumeLegC
    (.pair (.pair (.fst (.fst .v0)) (.snd .v0)) (.pair .v1 .v2) :
      Expr pqAtomicOps [m5CpaShadowStTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)] _) 10
    (legBounds_of_ast _ (C := 24000) (Q := 0) (Z := 1400) (L := 50)
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (B := 36020) (Q' := 0) (Z' := 14100) (by omega) le_rfl (by omega)
  unfold cpaM5KindResumeC
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0, Expr.v1] at hL ⊢
  omega

theorem cpaM5KindResumeC_cost_le (S : Setup) : (cpaM5KindResumeC S).cost ≤ 37000 :=
  (cpaM5KindResumeC_bounds S).1

theorem cpaM5KindResumeC_queries_eq (S : Setup) :
    (cpaM5KindResumeC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (cpaM5KindResumeC_bounds S).2.1

theorem cpaM5KindResumeC_size_le (S : Setup) : (cpaM5KindResumeC S).size ≤ 15000 :=
  (cpaM5KindResumeC_bounds S).2.2

private theorem cpaM5KindFinishC_bounds (S : Setup) (F : AuthKindFuels) :
    AtomBounds (cpaM5KindFinishC S F)
      (300 + 630 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2)
      (min F.K_on S.N_dh * 5)
      (6600 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh)) := by
  unfold cpaM5KindFinishC
  refine cpaM5_lift_bounds _ _ 10
    ⟨AuthM5KBaseCost.finalizeAuthM5ClosedKC_cost_le false S F.K_on,
     AuthM5KBaseCost.finalizeAuthM5ClosedKC_r64_eq false S F.K_on,
     AuthM5KBaseCost.finalizeAuthM5ClosedKC_prim_le false S F.K_on,
     AuthM5KBaseCost.finalizeAuthM5ClosedKC_size_le false S F.K_on⟩
    ?_ le_rfl ?_
  all_goals omega

theorem cpaM5KindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishC S F).cost ≤
      300 + 630 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  (cpaM5KindFinishC_bounds S F).1

theorem cpaM5KindFinishC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 :=
  (cpaM5KindFinishC_bounds S F).2.1

theorem cpaM5KindFinishC_size_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishC S F).size ≤
      6600 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) :=
  (cpaM5KindFinishC_bounds S F).2.2

private theorem cpaM5KindHandlesC_bounds (S : Setup) (F : AuthKindFuels) :
    let B := 172050 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100)
    let Q := 26 * min F.K_on S.N_dh + 18
    (AtomBounds (cpaM5KindHandlePreC S F) B Q (268000 + CpaM5HandleSizeTail S F) ∧
      ∀ (s : m5CpaShadowStTy.denote) (q : AuthQuery S), authQueryKind q = 1 →
        (cpaM5KindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1650) ∧
    (AtomBounds (cpaM5KindHandlePostC S F) B Q (266000 + CpaM5HandleSizeTail S F) ∧
      ∀ (s : m5CpaShadowStTy.denote) (q : AuthQuery S), authQueryKind q = 1 →
        (cpaM5KindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1650) := by
  dsimp only [CpaM5HandleSizeTail]
  have hT := cpaM5ArmsC_bounds S F true (Γ := [authQueryAtomicTy])
  have hF := cpaM5ArmsC_bounds S F false (Γ := [authQueryAtomicTy])
  refine ⟨?_, ?_⟩
  · unfold cpaM5KindHandlePreC
    exact cpaM5_dispatch_bounds S F (fun m => cpaM5WrapInl m) 4 cpaM5_wrapInl_bounds
      hT.2.1 hF.2.1
      (cpaM5_wrapInl_atomBounds hT.1 (by omega) (le_refl _))
      (cpaM5_wrapInl_atomBounds hF.1 (by omega) (le_refl _))
      (cpaM5_revInlArm_bounds (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · unfold cpaM5KindHandlePostC
    exact cpaM5_dispatch_bounds S F (fun m => m) 0 (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
      hT.2.2 hF.2.2 hT.1 hF.1 (cpaM5_revArm_bounds (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem cpaM5KindHandlePreC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (cpaM5KindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 :=
  (cpaM5KindHandlesC_bounds S F).1.2 s q hk

theorem cpaM5KindHandlePreC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreC S F).cost ≤
      172050 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) :=
  (cpaM5KindHandlesC_bounds S F).1.1.1

theorem cpaM5KindHandlePreC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (cpaM5KindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      172050 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (cpaM5KindHandlePreC_cost_le S F)

theorem cpaM5KindHandlePreC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * min F.K_on S.N_dh + 18 :=
  (cpaM5KindHandlesC_bounds S F).1.1.2.1

theorem cpaM5KindHandlePostC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (cpaM5KindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 :=
  (cpaM5KindHandlesC_bounds S F).2.2 s q hk

theorem cpaM5KindHandlePostC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostC S F).cost ≤
      172050 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) :=
  (cpaM5KindHandlesC_bounds S F).2.1.1

theorem cpaM5KindHandlePostC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (cpaM5KindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      172050 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (cpaM5KindHandlePostC_cost_le S F)

theorem cpaM5KindHandlePostC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      26 * min F.K_on S.N_dh + 18 :=
  (cpaM5KindHandlesC_bounds S F).2.1.2.1

/-! ## Section 6: Top-Level `aeadCpaM5_1KeyKindProg` Exported Theorems -/

private theorem aeadCpaM5_1KeyKindProg_all_bounds (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) ∧
    (aeadCpaM5_1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b ∧
    (aeadCpaM5_1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b ∧
    (aeadCpaM5_1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  have hI := cpaM5KindInitC_bounds S b
  have hD := cpaM5KindChDoneC_bounds
  have hR := cpaM5KindResumeC_bounds S
  have hF := cpaM5KindFinishC_bounds S (AuthKindFuels.ofBudget S b)
  have hH := cpaM5KindHandlesC_bounds S (AuthKindFuels.ofBudget S b)
  exact cpaM5_twoStage_all_bounds S b (AuthKindFuels.ofBudget S b) rfl (aeadCpaM5_1KeyKindProg S b)
    ⟨hI.1.trans (by omega), hI.2.1, hI.2.2.trans (by omega)⟩
    ⟨hD.1.trans (by omega), hD.2.1, hD.2.2.trans (by omega)⟩
    ⟨hR.1.trans (by omega), hR.2.1.trans (by omega), hR.2.2.trans (by omega)⟩
    ⟨hF.1.trans (by omega), hF.2.1, hF.2.2.trans (by omega)⟩
    ⟨hH.1.1.1.trans (by omega), hH.1.1.2.1.trans (by omega), hH.1.1.2.2⟩
    ⟨hH.2.1.1.trans (by omega), hH.2.1.2.1.trans (by omega), hH.2.1.2.2⟩
    (fun s q hk => (hH.1.2 s q hk).trans (by omega))
    (fun s q hk => (hH.2.2 s q hk).trans (by omega))

theorem aeadCpaM5_1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (aeadCpaM5_1KeyKindProg_all_bounds S b).1

theorem aeadCpaM5_1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  (aeadCpaM5_1KeyKindProg_all_bounds S b).2.1

theorem aeadCpaM5_1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  (aeadCpaM5_1KeyKindProg_all_bounds S b).2.2.1

theorem aeadCpaM5_1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRed2BlockBounded S b ℓ (aeadCpaM5_1KeyKindProg S b) :=
  gred2BlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost S b ℓ (aeadCpaM5_1KeyKindProg S b)
    (aeadCpaM5_1KeyKindProg_totalCost_le_stepCostBudget S b)
    (aeadCpaM5_1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (AuthM5KCpaFix.aeadCpaM5_1KeyKindProg_fix S b)

theorem aeadCpaM5_1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  (aeadCpaM5_1KeyKindProg_all_bounds S b).2.2.2

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost
