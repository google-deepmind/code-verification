/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindFix
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost, Query, and Block Bounds for `shcrKeyInd1KeyKindAtomicProg`

Proves total and per-query-kind step-cost bounds, syntactic primitive-query bounds, `.Bounded`
adversary query bounds, and two-stage block-size bounds (`GRed2BlockBounded`) for
`shcrKeyInd1KeyKindAtomicProg`, using `PqAstSpecs`, `auto_ast`, and shared dispatch/size helpers
from `KeyInd1KeyKindBoundsCommon`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBounds

public section

set_option autoImplicit false

open OracleComp (isQueryBoundP_query_iff)
open _root_.SignalPqxdh (Setup QueryBudget BoundedAdv KeyIndAdversary isPrimQuery₀)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetSplit primQueryBudget GRed2BlockBounded keyIndQueryKind keyIndKindCounts
  primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (
  Ty Var Expr Comp pqAtomicSig pqAtomicOps pqPrimIface
  pqKeyIndCodec PB bits bits_mono reductionSizeBudget)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (twoStageCostBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  tlPrimKeyInd tlPrimKeyInd_primW tlPrimKeyInd_sizeLe embedTy
  mapExpr mapComp exprRename compRename exprRename_size compRename_cost compRename_size
  mapExpr_size mapComp_cost_eleven_mul_le mapComp_queries_le mapComp_size_le samplerZeroQueryWeight_eq
  one_le_pqAtomicSamplers_sCost one_le_pqPrimIface_qCost gred2BlockBounded_atomic_of_totalCost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  aop avlHeightCap avlSearchB192C avlInsertAtPathC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_size_le avlInsertAtPathC_size_le)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  initQTy shcrStTy SCS tryPauseC primW primWS bits_1 bits_le_add_one)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndCoreFuels keyIndSentinel keyIndSentinel_le shcrKindStTy roShadowQueryC
  shcrInitMidTy shcrAccMidTy shcrInitiatePreRoC shcrInitiatePostRoC
  shcrAcceptPreRoC shcrAcceptPostRoC atomicRNoneE initPayToNatE accPayToNatE
  shcrRoListAtomicE shcrInitArmPostK shcrInitArmPreK shcrAccArmPostK
  shcrKindHandlePreC shcrKindHandlePostC shcrKindChDoneC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  roShadowQueryC_queries_zero roShadowQueryC_cost_le shcrInitiatePreRoC_cost_le shcrInitiatePostRoC_cost_le
  shcrAcceptPreRoC_cost_le shcrAcceptPostRoC_cost_le shcrRoArmK_cost_le
  shcrKindHandlePreC_costAt_ro_le shcrKindHandlePostC_costAt_ro_le shcrOnlineArmBudget
  shcrKindHandlePreC_costAt_online_le shcrKindHandlePostC_costAt_online_le shcrKindResumeC_cost_le
  shcrKindChDoneC_cost_le shcrKindFinishC_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslSizeSpec litSpec expr_size_eq_astM expr_lit_eq_astM
  comp_cost_eq_astW comp_queries_eq_astW comp_size_eq_astM comp_lit_le_astM)
open _root_.Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astExprM astCompM astCompW sqWeightSpec)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  shcr1KeyKindHandlePreC shcr1KeyKindHandlePostC
  shcrKeyInd1KeyKindAtomicProg pqxdhKeyInd1KeyKindCostedSims)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindFix (
  shcrKeyInd1KeyKindAtomicProg_allOpsE_pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  compRename_queries dispatchKeyIndQ_cost_le runAt2_cost runAt4_cost runAt5_cost
  wrapInl_cost totalCost_join_le stepCostBudget_ge_six_q_total_add_four bits_avlHeightCap_le_stepCostBudget
  shcr1KeyKindInitC_cost_le_split shcr1KeyKindInitC_cost_le_total
  shcrRoListAtomicE_cost_le shcrNonSessionArmsK_cost_le)

/-! ## Step-Cost Bounds -/

private theorem shcrRoShadow_cost_le (capRo : ℕ) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ shcrKindStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roShadowQueryC tlPrimKeyInd capRo (shcrRoListAtomicE (.fst stE)) (.snd stE) secE).cost ≤
      4420 * bits capRo + 1312 + 2 * stE.cost + 2 * secE.cost := by
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (shcrRoListAtomicE (.fst stE)) (.snd stE) secE
  have hList := shcrRoListAtomicE_cost_le (.fst stE)
  simp only [Expr.cost] at hRo hList ⊢
  omega

private theorem shcrInitArmPostK_cost_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPostK S K_on capRo N_s opk).cost ≤
      29800 + 4000 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7250 * K_on +
        (4420 * bits capRo + 1400) := by
  have hPre := shcrInitiatePreRoC_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePreRoC S K_on opk)
  have hPost := shcrInitiatePostRoC_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePostRoC S K_on)
  let G0 := embedTy shcrInitMidTy :: embedTy (.sum SCS shcrInitMidTy) ::
    .prod (.base (.fin S.N_id))
      (.prod (.base (.fin N_s)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := shcrRoShadow_cost_le capRo (Γ := G0) .v3 (.fst .v0)
  simp only [shcrInitArmPostK, initPayToNatE, aop, runAt2_cost, runAt4_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v3, Expr.v4, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cost] at hRo ⊢
  omega

private theorem shcrInitArmPreK_cost_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPreK S K_on capRo N_s opk).cost ≤
      37900 + 5750 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7800 * K_on +
        (4420 * bits capRo + 1400) := by
  let tp := tryPauseC S K_on opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
    (Δ := [shcrStTy, initQTy]) .zero .zero
  have hTp : tp.cost ≤ 3844 + min K_on S.N_dh * 824 + K_on * 257 := by
    dsimp only [tp]
    rw [comp_cost_eq_astW]
    auto_ast
  have hTpMap := mapComp_cost_eleven_mul_le tlPrimKeyInd tp
  have hPost := shcrInitArmPostK_cost_le S K_on capRo N_s opk
  dsimp only [tp] at hTp hTpMap
  simp only [shcrInitArmPreK, initPayToNatE, aop, runAt2_cost, compRename_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v3, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cost]
  omega

private theorem shcrAccArmPostK_cost_le (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    (shcrAccArmPostK S K_on capRo N_o opk).cost ≤
      40700 + 16700 * min K_on S.N_dh + 960 * K_on + (4420 * bits capRo + 1400) := by
  have hPre := shcrAcceptPreRoC_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPreRoC S K_on opk)
  have hPost := shcrAcceptPostRoC_cost_le S K_on opk
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPostRoC S K_on opk)
  let G0 := embedTy shcrAccMidTy :: embedTy (.opt shcrAccMidTy) ::
    .prod (.base (.fin S.N_id))
      (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := shcrRoShadow_cost_le capRo (Γ := G0) .v3 (.fst .v0)
  simp only [shcrAccArmPostK, accPayToNatE, atomicRNoneE, aop, runAt2_cost, runAt5_cost, Comp.cost,
    Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost] at hRo ⊢
  omega

private theorem shcr1KeyKindHandles_cost_le (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindHandlePreC S b).cost + (pqKeyIndCodec S).codecCost ≤ shcrOnlineArmBudget f ∧
    (shcr1KeyKindHandlePostC S b).cost + (pqKeyIndCodec S).codecCost ≤ shcrOnlineArmBudget f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  have hCodec : (pqKeyIndCodec S).codecCost = 64 := rfl
  rcases shcrNonSessionArmsK_cost_le S f.M_on with ⟨hA1, hA2, hA3, hA4, hA9, hA11, hA12, hA13, hA14⟩
  have hI5Post := shcrInitArmPostK_cost_le S f.M_on f.roCap S.N_send_opk true
  have hI6Post := shcrInitArmPostK_cost_le S f.M_on f.roCap S.N_send_no_opk false
  have hI5Pre := shcrInitArmPreK_cost_le S f.M_on f.roCap S.N_send_opk true
  have hI6Pre := shcrInitArmPreK_cost_le S f.M_on f.roCap S.N_send_no_opk false
  have hA7 := shcrAccArmPostK_cost_le S f.M_on f.roCap S.N_opk true
  have hA8 := shcrAccArmPostK_cost_le S f.M_on f.roCap S.N_no_opk false
  have hA10 := shcrRoArmK_cost_le S f.roCap
  rw [hMdh, hMsess] at hI5Post hI6Post hI5Pre hI6Pre
  rw [hMdh] at hA7 hA8
  let M := shcrOnlineArmBudget f - 92
  have hv1 : (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
  have hPre : (shcr1KeyKindHandlePreC S b).cost ≤
      (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] _).cost + M + 26 := by
    dsimp only [shcr1KeyKindHandlePreC, shcrKindHandlePreC, ↓reduceIte]
    apply dispatchKeyIndQ_cost_le (B := M)
    all_goals
      simp only [ite_true, wrapInl_cost, M, shcrOnlineArmBudget]
      dsimp only [f] at *
      omega
  have hPost : (shcr1KeyKindHandlePostC S b).cost ≤
      (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] _).cost + M + 26 := by
    dsimp only [shcr1KeyKindHandlePostC, shcrKindHandlePostC, ↓reduceIte]
    apply dispatchKeyIndQ_cost_le (B := M)
    all_goals
      simp only [ite_true, M, shcrOnlineArmBudget]
      dsimp only [f] at *
      omega
  rw [hv1] at hPre hPost
  rw [hCodec]
  dsimp only [M, shcrOnlineArmBudget] at hPre hPost ⊢
  exact ⟨by omega, by omega⟩

/-- Per-query-kind step-cost bound for `shcrKeyInd1KeyKindAtomicProg`. -/
theorem shcrKeyInd1KeyKindAtomicProg_costByKind (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProg S b).CostBoundedByKind keyIndQueryKind (keyIndKindCounts b)
      (stepCostBudgetSplit S b b.q_ro) := by
  let f := keyIndCoreFuels S b
  let c0 := shcrOnlineArmBudget f - 64
  let c1 := 4420 * bits f.roCap + 1786
  refine twoStageCostBoundedByKind_fin2_of_armCosts (shcrKeyInd1KeyKindAtomicProg S b)
    keyIndQueryKind (keyIndKindCounts b) (c0 := c0) (c1 := c1)
    (fun st q hq => ?_) (fun st q hq => ?_) (fun st q hq => ?_) (fun st q hq => ?_) ?_
  · have h := shcrKindHandlePreC_costAt_online_le true S b st q hq
    dsimp only [shcrKeyInd1KeyKindAtomicProg, shcr1KeyKindHandlePreC, c0, f] at h ⊢
    omega
  · have h := shcrKindHandlePostC_costAt_online_le true S b st q hq
    dsimp only [shcrKeyInd1KeyKindAtomicProg, shcr1KeyKindHandlePostC, c0, f] at h ⊢
    omega
  · cases q with
    | roQuery sec =>
      have h := shcrKindHandlePreC_costAt_ro_le true S f.M_on f.roCap st sec
      dsimp only [shcrKeyInd1KeyKindAtomicProg, shcr1KeyKindHandlePreC, c1, f] at h ⊢
      omega
    | _ => simp [keyIndQueryKind] at hq
  · cases q with
    | roQuery sec =>
      have h := shcrKindHandlePostC_costAt_ro_le true S f.M_on f.roCap st sec
      dsimp only [shcrKeyInd1KeyKindAtomicProg, shcr1KeyKindHandlePostC, c1, f] at h ⊢
      omega
    | _ => simp [keyIndQueryKind] at hq
  · have hMax0 : max pqPrimIface.uCost (c0 + (pqKeyIndCodec S).codecCost) ≤ shcrOnlineArmBudget f := by
      change max 1 (c0 + 64) ≤ shcrOnlineArmBudget f
      simp only [c0, shcrOnlineArmBudget]
      omega
    have hMax1 : max pqPrimIface.uCost (c1 + (pqKeyIndCodec S).codecCost) ≤ 4420 * bits f.roCap + 1850 := by
      change max 1 (c1 + 64) ≤ 4420 * bits f.roCap + 1850
      simp only [c1]
      omega
    have hDone : (shcrKeyInd1KeyKindAtomicProg S b).chDone.cost ≤ shcrOnlineArmBudget f := by
      have : (shcrKeyInd1KeyKindAtomicProg S b).chDone.cost ≤ 50 := shcrKindChDoneC_cost_le
      simp only [shcrOnlineArmBudget]
      omega
    have hInit : (shcrKeyInd1KeyKindAtomicProg S b).init.cost ≤
        1000 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on := shcr1KeyKindInitC_cost_le_split S b
    have hRes : (shcrKeyInd1KeyKindAtomicProg S b).resume.cost ≤ shcrOnlineArmBudget f :=
      shcrKindResumeC_cost_le S b
    have hFin : (shcrKeyInd1KeyKindAtomicProg S b).finish.cost ≤ 100 + 23400 * f.M_on :=
      shcrKindFinishC_cost_le f.M_on
    have hMul0 := Nat.mul_le_mul_left f.M_on hMax0
    have hMul1 := Nat.mul_le_mul_left f.M_off hMax1
    have hJoin : (shcrKeyInd1KeyKindAtomicProg S b).init.cost +
        keyIndKindCounts b 0 * max pqPrimIface.uCost (c0 + (pqKeyIndCodec S).codecCost) +
        keyIndKindCounts b 1 * max pqPrimIface.uCost (c1 + (pqKeyIndCodec S).codecCost) +
        max (shcrKeyInd1KeyKindAtomicProg S b).chDone.cost (shcrKeyInd1KeyKindAtomicProg S b).resume.cost +
        (shcrKeyInd1KeyKindAtomicProg S b).finish.cost ≤
        (1000 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on) +
          (f.M_on + 1) * (42000 + 8000 * f.M_on + 16700 * f.M_dh + 15400 * f.M_sess) +
          (f.M_off + f.M_on + 1) * (4420 * bits f.roCap + 1850) + (100 + 23400 * f.M_on) := by
      have hmCR : max (shcrKeyInd1KeyKindAtomicProg S b).chDone.cost
          (shcrKeyInd1KeyKindAtomicProg S b).resume.cost ≤ shcrOnlineArmBudget f :=
        Nat.max_le.mpr ⟨hDone, hRes⟩
      change _ + f.M_on * _ + f.M_off * _ + _ + _ ≤ _
      simp only [shcrOnlineArmBudget] at hMul0 hmCR
      nlinarith
    refine Nat.le_trans hJoin (le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
      _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _ _))
    change _ ≤ 2 ^ 16 * (f.M_on + 1) * (f.M_on + 1) + 2 ^ 15 * (f.M_on + 1) * (f.M_dh + f.M_sess) +
      2 ^ 10 * (f.M_on + f.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (f.M_off + f.M_on) * (bits f.roCap + 4) + 2 ^ 13 * f.M_off * f.M_on +
      2 ^ 11 * f.M_dh ^ 2 + 2 ^ 8 * f.M_dh * f.M_sess
    by_cases hZero : f.M_off + f.M_on = 0
    · have hOff0 : f.M_off = 0 := by omega
      have hOn0 : f.M_on = 0 := by omega
      have hDh0 : f.M_dh = 0 := by
        dsimp [f, keyIndCoreFuels] at hOn0 ⊢
        omega
      have hSess0 : f.M_sess = 0 := by
        dsimp [f, keyIndCoreFuels] at hOn0 ⊢
        omega
      have hCap1 : f.roCap = 1 := by
        dsimp [f, keyIndCoreFuels] at hOff0 hOn0 ⊢
        omega
      rw [hOff0, hOn0, hDh0, hSess0, hCap1, bits_1]
      omega
    · have hPos : 1 ≤ f.M_off + f.M_on := by omega
      have hCapLe : f.roCap ≤ 3 * (f.M_off + f.M_on) := by
        dsimp [f, keyIndCoreFuels] at hPos ⊢
        omega
      have hBitsLe : bits f.roCap ≤ 4 * (f.M_off + f.M_on) := by
        have := bits_le_add_one f.roCap
        omega
      have hAvl : (f.M_off + f.M_on + 1) * (4420 * bits f.roCap + 1850) ≤
          2 ^ 13 * (f.M_off + f.M_on) * (bits f.roCap + 4) := by nlinarith
      have hQuad : 1100 + 23411 * f.M_on + (f.M_on + 1) * (42000 + 8000 * f.M_on) ≤
          2 ^ 16 * (f.M_on + 1) * (f.M_on + 1) := by nlinarith
      have hLin : (f.M_on + 1) * (16700 * f.M_dh + 15400 * f.M_sess) ≤
          2 ^ 15 * (f.M_on + 1) * (f.M_dh + f.M_sess) := by nlinarith
      have hLog : 22 * Nat.log 2 S.N_dh ≤
          2 ^ 10 * (f.M_on + f.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by nlinarith
      nlinarith

/-- Total step-cost bound for `shcrKeyInd1KeyKindAtomicProg`. -/
theorem shcrKeyInd1KeyKindAtomicProg_cost (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let f := keyIndCoreFuels S b
  have hU : pqPrimIface.uCost ≤ shcrOnlineArmBudget f := by
    change 1 ≤ shcrOnlineArmBudget f
    simp only [shcrOnlineArmBudget]
    omega
  have hDone : shcrKindChDoneC.cost ≤ shcrOnlineArmBudget f := by
    have := shcrKindChDoneC_cost_le
    simp only [shcrOnlineArmBudget]
    omega
  rcases shcr1KeyKindHandles_cost_le S b with ⟨hPre, hPost⟩
  refine Nat.le_trans (totalCost_join_le hU (shcr1KeyKindInitC_cost_le_total S b)
    hPre hPost hDone (shcrKindResumeC_cost_le S b) (shcrKindFinishC_cost_le f.M_on)) ?_
  have hMonLe : f.M_on ≤ b.q_total := Nat.min_le_right _ _
  have hMoffLe : f.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hMdhLe : f.M_dh ≤ min b.q_total S.N_dh := by
    dsimp [f, keyIndCoreFuels] at hMonLe ⊢
    omega
  have hMsessLe : f.M_sess ≤ min b.q_total S.N_sess_tot := by
    dsimp [f, keyIndCoreFuels] at hMonLe ⊢
    omega
  have hBitsCap : bits f.roCap ≤ 3 * b.q_total + 2 := by
    have hCap : f.roCap ≤ 3 * b.q_total + 1 := by
      dsimp [f, keyIndCoreFuels] at hMonLe hMoffLe ⊢
      omega
    have hb := bits_le_add_one f.roCap
    omega
  have hArmLe : shcrOnlineArmBudget f ≤
      52690 + 21260 * b.q_total + 16700 * min b.q_total S.N_dh + 15400 * min b.q_total S.N_sess_tot := by
    simp only [shcrOnlineArmBudget]
    nlinarith
  have hMul := Nat.mul_le_mul_left (b.q_total + 1) hArmLe
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
  generalize min b.q_total S.N_dh = md at hMdhLe hArmLe hMul ⊢
  generalize min b.q_total S.N_sess_tot = ms at hMsessLe hArmLe hMul ⊢
  nlinarith

/-! ## Primitive-Query and `.Bounded` Bounds -/

private theorem atomicPrim_queries_ast {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) {Q : ℕ}
    (h : astCompW (sqWeightSpec pqPrimIface samplerZeroQueryWeight primIfacePrimQueryWeight) c ≤ Q) :
    c.queries primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q :=
  (comp_queries_eq_astW primIfacePrimQueryWeight samplerZeroQueryWeight c).le.trans h

/-- Syntactic primitive-query bound for `shcrKeyInd1KeyKindAtomicProg`. -/
theorem shcrKeyInd1KeyKindAtomicProg_q_prim (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProg S b).totalQueries
        primIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  let Q := 80 * S.N_dh + 16 * S.N_sess_tot + 176
  have _hMon : (keyIndCoreFuels S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have _hM : min (keyIndCoreFuels S b).M_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have _hMs : min (keyIndCoreFuels S b).M_on S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  have _hRen : ∀ {Γ₁ Γ₂ τ} (ren : ∀ {a}, Var Γ₁ a → Var Γ₂ a) (c : Comp pqAtomicOps pqPrimIface Γ₁ τ),
      astCompW (sqWeightSpec pqPrimIface samplerZeroQueryWeight primIfacePrimQueryWeight) (compRename ren c) =
        astCompW (sqWeightSpec pqPrimIface samplerZeroQueryWeight primIfacePrimQueryWeight) c := fun ren c => by
    rw [← comp_queries_eq_astW, ← comp_queries_eq_astW, compRename_queries]
  have _hMap : ∀ {Γ t} (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      astCompW (sqWeightSpec pqPrimIface samplerZeroQueryWeight primIfacePrimQueryWeight)
          (mapComp tlPrimKeyInd c) ≤
        astCompW (sqWeightSpec _root_.SignalPqxdh.LegacyCosted.pqPrimIface primWS primW) c := fun c => by
    rw [← comp_queries_eq_astW, ← comp_queries_eq_astW, samplerZeroQueryWeight_eq]
    exact mapComp_queries_le tlPrimKeyInd primW primWS primIfacePrimQueryWeight tlPrimKeyInd_primW c
  have _hRo : ∀ {Γ} (cap : ℕ) (l : Expr pqAtomicOps Γ _) (t : Expr pqAtomicOps Γ _) (s : Expr pqAtomicOps Γ _),
      astCompW (sqWeightSpec pqPrimIface samplerZeroQueryWeight primIfacePrimQueryWeight)
          (roShadowQueryC tlPrimKeyInd cap l t s) = 0 := fun cap l t s => by
    rw [← comp_queries_eq_astW, samplerZeroQueryWeight_eq]
    exact roShadowQueryC_queries_zero tlPrimKeyInd primIfacePrimQueryWeight cap l t s
  have hInit : (shcrKeyInd1KeyKindAtomicProg S b).init.queries
      primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 0 := atomicPrim_queries_ast _ (by auto_ast)
  have hChDone : (shcrKeyInd1KeyKindAtomicProg S b).chDone.queries
      primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 0 := atomicPrim_queries_ast _ (by auto_ast)
  have hFinish : (shcrKeyInd1KeyKindAtomicProg S b).finish.queries
      primIfacePrimQueryWeight samplerZeroQueryWeight ≤ b.q_total := atomicPrim_queries_ast _ (by auto_ast)
  have hResume : (shcrKeyInd1KeyKindAtomicProg S b).resume.queries
      primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := atomicPrim_queries_ast _ (by auto_ast)
  have hPreQ : (shcrKeyInd1KeyKindAtomicProg S b).handlePre.queries
      primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := atomicPrim_queries_ast _ (by auto_ast)
  have hPostQ : (shcrKeyInd1KeyKindAtomicProg S b).handlePost.queries
      primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := atomicPrim_queries_ast _ (by auto_ast)
  have hmH : max ((shcrKeyInd1KeyKindAtomicProg S b).handlePre.queries
        primIfacePrimQueryWeight samplerZeroQueryWeight)
      ((shcrKeyInd1KeyKindAtomicProg S b).handlePost.queries
        primIfacePrimQueryWeight samplerZeroQueryWeight) ≤ Q := Nat.max_le.mpr ⟨hPreQ, hPostQ⟩
  have hmCR : max ((shcrKeyInd1KeyKindAtomicProg S b).chDone.queries
        primIfacePrimQueryWeight samplerZeroQueryWeight)
      ((shcrKeyInd1KeyKindAtomicProg S b).resume.queries
        primIfacePrimQueryWeight samplerZeroQueryWeight) ≤ Q := Nat.max_le.mpr ⟨by omega, hResume⟩
  have hMul := Nat.mul_le_mul_left b.q_total hmH
  change (shcrKeyInd1KeyKindAtomicProg S b).init.queries _ _ +
      b.q_total * max _ _ + max _ _ + (shcrKeyInd1KeyKindAtomicProg S b).finish.queries _ _ ≤
    primQueryBudget S b
  unfold primQueryBudget
  dsimp only [Q] at hMul hmCR
  nlinarith

/-- Evaluates `shcrKeyInd1KeyKindAtomicProg` to a `.Bounded` two-stage `KemShCrAdv` across both stages. -/
theorem shcrKeyInd1KeyKindAtomicProg_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    ((pqxdhKeyInd1KeyKindCostedSims S).eval.shcr b A).Bounded := by
  have hQ := shcrKeyInd1KeyKindAtomicProg_q_prim S b
  have hw : ∀ (g : pqPrimIface.Tag) (x : (pqPrimIface.dom g).denote),
      isPrimQuery₀ (pqPrimIface.enc g x) = true → 1 ≤ primIfacePrimQueryWeight g :=
    fun _ _ _ => Nat.le_refl 1
  have hFwd : ∀ n : ℕ, (pqPrimIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery₀ q = true) 0 :=
    fun n => (isQueryBoundP_query_iff (spec := _root_.SignalPqxdh.PrimBaseSpec)
      (fun q => isPrimQuery₀ q = true) (Sum.inl n) 0).2 (fun h => by cases h)
  exact ⟨fun pk sk => (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.TwoStageCostedReduction.eval1_queryBound
      (shcrKeyInd1KeyKindAtomicProg S b) (fun q => isPrimQuery₀ q = true)
      primIfacePrimQueryWeight samplerZeroQueryWeight hw hFwd
      (fun _ => A.1.run) (pk, sk) b.q_total false).mono hQ,
    fun st ss ct => (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.TwoStageCostedReduction.eval2_queryBound
      (shcrKeyInd1KeyKindAtomicProg S b) (fun q => isPrimQuery₀ q = true)
      primIfacePrimQueryWeight samplerZeroQueryWeight hw hFwd
      st (ss, ct) b.q_total false).mono hQ⟩

/-! ## Program-Size and `GRed2BlockBounded` Bounds -/

private theorem shcrSizeAstSetup (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    let bs := bits (stepCostBudget S b)
    (∀ {Γ₁ Γ₂ τ} (ren : ∀ {a}, Var Γ₁ a → Var Γ₂ a) (e : Expr pqAtomicOps Γ₁ τ),
      astExprM (dslSizeSpec pqPrimIface) (exprRename ren e) =
        astExprM (dslSizeSpec pqPrimIface) e) ∧
    (∀ {Γ₁ Γ₂ τ} (ren : ∀ {a}, Var Γ₁ a → Var Γ₂ a) (c : Comp pqAtomicOps pqPrimIface Γ₁ τ),
      astCompM (dslSizeSpec pqPrimIface) (compRename ren c) =
        astCompM (dslSizeSpec pqPrimIface) c) ∧
    (∀ {Γ τ} (e : Expr pqxdhOps Γ τ),
      astExprM (dslSizeSpec pqPrimIface) (mapExpr e) =
        astExprM (dslSizeSpec _root_.SignalPqxdh.LegacyCosted.pqPrimIface) e +
          astExprM (litSpec _root_.SignalPqxdh.LegacyCosted.pqPrimIface) e) ∧
    (∀ {Γ t} (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      astCompM (dslSizeSpec pqPrimIface) (mapComp tlPrimKeyInd c) ≤
        10 * astCompM (dslSizeSpec _root_.SignalPqxdh.LegacyCosted.pqPrimIface) c +
          astCompM (litSpec _root_.SignalPqxdh.LegacyCosted.pqPrimIface) c) ∧
    (∀ {Γ} (l : Expr pqAtomicOps Γ _) (t : Expr pqAtomicOps Γ _) (s : Expr pqAtomicOps Γ _),
      astCompM (dslSizeSpec pqPrimIface) (roShadowQueryC tlPrimKeyInd f.roCap l t s) ≤
        1800 + 2 * bs + astExprM (dslSizeSpec pqPrimIface) l + astExprM (dslSizeSpec pqPrimIface) t +
          2 * astExprM (dslSizeSpec pqPrimIface) s) ∧
    (∀ N_s opk,
      astCompM (dslSizeSpec pqPrimIface) (shcrInitArmPostK S f.M_on f.roCap N_s opk) ≤ 39000 + 320 * bs) ∧
    (∀ N_s opk,
      astCompM (dslSizeSpec pqPrimIface) (shcrInitArmPreK S f.M_on f.roCap N_s opk) ≤ 55000 + 460 * bs) ∧
    (∀ N_o opk,
      astCompM (dslSizeSpec pqPrimIface) (shcrAccArmPostK S f.M_on f.roCap N_o opk) ≤ 50000 + 280 * bs) := by
  intro f bs
  have hBud := stepCostBudget_ge_six_q_total_add_four S b
  have hMon : f.M_on ≤ b.q_total := Nat.min_le_right _ _
  have hMoff : f.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hCap : f.roCap ≤ 3 * b.q_total + 1 := by
    dsimp [f, keyIndCoreFuels] at hMon hMoff ⊢
    omega
  have _hbK : bits f.M_on ≤ bs := bits_mono (Nat.le_trans hMon (by omega))
  have _hbD : bits (min f.M_on S.N_dh) ≤ bs :=
    bits_mono (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hMon (by omega)))
  have _hbS : bits (min f.M_on S.N_sess_tot) ≤ bs :=
    bits_mono (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hMon (by omega)))
  have _hbA : bits (avlHeightCap f.roCap) ≤ bs := bits_avlHeightCap_le_stepCostBudget S b hCap
  have hRenE : ∀ {Γ₁ Γ₂ τ} (ren : ∀ {a}, Var Γ₁ a → Var Γ₂ a) (e : Expr pqAtomicOps Γ₁ τ),
      astExprM (dslSizeSpec pqPrimIface) (exprRename ren e) =
        astExprM (dslSizeSpec pqPrimIface) e := fun ren e => by
    rw [← expr_size_eq_astM, ← expr_size_eq_astM, exprRename_size]
  have hRenC : ∀ {Γ₁ Γ₂ τ} (ren : ∀ {a}, Var Γ₁ a → Var Γ₂ a) (c : Comp pqAtomicOps pqPrimIface Γ₁ τ),
      astCompM (dslSizeSpec pqPrimIface) (compRename ren c) =
        astCompM (dslSizeSpec pqPrimIface) c := fun ren c => by
    rw [← comp_size_eq_astM, ← comp_size_eq_astM, compRename_size]
  have hMapE : ∀ {Γ τ} (e : Expr pqxdhOps Γ τ),
      astExprM (dslSizeSpec pqPrimIface) (mapExpr e) =
        astExprM (dslSizeSpec _root_.SignalPqxdh.LegacyCosted.pqPrimIface) e +
          astExprM (litSpec _root_.SignalPqxdh.LegacyCosted.pqPrimIface) e := fun e => by
    rw [← expr_size_eq_astM, ← expr_size_eq_astM,
      ← expr_lit_eq_astM _root_.SignalPqxdh.LegacyCosted.pqPrimIface, mapExpr_size]
  have hMapC : ∀ {Γ t} (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      astCompM (dslSizeSpec pqPrimIface) (mapComp tlPrimKeyInd c) ≤
        10 * astCompM (dslSizeSpec _root_.SignalPqxdh.LegacyCosted.pqPrimIface) c +
          astCompM (litSpec _root_.SignalPqxdh.LegacyCosted.pqPrimIface) c := fun c => by
    rw [← comp_size_eq_astM]
    exact (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe c).trans <|
      Nat.add_le_add (Nat.mul_le_mul_left 10 (comp_size_eq_astM c).le) (comp_lit_le_astM c)
  have _hSrch : ∀ {Γ V} (t : Expr pqAtomicOps Γ _) (k : Expr pqAtomicOps Γ _),
      astCompM (dslSizeSpec pqPrimIface) (avlSearchB192C (I := pqPrimIface) f.roCap (V := V) t k) ≤
        200 + bits (avlHeightCap f.roCap) +
          astExprM (dslSizeSpec pqPrimIface) t + astExprM (dslSizeSpec pqPrimIface) k := fun t k => by
    rw [← comp_size_eq_astM, ← expr_size_eq_astM, ← expr_size_eq_astM]
    exact avlSearchB192C_size_le f.roCap t k
  have _hIns : ∀ {Γ K V} (t : Expr pqAtomicOps Γ _) (p : Expr pqAtomicOps Γ _)
      (k : Expr pqAtomicOps Γ _) (v : Expr pqAtomicOps Γ _),
      astCompM (dslSizeSpec pqPrimIface)
          (avlInsertAtPathC (I := pqPrimIface) f.roCap (K := K) (V := V) t p k v) ≤
        1500 + bits (avlHeightCap f.roCap) + astExprM (dslSizeSpec pqPrimIface) t +
          astExprM (dslSizeSpec pqPrimIface) p + astExprM (dslSizeSpec pqPrimIface) k +
          astExprM (dslSizeSpec pqPrimIface) v := fun t p k v => by
    rw [← comp_size_eq_astM, ← expr_size_eq_astM, ← expr_size_eq_astM, ← expr_size_eq_astM,
      ← expr_size_eq_astM]
    exact avlInsertAtPathC_size_le f.roCap t p k v
  have hRoSh : ∀ {Γ} (l : Expr pqAtomicOps Γ _) (t : Expr pqAtomicOps Γ _) (s : Expr pqAtomicOps Γ _),
      astCompM (dslSizeSpec pqPrimIface) (roShadowQueryC tlPrimKeyInd f.roCap l t s) ≤
        1800 + 2 * bs + astExprM (dslSizeSpec pqPrimIface) l + astExprM (dslSizeSpec pqPrimIface) t +
          2 * astExprM (dslSizeSpec pqPrimIface) s := fun l t s => by auto_ast
  have hInitP : ∀ N_s opk,
      astCompM (dslSizeSpec pqPrimIface) (shcrInitArmPostK S f.M_on f.roCap N_s opk) ≤ 39000 + 320 * bs :=
    fun _ _ => by auto_ast
  exact ⟨hRenE, hRenC, hMapE, hMapC, hRoSh, hInitP, fun _ _ => by auto_ast, fun _ _ => by auto_ast⟩

private theorem shcrHandlePre_size_le (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProg S b).handlePre.size ≤ 289000 + 2000 * bits (stepCostBudget S b) := by
  have hBud := stepCostBudget_ge_six_q_total_add_four S b
  have hMon : (keyIndCoreFuels S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have _hbK : bits (keyIndCoreFuels S b).M_on ≤ bits (stepCostBudget S b) :=
    bits_mono (Nat.le_trans hMon (by omega))
  have _hbD : bits (min (keyIndCoreFuels S b).M_on S.N_dh) ≤ bits (stepCostBudget S b) :=
    bits_mono (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hMon (by omega)))
  obtain ⟨_hRenE, _hRenC, _hMapE, _hMapC, _hRoSh, _hInitP, _hInitPre, _hAccP⟩ := shcrSizeAstSetup S b
  rw [comp_size_eq_astM]
  auto_ast

private theorem shcrHandlePost_size_le (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProg S b).handlePost.size ≤ 257000 + 1720 * bits (stepCostBudget S b) := by
  have hBud := stepCostBudget_ge_six_q_total_add_four S b
  have hMon : (keyIndCoreFuels S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have _hbK : bits (keyIndCoreFuels S b).M_on ≤ bits (stepCostBudget S b) :=
    bits_mono (Nat.le_trans hMon (by omega))
  have _hbD : bits (min (keyIndCoreFuels S b).M_on S.N_dh) ≤ bits (stepCostBudget S b) :=
    bits_mono (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hMon (by omega)))
  obtain ⟨_hRenE, _hRenC, _hMapE, _hMapC, _hRoSh, _hInitP, _hInitPre, _hAccP⟩ := shcrSizeAstSetup S b
  rw [comp_size_eq_astM]
  auto_ast

private theorem shcrKeyInd1KeyKindAtomicProg_size_le (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hBud := stepCostBudget_ge_six_q_total_add_four S b
  have hMon : (keyIndCoreFuels S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have _hbSent : bits (keyIndSentinel S b) ≤ bits (stepCostBudget S b) :=
    bits_mono (Nat.le_trans (keyIndSentinel_le S b) (by omega))
  have _hbSentL : Nat.log 2 (keyIndSentinel S b) + 1 ≤ bits (stepCostBudget S b) := _hbSent
  have _hbK : bits (keyIndCoreFuels S b).M_on ≤ bits (stepCostBudget S b) :=
    bits_mono (Nat.le_trans hMon (by omega))
  have _hbKL : Nat.log 2 (keyIndCoreFuels S b).M_on + 1 ≤ bits (stepCostBudget S b) := _hbK
  have _hbD : bits (min (keyIndCoreFuels S b).M_on S.N_dh) ≤ bits (stepCostBudget S b) :=
    bits_mono (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hMon (by omega)))
  have _hbS : bits (min (keyIndCoreFuels S b).M_on S.N_sess_tot) ≤ bits (stepCostBudget S b) :=
    bits_mono (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hMon (by omega)))
  obtain ⟨_hRenE, _hRenC, _hMapE, _hMapC, _hRoSh, _hInitP, _hInitPre, _hAccP⟩ := shcrSizeAstSetup S b
  have hInitSz : (shcrKeyInd1KeyKindAtomicProg S b).init.size ≤ 1200 + 10 * bits (stepCostBudget S b) := by
    rw [comp_size_eq_astM]
    auto_ast
  have hPostSz := shcrHandlePost_size_le S b
  have hPreSz := shcrHandlePre_size_le S b
  have hDoneSz : (shcrKeyInd1KeyKindAtomicProg S b).chDone.size ≤ 700 := by
    rw [comp_size_eq_astM]
    auto_ast
  have hResSz : (shcrKeyInd1KeyKindAtomicProg S b).resume.size ≤ 28500 + 180 * bits (stepCostBudget S b) := by
    rw [comp_size_eq_astM]
    auto_ast
  have hFinSz : (shcrKeyInd1KeyKindAtomicProg S b).finish.size ≤ 12200 + 70 * bits (stepCostBudget S b) := by
    rw [comp_size_eq_astM]
    auto_ast
  have h0 : 588600 ≤ reductionSizeBudget := by decide
  change (shcrKeyInd1KeyKindAtomicProg S b).init.size + (shcrKeyInd1KeyKindAtomicProg S b).handlePre.size +
    (shcrKeyInd1KeyKindAtomicProg S b).chDone.size + (shcrKeyInd1KeyKindAtomicProg S b).resume.size +
    (shcrKeyInd1KeyKindAtomicProg S b).handlePost.size + (shcrKeyInd1KeyKindAtomicProg S b).finish.size ≤ _
  omega

/-- Two-stage block-size and program-size bound for `shcrKeyInd1KeyKindAtomicProg`. -/
theorem shcrKeyInd1KeyKindAtomicProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRed2BlockBounded S b ℓ (shcrKeyInd1KeyKindAtomicProg S b) :=
  gred2BlockBounded_atomic_of_totalCost_le (I := pqPrimIface) pqAtomicSamplers_sizeHonest
    one_le_pqPrimIface_qCost one_le_pqAtomicSamplers_sCost S b ℓ
    (shcrKeyInd1KeyKindAtomicProg S b) (shcrKeyInd1KeyKindAtomicProg_cost S b)
    (shcrKeyInd1KeyKindAtomicProg_size_le S b) (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_keyInd_prim S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (shcrKeyInd1KeyKindAtomicProg_allOpsE_pqFixOkE S b)

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBounds
