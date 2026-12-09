/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost

/-!
# Step-Cost Bound for the Hoisted `shcrKeyInd1KeyKindAtomicProgH` (E8 lane A1)

`shcrKeyInd1KeyKindAtomicProgH S b` meets the same `stepCostBudget S b` as the unhoisted
`shcrKeyInd1KeyKindAtomicProg`. The hoisted session legs (`KeyIndCoreKHCost`) cost slightly more
than their unhoisted counterparts (one extra `qPow8` per accept, larger `tryPause`/initiate
constants), so the online arms use the enlarged per-arm budget `shcrOnlineArmBudgetH`. The resume
and challenge-done stages are charged once against the unhoisted `shcrOnlineArmBudget`, which keeps
the `q_total = 0` case inside `stepCostBudget`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH

public section

set_option autoImplicit false

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.ReductionDsl (Expr Comp pqAtomicOps pqPrimIface pqKeyIndCodec PB bits atomicPureOps AtomicPureOp)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  tlPrimKeyInd embedTy finSidToNatExpr compRename_cost mapComp_cost_eleven_mul_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (initQTy shcrStTy SCS bits_le_add_one)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  KeyIndCoreFuels keyIndCoreFuels shcrKindStTy shcrInitMidTy shcrAccMidTy
  shcrInitPrin1KeyLeg shcrCorruptLeg shcrActiveGenSpkLeg shcrGenOpkLeg shcrTestLeg
  shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg shcrRevSpkLeg
  atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE
  shcrRoListAtomicE shcrLiftLegArmK shcrRoArmK shcrKindChDoneC shcrResumePreRoC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  roShadowQueryC_cost_le shcrRoArmK_cost_le shcrOnlineArmBudget
  shcrKindChDoneC_cost_le shcrResumePreRoC_cost_le shcrKindFinishC_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (
  tryPauseHC shcrInitiatePreRoCH shcrInitiatePostRoCH shcrAcceptPreRoCH shcrAcceptPostRoCH shcrResumePostRoCH
  shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrKindHandlePreCH shcrKindHandlePostCH shcrKindResumeCH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost (
  tryPauseHC_cost_le shcrInitiatePreRoCH_cost_le shcrInitiatePostRoCH_cost_le
  shcrAcceptPreRoCH_cost_le shcrAcceptPostRoCH_cost_le shcrResumePostRoCH_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH shcr1KeyKindHandlePostCH shcrKeyInd1KeyKindAtomicProgH)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  dispatchKeyIndQ_cost_le runAt2_cost runAt3_cost runAt4_cost runAt5_cost runAt6_cost wrapInl_cost
  shcr1KeyKindInitC_cost_le_total shcrRoListAtomicE_cost_le shcrNonSessionArmsK_cost_le totalCost_join_le)

private theorem shcrInitArmPostKH_cost_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPostKH S K_on capRo N_s opk).cost ≤
      37500 + 4000 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7950 * K_on + (4420 * bits capRo + 1400) :=
          by
  have hPre := shcrInitiatePreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePreRoCH S K_on opk)
  have hPost := shcrInitiatePostRoCH_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePostRoCH S K_on)
  let G0 := embedTy shcrInitMidTy :: embedTy (.sum SCS shcrInitMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0) (shcrRoListAtomicE (.fst .v3)) (.snd .v3)
      (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le (Γ := G0) (.fst .v3)
  simp only [shcrInitArmPostKH, initPayToNatE, aop, runAt2_cost, runAt4_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v3, Expr.v4, pqAtomicOps, atomicPureOps, AtomicPureOp.cost] at hRo hRoList ⊢; omega

private theorem shcrInitArmPreKH_cost_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPreKH S K_on capRo N_s opk).cost ≤
      46300 + 5750 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 9200 * K_on + (4420 * bits capRo + 1400) :=
          by
  let tp := tryPauseHC S K_on opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy]) (Δ := [shcrStTy,
      initQTy]) .zero .zero
  have hTp : tp.cost ≤ 3902 + 556 * min K_on S.N_dh + 321 * K_on := tryPauseHC_cost_le S K_on opk
  have hTpMap := mapComp_cost_eleven_mul_le tlPrimKeyInd tp
  have hPost := shcrInitArmPostKH_cost_le S K_on capRo N_s opk
  dsimp only [tp] at hTp hTpMap
  simp only [shcrInitArmPreKH, initPayToNatE, aop, runAt2_cost, compRename_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v3, pqAtomicOps, atomicPureOps, AtomicPureOp.cost]; omega

private theorem shcrAccArmPostKH_cost_le (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    (shcrAccArmPostKH S K_on capRo N_o opk).cost ≤
      56100 + 16700 * min K_on S.N_dh + 960 * K_on + (4420 * bits capRo + 1400) := by
  have hPre := shcrAcceptPreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPreRoCH S K_on opk)
  have hPost := shcrAcceptPostRoCH_cost_le S K_on opk
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPostRoCH S K_on opk)
  let G0 := embedTy shcrAccMidTy :: embedTy (.opt shcrAccMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin N_o))
        (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0) (shcrRoListAtomicE (.fst .v3)) (.snd .v3)
      (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le (Γ := G0) (.fst .v3)
  simp only [shcrAccArmPostKH, accPayToNatE, atomicRNoneE, aop, runAt2_cost, runAt5_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, pqAtomicOps, atomicPureOps,
        AtomicPureOp.cost] at hRo hRoList ⊢; omega

/-- Per-arm online budget for the hoisted handlers (the unhoisted `shcrOnlineArmBudget` plus
    `16000 + 2000 * M_on` for the extra hoisted-leg work). -/
@[expose] def shcrOnlineArmBudgetH (f : KeyIndCoreFuels) : ℕ :=
  58000 + 10000 * f.M_on + 16700 * f.M_dh + 15400 * f.M_sess + (4420 * bits f.roCap + 1850)

private theorem shcr1KeyKindHandlePreCH_cost_le (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindHandlePreCH S b).cost + (pqKeyIndCodec S).codecCost ≤ shcrOnlineArmBudgetH f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  have hCodec : (pqKeyIndCodec S).codecCost = 64 := rfl
  rcases shcrNonSessionArmsK_cost_le S f.M_on with ⟨hA1, hA2, hA3, hA4, hA9, hA11, hA12, hA13, hA14⟩
  have hA5 := shcrInitArmPreKH_cost_le S f.M_on f.roCap S.N_send_opk true
  have hA6 := shcrInitArmPreKH_cost_le S f.M_on f.roCap S.N_send_no_opk false
  have hA7 := shcrAccArmPostKH_cost_le S f.M_on f.roCap S.N_opk true
  have hA8 := shcrAccArmPostKH_cost_le S f.M_on f.roCap S.N_no_opk false
  have hA10 := shcrRoArmK_cost_le S f.roCap
  rw [hMdh] at hA5 hA6 hA7 hA8
  rw [hMsess] at hA5 hA6
  let M := shcrOnlineArmBudgetH f - 92
  have hv1 : (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
  have hH : (shcr1KeyKindHandlePreCH S b).cost ≤
      (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] _).cost + M + 26 := by
    dsimp only [shcr1KeyKindHandlePreCH, shcrKindHandlePreCH, ↓reduceIte]
    apply dispatchKeyIndQ_cost_le (B := M) <;>
      (simp only [ite_true, wrapInl_cost, M, shcrOnlineArmBudgetH]; dsimp only [f] at *; omega)
  rw [hCodec]
  rw [hv1] at hH
  dsimp only [M, shcrOnlineArmBudgetH] at hH ⊢
  omega

private theorem shcr1KeyKindHandlePostCH_cost_le (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindHandlePostCH S b).cost + (pqKeyIndCodec S).codecCost ≤ shcrOnlineArmBudgetH f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  have hCodec : (pqKeyIndCodec S).codecCost = 64 := rfl
  rcases shcrNonSessionArmsK_cost_le S f.M_on with ⟨hA1, hA2, hA3, hA4, hA9, hA11, hA12, hA13, hA14⟩
  have hA5 := shcrInitArmPostKH_cost_le S f.M_on f.roCap S.N_send_opk true
  have hA6 := shcrInitArmPostKH_cost_le S f.M_on f.roCap S.N_send_no_opk false
  have hA7 := shcrAccArmPostKH_cost_le S f.M_on f.roCap S.N_opk true
  have hA8 := shcrAccArmPostKH_cost_le S f.M_on f.roCap S.N_no_opk false
  have hA10 := shcrRoArmK_cost_le S f.roCap
  rw [hMdh] at hA5 hA6 hA7 hA8
  rw [hMsess] at hA5 hA6
  let M := shcrOnlineArmBudgetH f - 92
  have hv1 : (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
  have hH : (shcr1KeyKindHandlePostCH S b).cost ≤
      (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] _).cost + M + 26 := by
    dsimp only [shcr1KeyKindHandlePostCH, shcrKindHandlePostCH, ↓reduceIte]
    apply dispatchKeyIndQ_cost_le (B := M) <;>
      (simp only [ite_true, M, shcrOnlineArmBudgetH]; dsimp only [f] at *; omega)
  rw [hCodec]
  rw [hv1] at hH
  dsimp only [M, shcrOnlineArmBudgetH] at hH ⊢
  omega

private theorem shcr1KeyKindResumeCH_cost_le (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindResumeCH S b).cost ≤ shcrOnlineArmBudget f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  have hPre := shcrResumePreRoC_cost_le
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd shcrResumePreRoC
  have hPost := shcrResumePostRoCH_cost_le S f.M_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrResumePostRoCH S f.M_on)
  let G0 := [embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
               (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))),
             shcrKindStTy, embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
                 .prod (PB 32) (PB 1568)]
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd f.roCap (Γ := G0) (shcrRoListAtomicE (.fst .v1)) (.snd .v1)
      (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le (Γ := G0) (.fst .v1)
  have hCost : (shcrKindResumeCH S f.M_on f.roCap).cost ≤
      17000 + 2200 * min f.M_on S.N_dh + 15400 * min f.M_on S.N_sess_tot + 6700 * f.M_on +
        (4420 * bits f.roCap + 1400) := by
    simp only [shcrKindResumeCH, runAt3_cost, runAt6_cost,
      Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hRo hRoList ⊢; omega
  refine Nat.le_trans hCost ?_
  rw [hMdh, hMsess]
  clear_value f
  clear hMdh hMsess
  simp only [shcrOnlineArmBudget]
  omega

/-- Total step-cost bound for the hoisted `shcrKeyInd1KeyKindAtomicProgH`. -/
theorem shcrKeyInd1KeyKindAtomicProgH_totalCost_le (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let f := keyIndCoreFuels S b
  have hU : pqPrimIface.uCost ≤ shcrOnlineArmBudgetH f := by
    change 1 ≤ shcrOnlineArmBudgetH f
    simp only [shcrOnlineArmBudgetH]
    omega
  have hDone : shcrKindChDoneC.cost ≤ shcrOnlineArmBudget f := by
    have := shcrKindChDoneC_cost_le
    simp only [shcrOnlineArmBudget]
    omega
  refine Nat.le_trans (totalCost_join_le hU (shcr1KeyKindInitC_cost_le_total S b)
    (shcr1KeyKindHandlePreCH_cost_le S b) (shcr1KeyKindHandlePostCH_cost_le S b)
    hDone (shcr1KeyKindResumeCH_cost_le S b) (shcrKindFinishC_cost_le f.M_on)) ?_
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
  have hArmLe : shcrOnlineArmBudgetH f ≤
      68690 + 23260 * b.q_total + 16700 * min b.q_total S.N_dh + 15400 * min b.q_total S.N_sess_tot := by
    simp only [shcrOnlineArmBudgetH]
    nlinarith
  have hResLe : shcrOnlineArmBudget f ≤
      52690 + 21260 * b.q_total + 16700 * min b.q_total S.N_dh + 15400 * min b.q_total S.N_sess_tot := by
    simp only [shcrOnlineArmBudget]
    nlinarith
  have hMul := Nat.mul_le_mul_left b.q_total hArmLe
  refine Nat.le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b)
  generalize min b.q_total S.N_dh = md at hMdhLe hArmLe hResLe hMul ⊢
  generalize min b.q_total S.N_sess_tot = ms at hMsessLe hArmLe hResLe hMul ⊢
  nlinarith

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH
