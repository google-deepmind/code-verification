/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFs -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.DFProgBoundsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsShifted
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.ReductionDsl.CostWBounds
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.ReductionDsl.Fig8ExcessCosts
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.ReductionDsl.Fig8WeightedParts
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.ReductionDsl.Notation

/-!
# `N10b`: Tight `compCostW` bounds on `deliverForgeEC` / `deliverForgeECGen`-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.DFProgFsStage2DeliverCost

public section

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM.Construction (Header healEpoch)
open _root_.ReductionDsl (Sig Ops Ty Expr Comp Iface bits)
open scoped Computational.Proofs.ReductionDsl.Notation
open _root_.CryptoGames.LibsignalSession (maxForwardJumps)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded bits_le_bits_qep_add
  bits_succ_le cGsEpoch_cost cGsSt_cost esAbort_cost esG_cost esH_cost isSomeE_cost
  modeCfgEC_injectFullE_cost_le pGet_cost v0_cost v1_cost v2_cost v3_cost)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (HooksExcessBounded ckaOpC ckaSampC
  compExcessUB corrDoomE_excessUB exprExcessUB modeCfgEC_challMsgE_excessUB
  modeCfgEC_challOKE_excessUB modeCfgEC_injectFullE_excessUB optNatLit_excessUB vSendC_excessUB_le)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound compCostW_le_of_parts
  bits_le_add_one)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (bits_one)
open Computational.Proofs.SessionCostedFig8.CostWEngine (compCostW_bind_le compCostW_caseSum_le)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsShifted (corrECShifted_cost_le_corrEC
  transmitEC_cost_2_eq_3 challEC_cost_2_eq_3 deliverForgeECGen_cost_le deliverForgeECGen_excessUB_le
  corrECShiftedPaper_excessUB_eq injectECGen_excessUB_eq)

section DeliverCostHelpers

private theorem mode_tH_le_add5 {mo : CryptoGames.SM.Construction.Mode} {m : ℕ}
    (h : mo.tL.getD 0 ≤ m) : mo.tH ≤ m + 2 := by
  unfold CryptoGames.SM.Construction.Mode.tH healEpoch
  cases ht : mo.tL <;> simp [ht] at h ⊢; omega

private theorem outer_df_compCostW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec}
    (opC : O'.Op → ℕ) (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ)
    {esT smqT dfqT rT1 rT2 outT : Ty S'}
    (c1 : Comp O' I' [smqT, .prod esT (.sum smqT dfqT), esT, .sum smqT dfqT] rT1)
    (k1 : Comp O' I' [rT1, smqT, .prod esT (.sum smqT dfqT), esT, .sum smqT dfqT] outT)
    (c2 : Comp O' I' [dfqT, .prod esT (.sum smqT dfqT), esT, .sum smqT dfqT] rT2)
    (k2 : Comp O' I' [rT2, dfqT, .prod esT (.sum smqT dfqT), esT, .sum smqT dfqT] outT)
    {w1 w2 : ℕ} (hw1 : compCostW opC sC qC c1 ≤ w1) (hk1 : compCostW opC sC qC k1 ≤ 15)
    (hw2 : compCostW opC sC qC c2 ≤ w2) (hk2 : compCostW opC sC qC k2 ≤ 15) :
    compCostW opC sC qC (.bind (.ret (.pair .v0 .v1)) (.caseSum (.snd .v0) (.bind c1 k1) (.bind c2 k2))) ≤
      max w1 w2 + 30 := by
  let M := max w1 w2
  refine (compCostW_bind_le _ _ 6 (M + 22) (by rdsl_costW_le)
    (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 16) (by rdsl_costW_le)
      ((compCostW_bind_le _ _ M 15 (hw1.trans (Nat.le_max_left _ _)) hk1).trans (by omega))
      ((compCostW_bind_le _ _ M 15 (hw2.trans (Nat.le_max_right _ _)) hk2).trans (by omega)))
      (by omega))).trans (by dsimp only [M]; omega)

private theorem implEC_skeleton_compCostW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec}
    {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {esT trQ chQ dlQ ijQ crQ r1 r2 r3 r4 r5 outT : Ty S'}
    {es : Expr O' Γ' esT} {q : Expr O' Γ' (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ)}
    {c1 : Comp O' I' (trQ :: .sum trQ chQ :: .sum (.sum trQ chQ) dlQ :: .sum (.sum (.sum trQ chQ) dlQ) ijQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') r1}
    {k1 : Comp O' I' (r1 :: trQ :: .sum trQ chQ :: .sum (.sum trQ chQ) dlQ :: .sum (.sum (.sum trQ chQ) dlQ) ijQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') outT}
    {c2 : Comp O' I' (chQ :: .sum trQ chQ :: .sum (.sum trQ chQ) dlQ :: .sum (.sum (.sum trQ chQ) dlQ) ijQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') r2}
    {k2 : Comp O' I' (r2 :: chQ :: .sum trQ chQ :: .sum (.sum trQ chQ) dlQ :: .sum (.sum (.sum trQ chQ) dlQ) ijQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') outT}
    {c3 : Comp O' I' (dlQ :: .sum (.sum trQ chQ) dlQ :: .sum (.sum (.sum trQ chQ) dlQ) ijQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') r3}
    {k3 : Comp O' I' (r3 :: dlQ :: .sum (.sum trQ chQ) dlQ :: .sum (.sum (.sum trQ chQ) dlQ) ijQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') outT}
    {c4 : Comp O' I' (ijQ :: .sum (.sum (.sum trQ chQ) dlQ) ijQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') r4}
    {k4 : Comp O' I' (r4 :: ijQ :: .sum (.sum (.sum trQ chQ) dlQ) ijQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') outT}
    {c5 : Comp O' I' (crQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') r5}
    {k5 : Comp O' I' (r5 :: crQ :: .prod esT (.sum (.sum (.sum (.sum trQ chQ) dlQ) ijQ) crQ) :: Γ') outT}
    {M : ℕ}
    (hes : exprCostW opC es ≤ 10) (hq : exprCostW opC q ≤ 10)
    (h1 : compCostW opC sC qC c1 ≤ M) (hk1 : compCostW opC sC qC k1 ≤ 15)
    (h2 : compCostW opC sC qC c2 ≤ M) (hk2 : compCostW opC sC qC k2 ≤ 15)
    (h3 : compCostW opC sC qC c3 ≤ M) (hk3 : compCostW opC sC qC k3 ≤ 15)
    (h4 : compCostW opC sC qC c4 ≤ M) (hk4 : compCostW opC sC qC k4 ≤ 15)
    (h5 : compCostW opC sC qC c5 ≤ M) (hk5 : compCostW opC sC qC k5 ≤ 15) :
    compCostW opC sC qC
      (.bind (.ret (.pair es q))
        (.caseSum (.snd .v0)
          (.caseSum .v0
            (.caseSum .v0
              (.caseSum .v0 (.bind c1 k1) (.bind c2 k2))
              (.bind c3 k3))
            (.bind c4 k4))
          (.bind c5 k5))) ≤ M + 130 :=
  (compCostW_bind_le _ _ 26 (M + 100) (by rdsl_costW_le)
    (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 80) (by rdsl_costW_le)
      (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 60) (by rdsl_costW_le)
        (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 40) (by rdsl_costW_le)
          (le_trans (compCostW_caseSum_le _ _ _ 5 (M + 20) (by rdsl_costW_le)
            ((compCostW_bind_le _ _ M 15 h1 hk1).trans (by omega))
            ((compCostW_bind_le _ _ M 15 h2 hk2).trans (by omega))) (by omega))
          ((compCostW_bind_le _ _ M 15 h3 hk3).trans (by omega))) (by omega))
        ((compCostW_bind_le _ _ M 15 h4 hk4).trans (by omega))) (by omega))
      ((compCostW_bind_le _ _ M 15 h5 hk5).trans (by omega))) (by omega))).trans (by omega)

private theorem df_multi_step_arith
    (q qepC l : ℕ) (moHk mo : CryptoGames.SM.Construction.Mode)
    (htStarHk : moHk.tStar ≤ qepC + 3) (htLHk : moHk.tL.getD 0 ≤ qepC + 3)
    (htStar : mo.tStar ≤ qepC + 3) (htL : mo.tL.getD 0 ≤ qepC + 3) (hl : l ≤ qepC + 3) :
    let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
    let H := 1400 * L + 2 * bits moHk.tStar + 2 * bits moHk.tH + (B0 + 1) + 3000
    let Ho := 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000
    let Hs := 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000
    let Hr := 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000
    let w1 := 3 * H + 2 * Ho + Hs + Hr + 18500 * L +
      L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
      2 * (maxForwardJumps + 1) + 5 * bits qepC + bits (mo.tL.getD 0) +
      9 * bits mo.tStar + 72 * bits l + bits mo.tStar + 41000
    let w2 := 3 * H + 2 * Ho + Hr + 1150 * L + bits qepC + 2 * bits mo.tStar + 7200
    max w1 w2 + 30 + 200000 ≤ fig8AtomicStepBound q qepC := by
  intro L B0 H Ho Hs Hr w1 w2
  have hL : L = q + 1 := rfl; have hB0 : B0 = (q + 1) * (maxForwardJumps + 1) := rfl
  have hH_def : H = 1400 * L + 2 * bits moHk.tStar + 2 * bits moHk.tH + (B0 + 1) + 3000 := rfl
  have hHo_def : Ho = 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000 := rfl
  have hHs_def : Hs = 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000 := rfl
  have hHr_def : Hr = 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000 := rfl
  have hw1_def : w1 = 3 * H + 2 * Ho + Hs + Hr + 18500 * L +
      L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
      2 * (maxForwardJumps + 1) + 5 * bits qepC + bits (mo.tL.getD 0) +
      9 * bits mo.tStar + 72 * bits l + bits mo.tStar + 41000 := rfl
  have hw2_def : w2 = 3 * H + 2 * Ho + Hr + 1150 * L + bits qepC + 2 * bits mo.tStar + 7200 := rfl
  clear_value L B0 H Ho Hs Hr w1 w2
  have hw2 : w2 ≤ w1 := by rw [hw1_def, hw2_def]; omega
  rw [Nat.max_eq_left hw2]
  have hfig : fig8AtomicStepBound q qepC = 100000 * L + L * (3 * bits qepC + 60) + 120 * B0 + 200 * bits qepC + 25000000 := by
    unfold fig8AtomicStepBound; dsimp only; rw [← hB0, ← hL]
  rw [hfig]
  have htHHk7 : moHk.tH ≤ qepC + 7 := by have := mode_tH_le_add5 htLHk; omega
  have hbtStarHk := bits_le_bits_qep_add (show moHk.tStar ≤ qepC + 7 by omega)
  have hbtHHk := bits_le_bits_qep_add htHHk7
  have hbtStar := bits_le_bits_qep_add (show mo.tStar ≤ qepC + 7 by omega)
  have hbtL := bits_le_bits_qep_add (show mo.tL.getD 0 ≤ qepC + 7 by omega)
  have hbl := bits_le_bits_qep_add (show l ≤ qepC + 7 by omega)
  have hbq1 := bits_succ_le qepC; have hbB0 := bits_le_add_one B0
  have hmfj_le : maxForwardJumps + 1 ≤ B0 := by rw [hB0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
  have hmul : L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) ≤ L * (3 * bits qepC + 60) :=
    Nat.mul_le_mul_left L (by omega)
  rw [hw1_def, hH_def, hHo_def, hHs_def, hHr_def]
  clear hL hB0 hH_def hHo_def hHs_def hHr_def hw1_def hw2_def hw2 hfig
  generalize L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) = Llhs at hmul ⊢
  generalize L * (3 * bits qepC + 60) = Lbq at hmul ⊢
  generalize bits B0 = bB0 at hbB0 ⊢; generalize maxForwardJumps + 1 = mfj1 at hmfj_le ⊢
  generalize bits (qepC + 1) = bq1 at hbq1 ⊢; generalize bits moHk.tStar = bsHk at hbtStarHk ⊢
  generalize bits moHk.tH = bhHk at hbtHHk ⊢; generalize bits mo.tStar = bs at hbtStar ⊢
  generalize bits (mo.tL.getD 0) = btL at hbtL ⊢; generalize bits l = blv at hbl ⊢
  generalize bits qepC = bq at hbq1 hbtStarHk hbtHHk hbtStar hbtL hbl ⊢; omega

end DeliverCostHelpers

section EngineTightBounds

set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" => CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "mHsTy" => CryptoGames.SM.Construction.fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mEsTy" => CryptoGames.SM.Construction.fsMultiEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "ckaHdrCtT" => CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E

private theorem optNatLit_cost_le_priv {O' : Ops S_cka} {Γ'} (o : Option ℕ) :
    (CryptoGames.SM.Engine.optNatLit (O' := O') (Γ' := Γ') o).cost ≤ bits (o.getD 0) + 3 := by
  cases o <;> simp only [CryptoGames.SM.Engine.optNatLit, Option.getD, Expr.cost] <;> omega

private theorem leakDoomE_cost_le_priv {O' : Ops S_cka} {vpT : Ty S_cka}
    (L : ℕ) (π : CryptoGames.SM.Engine.Policy) {Γ'} (g g' : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) :
    (CryptoGames.SM.Engine.leakDoomE L π g g').cost ≤
      g.cost + g'.cost + L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) + 2 * bits π.tStar + 105 := by
  let Γ0 : List (Ty S_cka) := .prod (CryptoGames.SM.Engine.cGsTy vpT) (CryptoGames.SM.Engine.cGsTy vpT) :: Γ'
  have hopt := optNatLit_cost_le_priv (O' := O') (Γ' := .nat :: Γ0) π.tL
  have hmax14 : max 1 4 = 4 := rfl; have hmax33 : max 3 3 = 3 := rfl
  simp only [CryptoGames.SM.Engine.leakDoomE, CryptoGames.SM.orE, CryptoGames.SM.ltOptE,
    CryptoGames.SM.leN, CryptoGames.SM.pGet, CryptoGames.SM.Engine.cGsLeaks,
    CryptoGames.SM.Engine.cGsEpoch, Expr.cost, v0_cost, v1_cost, hmax14, hmax33, Nat.reduceAdd]
  have hmul1 := Nat.mul_le_mul_left L (show (CryptoGames.SM.Engine.optNatLit (O' := O') (Γ' := .nat :: Γ0) π.tL).cost +
    1 + 1 + 7 + 1 + (1 + bits π.tStar + 1) + 1 + 1 ≤ bits (π.tL.getD 0) + bits π.tStar + 20 by omega)
  have hmul2 := Nat.mul_le_mul_left L (show 1 + bits π.tStar + 1 + 1 + 1 ≤ bits π.tStar + 10 by omega)
  have hmul3 : L * (bits (π.tL.getD 0) + bits π.tStar + 20) + L * (bits π.tStar + 10) ≤
      L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) := by
    rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left L (by omega)
  omega

private theorem corrDoomE_cost_le_priv {O' : Ops S_cka} {vpT : Ty S_cka}
    (π : CryptoGames.SM.Engine.Policy) {Γ'} (g : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (CryptoGames.SM.Engine.corrDoomE π g p).cost ≤ g.cost + p.cost + (bits (π.tL.getD 0) + 3) + 2 * bits π.tStar + 105 := by
  have hopt := optNatLit_cost_le_priv (O' := O') (Γ' := .prod (CryptoGames.SM.Engine.cGsTy vpT) .bool :: Γ') π.tL
  cases hAuth : π.auth <;>
  · simp only [CryptoGames.SM.Engine.corrDoomE, hAuth, ↓reduceIte, Bool.false_eq_true, CryptoGames.SM.boolEq,
      CryptoGames.SM.ltOptE, CryptoGames.SM.leN, CryptoGames.SM.maxN, pGet_cost, cGsEpoch_cost,
      Expr.cost, v0_cost, v1_cost, Nat.reduceAdd]; omega

private theorem cSafeChE_cost_le_priv {O' : Ops S_cka} {vpT : Ty S_cka} {Γ'}
    (s : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (CryptoGames.SM.Engine.cSafeChE 3 s p).cost ≤ s.cost + p.cost + 80 := by
  have hb3 : bits 3 = 2 := rfl
  simp only [CryptoGames.SM.Engine.cSafeChE, CryptoGames.SM.healedByE, CryptoGames.SM.leN, CryptoGames.SM.pGet,
    CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsEpoch, Expr.cost, Expr.v0, Expr.v1, hb3, Nat.reduceAdd]; omega

private theorem modeCfgEC_challOKE_cost_le_priv {O' : Ops S_cka} (mo : CryptoGames.SM.Construction.Mode)
    {Γ'} (e : Expr O' Γ' .nat) : ((CryptoGames.SM.Engine.modeCfgEC O' mo).challOKE e).cost ≤ e.cost + bits mo.tStar + 6 := by
  cases h : mo.auth <;> simp only [CryptoGames.SM.Engine.modeCfgEC, h, ↓reduceIte, Bool.false_eq_true, Expr.cost] <;> omega

private theorem modeCfgEC_challMsgE_cost_le_priv {O' : Ops S_cka} (mo : CryptoGames.SM.Construction.Mode)
    {Γ'} (ep : Expr O' Γ' .nat) (b : Expr O' Γ' .bool) (m0 m1 : Expr O' Γ' (.base .msg)) :
    ((CryptoGames.SM.Engine.modeCfgEC O' mo).challMsgE ep b m0 m1).cost ≤ ep.cost + b.cost + m0.cost + m1.cost + 2 * bits mo.tStar + 20 := by
  cases h : mo.auth <;> simp only [CryptoGames.SM.Engine.modeCfgEC, h, ↓reduceIte, Bool.false_eq_true, Expr.cost] <;> omega

private theorem transmitEC_cost_le_priv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L qep : ℕ)
    (π : CryptoGames.SM.Engine.Policy) (hhk : HooksCostBounded hk H) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) :
    (CryptoGames.SM.Engine.transmitEC hk L 3 qep π es arg).cost ≤
      es.cost + arg.cost + 2 * H + 70 * L + L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) +
        2 * bits π.tStar + 5 * bits qep + 3500 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let Γ0 : List (Ty S_cka) := .prod (CryptoGames.SM.Engine.esTy vpT hsT) (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))) :: Γ'
  let Γ1 : List (Ty S_cka) := CryptoGames.SM.Engine.cGsTy vpT :: Γ0
  let Γ2 : List (Ty S_cka) := .prod vpT ckaHdrCtT :: .prod (.opt (.prod vpT ckaHdrCtT)) hsT :: Γ1
  have hep := DFProgBucketBounds.cEpMgmtE_any_cost_le (O' := OO_cka) (vpT := vpT) 3 qep (by omega) (Γ' := Γ0) (CryptoGames.SM.Engine.esG (.fst .v0)) (.fst (.snd .v0)) (CryptoGames.SM.isSomeE (.snd (.snd (.snd .v0))))
  have hld := leakDoomE_cost_le_priv (O' := OO_cka) (vpT := vpT) L π (Γ' := Γ1) (CryptoGames.SM.Engine.esG (.fst .v1)) .v0
  have hvs := DFProgBucketBounds.vSendC_any_cost_le hk H hhk (Γ' := Γ1) (CryptoGames.SM.Engine.esH (.fst .v1)) .v0 (.fst (.snd .v1)) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt .v0) (.fst (.snd .v1))) (.fst (.snd (.snd .v1))) .none (.snd (.snd (.snd .v1)))
  have hrec := DFProgBucketBounds.cRecordE_any_cost_le (O' := OO_cka) (vpT := vpT) L 3 (by omega) (Γ' := Γ2) .v2 (.fst (.snd .v3)) (.fst .v0)
    (.pair (.pair (.fst (.snd .v3)) (.pair (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v2) (.fst (.snd .v3)))
        (.add (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsIdx .v2) (.fst (.snd .v3))) (.nat 1))))
      (.pair (.fst (.snd (.snd .v3))) (.snd .v0))) (.bool false)
  simp only [esG_cost, esH_cost, pGet_cost, cGsSt_cost, cGsEpoch_cost, CryptoGames.SM.Engine.cGsIdx, isSomeE_cost,
    v0_cost, v1_cost, v2_cost, v3_cost, Expr.cost, bits_one, Nat.reduceAdd] at hep hld hvs hrec
  simp only [CryptoGames.SM.Engine.transmitEC, CryptoGames.SM.orE, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsIdx,
    CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esSetAbort, esG_cost, esH_cost, esAbort_cost, Comp.cost, Expr.cost,
    v0_cost, v1_cost, v2_cost, v3_cost, Nat.reduceAdd]; omega

private theorem challEC_cost_le_priv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L qep : ℕ)
    (mo : CryptoGames.SM.Construction.Mode) (π : CryptoGames.SM.Engine.Policy) (hhk : HooksCostBounded hk H) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))) :
    (CryptoGames.SM.Engine.challEC hk L 3 qep (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) π es arg).cost ≤
      es.cost + arg.cost + 2 * H + 70 * L + L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) +
        2 * bits π.tStar + 7 * bits mo.tStar + 5 * bits qep + 4200 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let Γ0 : List (Ty S_cka) := .prod (CryptoGames.SM.Engine.esTy vpT hsT) (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))) :: Γ'
  let Γ1 : List (Ty S_cka) := CryptoGames.SM.Engine.cGsTy vpT :: Γ0
  let Γ2 : List (Ty S_cka) := .prod vpT ckaHdrCtT :: .prod (.opt (.prod vpT ckaHdrCtT)) hsT :: Γ1
  have hep := DFProgBucketBounds.cEpMgmtE_any_cost_le (O' := OO_cka) (vpT := vpT) 3 qep (by omega) (Γ' := Γ0) (CryptoGames.SM.Engine.esG (.fst .v0)) (.fst (.snd .v0)) (CryptoGames.SM.isSomeE (.snd (.snd (.snd (.snd .v0)))))
  have hsc := cSafeChE_cost_le_priv (O' := OO_cka) (vpT := vpT) (Γ' := Γ1) .v0 (.fst (.snd .v1))
  have hok := modeCfgEC_challOKE_cost_le_priv (O' := OO_cka) mo (Γ' := Γ1) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v0) (.fst (.snd .v1)))
  have hld := leakDoomE_cost_le_priv (O' := OO_cka) (vpT := vpT) L π (Γ' := Γ1) (CryptoGames.SM.Engine.esG (.fst .v1)) .v0
  have hcm1 := modeCfgEC_challMsgE_cost_le_priv (O' := OO_cka) mo (Γ' := Γ1) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v0) (.fst (.snd .v1))) (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG (.fst .v1))) (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
  have hvs := DFProgBucketBounds.vSendC_any_cost_le hk H hhk (Γ' := Γ1) (CryptoGames.SM.Engine.esH (.fst .v1)) .v0 (.fst (.snd .v1)) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt .v0) (.fst (.snd .v1)))
    ((CryptoGames.SM.Engine.modeCfgEC OO_cka mo).challMsgE (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v0) (.fst (.snd .v1))) (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG (.fst .v1))) (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))))
    (.some (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))))) (.snd (.snd (.snd (.snd .v1))))
  have hcm2 := modeCfgEC_challMsgE_cost_le_priv (O' := OO_cka) mo (Γ' := Γ2) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v2) (.fst (.snd .v3))) (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG (.fst .v3))) (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))
  have hrec := DFProgBucketBounds.cRecordE_any_cost_le (O' := OO_cka) (vpT := vpT) L 3 (by omega) (Γ' := Γ2) .v2 (.fst (.snd .v3)) (.fst .v0)
    (.pair (.pair (.fst (.snd .v3)) (.pair (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v2) (.fst (.snd .v3)))
        (.add (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsIdx .v2) (.fst (.snd .v3))) (.nat 1))))
      (.pair ((CryptoGames.SM.Engine.modeCfgEC OO_cka mo).challMsgE (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v2) (.fst (.snd .v3))) (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG (.fst .v3))) (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))) (.snd .v0))) (.bool true)
  simp only [CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsIdx, esG_cost, esH_cost, pGet_cost, cGsSt_cost, cGsEpoch_cost, isSomeE_cost,
    v0_cost, v1_cost, v2_cost, v3_cost, Expr.cost, bits_one, Nat.reduceAdd] at hep hsc hok hld hcm1 hvs hcm2 hrec
  simp only [CryptoGames.SM.Engine.challEC, CryptoGames.SM.orE, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsIdx,
    CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esSetAbort, esG_cost, esH_cost, esAbort_cost, Comp.cost, Expr.cost,
    v0_cost, v1_cost, v2_cost, v3_cost, Nat.reduceAdd]; omega

private theorem corrEC_cost_le_priv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L : ℕ)
    (π : CryptoGames.SM.Engine.Policy) (hhk : HooksCostBounded hk H) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (p : Expr OO_cka Γ' .bool) :
    (CryptoGames.SM.Engine.corrEC hk L π es p).cost ≤
      es.cost + p.cost + H + 18500 * L + L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) +
        bits (π.tL.getD 0) + 4 * bits π.tStar + 16000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let psT := CryptoGames.CKA.ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
  let Γ0 : List (Ty S_cka) := .prod (CryptoGames.SM.Engine.esTy vpT hsT) .bool :: Γ'
  let Γ1 : List (Ty S_cka) := psT :: .prod (.opt psT) hsT :: Γ0
  have hca := DFProgBucketBounds.cCorrAllowedE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' := Γ0) (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0)
  have hac0 := DFProgBucketBounds.cAfterCorrE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' := Γ0) (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0)
  have hld := leakDoomE_cost_le_priv (O' := OO_cka) (vpT := vpT) L π (Γ' := Γ0) (CryptoGames.SM.Engine.esG (.fst .v0)) (CryptoGames.SM.Engine.cAfterCorrE L (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0))
  have hcd := corrDoomE_cost_le_priv (O' := OO_cka) (vpT := vpT) π (Γ' := Γ0) (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0)
  have hrv := hhk.reveal_le (Γ' := Γ0) (CryptoGames.SM.Engine.esH (.fst .v0)) (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt (CryptoGames.SM.Engine.esG (.fst .v0))) (.snd .v0))
  have hac1 := DFProgBucketBounds.cAfterCorrE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' := Γ1) (CryptoGames.SM.Engine.esG (.fst .v2)) (.snd .v2)
  simp only [esG_cost, esH_cost, pGet_cost, cGsSt_cost, v0_cost, v2_cost, Expr.cost, Nat.reduceAdd] at hca hac0 hld hcd hrv hac1
  simp only [CryptoGames.SM.Engine.corrEC, CryptoGames.SM.orE, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.Engine.esSetAbort, esG_cost, esH_cost, esAbort_cost, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, Nat.reduceAdd]; omega

private theorem transmitEC_excessUB_le_priv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L qep : ℕ)
    (π : CryptoGames.SM.Engine.Policy) (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) :
    compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.transmitEC hk L 3 qep π es arg) ≤
      30 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) + Ho + Hs + 1000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let trQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  have hvs_tr := vSendC_excessUB_le hk Ho Hs Hr hhk (Γ' := CryptoGames.SM.Engine.cGsTy vpT :: .prod (CryptoGames.SM.Engine.esTy vpT hsT) trQ :: Γ')
    (CryptoGames.SM.Engine.esH (.fst .v1)) .v0 (.fst (.snd .v1)) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt .v0) (.fst (.snd .v1))) (.fst (.snd (.snd .v1))) .none (.snd (.snd (.snd .v1)))
  simp only [CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.pGet, rdsl_excess, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hvs_tr
  rdsl_excess_le [CryptoGames.SM.Engine.transmitEC, CryptoGames.SM.Engine.cEpMgmtE, CryptoGames.SM.Engine.cSafeChE,
    CryptoGames.SM.Engine.cLeakE, CryptoGames.SM.Engine.cCompInsertE, CryptoGames.SM.Engine.cCompSetE,
    CryptoGames.SM.Engine.cRecordE, CryptoGames.SM.Engine.leakDoomE, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esSetAbort,
    CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsWin,
    CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx, CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsTrans,
    CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp, CryptoGames.SM.Engine.cGsMaxAcc, CryptoGames.SM.Engine.cGsLeaks,
    CryptoGames.SM.Engine.cGsCorrs, CryptoGames.SM.Engine.cRecPos, optNatLit_excessUB, CryptoGames.SM.sendsInE,
    CryptoGames.SM.healedByE, CryptoGames.SM.pGet, CryptoGames.SM.pSet, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
    CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.maxOptE, CryptoGames.SM.ltOptE, CryptoGames.SM.posSender,
    CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx]

private theorem challEC_excessUB_le_priv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L qep : ℕ)
    (mo : CryptoGames.SM.Construction.Mode) (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))) :
    compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.challEC hk L 3 qep (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es arg) ≤
      30 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) arg) + Ho + Hs + 2000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let chQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  have hvs_ch := vSendC_excessUB_le hk Ho Hs Hr hhk (Γ' := CryptoGames.SM.Engine.cGsTy vpT :: .prod (CryptoGames.SM.Engine.esTy vpT hsT) chQ :: Γ')
    (CryptoGames.SM.Engine.esH (.fst .v1)) .v0 (.fst (.snd .v1)) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt .v0) (.fst (.snd .v1)))
    ((CryptoGames.SM.Engine.modeCfgEC OO_cka mo).challMsgE (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v0) (.fst (.snd .v1))) (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG (.fst .v1))) (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))))
    (.some (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))))) (.snd (.snd (.snd (.snd .v1))))
  have hok_ch := modeCfgEC_challOKE_excessUB (O' := OO_cka) (ckaOpC B0) mo (Γ' := CryptoGames.SM.Engine.cGsTy vpT :: .prod (CryptoGames.SM.Engine.esTy vpT hsT) chQ :: Γ') (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v0) (.fst (.snd .v1)))
  simp only [modeCfgEC_challMsgE_excessUB, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.cGsSt,
    CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsB, CryptoGames.SM.pGet, rdsl_excess, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hvs_ch hok_ch
  rdsl_excess_le [CryptoGames.SM.Engine.challEC, CryptoGames.SM.Engine.cEpMgmtE, CryptoGames.SM.Engine.cSafeChE,
    CryptoGames.SM.Engine.cLeakE, CryptoGames.SM.Engine.cCompInsertE, CryptoGames.SM.Engine.cCompSetE,
    CryptoGames.SM.Engine.cRecordE, CryptoGames.SM.Engine.leakDoomE, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esSetAbort,
    CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.cGsWin,
    CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx, CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsTrans,
    CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp, CryptoGames.SM.Engine.cGsMaxAcc, CryptoGames.SM.Engine.cGsLeaks,
    CryptoGames.SM.Engine.cGsCorrs, CryptoGames.SM.Engine.cRecPos, modeCfgEC_challMsgE_excessUB, optNatLit_excessUB,
    CryptoGames.SM.sendsInE, CryptoGames.SM.healedByE, CryptoGames.SM.pGet, CryptoGames.SM.pSet, CryptoGames.SM.orE,
    CryptoGames.SM.isSomeE, CryptoGames.SM.leN, CryptoGames.SM.maxN, CryptoGames.SM.maxOptE, CryptoGames.SM.ltOptE,
    CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx]

private theorem cCorrAllowedE_excessUB_priv {O' : Ops S_cka} (opEx : O'.Op → ℕ) {vpT : Ty S_cka}
    (L : ℕ) {Γ'} (gs : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    exprExcessUB opEx (CryptoGames.SM.Engine.cCorrAllowedE L gs p) ≤
      exprExcessUB opEx gs + exprExcessUB opEx p := by
  rdsl_excess_le [CryptoGames.SM.Engine.cCorrAllowedE, CryptoGames.SM.Engine.cCompContainsE,
    CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsComp,
    CryptoGames.SM.Engine.cRecPos, CryptoGames.SM.pGet, CryptoGames.SM.otherE, CryptoGames.SM.boolEq,
    CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx]

private theorem cAfterCorrE_excessUB_priv {O' : Ops S_cka} (opEx : O'.Op → ℕ) {vpT : Ty S_cka}
    (L : ℕ) {Γ'} (gs : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    exprExcessUB opEx (CryptoGames.SM.Engine.cAfterCorrE L gs p) ≤
      exprExcessUB opEx gs + exprExcessUB opEx p := by
  rdsl_excess_le [CryptoGames.SM.Engine.cAfterCorrE, CryptoGames.SM.Engine.cLeakE,
    CryptoGames.SM.Engine.cCompInsertE, CryptoGames.SM.Engine.cCompSetE,
    CryptoGames.SM.Engine.cGsMk, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cGsB,
    CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx,
    CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsChall,
    CryptoGames.SM.Engine.cGsComp, CryptoGames.SM.Engine.cGsMaxAcc, CryptoGames.SM.Engine.cGsLeaks,
    CryptoGames.SM.Engine.cGsCorrs, CryptoGames.SM.Engine.cRecPos, CryptoGames.SM.pGet,
    CryptoGames.SM.pSet, CryptoGames.SM.otherE, CryptoGames.SM.leN, CryptoGames.SM.maxN,
    CryptoGames.SM.maxOptE, CryptoGames.SM.boolEq, CryptoGames.SM.posSender,
    CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx]

private theorem leakDoomE_excessUB_priv {O' : Ops S_cka} (opEx : O'.Op → ℕ) {vpT : Ty S_cka}
    (L : ℕ) (π : CryptoGames.SM.Engine.Policy) {Γ'} (s0 s1 : Expr O' Γ' (CryptoGames.SM.Engine.cGsTy vpT)) :
    exprExcessUB opEx (CryptoGames.SM.Engine.leakDoomE L π s0 s1) ≤
      exprExcessUB opEx s0 + exprExcessUB opEx s1 := by
  rdsl_excess_le [CryptoGames.SM.Engine.leakDoomE, CryptoGames.SM.Engine.cGsEpoch,
    CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs,
    CryptoGames.SM.Engine.cGsComp, CryptoGames.SM.Engine.cGsTrans, CryptoGames.SM.Engine.cGsChall,
    CryptoGames.SM.Engine.cGsMaxAcc, CryptoGames.SM.pGet, CryptoGames.SM.orE, CryptoGames.SM.ltOptE,
    CryptoGames.SM.maxOptE, CryptoGames.SM.leN, CryptoGames.SM.maxN, optNatLit_excessUB]

private theorem corrEC_excessUB_le_priv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L : ℕ)
    (π : CryptoGames.SM.Engine.Policy) (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (p : Expr OO_cka Γ' .bool) :
    compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.corrEC hk L π es p) ≤
      30 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) p) + Ho + 1000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let psT := CryptoGames.CKA.ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
  let Γ_cr0 : List (Ty S_cka) := .prod (CryptoGames.SM.Engine.esTy vpT hsT) .bool :: Γ'
  have hcd_cr := corrDoomE_excessUB (O' := OO_cka) (ckaOpC B0) π (Γ' := Γ_cr0) (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0)
  have hrv_cr := hhk.reveal_le (Γ' := Γ_cr0) (CryptoGames.SM.Engine.esH (.fst .v0)) (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0) (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsSt (CryptoGames.SM.Engine.esG (.fst .v0))) (.snd .v0))
  have hca_cr := cCorrAllowedE_excessUB_priv (O' := OO_cka) (ckaOpC B0) (vpT := vpT) L (Γ' := Γ_cr0) (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0)
  have hac0 := cAfterCorrE_excessUB_priv (O' := OO_cka) (ckaOpC B0) (vpT := vpT) L (Γ' := Γ_cr0) (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0)
  have hld_cr := leakDoomE_excessUB_priv (O' := OO_cka) (ckaOpC B0) (vpT := vpT) L π (Γ' := Γ_cr0)
    (CryptoGames.SM.Engine.esG (.fst .v0)) (CryptoGames.SM.Engine.cAfterCorrE L (CryptoGames.SM.Engine.esG (.fst .v0)) (.snd .v0))
  have hac_cr := cAfterCorrE_excessUB_priv (O' := OO_cka) (ckaOpC B0) (vpT := vpT) L
    (Γ' := psT :: .prod (.opt psT) hsT :: Γ_cr0)
    (CryptoGames.SM.Engine.esG (.fst .v2)) (.snd .v2)
  simp only [CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.pGet, rdsl_excess, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hcd_cr hrv_cr hca_cr hac0 hld_cr hac_cr
  rdsl_excess_le [CryptoGames.SM.Engine.corrEC, CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esG,
    CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esSetAbort,
    CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.pGet, CryptoGames.SM.orE]

private theorem implEC_tight_compCostW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H Ho Hs Hr L qep maxSkip : ℕ)
    (mo : CryptoGames.SM.Construction.Mode) (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (q : Expr OO_cka Γ' (CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (hes : exprCostW (ckaOpC B0) es ≤ 10) (hq : exprCostW (ckaOpC B0) q ≤ 10) :
    compCostW (ckaOpC B0) sC qC (CryptoGames.SM.Engine.implEC hk L 3 qep maxSkip (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es q) ≤
      3 * H + 2 * Ho + Hs + Hr + 18500 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
        2 * (maxSkip + 1) + 5 * bits qep + bits (mo.tL.getD 0) + 9 * bits mo.tStar + 39000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := CryptoGames.SM.Engine.esTy vpT hsT; let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  let trQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let chQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let dlQ : Ty S_cka := .prod .bool ckaHdrCtT
  let Γ_base : List (Ty S_cka) := .prod esT smqT :: Γ'; let Γ_cr : List (Ty S_cka) := .bool :: Γ_base
  let Γ_s1 : List (Ty S_cka) := .sum (.sum (.sum trQ chQ) dlQ) dlQ :: Γ_base; let Γ_ij : List (Ty S_cka) := dlQ :: Γ_s1
  let Γ_s2 : List (Ty S_cka) := .sum (.sum trQ chQ) dlQ :: Γ_s1; let Γ_dl : List (Ty S_cka) := dlQ :: Γ_s2
  let Γ_s3 : List (Ty S_cka) := .sum trQ chQ :: Γ_s2; let Γ_tr : List (Ty S_cka) := trQ :: Γ_s3; let Γ_ch : List (Ty S_cka) := chQ :: Γ_s3
  let cfg := CryptoGames.SM.Engine.modeCfgEC OO_cka mo
  let M := 3 * H + 2 * Ho + Hs + Hr + 18500 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
    2 * (maxSkip + 1) + 5 * bits qep + bits (mo.tL.getD 0) + 9 * bits mo.tStar + 38000
  have hpolL : mo.policy.tL = mo.tL := rfl; have hpolS : mo.policy.tStar = mo.tStar := rfl
  have htrC := transmitEC_cost_le_priv hk H L qep mo.policy hhkC (Γ' := Γ_tr) (.fst .v4) .v0
  have htrE := transmitEC_excessUB_le_priv hk Ho Hs Hr L qep mo.policy hhkE (Γ' := Γ_tr) (.fst .v4) .v0
  have hchC := challEC_cost_le_priv hk H L qep mo mo.policy hhkC (Γ' := Γ_ch) (.fst .v4) .v0
  have hchE := challEC_excessUB_le_priv hk Ho Hs Hr L qep mo hhkE (Γ' := Γ_ch) (.fst .v4) .v0
  have hdlC := DFProgBucketBounds.deliverEC_any_cost_le hk H L maxSkip cfg hhkC (Γ' := Γ_dl) (.fst .v3) .v0
  have hdlE := DFProgBucketBounds.deliverEC_any_excessUB_le hk Ho Hs Hr L maxSkip cfg hhkE (Γ' := Γ_dl) (.fst .v3) .v0
  have hijC := DFProgBucketBounds.injectEC_anyCfg_cost_le hk H L 3 qep (bits mo.tStar + 6) (by omega) cfg
    (fun e => (modeCfgEC_injectFullE_cost_le (O' := OO_cka) mo e).trans (by omega)) hhkC (Γ' := Γ_ij) (.fst .v2) .v0
  have hijE := DFProgBucketBounds.injectEC_anyCfg_excessUB_le hk Ho Hs Hr L 3 qep cfg
    (fun e => by have := modeCfgEC_injectFullE_excessUB (O' := OO_cka) (ckaOpC B0) mo e; dsimp only [cfg]; omega) hhkE (Γ' := Γ_ij) (.fst .v2) .v0
  have hcrC := corrEC_cost_le_priv hk H L mo.policy hhkC (Γ' := Γ_cr) (.fst .v1) .v0
  have hcrE := corrEC_excessUB_le_priv hk Ho Hs Hr L mo.policy hhkE (Γ' := Γ_cr) (.fst .v1) .v0
  simp only [hpolL, hpolS, v0_cost, v1_cost, v2_cost, v3_cost, Expr.v4, Expr.cost, Nat.reduceAdd] at htrC hchC hdlC hijC hcrC
  simp only [rdsl_excess, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at htrE hchE hdlE hijE hcrE
  dsimp only [CryptoGames.SM.Engine.implEC]
  refine (implEC_skeleton_compCostW_le (M := M) hes hq
    (compCostW_le_of_parts htrC htrE (by dsimp only [M]; omega)) (by rdsl_costW_le)
    (compCostW_le_of_parts hchC hchE (by dsimp only [M]; omega)) (by rdsl_costW_le)
    (compCostW_le_of_parts hdlC hdlE (by dsimp only [M]; omega)) (by rdsl_costW_le)
    (compCostW_le_of_parts hijC hijE (by dsimp only [M]; omega)) (by rdsl_costW_le)
    (compCostW_le_of_parts hcrC hcrE (by dsimp only [M]; omega)) (by rdsl_costW_le)).trans (by dsimp only [M]; omega)

private theorem implECShiftedPaperGen_tight_compCostW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (H Ho Hs Hr L l Δ qep maxSkip tStar : ℕ) (mo : CryptoGames.SM.Construction.Mode)
    (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2))
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 sC qC hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (q : Expr OO_cka Γ' (CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (hes : exprCostW (ckaOpC B0) es ≤ 10) (hq : exprCostW (ckaOpC B0) q ≤ 10) :
    compCostW (ckaOpC B0) sC qC (CryptoGames.SM.Engine.implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es q) ≤
      3 * H + 2 * Ho + Hs + Hr + 18500 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
        2 * (maxSkip + 1) + 5 * bits qep + bits (mo.tL.getD 0) + 9 * bits mo.tStar + 72 * bits l + bits tStar + 41000 := by
  let vpT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := CryptoGames.SM.Engine.esTy vpT hsT; let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  let trQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let chQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let dlQ : Ty S_cka := .prod .bool ckaHdrCtT
  let Γ_base : List (Ty S_cka) := .prod esT smqT :: Γ'; let Γ_cr : List (Ty S_cka) := .bool :: Γ_base
  let Γ_s1 : List (Ty S_cka) := .sum (.sum (.sum trQ chQ) dlQ) dlQ :: Γ_base; let Γ_ij : List (Ty S_cka) := dlQ :: Γ_s1
  let Γ_s2 : List (Ty S_cka) := .sum (.sum trQ chQ) dlQ :: Γ_s1; let Γ_dl : List (Ty S_cka) := dlQ :: Γ_s2
  let Γ_s3 : List (Ty S_cka) := .sum trQ chQ :: Γ_s2; let Γ_tr : List (Ty S_cka) := trQ :: Γ_s3; let Γ_ch : List (Ty S_cka) := chQ :: Γ_s3
  let cfg := CryptoGames.SM.Engine.modeCfgEC OO_cka mo
  let M := 3 * H + 2 * Ho + Hs + Hr + 18500 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
    2 * (maxSkip + 1) + 5 * bits qep + bits (mo.tL.getD 0) + 9 * bits mo.tStar + 72 * bits l + bits tStar + 40000
  have hpolL : mo.policy.tL = mo.tL := rfl; have hpolS : mo.policy.tStar = mo.tStar := rfl
  have htrC3 := transmitEC_cost_le_priv hk H L qep mo.policy hhkC (Γ' := Γ_tr) (.fst .v4) .v0
  have htrE3 := transmitEC_excessUB_le_priv hk Ho Hs Hr L qep mo.policy hhkE (Γ' := Γ_tr) (.fst .v4) .v0
  have hchC3 := challEC_cost_le_priv hk H L qep mo mo.policy hhkC (Γ' := Γ_ch) (.fst .v4) .v0
  have hchE3 := challEC_excessUB_le_priv hk Ho Hs Hr L qep mo hhkE (Γ' := Γ_ch) (.fst .v4) .v0
  have hdlC := DFProgBucketBounds.deliverEC_any_cost_le hk H L maxSkip cfg hhkC (Γ' := Γ_dl) (.fst .v3) .v0
  have hdlE := DFProgBucketBounds.deliverEC_any_excessUB_le hk Ho Hs Hr L maxSkip cfg hhkE (Γ' := Γ_dl) (.fst .v3) .v0
  have hijC3 := DFProgBucketBounds.injectEC_anyCfg_cost_le hk H L 3 qep (bits mo.tStar + 6) (by omega) cfg
    (fun e => (modeCfgEC_injectFullE_cost_le (O' := OO_cka) mo e).trans (by omega)) hhkC (Γ' := Γ_ij) (.fst .v2) .v0
  have hijE3 := DFProgBucketBounds.injectEC_anyCfg_excessUB_le hk Ho Hs Hr L 3 qep cfg
    (fun e => by have := modeCfgEC_injectFullE_excessUB (O' := OO_cka) (ckaOpC B0) mo e; dsimp only [cfg]; omega) hhkE (Γ' := Γ_ij) (.fst .v2) .v0
  have hcrC3 := corrEC_cost_le_priv hk H L mo.policy hhkC (Γ' := Γ_cr) (.fst .v1) .v0
  have hcrE3 := corrEC_excessUB_le_priv hk Ho Hs Hr L mo.policy hhkE (Γ' := Γ_cr) (.fst .v1) .v0
  have hcrC0 := CryptoGames.SM.Engine.corrECShiftedPaper_cost_le hk L l mo.policy (Γ' := Γ_cr) (.fst .v1) .v0
  have hcrC1 := corrECShifted_cost_le_corrEC hk L l mo.policy (Γ' := Γ_cr) (.fst .v1) .v0
  simp only [hpolL, hpolS, v0_cost, v1_cost, v2_cost, v3_cost, Expr.v4, Expr.cost, Nat.reduceAdd] at htrC3 hchC3 hdlC hijC3 hcrC3
  simp only [rdsl_excess, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at htrE3 hchE3 hdlE hijE3 hcrE3
  have htrE : compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.transmitEC hk L Δ qep mo.policy (Γ' := Γ_tr) (.fst .v4) .v0) =
    compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.transmitEC hk L 3 qep mo.policy (Γ' := Γ_tr) (.fst .v4) .v0) := rfl
  have hchE : compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.challEC hk L Δ qep cfg mo.policy (Γ' := Γ_ch) (.fst .v4) .v0) =
    compExcessUB (ckaOpC B0) sC qC (CryptoGames.SM.Engine.challEC hk L 3 qep cfg mo.policy (Γ' := Γ_ch) (.fst .v4) .v0) := rfl
  have hcrE := corrECShiftedPaper_excessUB_eq (B0 := B0) (sC := sC) (qC := qC) hk L l mo.policy (Γ' := Γ_cr) (.fst .v1) .v0
  have hijE := injectECGen_excessUB_eq (B0 := B0) (sC := sC) (qC := qC) b1 hk L Δ qep tStar cfg (Γ' := Γ_ij) (.fst .v2) .v0
  have ⟨htrC, hchC, hijC⟩ :
      (CryptoGames.SM.Engine.transmitEC hk L Δ qep mo.policy (Γ' := Γ_tr) (.fst .v4) .v0).cost ≤
        (CryptoGames.SM.Engine.transmitEC hk L 3 qep mo.policy (Γ' := Γ_tr) (.fst .v4) .v0).cost ∧
      (CryptoGames.SM.Engine.challEC hk L Δ qep cfg mo.policy (Γ' := Γ_ch) (.fst .v4) .v0).cost ≤
        (CryptoGames.SM.Engine.challEC hk L 3 qep cfg mo.policy (Γ' := Γ_ch) (.fst .v4) .v0).cost ∧
      (CryptoGames.SM.Engine.injectECGen b1 hk L Δ qep tStar cfg (Γ' := Γ_ij) (.fst .v2) .v0).cost ≤
        (CryptoGames.SM.Engine.injectEC hk L 3 qep cfg (Γ' := Γ_ij) (.fst .v2) .v0).cost + (bits tStar + 81) := by
    rcases hbΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, le_rfl, Nat.le_add_right _ _⟩
    · exact ⟨le_of_eq (transmitEC_cost_2_eq_3 hk L qep mo.policy (.fst .v4) .v0),
        le_of_eq (challEC_cost_2_eq_3 hk L qep cfg mo.policy (.fst .v4) .v0),
        CryptoGames.SM.Engine.injectECB1_cost_le_injectEC hk L qep tStar cfg (.fst .v2) .v0⟩
  dsimp only [CryptoGames.SM.Engine.implECShiftedPaperGen]
  refine (implEC_skeleton_compCostW_le (M := M) hes hq
    (compCostW_le_of_parts (htrC.trans htrC3) ((le_of_eq htrE).trans htrE3) (by dsimp only [M]; omega)) (by rdsl_costW_le)
    (compCostW_le_of_parts (hchC.trans hchC3) ((le_of_eq hchE).trans hchE3) (by dsimp only [M]; omega)) (by rdsl_costW_le)
    (compCostW_le_of_parts hdlC hdlE (by dsimp only [M]; omega)) (by rdsl_costW_le)
    (compCostW_le_of_parts (hijC.trans (Nat.add_le_add_right hijC3 (bits tStar + 81))) ((le_of_eq hijE).trans hijE3) (by dsimp only [M]; omega)) (by rdsl_costW_le)
    (compCostW_le_of_parts ((hcrC0.trans hcrC1).trans (Nat.add_le_add_right (Nat.add_le_add_right hcrC3 (72 * bits l)) 1300)) ((le_of_eq hcrE).trans hcrE3) (by dsimp only [M]; omega)) (by rdsl_costW_le)).trans (by dsimp only [M]; omega)

private theorem deliverForgeECGen_tight_compCostW_le_pure {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (H Ho Hs Hr L Δ qep tStar : ℕ) (mo : CryptoGames.SM.Construction.Mode)
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2)) {Γ'}
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)))
    (hesC : es.cost ≤ 10) (hargC : arg.cost ≤ 10)
    (hesE : exprExcessUB (ckaOpC B0) es = 0) (hargE : exprExcessUB (ckaOpC B0) arg = 0) :
    compCostW (ckaOpC B0) sC qC (CryptoGames.SM.Engine.deliverForgeECGen b1 hk L Δ qep tStar (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) es arg) ≤
      3 * H + 2 * Ho + Hr + 1150 * L + bits qep + bits mo.tStar + bits tStar + 7200 :=
  compCostW_le_of_parts (deliverForgeECGen_cost_le b1 hk H L Δ qep tStar mo hhkC hbΔ es arg)
    (deliverForgeECGen_excessUB_le b1 hk Ho Hs Hr L Δ qep tStar mo hhkE es arg) (by omega)

theorem implECDF_multi_compCostW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cka (unifSpec + TSpec)}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' (.base .γ) (.base .sig)
      (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) mHsTy)
    (q qepC : ℕ) (mo : CryptoGames.SM.Construction.Mode)
    (htStar : mo.tStar ≤ qepC + 3) (htL : mo.tL.getD 0 ≤ qepC + 3)
    {qC : I'.Tag → ℕ}
    (hhkC : HooksCostBounded hk
      (1400 * (q + 1) + 2 * bits mo.tStar + 2 * bits mo.tH +
        ((q + 1) * (maxForwardJumps + 1) + 1) + 3000))
    (hhkE : HooksExcessBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk
      (3350 * (q + 1) + 6 * bits (qepC + 1) + 10 * ((q + 1) * (maxForwardJumps + 1)) + 53000)
      (9000 * (q + 1) + 18 * bits (qepC + 1) + 30 * ((q + 1) * (maxForwardJumps + 1)) + 4820000)
      (14000 * (q + 1) + 18 * bits (qepC + 1) + 50 * ((q + 1) * (maxForwardJumps + 1)) +
        3 * bits ((q + 1) * (maxForwardJumps + 1)) + 9800000)) :
    compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
      (CryptoGames.SM.Engine.implECDF hk (q + 1) 3 qepC maxForwardJumps
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy
        (Γ' := [mEsTy, CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1) + 200000 ≤
      fig8AtomicStepBound q qepC := by
  let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
  let H := 1400 * L + 2 * bits mo.tStar + 2 * bits mo.tH + (B0 + 1) + 3000
  let Ho := 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000
  let Hs := 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000
  let Hr := 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000
  let w1 := 3 * H + 2 * Ho + Hs + Hr + 18500 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
    2 * (maxForwardJumps + 1) + 5 * bits qepC + bits (mo.tL.getD 0) + 9 * bits mo.tStar + 72 * bits 0 + bits mo.tStar + 41000
  let w2 := 3 * H + 2 * Ho + Hr + 1150 * L + bits qepC + 2 * bits mo.tStar + 7200
  have hOut : compCostW (ckaOpC B0) ckaSampC qC (CryptoGames.SM.Engine.implECDF hk L 3 qepC maxForwardJumps
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy
        (Γ' := [mEsTy, CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1) ≤ max w1 w2 + 30 := by
    dsimp only [CryptoGames.SM.Engine.implECDF]
    refine outer_df_compCostW_le (O' := OO_cka) (ckaOpC B0) ckaSampC qC _ _ _ _
      ((implEC_tight_compCostW_le hk H Ho Hs Hr L qepC maxForwardJumps mo hhkC hhkE (.fst .v1) .v0 (by rdsl_costW_le) (by rdsl_costW_le)).trans (by dsimp only [w1]; omega))
      (by rdsl_costW_le) ?_ (by rdsl_costW_le)
    change compCostW (ckaOpC B0) ckaSampC qC
      (CryptoGames.SM.Engine.deliverForgeECGen false hk L 3 qepC mo.tStar (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) (.fst .v1) .v0) ≤ w2
    exact (deliverForgeECGen_tight_compCostW_le_pure false hk H Ho Hs Hr L 3 qepC mo.tStar mo hhkC hhkE
      (Or.inl ⟨rfl, rfl⟩) (.fst .v1) .v0 (by simp [Expr.cost]) (by simp) (by simp [rdsl_excess]) (by simp [rdsl_excess])).trans
      (by dsimp only [w2]; omega)
  exact (Nat.add_le_add_right hOut 200000).trans (df_multi_step_arith q qepC 0 mo mo htStar htL htStar htL (Nat.zero_le _))

theorem implECDFShiftedPaperGen_multi_compCostW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cka (unifSpec + TSpec)}
    (b1 : Bool)
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' (.base .γ) (.base .sig)
      (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) mHsTy)
    (q qepC l Δ : ℕ) (moHk mo : CryptoGames.SM.Construction.Mode)
    (hbΔ : (b1 = false ∧ Δ = 3) ∨ (b1 = true ∧ Δ = 2))
    (htStarHk : moHk.tStar ≤ qepC + 3) (htLHk : moHk.tL.getD 0 ≤ qepC + 3)
    (htStar : mo.tStar ≤ qepC + 3) (htL : mo.tL.getD 0 ≤ qepC + 3) (hl : l ≤ qepC + 3)
    {qC : I'.Tag → ℕ}
    (hhkC : HooksCostBounded hk
      (1400 * (q + 1) + 2 * bits moHk.tStar + 2 * bits moHk.tH +
        ((q + 1) * (maxForwardJumps + 1) + 1) + 3000))
    (hhkE : HooksExcessBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk
      (3350 * (q + 1) + 6 * bits (qepC + 1) + 10 * ((q + 1) * (maxForwardJumps + 1)) + 53000)
      (9000 * (q + 1) + 18 * bits (qepC + 1) + 30 * ((q + 1) * (maxForwardJumps + 1)) + 4820000)
      (14000 * (q + 1) + 18 * bits (qepC + 1) + 50 * ((q + 1) * (maxForwardJumps + 1)) +
        3 * bits ((q + 1) * (maxForwardJumps + 1)) + 9800000)) :
    compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
      (CryptoGames.SM.Engine.implECDFShiftedPaperGen b1 hk (q + 1) l Δ qepC maxForwardJumps mo.tStar
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy
        (Γ' := [mEsTy, CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1) + 200000 ≤
      fig8AtomicStepBound q qepC := by
  let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
  let H := 1400 * L + 2 * bits moHk.tStar + 2 * bits moHk.tH + (B0 + 1) + 3000
  let Ho := 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000
  let Hs := 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000
  let Hr := 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000
  let w1 := 3 * H + 2 * Ho + Hs + Hr + 18500 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
    2 * (maxForwardJumps + 1) + 5 * bits qepC + bits (mo.tL.getD 0) + 9 * bits mo.tStar + 72 * bits l + bits mo.tStar + 41000
  let w2 := 3 * H + 2 * Ho + Hr + 1150 * L + bits qepC + 2 * bits mo.tStar + 7200
  have hOut : compCostW (ckaOpC B0) ckaSampC qC (CryptoGames.SM.Engine.implECDFShiftedPaperGen b1 hk L l Δ qepC maxForwardJumps mo.tStar
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy
        (Γ' := [mEsTy, CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1) ≤ max w1 w2 + 30 := by
    dsimp only [CryptoGames.SM.Engine.implECDFShiftedPaperGen]
    exact outer_df_compCostW_le (O' := OO_cka) (ckaOpC B0) ckaSampC qC _ _ _ _
      (implECShiftedPaperGen_tight_compCostW_le b1 hk H Ho Hs Hr L l Δ qepC maxForwardJumps mo.tStar mo hbΔ hhkC hhkE (.fst .v1) .v0 (by rdsl_costW_le) (by rdsl_costW_le))
      (by rdsl_costW_le)
      ((deliverForgeECGen_tight_compCostW_le_pure b1 hk H Ho Hs Hr L Δ qepC mo.tStar mo hhkC hhkE hbΔ (.fst .v1) .v0 (by simp [Expr.cost]) (by simp) (by simp [rdsl_excess]) (by simp [rdsl_excess])).trans (by dsimp only [w2]; omega))
      (by rdsl_costW_le)
  exact (Nat.add_le_add_right hOut 200000).trans (df_multi_step_arith q qepC l moHk mo htStarHk htLHk htStar htL hl)

end EngineTightBounds

end

end Computational.Proofs.SessionCostedFig8.DFProgFsStage2DeliverCost
