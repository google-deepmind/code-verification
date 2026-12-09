/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Fig8WeightedParts -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.ProgSizeBounds -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.ProgBoundsDefs
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.GameHop.ReductionDsl.CostUB
import Computational.Proofs.GameHop.ReductionDsl.SupportWP
import Computational.Proofs.ReductionDsl.SM.RedCKAPotOK
import Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import Computational.Proofs.ReductionDsl.SM.RedFSPotOK
import Computational.Proofs.ReductionDsl.SM.RedPRNGPrivQepPotOK
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.EtM
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.ProgramLogic.Unary.HoareTriple
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Cost Bounds for Atomic Figure 8 Reductions

Proves `GRedBounded` within `ratchetCostBudget` and semantic query bounds for the compiled atomic
Figure 8 reductions of `Bundles.fig8RedsInst`.-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.ProgBounds

open Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (const_le_fig8AtomicStepBound
  linear_le_fig8AtomicStepBound compiled_totalCost_le_ratchetCostBudget
  compiled_le_ratchetCostBudget dummy_le_ratchetCostBudget ckaOpMacro_cost_le)

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Expr Comp CostedReduction bits reductionSizeBudget
  AtomicUnifBase ckaTargetIface prngTargetIface atomicFig8Ops_sizeHonest atomicSamplers_sizeHonest
  bits_le_succ)
open _root_.CryptoGames (Party)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open Computational.Proofs.SessionCostedFig8.QuerySubsumes (QuerySubsumes)
open Computational.Proofs.GameHop.ReductionDsl.CostUB (compCostUB exprCostUB
  compCost_le_costUB exprCost_le_costUB)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_succ_le)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded HooksCostBounded.mono
  hooksCKAC_costBounded hooksPRNGC_costBounded hooksFSC_costBounded_linear
  initCKAEStateC_cost_le initPRNGEStateC_cost_le initFSEStateC_cost_le
  implEC_cost_le vRecvC_cost_le commitEC_cost_le
  cInTransitE_cost_le cCompContainsE_cost_le cTrivialE_cost_le
  fig8StepBound thm1_simHandleC_cost_le
  bits_le_bits_qep_add targetsL_bounds
  v0_cost v1_cost v2_cost v3_cost v4_cost v5_cost v6_cost v7_cost
  otherE_cost isSomeE_cost pGet_cost
  cGsEpoch_cost cGsIdx_cost cGsSt_cost cGsB_cost cRecPos_cost
  esG_cost esH_cost esAbort_cost esSetG_cost esSetH_cost esSetAbort_cost
  cGsSetWin_cost cGsSetStP_cost
  authOutE_cost_le privOutC_cost_le)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (HooksExcessBounded HooksExcessBounded.mono
  hooksCKAC_excessBounded hooksPRNGC_excessBounded hooksFSC_excessBounded
  initCKAEStateC_excessUB_le initPRNGEStateC_excessUB_le initFSEStateC_excessUB_le
  implEC_excessUB_le vSendC_excessUB_le vRecvC_excessUB_le commitEC_excessUB_le
  cInTransitE_excessUB optNatLit_excessUB
  smOpC smSampC smQueryC ckaOpC ckaSampC
  ckaQueryC prngQueryC fsQueryC exprExcessUB compExcessUB compCostW_le_cost_add_excessUB
  privOutC_excessUB_le pureEngineExprs_excessUB
  thm1_simInitC_cost_le thm1_simInitC_excessUB_le thm1_simHandleC_excessUB_le
  compExcessUB_bind compExcessUB_ret compExcessUB_sample compExcessUB_ite
  compExcessUB_caseOpt compExcessUB_caseSum compExcessUB_query
  exprExcessUB_v0 exprExcessUB_v1 exprExcessUB_v2 exprExcessUB_v3 exprExcessUB_v4
  exprExcessUB_v5 exprExcessUB_v6 exprExcessUB_v7 exprExcessUB_var
  exprExcessUB_unit exprExcessUB_bool exprExcessUB_nat exprExcessUB_none exprExcessUB_nil
  exprExcessUB_add exprExcessUB_sub exprExcessUB_mulK exprExcessUB_divK exprExcessUB_modK
  exprExcessUB_lt exprExcessUB_eqN exprExcessUB_not exprExcessUB_and exprExcessUB_ite
  exprExcessUB_pair exprExcessUB_fst exprExcessUB_snd exprExcessUB_inl exprExcessUB_inr
  exprExcessUB_some exprExcessUB_caseOpt exprExcessUB_caseSum exprExcessUB_letE
  exprExcessUB_op exprExcessUB_cons exprExcessUB_len exprExcessUB_take
  exprExcessUB_appendL exprExcessUB_findB exprExcessUB_anyB exprExcessUB_mapB
  exprExcessUB_foldrB exprExcessUB_tconst exprExcessUB_tget exprExcessUB_tset)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound bits_le_add_one
  add_mul_le_ratchetCostBudget_atomic compCostW_le_of_parts
  implEC_compCostW_le_fig8AtomicStepBound
  redCKAAuthProg_parts_le redCKAPrivProg_parts_le redPRNGAuthProg_parts_le
  redPRNGPrivProg_parts_le redFSAuthProg_parts_le redFSPrivProg_parts_le
  redFSPrivCoinProg_parts_le)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW compilePureAuxRed
  compilePureAuxRed_totalCost_le compilePureAuxRed_totalQueries_le)
open Computational.Proofs.ReductionDsl.MacroLift (toVal dummyRed guardRed guardRed_gRedBounded)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded
  bits_B0_le_ratchetCostBudget bits_le_ratchetCostBudget_of_le_linear
  bits_qep_le_ratchetCostBudget bits_zero bits_one bits_two bits_three bits_four
  optNatLit_sizeW vSendC_sizeW_le vRecvC_sizeW_le commitEC_sizeW_le cInTransitE_sizeW_le
  compSizeW_bind compSizeW_ite compSizeW_ret compSizeW_sample
  compSizeW_caseOpt compSizeW_caseSum compSizeW_query
  exprSizeW_v0 exprSizeW_v1 exprSizeW_v2 exprSizeW_v3 exprSizeW_v4
  exprSizeW_v5 exprSizeW_v6 exprSizeW_v7 exprSizeW_var
  exprSizeW_unit exprSizeW_bool exprSizeW_nat exprSizeW_none exprSizeW_nil
  exprSizeW_add exprSizeW_sub exprSizeW_mulK exprSizeW_divK exprSizeW_modK
  exprSizeW_lt exprSizeW_eqN exprSizeW_not exprSizeW_and exprSizeW_ite
  exprSizeW_pair exprSizeW_fst exprSizeW_snd exprSizeW_inl exprSizeW_inr
  exprSizeW_some exprSizeW_caseOpt exprSizeW_caseSum exprSizeW_letE
  exprSizeW_op exprSizeW_cons exprSizeW_len exprSizeW_take
  exprSizeW_appendL exprSizeW_findB exprSizeW_anyB exprSizeW_mapB
  exprSizeW_foldrB exprSizeW_tconst exprSizeW_tget exprSizeW_tset
  hooksCKAC_sizeBounded hooksFSC_sizeBounded hooksPRNGC_sizeBounded implEC_sizeW_le
  initCKAEStateC_sizeW_le initFSEStateC_sizeW_le initPRNGEStateC_sizeW_le privOutC_sizeW_le
  pureEngineExprs_sizeW_le size_le_ratchetSizeBudget thm1_simHandleC_sizeW_le
  thm1_simInitC_sizeW_le)

/-! ## Arithmetic and cost helpers -/

private theorem pureRetRed_isQueryBoundP
    {S : Sig} {O : Ops S} {ι κ : Type} {T₀ : OracleSpec.{0, 0} ι}
    {I : Iface S (unifSpec + T₀)}
    {G : OracleSpec.{0, 0} κ} {C : _root_.ReductionDsl.GameCodec S G}
    {rIn aIn aOut out σ : Ty S}
    (initE : Expr O [rIn] (.prod aIn σ))
    (handleE : Expr O [σ, C.Q] (.prod C.R σ))
    (finishE : Expr O [σ, aOut] out)
    {P : (unifSpec + T₀).Domain → Prop} [DecidablePred P]
    (hFwdU : ∀ n, I.fwdU n = liftM (OracleSpec.query (spec := unifSpec + T₀) (.inl n)))
    (hP : ∀ n, ¬ P (.inl n))
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (k : ℕ) :
    (({ σ := σ, init := .ret initE, handle := .ret handleE, finish := .ret finishE } :
        CostedReduction O I G C rIn aIn aOut out).eval A x).IsQueryBoundP P k := by
  let R : CostedReduction O I G C rIn aIn aOut out :=
    { σ := σ, init := .ret initE, handle := .ret handleE, finish := .ret finishE }
  suffices hSim : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (s : σ.denote),
      (((simulateQ R.impl oa).run s) >>= fun bs =>
        pure (finishE.eval (.cons bs.2 (.cons bs.1 .nil)))).IsQueryBoundP P k by
    change (R.eval A x).IsQueryBoundP P k
    unfold CostedReduction.eval
    simp only [R, Comp.eval, pure_bind]
    exact hSim (A (initE.eval (.cons x .nil)).1) (initE.eval (.cons x .nil)).2
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro s
    simp [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
    intro s
    rcases q with n | t
    · have hStep : ((simulateQ R.impl
          (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= mx)).run s) >>=
            (fun bs => pure (finishE.eval (.cons bs.2 (.cons bs.1 .nil)))) =
          liftM (OracleSpec.query (spec := unifSpec + T₀) (.inl n)) >>= fun u =>
            (((simulateQ R.impl (mx u)).run s) >>=
              fun bs => pure (finishE.eval (.cons bs.2 (.cons bs.1 .nil)))) := by
        simp [R, CostedReduction.impl, _root_.ReductionDsl.handlerImpl,
          StateT.run_bind, StateT.run_lift, hFwdU, map_eq_bind_pure_comp, bind_assoc]
      rw [hStep, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hP n), fun u => by simpa [hP n] using ih u s⟩
    · have hStep : ((simulateQ R.impl
          (liftM (OracleSpec.query (spec := unifSpec + G) (.inr t)) >>= mx)).run s) >>=
            (fun bs => pure (finishE.eval (.cons bs.2 (.cons bs.1 .nil)))) =
          (((simulateQ R.impl
              (mx (C.rdec t (handleE.eval (.cons s (.cons (C.qenc t) .nil))).1))).run
            (handleE.eval (.cons s (.cons (C.qenc t) .nil))).2) >>=
              fun bs => pure (finishE.eval (.cons bs.2 (.cons bs.1 .nil)))) := by
        simp [R, CostedReduction.impl, _root_.ReductionDsl.handlerImpl, Comp.eval,
          StateT.run_bind, StateT.run_mk, pure_bind]
      rw [hStep]
      exact ih _ _

private theorem guardRed_isQueryBoundP {S : Sig} {O : Ops S} {ι κ : Type}
    {T₀ : OracleSpec.{0, 0} ι} {I : Iface S (unifSpec + T₀)}
    {G : OracleSpec.{0, 0} κ} {C_game : ReductionDsl.GameCodec S G}
    {P : Prop} [Decidable P]
    {Q : (unifSpec + T₀).Domain → Prop} [DecidablePred Q]
    (R : CostedReduction O I G C_game .unit .unit .bool .bool)
    (dAIn : Expr O [] .unit) (dR : Expr O [] C_game.R) (dOut : Expr O [] .bool)
    (A : Unit → OracleComp (unifSpec + G) Bool) (x : Unit) (qOut : ℕ)
    (hFwdU : ∀ n, I.fwdU n = liftM (OracleSpec.query (spec := unifSpec + T₀) (.inl n)))
    (hQ : ∀ n, ¬ Q (.inl n))
    (hPos : P → (R.eval A x).IsQueryBoundP Q qOut) :
    ((guardRed P R dAIn dR dOut).eval A x).IsQueryBoundP Q qOut := by
  unfold guardRed dummyRed; split_ifs with hP
  · exact hPos hP
  · exact pureRetRed_isQueryBoundP (C := C_game) (rIn := .unit) (aIn := .unit) (aOut := .bool)
      (out := .bool) (σ := .unit)
      (.pair (Expr.wkClosed dAIn) .unit) (.pair (Expr.wkClosed dR) .unit) (Expr.wkClosed dOut)
      hFwdU hQ A x qOut


/-! ## Secure-messaging reductions -/

section SMParts

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

theorem challSimProg_parts_le (q qep : ℕ) :
    let P := CryptoGames.SM.challSimProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    compCostW smOpC smSampC smQueryC P.init + compCostW smOpC smSampC smQueryC P.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro P
  have hi : compCostW smOpC smSampC smQueryC P.init ≤ 700 := by
    dsimp only [P, CryptoGames.SM.challSimProg]
    exact compCostW_le_of_parts thm1_simInitC_cost_le thm1_simInitC_excessUB_le (by omega)
  have hf : compCostW smOpC smSampC smQueryC P.finish ≤ 20 := by
    dsimp only [P, CryptoGames.SM.challSimProg]
    exact compCostW_le_of_parts (a := 10) (b := 0)
      (by simp only [Comp.cost, v1_cost]; decide)
      (by simp only [compExcessUB_ret, exprExcessUB_v1]; decide) (by omega)
  have hh : compCostW smOpC smSampC smQueryC P.handle ≤
      20 * bits qep + 2000 * q + 1017030 := by
    dsimp only [P, CryptoGames.SM.challSimProg]
    have hb0 : bits 0 = 1 := rfl
    refine compCostW_le_of_parts (thm1_simHandleC_cost_le q qep none)
      (thm1_simHandleC_excessUB_le q qep none) ?_
    simp only [Option.getD_none, hb0]
    omega
  refine ⟨(Nat.add_le_add_right (Nat.add_le_add hi hf) 100000).trans
    (const_le_fig8AtomicStepBound (by decide)), ?_⟩
  refine (Nat.add_le_add_right hh 200000).trans ?_
  refine (le_of_eq ?_).trans (linear_le_fig8AtomicStepBound (k := 20) (a := 2000)
    (b := 1215030) (q := q) (qep := qep) (by decide) (by decide) (by decide))
  ring

theorem privRedBProg_parts_le (q qep i : ℕ) (hi_ep : i < qep + 2) :
    let P := CryptoGames.SM.privRedBProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep i
    compCostW smOpC smSampC smQueryC P.init + compCostW smOpC smSampC smQueryC P.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro P
  have hi : compCostW smOpC smSampC smQueryC P.init ≤ 700 := by
    dsimp only [P, CryptoGames.SM.privRedBProg]
    exact compCostW_le_of_parts thm1_simInitC_cost_le thm1_simInitC_excessUB_le (by omega)
  have hf : compCostW smOpC smSampC smQueryC P.finish ≤ 50 := by
    dsimp only [P, CryptoGames.SM.privRedBProg]
    exact compCostW_le_of_parts (a := 30) (b := 0)
      (by simp only [CryptoGames.SM.boolEq, CryptoGames.SM.mB, Comp.cost, Expr.cost, v0_cost,
        v1_cost, Nat.reduceAdd]; decide)
      (by simp only [CryptoGames.SM.boolEq, CryptoGames.SM.mB, compExcessUB_ret, exprExcessUB_ite,
        exprExcessUB_not, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_v0, exprExcessUB_v1,
        Nat.reduceAdd]; decide)
      (by omega)
  have hh : compCostW smOpC smSampC smQueryC P.handle ≤
      25 * bits qep + 2000 * q + 1017050 := by
    dsimp only [P, CryptoGames.SM.privRedBProg]
    have hbi := bits_le_bits_qep_add (x := i) (qep := qep) (by omega)
    refine compCostW_le_of_parts (thm1_simHandleC_cost_le q qep (some i))
      (thm1_simHandleC_excessUB_le q qep (some i)) ?_
    simp only [Option.getD_some]
    omega
  refine ⟨(Nat.add_le_add_right (Nat.add_le_add hi hf) 100000).trans
    (const_le_fig8AtomicStepBound (by decide)), ?_⟩
  refine (Nat.add_le_add_right hh 200000).trans ?_
  refine (le_of_eq ?_).trans (linear_le_fig8AtomicStepBound (k := 25) (a := 2000)
    (b := 1215050) (q := q) (qep := qep) (by decide) (by decide) (by decide))
  ring

set_option maxRecDepth 100000 in
theorem challSimProg_size_le (q qep : ℕ) (hqep : qep ≤ 4096 * q + 100000000) :
    let P := CryptoGames.SM.challSimProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.init +
      Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.handle +
      Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro P
  have hi : Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.init ≤ 1000 :=
    thm1_simInitC_sizeW_le
  have hh : Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.handle ≤
      50 * bits q + 30 * bits qep + 20010 := by
    have h0 := thm1_simHandleC_sizeW_le (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q qep none
    simp only [Option.getD_none, bits_zero] at h0
    dsimp only [P, CryptoGames.SM.challSimProg]
    omega
  have hf : Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.finish ≤ 20 := by
    dsimp only [P, CryptoGames.SM.challSimProg]
    simp only [compSizeW_ret, exprSizeW_v1, Nat.reduceAdd]; omega
  have hbq : bits q ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep : bits qep ≤ bits (ratchetCostBudget q qep) := bits_qep_le_ratchetCostBudget hqep
  refine size_le_ratchetSizeBudget (C₀ := 25000) (C₁ := 80) (by decide) (by decide) ?_
  omega

set_option maxRecDepth 100000 in
theorem privRedBProg_size_le (q qep i : ℕ) (hi_ep : i < qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let P := CryptoGames.SM.privRedBProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep i
    Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.init +
      Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.handle +
      Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro P
  have hi : Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.init ≤ 1000 :=
    thm1_simInitC_sizeW_le
  have hh : Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.handle ≤
      50 * bits q + 30 * bits qep + 10 * bits i + 20000 := by
    have h0 := thm1_simHandleC_sizeW_le (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q qep (some i)
    simp only [Option.getD_some] at h0
    dsimp only [P, CryptoGames.SM.privRedBProg]
    omega
  have hf : Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS P.finish ≤ 50 := by
    dsimp only [P, CryptoGames.SM.privRedBProg]
    simp only [CryptoGames.SM.boolEq, CryptoGames.SM.mB, compSizeW_ret, exprSizeW_ite,
      exprSizeW_not, exprSizeW_fst, exprSizeW_snd, exprSizeW_v0, exprSizeW_v1, Nat.reduceAdd]
    omega
  have hbq : bits q ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep : bits qep ≤ bits (ratchetCostBudget q qep) := bits_qep_le_ratchetCostBudget hqep
  have hbi : bits i ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by omega)
  refine size_le_ratchetSizeBudget (C₀ := 25000) (C₁ := 90) (by decide) (by decide) ?_
  omega

end SMParts

section SMWrapper

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : CryptoGames.LibsignalSession.Crypto) (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
  (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)

private theorem compileFig8Atomic_gRedBounded
    {S₁ : Sig} {O₁ : Ops S₁} {ι κ : Type} {T₁ : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (ReductionDsl.atomicSig ℓ Pt) T₁}
    {C₁ : ReductionDsl.GameCodec S₁ G}
    {C₂ : ReductionDsl.GameCodec (ReductionDsl.atomicSig ℓ Pt) G}
    {auxT : Ty (ReductionDsl.atomicSig ℓ Pt)}
    (M : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxBundle S₁
      (ReductionDsl.atomicSig ℓ Pt) O₁ (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ I₂ auxT)
    (A : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxAdapters M.fSort
      (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ auxT
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    (opC : O₁.Op → ℕ) (sC : I₁.smp.Samp → ℕ) (qC : I₁.Tag → ℕ)
    (opS : O₁.Op → ℕ) (sS : I₁.smp.Samp → ℕ) (qS : I₁.Tag → ℕ)
    (q qep qOut : ℕ)
    (hparts : compCostW opC sC qC R.init + compCostW opC sC qC R.finish + 100000 ≤
        fig8AtomicStepBound q qep ∧
      compCostW opC sC qC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : Bundles.compSizeW opS sS qS R.init + Bundles.compSizeW opS sS qS R.handle +
      Bundles.compSizeW opS sS qS R.finish + 400 ≤
        reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (hOpC : ℓ < 10 ^ 6 → ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hSampC : ∀ s, (M.sampMacro s).cost + 2 ≤ sC s)
    (hQueryC : ℓ < 10 ^ 6 → ∀ g, (M.queryMacro g).cost + 2 ≤ qC g)
    (hOpS : ∀ o, (M.opMacro o).size + 1 ≤ opS o)
    (hSampS : ∀ s, (M.sampMacro s).size + 2 ≤ sS s)
    (hQueryS : ∀ g, (M.queryMacro g).size + 2 ≤ qS g)
    (hSampQ : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) ≤ 0)
    (hQueryQ : ∀ g, (M.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hSplitC : A.splitIn.cost + A.adaptAIn.cost + A.adaptAOut.cost + A.adaptOut.cost ≤ 50000)
    (hU : I₂.uCost ≤ 200000)
    (hAdaptC : A.adaptQ.cost + A.adaptR.cost + C₂.codecCost ≤ 100000)
    (hAdS : A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
      A.adaptAOut.size + A.adaptOut.size + 74 ≤ 400)
    (hSmpH : ReductionDsl.SampSizeHonest I₂.smp)
    (hIo : ReductionDsl.IoHonest (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂ C₂)
    (hdfltR : Expr (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] C₂.R)
    (hdC : hdfltR.cost + 3 + C₂.codecCost ≤ 200000)
    (hdS : hdfltR.size + 10 ≤ reductionSizeBudget) :
    GRedBounded
      (guardRed (ℓ < 10 ^ 6) (compilePureAuxRed M A R) .unit hdfltR (.bool false))
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  refine guardRed_gRedBounded _ _ _ _ _ _ q qOut _ (fun hℓ => ?_) ?_ (fun _ => ?_) ?_ (fun _ => ?_)
    (atomicFig8Ops_sizeHonest ℓ Pt C Dh encPt encT lam) hSmpH
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicFig8Ops_noTbl ℓ Pt C Dh encPt encT lam) hIo
  · exact (compilePureAuxRed_totalCost_le M A R opC sC qC (hOpC hℓ) hSampC (hQueryC hℓ) q).trans
      (compiled_le_ratchetCostBudget hparts.1 hparts.2 hSplitC hU hAdaptC)
  · exact dummy_le_ratchetCostBudget (by simp [Expr.cost]) (max_le hU hdC)
  · exact (Bundles.compilePureAuxRed_size_le M A R opS sS qS hOpS hSampS hQueryS).trans (by omega)
  · simp [Expr.size]; omega
  · exact (compilePureAuxRed_totalQueries_le M A R _ _ _ _ hSampQ hQueryQ q).trans hQ

set_option maxRecDepth 100000 in
theorem compileSmAtomic_gRedBounded
    (R : CostedReduction (Bundles.fig8SmOpsShallow ℓ Pt)
      (CryptoGames.SM.smIface Unit (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt) Unit
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) Unit (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.SM.smCodec Unit (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt) Unit
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) Unit (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW smOpC smSampC smQueryC R.init + compCostW smOpC smSampC smQueryC R.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS R.init +
      Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS R.handle +
      Bundles.compSizeW Bundles.smOpS Bundles.smSampS Bundles.smQueryS R.finish + 400 ≤
        reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  unfold Bundles.compileSmAtomic
  refine compileFig8Atomic_gRedBounded ℓ Pt C Dh encPt encT lam
    (Bundles.smPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (Bundles.smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    smOpC smSampC smQueryC Bundles.smOpS Bundles.smSampS Bundles.smQueryS q qep qOut
    hparts hSize hQ ?_ ?_ ?_ (Bundles.smOpMacro_size_le ℓ Pt C Dh encPt encT lam) ?_ ?_ ?_ ?_
    ?_ (by simp) ?_ ?_ (atomicSamplers_sizeHonest ℓ Pt) (by session_io) _
    (by simp [Expr.cost]) (by simp [Expr.size, reductionSizeBudget])
  · intro _ o
    have h1 := Computational.Proofs.ReductionDsl.Fig8Atomic.eqMExpr_cost ℓ Pt C Dh encPt encT lam
    have h2 := Computational.Proofs.ReductionDsl.Fig8Atomic.smEqCtExpr_cost ℓ Pt C Dh encPt encT lam
    have h3 := Computational.Proofs.ReductionDsl.Fig8Atomic.smBlankExpr_cost ℓ Pt C Dh encPt encT lam
    cases o <;> simp only [Bundles.smPureAuxBundle, Bundles.smOpMacro, smOpC, Expr.cost] <;> omega
  · intro s; cases s <;> simp [Bundles.smPureAuxBundle, Bundles.smSampMacro, smSampC, Comp.cost, Expr.cost]
  · intro hℓ g; cases g <;> simp [smQueryC, Comp.cost, Expr.cost] <;> omega
  · intro s; cases s <;> simp [Bundles.smPureAuxBundle, Bundles.smSampMacro, Bundles.smSampS, Comp.size, Expr.size]
  · intro g; cases g <;> simp [Bundles.smQueryS, Comp.size, Expr.size]
  · intro s; cases s <;> simp [Bundles.smPureAuxBundle, Bundles.smSampMacro, Comp.queries]
  · intro g; cases g <;> simp [Comp.queries]
  · have := Bundles.fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam; simp only [Expr.cost]; omega
  · have h1 := Bundles.fig8AdaptQ_cost ℓ Pt C Dh encPt encT lam
    have h2 := Bundles.fig8AdaptR_cost ℓ Pt C Dh encPt encT lam; simp; omega
  · have hs := Bundles.fig8SplitIn_size ℓ Pt C Dh encPt encT idOf lam
    have hq := Bundles.fig8AdaptQ_size ℓ Pt C Dh encPt encT lam
    have hr := Bundles.fig8AdaptR_size ℓ Pt C Dh encPt encT lam; simp only [Expr.size]; omega

end SMWrapper

section SMInstance

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem fig8RedsInst_challSim_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).challSim
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q qep) := by
  dsimp only [Bundles.fig8RedsInst]
  exact compileSmAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ q qep q
    (challSimProg_parts_le q qep) (challSimProg_size_le q qep hqep)
    (by rw [CryptoGames.SM.challSimProg_totalQueries])

theorem fig8RedsInst_privRedB_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (i : ℕ) (hi : i < qep + 1) (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).privRedB i)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q qep) := by
  dsimp only [Bundles.fig8RedsInst]
  exact compileSmAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ q qep q
    (privRedBProg_parts_le q qep i (by omega)) (privRedBProg_size_le q qep i (by omega) hqep)
    (by rw [CryptoGames.SM.privRedBProg_totalQueries])

end SMInstance


/-! ## Compiled CKA, PRNG, and FS-AEAD reductions -/

section CkaWrapper

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : CryptoGames.LibsignalSession.Crypto) (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
  (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)

private theorem ckaToFig8Adapters_bounds :
    let A := Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    (A.splitIn.cost + A.adaptAIn.cost + A.adaptAOut.cost + A.adaptOut.cost ≤ 50000) ∧
    (A.adaptQ.cost + A.adaptR.cost + (ReductionDsl.fig8SmCodec ℓ Pt).codecCost ≤ 100000) ∧
    (A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
      A.adaptAOut.size + A.adaptOut.size + 74 ≤ 400) := by
  refine ⟨?_, ?_, ?_⟩
  · have := Bundles.fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam; simp only [Expr.cost]; omega
  · have h1 := Bundles.fig8AdaptQ_cost ℓ Pt C Dh encPt encT lam
    have h2 := Bundles.fig8AdaptR_cost ℓ Pt C Dh encPt encT lam; simp; omega
  · have hs := Bundles.fig8SplitIn_size ℓ Pt C Dh encPt encT idOf lam
    have hq := Bundles.fig8AdaptQ_size ℓ Pt C Dh encPt encT lam
    have hr := Bundles.fig8AdaptR_size ℓ Pt C Dh encPt encT lam; simp only [Expr.size]; omega

set_option maxRecDepth 100000 in
theorem compileCkaAtomic_gRedBounded (B0 : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.CKA.ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.CKA.ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC ckaQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC ckaQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC ckaQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS R.init +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS R.handle +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS R.finish + 400 ≤
        reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  have ⟨h1, h2, h3⟩ := ckaToFig8Adapters_bounds ℓ Pt C Dh encPt encT idOf lam
  unfold Bundles.compileCkaAtomic
  exact compileFig8Atomic_gRedBounded ℓ Pt C Dh encPt encT lam
    (Bundles.ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (ckaOpC B0) ckaSampC ckaQueryC (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS q qep qOut
    hparts hSize hQ
    (fun hℓ => ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0)
    (fun s => by cases s <;> simp [Bundles.ckaPureAuxBundle, Bundles.ckaSampMacro, ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost])
    (fun _ g => by cases g <;> simp [ckaQueryC, Comp.cost, Expr.cost])
    (Bundles.ckaOpMacro_size_le ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s => by cases s <;> simp [Bundles.ckaPureAuxBundle, Bundles.ckaSampMacro, Bundles.ckaSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [Bundles.ckaQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.ckaPureAuxBundle, Bundles.ckaSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries])
    h1 (by simp) h2 h3 (atomicSamplers_sizeHonest ℓ Pt) (by session_io) _
    (by simp [Expr.cost]) (by simp [Expr.size, reductionSizeBudget])

set_option maxRecDepth 100000 in
theorem compilePrngAtomic_gRedBounded (B0 : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC prngQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC prngQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC prngQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS R.init +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS R.handle +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS R.finish + 400 ≤
        reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  have ⟨h1, h2, h3⟩ := ckaToFig8Adapters_bounds ℓ Pt C Dh encPt encT idOf lam
  unfold Bundles.compilePrngAtomic
  exact compileFig8Atomic_gRedBounded ℓ Pt C Dh encPt encT lam
    (Bundles.prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (ckaOpC B0) ckaSampC prngQueryC (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS q qep qOut
    hparts hSize hQ
    (fun hℓ => ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0)
    (fun s => by cases s <;> simp [Bundles.prngPureAuxBundle, Bundles.prngSampMacro, ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost])
    (fun _ g => by cases g <;> simp [prngQueryC, Comp.cost, Expr.cost])
    (Bundles.ckaOpMacro_size_le ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s => by cases s <;> simp [Bundles.prngPureAuxBundle, Bundles.prngSampMacro, Bundles.ckaSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [Bundles.ckaQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.prngPureAuxBundle, Bundles.prngSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries])
    h1 (by simp) h2 h3 (atomicSamplers_sizeHonest ℓ Pt) (by session_io) _
    (by simp [Expr.cost]) (by simp [Expr.size, reductionSizeBudget])

set_option maxRecDepth 100000 in
theorem compileFsAtomic_gRedBounded (B0 : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC fsQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC fsQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC fsQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS R.init +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS R.handle +
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS R.finish + 400 ≤
        reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  have ⟨h1, h2, h3⟩ := ckaToFig8Adapters_bounds ℓ Pt C Dh encPt encT idOf lam
  unfold Bundles.compileFsAtomic
  exact compileFig8Atomic_gRedBounded ℓ Pt C Dh encPt encT lam
    (Bundles.fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (ckaOpC B0) ckaSampC fsQueryC (Bundles.ckaOpS B0) Bundles.ckaSampS Bundles.ckaQueryS q qep qOut
    hparts hSize hQ
    (fun hℓ => ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0)
    (fun s => by cases s <;> simp [Bundles.fsPureAuxBundle, Bundles.fsSampMacro, ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost])
    (fun hℓ g => by cases g <;> simp [fsQueryC, Comp.cost, Expr.cost] <;> omega)
    (Bundles.ckaOpMacro_size_le ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s => by cases s <;> simp [Bundles.fsPureAuxBundle, Bundles.fsSampMacro, Bundles.ckaSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [Bundles.ckaQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.fsPureAuxBundle, Bundles.fsSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries])
    h1 (by simp) h2 h3 (atomicSamplers_sizeHonest ℓ Pt) (by session_io) _
    (by simp [Expr.cost]) (by simp [Expr.size, reductionSizeBudget])

private theorem liftP_congr {ι : Type} {T : OracleSpec.{0, 0} ι} {S₁' S₂' : Sig}
    (I₂ : Iface S₂' T) (I₁ : Iface S₁' T) (hFwdU : ∀ n, I₂.fwdU n = I₁.fwdU n)
    {α : Type} (p : ProbComp α) : I₂.liftP p = I₁.liftP p := by
  unfold Iface.liftP
  rw [funext hFwdU]

private theorem compileCkaAtomic_makesAtMostQueries [Inhabited Pt] (B0 qOut : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.CKA.ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.CKA.ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
      (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt)) Bool)
    (hR : (R.eval (fun _ => A) ()).IsQueryBoundP (· matches .inr _) qOut) :
    CryptoGames.CKA.MakesAtMostQueries
      ((Bundles.compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ()) qOut := by
  unfold CryptoGames.CKA.MakesAtMostQueries Bundles.compileCkaAtomic
  refine guardRed_isQueryBoundP (P := ℓ < 10 ^ 6) _ _ _ _ (fun _ => A) () qOut ?_ (fun _ => nofun) fun _ => ?_
  · intro _; rfl
  have hsub := QuerySubsumes.compilePureAuxRed_querySubsumes
    (Bundles.ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    R (Bundles.toDenCKA ℓ Pt) () () (idOf .A, idOf .B)
    (Bundles.fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (Bundles.ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s z => by cases s with
      | bit | i => exact QuerySubsumes.of_eq ((liftP_congr (ckaTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
      | kr | kc | ccoins | k =>
        exact Bundles.querySubsumes_liftP_of_support_subset (ckaTargetIface ℓ Pt) _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp))
    (fun g z => .of_eq (Bundles.ckaPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fun _ => rfl) (fun _ => rfl)
    (Bundles.fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam)
    (Bundles.fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => A) (fun _ => A) id (fun _ => .of_eq (id_map A).symm) (fun _ => rfl) (outEq := id) (fun _ => rfl)
  rw [id_map] at hsub
  exact hsub.isQueryBoundP (fun _ => nofun)
    (CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (by rintro (_ | _) <;> rfl) hR)

private theorem compilePrngAtomic_makesAtMostQueries [Inhabited Pt] (B0 qOut : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
      (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt)) Bool)
    (hR : (R.eval (fun _ => A) ()).IsQueryBoundP (· matches .inr _) qOut) :
    CryptoGames.PRFPRNG.MakesAtMostQueries
      ((Bundles.compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ()) qOut := by
  unfold CryptoGames.PRFPRNG.MakesAtMostQueries Bundles.compilePrngAtomic
  refine guardRed_isQueryBoundP (P := ℓ < 10 ^ 6) _ _ _ _ (fun _ => A) () qOut ?_ (fun _ => nofun) fun _ => ?_
  · intro _; rfl
  have hsub := QuerySubsumes.compilePureAuxRed_querySubsumes
    (Bundles.prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    R (Bundles.toDenCKA ℓ Pt) () () (idOf .A, idOf .B)
    (Bundles.fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (Bundles.ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s z => by cases s with
      | bit | i => exact QuerySubsumes.of_eq ((liftP_congr (prngTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
      | kr | kc | ccoins | k =>
        exact Bundles.querySubsumes_liftP_of_support_subset (prngTargetIface ℓ Pt) _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp))
    (fun g z => .of_eq (Bundles.prngPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fun _ => rfl) (fun _ => rfl)
    (Bundles.fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam)
    (Bundles.fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => A) (fun _ => A) id (fun _ => .of_eq (id_map A).symm) (fun _ => rfl) (outEq := id) (fun _ => rfl)
  rw [id_map] at hsub
  exact hsub.isQueryBoundP (fun _ => nofun)
    (CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (by rintro (_ | _) <;> rfl) hR)

private theorem compileFsAtomic_makesAtMostQueries [Inhabited Pt] (B0 qOut : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
      (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt)) Bool)
    (hR : CryptoGames.FSAEAD.MakesAtMostQueries (R.eval (fun _ => A) ()) qOut) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((Bundles.compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ()) qOut := by
  unfold CryptoGames.FSAEAD.MakesAtMostQueries Bundles.compileFsAtomic
  refine guardRed_isQueryBoundP (P := ℓ < 10 ^ 6) _ _ _ _ (fun _ => A) () qOut ?_ (fun _ => nofun) fun _ => ?_
  · intro _; rfl
  have hsub := QuerySubsumes.compilePureAuxRed_querySubsumes
    (Bundles.fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    R (Bundles.toDenCKA ℓ Pt) () () (idOf .A, idOf .B)
    (Bundles.fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (Bundles.ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (Bundles.fsPureAuxBundle_samp_querySubsumes ℓ Pt C Dh encPt encT idOf lam B0)
    (fun g z => .of_eq (Bundles.fsPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fun _ => rfl) (fun _ => rfl)
    (Bundles.fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam)
    (Bundles.fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => A) (fun _ => A) id (fun _ => .of_eq (id_map A).symm) (fun _ => rfl) (outEq := id) (fun _ => rfl)
  rw [id_map] at hsub
  exact hsub.isQueryBoundP (fun _ => nofun)
    (CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (by rintro (_ | _) <;> rfl) hR)

end CkaWrapper

/-! ## Size bounds and `fig8CostedBounds` instance -/

section EngineSizeParts

open _root_.CryptoGames.SM.Construction (Header healEpoch)
open _root_.CryptoGames.LibsignalSession (maxForwardJumps)

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

private theorem bind_ret_pair_unit_sizeW_le {S' : Sig} {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {O' : Ops S'} {I' : Iface S' TSpec} {opS : O'.Op → ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {σ : Ty S'} {c : Comp O' I' Γ' σ} {K M : ℕ}
    (hc : Bundles.compSizeW opS sS qS c ≤ K) (hM : K + 5 ≤ M) :
    Bundles.compSizeW opS sS qS (Comp.bind c (Comp.ret (.pair .unit .v0))) ≤ M := by
  simp only [compSizeW_bind, compSizeW_ret, exprSizeW_pair, exprSizeW_unit, exprSizeW_v0]; omega

private theorem samp_bind_ret_pair_unit_sizeW_le {S' : Sig} {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {O' : Ops S'} {I' : Iface S' TSpec} {opS : O'.Op → ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {s : I'.smp.Samp} {u : Expr O' Γ' (I'.smp.sDom s)}
    {σ : Ty S'} {c : Comp O' I' ((I'.smp.sTy s) :: Γ') σ} {K M : ℕ}
    (hc : Bundles.compSizeW opS sS qS c ≤ K)
    (hM : Bundles.exprSizeW opS u + sS s + K + 6 ≤ M) :
    Bundles.compSizeW opS sS qS
      (Comp.bind (Comp.sample s u) (Comp.bind c (Comp.ret (.pair .unit .v0)))) ≤ M := by
  simp only [compSizeW_bind, compSizeW_sample, compSizeW_ret, exprSizeW_pair, exprSizeW_unit,
    exprSizeW_v0]; omega

private theorem authOut_ret_sizeW_le {O' : Ops S_cka} {ι : Type} {TSpec : OracleSpec ι}
    {I' : Iface S_cka TSpec} {vpT hsT : Ty S_cka}
    (opS : O'.Op → ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ)
    (q qep : ℕ) (mo : CryptoGames.SM.Construction.Mode)
    (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar)
    (hqep : qep ≤ 4096 * q + 100000000) :
    Bundles.compSizeW opS sS qS
      (Comp.ret (I := I') (Γ := [CryptoGames.SM.Engine.esTy vpT hsT, .bool])
        (CryptoGames.SM.Engine.authOutE (q + 1) (2 + 1) mo.policy .v0)) ≤
      20 * bits (ratchetCostBudget q qep) + 1000 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  have h0 := (pureEngineExprs_sizeW_le opS (q + 1) mo.policy
    (Γ' := [CryptoGames.SM.Engine.esTy vpT hsT, .bool]) .v0).1
  have hpolL : mo.policy.tL = mo.tL := rfl
  have hpolS : mo.policy.tStar = mo.tStar := rfl
  rw [hpolL, hpolS] at h0; simp only [exprSizeW_v0] at h0
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtS : bits mo.tStar ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (mo.tL.getD 0) ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by omega)
  simp only [compSizeW_ret]; omega

theorem implEC_sizeW_le_ratchet {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (q qep : ℕ) (mo : CryptoGames.SM.Construction.Mode)
    (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar)
    (hqep : qep ≤ 4096 * q + 100000000)
    (hhk : HooksSizeBounded ((q + 1) * (maxForwardJumps + 1)) sS qS hk
      (80 * bits (ratchetCostBudget q qep) + 15000) 2000
      (14 * bits (ratchetCostBudget q qep) + 5000)) :
    Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1)))
      sS qS
      (CryptoGames.SM.Engine.implEC
        (Γ' := [CryptoGames.SM.Engine.esTy
          (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT,
          CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E])
        hk (q + 1) (2 + 1) qep maxForwardJumps
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy .v0 .v1) ≤
      800 * bits (ratchetCostBudget q qep) + 200000 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  have h0 := implEC_sizeW_le hk
    (80 * bits (ratchetCostBudget q qep) + 15000) 2000 (14 * bits (ratchetCostBudget q qep) + 5000)
    (q + 1) qep maxForwardJumps mo hhk
    (Γ' := [CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT,
      CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1
  simp only [exprSizeW_v0, exprSizeW_v1] at h0
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep : bits qep ≤ bits (ratchetCostBudget q qep) := bits_qep_le_ratchetCostBudget hqep
  have hbm : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hbtS : bits mo.tStar ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (mo.tL.getD 0) ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by omega)
  omega

private theorem privOutC_bit_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka TSpec} {vpT hsT : Ty S_cka}
    (B q qep : ℕ) (mo : CryptoGames.SM.Construction.Mode)
    (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ)
    (bitC : ∀ {Γ''}, Comp OO_cka I' Γ'' .bool)
    (hbit : ∀ {Γ''}, Bundles.compSizeW (Bundles.ckaOpS B) sS qS (bitC (Γ'' := Γ'')) ≤ 21)
    (hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep))
    (hbtS : bits mo.tStar ≤ bits (ratchetCostBudget q qep))
    (hbtL : bits (mo.tL.getD 0) ≤ bits (ratchetCostBudget q qep)) :
    Bundles.compSizeW (Bundles.ckaOpS B) sS qS
      (CryptoGames.SM.Engine.privOutC (O' := OO_cka) (I' := I') (vpT := vpT) (hsT := hsT)
        (q + 1) (2 + 1) mo.policy bitC
        (Γ' := [CryptoGames.SM.Engine.esTy vpT hsT, .bool])
        (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG .v0)) .v1 .v0) ≤
      20 * bits (ratchetCostBudget q qep) + 1000 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  refine (privOutC_sizeW_le (O' := OO_cka) (I' := I') (vpT := vpT) (hsT := hsT)
    (Bundles.ckaOpS B) sS qS (q + 1) mo.policy bitC
    (Γ' := [CryptoGames.SM.Engine.esTy vpT hsT, .bool])
    (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG .v0)) .v1 .v0).trans ?_
  have hpolL : mo.policy.tL = mo.tL := rfl; have hpolS : mo.policy.tStar = mo.tStar := rfl
  rw [hpolL, hpolS]
  have hs0 := hbit (Γ'' := [CryptoGames.SM.Engine.esTy vpT hsT, .bool])
  simp only [CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.esG,
    exprSizeW_fst, exprSizeW_snd, exprSizeW_v0, exprSizeW_v1, Nat.reduceAdd]; omega

theorem redCKAAuthProg_size_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redCKAAuthProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps tL t
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; obtain ⟨htL1, _⟩ := targetsL_bounds htL
  let mo : CryptoGames.SM.Construction.Mode := ⟨true, tL, t⟩
  have hbt : bits t ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by change healEpoch tL ≤ _; omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤ 10000 :=
    bind_ret_pair_unit_sizeW_le (initCKAEStateC_sizeW_le B mo (.bool false)) (by simp [exprSizeW_bool])
  have hh : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      800 * bits (ratchetCostBudget q qep) + 200000 :=
    implEC_sizeW_le_ratchet _ q qep mo ht htL1 hqep
      ((hooksCKAC_sizeBounded B B mo).mono (by dsimp [mo] at *; omega) le_rfl (by omega))
  have hf : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      20 * bits (ratchetCostBudget q qep) + 1000 :=
    authOut_ret_sizeW_le _ _ _ q qep mo ht htL1 hqep
  exact size_le_ratchetSizeBudget (C₀ := 250000) (C₁ := 900) (by decide) (by decide) (by omega)

theorem redCKAPrivProg_size_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redCKAPrivProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps tL t
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; obtain ⟨htL1, _⟩ := targetsL_bounds htL
  let mo : CryptoGames.SM.Construction.Mode := ⟨false, tL, t⟩
  have hbt : bits t ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by change healEpoch tL ≤ _; omega)
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤ 10000 :=
    samp_bind_ret_pair_unit_sizeW_le (initCKAEStateC_sizeW_le B mo .v0)
      (by simp [Bundles.ckaSampS, exprSizeW_unit, exprSizeW_v0])
  have hh : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      800 * bits (ratchetCostBudget q qep) + 200000 :=
    implEC_sizeW_le_ratchet _ q qep mo ht htL1 hqep
      ((hooksCKAC_sizeBounded B B mo).mono (by dsimp [mo] at *; omega) le_rfl (by omega))
  have hf : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      20 * bits (ratchetCostBudget q qep) + 1000 := by
    dsimp only [P, CryptoGames.SM.Construction.redCKAPrivProg]
    refine privOutC_bit_sizeW_le B q qep mo _ _ _ ?_ hbL hbt hbtL
    intro _; simp [Bundles.ckaSampS, compSizeW_sample, exprSizeW_unit]
  exact size_le_ratchetSizeBudget (C₀ := 250000) (C₁ := 900) (by decide) (by decide) (by omega)

theorem redPRNGAuthProg_size_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redPRNGAuthProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps tL t
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; obtain ⟨htL1, _⟩ := targetsL_bounds htL
  let mo : CryptoGames.SM.Construction.Mode := ⟨true, tL, t⟩
  have hbt : bits t ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by change healEpoch tL ≤ _; omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤
      10 * bits (ratchetCostBudget q qep) + 7000 := by
    dsimp only [P, CryptoGames.SM.Construction.redPRNGAuthProg]
    refine bind_ret_pair_unit_sizeW_le (initPRNGEStateC_sizeW_le B mo (.bool false)) ?_
    have hmS : mo.tStar = t := rfl; rw [hmS]; simp only [exprSizeW_bool]; omega
  have hh : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      800 * bits (ratchetCostBudget q qep) + 200000 :=
    implEC_sizeW_le_ratchet _ q qep mo ht htL1 hqep
      ((hooksPRNGC_sizeBounded B B mo).mono (by dsimp [mo] at *; omega) le_rfl (by omega))
  have hf : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      20 * bits (ratchetCostBudget q qep) + 1000 :=
    authOut_ret_sizeW_le _ _ _ q qep mo ht htL1 hqep
  exact size_le_ratchetSizeBudget (C₀ := 250000) (C₁ := 900) (by decide) (by decide) (by omega)

theorem redPRNGPrivProg_size_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redPRNGPrivProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps tL t
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; obtain ⟨htL1, _⟩ := targetsL_bounds htL
  let mo : CryptoGames.SM.Construction.Mode := ⟨false, tL, t⟩
  have hbt : bits t ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by change healEpoch tL ≤ _; omega)
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤
      10 * bits (ratchetCostBudget q qep) + 7000 := by
    dsimp only [P, CryptoGames.SM.Construction.redPRNGPrivProg]
    refine samp_bind_ret_pair_unit_sizeW_le (initPRNGEStateC_sizeW_le B mo .v0) ?_
    have hmS : mo.tStar = t := rfl; rw [hmS]; simp only [Bundles.ckaSampS, exprSizeW_unit, exprSizeW_v0]; omega
  have hh : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      800 * bits (ratchetCostBudget q qep) + 200000 :=
    implEC_sizeW_le_ratchet _ q qep mo ht htL1 hqep
      ((hooksPRNGC_sizeBounded B B mo).mono (by dsimp [mo] at *; omega) le_rfl (by omega))
  have hf : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      20 * bits (ratchetCostBudget q qep) + 1000 := by
    dsimp only [P, CryptoGames.SM.Construction.redPRNGPrivProg]
    refine privOutC_bit_sizeW_le B q qep mo _ _ _ ?_ hbL hbt hbtL
    intro _; simp [Bundles.ckaSampS, compSizeW_sample, exprSizeW_unit]
  exact size_le_ratchetSizeBudget (C₀ := 250000) (C₁ := 900) (by decide) (by decide) (by omega)

theorem redFSAuthProg_size_le (q qep j t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) t) (hj : j < q)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redFSAuthProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps j tL t
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; obtain ⟨htL1, _⟩ := targetsL_bounds htL
  let mo : CryptoGames.SM.Construction.Mode := ⟨true, tL, t⟩
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbj : bits j ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbt : bits t ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) := by
    change bits (healEpoch tL) ≤ _; exact bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤
      45 * bits (ratchetCostBudget q qep) + 15000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSAuthProg]
    refine bind_ret_pair_unit_sizeW_le (initFSEStateC_sizeW_le B (q + 1) mo j (.bool false)) ?_
    have hmS : mo.tStar = t := rfl; rw [hmS]; simp only [exprSizeW_bool]; omega
  have hh : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      800 * bits (ratchetCostBudget q qep) + 200000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSAuthProg]
    refine implEC_sizeW_le_ratchet _ q qep mo ht htL1 hqep ?_
    exact (hooksFSC_sizeBounded B (q + 1) B mo j).mono (by dsimp [mo] at *; omega) le_rfl (by omega)
  have hf : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤ 20 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSAuthProg]
    simp only [Bundles.ckaSampS, compSizeW_sample, exprSizeW_unit, Nat.reduceAdd]; omega
  refine size_le_ratchetSizeBudget (C₀ := 250000) (C₁ := 900) (by decide) (by decide) ?_; omega

theorem redFSPrivProg_size_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redFSPrivProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps tL t
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; obtain ⟨htL1, _⟩ := targetsL_bounds htL
  let mo : CryptoGames.SM.Construction.Mode := ⟨false, tL, t⟩
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hb0 : bits 0 ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbt : bits t ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) := by
    change bits (healEpoch tL) ≤ _; exact bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤
      45 * bits (ratchetCostBudget q qep) + 15000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivProg]
    refine bind_ret_pair_unit_sizeW_le (initFSEStateC_sizeW_le B (q + 1) mo 0 (.bool false)) ?_
    have hmS : mo.tStar = t := rfl; rw [hmS]; simp only [exprSizeW_bool]; omega
  have hh : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      800 * bits (ratchetCostBudget q qep) + 200000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivProg]
    refine implEC_sizeW_le_ratchet _ q qep mo ht htL1 hqep ?_
    exact (hooksFSC_sizeBounded B (q + 1) B mo 0).mono (by dsimp [mo] at *; omega) le_rfl (by omega)
  have hf : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      20 * bits (ratchetCostBudget q qep) + 1000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivProg]; rw [show (2 : ℕ) + 1 = 3 from rfl]
    have hpv := (pureEngineExprs_sizeW_le (O' := OO_cka) (Bundles.ckaOpS B)
      (vpT := @CryptoGames.SM.Construction.fsVpTy KC Γ CCoins T I KR RSt K SS RS M E)
      (hsT := @CryptoGames.SM.Construction.fsHsTy KC Γ CCoins T I KR RSt K SS RS M E)
      (q + 1) mo.policy
      (Γ' := [CryptoGames.SM.Construction.fsEsTy KC Γ CCoins T I KR RSt K SS RS M E, .bool]) .v0).2
    have hpolL : mo.policy.tL = tL := rfl; have hpolS : mo.policy.tStar = t := rfl
    rw [hpolL, hpolS] at hpv; dsimp only [mo] at hpv; simp only [exprSizeW_v0] at hpv
    simp only [Bundles.ckaSampS, compSizeW_ite, compSizeW_ret, compSizeW_sample, exprSizeW_v1,
      exprSizeW_unit, Nat.reduceAdd]; omega
  refine size_le_ratchetSizeBudget (C₀ := 250000) (C₁ := 900) (by decide) (by decide) ?_; omega

theorem redFSPrivCoinProg_size_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redFSPrivCoinProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps tL t
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; obtain ⟨htL1, _⟩ := targetsL_bounds htL
  let mo : CryptoGames.SM.Construction.Mode := ⟨false, tL, t⟩
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hb0 : bits 0 ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbt : bits t ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) := by
    change bits (healEpoch tL) ≤ _; exact bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤
      45 * bits (ratchetCostBudget q qep) + 15000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivCoinProg]
    refine bind_ret_pair_unit_sizeW_le (initFSEStateC_sizeW_le B (q + 1) mo 0 (.bool false)) ?_
    have hmS : mo.tStar = t := rfl; rw [hmS]; simp only [exprSizeW_bool]; omega
  have hh : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      800 * bits (ratchetCostBudget q qep) + 200000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivCoinProg]
    refine implEC_sizeW_le_ratchet _ q qep mo ht htL1 hqep ?_
    exact (hooksFSC_sizeBounded B (q + 1) B mo 0).mono (by dsimp [mo] at *; omega) le_rfl (by omega)
  have hf : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤ 20 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivCoinProg]
    simp only [Bundles.ckaSampS, compSizeW_sample, exprSizeW_unit, Nat.reduceAdd]; omega
  refine size_le_ratchetSizeBudget (C₀ := 250000) (C₁ := 900) (by decide) (by decide) ?_; omega

section Stage2Parts

set_option linter.unusedSimpArgs false

open _root_.ReductionDsl (bits_le_succ)
open Computational.Proofs.GameHop.ReductionDsl.CostUB (compCostUB exprCostUB compCost_le_costUB
  exprCost_le_costUB)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded HooksCostBounded.mono
  hooksCKAC_costBounded hooksPRNGC_costBounded
  initCKAEStateC_cost_le initPRNGEStateC_cost_le privOutC_cost_le authOutE_cost_le implEC_cost_le
  cGsB_cost esG_cost esH_cost fig8StepBound)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (HooksExcessBounded HooksExcessBounded.mono
  exprExcessUB hooksCKAC_excessBounded hooksPRNGC_excessBounded
  initCKAEStateC_excessUB_le initPRNGEStateC_excessUB_le privOutC_excessUB_le
  pureEngineExprs_excessUB implEC_excessUB_le
  exprExcessUB_v2 exprExcessUB_v3 exprExcessUB_v4 exprExcessUB_v5 exprExcessUB_v6 exprExcessUB_v7
  exprExcessUB_var exprExcessUB_unit exprExcessUB_bool exprExcessUB_nat exprExcessUB_modK exprExcessUB_lt
  exprExcessUB_eqN exprExcessUB_and exprExcessUB_pair exprExcessUB_inl exprExcessUB_inr
  exprExcessUB_none exprExcessUB_some exprExcessUB_caseOpt exprExcessUB_caseSum
  exprExcessUB_letE exprExcessUB_op exprExcessUB_tconst exprExcessUB_tget exprExcessUB_tset
  compExcessUB_bind compExcessUB_ite compExcessUB_caseOpt compExcessUB_caseSum
  compExcessUB_sample compExcessUB_query)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (implEC_compCostW_le_fig8AtomicStepBound)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (bits_one exprSizeW_v2 exprSizeW_v3
  exprSizeW_v4 exprSizeW_v5 exprSizeW_v6 exprSizeW_v7 exprSizeW_var exprSizeW_nat exprSizeW_modK exprSizeW_lt
  exprSizeW_eqN exprSizeW_and exprSizeW_inl exprSizeW_inr exprSizeW_none exprSizeW_some
  exprSizeW_caseOpt exprSizeW_caseSum exprSizeW_letE exprSizeW_op exprSizeW_tconst exprSizeW_tget exprSizeW_tset
  compSizeW_caseOpt compSizeW_caseSum compSizeW_query)

private theorem cost_bind_ret_le_costUB {S' : Sig} {O' : Ops S'} {ι : Type} {TSpec : OracleSpec ι}
    {I' : Iface S' TSpec} {Γ' : List (Ty S')} {t u : Ty S'}
    (e : Expr O' Γ' t) (k : Comp O' I' (t :: Γ') u) :
    (Comp.bind (.ret e) k).cost ≤ e.cost + compCostUB k + 2 := by
  have hk := compCost_le_costUB k; simp only [Comp.cost]; omega

private theorem ret_pair_letE_cost_le_costUB {S' : Sig} {O' : Ops S'} {ι : Type} {TSpec : OracleSpec ι}
    {I' : Iface S' TSpec} {Γ' : List (Ty S')} {t u v : Ty S'}
    (e : Expr O' Γ' t) (k : Expr O' (t :: Γ') u) (r : Expr O' Γ' v) :
    (Comp.ret (I := I') (.pair (.letE e k) r)).cost ≤ e.cost + r.cost + exprCostUB k + 3 := by
  have hk := exprCost_le_costUB k; simp only [Comp.cost, Expr.cost]; omega

private theorem init_finish_le_step {q qep k1 k2 a1 a2 b1 b2 x y : ℕ}
    (hx : x ≤ k1 * bits qep + a1 * (q + 1) + b1) (hy : y ≤ k2 * bits qep + a2 * (q + 1) + b2)
    (hk : k1 + k2 ≤ 200) (ha : a1 + a2 ≤ 15000) (hb : b1 + b2 + 100000 ≤ 25000000) :
    x + y + 100000 ≤ fig8AtomicStepBound q qep :=
  (Nat.add_le_add (Nat.add_le_add hx hy) le_rfl).trans <|
    (le_of_eq (by ring)).trans (linear_le_fig8AtomicStepBound hk ha hb)

private theorem hooksCKAUC_costBounded (B : ℕ) (mo : CryptoGames.SM.Construction.Mode) :
    HooksCostBounded (ckas! CryptoGames.SM.Construction.hooksCKAUC B 1 mo)
      (3 * bits mo.tH + 3 * bits mo.tStar + (B + 1) + 1200) where
  startSend_le h ctx p t γv σ r := by
    have htH1 := bits_succ_le mo.tH
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub! using [htH1]
  startRecv_le h ctx p t γv σ tn := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  fsSend_le h ctx p t ss hdr m pair := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  fsRecv_le h ctx p t rs hdr e rec_ := by
    have hB := bits_le_succ B
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub! using [hB]
  commit_le h ctx p old new := by
    have htH1 := bits_succ_le mo.tH
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub! using [htH1]
  reveal_le h ctx p vp := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!

private theorem hooksCKAUC_excessBounded (B0 B : ℕ) (mo : CryptoGames.SM.Construction.Mode) :
    HooksExcessBounded B0 ckaSampC ckaQueryC
      (ckas! CryptoGames.SM.Construction.hooksCKAUC B 1 mo)
      3000 380000 (20 * B0 + 3 * bits B + 2710000) where
  startSend_le h ctx p t γv σ r := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  startRecv_le h ctx p t γv σ tn := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  fsSend_le h ctx p t ss hdr m pair := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  fsRecv_le h ctx p t rs hdr e rec_ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  commit_le h ctx p old new := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  reveal_le h ctx p vp := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!

private theorem hooksCKAUC_sizeBounded (B0 B : ℕ) (mo : CryptoGames.SM.Construction.Mode) :
    HooksSizeBounded B0 Bundles.ckaSampS Bundles.ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksCKAUC B 1 mo)
      (5 * bits mo.tH + 10 * bits mo.tStar + 6000) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le h ctx p t γv σ r := by
    have htH1 := bits_succ_le mo.tH
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub! using [htH1]
  startRecv_le h ctx p t γv σ tn := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  fsSend_le h ctx p t ss hdr m pair := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  fsRecv_le h ctx p t rs hdr e rec_ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!
  commit_le h ctx p old new := by
    have htH1 := bits_succ_le mo.tH
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub! using [htH1]
  reveal_le h ctx p vp := by
    dsimp only [CryptoGames.SM.Construction.hooksCKAUC]; rdsl_ub!

theorem redCKAPrivUProg_parts_le (q qep i : ℕ) (tL : Option ℕ)
    (hi : i < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redCKAPrivUProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B 1 qep maxForwardJumps tL i
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.init +
        compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P; obtain ⟨htL1, htL2⟩ := targetsL_bounds htL
  let mo : CryptoGames.SM.Construction.Mode := ⟨false, tL, i⟩
  let II := CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
  have ht_bits := bits_le_bits_qep_add (x := i) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have htH_bits := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  have hhkC := (ckas! hooksCKAUC_costBounded B mo).mono (H' := 320 * L + 10 * bits qep + B + 2500)
    (by dsimp [mo, CryptoGames.SM.Construction.Mode.tH] at *; omega)
  have hhkE := (ckas! hooksCKAUC_excessBounded B B mo).mono
    (Ho' := 300 * L + 250000) (Hs' := 2000000) (Hr' := 500 * L + 40 * B + 6 * bits B + 5700000)
    (by omega) (by decide) (by omega)
  have hsmp : II.smp.sCost CryptoGames.CKA.CKASamp.bit = 1 := rfl
  refine ⟨?_, ?_⟩
  · have hiW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.init ≤ 0 * bits qep + 0 * (q + 1) + 2600 := by
      dsimp only [P, CryptoGames.SM.Construction.redCKAPrivUProg]
      have hiC0 := ckas! initCKAEStateC_cost_le mo (Γ' := [.bool, .unit]) .v0
      have hiE0 := ckas! initCKAEStateC_excessUB_le B mo (Γ' := [.bool, .unit]) .v0
      dsimp only [mo] at hiC0 hiE0
      refine compCostW_le_of_parts (a := 560) (b := 1750) ?_ ?_ (by simp)
      · rdsl_ub! keeping [CryptoGames.SM.Construction.initCKAEStateC] using [hiC0]
      · rdsl_ub! keeping [CryptoGames.SM.Construction.initCKAEStateC] using [hiE0]
    have hfW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish ≤ 5 * bits qep + 100 * (q + 1) + 1000 := by
      dsimp only [P, CryptoGames.SM.Construction.redCKAPrivUProg]; rw [show (2 : ℕ) + 1 = 3 from rfl]
      have hfC0 := privOutC_cost_le (O' := OO_cka) (I' := II)
        (vpT := @CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
        (hsT := @CryptoGames.SM.Construction.ckaUHsTy KC Γ CCoins T I KR RSt K SS RS M E)
        L mo.policy (fun {Γ''} => @Comp.sample _ _ _ OO_cka II Γ'' CryptoGames.CKA.CKASamp.bit .unit)
        (Γ' := [CryptoGames.SM.Construction.ckaUEsTy, .bool])
        (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG .v0)) .v1 .v0
      have hfE0 := privOutC_excessUB_le (O' := OO_cka) (I' := II) (ckaOpC B) ckaSampC ckaQueryC
        (vpT := @CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
        (hsT := @CryptoGames.SM.Construction.ckaUHsTy KC Γ CCoins T I KR RSt K SS RS M E)
        L mo.policy (fun {Γ''} => @Comp.sample _ _ _ OO_cka II Γ'' CryptoGames.CKA.CKASamp.bit .unit)
        (Γ' := [CryptoGames.SM.Construction.ckaUEsTy, .bool])
        (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG .v0)) .v1 .v0
      dsimp only [mo] at hfE0
      refine compCostW_le_of_parts
        (a := 2 * (bits (tL.getD 0) + 3) + 2 * bits i + 50 * L + 260) (b := 250) ?_ ?_ (by omega)
      · exact hfC0.trans (by
          simp only [cGsB_cost, esG_cost, v0_cost, v1_cost, Comp.cost, Expr.cost, hsmp]
          dsimp only [mo, CryptoGames.SM.Construction.Mode.policy]; omega)
      · exact hfE0.trans (by
          simp only [CryptoGames.SM.Engine.cGsB, CryptoGames.SM.Engine.esG, compExcessUB_sample,
            exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_v0, exprExcessUB_v1,
            exprExcessUB_unit, ckaSampC]; decide)
    exact init_finish_le_step hiW hfW (by decide) (by decide) (by decide)
  · dsimp only [P, L, B, CryptoGames.SM.Construction.redCKAPrivUProg]
    exact implEC_compCostW_le_fig8AtomicStepBound _ q qep mo hi htL1 hhkC hhkE

private theorem redCKAPrivUProg_size_le (q qep i : ℕ) (tL : Option ℕ)
    (hi : i < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redCKAPrivUProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps tL i
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; obtain ⟨htL1, _⟩ := targetsL_bounds htL
  let mo : CryptoGames.SM.Construction.Mode := ⟨false, tL, i⟩
  have hbi : bits i ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits mo.tH ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by change healEpoch tL ≤ _; omega)
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hiS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤ 10000 := by
    dsimp only [P, CryptoGames.SM.Construction.redCKAPrivUProg]
    have h0 := ckas! initCKAEStateC_sizeW_le B mo (Γ' := [.bool, .unit]) .v0
    dsimp only [mo] at h0
    rdsl_ub! keeping [CryptoGames.SM.Construction.initCKAEStateC] using [h0]
  have hhS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      800 * bits (ratchetCostBudget q qep) + 200000 :=
    implEC_sizeW_le_ratchet _ q qep mo hi htL1 hqep
      ((hooksCKAUC_sizeBounded B B mo).mono (by dsimp [mo, CryptoGames.SM.Construction.Mode.tH] at *; omega) le_rfl (by omega))
  have hfS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      20 * bits (ratchetCostBudget q qep) + 1000 := by
    dsimp only [P, CryptoGames.SM.Construction.redCKAPrivUProg]
    refine privOutC_bit_sizeW_le B q qep mo _ _ _ ?_ hbL hbi hbtL
    intro _; simp [Bundles.ckaSampS, compSizeW_sample, exprSizeW_unit]
  exact size_le_ratchetSizeBudget (C₀ := 250000) (C₁ := 900) (by decide) (by decide) (by omega)

private theorem redCKAPrivUProg_totalQueries_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i q : ℕ) :
    (CryptoGames.SM.Construction.redCKAPrivUProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL i).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  simp [CostedReduction.totalQueries, CryptoGames.SM.Construction.redCKAPrivUProg,
    CryptoGames.SM.Construction.initCKAEStateC_queries, CryptoGames.SM.Engine.privOutC,
    CryptoGames.SM.Engine.implEC, CryptoGames.SM.Engine.transmitEC, CryptoGames.SM.Engine.challEC,
    CryptoGames.SM.Engine.deliverEC, CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.corrEC,
    CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.vSendStep1C,
    CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.vRecvStep1C,
    CryptoGames.SM.Engine.commitEC, CryptoGames.SM.Construction.hooksCKAUC,
    CryptoGames.SM.Construction.ckaStartSendUC, Comp.queries, Nat.mul_comm]









set_option maxRecDepth 100000 in
private theorem implEC_any_compCostW_le_qep {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep : ℕ)
    (mo : CryptoGames.SM.Construction.Mode)
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (qe : Expr OO_cka Γ' (CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (hesC : es.cost ≤ 10) (hqeC : qe.cost ≤ 10)
    (hesE : exprExcessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) es = 0)
    (hqeE : exprExcessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) qe = 0)
    (htStar : mo.tStar < qep + 2)
    (htL : mo.tL.getD 0 < qep + 2)
    (hhkC : HooksCostBounded hk
      (let L := q + 1
       let B := (q + 1) * (maxForwardJumps + 1)
       320 * L + 10 * bits qep + B + 2500))
    (hhkE : HooksExcessBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk
      (300 * (q + 1) + 250000) 2000000
      (500 * (q + 1) + 40 * ((q + 1) * (maxForwardJumps + 1)) +
        6 * bits ((q + 1) * (maxForwardJumps + 1)) + 5700000)) :
    compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
      (CryptoGames.SM.Engine.implEC hk (q + 1) (2 + 1) qep maxForwardJumps
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es qe) + 500000 ≤
      fig8AtomicStepBound q qep := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  have hmfj : maxForwardJumps = 25000 := rfl
  have htStar_bits := bits_le_bits_qep_add (x := mo.tStar) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := mo.tL.getD 0) (qep := qep) (by omega)
  have hC :
      (CryptoGames.SM.Engine.implEC hk (q + 1) 3 qep maxForwardJumps
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es qe).cost ≤
        fig8StepBound q qep + 200 := by
    have himpl := implEC_cost_le hk (320 * L + 10 * bits qep + B + 2500)
      L qep maxForwardJumps mo hhkC es qe
    have hmul : L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) ≤ L * (3 * bits qep + 60) :=
      Nat.mul_le_mul_left L (by omega)
    dsimp only [L, B, fig8StepBound] at himpl hmul ⊢
    omega
  have hE := implEC_excessUB_le hk
    (300 * (q + 1) + 250000) 2000000
    (500 * (q + 1) + 40 * ((q + 1) * (maxForwardJumps + 1)) +
      6 * bits ((q + 1) * (maxForwardJumps + 1)) + 5700000)
    (q + 1) qep maxForwardJumps mo hhkE es qe
  have hW := compCostW_le_cost_add_excessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (CryptoGames.SM.Engine.implEC hk (q + 1) 3 qep maxForwardJumps
      (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es qe)
  have hbB := bits_le_add_one ((q + 1) * (maxForwardJumps + 1))
  rw [hesE, hqeE] at hE
  unfold fig8StepBound at hC
  unfold fig8AtomicStepBound
  dsimp only at hC ⊢
  generalize bits ((q + 1) * (maxForwardJumps + 1)) = bB at hE hbB
  generalize (q + 1) * (maxForwardJumps + 1) = B' at hE hbB hC hW ⊢
  omega

private theorem implEC_any_sizeW_le_qep {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (hk : CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (q qep : ℕ) (mo : CryptoGames.SM.Construction.Mode)
    (es : Expr OO_cka Γ' (CryptoGames.SM.Engine.esTy
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (qe : Expr OO_cka Γ' (CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (hesS : Bundles.exprSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) es ≤ 10)
    (hqeS : Bundles.exprSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) qe ≤ 10)
    (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000)
    (hhk : HooksSizeBounded ((q + 1) * (maxForwardJumps + 1)) sS qS hk
      (80 * bits (ratchetCostBudget q qep) + 15000) 2000
      (14 * bits (ratchetCostBudget q qep) + 5000)) :
    Bundles.compSizeW (Bundles.ckaOpS ((q + 1) * (maxForwardJumps + 1))) sS qS
      (CryptoGames.SM.Engine.implEC hk (q + 1) (2 + 1) qep maxForwardJumps
        (CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es qe) ≤
      800 * bits (ratchetCostBudget q qep) + 200200 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  have h0 := implEC_sizeW_le hk
    (80 * bits (ratchetCostBudget q qep) + 15000) 2000 (14 * bits (ratchetCostBudget q qep) + 5000)
    (q + 1) qep maxForwardJumps mo hhk es qe
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep : bits qep ≤ bits (ratchetCostBudget q qep) := bits_qep_le_ratchetCostBudget hqep
  have hbm : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hbtS : bits mo.tStar ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtL : bits (mo.tL.getD 0) ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by omega)
  omega






private theorem hooksCKABucketC_costWBounded (B0 B : ℕ) (tL : Option ℕ) :
    CostWEngine.HooksCostWBounded B0 ckaSampC ckaQueryC
      (ckas! CryptoGames.SM.Construction.hooksCKABucketC B 1 tL)
      (3 * bits (healEpoch tL) + 3 * bits (tL.getD 0) + 2000) 380500
      (20 * B0 + 3 * bits B + 2710500) (3 * bits (healEpoch tL) + 2000) 1500 where
  startSend_le h ctx p t γv σ r := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketC]
    have htH1 := bits_succ_le (healEpoch tL)
    rdsl_ub_step!; dsimp only [CryptoGames.SM.Construction.Mode.tH]; omega
  startRecv_le h ctx p t γv σ tn := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit]
      using [CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  fsSend_le h ctx p t ss hdr m pair := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketC]; rdsl_ub!
  fsRecv_le h ctx p t rs hdr e rec_ := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketC]; rdsl_ub!
  commit_le h ctx p old new := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketC]
    have htH1 := bits_succ_le (healEpoch tL)
    rdsl_ub_step!; dsimp only [CryptoGames.SM.Construction.Mode.tH]; omega
  reveal_le h ctx p vp := by
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketC]; rdsl_ub!

private theorem hooksCKABucketC_sizeBounded (B0 B : ℕ) (tL : Option ℕ) :
    HooksSizeBounded B0 Bundles.ckaSampS Bundles.ckaQueryS
      (ckas! CryptoGames.SM.Construction.hooksCKABucketC B 1 tL)
      (5 * bits (healEpoch tL) + 5 * bits (tL.getD 0) + 6000) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le h ctx p t γv σ r :=
    ((hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).startSend_le h ctx p t γv σ r).trans (by
      dsimp [CryptoGames.SM.Construction.Mode.tH]; omega)
  startRecv_le h ctx p t γv σ tn := by
    have hopt : ∀ {Γ'}, Bundles.exprSizeW (Bundles.ckaOpS B0)
        (CryptoGames.SM.Engine.optNatLit (O' := OO_cka) (Γ' := Γ') tL) ≤ bits (tL.getD 0) + 4 := by
      intro Γ'; cases tL <;> (simp [CryptoGames.SM.Engine.optNatLit, Bundles.exprSizeW]; try omega)
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketC]
    rdsl_ub! keeping [CryptoGames.SM.Engine.optNatLit] using [hopt]
  fsSend_le := (hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).fsSend_le
  fsRecv_le := (hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).fsRecv_le
  commit_le h ctx p old new :=
    ((hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).commit_le h ctx p old new).trans (by
      dsimp [CryptoGames.SM.Construction.Mode.tH]; omega)
  reveal_le h ctx p vp :=
    ((hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).reveal_le h ctx p vp).trans (by
      dsimp [CryptoGames.SM.Construction.Mode.tH]; omega)

theorem redCKAAuthBucketProg_parts_le (q qep : ℕ) (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) (qep + 1)) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redCKAAuthBucketProg (ckaInitA := ckaInitA)
      (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps tL
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.init +
      compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish + 100000 ≤
        fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle + 200000 ≤
      fig8AtomicStepBound q qep := by
  intro B P
  let L := q + 1
  obtain ⟨htL1, htL2⟩ := targetsL_bounds htL
  have hbtL : bits (tL.getD 0) ≤ bits qep + 4 :=
    (bits_mono htL1).trans ((bits_succ_le qep).trans (by omega))
  have hbtH : bits (healEpoch tL) ≤ bits qep + 4 :=
    (bits_mono htL2).trans ((bits_succ_le qep).trans (by omega))
  let vpT := @CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E
  constructor
  · have hiC0 := ckas! initCKAEStateC_cost_le ⟨true, tL, 0⟩ (Γ' := [.unit]) (.bool false)
    have hiE0 := ckas! initCKAEStateC_excessUB_le B ⟨true, tL, 0⟩ (Γ' := [.unit]) (.bool false)
    have hiW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.init ≤ 0 * bits qep + 0 * (q + 1) + 5000 := by
      dsimp only [P, CryptoGames.SM.Construction.redCKAAuthBucketProg]
      refine compCostW_le_of_parts (a := 800) (b := 2200) ?_ ?_ (by omega)
      · rdsl_ub! keeping [CryptoGames.SM.Construction.initCKAEStateC] using [hiC0]
      · rdsl_ub! keeping [CryptoGames.SM.Construction.initCKAEStateC] using [hiE0]
    have hfW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish ≤ 2 * bits qep + 200 * (q + 1) + 600 := by
      dsimp only [P, CryptoGames.SM.Construction.redCKAAuthBucketProg]
      rdsl_ub! keeping [CryptoGames.SM.Engine.cAuthOKE, CryptoGames.SM.Engine.optNatLit]
        using [CostWEngine.cAuthOKE3_costW_le (vpT := vpT) B (q + 1),
          CostWEngine.optNatLit_costW_le (O' := OO_cka) (ckaOpC B) tL]
    exact init_finish_le_step hiW hfW (by decide) (by decide) (by decide)
  · have hhkW := ckas! hooksCKABucketC_costWBounded B B tL
    have hrv := @hhkW.reveal_le
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketC] at hrv
    have hmfj : bits maxForwardJumps ≤ 20 := by decide
    have hbB := bits_le_succ B
    have h1 : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
    have h2 : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
    have hhW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle ≤
        20 * B + 3 * bits B + 7000 * L + 20 * bits qep + 3000000 := by
      dsimp only [P, CryptoGames.SM.Construction.redCKAAuthBucketProg]
      rdsl_ub_step! keeping [CryptoGames.SM.Engine.cEpMgmtE, CryptoGames.SM.Engine.vSendC,
          CryptoGames.SM.Engine.cRecordE, CryptoGames.SM.Engine.deliverEC,
          CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.cCorrAllowedE,
          CryptoGames.SM.Engine.cAfterCorrE, CryptoGames.SM.Construction.ckaRevealC]
        using [CostWEngine.cEpMgmtE3_costW_le (vpT := vpT) B qep,
          CostWEngine.vSendC_costW_le _ hhkW,
          CostWEngine.cRecordE3_costW_le (vpT := vpT) B (q + 1),
          CostWEngine.deliverEC_bucket_costW_le _ (q + 1) maxForwardJumps tL hhkW,
          CostWEngine.injectEC_bucket_costW_le _ (q + 1) qep tL hhkW,
          CostWEngine.cCorrAllowedE_costW_le (vpT := vpT) B (q + 1),
          CostWEngine.cAfterCorrE_costW_le (vpT := vpT) B (q + 1), hrv]
      simp only [h1, h2, max_le_iff]; repeat' constructor <;> omega
    unfold fig8AtomicStepBound
    dsimp only [L, B] at hhW hbB ⊢
    generalize (q + 1) * (maxForwardJumps + 1) = B' at hhW hbB ⊢
    omega

private theorem redCKAAuthBucketProg_size_le (q qep : ℕ) (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) (qep + 1))
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redCKAAuthBucketProg (ckaInitA := ckaInitA)
      (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) (q + 1) B 1 qep maxForwardJumps tL
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  let L := q + 1
  obtain ⟨htL1, htL2⟩ := targetsL_bounds htL
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbqep : bits qep ≤ bits (ratchetCostBudget q qep) := bits_qep_le_ratchetCostBudget hqep
  have hbm : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hbtL : bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbtH : bits (healEpoch tL) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  let vpT := @CryptoGames.SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E
  have hiS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤ 8500 := by
    dsimp only [P, CryptoGames.SM.Construction.redCKAAuthBucketProg]
    have h0 := ckas! initCKAEStateC_sizeW_le B ⟨true, tL, 0⟩ (Γ' := [.unit]) (.bool false)
    rdsl_ub! keeping [CryptoGames.SM.Construction.initCKAEStateC] using [h0]
  have hfS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      50 * bits (ratchetCostBudget q qep) + 2000 := by
    have hopt : ∀ {Γ'}, Bundles.exprSizeW (Bundles.ckaOpS B)
        (CryptoGames.SM.Engine.optNatLit (O' := OO_cka) (Γ' := Γ') tL) ≤ bits (tL.getD 0) + 4 := by
      intro Γ'; cases tL <;> (simp [CryptoGames.SM.Engine.optNatLit, Bundles.exprSizeW]; try omega)
    dsimp only [P, CryptoGames.SM.Construction.redCKAAuthBucketProg]
    rdsl_ub! keeping [CryptoGames.SM.Engine.cAuthOKE, CryptoGames.SM.Engine.optNatLit]
      using [CostWEngine.cAuthOKE3_sizeW_le (vpT := vpT) B (q + 1), hopt]
  have hhS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤
      900 * bits (ratchetCostBudget q qep) + 250000 := by
    let Ho := 80 * bits (ratchetCostBudget q qep) + 15000
    let Hs := 2000
    let Hr := 14 * bits (ratchetCostBudget q qep) + 5000
    have hhkS : HooksSizeBounded B Bundles.ckaSampS Bundles.ckaQueryS
        (ckas! CryptoGames.SM.Construction.hooksCKABucketC B 1 tL) Ho Hs Hr :=
      (hooksCKABucketC_sizeBounded B B tL).mono (by dsimp [Ho]; omega) le_rfl (by dsimp [Hr]; omega)
    have hrv := @hhkS.reveal_le
    dsimp only [CryptoGames.SM.Construction.hooksCKABucketC] at hrv
    dsimp only [P, CryptoGames.SM.Construction.redCKAAuthBucketProg]
    rdsl_ub! keeping [CryptoGames.SM.Engine.cEpMgmtE, CryptoGames.SM.Engine.vSendC,
        CryptoGames.SM.Engine.cRecordE, CryptoGames.SM.Engine.deliverEC,
        CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.cCorrAllowedE,
        CryptoGames.SM.Engine.cAfterCorrE, CryptoGames.SM.Construction.ckaRevealC]
      using [CostWEngine.cEpMgmtE3_sizeW_le (vpT := vpT) B qep,
        vSendC_sizeW_le _ Ho Hs Hr hhkS,
        CostWEngine.cRecordE3_sizeW_le (vpT := vpT) B (q + 1),
        CostWEngine.deliverEC_bucket_sizeW_le _ Ho Ho Hs Hr (q + 1) maxForwardJumps tL
          (CostWEngine.HooksSizeBounded.strip_sr hhkS (by dsimp [Ho]; omega))
          (CostWEngine.HooksSizeBounded.strip_cm hhkS (by dsimp [Ho]; omega)),
        CostWEngine.injectEC_bucket_sizeW_le _ Ho Ho Hs Hr (q + 1) qep tL
          (CostWEngine.HooksSizeBounded.strip_sr hhkS (by dsimp [Ho]; omega))
          (CostWEngine.HooksSizeBounded.strip_cm hhkS (by dsimp [Ho]; omega)),
        CostWEngine.cCorrAllowedE_sizeW_le (vpT := vpT) B (q + 1),
        CostWEngine.cAfterCorrE_sizeW_le (vpT := vpT) B (q + 1), hrv]
  exact size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1000) (by decide) (by decide) (by omega)

private theorem redCKAAuthBucketProg_totalQueries_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (q : ℕ) :
    (CryptoGames.SM.Construction.redCKAAuthBucketProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  simp only [CostedReduction.totalQueries, CryptoGames.SM.Construction.redCKAAuthBucketProg,
    CryptoGames.SM.Construction.initCKAEStateC_queries, CryptoGames.SM.Engine.deliverEC,
    CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.vSendStep1C,
    CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.vRecvStep1C, CryptoGames.SM.Engine.commitEC,
    CryptoGames.SM.Construction.hooksCKABucketC, CryptoGames.SM.Construction.ckaStartSendC,
    CryptoGames.SM.Construction.ckaFsSendC, CryptoGames.SM.Construction.ckaFsRecvC,
    CryptoGames.SM.Construction.ckaCommitC, CryptoGames.SM.Construction.ckaRevealC,
    Comp.queries, zero_add, add_zero, max_self, Nat.zero_max, Nat.max_zero, Nat.reduceAdd]
  have hm21 : max 2 1 = 2 := rfl
  have hm12 : max 1 2 = 2 := rfl
  simp only [hm21, hm12, max_self]; omega

end Stage2Parts

section FSPrivUniParts

set_option linter.unusedSimpArgs false

open _root_.ReductionDsl (bits_le_succ)
open Computational.Proofs.GameHop.ReductionDsl.CostUB (compCostUB exprCostUB compCost_le_costUB
  exprCost_le_costUB)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded HooksCostBounded.mono
  hooksFSC_costBounded_linear initFSEStateC_cost_le implEC_cost_le
  pGet_cost cGsEpoch_cost cGsSt_cost esG_cost esH_cost fig8StepBound)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (HooksExcessBounded HooksExcessBounded.mono
  exprExcessUB hooksFSC_excessBounded initFSEStateC_excessUB_le corrDoomE_excessUB
  implEC_excessUB_le
  exprExcessUB_v2 exprExcessUB_v3 exprExcessUB_v4 exprExcessUB_var
  exprExcessUB_unit exprExcessUB_bool exprExcessUB_nat exprExcessUB_lt
  exprExcessUB_eqN exprExcessUB_and exprExcessUB_pair exprExcessUB_inl exprExcessUB_inr
  exprExcessUB_none exprExcessUB_some exprExcessUB_caseOpt exprExcessUB_caseSum
  exprExcessUB_letE exprExcessUB_op exprExcessUB_tget exprExcessUB_tset
  compExcessUB_bind compExcessUB_ite compExcessUB_caseOpt compExcessUB_caseSum
  compExcessUB_sample compExcessUB_query)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded.mono
  bits_one bits_two bits_three bits_four corrDoomE_sizeW_le optNatLit_sizeW
  compSizeW_caseOpt compSizeW_caseSum compSizeW_query
  exprSizeW_v2 exprSizeW_v3 exprSizeW_v4 exprSizeW_v5 exprSizeW_v6 exprSizeW_v7
  exprSizeW_var exprSizeW_nat exprSizeW_none exprSizeW_nil exprSizeW_add exprSizeW_sub
  exprSizeW_mulK exprSizeW_divK exprSizeW_modK exprSizeW_lt exprSizeW_eqN exprSizeW_and
  exprSizeW_inl exprSizeW_inr exprSizeW_some exprSizeW_caseOpt exprSizeW_caseSum
  exprSizeW_letE exprSizeW_op exprSizeW_cons exprSizeW_len exprSizeW_take
  exprSizeW_appendL exprSizeW_findB exprSizeW_anyB exprSizeW_mapB exprSizeW_foldrB
  exprSizeW_tconst exprSizeW_tget exprSizeW_tset)

private theorem implUniEC_compCostW_le (q qep i : ℕ) (hi : i < qep + 2) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let esT := CryptoGames.SM.Construction.fsEsTy KC Γ CCoins T I KR RSt K SS RS M E
    let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
    compCostW (ckaOpC B) ckaSampC fsQueryC
      (ckas! CryptoGames.SM.Construction.implUniEC L B 1 qep maxForwardJumps i
        (Γ' := [esT, smqT]) .v0 .v1) + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B esT smqT
  let mo : CryptoGames.SM.Construction.Mode := ⟨false, none, i⟩
  let mo_pol : CryptoGames.SM.Construction.Mode :=
    ⟨false, if 2 + 1 ≤ i then some (i - (2 + 1)) else none, i⟩
  have hmfj : maxForwardJumps = 25000 := rfl
  have hi_bits := bits_le_bits_qep_add (x := i) (qep := qep) (by omega)
  have hhkC := (ckas! hooksFSC_costBounded_linear L B mo 0).mono
    (H' := 320 * L + 10 * bits qep + B + 2500)
    (by dsimp [mo, CryptoGames.SM.Construction.Mode.tH, healEpoch] at *; omega)
  have hhkE := (ckas! hooksFSC_excessBounded B L B mo 0).mono
    (Ho' := 300 * L + 250000) (Hs' := 2000000)
    (Hr' := 500 * L + 40 * B + 6 * bits B + 5700000) (by omega) (by decide) (by omega)
  have htL_pol : mo_pol.tL.getD 0 < qep + 2 := by
    dsimp only [mo_pol]; split_ifs <;> (simp; try omega)
  have h500 := implEC_any_compCostW_le_qep (ckas! CryptoGames.SM.Construction.hooksFSC L B 1 mo 0)
    q qep mo_pol (Γ' := [esT, smqT]) .v0 .v1
    (by simp [Expr.cost, v0_cost]) (by simp [Expr.cost, v1_cost])
    (by simp [exprExcessUB_v0]) (by simp [exprExcessUB_v1]) hi htL_pol hhkC hhkE
  dsimp only [CryptoGames.SM.Construction.implUniEC]
  exact (Nat.add_le_add_left (by decide : 200000 ≤ 500000) _).trans h500

private theorem implUniEC_sizeW_le (q qep i : ℕ) (hi : i < qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let esT := CryptoGames.SM.Construction.fsEsTy KC Γ CCoins T I KR RSt K SS RS M E
    let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS
      (ckas! CryptoGames.SM.Construction.implUniEC L B 1 qep maxForwardJumps i
        (Γ' := [esT, smqT]) .v0 .v1) ≤
      960 * bits (ratchetCostBudget q qep) + 240000 := by
  intro L B esT smqT
  let mo : CryptoGames.SM.Construction.Mode := ⟨false, none, i⟩
  let mo_pol : CryptoGames.SM.Construction.Mode :=
    ⟨false, if 2 + 1 ≤ i then some (i - (2 + 1)) else none, i⟩
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hb0 : bits 0 ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbi : bits i ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hhkS := (ckas! hooksFSC_sizeBounded B L B mo 0).mono
    (Ho' := 80 * bits (ratchetCostBudget q qep) + 15000) (Hs' := 2000)
    (Hr' := 14 * bits (ratchetCostBudget q qep) + 5000)
    (by dsimp [mo, L, CryptoGames.SM.Construction.Mode.tH, healEpoch] at *; omega) le_rfl
    (by dsimp [L] at *; omega)
  have htL_pol : mo_pol.tL.getD 0 ≤ qep + 2 := by
    dsimp only [mo_pol]; split_ifs <;> (simp; try omega)
  exact (implEC_any_sizeW_le_qep (ckas! CryptoGames.SM.Construction.hooksFSC L B 1 mo 0)
    q qep mo_pol (Γ' := [esT, smqT]) .v0 .v1
    (by simp [exprSizeW_v0]) (by simp [exprSizeW_v1]) hi htL_pol hqep hhkS).trans (by omega)

theorem redFSPrivUniCoinProg_parts_le (q qep i : ℕ) (hi : i < qep + 2) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redFSPrivUniCoinProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B 1 qep maxForwardJumps i
    compCostW (ckaOpC B) ckaSampC fsQueryC P.init +
        compCostW (ckaOpC B) ckaSampC fsQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC fsQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep :=
  ⟨(ckas! redFSPrivCoinProg_parts_le q qep i none hi (by simp [CryptoGames.SM.admissibleLastLeakGuesses])).1,
    implUniEC_compCostW_le q qep i hi⟩

theorem redFSPrivUniProg_parts_le (q qep i : ℕ) (hi : i < qep + 2) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := CryptoGames.SM.Construction.redFSPrivUniProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B 1 qep maxForwardJumps i
    compCostW (ckaOpC B) ckaSampC fsQueryC P.init +
        compCostW (ckaOpC B) ckaSampC fsQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC fsQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P
  refine ⟨?_, implUniEC_compCostW_le q qep i hi⟩
  let mo : CryptoGames.SM.Construction.Mode := ⟨false, none, i⟩
  have hi_bits := bits_le_bits_qep_add (x := i) (qep := qep) (by omega)
  have hiW : compCostW (ckaOpC B) ckaSampC fsQueryC P.init ≤ 4 * bits qep + 500 * L + 8000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivUniProg]
    have hiC0 := ckas! initFSEStateC_cost_le L mo 0 (Γ' := [.unit]) (.bool false)
    have hiE0 := ckas! initFSEStateC_excessUB_le B L mo 0 (Γ' := [.unit]) (.bool false)
    dsimp only [mo, CryptoGames.SM.Construction.Mode.tH, healEpoch] at hiC0 hiE0
    refine compCostW_le_of_parts (a := 200 * L + 2 * bits i + 2050) (b := 200 * L + 5100) ?_ ?_ (by omega)
    · rdsl_ub! keeping [CryptoGames.SM.Construction.initFSEStateC] using [hiC0]
    · rdsl_ub! keeping [CryptoGames.SM.Construction.initFSEStateC] using [hiE0]
  have hfW : compCostW (ckaOpC B) ckaSampC fsQueryC P.finish ≤ 4 * bits qep + 100 * L + 500 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivUniProg]
    rw [show (2 : ℕ) + 1 = 3 from rfl]
    rdsl_ub!
  unfold fig8AtomicStepBound; dsimp only [L, B] at hiW hfW ⊢; omega

private theorem redFSPrivUniCoinProg_size_le (q qep i : ℕ) (hi : i < qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redFSPrivUniCoinProg (q + 1) B 1 qep maxForwardJumps i
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; let mo : CryptoGames.SM.Construction.Mode := ⟨false, none, i⟩
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hb0 : bits 0 ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbi : bits i ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hiS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤
      45 * bits (ratchetCostBudget q qep) + 15000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivUniCoinProg]
    refine bind_ret_pair_unit_sizeW_le (initFSEStateC_sizeW_le B (q + 1) mo 0 (.bool false)) ?_
    have hmS : mo.tStar = i := rfl
    have hmH : mo.tH = 0 := rfl
    rw [hmS, hmH]; simp only [exprSizeW_bool]; omega
  have hhS := ckas! implUniEC_sizeW_le q qep i hi hqep
  change Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤ _ at hhS
  have hfS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤ 20 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivUniCoinProg]; rdsl_ub!
  exact size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) (by omega)

private theorem redFSPrivUniProg_size_le (q qep i : ℕ) (hi : i < qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! CryptoGames.SM.Construction.redFSPrivUniProg (q + 1) B 1 qep maxForwardJumps i
    Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle +
      Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P; let mo : CryptoGames.SM.Construction.Mode := ⟨false, none, i⟩
  have hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hb0 : bits 0 ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbi : bits i ≤ bits (ratchetCostBudget q qep) := bits_le_ratchetCostBudget_of_le_linear (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hiS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.init ≤
      45 * bits (ratchetCostBudget q qep) + 15000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivUniProg]
    refine bind_ret_pair_unit_sizeW_le (initFSEStateC_sizeW_le B (q + 1) mo 0 (.bool false)) ?_
    have hmS : mo.tStar = i := rfl
    have hmH : mo.tH = 0 := rfl
    rw [hmS, hmH]; simp only [exprSizeW_bool]; omega
  have hhS := ckas! implUniEC_sizeW_le q qep i hi hqep
  change Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.handle ≤ _ at hhS
  have hfS : Bundles.compSizeW (Bundles.ckaOpS B) Bundles.ckaSampS Bundles.ckaQueryS P.finish ≤
      20 * bits (ratchetCostBudget q qep) + 1000 := by
    dsimp only [P, CryptoGames.SM.Construction.redFSPrivUniProg]
    rw [show (2 : ℕ) + 1 = 3 from rfl]; rdsl_ub!
  exact size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) (by omega)

private theorem redFSPrivUniProg_totalQueries_le (L B Δcka qep maxSkip i q : ℕ) :
    (CryptoGames.SM.Construction.redFSPrivUniProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip i).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  simp [CostedReduction.totalQueries, CryptoGames.SM.Construction.redFSPrivUniProg,
    CryptoGames.SM.Construction.implUniEC,
    CryptoGames.SM.Construction.initFSEStateC_queries,
    CryptoGames.SM.Engine.implEC, CryptoGames.SM.Engine.transmitEC, CryptoGames.SM.Engine.challEC,
    CryptoGames.SM.Engine.deliverEC, CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.corrEC,
    CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.vSendStep1C,
    CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.vRecvStep1C,
    CryptoGames.SM.Engine.commitEC, CryptoGames.SM.Construction.hooksFSC,
    Comp.queries]
  omega

private theorem redFSPrivUniCoinProg_totalQueries_le (L B Δcka qep maxSkip i q : ℕ) :
    (CryptoGames.SM.Construction.redFSPrivUniCoinProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip i).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  simp [CostedReduction.totalQueries, CryptoGames.SM.Construction.redFSPrivUniCoinProg,
    CryptoGames.SM.Construction.implUniEC,
    CryptoGames.SM.Construction.initFSEStateC_queries,
    CryptoGames.SM.Engine.implEC, CryptoGames.SM.Engine.transmitEC, CryptoGames.SM.Engine.challEC,
    CryptoGames.SM.Engine.deliverEC, CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.corrEC,
    CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.vSendStep1C,
    CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.vRecvStep1C,
    CryptoGames.SM.Engine.commitEC, CryptoGames.SM.Construction.hooksFSC,
    Comp.queries]
  omega

end FSPrivUniParts

end EngineSizeParts


section EngineInstance

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem fig8RedsInst_redCKAAuth_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) (qep + 1))
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAAuth tL)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  dsimp only [Bundles.fig8RedsInst]
  exact compileCkaAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redCKAAuthBucketProg_parts_le q qep tL htL)
    (redCKAAuthBucketProg_size_le q qep tL htL hqep)
    (redCKAAuthBucketProg_totalQueries_le _ _ _ _ _ _ _)

theorem fig8RedsInst_redCKAPriv_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (i : ℕ) (hi : i < qep + 1) (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPriv tL i)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  dsimp only [Bundles.fig8RedsInst]
  exact compileCkaAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redCKAPrivProg_parts_le q qep i tL (by omega) htL)
    (redCKAPrivProg_size_le q qep i tL (by omega) htL hqep)
    (by rw [CryptoGames.SM.Construction.redCKAPrivProg_totalQueries]; omega)

theorem fig8RedsInst_redCKAPrivU_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (i : ℕ) (hi : i < qep + 1) (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPrivU tL i)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  dsimp only [Bundles.fig8RedsInst]
  exact compileCkaAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redCKAPrivUProg_parts_le q qep i tL (by omega) htL)
    (redCKAPrivUProg_size_le q qep i tL (by omega) htL hqep)
    (redCKAPrivUProg_totalQueries_le _ _ _ _ _ _ _ _)

theorem fig8RedsInst_redPRNGPriv_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (i : ℕ) (hi : i < qep + 1) (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redPRNGPriv tL i)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) := by
  dsimp only [Bundles.fig8RedsInst]
  exact compilePrngAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redPRNGPrivProg_parts_le q qep i tL (by omega) htL)
    (redPRNGPrivProg_size_le q qep i tL (by omega) htL hqep)
    (by rw [CryptoGames.SM.Construction.redPRNGPrivProg_totalQueries]; omega)

theorem fig8RedsInst_redFSPriv_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (i : ℕ) (hi : i < qep + 1)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPriv i)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  dsimp only [Bundles.fig8RedsInst]
  exact compileFsAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redFSPrivUniProg_parts_le q qep i (by omega))
    (redFSPrivUniProg_size_le q qep i (by omega) hqep)
    (redFSPrivUniProg_totalQueries_le _ _ _ _ _ _ _)

theorem fig8RedsInst_redFSPrivCoin_gRedBounded (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (i : ℕ) (hi : i < qep + 1)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPrivCoin i)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  dsimp only [Bundles.fig8RedsInst]
  exact compileFsAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redFSPrivUniCoinProg_parts_le q qep i (by omega))
    (redFSPrivUniCoinProg_size_le q qep i (by omega) hqep)
    (redFSPrivUniCoinProg_totalQueries_le _ _ _ _ _ _ _)

local instance : Inhabited Pt := ⟨0⟩

theorem fig8RedsInst_redCKAAuth_queries_stage2 (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (tL : Option ℕ)
    (A : CryptoGames.LibsignalSM.Fig8Adv Pt ℓ)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.CKA.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAAuth tL).eval
        (fun _ => A) ())
      (min (2 * q) (q + 2)) := by
  dsimp only [Bundles.fig8RedsInst]
  refine compileCkaAtomic_makesAtMostQueries ℓ Pt C Dh encPt encT idOf lam _ _ _ A ?_
  exact CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (by rintro (_ | _) <;> rfl)
    (Computational.Proofs.ReductionDsl.SM.RedCKAPotOK.redCKAAuthBucketProg_makesAtMostQueries
      (K := BitVec 256) (q + 1) ((q + 1) * (CryptoGames.LibsignalSession.maxForwardJumps + 1))
      1 qep CryptoGames.LibsignalSession.maxForwardJumps tL q A hA)

theorem fig8RedsInst_redCKAPriv_queries_stage2 (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (tL : Option ℕ) (i : ℕ)
    (A : CryptoGames.LibsignalSM.Fig8Adv Pt ℓ)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.CKA.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPriv tL i).eval
        (fun _ => A) ())
      (min (2 * q) (q + 2)) := by
  dsimp only [Bundles.fig8RedsInst]
  refine compileCkaAtomic_makesAtMostQueries ℓ Pt C Dh encPt encT idOf lam _ _ _ A ?_
  exact CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (by rintro (_ | _) <;> rfl)
    (Computational.Proofs.ReductionDsl.SM.RedCKAPotOK.redCKAPrivProg_makesAtMostQueries
      (K := BitVec 256) (q + 1) ((q + 1) * (CryptoGames.LibsignalSession.maxForwardJumps + 1))
      1 qep CryptoGames.LibsignalSession.maxForwardJumps tL i q A hA)

theorem fig8RedsInst_redCKAPrivU_queries_stage2 (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (tL : Option ℕ) (i : ℕ)
    (A : CryptoGames.LibsignalSM.Fig8Adv Pt ℓ)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.CKA.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPrivU tL i).eval
        (fun _ => A) ())
      (min (2 * q) (q + 2)) := by
  dsimp only [Bundles.fig8RedsInst]
  refine compileCkaAtomic_makesAtMostQueries ℓ Pt C Dh encPt encT idOf lam _ _ _ A ?_
  exact CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (by rintro (_ | _) <;> rfl)
    (Computational.Proofs.ReductionDsl.SM.RedCKAPotOK.redCKAPrivUProg_makesAtMostQueries
      (K := BitVec 256) (q + 1) ((q + 1) * (CryptoGames.LibsignalSession.maxForwardJumps + 1))
      1 qep CryptoGames.LibsignalSession.maxForwardJumps tL i q A hA)

theorem fig8RedsInst_redPRNGPriv_queries_stage2 (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (tL : Option ℕ) (i : ℕ)
    (A : CryptoGames.LibsignalSM.Fig8Adv Pt ℓ)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.PRFPRNG.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redPRNGPriv tL i).eval
        (fun _ => A) ())
      (min (2 + 2 * q) (min (q + 3) (2 * qep + 2))) := by
  dsimp only [Bundles.fig8RedsInst]
  refine compilePrngAtomic_makesAtMostQueries ℓ Pt C Dh encPt encT idOf lam _ _ _ A ?_
  exact CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (by rintro (_ | _) <;> rfl)
    (Computational.Proofs.ReductionDsl.SM.RedPRNGPrivQepPotOK.redPRNGPrivProg_makesAtMostQueries
      (KC := BitVec 256) (CCoins := BitVec 256) (KR := BitVec 256) (K := BitVec 256)
      (q + 1) ((q + 1) * (CryptoGames.LibsignalSession.maxForwardJumps + 1))
      1 qep CryptoGames.LibsignalSession.maxForwardJumps tL i q A hA)

theorem fig8RedsInst_redFSPriv_queries_stage2 (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (i : ℕ)
    (A : CryptoGames.LibsignalSM.Fig8Adv Pt ℓ)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPriv i).eval
        (fun _ => A) ())
      (min (2 * q) (q + 2)) := by
  dsimp only [Bundles.fig8RedsInst]
  refine compileFsAtomic_makesAtMostQueries ℓ Pt C Dh encPt encT idOf lam _ _ _ A ?_
  exact CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (by rintro (_ | _) <;> rfl)
    (Computational.Proofs.ReductionDsl.SM.RedFSPotOK.redFSPrivUniProg_makesAtMostQueries
      (KC := BitVec 256) (CCoins := BitVec 256) (KR := BitVec 256) (K := BitVec 256)
      (q + 1) ((q + 1) * (CryptoGames.LibsignalSession.maxForwardJumps + 1))
      1 qep CryptoGames.LibsignalSession.maxForwardJumps i q A hA)

theorem fig8RedsInst_redFSPrivCoin_queries_stage2 (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (idOf : Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)
    (i : ℕ)
    (A : CryptoGames.LibsignalSM.Fig8Adv Pt ℓ)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPrivCoin i).eval
        (fun _ => A) ())
      (min (2 * q) (q + 2)) := by
  dsimp only [Bundles.fig8RedsInst]
  refine compileFsAtomic_makesAtMostQueries ℓ Pt C Dh encPt encT idOf lam _ _ _ A ?_
  exact CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (by rintro (_ | _) <;> rfl)
    (Computational.Proofs.ReductionDsl.SM.RedFSPotOK.redFSPrivUniCoinProg_makesAtMostQueries
      (KC := BitVec 256) (CCoins := BitVec 256) (KR := BitVec 256) (K := BitVec 256)
      (q + 1) ((q + 1) * (CryptoGames.LibsignalSession.maxForwardJumps + 1))
      1 qep CryptoGames.LibsignalSession.maxForwardJumps i q A hA)

end EngineInstance

end Computational.Proofs.SessionCostedFig8.ProgBounds

-- AUTO-BRIDGE BEGIN
export Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (
  const_le_fig8AtomicStepBound
  linear_le_fig8AtomicStepBound
  compiled_totalCost_le_ratchetCostBudget
  compiled_le_ratchetCostBudget
  dummy_le_ratchetCostBudget
  ckaOpMacro_cost_le
)
-- AUTO-BRIDGE END
