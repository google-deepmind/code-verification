/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A -- proof-setup: allow-public-import flatCliStage2R1Run, flatCliStage2FinRun, flatCliStage2AdvLoop appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-! # Flat Bank-`0..3` CLI 2-Stage Session Prologue — Stage-2 `R₁` & AdvLoop Engine (`FlatSessionPrologueCli2B`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Part 2B of the flat Bank-`0..3` 2-stage CLI prologue (`A → R₁ (adapter) → R₂ (prefixRed) → Session`):

1. `flatCliStage2Abort_exec` — shared 3-instruction Stage-2 Catch-C / abort exit (`abortSubPC → hDonePC`).
2. `cliStage2StepG1`, `foldSub_flatCliStage2R1Run_eq`, & `flatCliR1Phase2_exec` — Stage-2 `R₁` phase
   execution engine (`R₁.{initP,handleP,finishP}` in Bank `1`), handling both fresh calls and mid-phase
   resumes, dispatching `MPrimGA` through shared `PrimHub` caller `0` (`fcHybOwner = 0`) and `G₁`
   through `R₂.handlePostP` (`flatCliR2Phase2_exec`) with Catch-C early-abort and `qFuel₂ = 0` finish.
3. `flatCliStage2FinRun_exec` — Stage-2 `R₁.finishP` + `extractBoolBitCode` + `R₂.finishP`.
4. `flatCliAdvLoop2_exec` — Stage-2 Bank-`0` adversary loop `p_A` coupled with `R₁.handleP`,
   `R₂.handlePostP`, and `flatCliStage2FinRun_exec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2B

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase ramRunWithin
  ramStep ramStepWithin restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords wordsFor
  writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys exec_branch_eq_false
  exec_branch_eq_true exec_const exec_jump fA fA_injective fR fR_ne_fA linkRegs packBits_length
  packBits_nil queryDispatchLen ramDataFits_empty ramDataFits_ramLoad regALen regAOut regAPtr
  regBank regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr
  unpackWords_length wordsFor_mono wordsFor_succ wordsFor_zero writeWords_cons writeWords_in
  writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispBasePC advDispFuel
  advDispLeaves advQuerySitesAux adv_step_classify_at compileAdvUnit le_two_pow_advDispFuel
  ramCanonQueriesAt_at_query unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode extractBoolBitCode_exec
  extractBoolBitCode_length idxTableCode idxTableCode_exec idxTableCode_length regHubCaller
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg isHubSavedReg_fA
  isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regRetIdx writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  IsSavedAbove IsSavedMemAbove bankSz foldSub hrChain hubBuf1Addr hubBuf2Addr
  isHubSavedReg_of_isSavedAbove isSavedAbove_ne_fA isSavedAbove_ne_sys_work isSavedMemAbove_not_hub
  rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB IsSavedBelow IsSavedMemBelow
  foldSub_bind foldSub_pure upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  embFlatR1 embFlatR1_injective embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl
  embFlatR1_ne_sys embFlatR2 embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl embFlatR2_ne_sys fAAdv
  fAAdv_injective fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A
  fcFuel1P fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet
  fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl flatCtrl_ne_fAAdv
  flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatHybCallCode flatHybCallCode_length flatLoadBoolPairCode
  flatLoadBoolPairCode_length flatLoadEmptyCode flatLoadEmptyCode_exec flatLoadEmptyCode_length
  flatLoadFlipCode flatLoadFlipCode_exec flatLoadFlipCode_length flatRShift flatSlot
  flatSlot_end_le_four_bank flatSlot_ge_three_bank isHubSavedReg_flatCtrl isSavedAbove_ne_embFlatR2
  isSavedAbove_ne_flatCtrl ramRunHaltsFlat ramRunHaltsFlat_counters_le relocCallDisp2A_exec
  relocCallUnit2A relocCallUnit2A_exec_foldQB relocCallUnit2A_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_exec_fuelZero flatAdvHaltCode_exec_halt flatAdvHaltCode_length flatAdvQBridgeCode
  flatAdvQBridgeCode_exec_pos flatAdvQBridgeCode_exec_zero flatAdvQBridgeCode_length flatAdvQRetCode
  flatAdvQRetCode_exec flatAdvQRetCode_length flatR1GameQCode flatR1GameQCode_exec_fuelZero
  flatR1GameQCode_exec_mprim flatR1GameQCode_exec_pos flatR1GameQCode_length flatR1GameRetCode
  flatR1GameRetCode_exec flatR1GameRetCode_length flatR2SessBridgeCode flatR2SessBridgeCode_length
  flatR2SessRetCode flatR2SessRetCode_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatR2PrimLayout
  RAMKindBudgetAt advUnitLenF compileAdvUnit_length_eq_advUnitLenF fcSessCap flatModelDispR_ge_fin
  flatModelDispR_ge_post flatModelDispR_ge_res ramRunHaltsFlat_with_dataFits
  ramStepWithin_det_spec_change ramStepWithin_halt_spec_change ramStepWithin_rand_spec_change)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec (embFlatR1_val embFlatR2_val
  fAAdv_val flatCtrl_val fsp_isSavedAbove0_ne_fA_or_sys fsp_isSavedMemAbove0_not_lt4
  fsp_mkGInv_frame fsp_notMem5_abv fsp_notMem5_cap fsp_notMem5_fA regHubCaller_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim (fAAdv_not_mem_rqRegs
  flatBank_mkGInv flatCtrl_not_mem_rqRegs flatEvalRAMPhase_eq_runWithin flatOutR_lt_of_ico_cons
  flatR1GameQ_mem_props flatR1GameRet_bankStep flatR1MPrim_step flatRamLoad_props)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
  (FlatR2Stage2Env flatR2Finish_exec_gen flatR2Phase2_exec_gen isSavedAbove0_ne_fA_or_sys
  isSavedMemAbove0_not_lt4 pure_ne_queryBind_m2 ramDataFits_of_stepWithin_next_m2)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliSpec RemDecN
  flatCliAdvQCost flatCliDispR1 flatCliDispR2 flatCliPrimStepCost1 flatCliPrimStepCost2
  flatCliR1G1StepCost flatCliRemTime flatCliSessStepCost flatR1QBufOK mprim_inl_len_eq
  mprim_sigma_inl_eq r1_sigma_inr_eq remDecN_pos remDecN_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK
  flatCliDispR1_ge_fin flatCliDispR1_ge_handle flatCliDispR1_ge_init)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliStage2AdvLoop
  flatCliStage2FinRun flatCliStage2R1Run flatCliStage2R2Fin)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (fAAdv_ne_capReg
  fAAdv_ne_sysReg flatAdvLoop_exec_gen flatAdvQBridge_exec_pos_clean flatAdvQRet_disp_exec
  globalStateInv_of_data_eq progAt_advDisp_of_compileAdvUnit ramStepWithin_det_spec_change_fl
  ramStepWithin_halt_spec_change_fl ramStepWithin_rand_spec_change_fl)

/-! ## §1. Fold Bridge & Stage-2 `R₁` Phase Engine (`flatCliR1Phase2_exec`) -/

local macro "fspc2b_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regStage, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit2, fcBit1, fcBank1, fcBank2,
      fcFuel1A, fcFuel1P, fcFuel2P, fcSessCap, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR1SavePh,
      fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, fcR2SavePh,
      embFlatR1_val, embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, rChain, flatRShift, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

section CliStage2R1Exec

private theorem foldSub_congr_support {ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {σ α β : Type}
    (simP : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepG : (gq : G.Domain) → σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K₁ K₂ : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + (Prim + G)) α)
    (hK : ∀ a ∈ supportAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG) X,
      ∀ st, K₁ a st = K₂ a st) (st : σ) :
    foldSub simP stepG K₁
      (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) X) st =
    foldSub simP stepG K₂
      (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) X) st := by
  induction X using OracleComp.inductionOn generalizing st with
  | pure a =>
      simp only [simulateQ_pure, foldSub_pure]
      exact hK a (by simp [supportAnsAt]) st
  | query_bind q mx ih =>
      rcases q with u | (pq | gq)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        change (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) >>=
            fun v => foldSub simP stepG K₁ (simulateQ _ (mx v)) st) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) >>=
            fun v => foldSub simP stepG K₂ (simulateQ _ (mx v)) st)
        refine bind_congr fun v => ih v (fun a ha st' => hK a ?_ st') st
        unfold supportAnsAt; rw [simulateQ_bind]
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], ha⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        change (simP pq >>= fun a => foldSub simP stepG K₁ (simulateQ _ (mx a.1)) st) =
          (simP pq >>= fun a => foldSub simP stepG K₂ (simulateQ _ (mx a.1)) st)
        refine bind_congr fun a => ih a.1 (fun b hb st' => hK b ?_ st') st
        unfold supportAnsAt; rw [simulateQ_bind]
        refine (mem_support_bind_iff _ _ _).2 ⟨a.1, ?_, hb⟩
        simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image]
        exact ⟨⟨a.1, (shortAnsAt_sum_inl_iff _ _ _ _).2 a.2⟩, by simp, rfl⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        change stepG gq st (fun a st' => foldSub simP stepG K₁ (simulateQ _ (mx a.1)) st') =
          stepG gq st (fun a st' => foldSub simP stepG K₂ (simulateQ _ (mx a.1)) st')
        refine congrArg (stepG gq st) (funext fun a => funext fun st' => ih a.1 (fun b hb st'' => hK b ?_ st'') st')
        unfold supportAnsAt; rw [simulateQ_bind]
        refine (mem_support_bind_iff _ _ _).2 ⟨a.1, ?_, hb⟩
        simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image]
        exact ⟨⟨a.1, (shortAnsAt_sum_inr_iff _ _ _ _).2 a.2⟩, by simp, rfl⟩

private theorem support_evalRAMPhase_r2_of_haltsFlat {Pt : Type} [BitCodec Pt]
    {ℓ w r₂ T₂ : ℕ} {p₂ : RAMProgram r₂} {ansSess : (SessGA ℓ).Domain → ℕ}
    {post : List Bool → RAMSnapshot r₂ → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r₂} {inBits : List Bool}
    (hH : FlatSessionPrologueCore.RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ T₂ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w) post snap inBits)
    (res : List Bool × RAMSnapshot r₂)
    (hMem : res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ snap inBits)) :
    ∃ tU qP qG wP, post res.1 res.2 tU qP qG wP := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  have hAux : ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r₂},
      ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ T₂ (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w) post fuel qP qG wP c →
      ∀ r ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)
        (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ fuel c),
        ∃ out c', r = some (out, c') ∧ ∃ tU qP' qG' wP', post out ⟨c'.data, c'.touched⟩ tU qP' qG' wP' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ h; exact False.elim h
    | succ f ih =>
        intro qP qG wP c ⟨_, _, _, _, _, hst⟩ r hr
        unfold supportAnsAt ramRunWithin at hr
        rw [simulateQ_bind] at hr
        rcases (mem_support_bind_iff _ _ _).1 hr with ⟨st, hSt, hCont⟩
        have hNext := hst st hSt
        cases st with
        | fault => exact False.elim hNext
        | halt out c' =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hCont
            exact ⟨out, c', hCont, _, _, _, _, hNext.2.2.2.2⟩
        | next c' => exact ih hNext r hCont
  unfold supportAnsAt evalRAMPhase ramRunPhase at hMem
  simp only [hLoad, simulateQ_bind] at hMem
  rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨r, hr, hRes⟩
  obtain ⟨out, c', rfl, tU, qP, qG, wP, hPost⟩ := hAux hRun r hr
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRes
  subst hRes; exact ⟨tU, qP, qG, wP, hPost⟩

private theorem supportAnsAt_nonempty_c2b {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} (hNE : ShortAnsNonemptyAt spec ansBudget)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    ∃ a, a ∈ supportAnsAt (spec := spec) ansBudget oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp [supportAnsAt]⟩
  | query_bind q mx ih =>
      rcases q with u | sq
      · obtain ⟨a, ha⟩ := ih ⟨0, Nat.succ_pos u⟩
        exact ⟨a, by
          unfold supportAnsAt; rw [simulateQ_bind]
          exact (mem_support_bind_iff _ _ _).2 ⟨⟨0, Nat.succ_pos u⟩, by simp [restrictAnsAt], ha⟩⟩
      · obtain ⟨r, hr⟩ := hNE sq
        obtain ⟨a, ha⟩ := ih r
        exact ⟨a, by
          unfold supportAnsAt; rw [simulateQ_bind]
          refine (mem_support_bind_iff _ _ _).2 ⟨r, ?_, ha⟩
          simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image]
          exact ⟨⟨r, hr⟩, by simp, rfl⟩⟩

private theorem qG_le_of_ramRunHaltsFlat_c2b {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S Q_Gb : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hPostG : ∀ o sn tU qP' qG' wP', post o sn tU qP' qG' wP' → qG' ≤ Q_Gb) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP qG wP c → qG ≤ Q_Gb
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, qG, _, c, ⟨_, _, _, _, _, hst⟩ => by
      obtain ⟨st, hMem⟩ := supportAnsAt_nonempty_c2b hNE
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)
      have hNext := hst st hMem
      cases st with
      | fault => exact False.elim hNext
      | halt _ _ => exact hPostG _ _ _ _ _ _ hNext.2.2.2.2
      | next _ =>
          have hIH := qG_le_of_ramRunHaltsFlat_c2b hNE hPostG hNext
          split_ifs at hIH <;> omega

/-- CPS `G₁`-query handler for `relocCallUnit2A_exec_foldQB` in Stage 2: dispatches each `G₁` query
of `R₁` through `R₂.handlePostP` (or `R₂.finishP [false, flip]` when `qFuel₂ = 0`, or immediate
`K_halt false` on Catch-C `respBits = []`). -/
private noncomputable def cliStage2StepG1 {ιG1 ιOut : Type}
    {G₁ : OracleSpec ιG1} {spec_out : OracleSpec ιOut}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ w : ℕ} {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    (R₂ : TwoStageRAMTransducer) (fPost : G₁.Domain → ℕ)
    (decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q) (flip : Bool)
    (simMPrim : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :
    (g1q : G₁.Domain) → ((σ_ext × ℕ) × (ℕ × RAMSnapshot R₂.r)) →
      (({ a : G₁.Range g1q // ShortAnsAt G₁ ansG1 g1q a } →
          ((σ_ext × ℕ) × (ℕ × RAMSnapshot R₂.r)) →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :=
  let stepSess := fun sq (sr : σ_ext × ℕ) K => match sr.2 with
    | 0 => K_halt false sr.1
    | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r'))
  fun g1q ⟨sr, ⟨qF2, sn2⟩⟩ K =>
    match qF2 with
    | 0 =>
        foldSub simMPrim stepSess (fun b sr' => K_halt b sr'.1)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (flatCliStage2R2Fin w R₂ flip false sn2)) sr
    | qF2' + 1 =>
        foldSub simMPrim stepSess
          (fun (res : List Bool × RAMSnapshot R₂.r) sr' =>
            match res.1 with
            | [] => K_halt false sr'.1
            | _ :: _ =>
                let ans₁ := decR2 g1q res.1
                open Classical in
                if hSh : ShortAnsAt G₁ ansG1 g1q ans₁ then
                  K ⟨ans₁, hSh⟩ (sr', (qF2', res.2))
                else K_halt false sr'.1)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R₂.handlePostP (fPost g1q) sn2 (BitCodec.encode g1q)))
          sr

private theorem liftM_query_inr_c2b {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (q : S₂.Domain) :
    (liftM (OracleSpec.query (spec := S₂) q) : OracleComp (S₁ + S₂) (S₂.Range q)) =
    (OracleSpec.query (spec := S₁ + S₂) (.inr q) : OracleComp (S₁ + S₂) (S₂.Range q)) := rfl

private theorem foldSub_query_inl_congr_c2b {ιP ιG1 ιG2 ιOut : Type}
    {Prim : OracleSpec ιP} {G1 : OracleSpec ιG1} {G2 : OracleSpec ιG2} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G1.Domain] [BitCodec (Σ q : G1.Domain, G1.Range q)]
    [BitCodec G2.Domain] [BitCodec (Σ q : G2.Domain, G2.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG1 : G1.Domain → ℕ} {ansG2 : G2.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ}
    {σ1 σ2 β : Type}
    (simP : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepG1 : (gq : G1.Domain) → σ1 →
      (({ a : G1.Range gq // ShortAnsAt G1 ansG1 gq a } → σ1 →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (stepG2 : (gq : G2.Domain) → σ2 →
      (({ a : G2.Range gq // ShortAnsAt G2 ansG2 gq a } → σ2 →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (n : ℕ)
    (K1 : Fin (n + 1) → σ1 → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K2 : Fin (n + 1) → σ2 → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (st1 : σ1) (st2 : σ2)
    (h : ∀ v : Fin (n + 1), K1 v st1 = K2 v st2) :
    foldSub simP stepG1 K1
      (query (spec := unifSpec + specAnsAt (Prim + G1) (ansBudgetSum bPrim ansG1)) (.inl n)) st1 =
    foldSub simP stepG2 K2
      (query (spec := unifSpec + specAnsAt (Prim + G2) (ansBudgetSum bPrim ansG2)) (.inl n)) st2 :=
  bind_congr h

private theorem ramStepWithin_det_of_nonQueryNonRand_c2b {ι₁ ι₂ : Type}
    (s₁ : OracleSpec ι₁) (s₂ : OracleSpec ι₂)
    [BitCodec s₁.Domain] [BitCodec (Σ q : s₁.Domain, s₁.Range q)]
    [BitCodec s₂.Domain] [BitCodec (Σ q : s₂.Domain, s₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen)
    (hNR : ∀ dst lim, instr ≠ .rand dst lim) :
    ∃ st : RAMStep r,
      ramStepWithin (spec := s₁) w RAMMacros.none T p c = pure st ∧
      ramStepWithin (spec := s₂) w RAMMacros.none T p c = pure st := by
  have hStep : ∃ st₀ : RAMStep r,
      ramStep (spec := s₁) w RAMMacros.none p c = pure st₀ ∧
      ramStep (spec := s₂) w RAMMacros.none p c = pure st₀ := by
    unfold ramStep; rw [hp]
    cases instr with
    | query ptr len outR outLen => exact absurd rfl (hNQ ptr len outR outLen)
    | rand dst lim => exact absurd rfl (hNR dst lim)
    | const _ _ | bin _ _ _ _ | halt _ _ => dsimp only; split_ifs <;> exact ⟨_, rfl, rfl⟩
    | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none]
    | copy _ _ | load _ _ | store _ _ | jump _ => exact ⟨_, rfl, rfl⟩
    | branch cnd _ => cases cnd <;> (dsimp only; split_ifs <;> exact ⟨_, rfl, rfl⟩)
  obtain ⟨st₀, h1, h2⟩ := hStep
  unfold ramStepWithin; rw [hp]; dsimp only
  by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
  · simp only [hPre, ↓reduceIte, h1, h2, pure_bind]
    cases st₀ with
    | fault => exact ⟨_, rfl, rfl⟩
    | next _ | halt _ _ => dsimp only; split_ifs <;> exact ⟨_, rfl, rfl⟩
  · simp only [hPre, ↓reduceIte]; exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
/-- Exact algebraic equivalence coupling `flatCliStage2R1Run` (over `MPrimGA + SessGA`) to
`foldSub ... (cliStage2StepG1 ...) (simulateQ ... (ramRunWithin (MPrimGA + G₁) ...))`, enabling
`flatCliR1Phase2_exec` to invoke `relocCallUnit2A_exec_foldQB` directly without duplicating
`RelocCallUnit2` instruction stepping. -/
private theorem foldSub_flatCliStage2R1Run_eq {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    {spec_out : OracleSpec ιOut}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax
      n_sess nAns_sess T_r1 qG_max : ℕ}
    {ans_A : G₀.Domain → ℕ}
    {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
    {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
    {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
    {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
    {g1KindFin : Fin K₁ → Prop}
    {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
    {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool}
    {dfltCtx : PrefixCtx} {flip : Bool}
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
      InvPost InvFin)
    {p₁ : RAMProgram R₁.r} {g1KindOK : Fin K₁ → Prop}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostG : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP → qG ≤ qG_max)
    (rem₁_0 : Fin K₁ → ℕ) (hKB : ∀ k₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (simMPrim : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool) :
    ∀ (fuel qP qG wP qF2 tR2 qP2 wP2 : ℕ) (rem₁ : Fin K₁ → ℕ) (c₀ : RAMCfg R₁.r)
      (snap₂ : RAMSnapshot R₂.r) (sr : σ_ext × ℕ),
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T_r1 T_r1 (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w) post₁
        fuel qP qG wP c₀ →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T_r1
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuel c₀ →
      RemDecN g1KindOK qG rem₁_0 rem₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      foldSub simMPrim
        (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
          | 0 => K_halt false sr.1
          | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r')))
        (fun b sr => K_halt b sr.1)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
            (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt fuel c₀ qF2 snap₂))
        sr =
      foldSub simMPrim
        (cliStage2StepG1 (w := w) (ansG1 := ansG1) (ansSess := ansSess) R₂
          (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip simMPrim stepGame K_halt)
        (fun res st => match res with
          | some (out, c') =>
              foldSub simMPrim
                (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
                  | 0 => K_halt false sr.1
                  | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r')))
                (fun b sr => K_halt b sr.1)
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                  (onHalt out c' st.2.1 st.2.2)) st.1
          | none => K_halt false st.1.1)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G₁)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1))
          (ramRunWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none p₁ T_r1 fuel c₀))
        (sr, (qF2, snap₂)) := by
  let stepSess : (sq : (SessGA ℓ).Domain) → (σ_ext × ℕ) →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → (σ_ext × ℕ) →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :=
    fun sq sr K => match sr.2 with
      | 0 => K_halt false sr.1
      | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r'))
  intro fuel
  have hNE1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) :=
    fun q => by
      cases q with
      | inl pq => obtain ⟨a, ha⟩ := S.hShortNEMPrim pq; exact ⟨a, (shortAnsAt_sum_inl_iff _ _ _ _).2 ha⟩
      | inr gq => obtain ⟨a, ha⟩ := S.hShortNEG1 gq; exact ⟨a, (shortAnsAt_sum_inr_iff _ _ _ _).2 ha⟩
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro qP qG wP qF2 tR2 qP2 wP2 rem₁ c₀ snap₂ sr hH hC hDecN hIP
      cases hp : p₁[c₀.pc]? with
      | none =>
          have hPre : ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀ = pure .fault := by
            unfold ramStepWithin; simp [hp]
          have hF : False := hH.2.2.2.2.2 .fault (by rw [hPre]; simp [supportAnsAt])
          exact False.elim hF
      | some instr =>
          cases instr with
          | query ptr len outR outLen =>
              have hPre : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T_r1 := by
                by_contra hN
                have hSw : ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀ = pure .fault := by
                  unfold ramStepWithin; simp [hp, ramInstrPreCost, show ¬ (c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T_r1) by omega]
                exact hH.2.2.2.2.2 .fault (by rw [hSw]; simp [supportAnsAt])
              have hFit : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
                by_contra hN
                have hSw : ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀ = pure .fault := by
                  unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T_r1 by omega, hN]
                exact hH.2.2.2.2.2 .fault (by rw [hSw]; simp [supportAnsAt])
              cases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
                  (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
              | none =>
                  have hSw : ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀ = pure .fault := by
                    unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T_r1 by omega, hFit, hDec]
                  exact False.elim (hH.2.2.2.2.2 .fault (by rw [hSw]; simp [supportAnsAt]))
              | some qrem =>
                  rcases qrem with ⟨q, remQ⟩
                  let mkC' : (MPrimGA ℓ Pt + G₁).Range q → RAMCfg R₁.r := fun ans =>
                    let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
                    let ws := packBits w bits
                    { pc := c₀.pc + 1
                      data := ⟨Function.update c₀.data.regs outLen bits.length,
                               writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
                      time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                      queries := c₀.queries + 1
                      touched := c₀.touched ∪
                        Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                        Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
                  let fitsAns : (MPrimGA ℓ Pt + G₁).Range q → Prop := fun ans =>
                    let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
                    Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length)
                  let kAns : (MPrimGA ℓ Pt + G₁).Range q →
                      OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) (RAMStep R₁.r) := fun ans =>
                    if fitsAns ans then if (mkC' ans).time ≤ T_r1 then pure (.next (mkC' ans)) else pure .fault
                    else pure .fault
                  have hQSW : ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀ =
                      ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G₁)) (.inr q) :
                        OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) ((MPrimGA ℓ Pt + G₁).Range q)) >>= kAns) := by
                    unfold ramStepWithin ramStep
                    simp only [hp, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T_r1 by omega,
                      ↓reduceIte, hFit, hDec, bind_assoc]
                    refine OracleComp.bind_congr_of_forall_mem_support _ fun ans _ => ?_
                    dsimp only [kAns, fitsAns, mkC']
                    by_cases h1 : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')).length ∧
                        Fits w (c₀.data.regs outR + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
                    · by_cases h2 : c₀.time + 1 + wordsFor w (c₀.data.regs len) +
                          (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length ≤ T_r1
                      · simp [h1, h2, Finset.union_assoc]
                      · simp [h1, h2]
                    · simp [h1]
                  have hQBuf : flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK (c₀.data.regs len)
                      (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) := by
                    have h1 := hC.1; rw [hp] at h1; exact h1 (by omega)
                  have hDecRes := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
                  have hStepNext : ∀ (ans : (MPrimGA ℓ Pt + G₁).Range q),
                      ShortAnsAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) q ans →
                      fitsAns ans ∧ (mkC' ans).time ≤ T_r1 ∧
                      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T_r1 T_r1 (bankSz w)
                        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w) post₁ f
                        (if (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false then qP + 1 else qP)
                        (if true && !((unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false) then qG + 1 else qG)
                        (if (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false
                         then wP + ((mkC' ans).time - c₀.time - 1) else wP) (mkC' ans) ∧
                      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
                        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T_r1
                        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) f (mkC' ans) := by
                    intro ans hSh
                    have hStMem :
                        (if fitsAns ans then if (mkC' ans).time ≤ T_r1 then RAMStep.next (mkC' ans) else .fault else .fault) ∈
                        supportAnsAt (spec := MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
                          (ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀) := by
                      rw [hQSW]; unfold supportAnsAt; rw [simulateQ_bind]
                      refine (mem_support_bind_iff _ _ _).2 ⟨ans, ?_, ?_⟩
                      · simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image]
                        exact ⟨⟨ans, hSh⟩, by simp, rfl⟩
                      · dsimp only [kAns]
                        by_cases hF1 : fitsAns ans
                        · by_cases hT1 : (mkC' ans).time ≤ T_r1 <;> simp [hF1, hT1, simulateQ_pure]
                        · simp [hF1, simulateQ_pure]
                    have hRH := hH.2.2.2.2.2 _ hStMem
                    have hRC := hC.2 _ hStMem
                    by_cases hF : fitsAns ans
                    · simp only [hF, ↓reduceIte] at hRH hRC
                      by_cases hT' : (mkC' ans).time ≤ T_r1
                      · simp only [hT', ↓reduceIte, hp] at hRH hRC
                        exact ⟨hF, hT', hRH, hRC⟩
                      · simp only [hT', ↓reduceIte] at hRH
                    · simp only [hF, ↓reduceIte] at hRH
                  have hRhsSim : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G₁)
                      (ansBudgetSum (mprimAnsBudget ℓ) ansG1))
                      (ramRunWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none p₁ T_r1 (f + 1) c₀) =
                      ((OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + G₁)
                          (ansBudgetSum (mprimAnsBudget ℓ) ansG1)) (.inr q) :
                        OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + G₁)
                          (ansBudgetSum (mprimAnsBudget ℓ) ansG1)) _) >>= fun a =>
                        simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G₁)
                          (ansBudgetSum (mprimAnsBudget ℓ) ansG1))
                          (ramRunWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none p₁ T_r1 f (mkC' a.1))) := by
                    conv_lhs => unfold ramRunWithin
                    rw [hQSW, bind_assoc, simulateQ_bind]
                    simp only [restrictAnsAt, simulateQ_spec_query, map_eq_bind_pure_comp, bind_assoc,
                      Function.comp_apply, pure_bind]
                    refine bind_congr fun a => ?_
                    obtain ⟨hF, hT', _, _⟩ := hStepNext a.1 a.2
                    dsimp only [kAns]; simp only [hF, hT', ↓reduceIte, pure_bind]
                  cases q with
                  | inl pq =>
                      have hBs : unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) =
                          false :: BitCodec.encode pq := hDecRes
                      rw [hRhsSim]
                      conv_lhs => unfold flatCliStage2R1Run
                      simp only [hp, hPre, hFit, hDec, ↓reduceIte, liftM_query_inr_c2b,
                        simulateQ_bind, restrictAnsAt, simulateQ_spec_query,
                        map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
                      change (simMPrim pq >>= fun a =>
                          foldSub simMPrim stepSess (fun b sr' => K_halt b sr'.1)
                            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                              (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                              (if fitsAns a.1 then if (mkC' a.1).time ≤ T_r1 then
                                 flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
                                   (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt f (mkC' a.1) qF2 snap₂
                               else pure false else pure false)) sr) =
                        (simMPrim pq >>= fun a =>
                          foldSub simMPrim
                            (cliStage2StepG1 (w := w) (ansG1 := ansG1) (ansSess := ansSess) R₂
                              (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip simMPrim stepGame K_halt)
                            (fun res st => match res with
                              | some (out, c') =>
                                  foldSub simMPrim stepSess (fun b sr' => K_halt b sr'.1)
                                    (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                                      (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                                      (onHalt out c' st.2.1 st.2.2)) st.1
                              | none => K_halt false st.1.1)
                            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G₁)
                              (ansBudgetSum (mprimAnsBudget ℓ) ansG1))
                              (ramRunWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none p₁ T_r1 f (mkC' a.1)))
                            (sr, (qF2, snap₂)))
                      refine bind_congr fun a => ?_
                      obtain ⟨hF, hT', hHN, hCN⟩ :=
                        hStepNext a.1 ((shortAnsAt_sum_inl_iff _ _ _ _).2 a.2)
                      simp only [hBs, List.head?_cons, beq_self_eq_true, Bool.not_true,
                        Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hHN
                      simp only [hF, hT', ↓reduceIte]
                      exact ih (qP + 1) qG _ qF2 tR2 qP2 wP2 rem₁ _ snap₂ sr hHN hCN hDecN hIP
                  | inr g1q =>
                      obtain ⟨hK1, hG1Len, _, hBs⟩ := hDecRes
                      have hHeadT : (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? =
                          some true := by rw [hBs]; rfl
                      rw [hRhsSim]
                      conv_lhs => unfold flatCliStage2R1Run
                      simp only [hp, hPre, hFit, hDec, ↓reduceIte]
                      cases qF2 with
                      | zero => rfl
                      | succ qF2' =>
                          obtain ⟨a0, ha0⟩ := S.hShortNEG1 g1q
                          obtain ⟨_, _, hH0, _⟩ := hStepNext a0 ((shortAnsAt_sum_inr_iff _ _ _ _).2 ha0)
                          simp only [hHeadT, show (some true == some false) = false from rfl,
                            Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hH0
                          have hQGLt : qG < qG_max := by
                            have := qG_le_of_ramRunHaltsFlat_c2b hNE1 hPostG hH0; omega
                          have hRemPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKB hDecN hQGLt hK1
                          have hDecNext := remDecN_step hKB hDecN hQGLt hK1
                          obtain ⟨hHPost, _⟩ := S.hR2Post qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hRemPos hG1Len
                          dsimp only [cliStage2StepG1]
                          rw [simulateQ_bind, foldSub_bind]
                          refine foldSub_congr_support simMPrim stepSess _ _ _ (fun res hRes sr' => ?_) sr
                          obtain ⟨tU2, qP2', _, wP2', _, _, _, hOut⟩ :=
                            support_evalRAMPhase_r2_of_haltsFlat hHPost res hRes
                          rcases res with ⟨respBits, snap₂'⟩
                          cases respBits with
                          | nil => simp only [simulateQ_pure, foldSub_pure]
                          | cons b0 tl =>
                              rcases hOut with hNil | ⟨hRespLen, hPairEnc, hIPNext⟩
                              · dsimp at hNil; cases hNil
                              · have hSh1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
                                  shortAnsAt_of_pair_encode_append hRespLen hPairEnc
                                dsimp only; simp only [hSh1, ↓reduceDIte]
                                obtain ⟨hF, hT', hHN, hCN⟩ :=
                                  hStepNext (ws₂.game.decR g1q (b0 :: tl))
                                    ((shortAnsAt_sum_inr_iff _ _ _ _).2 hSh1)
                                simp only [hHeadT, show (some true == some false) = false from rfl,
                                  Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hHN
                                dsimp only [fitsAns, mkC'] at hF hT'
                                simp only [hF.1, hF.2, and_self, hT', ↓reduceIte]
                                exact ih qP (qG + 1) wP qF2' (tR2 - tU2) (qP2 - qP2') (wP2 - wP2')
                                  _ _ snap₂' sr' hHN hCN hDecNext hIPNext
          | rand dst src =>
              have hPre : c₀.time + 1 ≤ T_r1 := by
                by_contra hN
                have hSw : ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀ = pure .fault := by
                  unfold ramStepWithin; simp [hp, ramInstrPreCost, hN]
                exact hH.2.2.2.2.2 .fault (by rw [hSw]; simp [supportAnsAt])
              let kRand : ∀ {ιS : Type} (S' : OracleSpec ιS), Fin (c₀.data.regs src + 1) →
                  OracleComp (unifSpec + S') (RAMStep R₁.r) := fun _ v =>
                let c' : RAMCfg R₁.r :=
                  { pc := c₀.pc + 1
                    data := c₀.data.set dst v.val
                    time := c₀.time + 1
                    queries := c₀.queries
                    touched := c₀.touched }
                if Fits w v.val then
                  if c'.time ≤ T_r1 then pure (.next c') else pure .fault
                else pure .fault
              have hSw1 : ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀ =
                  ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G₁)) (.inl (c₀.data.regs src)) :
                    OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) (Fin (c₀.data.regs src + 1))) >>=
                    kRand (MPrimGA ℓ Pt + G₁)) := by
                unfold ramStepWithin ramStep
                simp only [hp, ramInstrPreCost, hPre, ↓reduceIte, bind_assoc]
                refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
                dsimp only [kRand]
                by_cases hFv : Fits w v.val <;> simp [hFv, hPre]
              have hSw2 : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_r1 p₁ c₀ =
                  ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl (c₀.data.regs src)) :
                    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (c₀.data.regs src + 1))) >>=
                    kRand (MPrimGA ℓ Pt + SessGA ℓ)) := by
                unfold ramStepWithin ramStep
                simp only [hp, ramInstrPreCost, hPre, ↓reduceIte, bind_assoc]
                refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
                dsimp only [kRand]
                by_cases hFv : Fits w v.val <;> simp [hFv, hPre]
              conv_lhs => unfold flatCliStage2R1Run
              conv_rhs => unfold ramRunWithin
              simp only [hp]
              rw [hSw1, hSw2, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
              simp only [simulateQ_spec_query, restrictAnsAt]
              rw [foldSub_bind, foldSub_bind]
              refine foldSub_query_inl_congr_c2b _ _ _ _ _ _ _ _ fun v => ?_
              have hStMem :
                  (let c' : RAMCfg R₁.r :=
                     { pc := c₀.pc + 1, data := c₀.data.set dst v.val,
                       time := c₀.time + 1, queries := c₀.queries, touched := c₀.touched }
                   if Fits w v.val then if c'.time ≤ T_r1 then RAMStep.next c' else RAMStep.fault
                   else RAMStep.fault) ∈
                  supportAnsAt (spec := MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
                    (ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀) := by
                unfold supportAnsAt; rw [hSw1, simulateQ_bind]
                refine (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], ?_⟩
                dsimp only [kRand]
                by_cases hFv : Fits w v.val <;> simp [hFv, hPre, simulateQ_pure]
              have hRH := hH.2.2.2.2.2 _ hStMem
              have hRC := hC.2 _ hStMem
              dsimp only [kRand] at hRH hRC ⊢
              by_cases hFv : Fits w v.val
              · simp only [hFv, hPre, ↓reduceIte, hp] at hRH hRC ⊢
                simp only [pure_bind]
                exact ih qP qG wP qF2 tR2 qP2 wP2 rem₁ _ snap₂ sr hRH hRC hDecN hIP
              · simp only [hFv, ↓reduceIte] at hRH
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
              obtain ⟨st, hSt1, hSt2⟩ := ramStepWithin_det_of_nonQueryNonRand_c2b
                (MPrimGA ℓ Pt + G₁) (MPrimGA ℓ Pt + SessGA ℓ) hp
                (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h)
              have hMem : st ∈ supportAnsAt (spec := MPrimGA ℓ Pt + G₁)
                  (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
                  (ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T_r1 p₁ c₀) := by
                rw [hSt1]; simp [supportAnsAt]
              have hRH := hH.2.2.2.2.2 st hMem
              have hRC := hC.2 st hMem
              conv_lhs => unfold flatCliStage2R1Run
              conv_rhs => unfold ramRunWithin
              simp only [hp, hSt1, hSt2, pure_bind]
              cases st with
              | fault => exact False.elim hRH
              | halt out c' => simp only [simulateQ_pure, foldSub_pure]
              | next c' =>
                  simp only [hp] at hRH
                  exact ih qP qG wP qF2 tR2 qP2 wP2 rem₁ c' snap₂ sr hRH hRC hDecN hIP

end CliStage2R1Exec

section CliStage2Engines

/-- Shared Stage-2 CLI program/continuation environment unifying `flatCliR1Phase2_exec`,
`flatCliStage2FinRun_exec`, `flatCliAdvLoop2_exec`, and `flatCli_resume_r1_exec`. -/
structure FlatCliStage2Env {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    {spec_out : OracleSpec ιOut}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
      nAns_sess maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_sub : ℕ}
    {ans_A : G₀.Domain → ℕ}
    {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
    {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
    {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
    {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
    {g1KindFin : Fin K₁ → Prop}
    {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
    {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool}
    {dfltCtx : PrefixCtx} {flip : Bool}
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
      InvPost InvFin)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) where
  hMode : ModeSpec mode spec_out w clsP
  doneEntryPC : ℕ
  uR2FinPC : ℕ
  pausedEntryPC : ℕ
  uR2ResPC : ℕ
  resAbortChkPC : ℕ
  r1GameRetPC : ℕ
  advBasePC : ℕ
  advQBridgePC : ℕ
  uR1HandlePC : ℕ
  advQRetPC : ℕ
  advHaltPC : ℕ
  advFuelZeroPC : ℕ
  uR1FinPC : ℕ
  r1HaltPC : ℕ
  r1FuelZeroPC : ℕ
  abortSubPC : ℕ
  r1QRouterPC : ℕ
  uR2PostPC : ℕ
  postAbortChkPC : ℕ
  sessRouterPC : ℕ
  sessBridgePC : ℕ
  qRetPC : ℕ
  r1PrimCallPC : ℕ
  r2PrimCallPC : ℕ
  primCallPC : ℕ
  hybRetPC : ℕ
  r2DispIdxPC : ℕ
  r1DispIdxPC : ℕ
  r2DispPCs : List ℕ
  r1DispPCs : List ℕ
  hUFinEq : doneEntryPC + 8 = uR2FinPC
  hUR2ResEq : pausedEntryPC + 6 = uR2ResPC
  hR1GREq : resAbortChkPC + 1 = r1GameRetPC
  hUHandleEq : advQBridgePC + 56 = uR1HandlePC
  hAdvFZEq : advHaltPC + 6 = advFuelZeroPC
  hUR1FinEq : advHaltPC + 12 = uR1FinPC
  hR2PostEq : r1QRouterPC + 87 = uR2PostPC
  hBridgeEq : sessRouterPC + 5 = sessBridgePC
  hPrimEq : primCallPC = r2PrimCallPC + 1
  hHybEq : hybRetPC = primCallPC + 69
  hR2DispEq : r2DispIdxPC = hybRetPC + 1
  hR1DispEq : r1DispIdxPC = r2DispIdxPC + 7
  hCallerFit : Fits w (1 + extraRets.length)
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    ([primCallPC + 1 + 34] ++ extraRets) faultPC p
  hR2DispLen : r2DispPCs.length = 3
  hR2Disp0 : r2DispPCs[0]'(by omega) = relocCallDispPC2 uR2ResPC R₂.resumeP
  hR2Disp1 : r2DispPCs[1]'(by omega) = relocCallDispPC2 uR2PostPC R₂.handlePostP
  hR2Disp2 : r2DispPCs[2]'(by omega) = relocCallDispPC2 uR2FinPC R₂.finishP
  hR1DispLen : r1DispPCs.length = 3
  hR1Disp1 : r1DispPCs[1]'(by omega) = relocCallDispPC2 uR1HandlePC R₁.handleP
  hR1Disp2 : r1DispPCs[2]'(by omega) = relocCallDispPC2 uR1FinPC R₁.finishP
  hProgDoneLoad : ProgAt p doneEntryPC (flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++ [.const fcR2SavePh 2])
  hProgR2Fin : ProgAt p uR2FinPC
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2FinPC sessRouterPC hDonePC faultPC R₂.finishP)
  hProgFlip : ProgAt p pausedEntryPC (flatLoadFlipCode (2 * bankSz w) flip)
  hpResPh : p[pausedEntryPC + 5]? = some (.const fcR2SavePh 0)
  hProgR2Res : ProgAt p uR2ResPC
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2ResPC sessRouterPC resAbortChkPC faultPC R₂.resumeP)
  hpResAb : p[resAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC)
  hProgGameRet : ProgAt p r1GameRetPC
    (flatR1GameRetCode w slotWords r1GameRetPC
      (r1DispPCs[0]'(by omega)) (r1DispPCs[1]'(by omega)) (r1DispPCs[2]'(by omega)) faultPC)
  hProgAdv : ProgAt p advBasePC
    (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC advQBridgePC advHaltPC faultPC p_A)
  hProgAdvQB : ProgAt p advQBridgePC
    (flatAdvQBridgeCode w slotWords (bankSz w) 1 advQBridgePC advFuelZeroPC fcFuel1A fcR1SavePh)
  hProgR1Handle : ProgAt p uR1HandlePC
    (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uR1HandlePC r1QRouterPC advQRetPC faultPC R₁.handleP)
  hProgAdvQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A))
  hProgAdvHalt : ProgAt p advHaltPC (flatAdvHaltCode (bankSz w) 2 advHaltPC fcBit1 fcR1SavePh)
  hProgR1Fin : ProgAt p uR1FinPC
    (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uR1FinPC r1QRouterPC r1HaltPC faultPC R₁.finishP)
  hProgR1Ext : ProgAt p r1HaltPC (extractBoolBitCode fcBit2 r1HaltPC)
  hpR1HaltJmp : p[r1HaltPC + 5]? = some (.jump doneEntryPC)
  hpR1FZSet : p[r1FuelZeroPC]? = some (.const fcBit2 0)
  hpR1FZJmp : p[r1FuelZeroPC + 1]? = some (.jump doneEntryPC)
  hProgAbort : ProgAt p abortSubPC [.const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC]
  hProgR1Router : ProgAt p r1QRouterPC
    (flatR1GameQCode w slotWords 1 r1QRouterPC r1PrimCallPC r1FuelZeroPC fcFuel2P)
  hProgR2Post : ProgAt p uR2PostPC
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2PostPC sessRouterPC postAbortChkPC faultPC R₂.handlePostP)
  hpPostAb : p[postAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC)
  hpPostJmp : p[postAbortChkPC + 1]? = some (.jump r1GameRetPC)
  hProgSessRouter : ProgAt p sessRouterPC
    [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
     .branch (.eq regTmp1 regZero) sessBridgePC,
     .branch (.eq fcSessCap regZero) abortSubPC,
     .bin .sub fcSessCap fcSessCap regOne]
  hProgSessBridge : ProgAt p sessBridgePC (flatR2SessBridgeCode w slotWords sessBridgePC r2PrimCallPC qUpPC)
  hProgQRet : ProgAt p qRetPC
    (flatR2SessRetCode w slotWords qRetPC ++ [.copy regRetIdx fcR2SaveRet, .jump r2DispIdxPC])
  hProgR1Prim : ProgAt p r1PrimCallPC [.const fcHybOwner 0, .jump primCallPC]
  hProgPrim : ProgAt p r2PrimCallPC
    ([.const fcHybOwner 1, .const (regHubCaller hrChain) 0] ++
      flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC ++
      [.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
      idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC ++
      idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC)
  hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))},
    parentInv st c₁ →
    (∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
    parentInv st c₂
  hStepGame : ∀ (sq : (SessGA ℓ).Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ)
    (c_up : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (K_after : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
    qPredSess sq → (BitCodec.encode sq).length ≤ n_sess →
    GlobalStateInv w c_up → parentInv st c_up →
    c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 →
    c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
    c_up.data.regs regOutLen = (BitCodec.encode sq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords 0) (BitCodec.encode sq).length = BitCodec.encode sq →
    c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ Q_P_sub →
    (∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a })
      (ansBits : List Bool) (st' : σ_ext) (cap0' cap1' qParent : ℕ)
      (cRet : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') = BitCodec.encode sq ++ ansBits →
      ansBits.length ≤ ansSess sq →
      GlobalStateInv w cRet → parentInv st' cRet →
      cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
      cRet.pc = qRetPC →
      cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      4 * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords 4 ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow 0 rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords 0 addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem + parentReserve st' ≤ maxTime →
      cRet.queries = c_up.queries + qParent →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime cRet))
        (K_after ans st')) →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_up))
      (stepGame sq st K_after)
  hExitH : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ)
    (c_done : RAMCfg (linkRegs rChain (flatRShift + r_A))),
    GlobalStateInv w c_done → parentInv st c_done →
    c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 →
    c_done.pc = hDonePC →
    Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
    (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
      (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < 4 * bankSz w) →
    decodeOrDefault false
      (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
    c_done.time + parentReserve st ≤ maxTime → qUsed ≤ Q_P_sub →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_done))
      (K_halt b st)

variable {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  {spec_out : OracleSpec ιOut}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
  {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
    n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
    nAns_sess maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_sub : ℕ}
  {ans_A : G₀.Domain → ℕ}
  {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
  {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
  {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
  {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
  {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
  {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
  {g1KindFin : Fin K₁ → Prop}
  {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
  {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
  {S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
    qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
    Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
    InvPost InvFin}
  {Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop}
  {parentReserve : σ_ext → ℕ}
  {parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop}
  {stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
    (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)}
  {K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}

/-- Projection of `FlatCliStage2Env` to the shared Model/CLI Stage-2 `R₂` environment. -/
@[expose] def FlatCliStage2Env.toR2Env
    (E : FlatCliStage2Env (Q_P_sub := Q_P_sub) (extraRets := extraRets) (p := p)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt) :
    FlatR2Stage2Env (Q_P_tot := Q_P_sub) (ansSess := ansSess) (qPredSess := qPredSess)
      (n_sess := n_sess) (nAns_sess := nAns_sess) (wPCap := W_P2_tot) (extraRets := extraRets)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) (p := p)
      HE G_geom R₂ hr₂ E.abortSubPC E.sessRouterPC E.sessBridgePC E.qRetPC E.r2DispPCs
      (flatCliDispR2 R₂) (flatCliPrimStepCost2 0 R₂) (flatCliSessStepCost n_sess nAns_sess R₂)
      Rel_final parentReserve parentInv stepGame K_halt :=
  ⟨E.hMode, S.hLawMPrim, S.hLawSess, S.hShortNEMPrim, S.hShortNESess, S.hSlotSess, S.hFitSess,
   S.hAnsSessLe, fun pq hw => S.hMPrimFit pq (Or.inl hw),
   FlatR2PrimLayout.ofCli E.r2PrimCallPC E.primCallPC E.hybRetPC E.r2DispIdxPC E.r1DispIdxPC
     E.hPrimEq E.hHybEq E.hR2DispEq (ProgAt.split_append E.hProgPrim).1,
   E.hBridgeEq, E.hCallerFit, E.H, E.hProgAbort, E.hProgSessRouter, E.hProgSessBridge, E.hProgQRet,
   by unfold flatCliPrimStepCost2; dsimp [FlatR2PrimLayout.ofCli]; omega,
   by unfold flatCliSessStepCost; omega, E.hParentPres, E.hStepGame, E.hExitH⟩

/-- Shared CLI Stage-2 `R₂.finishP` runner (`doneEntryPC → hDonePC`). -/
theorem FlatCliStage2Env.execR2Finish
    (E : FlatCliStage2Env (Q_P_sub := Q_P_sub) (extraRets := extraRets) (p := p)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt)
    (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot R₂.r) (b : Bool)
    (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ)
    (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hInvFin : InvFin tRem qPRem wPRem snap)
    (hFitsSnap : RAMDataFits w snap.data)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in)
    (hpcIn : c_in.pc = E.doneEntryPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hBit2In : c_in.data.regs fcBit2 = if b then 1 else 0)
    (hCapIn : c_in.data.regs fcSessCap = sessRem₀) (hCapFit : Fits w sessRem₀)
    (hR2In : ∀ i : Fin R₂.r, c_in.data.regs (embFlatR2 hr₂ i) = snap.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap.data.mem u)
    (hTimeIn : c_in.time +
      (2 * tRem + flatCliPrimStepCost2 0 R₂ * qPRem +
        flatCliSessStepCost n_sess nAns_sess R₂ * sessRem₀ + 12 * wPRem) +
      parentReserve st₀ + 33 ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub HE.simMPrim
        (fun sq ⟨s, r⟩ K => match r with
          | 0 => K_halt false s
          | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
        (fun res ⟨s, _⟩ => K_halt res s)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatCliStage2R2Fin w R₂ flip b snap))
        (st₀, sessRem₀)) :=
  flatR2Finish_exec_gen E.toR2Env flip S.hR2FinSitesFit E.doneEntryPC E.uR2FinPC E.hUFinEq
    E.hProgDoneLoad E.hProgR2Fin ⟨by have := E.hR2DispLen; omega, E.hR2Disp2⟩ (flatModelDispR_ge_fin R₂)
    tRem qPRem wPRem snap b st₀ sessRem₀ cap0 cap1 c_in
    (S.hInvW.2.2.2.2.2 _ _ _ _ hInvFin) (S.hR2Fin _ _ _ _ _ hInvFin) hFitsSnap
    hGIn hParIn hpcIn hC0In hC1In hBk2In hBit2In hCapIn hCapFit hR2In hMem2In hTimeIn

/-- Shared Stage-2 `r1HaltPC → doneEntryPC → R₂.finishP` exit used by both
`flatCliStage2FinRun_exec` and `flatCliSub_exec`'s `.pausedFin` case. -/
theorem FlatCliStage2Env.execR1HaltToR2Fin
    (E : FlatCliStage2Env (Q_P_sub := Q_P_sub) (extraRets := extraRets) (p := p)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt)
    {outBits : List Bool} {qF2' tR2' qP2' wP2' : ℕ} {rem₁' : Fin K₁ → ℕ}
    {snap₂' : RAMSnapshot R₂.r} {st' : σ_ext} {sessRem' cap0' cap1' : ℕ}
    {c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hDec : ∃ y remB, BitCodec.decode (α := Bool) outBits = some (y, remB))
    (hIP' : InvPost qF2' rem₁' tR2' qP2' wP2' snap₂')
    (hFS2' : RAMDataFits w snap₂'.data) (hFitSC' : Fits w sessRem')
    (hGEx : GlobalStateInv w c_ex) (hParEx : parentInv st' c_ex) (hpcEx : c_ex.pc = E.r1HaltPC)
    (hC0Ex : c_ex.data.regs (capReg 0) = cap0') (hC1Ex : c_ex.data.regs (capReg 1) = cap1')
    (hBk2Ex : c_ex.data.regs fcBank2 = 2 * bankSz w) (hSCEx : c_ex.data.regs fcSessCap = sessRem')
    (hALEx : c_ex.data.regs regALen = outBits.length)
    (hAPEndEx : c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 2 * bankSz w)
    (hUnpEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits)
    (hR2Ex : ∀ i : Fin R₂.r, c_ex.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i)
    (hMem2Ex : ∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = snap₂'.data.mem u)
    (hTimeEx : c_ex.time +
      (2 * tR2' + flatCliPrimStepCost2 0 R₂ * qP2' +
        flatCliSessStepCost n_sess nAns_sess R₂ * sessRem' + 12 * wP2') +
      parentReserve st' + 39 ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
      (foldSub HE.simMPrim
        (fun sq ⟨s, r⟩ K => match r with
          | 0 => K_halt false s
          | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
        (fun res ⟨s, _⟩ => K_halt res s)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outBits) snap₂'))
        (st', sessRem')) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hAPtrLt : c_ex.data.regs regAPtr < 15 * bankSz w := by
    obtain ⟨_, _, hDecB⟩ := hDec
    have hLenPos : 0 < outBits.length := by cases outBits <;> simp [BitCodec.decode] at hDecB ⊢
    have : 0 < wordsFor w outBits.length := by cases hL : outBits.length with | zero => omega | succ m => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
    omega
  obtain ⟨s5, eExt, hpc5, hBit5, hFr5, hmem5, _, _, htc5, ht5⟩ :=
    extractBoolBitCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) hw1
      (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))
      (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))
      E.hProgR1Ext c_ex hpcEx hGEx.hZero hGEx.hOne (by omega)
  let c_dn := RAMCfg.mk E.doneEntryPC s5.data (s5.time + 1) s5.queries s5.touched
  have eJmp : ramExec (spec := spec_out) w p maxTime s5 = ramExec w p maxTime c_dn := by
    simpa [c_dn, hpc5] using exec_jump (spec := spec_out) s5 (by rw [hpc5]; exact E.hpR1HaltJmp) (by omega)
  rw [eExt, eJmp]; rw [hALEx, hUnpEx] at hBit5
  have hGDn : GlobalStateInv w c_dn := fsp_mkGInv_frame (W := [fcBit2]) hGEx
    (fun rg h => hFr5 rg (by simpa using h))
    (reg_not_mem_of_val (by fspc2b_val)) (reg_not_mem_of_val (by fspc2b_val))
    (reg_not_mem_of_val (by fspc2b_val)) (fun cls => reg_not_mem_of_val (by fspc2b_val))
    (fun a => by change s5.data.mem a < 2 ^ w; rw [hmem5]; exact hGEx.hMemFits a)
    (fun a ha => (Finset.mem_insert.1 (htc5 ha)).elim (fun h => h ▸ hAPtrLt) (hGEx.hTouched a))
  have hParDn : parentInv st' c_dn := E.hParentPres hParEx
    (fun rg hAbv => by obtain ⟨hFA, _⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFr5 rg (hFA _))
    (fun _ _ => by change s5.data.mem _ = _; rw [hmem5])
  exact E.execR2Finish tR2' qP2' wP2' snap₂' (decodeOrDefault false outBits)
    st' sessRem' cap0' cap1' c_dn (S.hR2PostToFin _ _ _ _ _ _ hIP') hFS2' hGDn hParDn rfl
    ((hFr5 _ (reg_ne_of_val (by fspc2b_val))).trans hC0Ex) ((hFr5 _ (reg_ne_of_val (by fspc2b_val))).trans hC1Ex)
    ((hFr5 _ (reg_ne_of_val (by fspc2b_val))).trans hBk2Ex) hBit5
    ((hFr5 _ (reg_ne_of_val (by fspc2b_val))).trans hSCEx) hFitSC'
    (fun i => (hFr5 _ (reg_ne_of_val (by fspc2b_val))).trans (hR2Ex i))
    (fun u hu => by change s5.data.mem _ = _; rw [hmem5]; exact hMem2Ex u hu) (by dsimp only [c_dn]; omega)

set_option maxHeartbeats 3200000 in
set_option linter.unusedSimpArgs false in
/-- Stage-2 CLI `R₁` phase execution engine (`R₁.initP`, `R₁.handleP`, `R₁.finishP` in Bank `1`).
Accepts any starting `(fuel, qP_init, qG_init_u, wP_init, c₀)` at `uR1PC + callOff2 p₁ c₀.pc`,
covering BOTH fresh phase invocations and mid-phase resumes after `R₂.resumeP`. -/
theorem flatCliR1Phase2_exec {T_r1 qG_max : ℕ}
    (E : FlatCliStage2Env (Q_P_sub := Q_P_sub) (extraRets := extraRets) (p := p)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt)
    -- Target R₁ phase
    (ph1Idx : Fin 3) (uR1PC exitPC : ℕ) (p₁ : RAMProgram R₁.r)
    (hR1DispAt : E.r1DispPCs[ph1Idx.val]'(by have := E.hR1DispLen; omega) = relocCallDispPC2 uR1PC p₁)
    (hSitesFit1 : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hDispLe1 : advDispFuel (advQuerySitesAux 0 p₁).length ≤ flatCliDispR1 R₁)
    (hProgR1 : ProgAt p uR1PC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
        uR1PC E.r1QRouterPC exitPC faultPC p₁))
    -- Continuations & invariants
    (g1KindOK : Fin K₁ → Prop)
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {tR1_0 qP1_0 qG1_0 wP1_0 tReserve : ℕ}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ Q_P1_tot)
    (rem₁_0 : Fin K₁ → ℕ) (hKB : ∀ k₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    -- Starting state
    (fuel qP_init qG_init_u wP_init qF2_init tR2_init qP2_init wP2_init : ℕ)
    (rem₁_init : Fin K₁ → ℕ) (c₀ : RAMCfg R₁.r) (snap₂_init : RAMSnapshot R₂.r)
    (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hFitsC0 : RAMDataFits w c₀.data)
    (hHR1 : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T_r1 T_r1 (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
      post₁ fuel qP_init qG_init_u wP_init c₀)
    (hCR1 : ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T_r1
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuel c₀)
    (hDecInit : RemDecN g1KindOK qG_init_u rem₁_0 rem₁_init)
    (hInvPostInit : InvPost qF2_init rem₁_init tR2_init qP2_init wP2_init snap₂_init)
    (hFitsS2Init : RAMDataFits w snap₂_init.data)
    (hFitF2Init : Fits w qF2_init) (hFitSC0 : Fits w sessRem₀)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in)
    (hpcIn : c_in.pc = uR1PC + callOff2 p₁ c₀.pc)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk1In : c_in.data.regs fcBank1 = bankSz w) (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hPh1In : c_in.data.regs fcR1SavePh = ph1Idx.val)
    (hF2In : c_in.data.regs fcFuel2P = qF2_init)
    (hSCIn : c_in.data.regs fcSessCap = sessRem₀)
    (hR1In : ∀ i : Fin R₁.r, c_in.data.regs (embFlatR1 hr₁ i) = c₀.data.regs i)
    (hMem1In : ∀ u < bankSz w, c_in.data.mem (bankSz w + u) = c₀.data.mem u)
    (hR2In : ∀ i : Fin R₂.r, c_in.data.regs (embFlatR2 hr₂ i) = snap₂_init.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap₂_init.data.mem u)
    (hTimeIn : c_in.time +
      (2 * tR1_0 + flatCliPrimStepCost1 0 R₁ * qP1_0 +
        flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1_0 + 12 * wP1_0) +
      (2 * tR2_init + flatCliPrimStepCost2 0 R₂ * qP2_init +
        flatCliSessStepCost n_sess nAns_sess R₂ * sessRem₀ + 12 * wP2_init) +
      tReserve + parentReserve st₀ + 15 ≤
      maxTime + 2 * c₀.time + flatCliPrimStepCost1 0 R₁ * qP_init +
        flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG_init_u + 12 * wP_init)
    (hExitR1 : ∀ (outBits : List Bool) (c₀' : RAMCfg R₁.r) (tU qP qG wP : ℕ)
      (qF2' tR2' qP2' wP2' : ℕ) (rem₁' : Fin K₁ → ℕ) (snap₂' : RAMSnapshot R₂.r)
      (st' : σ_ext) (sessRem' cap0' cap1' : ℕ) (c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      post₁ outBits ⟨c₀'.data, c₀'.touched⟩ tU qP qG wP →
      RAMDataFits w c₀'.data → RAMDataFits w snap₂'.data →
      tU ≤ tR1_0 → qP ≤ qP1_0 → qG ≤ qG1_0 → qG ≤ qG_max → wP ≤ wP1_0 →
      RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' →
      Fits w qF2' → sessRem' ≤ sessRem₀ →
      GlobalStateInv w c_ex → parentInv st' c_ex → c_ex.pc = exitPC →
      c_ex.data.regs (capReg 0) = cap0' → c_ex.data.regs (capReg 1) = cap1' →
      c_ex.data.regs fcBank1 = bankSz w → c_ex.data.regs fcBank2 = 2 * bankSz w →
      c_ex.data.regs fcFuel2P = qF2' → c_ex.data.regs fcSessCap = sessRem' →
      c_ex.data.regs regALen = outBits.length →
      bankSz w ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 2 * bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R₁.r, c_ex.data.regs (embFlatR1 hr₁ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (bankSz w + u) = c₀'.data.mem u) →
      (∀ i : Fin R₂.r, c_ex.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = snap₂'.data.mem u) →
      (∀ j : Fin r_A, c_ex.data.regs (fAAdv j) = c_in.data.regs (fAAdv j)) →
      (∀ ci (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
        c_ex.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci)) →
      (∀ u < bankSz w, c_ex.data.mem u = c_in.data.mem u) →
      (∀ j < slotWords, c_ex.data.mem (flatSlot w slotWords 0 + j) = c_in.data.mem (flatSlot w slotWords 0 + j)) →
      c_ex.time +
        (2 * (tR1_0 - tU) + flatCliPrimStepCost1 0 R₁ * (qP1_0 - qP) +
          flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1_0 - qG) + 12 * (wP1_0 - wP)) +
        (2 * tR2' + flatCliPrimStepCost2 0 R₂ * qP2' +
          flatCliSessStepCost n_sess nAns_sess R₂ * sessRem' + 12 * wP2') +
        tReserve + parentReserve st' + 7 ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
        (foldSub HE.simMPrim
          (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
            | 0 => K_halt false sr.1
            | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r')))
          (fun b sr => K_halt b sr.1)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (onHalt outBits c₀' qF2' snap₂'))
          (st', sessRem'))) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub HE.simMPrim
        (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
          | 0 => K_halt false sr.1
          | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r')))
        (fun b sr => K_halt b sr.1)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
            (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt fuel c₀ qF2_init snap₂_init))
        (st₀, sessRem₀)) := by
  let E2 := E.toR2Env
  have hR2FinE := E.execR2Finish
  rcases E with ⟨hMode, doneEntryPC, uR2FinPC, pausedEntryPC, uR2ResPC, resAbortChkPC, r1GameRetPC,
    advBasePC, advQBridgePC, uR1HandlePC, advQRetPC, advHaltPC, advFuelZeroPC, uR1FinPC, r1HaltPC,
    r1FuelZeroPC, abortSubPC, r1QRouterPC, uR2PostPC, postAbortChkPC, sessRouterPC, sessBridgePC,
    qRetPC, r1PrimCallPC, r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC, r1DispIdxPC,
    r2DispPCs, r1DispPCs, hUFinEq, hUR2ResEq, hR1GREq, hUHandleEq, hAdvFZEq, hUR1FinEq, hR2PostEq,
    hBridgeEq, hPrimEq, hHybEq, hR2DispEq, hR1DispEq, hCallerFit, H, hR2DispLen, hR2Disp0,
    hR2Disp1, hR2Disp2, hR1DispLen, hR1Disp1, hR1Disp2, hProgDoneLoad, hProgR2Fin, hProgFlip,
    hpResPh, hProgR2Res, hpResAb, hProgGameRet, hProgAdv, hProgAdvQB, hProgR1Handle, hProgAdvQR,
    hProgAdvHalt, hProgR1Fin, hProgR1Ext, hpR1HaltJmp, hpR1FZSet, hpR1FZJmp, hProgAbort,
    hProgR1Router, hProgR2Post, hpPostAb, hpPostJmp, hProgSessRouter, hProgSessBridge, hProgQRet,
    hProgR1Prim, hProgPrim, hParentPres, hStepGame, hExitH⟩
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hNE1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) :=
    shortAnsNonemptyAt_sum S.hShortNEMPrim S.hShortNEG1
  have hHR1' := ramRunHaltsFlat_with_dataFits hFitsC0 hHR1
  have hPostB4 : ∀ o sn tU qP qG wP, (post₁ o sn tU qP qG wP ∧ RAMDataFits w sn.data) →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ wP ≤ wP1_0 :=
    fun o sn tU qP qG wP h =>
      let ⟨h1, h2, h3, _, h5⟩ := hPostB o sn tU qP qG wP h.1; ⟨h1, h2, h3, h5⟩
  have hPostB_qG : ∀ o sn tU qP qG wP, (post₁ o sn tU qP qG wP ∧ RAMDataFits w sn.data) →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0 :=
    fun o sn tU qP qG wP h =>
      let ⟨h1, h2, _, h4, h5⟩ := hPostB o sn tU qP qG wP h.1; ⟨h1, h2, h4, h5⟩
  have hFoldEq := foldSub_flatCliStage2R1Run_eq S
    (fun o sn tU qP qG wP h => (hPostB o sn tU qP qG wP h).2.2.2.1)
    rem₁_0 hKB HE.simMPrim stepGame K_halt onHalt fuel qP_init qG_init_u wP_init qF2_init
    tR2_init qP2_init wP2_init rem₁_init c₀ snap₂_init (st₀, sessRem₀) hHR1 hCR1 hDecInit hInvPostInit
  refine Eq.ndrec (motive := fun x =>
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in)) x)
    ?_ hFoldEq.symm
  obtain ⟨hProgPrimR2, hPIdxR1_0⟩ := ProgAt.split_append hProgPrim
  have hPIdxR1 : ProgAt p r1DispIdxPC (idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC) := by
    convert hPIdxR1_0 using 1
    simp only [List.length_append, List.length_cons, List.length_nil, flatHybCallCode_length,
      idxTableCode_length, hR2DispLen]; omega
  obtain ⟨hPPrimHdr3, _⟩ := ProgAt.split_append hProgPrimR2
  obtain ⟨hPPrimHdr2, hPHybBr0⟩ := ProgAt.split_append hPPrimHdr3
  obtain ⟨hPSet0, hPHyb0⟩ := ProgAt.split_append hPPrimHdr2
  have hPHyb : ProgAt p (primCallPC + 1)
      (flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC) := by
    convert hPHyb0 using 1; simp only [List.length_cons, List.length_nil]; omega
  have hpHybBr : p[hybRetPC]? = some (.branch (.eq fcHybOwner regZero) r1DispIdxPC) := by
    simpa [List.length_append, List.length_cons, List.length_nil, flatHybCallCode_length,
      show r2PrimCallPC + 2 + 68 = hybRetPC by omega] using hPHybBr0 0 (by simp)
  have hCallerLt : 0 < ([primCallPC + 1 + 34] ++ extraRets).length := by simp
  have hRetTarget : ([primCallPC + 1 + 34] ++ extraRets)[0]'hCallerLt = primCallPC + 1 + 34 := rfl
  have hPrim1Eq : flatCliPrimStepCost1 0 R₁ = 110 + 2 * flatCliDispR1 R₁ := by
    unfold flatCliPrimStepCost1; omega
  have hG1CostEq : flatCliR1G1StepCost w n_1 nAns_1 R₁ =
      160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁ := rfl
  let σ_r1 := (σ_ext × ℕ) × (ℕ × RAMSnapshot R₂.r)
  let Inv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun tU qP qG wP c0 c1 st c_L =>
      c_L.data.regs regZero = 0 ∧ c_L.data.regs regOne = 1 ∧ c_L.data.regs regW = w ∧
      (∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) → c_L.data.mem a < 2 ^ w) ∧
      (∀ a ∈ c_L.touched, a < 15 * bankSz w) ∧
      (∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))) ∧
      parentInv st.1.1 c_L ∧
      c_L.data.regs (capReg 0) = c0 ∧ c_L.data.regs (capReg 1) = c1 ∧
      c_L.data.regs fcBank1 = bankSz w ∧ c_L.data.regs fcBank2 = 2 * bankSz w ∧
      c_L.data.regs fcR1SavePh = ph1Idx.val ∧
      c_L.data.regs fcFuel2P = st.2.1 ∧ Fits w st.2.1 ∧
      c_L.data.regs fcSessCap = st.1.2 ∧ st.1.2 ≤ sessRem₀ ∧
      (∀ i : Fin R₂.r, c_L.data.regs (embFlatR2 hr₂ i) = st.2.2.data.regs i) ∧
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = st.2.2.data.mem u) ∧
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_in.data.regs (fAAdv j)) ∧
      (∀ ci (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
        c_L.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci)) ∧
      (∀ u < bankSz w, c_L.data.mem u = c_in.data.mem u) ∧
      (∀ j < slotWords, c_L.data.mem (flatSlot w slotWords 0 + j) = c_in.data.mem (flatSlot w slotWords 0 + j)) ∧
      ∃ rem₁ tR2 qP2 wP2,
        RemDecN g1KindOK qG rem₁_0 rem₁ ∧
        InvPost st.2.1 rem₁ tR2 qP2 wP2 st.2.2 ∧
        RAMDataFits w st.2.2.data ∧
        c_L.time +
          (2 * tR1_0 + flatCliPrimStepCost1 0 R₁ * qP1_0 +
            flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1_0 + 12 * wP1_0) +
          (2 * tR2 + flatCliPrimStepCost2 0 R₂ * qP2 +
            flatCliSessStepCost n_sess nAns_sess R₂ * st.1.2 + 12 * wP2) +
          tReserve + parentReserve st.1.1 + 15 ≤
          maxTime + 2 * tU + flatCliPrimStepCost1 0 R₁ * qP +
            flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG + 12 * wP
  have hExec := relocCallUnit2A_exec_foldQB (Prim := MPrimGA ℓ Pt) (G := G₁) (spec_out := spec_out)
    (bPrim := mprimAnsBudget ℓ) (ansG := ansG1) (ansOut := ansOut) (clsP := clsP)
    (σ_ext := σ_r1) (β := β)
    (embFlatR1 (r_A := r_A) hr₁) (embFlatR1_injective hr₁) (embFlatR1_ne_sys hr₁)
    fcBank1 (bankSz w) (bankSz w) uR1PC r1QRouterPC exitPC faultPC p₁
    (w := w) (T₀ := T_r1) (Q₀ := T_r1) (Sp₀ := bankSz w) (maxTime := maxTime)
    (qBufOK := flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK)
    (post₀ := fun o sn tU qP qG wP => post₁ o sn tU qP qG wP ∧ RAMDataFits w sn.data) (p := p)
    HE.simMPrim
    (cliStage2StepG1 (ansG1 := ansG1) (ansSess := ansSess) R₂
      (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip HE.simMPrim stepGame K_halt)
    Inv Rel_final
    (fun out c' st =>
      foldSub HE.simMPrim
        (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
          | 0 => K_halt false sr.1
          | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r')))
        (fun b sr => K_halt b sr.1)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (onHalt out c' st.2.1 st.2.2)) st.1)
    (fun st => K_halt false st.1.1)
    hw1 (by omega) (by unfold Fits; omega) (by unfold Fits; omega) hSitesFit1 hProgR1
    (fun hI ⟨_, _, _, hHW⟩ => by
      obtain ⟨hZ, _, _, _, _, _, _, _, _, hBk1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩ := hI
      obtain ⟨htL, hqPL, hqGL, hwPL⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hHW
      have := Nat.mul_le_mul_left (flatCliPrimStepCost1 0 R₁) hqPL
      have := Nat.mul_le_mul_left (flatCliR1G1StepCost w n_1 nAns_1 R₁) hqGL
      exact ⟨hZ, hBk1, by omega⟩)
    (fun hI ht _ htc hFr hMem => by
      obtain ⟨hZ, hO, hW, hMF, hTc, hCF, hPar, hC0, hC1, hBk1, hBk2, hPh1, hF2, hFF2, hSC, hSCLe,
        hR2, hM2, hAdv, hCtrl, hM0, hS0, rem₁, tR2, qP2, wP2, hDec, hIP, hFS2, hT⟩ := hI
      refine ⟨(hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hZ,
        (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hO,
        (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hW,
        fun a ha => by rw [hMem a (by omega)]; exact hMF a ha,
        fun a ha => (Finset.mem_union.1 (htc ha)).elim (hTc a) (fun hIco => by have := (Finset.mem_Ico.1 hIco).2; omega),
        fun cls => by rw [hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))]; exact hCF cls,
        hParentPres hPar
          (fun rg hAbv => by obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFr rg hSys.2.2.2.2.2.2.2.1 (fun _ => hFA _))
          (fun a hAbv => hMem a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))),
        (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hC0,
        (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hC1,
        (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hBk1,
        (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hBk2,
        (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hPh1,
        (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hF2, hFF2,
        (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans hSC, hSCLe,
        fun i => (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans (hR2 i),
        fun u hu => (hMem (2 * bankSz w + u) (Or.inr (by omega))).trans (hM2 u hu),
        fun j => (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans (hAdv j),
        fun ci hci hm => (hFr _ (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))).trans (hCtrl ci hci hm),
        fun u hu => (hMem u (Or.inl hu)).trans (hM0 u hu),
        fun j hj => (hMem (flatSlot w slotWords 0 + j) (Or.inr (by have := flatSlot_ge_three_bank w slotWords 0; omega))).trans (hS0 j hj),
        rem₁, tR2, qP2, wP2, hDec, hIP, hFS2, by omega⟩)
    (fun tU qP qG wP cap0' cap1' st c₀_q c_q ptr len outR outLen k hk pq rem K_after
      hFitsQ _ _ hct _ _ hDec hQBuf _ hAnsAll
      hpcCq hZq hALQ hAPGe hAPEnd hUnpQ hAOQ hRTQ hR1Q hMem1Q ⟨c_pre, hIPre, htQ, _, htcQ, hmemQ, hFrQ⟩ hKAfter => by
      obtain ⟨hZ, hO, hW, hMF, hTc, hCF, hPar, hC0, hC1, hBk1, hBk2, hPh1, hF2, hFF2, hSC, hSCLe,
        hR2, hM2, hAdv, hCtrl, hM0, hS0, rem₁, tR2, qP2, wP2, hDecN, hIP, hFS2, hT⟩ := hIPre
      intro hQB0 hQB1
      obtain ⟨hCap0Pos, hQBNext⟩ := HE.hSimQB pq K_after cap0' cap1' hQB0 hQB1
      have hG_q : GlobalStateInv w c_q :=
        flatBank_mkGInv hFitsQ.2 hMem1Q hZq ((hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hO)
          ((hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hW) (fun a ha => by rw [hmemQ]; exact hMF a (by omega))
          (fun a ha => by rw [htcQ] at ha; exact hTc a ha)
          (fun cls => by rw [hFrQ _ (fsp_notMem5_cap cls)]; exact hCF cls)
      have hRawEq : unpackWords w c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len) =
          false :: BitCodec.encode pq := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
      have hQLenEq : c₀_q.data.regs len = (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)).length := by
        have h1 := unpackWords_length hw0 c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)
        rw [hRawEq] at h1; exact h1.symm
      obtain ⟨a₀, ha₀⟩ := S.hShortNEMPrim pq
      obtain ⟨_, _, hIco0, _, hH₀⟩ := hAnsAll ⟨a₀, ha₀⟩
      obtain ⟨htLe₀, hqPLe₀, hqGLe₀, hwPLe₀⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hH₀
      obtain ⟨hFitQ, hBankQ, hAnsFit⟩ := S.hMPrimFit pq (Or.inr (by omega))
      have hMulP₀ := Nat.mul_le_mul_left (flatCliPrimStepCost1 0 R₁) hqPLe₀; rw [Nat.mul_succ] at hMulP₀
      have hMulG₀ := Nat.mul_le_mul_left (flatCliR1G1StepCost w n_1 nAns_1 R₁) hqGLe₀
      have hOutLt : c₀_q.data.regs outR < bankSz w := flatOutR_lt_of_ico_cons hw0 hIco0
      obtain ⟨nextD, hSimEq, hNextSpec⟩ := flatR1MPrim_step (G₁ := G₁) (spec_out := spec_out)
        (maxTime := maxTime) HE G_geom hMode hCallerLt hRetTarget hFit0 H hProgR1Router hProgR1Prim
        (by change p[primCallPC]? = _; rw [hPrimEq]; exact hPSet0 1 (by simp))
        hPHyb hpHybBr hPIdxR1 ph1Idx hR1DispLen hR1DispAt pq rem c_q hG_q hpcCq
        ((hFrQ _ (fsp_notMem5_cap 0)).trans hC0) hCap0Pos
        ((hFrQ _ (fsp_notMem5_fA _)).trans hPh1) hALQ (by omega)
        (by rw [hUnpQ, hRawEq]) (by rw [hUnpQ]; exact hDec) hAOQ hRTQ hMem1Q hOutLt
        (by rw [hQLenEq, mprim_inl_len_eq]; exact hFitQ)
        (by rw [hQLenEq, mprim_inl_len_eq]; exact hBankQ)
        (by dsimp only at htLe₀ hwPLe₀; omega)
        (fun a ha => by
          obtain ⟨_, _, hIcoOut, _, hH1⟩ := hAnsAll ⟨a, ha⟩
          obtain ⟨ht1, hqP1, hqG1, hwP1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hH1
          have hMP1 := Nat.mul_le_mul_left (flatCliPrimStepCost1 0 R₁) hqP1; rw [Nat.mul_succ] at hMP1
          have hMG1 := Nat.mul_le_mul_left (flatCliR1G1StepCost w n_1 nAns_1 R₁) hqG1
          dsimp only at ht1 hwP1 hIcoOut
          obtain ⟨hFA1, hBA1⟩ := hAnsFit a ha
          exact ⟨by simpa [mprim_sigma_inl_eq] using hFA1,
            by simpa [mprim_sigma_inl_eq] using hBA1, hIcoOut, by omega⟩)
      rw [hSimEq]
      refine (CoupPure.refl _).bind fun ans _ hEq => ?_
      subst hEq
      obtain ⟨hG_d, hpc_d, hOL_d, hRT_d, hC0_d, hPh_d, hMem1_d, hMemOut_d, hFr_d, _, ht_d⟩ := hNextSpec ans
      let c_d := nextD ans
      obtain ⟨_, _, _, _, hH1⟩ := hAnsAll ans
      obtain ⟨ht1, hqP1, hqG1, hwP1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hH1
      have hMP1 := Nat.mul_le_mul_left (flatCliPrimStepCost1 0 R₁) hqP1; rw [Nat.mul_succ] at hMP1
      have hMG1 := Nat.mul_le_mul_left (flatCliR1G1StepCost w n_1 nAns_1 R₁) hqG1
      dsimp only at ht1 hwP1
      have hFr_d_fA : ∀ j : Fin (flatRShift + r_A),
          fA (r_R := rChain) j ≠ fcHybSaveOut → fA (r_R := rChain) j ≠ fcHybOwner →
          c_d.data.regs (fA j) = c_pre.data.regs (fA j) := fun j hSO hOw =>
        (hFr_d (fA j) (isHubSavedReg_fA hrChain 0 j) hSO hOw (reg_ne_of_val (by fspc2b_val))).trans (hFrQ (fA j) (fsp_notMem5_fA j))
      refine hKAfter ans c_d hpc_d hOL_d hRT_d
        (fun i => (hFr_d_fA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans
          ((hFrQ (embFlatR1 hr₁ i) (fsp_notMem5_fA _)).symm.trans (hR1Q i)))
        hMem1_d (by have := ph1Idx.isLt; dsimp only [c_d] at ht_d ⊢; omega)
        (fun c_after hpcA hMemA _ hTcA htA _ hFrA => by
          refine ⟨(hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hG_d.hZero,
            (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hG_d.hOne,
            (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hG_d.hW,
            fun a _ => by rw [hMemA]; exact hG_d.hMemFits a,
            fun a ha => by rw [hTcA] at ha; exact hG_d.hTouched a ha,
            fun cls => by rw [hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))]; exact hG_d.hCapsFit cls,
            hParentPres hPar
              (fun rg hAbv => by
                obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
                rw [hFrA rg hSys.2.2.2.2.2.2.2.1 (hFA _),
                  hFr_d rg (isHubSavedReg_of_isSavedAbove hAbv) (hFA _) (hFA _) hSys.2.2.2.2.2.2.2.2.2.2,
                  hFrQ rg (fsp_notMem5_abv hAbv)])
              (fun a hAbv => by rw [hMemA, hMemOut_d a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)) (isSavedMemAbove_not_hub G_geom hAbv), hmemQ]),
            (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hC0_d,
            (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans
              ((hFr_d (capReg 1) (isHubSavedReg_otherCap hrChain (by decide)) (reg_ne_of_val (by fspc2b_val))
                (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_cap 1)).trans hC1)),
            (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_d_fA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hBk1),
            (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_d_fA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hBk2),
            (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hPh_d,
            (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_d_fA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hF2), hFF2,
            (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_d_fA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hSC), hSCLe,
            fun i => (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_d_fA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans (hR2 i)),
            fun u hu => by rw [hMemA, hMemOut_d (2 * bankSz w + u) (Or.inr (by omega)) (Or.inl (by unfold hubBuf1Addr; omega)), hmemQ]; exact hM2 u hu,
            fun j => (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_d_fA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans (hAdv j)),
            fun ci hci hm => by
              have hne : ci ≠ 0 ∧ ci ≠ 1 := by simp at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide
              exact (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans
                ((hFr_d_fA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans (hCtrl ci hci hm)),
            fun u hu => by rw [hMemA, hMemOut_d u (Or.inl hu) (Or.inl (by unfold hubBuf1Addr; omega)), hmemQ]; exact hM0 u hu,
            fun j hj => by
              have := flatSlot_ge_three_bank w slotWords 0; have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide)
              rw [hMemA, hMemOut_d (flatSlot w slotWords 0 + j) (Or.inr (by omega)) (Or.inl (by unfold hubBuf1Addr; omega)), hmemQ]; exact hS0 j hj,
            rem₁, tR2, qP2, wP2, hDecN, hIP, hFS2,
            by have := ph1Idx.isLt; dsimp only [c_d] at ht_d htA; rw [Nat.mul_succ (flatCliPrimStepCost1 0 R₁) qP]; omega⟩)
        (hQBNext ans).1 (hQBNext ans).2)
    (fun tU qP qG wP cap0' cap1' st c₀_q c_q ptr len outR outLen k hk g1q _ K_after
      hFitsQ _ _ hct _ _ hDec hQBuf _ hAnsAll
      hpcCq hZq hALQ hAPGe hAPEnd hUnpQ hAOQ hRTQ hR1Q hMem1Q ⟨c_pre, hIPre, htQ, _, htcQ, hmemQ, hFrQ⟩ hKAfter => by
      rcases st with ⟨⟨stP, sessRem⟩, ⟨qF2, snap₂⟩⟩
      dsimp only [Inv] at hIPre
      obtain ⟨hZ, hO, hW, hMF, hTc, hCF, hPar, hC0, hC1, hBk1, hBk2, hPh1, hF2, hFF2, hSC, hSCLe,
        hR2, hM2, hAdv, hCtrl, hM0, hS0, rem₁, tR2, qP2, wP2, hDecN, hIP, hFS2, hT⟩ := hIPre
      obtain ⟨hKind1, hLenG1, hRawLen, hRawEq⟩ := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
      obtain ⟨a₁, ha₁⟩ := S.hShortNEG1 g1q
      obtain ⟨_, _, hIcoA1, _, hHA1⟩ := hAnsAll ⟨a₁, ha₁⟩
      obtain ⟨htA1, hqPA1, hqGA1, hwPA1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hHA1
      obtain ⟨_, _, hqGMaxA1, _⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB_qG hHA1
      have hMulP1 := Nat.mul_le_mul_left (flatCliPrimStepCost1 0 R₁) hqPA1
      have hMulG1 := Nat.mul_le_mul_left (flatCliR1G1StepCost w n_1 nAns_1 R₁) hqGA1; rw [Nat.mul_succ] at hMulG1
      have hUnpQCons : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
          true :: BitCodec.encode g1q := by rw [hUnpQ, hRawEq]; rfl
      have hG_q : GlobalStateInv w c_q :=
        flatBank_mkGInv hFitsQ.2 hMem1Q hZq ((hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hO)
          ((hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hW) (fun a ha => by rw [hmemQ]; exact hMF a (by omega))
          (fun a ha => by rw [htcQ] at ha; exact hTc a ha)
          (fun cls => by rw [hFrQ _ (fsp_notMem5_cap cls)]; exact hCF cls)
      have hPar_q : parentInv stP c_q :=
        hParentPres hPar (fun rg hAbv => hFrQ rg (fsp_notMem5_abv hAbv)) (fun _ _ => by rw [hmemQ])
      have hFitSR : Fits w sessRem := by unfold Fits at hFitSC0 ⊢; omega
      cases qF2 with
      | zero =>
          dsimp only [cliStage2StepG1]
          have hAPtrLt : c_q.data.regs regAPtr < 15 * bankSz w := by
            have : 1 ≤ wordsFor w (c_q.data.regs regALen) := by rw [hALQ, hRawLen, wordsFor_succ hw0]; exact Nat.succ_pos _
            omega
          obtain ⟨c_fz, eFZ, hG_fz, hpc_fz, hmem_fz, _, ht_fz, hFr_fz⟩ :=
            flatR1GameQCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) G_geom
              (reg_ne_of_val (by fspc2b_val)) hProgR1Router (BitCodec.encode g1q) c_q hG_q hpcCq hUnpQCons hAPtrLt
              ((hFrQ _ (fsp_notMem5_fA _)).trans hF2) (by dsimp only at htA1 hwPA1; omega)
          let c_b0 := RAMCfg.mk (r1FuelZeroPC + 1) (c_fz.data.set fcBit2 0) (c_fz.time + 1) c_fz.queries c_fz.touched
          let c_dn := RAMCfg.mk doneEntryPC c_b0.data (c_b0.time + 1) c_b0.queries c_b0.touched
          have eB0 : ramExec (spec := spec_out) w p maxTime c_fz = ramExec w p maxTime c_b0 := by
            simpa [c_b0, hpc_fz] using exec_const (spec := spec_out) c_fz (by rw [hpc_fz]; exact hpR1FZSet) hFit0 (by dsimp only at htA1 hwPA1; omega)
          have eJmp : ramExec (spec := spec_out) w p maxTime c_b0 = ramExec w p maxTime c_dn :=
            exec_jump c_b0 hpR1FZJmp (by dsimp [c_b0] at *; omega)
          rw [eFZ, eB0, eJmp]
          have hFrDn : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
              rg ≠ fcBit2 → rg ≠ regTmp1 → c_dn.data.regs rg = c_q.data.regs rg := fun rg nB nT1 => by
            dsimp only [c_dn, c_b0, RAMData.set]; rw [Function.update_of_ne nB]; exact hFr_fz rg nT1
          have hGDn : GlobalStateInv w c_dn := fsp_mkGInv_frame (W := [fcBit2, regTmp1]) hG_q
            (fun rg h => hFrDn rg (by simp at h; exact h.1) (by simp at h; exact h.2))
            (reg_not_mem_of_val (by fspc2b_val)) (reg_not_mem_of_val (by fspc2b_val))
            (reg_not_mem_of_val (by fspc2b_val)) (fun cls => reg_not_mem_of_val (by fspc2b_val))
            hG_fz.hMemFits hG_fz.hTouched
          have hParDn : parentInv stP c_dn := hParentPres hPar_q
            (fun rg hAbv => by obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrDn rg (hFA _) hSys.2.2.2.2.2.2.2.1)
            (fun _ _ => by change c_fz.data.mem _ = _; rw [hmem_fz])
          exact hR2FinE tR2 qP2 wP2 snap₂ false stP sessRem cap0' cap1' c_dn
            (S.hR2PostToFin _ _ _ _ _ _ hIP) hFS2 hGDn hParDn rfl
            ((hFrDn _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_cap 0)).trans hC0))
            ((hFrDn _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_cap 1)).trans hC1))
            ((hFrDn _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hBk2))
            (by simp [c_dn, c_b0, RAMData.set])
            ((hFrDn _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hSC))
            hFitSR
            (fun i => (hFrDn _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans (hR2 i)))
            (fun u hu => by change c_fz.data.mem _ = _; rw [hmem_fz, hmemQ]; exact hM2 u hu)
            (by dsimp only [c_dn, c_b0]; dsimp only at htA1 hwPA1; omega)
      | succ qF2' =>
          dsimp only [cliStage2StepG1]
          have hFitF2' : Fits w qF2' := by unfold Fits at hFF2 ⊢; omega
          have hQLenSlot : wordsFor w (c_q.data.regs regALen) ≤ slotWords := by
            rw [hALQ, hRawLen]; exact (wordsFor_mono w (n₂ := n_1 + nAns_1 + 2) (by omega)).trans S.hSlotG1
          have hQLenBank : 1 + wordsFor w (BitCodec.encode g1q).length ≤ bankSz w :=
            le_trans (Nat.add_le_add_left (wordsFor_mono w hLenG1) 1) S.hBankG1
          have hFitQLen : Fits w (c_q.data.regs regALen) := by
            rw [hALQ, hRawLen]; have hF := S.hFitG1; unfold Fits at hF ⊢; omega
          have hDivG1 : (BitCodec.encode g1q).length / w ≤ n_1 / w := Nat.div_le_div_right hLenG1
          obtain ⟨c_rq, eRq, hG_rq, hpc_rq, hF2_rq, hSO_rq, hSR_rq, hSL_rq, hPh2_rq, hmem_rq, _, ht_rq, hFr_rq⟩ :=
            flatR1GameQCode_exec_pos (spec := spec_out) (maxTime := maxTime) (fuel := qF2')
              G_geom (fun k hk => reg_ne_of_val (by fspc2b_val))
              ⟨reg_ne_of_val (by fspc2b_val), reg_ne_of_val (by fspc2b_val),
               reg_ne_of_val (by fspc2b_val), reg_ne_of_val (by fspc2b_val)⟩
              hProgR1Router (BitCodec.encode g1q) c_q hG_q hpcCq
              ((hFrQ _ (fsp_notMem5_fA _)).trans hF2) hFitF2' hFit1
              hUnpQCons (by omega) hQLenSlot hQLenBank hFitQLen (by dsimp only at htA1 hwPA1; omega)
          have hOutLt : c₀_q.data.regs outR < bankSz w := flatOutR_lt_of_ico_cons hw0 hIcoA1
          have hSO_eq : c_rq.data.regs fcR1SaveOut = bankSz w + c₀_q.data.regs outR := by
            rw [hSO_rq, hAOQ]; simp only [hOutLt, ↓reduceIte]
          have hRemPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKB hDecN (by omega) hKind1
          have hDecNext := remDecN_step hKB hDecN (by omega) hKind1
          obtain ⟨⟨c₀_post, hLoadPost, hHPost⟩, hCPost⟩ :=
            S.hR2Post qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hRemPos hLenG1
          have hCanonPost := hCPost c₀_post hLoadPost
          obtain ⟨_, _, _, hRegsC0Post, hMemC0Post⟩ := flatRamLoad_props hLoadPost
          obtain ⟨hMem2_rq0, hMem1_rq, hRawQ_rq⟩ :=
            flatR1GameQ_mem_props (mem₂ := snap₂.data.mem) hw0 hmem_rq (fun u hu => by rw [hmemQ]; exact hM2 u hu)
          have hMem2_rq : ∀ u < bankSz w, c_rq.data.mem (2 * bankSz w + u) = c₀_post.data.mem u :=
            fun u hu => (hMem2_rq0 u hu).trans (by rw [hMemC0Post])
          have hPar_rq : parentInv stP c_rq := hParentPres hPar_q
            (fun rg hAbv => by
              obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
              exact hFr_rq rg (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨hFA _, hFA _, hFA _, hFA _, hFA _, hSys.2.2.2.2.1, hSys.2.2.2.2.2.1,
                  isSavedAbove_ne_sys_work hAbv (k := 5) (by decide) (by decide) (by decide), hSys.2.1,
                  isSavedAbove_ne_sys_work hAbv (k := 3) (by decide) (by decide) (by decide), hSys.2.2.2.2.2.2.1,
                  isSavedAbove_ne_sys_work hAbv (k := 21) (by decide) (by decide) (by decide),
                  isSavedAbove_ne_sys_work hAbv (k := 19) (by decide) (by decide) (by decide),
                  hSys.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.2.1⟩))
            (fun a hAbv => by
              have := fsp_isSavedMemAbove0_not_lt4 hAbv
              have := flatSlot_end_le_four_bank G_geom (s := 4) (by decide)
              have := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
              have : wordsFor w (BitCodec.encode g1q).length ≤ slotWords := le_trans (wordsFor_mono w (by omega)) hQLenSlot
              have : wordsFor w ((BitCodec.encode g1q).length + 1) ≤ slotWords := by simpa [hALQ, hRawLen] using hQLenSlot
              rw [hmem_rq,
                writeWords_out _ (2 * bankSz w) _ a (Or.inr (by simp [packBits_length hw0]; omega)),
                writeWords_out _ (flatSlot w slotWords 4) _ a (Or.inr (by simp [packBits_length hw0]; omega)),
                writeWords_out _ (flatSlot w slotWords 2) _ a (Or.inr (by simp [packBits_length hw0]; omega))])
          rw [eRq, flatEvalRAMPhase_eq_runWithin hLoadPost, simulateQ_bind, foldSub_bind]
          have hFoldCong : ∀ {K₁ K₂ : Option (List Bool × RAMCfg R₂.r) → (σ_ext × ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β},
              (∀ r s, K₁ r s = K₂ r s) → ∀ oa st,
              foldSub HE.simMPrim (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
                | 0 => K_halt false sr.1 | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r'))) K₁ oa st =
              foldSub HE.simMPrim (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
                | 0 => K_halt false sr.1 | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r'))) K₂ oa st :=
            fun h _ _ => congrArg (fun k => foldSub HE.simMPrim _ k _ _) (funext fun r => funext fun s => h r s)
          rw [hFoldCong (K₂ := fun res sr' => match res with
            | some (respBits, c₂') => match respBits with
                | [] => K_halt false sr'.1
                | _ :: _ =>
                    let ans₁ := ws₂.game.decR g1q respBits
                    open Classical in
                    if hSh : ShortAnsAt G₁ ansG1 g1q ans₁ then
                      K_after ⟨ans₁, hSh⟩ (sr', (qF2', ⟨c₂'.data, c₂'.touched⟩))
                    else K_halt false sr'.1
            | none => K_halt false sr'.1)
            (fun res sr' => by cases res <;> simp [simulateQ_pure, foldSub_pure])]
          let tResR2 :=
            2 * (tR1_0 - tU) + flatCliPrimStepCost1 0 R₁ * (qP1_0 - qP) +
              flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1_0 - (qG + 1)) + 12 * (wP1_0 - wP) +
              tReserve + (53 + 21 * n_1 + 21 * nAns_1 + 2 * flatCliDispR1 R₁)
          have hTResEq : 2 * (tR1_0 - tU) + 2 * tU = 2 * tR1_0 := by dsimp only at htA1; omega
          have hPResEq : flatCliPrimStepCost1 0 R₁ * (qP1_0 - qP) + flatCliPrimStepCost1 0 R₁ * qP =
              flatCliPrimStepCost1 0 R₁ * qP1_0 := by rw [← Nat.mul_add, Nat.sub_add_cancel hqPA1]
          have hGResEq : flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1_0 - (qG + 1)) +
              flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG + 1) =
              flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1_0 := by rw [← Nat.mul_add, Nat.sub_add_cancel hqGA1]
          have hWResEq : 12 * (wP1_0 - wP) + 12 * wP = 12 * wP1_0 := by omega
          refine flatR2Phase2_exec_gen E2 1 (by dsimp [E2, FlatCliStage2Env.toR2Env]; omega) (by decide) uR2PostPC postAbortChkPC
            R₂.handlePostP hR2Disp1 S.hR2PostSitesFit (flatModelDispR_ge_post R₂) hProgR2Post
            (tReserve := tResR2)
            (fun respBits c₂' sr' => match respBits with
              | [] => K_halt false sr'.1
              | _ :: _ =>
                  let ans₁ := ws₂.game.decR g1q respBits
                  open Classical in
                  if hSh : ShortAnsAt G₁ ansG1 g1q ans₁ then
                    K_after ⟨ans₁, hSh⟩ (sr', (qF2', ⟨c₂'.data, c₂'.touched⟩))
                  else K_halt false sr'.1)
            (fun sr' => K_halt false sr'.1)
            (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (S.hInvW.2.2.2.2.1 _ _ _ _ _ _ hIP)
            snap₂ (BitCodec.encode g1q) c₀_post hLoadPost hFS2 hHPost hCanonPost
            stP sessRem cap0' cap1' c_rq hG_rq hPar_rq (hpc_rq.trans hR2PostEq)
            ((hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_cap 0)).trans hC0))
            ((hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_cap 1)).trans hC1))
            ((hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hBk2))
            hPh2_rq
            ((hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hSC))
            hFitSR
            (fun i => (hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans ((hR2 i).trans (by rw [hRegsC0Post]))))
            hMem2_rq (by dsimp only [tResR2]; rw [Nat.mul_succ] at hGResEq; omega) ?_
          intro respBits c₂' tU2 qP2_u _ wP2_u st' sessRem' cap0'' cap1'' c_ex hPostOut hFitsC2'
            htU2 hqP2_u hwP2_u hSCLe' hG_ex hPar_ex hpc_ex hC0_ex hC1_ex hBk2_ex hSC_ex hAL_ex
            hAPGe_ex hAPEnd_ex hUnp_ex hR2_ex hMem2_ex hFr_ex hMemOut_ex hTime_ex
          cases respBits with
          | nil =>
              let c_ab := RAMCfg.mk abortSubPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
              have eAb : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_ab := by
                simpa [c_ab, hpc_ex] using exec_branch_eq_true (spec := spec_out) c_ex
                  (by rw [hpc_ex]; exact hpPostAb) (by rw [hAL_ex, hG_ex.hZero]; rfl) (by dsimp only [tResR2] at hTime_ex; omega)
              rw [eAb]
              exact E2.execAbort { hG_ex with } (hParentPres hPar_ex (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0_ex hC1_ex
                (by dsimp only [c_ab, tResR2] at hTime_ex ⊢; omega)
          | cons b0 tl =>
              rcases hPostOut.2.2.2 with hNil | ⟨hRespLen, hPairEnc, hIPNext⟩
              · cases hNil
              · have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
                  shortAnsAt_of_pair_encode_append hRespLen hPairEnc
                dsimp only; simp only [hShort1, ↓reduceDIte]
                obtain ⟨_, _, hOutIco1, _, _⟩ := hAnsAll ⟨ws₂.game.decR g1q (b0 :: tl), hShort1⟩
                have hRespLeMax : tl.length + 1 ≤ nAns_1 := le_trans hRespLen (S.hAnsG1Le g1q hLenG1)
                let c_j := RAMCfg.mk (postAbortChkPC + 1) c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
                let c_rt := RAMCfg.mk r1GameRetPC c_j.data (c_j.time + 1) c_j.queries c_j.touched
                have eSkip : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_j := by
                  simpa [c_j, hpc_ex] using exec_branch_eq_false (spec := spec_out) c_ex
                    (by rw [hpc_ex]; exact hpPostAb) (by rw [hAL_ex, hG_ex.hZero]; simp) (by dsimp only [tResR2] at hTime_ex; omega)
                have eJmp : ramExec (spec := spec_out) w p maxTime c_j = ramExec w p maxTime c_rt :=
                  exec_jump c_j hpPostJmp (by dsimp only [c_j, tResR2] at hTime_ex ⊢; omega)
                have hG_rt : GlobalStateInv w c_rt := { hG_ex with }
                have hFrExFA : ∀ (j : Fin (flatRShift + r_A)),
                    (j.val < 256 ∨ (512 ≤ j.val ∧ j.val ≠ 512 ∧ j.val ≠ 513 ∧ j.val ≠ 529 ∧ j.val ≠ 530 ∧ j.val ≠ 531 ∧ j.val ≠ 533)) →
                    c_ex.data.regs (fA j) = c_rq.data.regs (fA j) := fun j hj =>
                  hFr_ex j (reg_ne_of_val (by fspc2b_val)) (fun _ => reg_ne_of_val (by fspc2b_val))
                    (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))
                    (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))
                    (fun _ => reg_ne_of_val (by fspc2b_val))
                have hPh1_rt : c_rt.data.regs fcR1SavePh = ph1Idx.val :=
                  (hFrExFA _ (Or.inr (by simp))).trans ((hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hPh1))
                have hSO_rt : c_rt.data.regs fcR1SaveOut = bankSz w + c₀_q.data.regs outR := (hFrExFA _ (Or.inr (by simp))).trans hSO_eq
                have hSR_rt : c_rt.data.regs fcR1SaveRet = k := (hFrExFA _ (Or.inr (by simp))).trans (hSR_rq.trans hRTQ)
                have hSL_rt : c_rt.data.regs fcR1SaveQLen = (BitCodec.encode g1q).length + 1 := (hFrExFA _ (Or.inr (by simp))).trans hSL_rq
                have hPairFull : BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ :
                    Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q') =
                    (true :: BitCodec.encode g1q) ++ (b0 :: tl) := by rw [r1_sigma_inr_eq, hPairEnc]; rfl
                have hRawQ_rt : unpackWords w c_rt.data.mem (flatSlot w slotWords 2)
                    (true :: BitCodec.encode g1q).length = true :: BitCodec.encode g1q := by
                  have hWL : wordsFor w ((BitCodec.encode g1q).length + 1) ≤ slotWords := by simpa [hALQ, hRawLen] using hQLenSlot
                  have := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
                  exact (unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj => by
                    simp only [List.length_cons] at hj; exact hMemOut_ex _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).trans (hRawQ_rq hQLenBank hWL)
                have hMem1Ex : ∀ u < bankSz w, c_ex.data.mem (bankSz w + u) = c₀_q.data.mem u := fun u hu =>
                  (hMemOut_ex (bankSz w + u) (Or.inl (by omega))).trans ((hMem1_rq u hu).trans (hMem1Q u hu))
                obtain ⟨c_gr, eRet, hG_ret, hpc_ret, hOL_ret, hRT_ret, hMem1_ret, hMemOut1_ret, _, ht_ret, hFr_ret⟩ :=
                  flatR1GameRet_bankStep (spec := spec_out) (maxTime := maxTime) G_geom hR1DispLen
                    hProgGameRet ph1Idx hR1DispAt c_rt hPairFull (by rw [hPairFull]; simp)
                    hG_rt rfl hPh1_rt hSO_rt hSR_rt hSL_rt hAL_ex hRawQ_rt (by change unpackWords w c_ex.data.mem _ _ = _; exact hUnp_ex)
                    hMem1Ex hOutIco1 ((wordsFor_mono w (n₂ := n_1 + nAns_1 + 2) (by simp; omega)).trans S.hSlotG1)
                    hAPGe_ex (by change c_ex.data.regs regAPtr + wordsFor w (b0 :: tl).length ≤ _; omega)
                    (by have hF := S.hFitG1; unfold Fits at hF ⊢; simp only [List.length_cons]; omega)
                    (by dsimp only [c_rt, c_j, tResR2] at hTime_ex ⊢; simp only [List.length_cons]; omega)
                rw [eSkip, eJmp, eRet]
                refine hKAfter ⟨ws₂.game.decR g1q (b0 :: tl), hShort1⟩
                  ((st', sessRem'), (qF2', ⟨c₂'.data, c₂'.touched⟩)) cap0'' cap1'' c_gr
                  hpc_ret hOL_ret hRT_ret
                  (fun i => (hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans
                    ((hFrExFA _ (Or.inl (by simp only [Fin.val_mk]; have := i.isLt; omega))).trans ((hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans (hR1Q i))))
                  hMem1_ret
                  (by dsimp only [c_rt, c_j, tResR2] at ht_ret hTime_ex ⊢; simp only [List.length_cons] at ht_ret; omega)
                  (fun c_after hpcA hMemA _ hTcA htA _ hFrA => by
                    refine ⟨(hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hG_ret.hZero,
                      (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hG_ret.hOne,
                      (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hG_ret.hW,
                      fun a _ => by rw [hMemA]; exact hG_ret.hMemFits a,
                      fun a ha => by rw [hTcA] at ha; exact hG_ret.hTouched a ha,
                      fun cls => by rw [hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))]; exact hG_ret.hCapsFit cls,
                      hParentPres hPar_ex
                        (fun rg hAbv => by
                          obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
                          rw [hFrA rg hSys.2.2.2.2.2.2.2.1 (hFA _),
                            hFr_ret rg (by simp [hSys.2.2.2.2.1, hSys.2.2.2.2.2.1,
                              isSavedAbove_ne_sys_work hAbv (k := 5) (by decide) (by decide) (by decide),
                              hSys.2.1, hSys.2.2.1, hSys.2.2.2.2.2.2.1,
                              isSavedAbove_ne_sys_work hAbv (k := 19) (by decide) (by decide) (by decide),
                              hSys.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.2.1, hSys.2.2.2.1])])
                        (fun a hAbv => by rw [hMemA, hMemOut1_ret a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))]),
                      (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans hC0_ex),
                      (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans hC1_ex),
                      (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans
                        ((hFrExFA _ (Or.inr (by simp))).trans ((hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hBk1)))),
                      (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans hBk2_ex),
                      (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans hPh1_rt),
                      (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans
                        ((hFrExFA _ (Or.inr (by simp))).trans hF2_rq)), hFitF2',
                      (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans hSC_ex),
                      hSCLe'.trans hSCLe,
                      fun i => (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans (hR2_ex i)),
                      fun u hu => by rw [hMemA, hMemOut1_ret (2 * bankSz w + u) (Or.inr (by omega))]; exact hMem2_ex u hu,
                      fun j => (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans
                        ((hFrExFA _ (Or.inr (by dsimp [flatRShift]; omega))).trans ((hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans (hAdv j))))),
                      fun ci hci hm => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                        rcases hm with rfl | rfl | rfl | rfl <;>
                          exact (hFrA _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans ((hFr_ret _ (reg_not_mem_of_val (by fspc2b_val))).trans
                            ((hFrExFA _ (Or.inr (by simp))).trans ((hFr_rq _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans (hCtrl _ hci (by simp)))))),
                      fun u hu => by
                        rw [hMemA, hMemOut1_ret u (Or.inl hu), hMemOut_ex u (Or.inl (by omega)), hmem_rq,
                          writeWords_out _ (2 * bankSz w) _ u (Or.inl (by omega)),
                          writeWords_out _ (flatSlot w slotWords 4) _ u (Or.inl (by have := flatSlot_ge_three_bank w slotWords 4; omega)),
                          writeWords_out _ (flatSlot w slotWords 2) _ u (Or.inl (by have := flatSlot_ge_three_bank w slotWords 2; omega)), hmemQ]
                        exact hM0 u hu,
                      fun j hj => by
                        have := flatSlot_ge_three_bank w slotWords 0
                        have : flatSlot w slotWords 0 + slotWords = flatSlot w slotWords 1 := by unfold flatSlot; omega
                        have : flatSlot w slotWords 0 + slotWords ≤ flatSlot w slotWords 2 := by unfold flatSlot; omega
                        have : flatSlot w slotWords 0 + slotWords ≤ flatSlot w slotWords 4 := by unfold flatSlot; omega
                        rw [hMemA, hMemOut1_ret _ (Or.inr (by omega)), hMemOut_ex _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hmem_rq,
                          writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by simp [packBits_length hw0]; omega)),
                          writeWords_out _ (flatSlot w slotWords 4) _ _ (Or.inl (by omega)),
                          writeWords_out _ (flatSlot w slotWords 2) _ _ (Or.inl (by omega)), hmemQ]
                        exact hS0 j hj,
                      Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1),
                      tR2 - tU2, qP2 - qP2_u, wP2 - wP2_u, hDecNext, hIPNext, hFitsC2',
                      by dsimp only [c_rt, c_j, tResR2] at ht_ret hTime_ex ⊢; simp only [List.length_cons] at ht_ret; omega⟩))
    (fun tU qP qG wP cap0' cap1' st outBits c₀' c_ex hPostH hpcE hALE hAPGe hAPEnd hUnpE
      hR1E hMem1E ⟨c_pre, hIPre, htE, _, htcE, hmemE, hFrE⟩ => by
      rcases st with ⟨⟨stP, sessRem⟩, ⟨qF2, snap₂⟩⟩
      dsimp only [Inv] at hIPre
      obtain ⟨hZ, hO, hW, hMF, hTc, hCF, hPar, hC0, hC1, hBk1, hBk2, _, hF2, hFF2, hSC, hSCLe,
        hR2, hM2, hAdv, hCtrl, hM0, hS0, rem₁, tR2, qP2, wP2, hDecN, hIP, hFS2, hT⟩ := hIPre
      obtain ⟨htLe, hqPLe, hqGLe, hqGMax, hwPLe⟩ := hPostB _ _ _ _ _ _ hPostH.1
      have hMulP : flatCliPrimStepCost1 0 R₁ * qP + flatCliPrimStepCost1 0 R₁ * (qP1_0 - qP) =
          flatCliPrimStepCost1 0 R₁ * qP1_0 := by rw [← Nat.mul_add, Nat.add_sub_cancel' hqPLe]
      have hMulG : flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG + flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1_0 - qG) =
          flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1_0 := by rw [← Nat.mul_add, Nat.add_sub_cancel' hqGLe]
      have hG_ex : GlobalStateInv w c_ex := flatBank_mkGInv hPostH.2.2 hMem1E
        ((hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hZ)
        ((hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hO)
        ((hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hW)
        (fun a ha => by rw [hmemE]; exact hMF a (by omega))
        (fun a ha => by rw [htcE] at ha; exact hTc a ha)
        (fun cls => by rw [hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))]; exact hCF cls)
      have hParEx : parentInv stP c_ex := hParentPres hPar
        (fun rg hAbv => by obtain ⟨_, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrE rg hSys.1 hSys.2.1)
        (fun _ _ => by rw [hmemE])
      exact hExitR1 outBits c₀' (tU + 1 + wordsFor w outBits.length) qP qG wP qF2 tR2 qP2 wP2 rem₁ snap₂
        stP sessRem cap0' cap1' c_ex hPostH.1 hPostH.2 hFS2 htLe hqPLe hqGLe hqGMax hwPLe
        hDecN hIP hFF2 hSCLe hG_ex hParEx hpcE
        ((hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hC0)
        ((hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hC1)
        ((hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hBk1)
        ((hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hBk2)
        ((hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hF2)
        ((hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans hSC)
        hALE hAPGe (by omega) hUnpE hR1E hMem1E
        (fun i => (hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans (hR2 i))
        (fun u hu => by rw [hmemE]; exact hM2 u hu)
        (fun j => (hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans (hAdv j))
        (fun ci hci hm => (hFrE _ (reg_ne_of_val (by fspc2b_val)) (reg_ne_of_val (by fspc2b_val))).trans (hCtrl ci hci hm))
        (fun u hu => by rw [hmemE]; exact hM0 u hu)
        (fun j hj => by rw [hmemE]; exact hS0 j hj) (by omega))
    fuel qP_init qG_init_u wP_init cap0 cap1 ((st₀, sessRem₀), (qF2_init, snap₂_init)) c₀ c_in
    hFitsC0 hHR1' hCR1 hpcIn hR1In hMem1In
    ⟨hGIn.hZero, hGIn.hOne, hGIn.hW, fun a _ => hGIn.hMemFits a, hGIn.hTouched, hGIn.hCapsFit, hParIn,
      hC0In, hC1In, hBk1In, hBk2In, hPh1In, hF2In, hFitF2Init, hSCIn, le_rfl,
      hR2In, hMem2In, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      rem₁_init, tR2_init, qP2_init, wP2_init, hDecInit, hInvPostInit, hFitsS2Init, hTimeIn⟩
  exact Eq.ndrec (motive := fun x =>
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in)) x)
    hExec (congrArg (fun f => foldSub HE.simMPrim _ f _ _) (by funext res st; cases res <;> rfl))

/-! ## §2. Stage-2 `R₁.finishP` → `R₂.finishP` Engine (`flatCliStage2FinRun_exec`) -/

set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
/-- Stage-2 CLI finish sequence (`uR1FinPC`): runs `R₁.finishP` via `flatCliR1Phase2_exec`,
extracts `fcBit2 := decodeOrDefault false outFin` at `r1HaltPC`, jumps to `doneEntryPC`, and runs
`R₂.finishP` via `E.execR1HaltToR2Fin`. -/
theorem flatCliStage2FinRun_exec
    (E : FlatCliStage2Env (Q_P_sub := Q_P_sub) (extraRets := extraRets) (p := p)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt)
    (qFA : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ) (rem₁ : Fin K₁ → ℕ)
    (qF2 tR2 qP2 wP2 : ℕ) (b₁ : Bool) (snap₁ : RAMSnapshot R₁.r) (c₀_fin : RAMCfg R₁.r)
    (snap₂ : RAMSnapshot R₂.r) (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ)
    (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hLoadFin : ramLoad w snap₁ [b₁] = some c₀_fin)
    (hIR1 : InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hIP : InvPost qF2 rem₁ tR2 qP2 wP2 snap₂)
    (hFitsS1 : RAMDataFits w snap₁.data) (hFitsS2 : RAMDataFits w snap₂.data)
    (hFitF2 : Fits w qF2) (hFitSC0 : Fits w sessRem₀)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in)
    (hpcIn : c_in.pc = E.uR1FinPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk1In : c_in.data.regs fcBank1 = bankSz w) (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hPh1In : c_in.data.regs fcR1SavePh = 2)
    (hF2In : c_in.data.regs fcFuel2P = qF2) (hSCIn : c_in.data.regs fcSessCap = sessRem₀)
    (hR1In : ∀ i : Fin R₁.r, c_in.data.regs (embFlatR1 hr₁ i) = c₀_fin.data.regs i)
    (hMem1In : ∀ u < bankSz w, c_in.data.mem (bankSz w + u) = c₀_fin.data.mem u)
    (hR2In : ∀ i : Fin R₂.r, c_in.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap₂.data.mem u)
    (hTimeIn : c_in.time +
      (2 * tR1 + flatCliPrimStepCost1 0 R₁ * qP1 +
        flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1 + 12 * wP1) +
      (2 * tR2 + flatCliPrimStepCost2 0 R₂ * qP2 +
        flatCliSessStepCost n_sess nAns_sess R₂ * sessRem₀ + 12 * wP2) +
      parentReserve st₀ + 50 ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub HE.simMPrim
        (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
          | 0 => K_halt false sr.1
          | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r')))
        (fun b sr => K_halt b sr.1)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatCliStage2FinRun (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁ R₂
            (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip b₁ snap₁ qF2 snap₂))
        (st₀, sessRem₀)) := by
  obtain ⟨⟨c₀', hLoad', hHFin⟩, hCFin⟩ := S.hR1Fin qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
  have hEqC0 : c₀' = c₀_fin := Option.some.inj (hLoad'.symm.trans hLoadFin)
  subst c₀'
  have hFitsC0 : RAMDataFits w c₀_fin.data := ramDataFits_ramLoad hFitsS1 hLoadFin
  have hC0pc : c₀_fin.pc = 0 := by
    simp only [ramLoad] at hLoadFin; split_ifs at hLoadFin; injection hLoadFin with h; subst h; rfl
  have hC0t : c₀_fin.time = 0 := by
    simp only [ramLoad] at hLoadFin; split_ifs at hLoadFin; injection hLoadFin with h; subst h; rfl
  unfold flatCliStage2FinRun; rw [hLoadFin]
  refine flatCliR1Phase2_exec E ⟨2, by decide⟩ E.uR1FinPC E.r1HaltPC R₁.finishP E.hR1Disp2
    S.hR1FinSitesFit (flatCliDispR1_ge_fin R₁) E.hProgR1Fin g1KindFin
    (tR1_0 := tR1) (qP1_0 := qP1) (qG1_0 := qG1) (wP1_0 := wP1) (tReserve := 35)
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    (S.hInvW.1 _ _ _ _ _ _ _ _ hIR1)
    rem₁ (S.hR1FinKindBound qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hIR1)
    (fun outFin _ _ snap₂' => flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outFin) snap₂')
    R₁.tFin 0 0 0 qF2 tR2 qP2 wP2 rem₁ c₀_fin snap₂ st₀ sessRem₀ cap0 cap1 c_in
    hFitsC0 hHFin (hCFin c₀_fin hLoadFin) (RemDecN.zero rem₁) hIP hFitsS2 hFitF2 hFitSC0
    hGIn hParIn (by rw [hpcIn, hC0pc, callOff2_zero, Nat.add_zero])
    hC0In hC1In hBk1In hBk2In hPh1In hF2In hSCIn hR1In hMem1In hR2In hMem2In
    (by simp [hC0t]; omega) ?_
  intro outBits c₀_out _ _ _ _ qF2' tR2' qP2' wP2' rem₁' snap₂' st' sessRem' cap0' cap1' c_ex
    hPostOut _ hFS2' _ _ _ _ _ _ hIP' _ hSCLe' hGEx hParEx hpcEx hC0Ex hC1Ex _ hBk2Ex _ hSCEx
    hALEx _ hAPEndEx hUnpEx _ _ hR2Ex hMem2Ex _ _ _ _ hTimeEx
  exact E.execR1HaltToR2Fin hPostOut.2.2.2.2.2 hIP' hFS2' (by unfold Fits at hFitSC0 ⊢; omega)
    hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPEndEx hUnpEx hR2Ex hMem2Ex (by omega)

/-! ## §3. Stage-2 Bank-`0` Adversary Loop Engine (`flatCliAdvLoop2_exec`) -/

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- Stage-2 Bank-`0` adversary loop (`flatCliStage2AdvLoop`): steps `p_A`, routing `G₀` queries
through `flatAdvQBridgeCode` → `R₁.handleP` (`flatCliR1Phase2_exec`, nested over `R₂.handlePostP`)
→ `flatAdvQRetCode` → `binTreeAux`, and halts / fuel-zero exits through `flatAdvHaltCode` →
`flatCliStage2FinRun_exec`. -/
theorem flatCliAdvLoop2_exec
    (E : FlatCliStage2Env (Q_P_sub := Q_P_sub) (extraRets := extraRets) (p := p)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt) :
    ∀ (fuelA qFA : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ) (rem₁ : Fin K₁ → ℕ)
      (qF2 tR2 qP2 wP2 : ℕ) (st : σ_ext) (sessRem cap0 cap1 : ℕ)
      (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r)
      (c_L : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      RAMDataFits w c_A.data → RAMDataFits w snap₁.data → RAMDataFits w snap₂.data →
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      Fits w qFA → Fits w qF2 → Fits w sessRem →
      GlobalStateInv w c_L → parentInv st c_L →
      c_L.pc = E.advBasePC + c_A.pc →
      c_L.data.regs (capReg 0) = cap0 → c_L.data.regs (capReg 1) = cap1 →
      c_L.data.regs fcBank1 = bankSz w → c_L.data.regs fcBank2 = 2 * bankSz w →
      c_L.data.regs fcFuel1A = qFA → c_L.data.regs fcFuel2P = qF2 →
      c_L.data.regs fcSessCap = sessRem →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < bankSz w, c_L.data.mem u = c_A.data.mem u) →
      (∀ i : Fin R₁.r, c_L.data.regs (embFlatR1 hr₁ i) = snap₁.data.regs i) →
      (∀ u < bankSz w, c_L.data.mem (bankSz w + u) = snap₁.data.mem u) →
      (∀ i : Fin R₂.r, c_L.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i) →
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap₂.data.mem u) →
      c_L.time + flatCliRemTime w 0 n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
          tR1 qP1 qG1 wP1 tR2 qP2 sessRem wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
        parentReserve st + 80 ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub HE.simMPrim
          (fun sq ⟨s, r⟩ K => match r with
            | 0 => K_halt false s
            | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
          (fun res ⟨s, _⟩ => K_halt res s)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (flatCliStage2AdvLoop (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w T_A p_A
              R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
              R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR
              flip fuelA c_A qFA snap₁ qF2 snap₂))
          (st, sessRem)) := by
  have hFinE := flatCliStage2FinRun_exec E
  have hR1E := fun {T_r1 qG_max} => flatCliR1Phase2_exec (T_r1 := T_r1) (qG_max := qG_max) E
  rcases E with ⟨hMode, doneEntryPC, uR2FinPC, pausedEntryPC, uR2ResPC, resAbortChkPC, r1GameRetPC,
    advBasePC, advQBridgePC, uR1HandlePC, advQRetPC, advHaltPC, advFuelZeroPC, uR1FinPC, r1HaltPC,
    r1FuelZeroPC, abortSubPC, r1QRouterPC, uR2PostPC, postAbortChkPC, sessRouterPC, sessBridgePC,
    qRetPC, r1PrimCallPC, r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC, r1DispIdxPC,
    r2DispPCs, r1DispPCs, hUFinEq, hUR2ResEq, hR1GREq, hUHandleEq, hAdvFZEq, hUR1FinEq, hR2PostEq,
    hBridgeEq, hPrimEq, hHybEq, hR2DispEq, hR1DispEq, hCallerFit, H, hR2DispLen, hR2Disp0,
    hR2Disp1, hR2Disp2, hR1DispLen, hR1Disp1, hR1Disp2, hProgDoneLoad, hProgR2Fin, hProgFlip,
    hpResPh, hProgR2Res, hpResAb, hProgGameRet, hProgAdv, hProgAdvQB, hProgR1Handle, hProgAdvQR,
    hProgAdvHalt, hProgR1Fin, hProgR1Ext, hpR1HaltJmp, hpR1FZSet, hpR1FZJmp, hProgAbort,
    hProgR1Router, hProgR2Post, hpPostAb, hpPostJmp, hProgSessRouter, hProgSessBridge, hProgQRet,
    hProgR1Prim, hProgPrim, hParentPres, hStepGame, hExitH⟩
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hFit2 : Fits w 2 := by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega
  have hDispAdvProg := progAt_advDisp_of_compileAdvUnit hProgAdv
  let σ := ℕ × ℕ × ℕ × ℕ × ℕ × (Fin K₁ → ℕ) × ℕ × ℕ × ℕ × ℕ × σ_ext × ℕ × RAMSnapshot R₁.r × RAMSnapshot R₂.r
  let ExtraInv : σ → (Fin K₀ → ℕ) → ℕ → ℕ → RAMCfg r_A →
      RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun ⟨qFA, tR1, qP1, qG1, wP1, rem₁, qF2, tR2, qP2, wP2, st, sessRem, snap₁, snap₂⟩ rem₀ cap0 cap1 c_A c_L =>
      RAMDataFits w snap₁.data ∧ RAMDataFits w snap₂.data ∧
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ ∧ InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ ∧
      Fits w qFA ∧ Fits w qF2 ∧ Fits w sessRem ∧
      parentInv st c_L ∧
      c_L.data.regs (capReg 0) = cap0 ∧ c_L.data.regs (capReg 1) = cap1 ∧
      c_L.data.regs fcBank1 = bankSz w ∧ c_L.data.regs fcBank2 = 2 * bankSz w ∧
      c_L.data.regs fcFuel1A = qFA ∧ c_L.data.regs fcFuel2P = qF2 ∧
      c_L.data.regs fcSessCap = sessRem ∧
      (∀ i : Fin R₁.r, c_L.data.regs (embFlatR1 hr₁ i) = snap₁.data.regs i) ∧
      (∀ u < bankSz w, c_L.data.mem (bankSz w + u) = snap₁.data.mem u) ∧
      (∀ i : Fin R₂.r, c_L.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i) ∧
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap₂.data.mem u) ∧
      c_L.time + flatCliRemTime w 0 n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
          tR1 qP1 qG1 wP1 tR2 qP2 sessRem wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
        parentReserve st + 80 ≤ maxTime
  let stepS : (sq : (SessGA ℓ).Domain) → σ_ext × ℕ →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext × ℕ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :=
    fun sq ⟨s, r⟩ K => match r with
      | 0 => K_halt false s
      | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r'))
  let RHS : ℕ → RAMCfg r_A → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
    fun fuelA c_A ⟨qFA, _, _, _, _, _, qF2, _, _, _, st, sessRem, snap₁, snap₂⟩ =>
      foldSub HE.simMPrim stepS (fun res ⟨s, _⟩ => K_halt res s)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatCliStage2AdvLoop (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w T_A p_A
            R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
            R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR
            flip fuelA c_A qFA snap₁ qF2 snap₂)) (st, sessRem)
  intro fuelA qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 st sessRem cap0 cap1
    c_A snap₁ snap₂ c_L hFitsA hFitsS1 hFitsS2 hHaltsA hCanonA hKindA hIR1 hIP
    hFitFA hFitF2 hFitSR hGL hParL hpcL hC0L hC1L hBk1L hBk2L hFAL hF2L hSCL
    hAdvRegs hMem0 hR1Regs hMem1 hR2Regs hMem2 hTimeL
  have hRunFin : ∀ (qFA : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ) (rem₁ : Fin K₁ → ℕ)
      (qF2 tR2 qP2 wP2 : ℕ) (b : Bool) (snap₁ : RAMSnapshot R₁.r) (c₀_fin : RAMCfg R₁.r)
      (snap₂ : RAMSnapshot R₂.r) (st : σ_ext) (sessRem cap0 cap1 : ℕ)
      (c_prev c_f : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      ramLoad w snap₁ [b] = some c₀_fin → InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ → RAMDataFits w snap₁.data → RAMDataFits w snap₂.data →
      Fits w qF2 → Fits w sessRem → GlobalStateInv w c_f → parentInv st c_prev →
      c_f.pc = advHaltPC + 12 → c_f.data.regs fcR1SavePh = 2 →
      c_prev.data.regs (capReg 0) = cap0 → c_prev.data.regs (capReg 1) = cap1 →
      c_prev.data.regs fcBank1 = bankSz w → c_prev.data.regs fcBank2 = 2 * bankSz w →
      c_prev.data.regs fcFuel2P = qF2 → c_prev.data.regs fcSessCap = sessRem →
      (∀ i : Fin R₁.r, c_prev.data.regs (embFlatR1 hr₁ i) = snap₁.data.regs i) →
      (∀ i : Fin R₂.r, c_prev.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i) →
      (∀ u < bankSz w, c_prev.data.mem (2 * bankSz w + u) = snap₂.data.mem u) →
      c₀_fin.data.regs = snap₁.data.regs →
      (∀ u < bankSz w, c_f.data.mem (bankSz w + u) = c₀_fin.data.mem u) →
      (∀ a, (a < bankSz w ∨ bankSz w + 2 ≤ a) → c_f.data.mem a = c_prev.data.mem a) →
      (∀ rg, rg ∉ ([fcBit1, regBank, regTmp1, fcR1SavePh] : List _) → c_f.data.regs rg = c_prev.data.regs rg) →
      c_f.time + (2 * tR1 + flatCliPrimStepCost1 0 R₁ * qP1 +
        flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1 + 12 * wP1) +
        (2 * tR2 + flatCliPrimStepCost2 0 R₂ * qP2 +
          flatCliSessStepCost n_sess nAns_sess R₂ * sessRem + 12 * wP2) + parentReserve st + 50 ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_f))
        (foldSub HE.simMPrim stepS (fun res ⟨s, _⟩ => K_halt res s)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip b snap₁ qF2 snap₂))
          (st, sessRem)) := by
    intro qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 b snap₁ c₀_fin snap₂ st sessRem cap0 cap1
      c_prev c_f hLoadFin hIR1 hIP hFS1 hFS2 hFF2 hFSR hGF hParP hpcF hPhF
      hC0P hC1P hB1P hB2P hF2P hSCP hR1P hR2P hM2P hRegsF hMem1F hMemOutF hFrF hTimeF
    have hB2 : 2 ≤ bankSz w := by
      unfold bankSz; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega))
    have hParF : parentInv st c_f := hParentPres hParP
      (fun rg hAbv => by
        obtain ⟨_, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
        exact hFrF rg (by simp [fcBit1, fcR1SavePh, isSavedAbove_ne_flatCtrl hAbv 4 (by decide),
          isSavedAbove_ne_flatCtrl hAbv 16 (by decide),
          isSavedAbove_ne_sys_work hAbv (k := 3) (by decide) (by decide) (by decide), hSys.2.2.2.2.2.2.2.1]))
      (fun a hAbv => hMemOutF a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)))
    exact hFinE qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 b snap₁ c₀_fin snap₂ st sessRem cap0 cap1 c_f
      hLoadFin hIR1 hIP hFS1 hFS2 hFF2 hFSR hGF hParF (hpcF.trans hUR1FinEq)
      ((hFrF _ (reg_not_mem_of_val (by fspc2b_val))).trans hC0P)
      ((hFrF _ (reg_not_mem_of_val (by fspc2b_val))).trans hC1P)
      ((hFrF _ (reg_not_mem_of_val (by fspc2b_val))).trans hB1P)
      ((hFrF _ (reg_not_mem_of_val (by fspc2b_val))).trans hB2P) hPhF
      ((hFrF _ (reg_not_mem_of_val (by fspc2b_val))).trans hF2P)
      ((hFrF _ (reg_not_mem_of_val (by fspc2b_val))).trans hSCP)
      (fun i => (hFrF _ (reg_not_mem_of_val (by fspc2b_val))).trans ((hR1P i).trans (by rw [hRegsF]))) hMem1F
      (fun i => (hFrF _ (reg_not_mem_of_val (by fspc2b_val))).trans (hR2P i))
      (fun u hu => (hMemOutF (2 * bankSz w + u) (Or.inr (by omega))).trans (hM2P u hu)) hTimeF
  refine flatAdvLoop_exec_gen (G := G₀) (spec_out := spec_out) (ansOut := ansOut) (clsP := clsP)
    (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (ans_A := ans_A) (maxTime := maxTime)
    (advLim := bankSz w) (kindOf := kindOf0) G_geom (by omega) S.hLawG0 S.hASitesFit S.hGameQ0Pos
    hProgAdv Rel_final ExtraInv RHS
    (fun hE _ _ _ => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatCliRemTime at hT; omega)
    (fun hE _ => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatCliRemTime at hT; omega)
    (fun hE => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatCliRemTime at hT; omega)
    (fun hE => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatCliRemTime at hT; omega)
    (fun {s rem₀ cap0 cap1 c_A c_A' c_L c_L'} hE htA' hTA' hqA' hFrL' hMemOut' _ htL' => by
      rcases s with ⟨qFA, tR1, qP1, qG1, wP1, rem₁, qF2, tR2, qP2, wP2, st, sessRem, snap₁, snap₂⟩
      rcases hE with ⟨hFS1, hFS2, hIR1, hIP, hFFA, hFF2, hFSR, hPar, hC0, hC1, hB1, hB2, hFA, hF2, hSC, hR1, hM1, hR2, hM2, hTL⟩
      refine ⟨hFS1, hFS2, hIR1, hIP, hFFA, hFF2, hFSR,
        hParentPres hPar (fun rg hAbv => hFrL' rg (fun j => isSavedAbove_ne_fA hAbv _))
          (fun a hAbv => hMemOut' a (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)),
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc2b_val))).trans hC0,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc2b_val))).trans hC1,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc2b_val))).trans hB1,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc2b_val))).trans hB2,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc2b_val))).trans hFA,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc2b_val))).trans hF2,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc2b_val))).trans hSC,
        fun i => (hFrL' _ (fun _ => reg_ne_of_val (by fspc2b_val))).trans (hR1 i),
        fun u hu => (hMemOut' _ (by omega)).trans (hM1 u hu),
        fun i => (hFrL' _ (fun _ => reg_ne_of_val (by fspc2b_val))).trans (hR2 i),
        fun u hu => (hMemOut' _ (by omega)).trans (hM2 u hu),
        by unfold flatCliRemTime at hTL ⊢; rw [hqA']; omega⟩)
    (fun {f c_A c_A' s} hNoQ hSW => by
      rcases s with ⟨qFA, _, _, _, _, _, qF2, _, _, _, st, sessRem, snap₁, snap₂⟩
      have hSW2 := ramStepWithin_det_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      dsimp only [RHS]; congr 1; congr 1
      conv_lhs => unfold flatCliStage2AdvLoop
      split
      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
      · rw [hSW2, pure_bind])
    (fun {f c_A s bnd c_A_next d rs} hpR _ hSW => by
      rcases s with ⟨qFA, _, _, _, _, _, qF2, _, _, _, st, sessRem, snap₁, snap₂⟩
      have hNoQ : ∀ ptr len o ol, p_A[c_A.pc]? ≠ some (.query ptr len o ol) := by
        intro ptr len o ol hpQ; rw [hpR] at hpQ; cases hpQ
      have hSW2 := ramStepWithin_rand_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      have hLoopEq : flatCliStage2AdvLoop (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w T_A p_A
          R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
          R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR
          flip (f + 1) c_A qFA snap₁ qF2 snap₂ =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl bnd) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (bnd + 1))) >>=
            fun v => flatCliStage2AdvLoop w T_A p_A
              R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
              R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR
              flip f (c_A_next v) qFA snap₁ qF2 snap₂) := by
        conv_lhs => unfold flatCliStage2AdvLoop
        split
        · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
        · rw [hSW2, bind_assoc]; exact bind_congr fun v => by rw [pure_bind]
      dsimp only [RHS]; rw [hLoopEq, simulateQ_bind]; simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]; rfl)
    ?_ ?_ fuelA (qFA, tR1, qP1, qG1, wP1, rem₁, qF2, tR2, qP2, wP2, st, sessRem, snap₁, snap₂)
    rem₀ cap0 cap1 c_A c_L hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0
    ⟨hFitsS1, hFitsS2, hIR1, hIP, hFitFA, hFitF2, hFitSR, hParL, hC0L, hC1L, hBk1L, hBk2L,
     hFAL, hF2L, hSCL, hR1Regs, hMem1, hR2Regs, hMem2, hTimeL⟩
  · intro f s rem₀ cap0 cap1 c_A c_L c_h ptr len outBits c_A' _ hE _ hGH _ _ hpH hSW _ hUnpEq
      hpcH hmemH _ htH _ _ hAPtrLt hFrH _ _
    rcases s with ⟨qFA, tR1, qP1, qG1, wP1, rem₁, qF2, tR2, qP2, wP2, st, sessRem, snap₁, snap₂⟩
    rcases hE with ⟨hFitsS1, hFitsS2, hIR1, hIP, _, hFitF2, hFitSR, hParL, hC0L, hC1L, hBk1L, hBk2L, _, hF2L, hSCL, hR1Regs, hMem1, hR2Regs, hMem2, hTimeL⟩
    have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
    have hLoopEq : flatCliStage2AdvLoop (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w T_A p_A
        R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
        R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR
        flip (f + 1) c_A qFA snap₁ qF2 snap₂ =
        flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
          ws₂.game.decR flip (decodeOrDefault false outBits) snap₁ qF2 snap₂ := by
      unfold flatCliStage2AdvLoop; simp [hpH, hSW2]
    have hParH : parentInv st c_h := hParentPres hParL
      (fun rg hAbv => by obtain ⟨_, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrH rg (by simp [hSys.1, hSys.2.1]))
      (fun _ _ => by rw [hmemH])
    obtain ⟨c₀_fin, c_f, hLoadFin, eFinL, hGF, hpcF, _, _, _, hRegsF, _, hPhF, hMem1F, hMemOutF, _, htF, hFrF⟩ :=
      flatAdvHaltCode_exec_halt (spec := spec_out) (maxTime := maxTime) G_geom
        (fun k hk => reg_ne_of_val (by fspc2b_val)) (fun k hk => reg_ne_of_val (by fspc2b_val))
        (reg_ne_of_val (by fspc2b_val)) (by omega) hProgAdvHalt snap₁ c_h hGH hpcH hAPtrLt hFit2
        (fun u hu => by rw [hmemH]; exact hMem1 u hu) (by unfold flatCliRemTime at hTimeL; omega)
    rw [hUnpEq] at hLoadFin; dsimp only [RHS]; rw [eFinL, hLoopEq]
    exact hRunFin qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 (decodeOrDefault false outBits) snap₁ c₀_fin snap₂
      st sessRem cap0 cap1 c_h c_f hLoadFin hIR1 hIP hFitsS1 hFitsS2 hFitF2 hFitSR hGF hParH hpcF hPhF
      ((hFrH _ (reg_not_mem_of_val (by fspc2b_val))).trans hC0L) ((hFrH _ (reg_not_mem_of_val (by fspc2b_val))).trans hC1L)
      ((hFrH _ (reg_not_mem_of_val (by fspc2b_val))).trans hBk1L) ((hFrH _ (reg_not_mem_of_val (by fspc2b_val))).trans hBk2L)
      ((hFrH _ (reg_not_mem_of_val (by fspc2b_val))).trans hF2L) ((hFrH _ (reg_not_mem_of_val (by fspc2b_val))).trans hSCL)
      (fun i => (hFrH _ (reg_not_mem_of_val (by fspc2b_val))).trans (hR1Regs i))
      (fun i => (hFrH _ (reg_not_mem_of_val (by fspc2b_val))).trans (hR2Regs i))
      (fun u hu => by rw [hmemH]; exact hMem2 u hu) hRegsF hMem1F hMemOutF hFrF
      (by unfold flatCliRemTime at hTimeL; omega)
  · intro f ih s rem₀ cap0 cap1 c_A c_L c_q ptr len outR outLen k g0q remQ
      hFitsA hE hGL hGQ hTA hQA hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hUnpLQ hDecQ
      hLenLeA hUnpEqG hLenEqG hRemPos0 hSrcEndQ hAnsFull hpcQ hmemQ _ htQ
      hAPQ hALQ hAOQ hRTQ hFrQ hAdvRegs hMem0
    rcases s with ⟨qFA, tR1, qP1, qG1, wP1, rem₁, qF2, tR2, qP2, wP2, st, sessRem, snap₁, snap₂⟩
    rcases hE with ⟨hFitsS1, hFitsS2, hIR1, hIP, hFitFA, hFitF2, hFitSR, hParL, hC0L, hC1L, hBk1L, hBk2L, hFAL, hF2L, hSCL, hR1Regs, hMem1, hR2Regs, hMem2, hTimeL⟩
    obtain ⟨hkSite, hSiteEq⟩ := hSiteEx
    have hParQ : parentInv st c_q := hParentPres hParL
      (fun rg hAbv => by obtain ⟨_, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrQ rg (by simp [hSys.1, hSys.2.1, hSys.2.2.1, hSys.2.2.2.1]))
      (fun _ _ => by rw [hmemQ])
    cases qFA with
    | zero =>
        have hLoopEq : flatCliStage2AdvLoop (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w T_A p_A
            R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
            R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR
            flip (f + 1) c_A 0 snap₁ qF2 snap₂ =
            flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
              ws₂.game.decR flip false snap₁ qF2 snap₂ := by
          conv_lhs => unfold flatCliStage2AdvLoop
          simp [hpQ, hPreT, hFitQ, hDecQ]
        obtain ⟨c_fz, eFZ, hpcFZ, hdataFZ, _, htcFZ, htFZ⟩ :=
          flatAdvQBridgeCode_exec_zero (spec := spec_out) (maxTime := maxTime) hProgAdvQB
            c_q hpcQ hGQ.hZero ((hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hFAL)
            (by unfold flatCliRemTime at hTimeL; omega)
        have hGFZ := globalStateInv_of_data_eq hGQ hdataFZ htcFZ
        have hParFZ : parentInv st c_fz := hParentPres hParQ (fun _ _ => by rw [hdataFZ]) (fun _ _ => by rw [hdataFZ])
        obtain ⟨c₀_fin, c_f, hLoadFin, eFinL, hGF, hpcF, _, _, _, hRegsF, _, hPhF, hMem1F, hMemOutF, _, htF, hFrF⟩ :=
          flatAdvHaltCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) G_geom
            (fun k hk => reg_ne_of_val (by fspc2b_val)) (fun k hk => reg_ne_of_val (by fspc2b_val))
            (reg_ne_of_val (by fspc2b_val)) (by omega) hProgAdvHalt snap₁ c_fz hGFZ (hpcFZ.trans hAdvFZEq.symm) hFit2
            (fun u hu => by rw [hdataFZ, hmemQ]; exact hMem1 u hu) (by unfold flatCliRemTime at hTimeL; omega)
        dsimp only [RHS]; rw [eFZ, eFinL, hLoopEq]
        exact hRunFin 0 rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 false snap₁ c₀_fin snap₂
          st sessRem cap0 cap1 c_fz c_f hLoadFin hIR1 hIP hFitsS1 hFitsS2 hFitF2 hFitSR hGF hParFZ hpcF hPhF
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hC0L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hC1L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hBk1L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hBk2L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hF2L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans hSCL)
          (fun i => by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans (hR1Regs i))
          (fun i => by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc2b_val))).trans (hR2Regs i))
          (fun u hu => by rw [hdataFZ, hmemQ]; exact hMem2 u hu) hRegsF hMem1F hMemOutF hFrF
          (by unfold flatCliRemTime at hTimeL; omega)
    | succ qFA' =>
        have hFitFA' : Fits w qFA' := by unfold Fits at hFitFA ⊢; omega
        have hAdvQMul : flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) =
            flatCliAdvQCost n_A nAns_A p_A + flatCliAdvQCost n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) := by
          have hEq : Q_A - c_A.queries = 1 + (Q_A - (c_A.queries + 1)) := by omega
          rw [hEq, Nat.mul_add, Nat.mul_one]
        have hAdvCostEq : flatCliAdvQCost n_A nAns_A p_A =
            100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
        have hQLenSlot : wordsFor w (c_A.data.regs len) ≤ slotWords :=
          le_trans (wordsFor_mono w (by omega : c_A.data.regs len ≤ n_A + nAns_A + 1)) S.hSlotQA
        obtain ⟨⟨c₀_h, hLoadH, hHH⟩, hCH⟩ :=
          S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRemPos0 (by omega)
        have hFitsC0h : RAMDataFits w c₀_h.data := ramDataFits_ramLoad hFitsS1 hLoadH
        obtain ⟨hC0hpc, hC0ht, _, _, _⟩ := flatRamLoad_props hLoadH
        obtain ⟨c_br, eBr, hGBr, hpcBr, hFABr, hSOBr, hSRBr, hSLBr, hPh1Br, hRegsC0h, hMem1Br, hMemBrOut1S0,
            hSlot0Br, _, htBr, hFrBrCtrl, hFrBrCap, hFrBrR1, hFrBrR2, hFrBrAdv, hFrBrFR⟩ :=
          flatAdvQBridge_exec_pos_clean (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (_outLen := outLen)
            (fuel := qFA') (advEnd := bankSz w) (fuelIdx := 7) (phIdx := 16)
            (hFuelIdx := by decide) (hPhIdx := by decide) G_geom (by omega)
            (by decide) (by decide) (by decide) (by omega) hProgAdvQB hLoadH hGQ hpcQ hmemQ
            hAPQ hALQ hAOQ hRTQ hFrQ hUnpLQ hUnpEqG hLenEqG hFAL hFitFA' hFit1
            hSrcEndQ hQLenSlot (by have := wordsFor_mono w hLenLeA; have := S.hBankQA; omega)
            (by have hF := S.hFitQA; unfold Fits at hF ⊢; omega) hMem1
            (by unfold flatCliRemTime at hTimeL; rw [hAdvQMul] at hTimeL; omega)
        have hParBr : parentInv st c_br :=
          hParentPres hParL
            (fun rg hAbv => by
              rcases hAbv with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, _, rfl⟩
              · exact hGBr.hZero.trans hGL.hZero.symm
              · exact hGBr.hOne.trans hGL.hOne.symm
              · exact hGBr.hW.trans hGL.hW.symm
              · exact hFrBrCap cls
              · exact hFrBrFR i)
            (fun a hAbv => hMemBrOut1S0 a (Or.inr (Or.inr (by
              have := fsp_isSavedMemAbove0_not_lt4 hAbv; have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); omega))))
        have hLoopEq : flatCliStage2AdvLoop (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w T_A p_A
            R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
            R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR
            flip (f + 1) c_A (qFA' + 1) snap₁ qF2 snap₂ =
            flatCliStage2R1Run (G₁ := G₁) w R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q)
              R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip
              (fun outR1 c_R1' qF2' snap₂' =>
                let ans₀ := ws₁.game.decR g0q outR1
                let bits := BitCodec.encode (⟨g0q, ans₀⟩ : Σ q', G₀.Range q')
                let wsB := packBits w bits
                let c_A' : RAMCfg r_A :=
                  { pc := c_A.pc + 1
                    data := ⟨Function.update c_A.data.regs outLen bits.length,
                             writeWords c_A.data.mem (c_A.data.regs outR) wsB⟩
                    time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wsB.length
                    queries := c_A.queries + 1
                    touched := c_A.touched ∪
                      Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                      Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wsB.length) }
                let snap₁' : RAMSnapshot R₁.r := ⟨c_R1'.data, c_R1'.touched⟩
                if Fits w bits.length ∧ Fits w (c_A.data.regs outR + wsB.length) then
                  if c_A'.time ≤ T_A then
                    flatCliStage2AdvLoop w T_A p_A
                      R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
                      R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR
                      flip f c_A' qFA' snap₁' qF2' snap₂'
                  else
                    flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
                      ws₂.game.decR flip false snap₁' qF2' snap₂'
                else
                  flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
                    ws₂.game.decR flip false snap₁' qF2' snap₂')
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) c₀_h qF2 snap₂ := by
          conv_lhs => unfold flatCliStage2AdvLoop
          simp [hpQ, hPreT, hFitQ, hDecQ, hLoadH]
        dsimp only [RHS]; rw [eBr, hLoopEq]
        let tResH := (T_A - c_A.time) +
          flatCliAdvQCost n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) +
          (14 + 21 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length) + 80
        refine hR1E ⟨1, by decide⟩ uR1HandlePC advQRetPC R₁.handleP hR1Disp1 S.hR1HandleSitesFit
          (flatCliDispR1_ge_handle R₁) hProgR1Handle (g1KindStep g0q)
          (tR1_0 := tR1) (qP1_0 := qP1) (qG1_0 := qG1) (wP1_0 := wP1) (tReserve := tResH)
          (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
          (S.hInvW.1 _ _ _ _ _ _ _ _ hIR1)
          rem₁ (S.hR1HandleKindBound qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRemPos0 (by omega))
          _ (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) 0 0 0 qF2 tR2 qP2 wP2 rem₁ c₀_h snap₂
          st sessRem cap0 cap1 c_br hFitsC0h hHH (hCH c₀_h hLoadH) (RemDecN.zero rem₁)
          hIP hFitsS2 hFitF2 hFitSR hGBr hParBr
          (by rw [hpcBr, hUHandleEq, hC0hpc, callOff2_zero, Nat.add_zero])
          ((hFrBrCap 0).trans hC0L) ((hFrBrCap 1).trans hC1L)
          ((hFrBrCtrl 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBk1L)
          ((hFrBrCtrl 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBk2L)
          hPh1Br
          ((hFrBrCtrl 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hF2L)
          ((hFrBrCtrl 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSCL)
          (fun i => ((hFrBrR1 hr₁ i).trans (hR1Regs i)).trans (congrFun hRegsC0h.symm i)) hMem1Br
          (fun i => (hFrBrR2 hr₂ i).trans (hR2Regs i))
          (fun u hu => (hMemBrOut1S0 _ (Or.inr (Or.inl ⟨by omega, by have := flatSlot_ge_three_bank w slotWords 0; omega⟩))).trans (hMem2 u hu))
          (by simp only [hC0ht, Nat.mul_zero, Nat.add_zero]; unfold flatCliRemTime at hTimeL; rw [hAdvQMul] at hTimeL; dsimp only [tResH]; omega)
          ?_
        intro outR1 c_R1' tU1 qP1_u qG1_u wP1_u qF2' tR2' qP2' wP2' rem₁' snap₂'
          st' sessRem' cap0' cap1' c_ex hPostH hFitsR1' hFitsS2' htU1 hqP1_u hqG1_u _ hwP1_u
          hDec1' hIP' hFitF2' hSCLe' hGEx hParEx hpcEx hC0Ex hC1Ex hBk1Ex hBk2Ex hF2Ex hSCEx
          hALEx hAPGeEx hAPEndEx hUnpEx hR1Ex hMem1Ex hR2Ex hMem2Ex hAdvEx hCtrlEx hMem0Ex hSlot0Ex hTimeEx
        obtain ⟨_, _, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hPostH
        have hOutLenMax : outR1.length ≤ nAns_A := le_trans hOutLen (S.hAnsALe g0q)
        have hShort0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q outR1) :=
          shortAnsAt_of_pair_encode_append hOutLen hPairEnc
        obtain ⟨hFitBits, hFitOut, hTA', hOutIco, hHNext, hCNext, hKNext⟩ := hAnsFull (ws₁.game.decR g0q outR1) hShort0
        have hFuel1AEx : c_ex.data.regs fcFuel1A = qFA' := (hCtrlEx 7 (by decide) (by simp)).trans hFABr
        obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, _, htN⟩ :=
          flatAdvQRet_disp_exec (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (advEnd := bankSz w)
            G_geom (by omega) S.hASitesFit hProgAdvQR hDispAdvProg hFitsA hkSite hSiteEq hPairEnc hFitBits hOutIco
            (S.hGameQ0Pos g0q) hGEx hpcEx
            ((hCtrlEx 10 (by decide) (by simp)).trans hSOBr)
            ((hCtrlEx 11 (by decide) (by simp)).trans hSRBr)
            ((hCtrlEx 12 (by decide) (by simp)).trans (hSLBr.trans hLenEqG))
            hALEx (hLenEqG ▸ hQLenSlot) hAPGeEx (by omega)
            (by rw [← hLenEqG, ← hSlot0Br]
                exact unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len) fun j hj => hSlot0Ex j (by omega))
            hUnpEx (fun j => (hAdvEx j).trans ((hFrBrAdv j).trans (hAdvRegs j)))
            (fun u hu => (hMem0Ex u hu).trans ((hMemBrOut1S0 u (Or.inl hu)).trans (hMem0 u hu)))
            (by dsimp only [tResH] at hTimeEx; omega)
        rw [eRet]; dsimp only; simp only [hFitBits, hFitOut, and_self, hTA', ↓reduceIte]
        have hParN : parentInv st' c_next := hParentPres hParEx
          (fun rg hAbv => by
            obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
            exact hFrN rg (by simp [fAAdv, RelocTight.fAShift, hFA _, hSys.2.1, hSys.2.2.1, hSys.2.2.2.1, hSys.2.2.2.2.1,
              hSys.2.2.2.2.2.1, hSys.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.2.1,
              show rg ≠ regStage from isSavedAbove_ne_sys_work hAbv (k := 5) (by decide) (by decide) (by decide),
              show rg ≠ regCur from isSavedAbove_ne_sys_work hAbv (k := 19) (by decide) (by decide) (by decide)]))
          (fun a hAbv => hMemNOut0 a (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))
        exact ih (qFA', tR1 - tU1, qP1 - qP1_u, qG1 - qG1_u, wP1 - wP1_u, rem₁',
          qF2', tR2', qP2', wP2', st', sessRem', ⟨c_R1'.data, c_R1'.touched⟩, snap₂')
          (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) cap0' cap1' _ c_next
          hFitsA' hHNext hCNext hKNext hGN hpcN hAdvN hMem0N
          ⟨hFitsR1', hFitsS2', hIR1Next rem₁' hDec1', hIP', hFitFA', hFitF2', (by unfold Fits at hFitSR ⊢; omega), hParN,
           (hFrN _ (reg_not_mem_of_val (by fspc2b_val))).trans hC0Ex,
           (hFrN _ (reg_not_mem_of_val (by fspc2b_val))).trans hC1Ex,
           (hFrN _ (reg_not_mem_of_val (by fspc2b_val))).trans hBk1Ex,
           (hFrN _ (reg_not_mem_of_val (by fspc2b_val))).trans hBk2Ex,
           (hFrN _ (reg_not_mem_of_val (by fspc2b_val))).trans hFuel1AEx,
           (hFrN _ (reg_not_mem_of_val (by fspc2b_val))).trans hF2Ex,
           (hFrN _ (reg_not_mem_of_val (by fspc2b_val))).trans hSCEx,
           fun i => (hFrN _ (reg_not_mem_of_val (by fspc2b_val))).trans (hR1Ex i),
           fun u hu => (hMemNOut0 _ (by omega)).trans (hMem1Ex u hu),
           fun i => (hFrN _ (reg_not_mem_of_val (by fspc2b_val))).trans (hR2Ex i),
           fun u hu => (hMemNOut0 _ (by omega)).trans (hMem2Ex u hu),
           by dsimp only [tResH] at hTimeEx htN ⊢; unfold flatCliRemTime; omega⟩

end CliStage2Engines

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2B
