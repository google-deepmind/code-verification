/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A -- proof-setup: allow-public-import flatModelStage2Comp, flatModelSubLen, flatModelSubQRetOff, flatModelSubRetTargets, flatModelSubCode, flatModelSkel appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import FlatModelSpec, FlatModelCtx, FlatModelMid, flatModelInitP0, flatModelMinCost, flatModelPrologue_adv, flatModelPrologue_coin appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import SubSkel, SubMatchesSkel, capInrChal appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, AllGameQueriesShortWhere appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, hybAmbEnv_adv, hybCoinTopEnv, liftMPrimToHybS0 appear in public signatures
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep

/-!
# Flat Bank-`0..3` Model Stage-2 Coroutine (`AdvSubWhere`, `depth = 0`) & Semantics (`FlatSessionPrologueModel2`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Completes the Model composition (`A → R_pref → Session`) flat Bank-`0..3` engine paired with
`FlatSessionPrologueModel`:

1. **§1. Stage-2 Computation (`flatModelStage2Loop`, `flatModelStage2Raw`, `flatModelStage2Comp`)
   & `foldSub` / `capInrChal` / `liftMPrimToHybS0` Algebra:**
   * Enforces the hardware `Q_G_tot` Stage-2 `SessGA` cap via `BankedChainLinkers.capInrChal Q_G_tot`,
     bridged directly into `foldSub` via `foldSub_capInrChal_eq` and `foldSub_liftMPrimToHybS0_eq`.
   * Proves unconditional `AllGameQueriesShortWhere` for every `o : FlatModelCtx G r_A R.r`.
2. **§2. Stage-2 Machine Code (`flatModelSubCode`, `numCallers = 1`), `ProgAllowed`, Tight Bit
   Bound, `flatModelSkel`, & Combined Model Description-Bit Bound (`flatModel_combined_bits_le`):**
   * `natFieldBits (flatRShift + r_A) + prol.instrBitsBound + skel.instrBitsBound ≤
      ramLinkFactor * ramProgramBits p_A + relocTransducer2BitsTight R + flatModelProlSubGlue`
     (exponent **1** on `ramLinkFactor = 2^10`, down from `2^20`!).
3. **§3. Stage-2 Execution Engine (`flatModelR2Phase2_exec`, `flatModel_finish_exec`,
   `flatModelAdvPostLoop_exec`, `flatModelSub_exec`) & Exported `flatModelAdvSub_{adv,coin}`:**
   * Supports Catch-C `outBits = []` early-abort in `R.resumeP` and `R.handlePostP`, per-kind
     remaining query budgets `rem : Fin K → ℕ`, and 5-instr pre-bridge `fcSessCap` enforcement
     (O(1) 7-step abort when `fcSessCap = 0`).
4. **§4. Query-Bound & Honest-Answer Semantic Bridges:**
   * `flatModelStage1Raw_zero_inr`, `flatModelProl_noChal_adv`, `flatModelStage12_mprimQB`, and
     exact honest-answer correspondence to `R.eval1Kernel` / `R.eval2Kernel`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2B

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault evalRAMPhase natFieldBits
  packBits ramCanonQueriesWhere ramInstrBits ramLinkFactor ramLoad ramProgramBits ramRunHaltsAt
  ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt specAnsAt stepFuel supportAnsAt
  unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  natFieldBits_le_of_lt_pow ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredOne clsPredTwoSum
  exec_bin exec_branch_eq_false exec_branch_eq_true exec_const exec_copy exec_jump exec_load
  fA fA_injective fR fR_injective fR_ne_fA isProtectedCapReg linkRegs not_isProtectedCapReg_fA
  not_isProtectedCapReg_fR packBits_length packBits_mem_lt packBits_nil queryDispatchLen
  ramDataFits_ramLoad ramInstrBits_ge_six regALen regAOut regAPtr regBank regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length
  wordsFor_le_self wordsFor_mono wordsFor_succ wordsFor_zero writeWords_cons writeWords_in
  writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt CoupPure InstrAllowed
  ProgAllowed advDispBasePC advDispFuel advDispLeaves advHaltSitesAux advQuerySitesAux
  adv_step_classify_at compileAdvUnit compileAdvUnit_progAllowed exec_advHaltStub
  exec_advQueryStub le_two_pow_advDispFuel progAllowed_append ramCanonQueriesAt_at_query
  ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode extractBoolBitCode_exec
  extractBoolBitCode_length extractBoolBitCode_progAllowed idxTableCode idxTableCode_exec
  idxTableCode_length idxTableCode_progAllowed regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regOne
  isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero regSmall_sys
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC bankSz ctxSlotAddr extractBoolBitCode_progSmallC
  foldSub hrChain hubBuf1Addr hubBuf2Addr idxTableCode_progSmallC immCapC isSavedAbove_ne_fA
  isSavedAbove_ne_sys_work isSavedMemAbove_not_hub progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow foldSub_bind foldSub_pure isSavedBelow_ne_sys upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel SubSkel capInrChal
  capInrChal_eq_self_of_isQueryBoundP)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybS0 hybAmbEnv_adv
  hybCoinTopEnv hybLiftMP_adv hybLiftMP_coin hybS0CapBudget liftMPrimToHybS0
  shortAnsAt_hybAdv_inl_inl_iff shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (compileAdvUnit_instrSum_le_shifted
  fAShift natFieldBits_add_le_small relocPhaseBitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (fAAdv_ne_capReg fAAdv_ne_sysReg
  flatAdvLoop_exec_gen flatAdvQBridge_exec_pos_clean flatAdvQRet_disp_exec
  progAt_advDisp_of_compileAdvUnit ramStepWithin_det_spec_change_fl ramStepWithin_halt_spec_change_fl
  ramStepWithin_rand_spec_change_fl)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec (embFlatR1_val embFlatR2_val
  fAAdv_val flatCtrl_val fsp_isSavedAbove0_ne_fA_or_sys fsp_isSavedMemAbove0_not_lt4
  fsp_mkGInv_frame regHubCaller_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim (flatEvalRAMPhase_eq_runWithin
  flatRamLoad_props)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat embFlatR2 embFlatR2_injective embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl
  embFlatR2_ne_sys fAAdv fAAdv_injective fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank2 fcBit2
  fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl
  flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatHybCallCode flatHybCallCode_length
  flatHybCallCode_progAllowed flatHybCallCode_progSmallC flatHybMPrimEnv_adv flatHybMPrimEnv_coin
  flatLoadBoolPairCode flatLoadBoolPairCode_exec flatLoadBoolPairCode_length
  flatLoadBoolPairCode_progAllowed flatLoadBoolPairCode_progSmallC flatLoadFlipCode
  flatLoadFlipCode_exec flatLoadFlipCode_length flatLoadFlipCode_progAllowed
  flatLoadFlipCode_progSmallC flatRShift flatRShift_off_lt flatSlot flatSlot_end_le_four_bank
  flatSlot_ge_three_bank isHubSavedReg_flatCtrl isSavedAbove_ne_embFlatR2 isSavedAbove_ne_flatCtrl
  not_isProtectedCapReg_embFlatR2 not_isProtectedCapReg_flatCtrl ramRunHaltsFlat
  ramRunHaltsFlat_counters_le ramRunHaltsFlat_mono regSmall_embFlatR2 regSmall_flatCtrl
  relocCallUnit2A
  relocCallUnit2ALen relocCallUnit2A_exec_foldQB relocCallUnit2A_instrSum_le_sites_immCapC
  relocCallUnit2A_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvQBridgeCode
  flatAdvQBridgeCode_exec_pos_at flatAdvQBridgeCode_exec_zero flatAdvQBridgeCode_length
  flatAdvQBridgeCode_progAllowed flatAdvQBridgeCode_progSmallC flatAdvQRetCode
  flatAdvQRetCode_exec_at flatAdvQRetCode_length flatAdvQRetCode_progAllowed
  flatAdvQRetCode_progSmallC flatR2SessBridgeCode flatR2SessBridgeCode_exec_mprim
  flatR2SessBridgeCode_exec_sess flatR2SessBridgeCode_length flatR2SessBridgeCode_progAllowed
  flatR2SessBridgeCode_progSmallC flatR2SessRetCode flatR2SessRetCode_exec
  flatR2SessRetCode_length flatR2SessRetCode_progAllowed flatR2SessRetCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelCtx
  FlatModelMid FlatModelPausedAdvOK FlatModelSpec FlatModelWireOK FlatR2PrimLayout RAMKindBudgetAt advUnitLenF
  advUnitLenF_le compileAdvUnit_length_eq_advUnitLenF compileAdvUnit_progAllowed_bounded fcSessCap
  flatLiftStage1ToOut flatLiftStage1ToOut_eq_foldSub flatModelAdvQCost flatModelBaseInitP0
  flatModelDispR flatModelDispR_ge_fin flatModelDispR_ge_post flatModelDispR_ge_res
  flatModelInitP0 flatModelMinCost flatModelMinCost_done_spec flatModelMinCost_paused_spec
  flatModelPrimStepCost flatModelProlLen flatModelPrologue flatModelPrologue_adv
  flatModelPrologue_coin flatModelRemTime flatModelSessStepCost flatModelStage1Loop
  flatModelStage1Raw flatR2QBufOK ramRunHaltsFlat_with_dataFits ramStepWithin_det_spec_change
  ramStepWithin_halt_spec_change ramStepWithin_rand_spec_change relocCallUnit2A_progAllowed_bounded)

open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A (FlatR2Stage2Env
  flatModelProlSubGlue flatModelSkel flatModelStage2Comp flatModelStage2Comp_short
  flatModelStage2Loop flatModelStage2Raw flatModelSubCode flatModelSubCode_instrBits_le
  flatModelSubCode_length flatModelSubCode_progAllowed flatModelSubLen flatModelSubQRetOff
  flatModelSubRetTargets flatModelSubRetTargets_bounds flatModel_combined_bits_le
  flatR2Finish_exec_gen flatR2Phase2_exec_gen foldSub_capInrChal_eq foldSub_liftMPrimToHybS0_eq
  isSavedAbove0_ne_fA_or_sys isSavedMemAbove0_not_lt4 pure_ne_queryBind_m2
  ramDataFits_of_stepWithin_next_m2)

section ModelStage2ExecB

local macro "fspm2b_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regStage, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit2, fcBank2, fcFuel2P, fcSessCap,
      fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, fcR2SavePh,
      embFlatR1_val, embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, rChain, flatRShift, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

private theorem foldSub_congr_halt_m2 {ιP ιG ιOut : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bP : Prim.Domain → ℕ} {bG : G.Domain → ℕ} {bOut : spec_out.Domain → ℕ}
    {σ α β : Type}
    {simP : (q : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out bOut) { a : Prim.Range q // ShortAnsAt Prim bP q a }}
    {stepG : (q : G.Domain) → σ →
      ({ a : G.Range q // ShortAnsAt G bG q a } → σ → OracleComp (unifSpec + specAnsAt spec_out bOut) β) →
      OracleComp (unifSpec + specAnsAt spec_out bOut) β}
    {K₁ K₂ : α → σ → OracleComp (unifSpec + specAnsAt spec_out bOut) β}
    {mx : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bP bG)) α} {st : σ}
    (hK : ∀ a st', K₁ a st' = K₂ a st') :
    foldSub simP stepG K₁ mx st = foldSub simP stepG K₂ mx st := by
  have : K₁ = K₂ := funext fun a => funext (hK a)
  rw [this]

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- Stage-2 adversary post-loop execution (`flatModelStage2Loop`), supporting Catch-C `respBits = []`
early-abort in `R.handlePostP`, per-kind query budgets `rem : Fin K → ℕ`, and hardware `fcSessCap`. -/
private theorem flatModelAdvPostLoop_exec {ιG ιT ιOut : Type}
    {G : OracleSpec ιG} {T : OracleSpec ιT} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A K w slotWords T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
      nChMax n_sess nAns_sess maxTime abortPC dPC faultPC qUpPC hDonePC : ℕ}
    {ans_A : G.Domain → ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
    {kindOf : G.Domain → Fin K} {counts : Fin K → ℕ}
    {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
    {ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool}
    {dfltCtx : PrefixCtx} {flip : Bool}
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    (doneEntryPC uFinPC advQRetPC advBasePC advQBridgePC uPostPC postAbortChkPC advHaltPC
      advFuelZeroPC abortSubPC sessRouterPC sessBridgePC qRetPC : ℕ)
    (dispPCs : List ℕ)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (E : FlatR2Stage2Env (Q_P_tot := Q_P_tot) (ansSess := ansSess) (qPredSess := qPredSess)
      (n_sess := n_sess) (nAns_sess := nAns_sess) (wPCap := W_P_tot) (extraRets := extraRets)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) (p := p)
      HE G_geom R hr₂ abortSubPC sessRouterPC sessBridgePC qRetPC dispPCs
      (flatModelDispR R) (flatModelPrimStepCost 0 R) (flatModelSessStepCost n_sess nAns_sess R)
      Rel_final parentReserve parentInv stepGame K_halt)
    (hUFinEq : doneEntryPC + 8 = uFinPC)
    (hUPostEq : advQBridgePC + 56 = uPostPC)
    (hProgLoadFin : ProgAt p doneEntryPC (flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++ [.const fcR2SavePh 2]))
    (hProgFin : ProgAt p uFinPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        uFinPC sessRouterPC hDonePC faultPC R.finishP))
    (hProgQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A)))
    (hProgAdv : ProgAt p advBasePC
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC advQBridgePC advHaltPC faultPC p_A))
    (hProgQB : ProgAt p advQBridgePC
      (flatAdvQBridgeCode w slotWords (2 * bankSz w) 1 advQBridgePC advFuelZeroPC fcFuel2P fcR2SavePh))
    (hProgPost : ProgAt p uPostPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        uPostPC sessRouterPC postAbortChkPC faultPC R.handlePostP))
    (hpPostAb : p[postAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC))
    (hpPostJmp : p[postAbortChkPC + 1]? = some (.jump advQRetPC))
    (hProgExtBit : ProgAt p advHaltPC (extractBoolBitCode fcBit2 advHaltPC))
    (hpHaltJmp : p[advHaltPC + 5]? = some (.jump doneEntryPC))
    (hpFZSet : p[advFuelZeroPC]? = some (.const fcBit2 0))
    (hpFZJmp : p[advFuelZeroPC + 1]? = some (.jump doneEntryPC))
    (hDisp1 : ∃ h1 : 1 < dispPCs.length, dispPCs[1]'h1 = relocCallDispPC2 uPostPC R.handlePostP)
    (hDisp2 : ∃ h2 : 2 < dispPCs.length, dispPCs[2]'h2 = relocCallDispPC2 uFinPC R.finishP) :
    ∀ (fuelA qFuel : ℕ) (rem : Fin K → ℕ) (tRem qPRem wPRem : ℕ)
      (st : σ_ext) (sessRem cap0 cap1 : ℕ)
      (c_A : RAMCfg r_A) (snap : RAMSnapshot R.r)
      (c_L : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      RAMDataFits w c_A.data → RAMDataFits w snap.data →
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < 2 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      InvPost qFuel rem tRem qPRem wPRem snap →
      Fits w qFuel → Fits w sessRem →
      GlobalStateInv w c_L → parentInv st c_L →
      c_L.pc = advBasePC + c_A.pc →
      c_L.data.regs (capReg 0) = cap0 → c_L.data.regs (capReg 1) = cap1 →
      c_L.data.regs fcBank2 = 2 * bankSz w →
      c_L.data.regs fcFuel2P = qFuel →
      c_L.data.regs fcSessCap = sessRem →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < 2 * bankSz w, c_L.data.mem u = c_A.data.mem u) →
      (∀ i : Fin R.r, c_L.data.regs (embFlatR2 hr₂ i) = snap.data.regs i) →
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap.data.mem u) →
      c_L.time + flatModelRemTime w 0 n_A nAns_A n_sess nAns_sess p_A R
          tRem qPRem sessRem wPRem (T_A - c_A.time) (Q_A - c_A.queries) +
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
            (flatModelStage2Loop w T_A p_A R (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR
              flip fuelA c_A qFuel snap))
          (st, sessRem)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hDispAdvProg := progAt_advDisp_of_compileAdvUnit hProgAdv
  let σ := ℕ × ℕ × ℕ × ℕ × σ_ext × ℕ × RAMSnapshot R.r
  let ExtraInv : σ → (Fin K → ℕ) → ℕ → ℕ → RAMCfg r_A →
      RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun ⟨qFuel, tRem, qPRem, wPRem, st, sessRem, snap⟩ rem cap0 cap1 c_A c_L =>
      RAMDataFits w snap.data ∧
      InvPost qFuel rem tRem qPRem wPRem snap ∧
      Fits w qFuel ∧ Fits w sessRem ∧
      parentInv st c_L ∧
      c_L.data.regs (capReg 0) = cap0 ∧ c_L.data.regs (capReg 1) = cap1 ∧
      c_L.data.regs fcBank2 = 2 * bankSz w ∧ c_L.data.regs fcFuel2P = qFuel ∧
      c_L.data.regs fcSessCap = sessRem ∧
      (∀ i : Fin R.r, c_L.data.regs (embFlatR2 hr₂ i) = snap.data.regs i) ∧
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap.data.mem u) ∧
      c_L.time + flatModelRemTime w 0 n_A nAns_A n_sess nAns_sess p_A R
          tRem qPRem sessRem wPRem (T_A - c_A.time) (Q_A - c_A.queries) +
        parentReserve st + 80 ≤ maxTime
  let stepS : (sq : (SessGA ℓ).Domain) → σ_ext × ℕ →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext × ℕ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :=
    fun sq ⟨s, r⟩ K => match r with
      | 0 => K_halt false s
      | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r'))
  let RHS : ℕ → RAMCfg r_A → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
    fun fuelA c_A ⟨qFuel, _, _, _, st, sessRem, snap⟩ =>
      foldSub HE.simMPrim stepS (fun res ⟨s, _⟩ => K_halt res s)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatModelStage2Loop w T_A p_A R (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR
            flip fuelA c_A qFuel snap)) (st, sessRem)
  intro fuelA qFuel rem tRem qPRem wPRem st sessRem cap0 cap1 c_A snap c_L hFitsA hFitsSnap
    hHaltsA hCanonA hKindA hInvPost hFitFuel hFitSessRem hGL hParL hpcL hC0L hC1L hBk2L hF2L hSCL
    hAdvRegs hMem0 hR2Regs hMem2 hTimeL
  refine flatAdvLoop_exec_gen (G := G) (spec_out := spec_out) (ansOut := ansOut) (clsP := clsP)
    (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (ans_A := ans_A) (maxTime := maxTime)
    (advLim := 2 * bankSz w) (kindOf := kindOf) G_geom (by omega) S.hLawG S.hASitesFit S.hGameQPos
    hProgAdv Rel_final ExtraInv RHS
    (fun hE _ _ _ => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatModelRemTime at hT; omega)
    (fun hE _ => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatModelRemTime at hT; omega)
    (fun hE => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatModelRemTime at hT; omega)
    (fun hE => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatModelRemTime at hT; omega)
    (fun {s rem cap0 cap1 c_A c_A' c_L c_L'} hE htA' hTA' hqA' hFrL' hMemOut' _ htL' => by
      rcases s with ⟨qFuel, tRem, qPRem, wPRem, st, sessRem, snap⟩
      rcases hE with ⟨hFS, hIP, hFF, hFSR, hPar, hC0, hC1, hB2, hF2, hSC, hR2, hM2, hTL⟩
      refine ⟨hFS, hIP, hFF, hFSR,
        E.hParentPres hPar (fun rg hAbv => hFrL' rg (fun j => isSavedAbove_ne_fA hAbv _))
          (fun a hAbv => hMemOut' a (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)),
        (hFrL' _ (fun _ => reg_ne_of_val (by fspm2b_val))).trans hC0,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspm2b_val))).trans hC1,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspm2b_val))).trans hB2,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspm2b_val))).trans hF2,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspm2b_val))).trans hSC,
        fun i => (hFrL' _ (fun _ => reg_ne_of_val (by fspm2b_val))).trans (hR2 i),
        fun u hu => (hMemOut' _ (by omega)).trans (hM2 u hu),
        by unfold flatModelRemTime at hTL ⊢; rw [hqA']; omega⟩)
    (fun {f c_A c_A' s} hNoQ hSW => by
      rcases s with ⟨qFuel, _, _, _, st, sessRem, snap⟩
      have hSW2 := ramStepWithin_det_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      dsimp only [RHS]; congr 1; congr 1
      conv_lhs => unfold flatModelStage2Loop
      split
      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
      · rw [hSW2, pure_bind])
    (fun {f c_A s bnd c_A_next d rs} hpR _ hSW => by
      rcases s with ⟨qFuel, _, _, _, st, sessRem, snap⟩
      have hNoQ : ∀ ptr len o ol, p_A[c_A.pc]? ≠ some (.query ptr len o ol) := by
        intro ptr len o ol hpQ; rw [hpR] at hpQ; cases hpQ
      have hSW2 := ramStepWithin_rand_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      have hLoopEq : flatModelStage2Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R
          (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR flip (f + 1) c_A qFuel snap =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl bnd) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (bnd + 1))) >>=
            fun v => flatModelStage2Loop w T_A p_A R (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR
              flip f (c_A_next v) qFuel snap) := by
        conv_lhs => unfold flatModelStage2Loop
        split
        · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
        · rw [hSW2, bind_assoc]; exact bind_congr fun v => by rw [pure_bind]
      dsimp only [RHS]; rw [hLoopEq, simulateQ_bind]; simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]; rfl)
    ?_ ?_ fuelA (qFuel, tRem, qPRem, wPRem, st, sessRem, snap) rem cap0 cap1 c_A c_L
    hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0
    ⟨hFitsSnap, hInvPost, hFitFuel, hFitSessRem, hParL, hC0L, hC1L, hBk2L, hF2L, hSCL,
     hR2Regs, hMem2, hTimeL⟩
  · intro f s rem cap0 cap1 c_A c_L c_h ptr len outBits c_A' _ hE _ hGH _ _ hpH hSW _ hUnpEq
      hpcH hmemH _ htH _ _ hAPtrLt hFrH _ _
    rcases s with ⟨qFuel, tRem, qPRem, wPRem, st, sessRem, snap⟩
    rcases hE with ⟨hFitsSnap, hInvPost, _, hFitSessRem, hParL, hC0L, hC1L, hBk2L, _, hSCL, hR2Regs, hMem2, hTimeL⟩
    have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
    have hLoopEq : flatModelStage2Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R
        (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR flip (f + 1) c_A qFuel snap =
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap
          [decodeOrDefault false outBits, flip] >>= fun res => pure (decodeOrDefault false res.1)) := by
      unfold flatModelStage2Loop; simp [hpH, hSW2]
    obtain ⟨s5, eExt, hpc5, hBit5, hFr5, hmem5, _, _, htc5, ht5⟩ :=
      extractBoolBitCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) hw1
        (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))
        (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))
        hProgExtBit c_h hpcH hGH.hZero hGH.hOne (by unfold flatModelRemTime at hTimeL; omega)
    let c_done := RAMCfg.mk doneEntryPC s5.data (s5.time + 1) s5.queries s5.touched
    have eJmp : ramExec (spec := spec_out) w p maxTime s5 = ramExec w p maxTime c_done := by
      simpa [c_done, hpc5] using exec_jump (spec := spec_out) (maxTime := maxTime) s5
        (by rw [hpc5]; exact hpHaltJmp) (by unfold flatModelRemTime at hTimeL; omega)
    have hGDone : GlobalStateInv w c_done := fsp_mkGInv_frame (W := [fcBit2]) hGH
      (fun rg h => hFr5 rg (by simpa using h))
      (reg_not_mem_of_val (by fspm2b_val)) (reg_not_mem_of_val (by fspm2b_val))
      (reg_not_mem_of_val (by fspm2b_val)) (fun cls => reg_not_mem_of_val (by fspm2b_val))
      (fun a => by change s5.data.mem a < 2 ^ w; rw [hmem5]; exact hGH.hMemFits a)
      (fun a ha => (Finset.mem_insert.1 (htc5 ha)).elim (fun h => h ▸ hAPtrLt) (hGH.hTouched a))
    have hParDone : parentInv st c_done := E.hParentPres hParL
      (fun rg hAbv => by obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact (hFr5 rg (hFA _)).trans (hFrH rg (by simp [hSys.1, hSys.2.1])))
      (fun a _ => by change s5.data.mem a = c_L.data.mem a; rw [hmem5, hmemH])
    rw [hUnpEq] at hBit5; dsimp only [RHS]; rw [eExt, eJmp, hLoopEq]
    have hInvF := S.hPostToFin _ _ _ _ _ _ hInvPost
    exact flatR2Finish_exec_gen E flip S.hFinSitesFit doneEntryPC uFinPC hUFinEq
      hProgLoadFin hProgFin hDisp2 (flatModelDispR_ge_fin R)
      tRem qPRem wPRem snap (decodeOrDefault false outBits) st sessRem cap0 cap1 c_done
      (S.hInvW.2.2.2.2 _ _ _ _ hInvF) (S.hFin _ _ _ _ _ hInvF) hFitsSnap hGDone hParDone rfl
      ((hFr5 _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrH _ (reg_not_mem_of_val (by fspm2b_val))).trans hC0L))
      ((hFr5 _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrH _ (reg_not_mem_of_val (by fspm2b_val))).trans hC1L))
      ((hFr5 _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrH _ (reg_not_mem_of_val (by fspm2b_val))).trans hBk2L)) hBit5
      ((hFr5 _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrH _ (reg_not_mem_of_val (by fspm2b_val))).trans hSCL)) hFitSessRem
      (fun i => (hFr5 _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrH _ (reg_not_mem_of_val (by fspm2b_val))).trans (hR2Regs i)))
      (fun u hu => by change s5.data.mem _ = _; rw [hmem5, hmemH]; exact hMem2 u hu)
      (by dsimp only [c_done]; unfold flatModelRemTime at hTimeL; omega)
  · intro f ih s rem cap0 cap1 c_A c_L c_q ptr len outR outLen k gq remQ
      hFitsA hE hGL hGQ hTA hQA hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hUnpLQ hDecQ
      hLenLeA hUnpEqG hLenEqG hRemPos hSrcEndQ hAnsFull hpcQ hmemQ _ htQ
      hAPQ hALQ hAOQ hRTQ hFrQ hAdvRegs hMem0
    rcases s with ⟨qFuel, tRem, qPRem, wPRem, st, sessRem, snap⟩
    rcases hE with ⟨hFitsSnap, hInvPost, hFitFuel, hFitSessRem, hParL, hC0L, hC1L, hBk2L, hF2L, hSCL, hR2Regs, hMem2, hTimeL⟩
    obtain ⟨hkSite, hSiteEq⟩ := hSiteEx
    let rem' := Function.update rem (kindOf gq) (rem (kindOf gq) - 1)
    have hParQ : parentInv st c_q := E.hParentPres hParL
      (fun rg hAbv => by obtain ⟨_, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrQ rg (by simp [hSys.1, hSys.2.1, hSys.2.2.1, hSys.2.2.2.1]))
      (fun a _ => by rw [hmemQ])
    cases qFuel with
    | zero =>
        have hLoopEq : flatModelStage2Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R
            (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR flip (f + 1) c_A 0 snap =
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap
              [false, flip] >>= fun res => pure (decodeOrDefault false res.1)) := by
          unfold flatModelStage2Loop; simp [hpQ, hPreT, hFitQ, hDecQ]
        obtain ⟨c_fz, eFZ, hpcFZ, hdataFZ, _, htcFZ, htFZ⟩ :=
          flatAdvQBridgeCode_exec_zero (spec := spec_out) (maxTime := maxTime) hProgQB c_q
            hpcQ hGQ.hZero ((hFrQ _ (reg_not_mem_of_val (by fspm2b_val))).trans hF2L)
            (by unfold flatModelRemTime at hTimeL; omega)
        let c_fz1 := RAMCfg.mk (advFuelZeroPC + 1) (c_fz.data.set fcBit2 0) (c_fz.time + 1) c_fz.queries c_fz.touched
        let c_done := RAMCfg.mk doneEntryPC c_fz1.data (c_fz1.time + 1) c_fz1.queries c_fz1.touched
        have eSet0 : ramExec (spec := spec_out) w p maxTime c_fz = ramExec w p maxTime c_fz1 := by
          simpa [c_fz1, hpcFZ] using exec_const (spec := spec_out) (maxTime := maxTime) c_fz
            (by rw [hpcFZ]; exact hpFZSet) (Nat.two_pow_pos w) (by unfold flatModelRemTime at hTimeL; omega)
        have eJmp0 : ramExec (spec := spec_out) w p maxTime c_fz1 = ramExec w p maxTime c_done :=
          exec_jump c_fz1 hpFZJmp (by dsimp [c_fz1]; unfold flatModelRemTime at hTimeL; omega)
        have hFrFZ : ∀ rg, rg ≠ fcBit2 → c_done.data.regs rg = c_q.data.regs rg := fun rg nB => by
          change (c_fz.data.set fcBit2 0).regs rg = _; simp only [RAMData.set, Function.update_of_ne nB, hdataFZ]
        have hGDone : GlobalStateInv w c_done := fsp_mkGInv_frame (W := [fcBit2]) hGQ
          (fun rg h => hFrFZ rg (by simpa using h))
          (reg_not_mem_of_val (by fspm2b_val)) (reg_not_mem_of_val (by fspm2b_val))
          (reg_not_mem_of_val (by fspm2b_val)) (fun cls => reg_not_mem_of_val (by fspm2b_val))
          (by change ∀ a, c_fz.data.mem a < 2 ^ w; rw [hdataFZ]; exact hGQ.hMemFits)
          (by change ∀ a ∈ c_fz.touched, a < 15 * bankSz w; rw [htcFZ]; exact hGQ.hTouched)
        have hParDone : parentInv st c_done := E.hParentPres hParQ
          (fun rg hAbv => hFrFZ rg (isSavedAbove_ne_flatCtrl hAbv 3 (by decide)))
          (fun a _ => by change c_fz.data.mem a = c_q.data.mem a; rw [hdataFZ])
        dsimp only [RHS]; rw [eFZ, eSet0, eJmp0, hLoopEq]
        have hInvF := S.hPostToFin _ _ _ _ _ _ hInvPost
        exact flatR2Finish_exec_gen E flip S.hFinSitesFit doneEntryPC uFinPC hUFinEq
          hProgLoadFin hProgFin hDisp2 (flatModelDispR_ge_fin R)
          tRem qPRem wPRem snap false st sessRem cap0 cap1 c_done
          (S.hInvW.2.2.2.2 _ _ _ _ hInvF) (S.hFin _ _ _ _ _ hInvF) hFitsSnap hGDone hParDone rfl
          ((hFrFZ _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspm2b_val))).trans hC0L))
          ((hFrFZ _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspm2b_val))).trans hC1L))
          ((hFrFZ _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspm2b_val))).trans hBk2L))
          (by simp [c_done, c_fz1, RAMData.set])
          ((hFrFZ _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspm2b_val))).trans hSCL)) hFitSessRem
          (fun i => (hFrFZ _ (reg_ne_of_val (by fspm2b_val))).trans ((hFrQ _ (reg_not_mem_of_val (by fspm2b_val))).trans (hR2Regs i)))
          (fun u hu => by change c_fz.data.mem _ = _; rw [hdataFZ, hmemQ]; exact hMem2 u hu)
          (by dsimp only [c_done, c_fz1]; unfold flatModelRemTime at hTimeL; omega)
    | succ qFuel' =>
        let contPost : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
          fun (respBits, snap') => match respBits with
          | [] => pure false
          | _ :: _ =>
              let ans := ws.game.decR gq respBits
              let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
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
              if Fits w bits.length ∧ Fits w (c_A.data.regs outR + wsB.length) then
                if c_A'.time ≤ T_A then
                  flatModelStage2Loop w T_A p_A R (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR flip f c_A' qFuel' snap'
                else do
                  let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap' [false, flip]
                  pure (decodeOrDefault false out)
              else do
                let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap' [false, flip]
                pure (decodeOrDefault false out)
        have hLoopEq : flatModelStage2Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R
            (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR flip (f + 1) c_A (qFuel' + 1) snap =
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK ws.game gq) snap (BitCodec.encode gq) >>= contPost) := by
          conv_lhs => unfold flatModelStage2Loop; simp only [hpQ, hPreT, hFitQ, hDecQ, ↓reduceIte]
          exact bind_congr fun ⟨respBits, snap'⟩ => by cases respBits <;> rfl
        have hQLenSlot : wordsFor w (c_A.data.regs len) ≤ slotWords :=
          le_trans (wordsFor_mono w (by omega : c_A.data.regs len ≤ n_A + nAns_A + 1)) S.hSlotQA
        have hFitFuel' : Fits w qFuel' := by unfold Fits at hFitFuel ⊢; omega
        have hAdvQMul : flatModelAdvQCost w n_A nAns_A p_A * (Q_A - c_A.queries) =
            flatModelAdvQCost w n_A nAns_A p_A + flatModelAdvQCost w n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) := by
          have hEqQ : Q_A - c_A.queries = 1 + (Q_A - (c_A.queries + 1)) := by omega
          rw [hEqQ, Nat.mul_add, Nat.mul_one]
        obtain ⟨⟨c₀_post, hLoadPost, hHPost⟩, hCPost⟩ := S.hPost qFuel' rem tRem qPRem wPRem snap gq hInvPost hRemPos (by omega)
        have hCanonPost := hCPost c₀_post hLoadPost
        obtain ⟨h1Lt, hDisp1Eq⟩ := hDisp1
        obtain ⟨c_br, eBr, hGBr, hpcBr, hF2Br, hSOBr, hSRBr, hSLBr, hPh1Br, hRegsC0Post, hMem2Br, hMemBrOut2S0,
            hSlot0Br, _, htBr, hFrBrCtrl, hFrBrCap, _, hFrBrR2, hFrBrAdv, hFrBrFR⟩ :=
          flatAdvQBridge_exec_pos_clean (G := G) (spec_out := spec_out) (maxTime := maxTime) (_outLen := outLen)
            (fuel := qFuel') (advEnd := 2 * bankSz w) (fuelIdx := 9) (phIdx := 20)
            (hFuelIdx := by decide) (hPhIdx := by decide) G_geom (by omega)
            (by decide) (by decide) (by decide) (by omega) hProgQB hLoadPost hGQ hpcQ hmemQ
            hAPQ hALQ hAOQ hRTQ hFrQ hUnpLQ hUnpEqG hLenEqG hF2L hFitFuel'
            (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega)
            hSrcEndQ hQLenSlot (by have := wordsFor_mono w hLenLeA; have := S.hBankQA; omega)
            (by have hF := S.hFitQA; unfold Fits at hF ⊢; omega) hMem2
            (by unfold flatModelRemTime at hTimeL; rw [hAdvQMul] at hTimeL; unfold flatModelAdvQCost at hTimeL; omega)
        have hParBr : parentInv st c_br := E.hParentPres hParL
          (fun rg hAbv => by
            rcases hAbv with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, _, rfl⟩
            · exact hGBr.hZero.trans hGL.hZero.symm
            · exact hGBr.hOne.trans hGL.hOne.symm
            · exact hGBr.hW.trans hGL.hW.symm
            · exact hFrBrCap cls
            · exact hFrBrFR i)
          (fun a hAbv => hMemBrOut2S0 a (Or.inr (Or.inr (by
            have := fsp_isSavedMemAbove0_not_lt4 hAbv; have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); omega))))
        dsimp only [RHS]; rw [eBr, hLoopEq, flatEvalRAMPhase_eq_runWithin hLoadPost, bind_assoc, simulateQ_bind, foldSub_bind]
        rw [foldSub_congr_halt_m2
          (K₂ := fun (res : Option (List Bool × RAMCfg R.r)) (st' : σ_ext × ℕ) => match res with
            | some (respBits, c₀') => foldSub HE.simMPrim stepS (fun b' ⟨s, _⟩ => K_halt b' s)
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                  (contPost (respBits, ⟨c₀'.data, c₀'.touched⟩))) st'
            | none => K_halt false st'.1)
          (fun res ⟨s, r⟩ => by cases res with
            | none => simp only [pure_bind, simulateQ_pure, foldSub_pure, contPost]
            | some p => rcases p with ⟨out, c'⟩; dsimp only; rw [pure_bind])]
        refine flatR2Phase2_exec_gen E 1 h1Lt (by decide) uPostPC postAbortChkPC R.handlePostP
          hDisp1Eq S.hPostSitesFit (flatModelDispR_ge_post R) hProgPost
          (tReserve := (T_A - c_A.time) + flatModelAdvQCost w n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) +
            (21 * (n_A + nAns_A) + 2 * advDispFuel (advQuerySitesAux 0 p_A).length + 25) + 80)
          (fun respBits c₀' st' => foldSub HE.simMPrim stepS (fun b' ⟨s, _⟩ => K_halt b' s)
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
              (contPost (respBits, ⟨c₀'.data, c₀'.touched⟩))) st')
          (fun st' => K_halt false st'.1) (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
          (S.hInvW.2.2.2.1 _ _ _ _ _ _ hInvPost)
          snap (BitCodec.encode gq) c₀_post hLoadPost hFitsSnap hHPost hCanonPost
          st sessRem cap0 cap1 c_br hGBr hParBr (hpcBr.trans hUPostEq)
          ((hFrBrCap 0).trans hC0L) ((hFrBrCap 1).trans hC1L)
          ((hFrBrCtrl 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBk2L)
          hPh1Br ((hFrBrCtrl 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSCL)
          hFitSessRem (fun i => ((hFrBrR2 hr₂ i).trans (hR2Regs i)).trans (by rw [hRegsC0Post])) hMem2Br
          (by unfold flatModelRemTime at hTimeL; rw [hAdvQMul] at hTimeL
              have : flatModelAdvQCost w n_A nAns_A p_A = 90 + 63 * n_A + 21 * nAns_A + 11 * (nAns_A / w) + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
              omega) ?_
        intro respBits c₀' tU qP _ wP st' sessRem' cap0' cap1' c_ex hPostOut hFitsC0' htU hqP hwP hSCLe
          hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPGeEx hAPEndEx hUnpEx hR2Ex hMem2Ex
          hFrEx hMemOutEx hTimeEx
        have hFitSessRem' : Fits w sessRem' := by unfold Fits at hFitSessRem ⊢; omega
        cases respBits with
        | nil =>
            let s1 := RAMCfg.mk abortSubPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
            have e0 : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime s1 := by
              simpa [s1, hpcEx] using exec_branch_eq_true (spec := spec_out) (maxTime := maxTime) c_ex
                (by rw [hpcEx]; exact hpPostAb) (by rw [hALEx, hGEx.hZero]; rfl) (by omega)
            rw [e0]; simp only [contPost, simulateQ_pure, foldSub_pure]
            exact E.execAbort { hGEx with } (E.hParentPres hParEx (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0Ex hC1Ex (by dsimp [s1]; omega)
        | cons b0 tl =>
            rcases hPostOut.2.2.2 with hNil | ⟨hRespLen, hPairEnc, hInvNext⟩
            · cases hNil
            · have hRespLenMax : (b0 :: tl).length ≤ nAns_A := le_trans hRespLen (S.hAnsALe gq)
              have hShortA : ShortAnsAt G ans_A gq (ws.game.decR gq (b0 :: tl)) :=
                shortAnsAt_of_pair_encode_append hRespLen hPairEnc
              obtain ⟨hFitBits, hFitOut, hTA', hOutIco, hHNext, hCNext, hKNext⟩ := hAnsFull (ws.game.decR gq (b0 :: tl)) hShortA
              dsimp only [contPost]; simp only [hFitBits, hFitOut, and_self, hTA', ↓reduceIte]
              let s1 := RAMCfg.mk (postAbortChkPC + 1) c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
              let s2 := RAMCfg.mk advQRetPC s1.data (s1.time + 1) s1.queries s1.touched
              have eSkip : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime s1 := by
                simpa [s1, hpcEx] using exec_branch_eq_false (spec := spec_out) (maxTime := maxTime) c_ex
                  (by rw [hpcEx]; exact hpPostAb) (by rw [hALEx, hGEx.hZero]; simp) (by omega)
              have eJQR : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
                exec_jump s1 hpPostJmp (by dsimp [s1]; omega)
              have hFrEx512 : ∀ (j : Fin (flatRShift + r_A)),
                  512 ≤ j.val → j.val ≠ 512 → j.val ≠ 513 → j.val ≠ 529 → j.val ≠ 530 → j.val ≠ 531 → j.val ≠ 533 →
                  c_ex.data.regs (fA j) = c_br.data.regs (fA j) := fun j hGe h0 h1 h17 h18 h19 h21 =>
                hFrEx j (reg_ne_of_val (by fspm2b_val)) (fun _ => reg_ne_of_val (by fspm2b_val))
                  (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))
                  (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))
                  (fun _ => reg_ne_of_val (by fspm2b_val))
              obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, _, htN⟩ :=
                flatAdvQRet_disp_exec (G := G) (spec_out := spec_out) (maxTime := maxTime) (advEnd := 2 * bankSz w)
                  G_geom (by omega) S.hASitesFit hProgQR hDispAdvProg hFitsA hkSite hSiteEq hPairEnc hFitBits hOutIco
                  (S.hGameQPos gq) (c_ex := s2) { hGEx with } rfl
                  ((hFrEx512 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hSOBr)
                  ((hFrEx512 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hSRBr)
                  ((hFrEx512 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans (hSLBr.trans hLenEqG))
                  hALEx (hLenEqG ▸ hQLenSlot) (by change 2 * bankSz w ≤ c_ex.data.regs regAPtr; omega)
                  (by change c_ex.data.regs regAPtr + wordsFor w (b0 :: tl).length ≤ 4 * bankSz w; omega)
                  (by change unpackWords w c_ex.data.mem (flatSlot w slotWords 0) (BitCodec.encode gq).length = _
                      rw [← hLenEqG, ← hSlot0Br]
                      refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len) fun j hj => ?_
                      have : flatSlot w slotWords 0 + slotWords = flatSlot w slotWords 1 := by unfold flatSlot; omega
                      exact hMemOutEx _ (Or.inr (Or.inl ⟨by have := flatSlot_ge_three_bank w slotWords 0; omega, by omega⟩)))
                  hUnpEx
                  (fun j => (hFrEx512 _ (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega)
                    (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega)
                    (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega)).trans ((hFrBrAdv j).trans (hAdvRegs j)))
                  (fun u hu => (hMemOutEx u (Or.inl (by omega))).trans ((hMemBrOut2S0 u (Or.inl hu)).trans (hMem0 u hu)))
                  (by have hEncLen := congrArg List.length hPairEnc; simp only [List.length_append, List.length_cons] at hEncLen hRespLenMax ⊢; dsimp [s2, s1]; omega)
              rw [eSkip, eJQR, eRet]
              have hParN : parentInv st' c_next := E.hParentPres hParEx
                (fun rg hAbv => by
                  rcases hAbv with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, _, rfl⟩
                  · exact hGN.hZero.trans hGEx.hZero.symm
                  · exact hGN.hOne.trans hGEx.hOne.symm
                  · exact hGN.hW.trans hGEx.hW.symm
                  · exact hFrN _ (reg_not_mem_of_val (by fspm2b_val))
                  · exact hFrN _ (reg_not_mem_of_val (by fspm2b_val)))
                (fun a hAbv => hMemNOut0 a (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))
              exact ih (qFuel', tRem - tU, qPRem - qP, wPRem - wP, st', sessRem', ⟨c₀'.data, c₀'.touched⟩)
                rem' cap0' cap1' _ c_next hFitsA' hHNext hCNext hKNext hGN hpcN hAdvN hMem0N
                ⟨hFitsC0', hInvNext, hFitFuel', hFitSessRem', hParN,
                 (hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans hC0Ex,
                 (hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans hC1Ex,
                 (hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans hBk2Ex,
                 (hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans
                   ((hFrEx512 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hF2Br),
                 (hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans hSCEx,
                 fun i => (hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans (hR2Ex i),
                 fun u hu => (hMemNOut0 _ (by omega)).trans (hMem2Ex u hu),
                 by unfold flatModelRemTime; dsimp only [s2, s1] at hTA' htN ⊢; omega⟩

private theorem progAt_append_m2 {r : ℕ} {p a b : RAMProgram r} {off : ℕ}
    (ha : ProgAt p off a) (hb : ProgAt p (off + a.length) b) : ProgAt p off (a ++ b) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < a.length
  · rw [List.getElem_append_left h]; exact ha i h
  · have h' : i - a.length < b.length := by omega
    rw [List.getElem_append_right (Nat.not_lt.mp h)]
    have hEq : off + i = off + a.length + (i - a.length) := by omega
    rw [hEq]; exact hb (i - a.length) h'

set_option maxHeartbeats 3200000 in
set_option linter.unusedSimpArgs false in
/-- Master Stage-2 execution theorem for `flatModelSubCode` (`depth = 0`), establishing `AdvSubWhere.exec`
for both Challenger (`hybAmbEnv_adv`, `isCoin = false`) and PRG (`hybCoinTopEnv`, `isCoin = true`). -/
theorem flatModelSub_exec {ιG ιT ιP ιOut : Type}
    {G : OracleSpec ιG} {T : OracleSpec ιT} {Prim : OracleSpec ιP} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A K w slotWords T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
      nChMax n_sess nAns_sess callerBase : ℕ}
    {ans_A : G.Domain → ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
    {kindOf : G.Domain → Fin K} {counts : Fin K → ℕ}
    {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
    {ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool}
    {dfltCtx : PrefixCtx} {flip : Bool}
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (AE : AmbEnv Prim bPrim (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ)
      spec_out ansOut mode clsP)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (hPrimCls0 : AE.PE.primCls = 0)
    (hMidEq : ∀ afterDPC, AE.PE.midPrimHubPC afterDPC - (if HE.isCoin then 325 else 81) = afterDPC)
    (hSimAmb : ∀ pq : (MPrimGA ℓ Pt).Domain,
      AE.simAmb (.inl ⟨pq⟩) =
        (fun a : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } =>
          (⟨a.1, (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a.1).2 a.2⟩ :
            { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) (.inl ⟨pq⟩) a }))
        <$> HE.simMPrim pq)
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    (o : FlatModelCtx G r_A R.r) :
    ∀ {σ_ext β : Type}
      {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
      {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
      (_hMode : ModeSpec mode spec_out w clsP)
      (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
        (flatModelSubRetTargets p_A R basePC ++ extraRets) faultPC p)
      (_hCallerFit : Fits w (1 + extraRets.length))
      (_hProg : ProgAt p basePC
        (flatModelSubCode HE.isCoin w slotWords Q_G_tot flip p_A R hr₂ basePC qUpPC hDonePC
          (AE.PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
      (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
      (parentReserve : σ_ext → ℕ)
      (parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
      (_hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))},
        parentInv st c₁ →
        (∀ rg, IsSavedAbove AE.PE.primCls 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
        (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
        parentInv st c₂)
      (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
        (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
            OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
      (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
      (_hStepGame : ∀ (sq : (SessGA ℓ).Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ)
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
        c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ Q_P_tot →
        (∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a })
          (ansBits : List Bool) (st' : σ_ext) (cap0' cap1' qParent : ℕ)
          (cRet : RAMCfg (linkRegs rChain (flatRShift + r_A))),
          BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') = BitCodec.encode sq ++ ansBits →
          ansBits.length ≤ ansSess sq →
          GlobalStateInv w cRet → parentInv st' cRet →
          cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
          cRet.pc = basePC + flatModelSubQRetOff p_A R →
          cRet.data.regs regALen = ansBits.length →
          unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
          (4 + 0) * bankSz w ≤ cRet.data.regs regAPtr →
          (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
            (slotBase w slotWords (4 + 3 * 0) ≤ cRet.data.regs regAPtr ∧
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
          (stepGame sq st K_after))
      (_hExit : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ)
        (c_done : RAMCfg (linkRegs rChain (flatRShift + r_A))),
        GlobalStateInv w c_done → parentInv st c_done →
        c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 →
        c_done.pc = hDonePC →
        Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
        (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
          (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < (4 + 0) * bankSz w) →
        decodeOrDefault false
          (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
        c_done.time + parentReserve st ≤ maxTime → qUsed ≤ Q_P_tot →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_done))
          (K_halt b st))
      (_a : Unit) (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      GlobalStateInv w c_in →
      InitBelow w (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone o) 0 c_in →
      parentInv st₀ c_in →
      c_in.data.regs (capReg 0) = cap0 → c_in.data.regs (capReg 1) = cap1 →
      c_in.pc = basePC + 0 →
      unpackWords w c_in.data.mem (upGQSlot w slotWords 0) 0 = BitCodec.encode () →
      c_in.time + flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A
        p_A kindOf R InvPaused InvDone o + parentReserve st₀ ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in))
        (foldSub AE.simAmb stepGame K_halt
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansSess))
            (flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot Q_G_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
              InvPaused InvDone o))
          st₀) := by
  intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
    hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres0
    stepGame K_halt hStepGame0 hExitH0 _ st₀ cap0 cap1 c_in hGIn hInit hParIn hC0In hC1In hpcIn _ hTimeIn
  have hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))},
      parentInv st c₁ →
      (∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂ := by rw [← hPrimCls0]; exact hParentPres0
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  -- First rewrite RHS via `foldSub_capInrChal_eq` and `foldSub_liftMPrimToHybS0_eq`!
  unfold flatModelStage2Comp
  rw [foldSub_capInrChal_eq, foldSub_liftMPrimToHybS0_eq AE.simAmb HE.simMPrim hSimAmb]
  -- Unpack `flatModelSubCode` segments via `ProgAt.split_append`
  let doneEntryPC := basePC + 4
  let uFinPC := doneEntryPC + 8
  let pausedEntryPC := uFinPC + relocCallUnit2ALen R.finishP
  let uResPC := pausedEntryPC + 6
  let resAbortChkPC := uResPC + relocCallUnit2ALen R.resumeP
  let advQRetPC := resAbortChkPC + 1
  let advBasePC := advQRetPC + 52
  let advQBridgePC := advBasePC + advUnitLenF p_A
  let uPostPC := advQBridgePC + 56
  let postAbortChkPC := uPostPC + relocCallUnit2ALen R.handlePostP
  let advHaltPC := postAbortChkPC + 2
  let advFuelZeroPC := advHaltPC + 6
  let abortSubPC := advHaltPC + 8
  let sessRouterPC := abortSubPC + 3
  let sessBridgePC := sessRouterPC + 5
  let qRetPC := sessBridgePC + 60
  let primCallPC := qRetPC + 53
  let r2DispIdxPC := primCallPC + 69
  let dispPCs := [relocCallDispPC2 uResPC R.resumeP, relocCallDispPC2 uPostPC R.handlePostP, relocCallDispPC2 uFinPC R.finishP]
  have hQRetEq : qRetPC = basePC + flatModelSubQRetOff p_A R := by
    dsimp only [qRetPC, sessBridgePC, sessRouterPC, abortSubPC, advHaltPC, postAbortChkPC, uPostPC,
      advQBridgePC, advBasePC, advQRetPC, resAbortChkPC, uResPC, pausedEntryPC, uFinPC, doneEntryPC]
    unfold flatModelSubQRetOff; omega
  have hRetTgtEq : flatModelSubRetTargets p_A R basePC = [primCallPC + 1 + 34] := by
    unfold flatModelSubRetTargets; congr 1
    dsimp only [primCallPC]; rw [hQRetEq]
  rw [hRetTgtEq] at H
  rw [← hQRetEq] at hStepGame0
  unfold flatModelSubCode at hProg
  dsimp only at hProg
  rw [hMidEq (dPC + queryDispatchLen mode)] at hProg
  simp only [List.append_assoc] at hProg
  obtain ⟨hPEntry, hR01⟩ := ProgAt.split_append hProg
  rw [show basePC + 4 = doneEntryPC from rfl] at hR01
  obtain ⟨hPLoadB, hR02⟩ := ProgAt.split_append hR01
  rw [flatLoadBoolPairCode_length] at hR02
  obtain ⟨hPFinPh, hR03⟩ := ProgAt.split_append hR02
  have hProgLoadFin : ProgAt p doneEntryPC (flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++ [.const fcR2SavePh 2]) :=
    progAt_append_m2 hPLoadB (by simpa [flatLoadBoolPairCode_length] using hPFinPh)
  rw [show doneEntryPC + 7 + 1 = uFinPC by omega] at hR03
  obtain ⟨hProgFin, hR04⟩ := ProgAt.split_append hR03
  rw [relocCallUnit2A_length] at hR04
  obtain ⟨hPFlip, hR05⟩ := ProgAt.split_append hR04
  rw [flatLoadFlipCode_length] at hR05
  obtain ⟨hPResPh, hR06⟩ := ProgAt.split_append hR05
  rw [show pausedEntryPC + 5 + 1 = uResPC by omega] at hR06
  obtain ⟨hProgRes, hR07⟩ := ProgAt.split_append hR06
  rw [relocCallUnit2A_length] at hR07
  obtain ⟨hPResAb0, hR08⟩ := ProgAt.split_append hR07
  have hpResAb : p[resAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC) := by
    simpa using hPResAb0 0 (by simp)
  rw [show resAbortChkPC + 1 = advQRetPC from rfl] at hR08
  obtain ⟨hProgQR, hR09⟩ := ProgAt.split_append hR08
  rw [flatAdvQRetCode_length, show advQRetPC + 52 = advBasePC from rfl] at hR09
  obtain ⟨hProgAdv, hR10⟩ := ProgAt.split_append hR09
  rw [compileAdvUnit_length_eq_advUnitLenF, show advBasePC + advUnitLenF p_A = advQBridgePC from rfl] at hR10
  obtain ⟨hProgQB, hR11⟩ := ProgAt.split_append hR10
  rw [flatAdvQBridgeCode_length] at hR11
  obtain ⟨hProgPost, hR12⟩ := ProgAt.split_append hR11
  rw [relocCallUnit2A_length] at hR12
  obtain ⟨hPPostTail0, hR13⟩ := ProgAt.split_append hR12
  have hpPostAb : p[postAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC) := by
    simpa using hPPostTail0 0 (by simp)
  have hpPostJmp : p[postAbortChkPC + 1]? = some (.jump advQRetPC) := by
    simpa using hPPostTail0 1 (by simp)
  rw [show postAbortChkPC + 2 = advHaltPC from rfl] at hR13
  obtain ⟨hProgExtBit, hR14⟩ := ProgAt.split_append hR13
  rw [extractBoolBitCode_length] at hR14
  obtain ⟨hP13, hR15⟩ := ProgAt.split_append hR14
  have hpHaltJmp : p[advHaltPC + 5]? = some (.jump doneEntryPC) := by simpa using hP13 0 (by simp)
  have hpFZSet : p[advFuelZeroPC]? = some (.const fcBit2 0) := by
    rw [show advFuelZeroPC = advHaltPC + 5 + 1 by omega]; exact hP13 1 (by simp)
  have hpFZJmp : p[advFuelZeroPC + 1]? = some (.jump doneEntryPC) := by
    rw [show advFuelZeroPC + 1 = advHaltPC + 5 + 2 by omega]; exact hP13 2 (by simp)
  have hProgAbort : ProgAt p abortSubPC [.const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC] := by
    intro i hi; have h := hP13 (3 + i) (by simp at hi ⊢; omega)
    rw [show abortSubPC + i = advHaltPC + 5 + (3 + i) by omega]
    rcases i with _ | _ | _ | i <;> [exact h; exact h; exact h; (simp at hi; omega)]
  have hProgRouter : ProgAt p sessRouterPC
      [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
       .branch (.eq regTmp1 regZero) sessBridgePC,
       .branch (.eq fcSessCap regZero) abortSubPC,
       .bin .sub fcSessCap fcSessCap regOne] := by
    intro i hi; have h := hP13 (6 + i) (by simp at hi ⊢; omega)
    rw [show sessRouterPC + i = advHaltPC + 5 + (6 + i) by omega]
    rcases i with _ | _ | _ | _ | _ | i <;> [exact h; exact h; exact h; exact h; exact h; (simp at hi; omega)]
  rw [show advHaltPC + 5 + 11 = sessBridgePC by omega] at hR15
  obtain ⟨hProgBridge, hR16⟩ := ProgAt.split_append hR15
  rw [flatR2SessBridgeCode_length] at hR16
  obtain ⟨hPQRetBody, hR17⟩ := ProgAt.split_append hR16
  rw [flatR2SessRetCode_length] at hR17
  obtain ⟨hP16, hR18⟩ := ProgAt.split_append hR17
  have hProgQRet : ProgAt p qRetPC
      (flatR2SessRetCode w slotWords qRetPC ++ [.copy regRetIdx fcR2SaveRet, .jump r2DispIdxPC]) :=
    progAt_append_m2 hPQRetBody (fun i hi => by
      rw [flatR2SessRetCode_length]; rcases i with _ | _ | i <;> [exact hP16 0 (by simp); exact hP16 1 (by simp); simp at hi])
  rw [show qRetPC + 51 + 3 = primCallPC + 1 by omega] at hR18
  obtain ⟨hPHyb, hR19⟩ := ProgAt.split_append hR18
  have hProgPrim : ProgAt p primCallPC
      ([.const (regHubCaller hrChain) 0] ++
        flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) r2DispIdxPC) :=
    progAt_append_m2 (fun i hi => by
      rcases i with _ | i <;> [ (rw [show primCallPC + 0 = qRetPC + 51 + 2 by omega]; exact hP16 2 (by simp)); simp at hi])
      (by simpa using hPHyb)
  have hProgIdx : ProgAt p r2DispIdxPC (idxTableCode fcR2SavePh regTmp1 0 dispPCs faultPC) := by
    rw [flatHybCallCode_length, show primCallPC + 1 + 68 = r2DispIdxPC by omega] at hR19; exact hR19
  let E2 : FlatR2Stage2Env (Q_P_tot := Q_P_tot) (ansSess := ansSess) (qPredSess := qPredSess)
      (n_sess := n_sess) (nAns_sess := nAns_sess) (wPCap := W_P_tot) (extraRets := extraRets)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) (p := p)
      HE G_geom R hr₂ abortSubPC sessRouterPC sessBridgePC qRetPC dispPCs
      (flatModelDispR R) (flatModelPrimStepCost 0 R) (flatModelSessStepCost n_sess nAns_sess R)
      Rel_final parentReserve parentInv stepGame K_halt :=
    ⟨hMode, S.hLawMPrim, S.hLawSess, S.hShortNEMPrim, S.hShortNESess, S.hSlotSess, S.hFitSess,
     S.hAnsSessLe, S.hMPrimFit, FlatR2PrimLayout.ofModel primCallPC r2DispIdxPC hProgPrim hProgIdx,
     rfl, hCallerFit, H, hProgAbort, hProgRouter, hProgBridge, hProgQRet,
     by unfold flatModelPrimStepCost; dsimp [FlatR2PrimLayout.ofModel]; omega,
     by unfold flatModelSessStepCost; omega, hParentPres, hStepGame0, hExitH0⟩
  have hMinCostGe : 20 ≤ flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A
      p_A kindOf R InvPaused InvDone o := by
    unfold flatModelMinCost; cases o.2 <;> dsimp only <;> ((try split_ifs) <;> omega)
  let s1 := RAMCfg.mk (basePC + 1) (c_in.data.set fcSessCap Q_G_tot) (c_in.time + 1) c_in.queries c_in.touched
  have eSetCap : ramExec (spec := spec_out) w p maxTime c_in = ramExec w p maxTime s1 := by
    simpa [s1, hpcIn] using exec_const (spec := spec_out) (maxTime := maxTime) c_in
      (by rw [hpcIn, Nat.add_zero]; exact hPEntry 0 (by simp)) S.hFitQGSess (by omega)
  have hFrS1 : ∀ rg, rg ≠ fcSessCap → s1.data.regs rg = c_in.data.regs rg :=
    fun _ h => Function.update_of_ne h _ _
  have hGs1 : GlobalStateInv w s1 := fsp_mkGInv_frame (W := [fcSessCap]) hGIn
    (fun rg h => hFrS1 rg (by simpa using h))
    (reg_not_mem_of_val (by fspm2b_val)) (reg_not_mem_of_val (by fspm2b_val))
    (reg_not_mem_of_val (by fspm2b_val)) (fun cls => reg_not_mem_of_val (by fspm2b_val))
    hGIn.hMemFits hGIn.hTouched
  have hParS1 : parentInv st₀ s1 := hParentPres hParIn
    (fun rg hAbv => hFrS1 rg (isSavedAbove_ne_fA hAbv _)) (fun _ _ => rfl)
  have hPrimCostMono : flatModelPrimStepCost 0 R ≤ flatModelPrimStepCost callerBase R := by
    unfold flatModelPrimStepCost; omega
  obtain ⟨⟨hBaseInit, _⟩, _, _⟩ := hInit
  rcases o with ⟨ctx, mid⟩
  obtain ⟨hBk2Init, hF2Init, hMidInit⟩ := hBaseInit
  cases mid with
  | aborted =>
      have hFP2 : c_in.data.regs fcPaused = 2 := hMidInit
      let s2 := RAMCfg.mk (basePC + 2) s1.data (s1.time + 1) s1.queries s1.touched
      let s3 := RAMCfg.mk (basePC + 3) s2.data (s2.time + 1) s2.queries s2.touched
      let s4 := RAMCfg.mk abortSubPC s3.data (s3.time + 1) s3.queries s3.touched
      have hFPS1 : s1.data.regs fcPaused = 2 := (hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hFP2
      have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
        exec_branch_eq_false s1 (hPEntry 1 (by simp)) (by rw [hFPS1, hGs1.hZero]; decide) (by dsimp [s1]; omega)
      have e2 : ramExec (spec := spec_out) w p maxTime s2 = ramExec w p maxTime s3 :=
        exec_branch_eq_false s2 (hPEntry 2 (by simp)) (by change s1.data.regs fcPaused ≠ s1.data.regs regOne; rw [hFPS1, hGs1.hOne]; decide) (by dsimp [s2, s1]; omega)
      have e3 : ramExec (spec := spec_out) w p maxTime s3 = ramExec w p maxTime s4 :=
        exec_jump s3 (hPEntry 3 (by simp)) (by dsimp [s3, s2, s1]; omega)
      rw [eSetCap, e1, e2, e3]; simp only [flatModelStage2Raw, simulateQ_pure, foldSub_pure]
      exact E2.execAbort { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl)) rfl
        ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hC0In)
        ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hC1In) (by dsimp [s4, s3, s2, s1]; omega)
  | done b snap₂ =>
      obtain ⟨hFP0, hBit2, hR2Snap, hMem2Snap, hFitsSnap, hExDone⟩ := hMidInit
      obtain ⟨tRem, qPRem, wPRem, _, hInvDone, hCostLe⟩ :=
        flatModelMinCost_done_spec (w := w) (callerBase := callerBase) (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A)
          (Q_P_tot := Q_P_tot) (Q_G_tot := Q_G_tot) (n_A := n_A) (nAns_A := nAns_A) (n_sess := n_sess)
          (nAns_sess := nAns_sess) (ans_A := ans_A) (p_A := p_A) (kindOf := kindOf) (R := R) (InvPaused := InvPaused)
          (ctx := ctx) (b := b) hExDone
      let s2 := RAMCfg.mk doneEntryPC s1.data (s1.time + 1) s1.queries s1.touched
      have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
        exec_branch_eq_true s1 (hPEntry 1 (by simp))
          (by rw [hGs1.hZero]; exact (hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hFP0) (by dsimp [s1]; omega)
      rw [eSetCap, e1]
      have hStage2Eq : flatModelStage2Raw (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
          InvPaused InvDone (ctx, .done b snap₂) =
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap₂ [b, flip] >>=
            fun res => pure (decodeOrDefault false res.1)) := by
        unfold flatModelStage2Raw; dsimp only; simp only [hExDone, ↓reduceIte]
      rw [hStage2Eq]
      have hMulP := Nat.mul_le_mul_right qPRem hPrimCostMono
      have hInvF := S.hDoneToFin _ _ _ _ hInvDone
      exact flatR2Finish_exec_gen E2 flip S.hFinSitesFit doneEntryPC uFinPC rfl
        hProgLoadFin hProgFin ⟨by simp [dispPCs], rfl⟩ (flatModelDispR_ge_fin R)
        tRem qPRem wPRem snap₂ b st₀ Q_G_tot cap0 cap1 s2
        (S.hInvW.2.2.2.2 _ _ _ _ hInvF) (S.hFin _ _ _ _ _ hInvF) hFitsSnap { hGs1 with }
        (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl)) rfl
        ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hC0In)
        ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hC1In)
        ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hBk2Init)
        ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hBit2)
        (by simp [s2, s1, RAMData.set]) S.hFitQGSess
        (fun i => (hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans (hR2Snap i)) hMem2Snap
        (by dsimp only [s2, s1]; unfold flatModelRemTime at hCostLe; omega)
  | paused gq snap₂ c_A fuelA ptr len outR outLen k =>
      obtain ⟨hFP1, hR2Snap, hMem2Snap, hAdvInit, hMem0Init, hSOInit, hSRInit, hSLInit, hSlot0Init,
        hFitsSnap, hFitsA, hExPaused, ⟨hkSite, hSiteEq⟩, _, hLenEqG, hLenLeA, _, hQA1, _, _⟩ := hMidInit
      obtain ⟨rem, tRem, qPRem, wPRem, _, hInvPaused, hAdvOK, hCostLe⟩ :=
        flatModelMinCost_paused_spec (w := w) (callerBase := callerBase) (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A)
          (Q_P_tot := Q_P_tot) (Q_G_tot := Q_G_tot) (n_A := n_A) (nAns_A := nAns_A) (n_sess := n_sess)
          (nAns_sess := nAns_sess) (ans_A := ans_A) (p_A := p_A) (kindOf := kindOf) (R := R) (InvPaused := InvPaused)
          (InvDone := InvDone) (ctx := ctx) (k := k) hExPaused
      have hMulP := Nat.mul_le_mul_right qPRem hPrimCostMono
      have hAdvQMul : flatModelAdvQCost w n_A nAns_A p_A * (Q_A - c_A.queries) =
          flatModelAdvQCost w n_A nAns_A p_A + flatModelAdvQCost w n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) := by
        have hEqQ : Q_A - c_A.queries = 1 + (Q_A - (c_A.queries + 1)) := by omega
        rw [hEqQ, Nat.mul_add, Nat.mul_one]
      have hFPS1 : s1.data.regs fcPaused = 1 := (hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hFP1
      let s2 := RAMCfg.mk (basePC + 2) s1.data (s1.time + 1) s1.queries s1.touched
      let s3 := RAMCfg.mk pausedEntryPC s2.data (s2.time + 1) s2.queries s2.touched
      have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
        exec_branch_eq_false s1 (hPEntry 1 (by simp)) (by rw [hFPS1, hGs1.hZero]; decide) (by dsimp [s1]; omega)
      have e2 : ramExec (spec := spec_out) w p maxTime s2 = ramExec w p maxTime s3 :=
        exec_branch_eq_true s2 (hPEntry 2 (by simp)) (by change s1.data.regs fcPaused = s1.data.regs regOne; rw [hFPS1, hGs1.hOne]) (by dsimp [s2, s1]; omega)
      have hBGe2 : 2 ≤ bankSz w := by
        unfold bankSz; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ w - 4 by have := G_geom.hw_lo; omega); omega
      obtain ⟨c_lf, eLF, hpcLF, hmemLF, _, htcLF, htLF, hFrLF⟩ :=
        flatLoadFlipCode_exec (spec := spec_out) (maxTime := maxTime) flip hw1 hPFlip
          (by unfold Fits; omega) s3 rfl hGs1.hOne (by dsimp [s3, s2, s1]; omega)
      let c_u := RAMCfg.mk uResPC (c_lf.data.set fcR2SavePh 0) (c_lf.time + 1) c_lf.queries c_lf.touched
      have ePh0 : ramExec (spec := spec_out) w p maxTime c_lf = ramExec w p maxTime c_u := by
        simpa [c_u, hpcLF, uResPC] using exec_const (spec := spec_out) (maxTime := maxTime) c_lf
          (by rw [hpcLF]; exact hPResPh 0 (by simp)) (Nat.two_pow_pos w) (by rw [htLF]; dsimp [s3, s2, s1]; omega)
      have hFrU : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          rg ≠ fcR2SavePh → rg ≠ regTmp1 → rg ≠ regTmp2 → c_u.data.regs rg = s1.data.regs rg :=
        fun rg nPh n1 n2 => by dsimp only [c_u, RAMData.set]; rw [Function.update_of_ne nPh]; exact hFrLF rg n1 n2
      have hPackFlipLen : (packBits w [flip]).length = 1 := by
        rw [packBits_length hw0]; unfold wordsFor
        simp only [Nat.ne_of_gt hw0, ↓reduceIte, List.length_cons, List.length_nil]
        rw [show 1 + w - 1 = w by omega, Nat.div_self hw0]
      have hGU : GlobalStateInv w c_u := fsp_mkGInv_frame (W := [fcR2SavePh, regTmp1, regTmp2]) hGs1
        (fun rg h => by simp at h; exact hFrU rg h.1 h.2.1 h.2.2)
        (reg_not_mem_of_val (by fspm2b_val)) (reg_not_mem_of_val (by fspm2b_val))
        (reg_not_mem_of_val (by fspm2b_val)) (fun cls => reg_not_mem_of_val (by fspm2b_val))
        (fun a => by
          change c_lf.data.mem a < 2 ^ w; rw [hmemLF]
          by_cases h0 : a = 2 * bankSz w
          · subst h0; have hWI0 := writeWords_in s3.data.mem (2 * bankSz w) (1 :: packBits w [flip]) 0 (by simp)
            rw [Nat.add_zero] at hWI0; rw [hWI0]; simp only [List.getElem_cons_zero]; exact Nat.one_lt_two_pow (Nat.ne_of_gt hw0)
          · by_cases h1 : a = 2 * bankSz w + 1
            · subst h1; have hWI := writeWords_in s3.data.mem (2 * bankSz w) (1 :: packBits w [flip]) 1 (by simp [hPackFlipLen])
              rw [hWI]; simp only [List.getElem_cons_succ]; exact packBits_mem_lt [flip] (List.getElem_mem (by omega))
            · rw [writeWords_out _ (2 * bankSz w) _ a (by simp [hPackFlipLen]; omega)]; exact hGs1.hMemFits a)
        (fun a ha => by
          change a ∈ c_lf.touched at ha; rw [htcLF] at ha
          rcases Finset.mem_insert.1 ha with rfl | h1
          · omega
          · rcases Finset.mem_insert.1 h1 with rfl | h0
            · omega
            · exact hGs1.hTouched a h0)
      have hParU : parentInv st₀ c_u := hParentPres hParS1
        (fun rg hAbv => by obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrU rg (hFA _) hSys.2.2.2.2.2.2.2.1 hSys.2.2.2.2.2.2.2.2.1)
        (fun a hAbv => by
          change c_lf.data.mem a = s1.data.mem a; rw [hmemLF]
          have := fsp_isSavedMemAbove0_not_lt4 hAbv
          exact writeWords_out _ (2 * bankSz w) _ a (Or.inr (by simp [hPackFlipLen]; omega)))
      obtain ⟨⟨c₀_res, hLoadRes, hHRes⟩, hCRes⟩ := S.hRes gq rem tRem qPRem wPRem snap₂ hInvPaused
      have hCanonRes := hCRes c₀_res hLoadRes
      obtain ⟨_, _, _, hRegsC0Res, hMemC0Res⟩ := flatRamLoad_props hLoadRes
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hMemC0Res
      have hMem2U : ∀ u < bankSz w, c_u.data.mem (2 * bankSz w + u) = c₀_res.data.mem u := fun u hu => by
        change c_lf.data.mem (2 * bankSz w + u) = _; rw [hmemLF, hMemC0Res]
        by_cases hIn : u < (1 :: packBits w [flip]).length
        · simpa using (writeWords_in s3.data.mem (2 * bankSz w) (1 :: packBits w [flip]) u hIn).trans
            (writeWords_in snap₂.data.mem 0 (1 :: packBits w [flip]) u hIn).symm
        · rw [writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by omega)), writeWords_out _ 0 _ u (Or.inr (by omega))]
          exact hMem2Snap u hu
      let contRes : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
        fun (respBits, snap') => match respBits with
        | [] => pure false
        | _ :: _ =>
            let ans := ws.game.decR gq respBits
            let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
            let wsB := packBits w bits
            let c_A' : RAMCfg r_A :=
              { pc := c_A.pc + 1
                data := ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) wsB⟩
                time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wsB.length
                queries := c_A.queries + 1
                touched := c_A.touched ∪
                  Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                  Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wsB.length) }
            if Fits w bits.length ∧ Fits w (c_A.data.regs outR + wsB.length) then
              if c_A'.time ≤ T_A then
                flatModelStage2Loop w T_A p_A R (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR flip fuelA c_A' qFuel₂ snap'
              else do
                let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap' [false, flip]
                pure (decodeOrDefault false out)
            else do
              let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap' [false, flip]
              pure (decodeOrDefault false out)
      have hStage2Eq : flatModelStage2Raw (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
          InvPaused InvDone (ctx, .paused gq snap₂ c_A fuelA ptr len outR outLen k) =
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes snap₂ [flip] >>= contRes) := by
        unfold flatModelStage2Raw; dsimp only; simp only [hExPaused, ↓reduceIte]
        exact bind_congr fun ⟨respBits, snap'⟩ => by cases respBits <;> rfl
      rw [eSetCap, e1, e2, eLF, ePh0, hStage2Eq, flatEvalRAMPhase_eq_runWithin hLoadRes, bind_assoc, simulateQ_bind, foldSub_bind]
      rw [foldSub_congr_halt_m2
        (K₂ := fun (res : Option (List Bool × RAMCfg R.r)) (st' : σ_ext × ℕ) => match res with
          | some (respBits, c₀') =>
              foldSub HE.simMPrim
                (fun sq ⟨s, r⟩ K => match r with | 0 => K_halt false s | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
                (fun b' ⟨s, _⟩ => K_halt b' s)
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                  (contRes (respBits, ⟨c₀'.data, c₀'.touched⟩))) st'
          | none => K_halt false st'.1)
        (fun res ⟨s, r⟩ => by cases res with
          | none => simp only [pure_bind, simulateQ_pure, foldSub_pure, contRes]
          | some p => rcases p with ⟨out, c'⟩; dsimp only; rw [pure_bind]; rfl)]
      refine flatR2Phase2_exec_gen E2 0 (by simp [dispPCs]) (by decide) uResPC resAbortChkPC R.resumeP
        rfl S.hResSitesFit (flatModelDispR_ge_res R) hProgRes
        (tReserve := (T_A - c_A.time) + flatModelAdvQCost w n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) +
          (21 * (n_A + nAns_A) + 2 * advDispFuel (advQuerySitesAux 0 p_A).length + 25) + 80)
        (fun respBits c₀' st' =>
          foldSub HE.simMPrim
            (fun sq ⟨s, r⟩ K => match r with | 0 => K_halt false s | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
            (fun b' ⟨s, _⟩ => K_halt b' s)
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
              (contRes (respBits, ⟨c₀'.data, c₀'.touched⟩))) st')
        (fun st' => K_halt false st'.1) (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (S.hInvW.2.1 _ _ _ _ _ _ hInvPaused) snap₂ [flip] c₀_res hLoadRes hFitsSnap hHRes hCanonRes
        st₀ Q_G_tot cap0 cap1 c_u hGU hParU rfl
        ((hFrU _ (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))).trans ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hC0In))
        ((hFrU _ (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))).trans ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hC1In))
        ((hFrU _ (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))).trans ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans hBk2Init))
        (by simp [c_u, RAMData.set])
        ((hFrU _ (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))).trans (by simp [s1, RAMData.set]))
        S.hFitQGSess
        (fun i => ((hFrU _ (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))).trans
          ((hFrS1 _ (reg_ne_of_val (by fspm2b_val))).trans (hR2Snap i))).trans (congrFun hRegsC0Res.symm i))
        hMem2U
        (by dsimp only [c_u]; rw [htLF]; dsimp only [s3, s2, s1]
            unfold flatModelRemTime at hCostLe; rw [hAdvQMul] at hCostLe
            have : flatModelAdvQCost w n_A nAns_A p_A = 90 + 63 * n_A + 21 * nAns_A + 11 * (nAns_A / w) + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
            omega) ?_
      intro respBits c₀' tU qP _ wP st' sessRem' cap0' cap1' c_ex hResOut hFitsC0' htU hqP hwP hSCLe
        hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPGeEx hAPEndEx hUnpEx hR2Ex hMem2Ex
        hFrEx hMemOutEx hTimeEx
      have hFitSessRem' : Fits w sessRem' := by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega
      cases respBits with
      | nil =>
          let c1 := RAMCfg.mk abortSubPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
          have e0 : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c1 := by
            simpa [c1, hpcEx] using exec_branch_eq_true (spec := spec_out) (maxTime := maxTime) c_ex
              (by rw [hpcEx]; exact hpResAb) (by rw [hALEx, hGEx.hZero]; rfl) (by omega)
          rw [e0]; simp only [contRes, simulateQ_pure, foldSub_pure]
          exact E2.execAbort { hGEx with } (hParentPres hParEx (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0Ex hC1Ex (by dsimp [c1]; omega)
      | cons b0 tl =>
          rcases hResOut.2.2.2 with hNil | ⟨hRespLen, hPairEnc, hInvPost0⟩
          · cases hNil
          · have hRespLenMax : (b0 :: tl).length ≤ nAns_A := le_trans hRespLen (S.hAnsALe gq)
            have hShortA : ShortAnsAt G ans_A gq (ws.game.decR gq (b0 :: tl)) :=
              shortAnsAt_of_pair_encode_append hRespLen hPairEnc
            obtain ⟨hFitBits, hFitOut, hTA', hOutIco, hHNext, hCNext, hKNext⟩ :=
              hAdvOK (ws.game.decR gq (b0 :: tl)) hShortA
            dsimp only [contRes]; simp only [hFitBits, hFitOut, and_self, hTA', ↓reduceIte]
            let c1 := RAMCfg.mk advQRetPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
            have eSkip : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c1 := by
              simpa [c1, hpcEx, advQRetPC] using exec_branch_eq_false (spec := spec_out) (maxTime := maxTime) c_ex
                (by rw [hpcEx]; exact hpResAb) (by rw [hALEx, hGEx.hZero]; simp) (by omega)
            have hFrEx512 : ∀ (j : Fin (flatRShift + r_A)),
                512 ≤ j.val → j.val ≠ 512 → j.val ≠ 529 → j.val ≠ 530 → j.val ≠ 531 → j.val ≠ 532 → j.val ≠ 533 →
                c_ex.data.regs (fA j) = c_in.data.regs (fA j) := fun j hGe h0 h17 h18 h19 h20 h21 => by
              rw [hFrEx j (reg_ne_of_val (by fspm2b_val)) (fun h => by cases h)
                (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val))
                (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val)) (fun _ => reg_ne_of_val (by fspm2b_val)),
                hFrU (fA j) (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val)) (reg_ne_of_val (by fspm2b_val)),
                hFrS1 (fA j) (reg_ne_of_val (by fspm2b_val))]
            have hQLenSlot : wordsFor w (c_A.data.regs len) ≤ slotWords :=
              le_trans (wordsFor_mono w (by omega : c_A.data.regs len ≤ n_A + nAns_A + 1)) S.hSlotQA
            obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, _, htN⟩ :=
              flatAdvQRet_disp_exec (G := G) (spec_out := spec_out) (maxTime := maxTime) (advEnd := 2 * bankSz w)
                G_geom (by omega) S.hASitesFit hProgQR (progAt_advDisp_of_compileAdvUnit hProgAdv) hFitsA hkSite hSiteEq hPairEnc hFitBits hOutIco
                (S.hGameQPos gq) (c_ex := c1) { hGEx with } rfl
                ((hFrEx512 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hSOInit)
                ((hFrEx512 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hSRInit)
                ((hFrEx512 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans (hSLInit.trans hLenEqG))
                hALEx (hLenEqG ▸ hQLenSlot) (by change 2 * bankSz w ≤ c_ex.data.regs regAPtr; omega)
                (by change c_ex.data.regs regAPtr + wordsFor w (b0 :: tl).length ≤ 4 * bankSz w; omega)
                (by change unpackWords w c_ex.data.mem (flatSlot w slotWords 0) (BitCodec.encode gq).length = _
                    rw [← hLenEqG, ← hSlot0Init]
                    refine unpackWords_congr w (flatSlot w slotWords 0) _ fun j hj => ?_
                    have : flatSlot w slotWords 0 + slotWords = flatSlot w slotWords 1 := by unfold flatSlot; omega
                    rw [hMemOutEx _ (Or.inr (Or.inl ⟨by have := flatSlot_ge_three_bank w slotWords 0; omega, by omega⟩))]
                    change c_lf.data.mem _ = _; rw [hmemLF]
                    exact writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by have := flatSlot_ge_three_bank w slotWords 0; simp [hPackFlipLen]; omega)))
                hUnpEx
                (fun j => (hFrEx512 _ (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega)
                  (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega)
                  (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega)).trans (hAdvInit j))
                (fun u hu => by
                  rw [hMemOutEx u (Or.inl (by omega))]; change c_lf.data.mem u = _
                  rw [hmemLF, writeWords_out _ (2 * bankSz w) _ u (Or.inl (by omega))]; exact hMem0Init u hu)
                (by have hEncLen := congrArg List.length hPairEnc; simp only [List.length_append, List.length_cons] at hEncLen hRespLenMax ⊢; dsimp [c1]; omega)
            rw [eSkip, eRet]
            have hParN : parentInv st' c_next := hParentPres hParEx
              (fun rg hAbv => by
                rcases hAbv with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, _, rfl⟩
                · exact hGN.hZero.trans hGEx.hZero.symm
                · exact hGN.hOne.trans hGEx.hOne.symm
                · exact hGN.hW.trans hGEx.hW.symm
                · exact hFrN _ (reg_not_mem_of_val (by fspm2b_val))
                · exact hFrN _ (reg_not_mem_of_val (by fspm2b_val)))
              (fun a hAbv => hMemNOut0 a (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))
            exact flatModelAdvPostLoop_exec HE S doneEntryPC uFinPC advQRetPC advBasePC
              advQBridgePC uPostPC postAbortChkPC advHaltPC advFuelZeroPC abortSubPC sessRouterPC
              sessBridgePC qRetPC dispPCs Rel_final parentReserve parentInv stepGame K_halt E2
              rfl rfl hProgLoadFin hProgFin hProgQR hProgAdv hProgQB hProgPost hpPostAb hpPostJmp
              hProgExtBit hpHaltJmp hpFZSet hpFZJmp ⟨by simp [dispPCs], rfl⟩ ⟨by simp [dispPCs], rfl⟩
              fuelA qFuel₂ rem (tRem - tU) (qPRem - qP) (wPRem - wP) st' sessRem' cap0' cap1'
              _ ⟨c₀'.data, c₀'.touched⟩ c_next hFitsA' hFitsC0' hHNext hCNext hKNext hInvPost0
              S.hFitFuel2 hFitSessRem' hGN hParN hpcN
              ((hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans hC0Ex)
              ((hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans hC1Ex)
              ((hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans hBk2Ex)
              ((hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans
                ((hFrEx512 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hF2Init))
              ((hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans hSCEx)
              hAdvN hMem0N
              (fun i => (hFrN _ (reg_not_mem_of_val (by fspm2b_val))).trans (hR2Ex i))
              (fun u hu => (hMemNOut0 _ (by omega)).trans (hMem2Ex u hu))
              (by dsimp only [c1] at htN hTA' ⊢; unfold flatModelRemTime; omega)

section ModelAdvSubExports

variable {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  {Pt : Type} [BitCodec Pt]
  {ℓ r_A K w slotWords T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
    nChMax n_sess nAns_sess : ℕ}
  {ans_A : G.Domain → ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}

/-- Generic Stage-2 `AdvSubWhere ... 0` constructor for Model composition → Session. -/
@[expose] noncomputable def flatModelAdvSub {ιP ιOut : Type}
    {Prim : OracleSpec ιP} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ)
      spec_out ansOut mode clsP)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (hPrimCls0 : AE.PE.primCls = 0)
    (hMidEq : ∀ afterDPC, AE.PE.midPrimHubPC afterDPC - (if HE.isCoin then 325 else 81) = afterDPC)
    (hSimAmb : ∀ pq : (MPrimGA ℓ Pt).Domain,
      AE.simAmb (.inl ⟨pq⟩) =
        (fun a : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } =>
          (⟨a.1, (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a.1).2 a.2⟩ :
            { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) (.inl ⟨pq⟩) a }))
        <$> HE.simMPrim pq)
    (G_geom : BankGeom w slotWords)
    (p_A : RAMProgram r_A) (dOut : Bool) (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    (callerBase : ℕ) (o : FlatModelCtx G r_A R.r) :
    AdvSubWhere (G := SessGA ℓ) AE ansSess n_sess qPredSess Unit (flatRShift + r_A) w slotWords
      (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone o)
      0 where
  aInLen := 0
  comp _ := flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot Q_G_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
    InvPaused InvDone o
  hShort _ := flatModelStage2Comp_short S o
  numCallers := 1
  mkRetTargets := flatModelSubRetTargets p_A R
  hRetLen _ := rfl
  codeLen := flatModelSubLen p_A R
  entryOff := 0
  qRetOff := flatModelSubQRetOff p_A R
  hEntryOff := Nat.zero_le _
  hQRetOff := by unfold flatModelSubQRetOff flatModelSubLen; omega
  mkCode := flatModelSubCode HE.isCoin w slotWords Q_G_tot flip p_A R hr₂
  hCodeLen _ _ _ _ _ := flatModelSubCode_length _ _ _ _ _ _ _ _ _ _ _ _ _
  hRetBounds := flatModelSubRetTargets_bounds p_A R
  hProgAllowed basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD _ hFault hGe hGe21 :=
    flatModelSubCode_progAllowed HE.isCoin w slotWords Q_G_tot flip p_A R hr₂ basePC qUpPC hDonePC
      midPrimPC faultPC hQUp hHD hFault hGe hGe21
  instrBitsBound :=
    512 * (p_A.map ramInstrBits).sum +
      relocPhaseBitsTight R.resumeP + relocPhaseBitsTight R.handlePostP +
      relocPhaseBitsTight R.finishP + 170000
  hInstrBits basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFault :=
    flatModelSubCode_instrBits_le G_geom HE.isCoin flip p_A R hr₂ S.hQGSessSmall
      basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFault
  timeBudget :=
    flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A
      p_A kindOf R InvPaused InvDone o
  queryBudget := Q_P_tot
  exec := flatModelSub_exec AE HE hPrimCls0 hMidEq hSimAmb S o

variable (G_geom : BankGeom w slotWords)
  (p_A : RAMProgram r_A) (dOut : Bool) (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
  (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
  (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
    Unit PrefixCtx Bool Unit Bool Bool)
  (dfltCtx : PrefixCtx) (flip : Bool)
  {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
    qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
    InvPre InvPaused InvDone InvPost InvFin)

/-- Specialized Stage-2 `AdvSubWhere ... 0` for Challenger (`CapMode.twoSum`, `HybS0 w ℓ Pt + W_leaf`). -/
@[expose] noncomputable def flatModelAdvSub_adv {ιL : Type} {W_leaf : OracleSpec ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ}
    (callerBase : ℕ) (o : FlatModelCtx G r_A R.r) :
    AdvSubWhere (G := SessGA ℓ) (hybAmbEnv_adv w ℓ Pt W_leaf ansLeaf) ansSess n_sess qPredSess
      Unit (flatRShift + r_A) w slotWords
      (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone o)
      0 :=
  flatModelAdvSub (hybAmbEnv_adv w ℓ Pt W_leaf ansLeaf)
    (flatHybMPrimEnv_adv (Pt := Pt) w ℓ W_leaf ansLeaf) rfl
    (fun afterDPC => by change (afterDPC + 81) - 81 = afterDPC; omega)
    (fun pq => by dsimp only [flatHybMPrimEnv_adv, hybAmbEnv_adv]; rw [Functor.map_map]; rfl)
    G_geom p_A dOut kindOf counts R hr₂ ws dfltCtx flip S callerBase o

/-- Specialized Stage-2 `AdvSubWhere ... 0` for PRG (`CapMode.one`, `HybS0 w ℓ Pt`). -/
@[expose] noncomputable def flatModelAdvSub_coin
    (callerBase : ℕ) (o : FlatModelCtx G r_A R.r) :
    AdvSubWhere (G := SessGA ℓ) (hybCoinTopEnv w ℓ Pt).AE ansSess n_sess qPredSess
      Unit (flatRShift + r_A) w slotWords
      (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone o)
      0 :=
  flatModelAdvSub (hybCoinTopEnv w ℓ Pt).AE
    (flatHybMPrimEnv_coin (Pt := Pt) w ℓ) rfl
    (fun afterDPC => by change (afterDPC + 325) - 325 = afterDPC; omega)
    (fun pq => by dsimp only [flatHybMPrimEnv_coin, hybCoinTopEnv]; rw [Functor.map_map]; exact (id_map _).symm)
    G_geom p_A dOut kindOf counts R hr₂ ws dfltCtx flip S callerBase o

theorem subMatchesSkel_flatModel_adv {ιL : Type} {W_leaf : OracleSpec ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ}
    (callerBase timeBound : ℕ) (o : FlatModelCtx G r_A R.r) :
    SubMatchesSkel
      (flatModelSkel G_geom false flip p_A R hr₂ S.hQGSessSmall timeBound Q_P_tot)
      (flatModelAdvSub_adv (W_leaf := W_leaf) (ansLeaf := ansLeaf) G_geom p_A dOut kindOf counts
        R hr₂ ws dfltCtx flip S callerBase o) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem subMatchesSkel_flatModel_coin
    (callerBase timeBound : ℕ) (o : FlatModelCtx G r_A R.r) :
    SubMatchesSkel
      (flatModelSkel G_geom true flip p_A R hr₂ S.hQGSessSmall timeBound Q_P_tot)
      (flatModelAdvSub_coin G_geom p_A dOut kindOf counts R hr₂ ws dfltCtx flip S callerBase o) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ModelAdvSubExports

end ModelStage2ExecB

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2B
