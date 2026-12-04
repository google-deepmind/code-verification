/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import FlatCliSpec, FlatCliCtx, FlatCliMid, flatCliDfltCtx, flatCliInitP0, flatCliRemTime, flatCliPrimStepCost1, flatCliPrimStepCost2, flatCliR1G1StepCost, RemDecN, flatR1QBufOK appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import FlatHybMPrimEnv, flatRShift, flatSlot, fc*, embFlatR1, embFlatR2, fAAdv, relocCallUnit2ALen, relocPhaseBitsTight, relocTransducer1BitsTight appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets -- proof-setup: allow-public-import flatAdvQBridgeCode, flatAdvQRetCode, flatAdvHaltCode, flatPreExitCode, flatR1GameQCode, flatR1GameRetCode appear in public code definitions
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import advUnitLenF, flatLiftStage1ToOut, flatR2QBufOK appear in public definitions and signatures
import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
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

/-!
# Flat Bank-`0..3` CLI 2-Stage Prologue Stage-1 Code & Phase Engines (`FlatSessionPrologueCli1A`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Part 1A of the flat Bank-`0..3` 2-stage CLI prologue (`A → R₁ → R₂ → Session`):
* `flatCliProlCode`, `flatCliProlLen`, `flatCliProlRetTargets`, `flatCliProlCode_progAllowed`,
  and tight `< immCapC` bit bound `flatCliProlCode_instrBits_le`
  (`512 * sum(p_A) + relocTransducer1BitsTight R₁ + relocPhaseBitsTight R₂.{initP,handlePreP,chDoneP} + 250000`).
* Stage-1 abstract computations `flatCliStage1R1Run`, `flatCliStage1AdvLoop`, `flatCliStage1Raw`,
  and `flatCliStage1Comp` (with Catch-C `outBits = []` early-abort and `qFuelA`/`qFuel₁` fuel-zero
  handling).
* Shared Stage-1 phase execution engines `flatCliR2Phase1_exec` (Bank `2`, `fcHybOwner = 1`) and
  `flatCliR1Phase1_exec` (Bank `1`, `fcHybOwner = 0`, routing `G₁` queries through `R₂.handlePreP`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg RAMCond
  RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  RAMStep ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum
  decodeOrDefault evalRAMPhase natFieldBits packBits ramCanonQueriesWhere ramInstrBits ramLoad
  ramRunHaltsAt ramRunWithin ramStepWithin restrictAnsAt specAnsAt stepFuel supportAnsAt
  unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (encode_prefixCtx_eq_take_768)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec ramExec_det_halt
  ramExec_det_next ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys exec_branch_eq_false
  exec_branch_eq_true exec_const exec_copy exec_jump fA fR fR_ne_fA isProtectedCapReg linkRegs
  not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_length
  packBits_mem_lt packBits_nil queryDispatchLen ramDataFits_ramLoad ramDataFits_ramStep
  regALen regAOut regAPtr regBank regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB
  regStage regTmp1 regTmp2 regTmp3 regW regZero supportAnsAt_subset_support sysReg sysReg_ne
  sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_length wordsFor_mono wordsFor_succ
  wordsFor_zero writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed advDispBasePC
  advDispFuel advQuerySitesAux compileAdvUnit progAllowed_append progAllowed_cons progAllowed_nil
  unpackWords_writeWords_packBits zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_exec
  idxTableCode_length idxTableCode_progAllowed regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regOne
  isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero regSmall_sys
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  ProgSmallC bankSz ctxSlotAddr foldSub hrChain hubBuf1Addr hubBuf2Addr idxTableCode_progSmallC
  immCapC progSmallC_append rChain ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain slotBase
  zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB foldSub_bind foldSub_pure)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (compileAdvUnit_instrSum_le_shifted
  fAShift relocPhaseBitsTight relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat embFlatR1 embFlatR1_injective embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv
  embFlatR1_ne_flatCtrl embFlatR1_ne_sys embFlatR2 embFlatR2_injective embFlatR2_ne_fAAdv
  embFlatR2_ne_flatCtrl embFlatR2_ne_sys fAAdv fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank1
  fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel1P fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut
  fcR1SavePh fcR1SaveQLen fcR1SaveRet fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl
  flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatExtractCtx768Code
  flatExtractCtx768Code_exec flatExtractCtx768Code_length flatExtractCtx768Code_progAllowed
  flatExtractCtx768Code_progSmallC flatHybCallCode flatHybCallCode_length
  flatHybCallCode_progAllowed flatHybCallCode_progSmallC flatLoadEmptyCode flatLoadEmptyCode_exec
  flatLoadEmptyCode_length flatLoadEmptyCode_progAllowed flatLoadEmptyCode_progSmallC
  flatProlPreCode flatProlPreCode_exec flatProlPreCode_length flatProlPreCode_progAllowed
  flatProlPreCode_progSmallC flatRShift flatRShift_off_lt flatSlot flatSlot_end_le_four_bank
  flatSlot_ge_three_bank flatSlot_lt_immCapC isHubSavedReg_flatCtrl not_isProtectedCapReg_embFlatR1
  not_isProtectedCapReg_embFlatR2 not_isProtectedCapReg_flatCtrl ramRunHaltsFlat
  ramRunHaltsFlat_counters_le ramRunHaltsFlat_mono regSmall_embFlatR1 regSmall_embFlatR2
  regSmall_flatCtrl relocCallUnit2A relocCallUnit2ALen relocCallUnit2A_exec_foldQB
  relocCallUnit2A_instrSum_le_sites_immCapC relocCallUnit2A_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_exec_fuelZero flatAdvHaltCode_exec_halt flatAdvHaltCode_length
  flatAdvHaltCode_progAllowed flatAdvHaltCode_progSmallC flatAdvQBridgeCode
  flatAdvQBridgeCode_exec_pos flatAdvQBridgeCode_exec_zero flatAdvQBridgeCode_length
  flatAdvQBridgeCode_progAllowed flatAdvQBridgeCode_progSmallC flatAdvQRetCode
  flatAdvQRetCode_exec flatAdvQRetCode_length flatAdvQRetCode_progAllowed
  flatAdvQRetCode_progSmallC flatPreExitCode flatPreExitCode_exec flatPreExitCode_length
  flatPreExitCode_progAllowed flatPreExitCode_progSmallC flatR1GameQCode
  flatR1GameQCode_exec_fuelZero flatR1GameQCode_exec_mprim flatR1GameQCode_exec_pos
  flatR1GameQCode_length flatR1GameQCode_progAllowed flatR1GameQCode_progSmallC flatR1GameRetCode
  flatR1GameRetCode_exec flatR1GameRetCode_length flatR1GameRetCode_progAllowed
  flatR1GameRetCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (advQuerySitesAux_findIdx_eq
  advUnitLenF compileAdvUnit_length_eq_advUnitLenF compileAdvUnit_progAllowed_bounded
  decode_inl_of_flatR2QBufOK_false encode_zeroPrefixCtx flatLiftStage1ToOut
  flatLiftStage1ToOut_eq_foldSub flatLiftStage1ToOut_pure flatModelDispR flatModelDispR_ge_cd
  flatModelDispR_ge_init flatModelDispR_ge_pre flatR2QBufOK ramRunHaltsFlat_with_dataFits
  relocCallUnit2A_progAllowed_bounded unpackWords_zero_eq_replicate zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx FlatCliMid
  FlatCliPausedFinValid FlatCliPausedHandleValid FlatCliPausedInitValid FlatCliPausedR1OK
  FlatCliSpec RemDecN flatCliBaseInitP0 flatCliDfltCtx flatCliDispR1 flatCliDispR2 flatCliInitP0
  flatCliPausedR1Base flatCliPrimStepCost1 flatCliPrimStepCost2 flatCliR1G1StepCost
  flatCliRemTime flatR1QBufOK mprim_inl_len_eq mprim_sigma_inl_eq r1_sigma_inr_eq remDecN_pos
  remDecN_step)

/-! ## §1. Stage-1 Code Layout (`flatCliProlCode`), `ProgAllowed`, & Tight Bit Bound -/

section CliStage1Code

/-- Exact PC-independent instruction count of `flatCliProlCode`. -/
@[expose] def flatCliProlLen {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) : ℕ :=
  (if saveTopSlot28 then 17 else 0) +
    relocCallUnit2ALen R₂.initP + relocCallUnit2ALen R₁.initP + advUnitLenF p_A +
    relocCallUnit2ALen R₁.handleP + relocCallUnit2ALen R₁.finishP +
    relocCallUnit2ALen R₂.chDoneP + relocCallUnit2ALen R₂.handlePreP + 479

/-- Single `PrimHub` return target of `flatCliProlCode` (shared by both `R₁` and `R₂` via
`fcHybOwner`). -/
@[expose] def flatCliProlRetTargets {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC : ℕ) : List ℕ :=
  let preLen := if saveTopSlot28 then 17 else 0
  let primCallPC := basePC + preLen +
    relocCallUnit2ALen R₂.initP + relocCallUnit2ALen R₁.initP + advUnitLenF p_A +
    relocCallUnit2ALen R₁.handleP + relocCallUnit2ALen R₁.finishP +
    relocCallUnit2ALen R₂.chDoneP + relocCallUnit2ALen R₂.handlePreP + 395
  [primCallPC + 1 + 34]

/-- Stage-1 flat Bank-`0..3` CLI 2-stage prologue program (`A → R₁ → R₂`), using Banks `0..3`,
low `fA`, `1` shared `PrimHub` caller slot (`fcHybOwner = 0` for `R₁`, `1` for `R₂`), Catch-C
`outBits = []` early-abort handling, and leaving Banks `4..11` completely zeroed. -/
@[expose] def flatCliProlCode {r_A : ℕ}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  let preLen := if saveTopSlot28 then 17 else 0
  let setupPC := basePC + preLen
  let loadR2InitPC := setupPC + 8
  let uR2InitPC := loadR2InitPC + 2
  let loadR1InitPC := uR2InitPC + relocCallUnit2ALen R₂.initP
  let uR1InitPC := loadR1InitPC + 2
  let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
  let advBasePC := loadAdvPC + 2
  let advQBridgePC := advBasePC + advUnitLenF p_A
  let uR1HandlePC := advQBridgePC + 56
  let advQRetPC := uR1HandlePC + relocCallUnit2ALen R₁.handleP
  let advHaltPC := advQRetPC + 52
  let advFuelZeroPC := advHaltPC + 6
  let uR1FinPC := advHaltPC + 12
  let r1HaltPC := uR1FinPC + relocCallUnit2ALen R₁.finishP
  let r1FuelZeroPC := r1HaltPC + 6
  let uR2CDPC := r1HaltPC + 12
  let extractCtxPC := uR2CDPC + relocCallUnit2ALen R₂.chDoneP
  let jmpNextPC := extractCtxPC + 26
  let abortStage1PC := jmpNextPC + 1
  let r1QRouterPC := abortStage1PC + 8
  let uR2PrePC := r1QRouterPC + 87
  let preAbortChkPC := uR2PrePC + relocCallUnit2ALen R₂.handlePreP
  let preExitPC := preAbortChkPC + 1
  let r1GameRetPC := preExitPC + 64
  let r1PrimCallPC := r1GameRetPC + 59
  let r2PrimCallPC := r1PrimCallPC + 2
  let primCallPC := r2PrimCallPC + 1
  let hybRetPC := primCallPC + 69
  let r2DispIdxPC := hybRetPC + 1
  let r1DispIdxPC := r2DispIdxPC + 7
  let advDispPC := advDispBasePC advBasePC p_A
  let r1InitDispPC := relocCallDispPC2 uR1InitPC R₁.initP
  let r1HandleDispPC := relocCallDispPC2 uR1HandlePC R₁.handleP
  let r1FinDispPC := relocCallDispPC2 uR1FinPC R₁.finishP
  let r2InitDispPC := relocCallDispPC2 uR2InitPC R₂.initP
  let r2PreDispPC := relocCallDispPC2 uR2PrePC R₂.handlePreP
  let r2CDDispPC := relocCallDispPC2 uR2CDPC R₂.chDoneP
  flatProlPreCode w slotWords inBitLen basePC saveTopSlot28 ++
  [ .const fcBank1 (bankSz w),
    .const fcBank2 (2 * bankSz w),
    .const fcFuel1A qFuelA,
    .const fcFuel1P qFuel₁,
    .const fcFuel2P qFuel₂,
    .const fcPaused 0,
    .const fcR1SavePh 0,
    .const fcR2SavePh 0 ] ++
  flatLoadEmptyCode (2 * bankSz w) ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uR2InitPC r2PrimCallPC loadR1InitPC faultPC R₂.initP ++
  flatLoadEmptyCode (bankSz w) ++
  relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
    uR1InitPC r1QRouterPC loadAdvPC faultPC R₁.initP ++
  flatLoadEmptyCode 0 ++
  compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    advBasePC advQBridgePC advHaltPC faultPC p_A ++
  flatAdvQBridgeCode w slotWords (bankSz w) 1 advQBridgePC advFuelZeroPC fcFuel1A fcR1SavePh ++
  relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
    uR1HandlePC r1QRouterPC advQRetPC faultPC R₁.handleP ++
  flatAdvQRetCode w slotWords advQRetPC advDispPC ++
  flatAdvHaltCode (bankSz w) 2 advHaltPC fcBit1 fcR1SavePh ++
  relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
    uR1FinPC r1QRouterPC r1HaltPC faultPC R₁.finishP ++
  flatAdvHaltCode (2 * bankSz w) 2 r1HaltPC fcBit2 fcR2SavePh ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uR2CDPC r2PrimCallPC extractCtxPC faultPC R₂.chDoneP ++
  flatExtractCtx768Code w slotWords extractCtxPC ++
  [ .jump nextPC ] ++
  zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768)
    abortStage1PC ++
  [ .const fcPaused 2,
    .jump nextPC ] ++
  flatR1GameQCode w slotWords 1 r1QRouterPC r1PrimCallPC r1FuelZeroPC fcFuel1P ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uR2PrePC r2PrimCallPC preAbortChkPC faultPC R₂.handlePreP ++
  [ .branch (.eq regALen regZero) abortStage1PC ] ++
  flatPreExitCode w slotWords preExitPC extractCtxPC r1GameRetPC ++
  flatR1GameRetCode w slotWords r1GameRetPC r1InitDispPC r1HandleDispPC r1FinDispPC faultPC ++
  [ .const fcHybOwner 0,
    .jump primCallPC,
    .const fcHybOwner 1,
    .const (regHubCaller hrChain) callerBase ] ++
  flatHybCallCode isCoin w afterDPC (primCallPC + 1) hybRetPC ++
  [ .branch (.eq fcHybOwner regZero) r1DispIdxPC ] ++
  idxTableCode fcR2SavePh regTmp1 0 [r2InitDispPC, r2PreDispPC, r2CDDispPC] faultPC ++
  idxTableCode fcR1SavePh regTmp1 0 [r1InitDispPC, r1HandleDispPC, r1FinDispPC] faultPC

@[simp] theorem flatCliProlCode_length {r_A : ℕ}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ) :
    (flatCliProlCode w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
      p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC).length =
      flatCliProlLen saveTopSlot28 p_A R₁ R₂ := by
  unfold flatCliProlCode flatCliProlLen
  simp only [List.length_append, List.length_cons, List.length_nil,
    flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length,
    compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatAdvQRetCode_length,
    flatAdvHaltCode_length, flatExtractCtx768Code_length, zeroWordsCode_length,
    flatR1GameQCode_length, flatPreExitCode_length, flatR1GameRetCode_length,
    flatHybCallCode_length, idxTableCode_length]
  omega

theorem flatCliProlRetTargets_bounds {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC t : ℕ)
    (ht : t ∈ flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂ basePC) :
    basePC ≤ t ∧ t ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ := by
  simp only [flatCliProlRetTargets, List.mem_singleton] at ht
  subst ht; unfold flatCliProlLen; omega

set_option maxHeartbeats 1200000 in
theorem flatCliProlCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hNext : tgtOK nextPC) (hFault : tgtOK faultPC)
    (hAfter : tgtOK (afterDPC + 45))
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatCliProlCode w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
        p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC) := by
  have hIn' : ∀ t, basePC ≤ t →
      t ≤ basePC + (if saveTopSlot28 then 17 else 0) + relocCallUnit2ALen R₂.initP +
        relocCallUnit2ALen R₁.initP + advUnitLenF p_A + relocCallUnit2ALen R₁.handleP +
        relocCallUnit2ALen R₁.finishP + relocCallUnit2ALen R₂.chDoneP +
        relocCallUnit2ALen R₂.handlePreP + 479 → tgtOK t := fun t h1 h2 =>
    hIn t h1 (by unfold flatCliProlLen; simp only [Nat.add_assoc] at h2 ⊢; exact h2)
  have hAdvB : ∀ b : ℕ, b ≤ advDispBasePC b p_A ∧ advDispBasePC b p_A ≤ b + advUnitLenF p_A := fun b => by
    have h1 := compileAdvUnit_length_eq_advUnitLenF p_A b 0 0 0
    unfold compileAdvUnit at h1
    simp only [List.length_append,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileAdvBodyAux_length,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStubsAux_length,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStubs_length] at h1
    unfold advDispBasePC; omega
  have hDispB : ∀ {r₀ : ℕ} (uPC : ℕ) (p₀ : RAMProgram r₀),
      basePC ≤ uPC → uPC + relocCallUnit2ALen p₀ ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ →
      tgtOK (relocCallDispPC2 uPC p₀) := fun uPC p₀ h1 h2 =>
    hIn _ (by unfold relocCallDispPC2; omega)
      (by unfold relocCallDispPC2; dsimp only [relocCallUnit2ALen] at h2; omega)
  have pHC : isProtectedCapReg (regHubCaller (r_A := flatRShift + r_A) hrChain) = false := by
    simp [regHubCaller, not_isProtectedCapReg_fR]
  have pT1 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have mkU1 : ∀ uPC rPC ePC (p₀ : RAMProgram R₁.r),
      basePC ≤ uPC → uPC + relocCallUnit2ALen p₀ ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ →
      basePC ≤ rPC → rPC ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ →
      basePC ≤ ePC → ePC ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ →
      ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
        (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w) uPC rPC ePC faultPC p₀) :=
    fun uPC rPC ePC p₀ h1 h2 h3 h4 h5 h6 =>
      relocCallUnit2A_progAllowed_bounded (embFlatR1 hr₁) fcBank1 (fun i => not_isProtectedCapReg_embFlatR1 hr₁ i)
        (bankSz w) (bankSz w) uPC rPC ePC faultPC p₀ (hIn _ h3 h4) (hIn _ h5 h6) hFault
        (fun t ht1 ht2 => hIn t (by omega) (by omega))
  have mkU2 : ∀ uPC rPC ePC (p₀ : RAMProgram R₂.r),
      basePC ≤ uPC → uPC + relocCallUnit2ALen p₀ ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ →
      basePC ≤ rPC → rPC ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ →
      basePC ≤ ePC → ePC ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ →
      ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
        (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀) :=
    fun uPC rPC ePC p₀ h1 h2 h3 h4 h5 h6 =>
      relocCallUnit2A_progAllowed_bounded (embFlatR2 hr₂) fcBank2 (fun i => not_isProtectedCapReg_embFlatR2 hr₂ i)
        (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀ (hIn _ h3 h4) (hIn _ h5 h6) hFault
        (fun t ht1 ht2 => hIn t (by omega) (by omega))
  unfold flatCliProlCode; dsimp only; unfold flatCliProlLen at hDispB mkU1 mkU2
  repeat apply progAllowed_append
  · exact flatProlPreCode_progAllowed _ _ _ _ _ fun t h1 h2 =>
      hIn' t h1 (by cases saveTopSlot28 <;> simp at h2 ⊢ <;> omega)
  · simp [ProgAllowed, InstrAllowed, fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused,
      fcR1SavePh, fcR2SavePh, not_isProtectedCapReg_flatCtrl]
  · exact flatLoadEmptyCode_progAllowed _
  · exact mkU2 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact flatLoadEmptyCode_progAllowed _
  · exact mkU1 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact flatLoadEmptyCode_progAllowed _
  · exact compileAdvUnit_progAllowed_bounded _ _ _ _ _ _ _ _ _ _ _ _
      (fun k => by simp [fAAdv, fAShift, not_isProtectedCapReg_fA]) rfl rfl rfl rfl rfl
      (hIn' _ (by omega) (by omega)) (hIn' _ (by omega) (by omega)) hFault
      (fun t h1 h2 => hIn' t (by omega) (by rw [compileAdvUnit_length_eq_advUnitLenF] at h2; omega))
  · exact flatAdvQBridgeCode_progAllowed _ _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (hIn' _ (by omega) (by omega))
      (fun t h1 h2 => hIn' t (by omega) (by omega))
  · exact mkU1 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact flatAdvQRetCode_progAllowed _ _ _ _
      (hIn' _ (by unfold advDispBasePC; omega) (le_trans (hAdvB _).2 (by omega)))
      (fun t h1 h2 => hIn' t (by omega) (by omega))
  · exact flatAdvHaltCode_progAllowed _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (fun t h1 h2 => hIn' t (by omega) (by omega))
  · exact mkU1 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact flatAdvHaltCode_progAllowed _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (fun t h1 h2 => hIn' t (by omega) (by omega))
  · exact mkU2 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact flatExtractCtx768Code_progAllowed _ _ _ (fun t h1 h2 => hIn' t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hNext]
  · exact zeroWordsCode_progAllowed _ _ _ _ _ _ _ rfl rfl (hIn' _ (by omega) (by omega)) (hIn' _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, fcPaused, not_isProtectedCapReg_flatCtrl, hNext]
  · exact flatR1GameQCode_progAllowed _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (hIn' _ (by omega) (by omega)) (hIn' _ (by omega) (by omega))
      (fun t h1 h2 => hIn' t (by omega) (by omega))
  · exact mkU2 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp [ProgAllowed, InstrAllowed]; exact hIn' _ (by omega) (by omega)
  · exact flatPreExitCode_progAllowed _ _ _ _ _ (hIn' _ (by omega) (by omega))
      (hIn' _ (by omega) (by omega)) (fun t h1 h2 => hIn' t (by omega) (by omega))
  · exact flatR1GameRetCode_progAllowed _ _ _ _ _ _ _
      (hDispB _ _ (by omega) (by omega)) (hDispB _ _ (by omega) (by omega))
      (hDispB _ _ (by omega) (by omega)) hFault (fun t h1 h2 => hIn' t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, fcHybOwner, not_isProtectedCapReg_flatCtrl, pHC]
    exact hIn' _ (by omega) (by omega)
  · exact flatHybCallCode_progAllowed _ _ _ _ _ hAfter (hIn' _ (by omega) (by omega))
      (fun t h1 h2 => hIn' t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed]; exact hIn' _ (by omega) (by omega)
  · exact idxTableCode_progAllowed _ _ (by simp [pT1]) hFault 0 _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact hDispB _ _ (by omega) (by omega)
  · exact idxTableCode_progAllowed _ _ (by simp [pT1]) hFault 0 _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact hDispB _ _ (by omega) (by omega)

set_option maxHeartbeats 1600000 in
/-- Tight `< immCapC` description-bit bound for `flatCliProlCode`:
`512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ +
 relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP + relocPhaseBitsTight R₂.chDoneP + 250000`. -/
theorem flatCliProlCode_instrBits_le {r_A w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ}
    (G_geom : BankGeom w slotWords) (saveTopSlot28 isCoin : Bool)
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hNwSmall : 1 + wordsFor w inBitLen < immCapC)
    (hFASmall : qFuelA < immCapC) (hF1Small : qFuel₁ < immCapC) (hF2Small : qFuel₂ < immCapC)
    (hCBSmall : callerBase < immCapC)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hEnd : basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ + 10 < immCapC)
    (hNext : nextPC < immCapC) (hAfter : afterDPC + 460 < immCapC) (hFault : faultPC < immCapC) :
    ((flatCliProlCode w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
        p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP +
        relocPhaseBitsTight R₂.chDoneP + 250000 := by
  have hB2 : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (k := 2) (by decide)
  have hB1 : bankSz w < immCapC := by omega
  have hCtxEndLt : ctxSlotAddr w slotWords + wordsFor w 768 < immCapC := by
    have h15 : 15 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
    have hSf := G_geom.hSlot_fit; unfold ctxSlotAddr slotBase; omega
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have c2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have hSm : ∀ {q : RAMProgram (linkRegs rChain (flatRShift + r_A))} {n : ℕ},
      ProgSmallC q → q.length ≤ n → (q.map ramInstrBits).sum ≤ 500 * n := fun hq hn =>
    le_trans (ramInstrBits_sum_le_of_progSmallC hq) (Nat.mul_le_mul_left 500 hn)
  have hDispLt : ∀ {r₀ : ℕ} (uPC : ℕ) (p₀ : RAMProgram r₀),
      uPC + relocCallUnit2ALen p₀ < immCapC → relocCallDispPC2 uPC p₀ < immCapC := fun uPC p₀ hu => by
    unfold relocCallDispPC2; dsimp only [relocCallUnit2ALen] at hu; omega
  have hAdvDispLt : ∀ b : ℕ, b + advUnitLenF p_A < immCapC → advDispBasePC b p_A < immCapC := fun b hb => by
    have h1 := compileAdvUnit_length_eq_advUnitLenF p_A b 0 0 0
    unfold compileAdvUnit at h1
    simp only [List.length_append,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileAdvBodyAux_length,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStubsAux_length,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStubs_length] at h1
    unfold advDispBasePC; omega
  have mkB1 : ∀ uPC rPC ePC (p₀ : RAMProgram R₁.r),
      uPC + relocCallUnit2ALen p₀ < immCapC → rPC < immCapC → ePC < immCapC →
      ((relocCallUnit2A (embFlatR1 (r_A := r_A) hr₁) fcBank1 (bankSz w) (bankSz w) uPC rPC ePC faultPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p₀ := fun uPC rPC ePC p₀ h1 h2 h3 =>
    relocCallUnit2A_instrSum_le_sites_immCapC (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uPC rPC ePC faultPC p₀ (fun i => regSmall_embFlatR1 hr₁ i) (regSmall_flatCtrl 5 (by decide)) hB1 hB1 h1 h2 h3 hFault
  have mkB2 : ∀ uPC rPC ePC (p₀ : RAMProgram R₂.r),
      uPC + relocCallUnit2ALen p₀ < immCapC → rPC < immCapC → ePC < immCapC →
      ((relocCallUnit2A (embFlatR2 (r_A := r_A) hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p₀ := fun uPC rPC ePC p₀ h1 h2 h3 =>
    relocCallUnit2A_instrSum_le_sites_immCapC (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uPC rPC ePC faultPC p₀ (fun i => regSmall_embFlatR2 hr₂ i) (regSmall_flatCtrl 6 (by decide)) hB2 hB1 h1 h2 h3 hFault
  unfold flatCliProlLen at hEnd
  unfold flatCliProlCode; dsimp only; simp only [List.map_append, List.sum_append]
  refine le_trans (?_ : _ ≤
    500 * 17 + 500 * 8 + 500 * 2 + relocPhaseBitsTight R₂.initP + 500 * 2 +
    relocPhaseBitsTight R₁.initP + 500 * 2 + (512 * (p_A.map ramInstrBits).sum + 456) +
    500 * 56 + relocPhaseBitsTight R₁.handleP + 500 * 52 + 500 * 12 +
    relocPhaseBitsTight R₁.finishP + 500 * 12 + relocPhaseBitsTight R₂.chDoneP +
    500 * 26 + 500 * 1 + 500 * 6 + 500 * 2 + 500 * 87 + relocPhaseBitsTight R₂.handlePreP +
    500 * 1 + 500 * 64 + 500 * 59 + 500 * 4 + 500 * 68 + 500 * 1 + 500 * 7 + 500 * 7)
    (by unfold relocTransducer1BitsTight; omega)
  repeat apply Nat.add_le_add
  · exact hSm (flatProlPreCode_progSmallC G_geom saveTopSlot28 hNwSmall (by omega))
      (by rw [flatProlPreCode_length]; cases saveTopSlot28 <;> decide)
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcBank1, fcBank2, fcFuel1A,
      fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, hB1, hB2, hFASmall, hF1Small, hF2Small, c0]) le_rfl
  · exact hSm (flatLoadEmptyCode_progSmallC hB2) (by rw [flatLoadEmptyCode_length])
  · exact mkB2 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (flatLoadEmptyCode_progSmallC hB1) (by rw [flatLoadEmptyCode_length])
  · exact mkB1 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (flatLoadEmptyCode_progSmallC c0) (by rw [flatLoadEmptyCode_length])
  · exact compileAdvUnit_instrSum_le_shifted flatRShift_off_lt _ _ _ _ p_A
      (by change _ + (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB _ _ _ _ p_A).length < 2 ^ 198
          rw [compileAdvUnit_length_eq_advUnitLenF]; unfold immCapC at hEnd; omega)
      (by unfold immCapC at hEnd; omega) (by unfold immCapC at hEnd; omega) (by unfold immCapC at hFault; omega)
  · exact hSm (flatAdvQBridgeCode_progSmallC G_geom fcFuel1A fcR1SavePh (regSmall_flatCtrl 7 (by decide))
      (regSmall_flatCtrl 16 (by decide)) hB1 c1 (by omega) (by omega)) (by rw [flatAdvQBridgeCode_length])
  · exact mkB1 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (flatAdvQRetCode_progSmallC G_geom (hAdvDispLt _ (by omega)) (by omega)) (by rw [flatAdvQRetCode_length])
  · exact hSm (flatAdvHaltCode_progSmallC fcBit1 fcR1SavePh (regSmall_flatCtrl 4 (by decide))
      (regSmall_flatCtrl 16 (by decide)) hB1 c2 (by omega)) (by rw [flatAdvHaltCode_length])
  · exact mkB1 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (flatAdvHaltCode_progSmallC fcBit2 fcR2SavePh (regSmall_flatCtrl 3 (by decide))
      (regSmall_flatCtrl 20 (by decide)) hB2 c2 (by omega)) (by rw [flatAdvHaltCode_length])
  · exact mkB2 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (flatExtractCtx768Code_progSmallC G_geom (by omega)) (by rw [flatExtractCtx768Code_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, hNext]) le_rfl
  · exact hSm (zeroWordsCode_progSmallC _ _ _ _ _ _ _ (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) hCtxEndLt (by omega)) (by rw [zeroWordsCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcPaused, c2, hNext]) le_rfl
  · exact hSm (flatR1GameQCode_progSmallC G_geom fcFuel1P (regSmall_flatCtrl 8 (by decide))
      c1 (by omega) (by omega) (by omega)) (by rw [flatR1GameQCode_length])
  · exact mkB2 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys]; omega) le_rfl
  · exact hSm (flatPreExitCode_progSmallC G_geom (by omega) (by omega) (by omega)) (by rw [flatPreExitCode_length])
  · exact hSm (flatR1GameRetCode_progSmallC G_geom (hDispLt _ _ (by omega)) (hDispLt _ _ (by omega))
      (hDispLt _ _ (by omega)) hFault (by omega)) (by rw [flatR1GameRetCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcHybOwner, regHubCaller,
      regSmall_fR_chain, c0, c1, hCBSmall]; omega) le_rfl
  · exact hSm (flatHybCallCode_progSmallC G_geom isCoin (by omega) (by omega) (by omega)) (by rw [flatHybCallCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcHybOwner, regSmall_sys]; omega) le_rfl
  · exact hSm (idxTableCode_progSmallC (regKey := fcR2SavePh) (regTmp := regTmp1) (startIdx := 0) (tgts := _) (faultPC := faultPC)
      (regSmall_flatCtrl 20 (by decide)) (regSmall_sys _)
      (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hFault fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> exact hDispLt _ _ (by omega)) (by rw [idxTableCode_length]; rfl)
  · exact hSm (idxTableCode_progSmallC (regKey := fcR1SavePh) (regTmp := regTmp1) (startIdx := 0) (tgts := _) (faultPC := faultPC)
      (regSmall_flatCtrl 16 (by decide)) (regSmall_sys _)
      (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hFault fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> exact hDispLt _ _ (by omega)) (by rw [idxTableCode_length]; rfl)

end CliStage1Code

/-! ## §2. Stage-1 Abstract Computations (`flatCliStage1R1Run`, `flatCliStage1Raw`, `flatCliStage1Comp`) -/

section CliStage1Comp

/-- Run a single `R₁` phase `p₁` inside Stage 1 over `MPrimGA ℓ Pt + SessGA ℓ`:
- `MPrimGA` queries (`.inl pq`) pass directly through to `MPrimGA ℓ Pt + SessGA ℓ`;
- `G₁` queries (`.inr g1q`) are routed to `R₂.handlePreP` (with Catch-C `[]` abort → `onAbort`,
  `true :: chBits` pause → `onPause`, `false :: respBits` → resume `p₁`, and `qFuel₁ = 0` →
  `onFuelZero`);
- normal phase `.halt out c'` calls `onHalt out c' qFuel₁ snap₂`. -/
@[expose] def flatCliStage1R1Run {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ : ℕ} {β : Type}
    (w : ℕ) (p₁ : RAMProgram r₁) (T₁ : ℕ)
    (R₂ : TwoStageRAMTransducer)
    (fPre : G₁.Domain → ℕ) (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg r₁ → ℕ →
      Fin r₁ → Fin r₁ → Fin r₁ → Fin r₁ → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onFuelZero : RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onAbort : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onHalt : List Bool → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β) :
    ℕ → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β
  | 0, _, _, _ => onAbort
  | fuelR1 + 1, c_R1, qFuel₁, snap₂ =>
      match p₁[c_R1.pc]? with
      | some (.query ptr1 len1 outR1 outLen1) =>
          let qLen := c_R1.data.regs len1
          if c_R1.time + 1 + wordsFor w qLen ≤ T₁ then
            if Fits w (c_R1.data.regs ptr1 + wordsFor w qLen) then
              match BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
                  (unpackWords w c_R1.data.mem (c_R1.data.regs ptr1) qLen) with
              | some (.inl pq, _) => do
                  let ans ← (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ))
                    (.inr (.inl pq)) :
                    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) ((MPrimGA ℓ Pt).Range pq))
                  let bits := BitCodec.encode (⟨.inl pq, ans⟩ :
                    Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                  let ws := packBits w bits
                  let c_R1' : RAMCfg r₁ :=
                    { pc := c_R1.pc + 1
                      data := ⟨Function.update c_R1.data.regs outLen1 bits.length,
                               writeWords c_R1.data.mem (c_R1.data.regs outR1) ws⟩
                      time := c_R1.time + 1 + wordsFor w qLen + ws.length
                      queries := c_R1.queries + 1
                      touched := c_R1.touched ∪
                        Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w qLen) ∪
                        Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length) }
                  if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + ws.length) then
                    if c_R1'.time ≤ T₁ then
                      flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFuelZero onAbort onHalt
                        fuelR1 c_R1' qFuel₁ snap₂
                    else onAbort
                  else onAbort
              | some (.inr g1q, _) =>
                  match qFuel₁ with
                  | 0 => onFuelZero snap₂
                  | qFuel₁' + 1 => do
                      let (outBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w
                        RAMMacros.none R₂.handlePreP (fPre g1q) snap₂ (BitCodec.encode g1q)
                      match outBits with
                      | [] => onAbort
                      | true :: chBits =>
                          let k1 := (advQuerySitesAux 0 p₁).findIdx (fun s => s.1 == c_R1.pc)
                          onPause g1q chBits snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
                      | false :: respBits =>
                          let ans₁ := decR1 g1q respBits
                          let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
                            Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                          let ws := packBits w bits
                          let c_R1' : RAMCfg r₁ :=
                            { pc := c_R1.pc + 1
                              data := ⟨Function.update c_R1.data.regs outLen1 bits.length,
                                       writeWords c_R1.data.mem (c_R1.data.regs outR1) ws⟩
                              time := c_R1.time + 1 + wordsFor w qLen + ws.length
                              queries := c_R1.queries + 1
                              touched := c_R1.touched ∪
                                Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w qLen) ∪
                                Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length) }
                          if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + ws.length) then
                            if c_R1'.time ≤ T₁ then
                              flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFuelZero onAbort
                                onHalt fuelR1 c_R1' qFuel₁' snap₂'
                            else onAbort
                          else onAbort
              | none => onAbort
            else onAbort
          else onAbort
      | _ => do
          let st ← ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₁ p₁ c_R1
          match st with
          | .next c_R1' =>
              flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFuelZero onAbort onHalt
                fuelR1 c_R1' qFuel₁ snap₂
          | .halt out c_R1' => onHalt out c_R1' qFuel₁ snap₂
          | .fault => onAbort

/-- Stage-1 tail helper: runs `R₁.finishP` on `[b₁]` inside Stage 1, followed by `R₂.chDoneP` on
`[b₂]`. -/
@[expose] def flatCliStage1FinRun {ιG0 ιG1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (w : ℕ) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (fPre : G₁.Domain → ℕ) (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (dfltCtx : PrefixCtx) (b₁ : Bool) (snap₁ : RAMSnapshot R₁.r)
    (qFuel₁ : ℕ) (snap₂ : RAMSnapshot R₂.r) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
  match ramLoad w snap₁ [b₁] with
  | none => pure (zeroPrefixCtx, .aborted)
  | some c_R1 =>
      flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.finishP R₁.tFin R₂ fPre decR1
        (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx chBits,
            .pausedFin g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 b₁))
        (fun snap₂' => do
          let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.chDoneP R₂.tCD snap₂' [false]
          pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
        (pure (zeroPrefixCtx, .aborted))
        (fun outFin _ _ snap₂' => do
          let b₂ := decodeOrDefault false outFin
          let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.chDoneP R₂.tCD snap₂' [b₂]
          pure (decodeOrDefault dfltCtx chBits, .done b₂ snap₂''))
        R₁.tFin c_R1 qFuel₁ snap₂

/-- Stage-1 adversary loop (`p_A` querying `G₀`, answered by `R₁.handleP` running over `R₂.handlePreP`). -/
@[expose] def flatCliStage1AdvLoop {ιG0 ιG1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (w T_A : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (fStep1 : G₀.Domain → ℕ)
    (decR0 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q)
    (R₂ : TwoStageRAMTransducer) (fPre2 : G₁.Domain → ℕ)
    (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (dfltCtx : PrefixCtx) :
    ℕ → RAMCfg r_A → ℕ → RAMSnapshot R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
  | 0, _, _, snap₁, qFuel₁, snap₂ =>
      flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
  | fuelA + 1, c_A, qFuelA, snap₁, qFuel₁, snap₂ =>
      match p_A[c_A.pc]? with
      | some (.query ptr0 len0 outR0 outLen0) =>
          let qLen := c_A.data.regs len0
          if c_A.time + 1 + wordsFor w qLen ≤ T_A then
            if Fits w (c_A.data.regs ptr0 + wordsFor w qLen) then
              match BitCodec.decode (α := G₀.Domain)
                  (unpackWords w c_A.data.mem (c_A.data.regs ptr0) qLen) with
              | some (g0q, _) =>
                  match qFuelA with
                  | 0 => flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
                  | qFuelA' + 1 =>
                      let tStep₁ := fStep1 g0q
                      match ramLoad w snap₁ (BitCodec.encode g0q) with
                      | none => pure (zeroPrefixCtx, .aborted)
                      | some c_R1_0 =>
                          let k0 := (advQuerySitesAux 0 p_A).findIdx (fun s => s.1 == c_A.pc)
                          flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.handleP tStep₁
                            R₂ fPre2 decR1
                            (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
                              pure (decodeOrDefault dfltCtx chBits,
                                .pausedHandle g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1
                                  g0q c_A fuelA qFuelA' ptr0 len0 outR0 outLen0 k0))
                            (fun snap₂' => do
                              let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ)
                                w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
                              pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
                            (pure (zeroPrefixCtx, .aborted))
                            (fun outR1 c_R1' qFuel₁' snap₂' =>
                              let ans₀ := decR0 g0q outR1
                              let bits := BitCodec.encode (⟨g0q, ans₀⟩ : Σ q', G₀.Range q')
                              let ws := packBits w bits
                              let c_A' : RAMCfg r_A :=
                                { pc := c_A.pc + 1
                                  data := ⟨Function.update c_A.data.regs outLen0 bits.length,
                                           writeWords c_A.data.mem (c_A.data.regs outR0) ws⟩
                                  time := c_A.time + 1 + wordsFor w qLen + ws.length
                                  queries := c_A.queries + 1
                                  touched := c_A.touched ∪
                                    Finset.Ico (c_A.data.regs ptr0) (c_A.data.regs ptr0 + wordsFor w qLen) ∪
                                    Finset.Ico (c_A.data.regs outR0) (c_A.data.regs outR0 + ws.length) }
                              if Fits w bits.length ∧ Fits w (c_A.data.regs outR0 + ws.length) then
                                if c_A'.time ≤ T_A then
                                  flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1
                                    dfltCtx fuelA c_A' qFuelA' ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂'
                                else
                                  flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false
                                    ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂'
                              else
                                flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false
                                  ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂')
                            tStep₁ c_R1_0 qFuel₁ snap₂
              | none => flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
            else flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
          else flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
      | _ => do
          let st ← ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A
          match st with
          | .next c_A' =>
              flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1 dfltCtx
                fuelA c_A' qFuelA snap₁ qFuel₁ snap₂
          | .halt out _ =>
              let b₁ := decodeOrDefault false out
              flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx b₁ snap₁ qFuel₁ snap₂
          | .fault =>
              flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂

/-- Raw Stage-1 computation over `MPrimGA ℓ Pt + SessGA ℓ` for CLI 2-stage `A → R₁ → R₂`. -/
@[expose] def flatCliStage1Raw {ιG0 ιG1 ιT1 ιT2 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (w T_A qFuelA qFuel₁ : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) := do
  let (_, snap₂_0) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
    R₂.initP R₂.tInit (RAMSnapshot.empty R₂.r) []
  match ramLoad w (RAMSnapshot.empty R₁.r) [] with
  | none => pure (zeroPrefixCtx, .aborted)
  | some c_R1_0 =>
      flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.initP R₁.tInit R₂
        (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
        (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx chBits,
            .pausedInit g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1))
        (fun snap₂' => do
          let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.chDoneP R₂.tCD snap₂' [false]
          pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
        (pure (zeroPrefixCtx, .aborted))
        (fun _ c_R1' qFuel₁' snap₂' =>
          match ramLoad w (RAMSnapshot.empty r_A) [] with
          | none =>
              flatCliStage1FinRun w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
                dfltCtx false ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂'
          | some c_A0 =>
              flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
                ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
                T_A c_A0 qFuelA ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂')
        R₁.tInit c_R1_0 qFuel₁ snap₂_0

/-- Lifted Stage-1 computation over `spec_out` (`TopPrologue.comp`). -/
@[expose] def flatCliStage1Comp {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    {spec_out : OracleSpec ιOut}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (w T_A qFuelA qFuel₁ : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    OracleComp (unifSpec + spec_out) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
  flatLiftStage1ToOut liftMP (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)
    (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx)

theorem flatCliDispR1_ge_init (R₁ : OracleRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R₁.initP).length ≤ flatCliDispR1 R₁ := le_max_left _ _
theorem flatCliDispR1_ge_handle (R₁ : OracleRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R₁.handleP).length ≤ flatCliDispR1 R₁ :=
  le_trans (le_max_left _ _) (le_max_right _ _)
theorem flatCliDispR1_ge_fin (R₁ : OracleRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R₁.finishP).length ≤ flatCliDispR1 R₁ :=
  le_trans (le_max_right _ _) (le_max_right _ _)

theorem decode_flatR1QBufOK {ιG1 : Type} {G₁ : OracleSpec ιG1} [BitCodec G₁.Domain]
    {Pt : Type} [BitCodec Pt] {ℓ n_1 K₁ rawLen : ℕ}
    {kindOf1 : G₁.Domain → Fin K₁} {g1KindOK : Fin K₁ → Prop}
    {bs rem : List Bool} {q : (MPrimGA ℓ Pt + G₁).Domain}
    (hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawG1 : LawfulBitCodec G₁.Domain)
    (hOK : flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain) bs = some (q, rem)) :
    match q with
    | .inl pq =>
        bs = BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)
    | .inr g1q =>
        g1KindOK (kindOf1 g1q) ∧
        (BitCodec.encode g1q).length ≤ n_1 ∧
        rawLen = (BitCodec.encode g1q).length + 1 ∧
        bs = BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain) := by
  rcases hOK with ⟨pq, rfl⟩ | ⟨g1q, hK, hLen, hRaw, rfl⟩
  · have hD : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)) = some (.inl pq, []) := by
      change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
        (fun p => ((Sum.inl p.1 : (MPrimGA ℓ Pt + G₁).Domain), p.2)) =
        some ((Sum.inl pq : (MPrimGA ℓ Pt + G₁).Domain), [])
      rw [show BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq) = some (pq, []) by
        simpa using hLawMPrim pq []]
      rfl
    rw [hD] at hDec
    injection hDec with hP
    have hq := (Prod.mk.inj hP).1; subst hq; rfl
  · have hD : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain)) = some (.inr g1q, []) := by
      change (BitCodec.decode (α := G₁.Domain) (BitCodec.encode g1q)).map
        (fun p => ((Sum.inr p.1 : (MPrimGA ℓ Pt + G₁).Domain), p.2)) =
        some ((Sum.inr g1q : (MPrimGA ℓ Pt + G₁).Domain), [])
      rw [show BitCodec.decode (α := G₁.Domain) (BitCodec.encode g1q) = some (g1q, []) by
        simpa using hLawG1 g1q []]
      rfl
    rw [hD] at hDec
    injection hDec with hP
    have hq := (Prod.mk.inj hP).1; subst hq
    exact ⟨hK, hLen, hRaw, rfl⟩

end CliStage1Comp

/-! ## §3. Stage-1 `R₂` & `R₁` Phase Execution Engines (`flatCliR2Phase1_exec`, `flatCliR1Phase1_exec`) -/

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
