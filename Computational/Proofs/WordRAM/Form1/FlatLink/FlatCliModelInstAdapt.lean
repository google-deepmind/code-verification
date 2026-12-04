/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats -- proof-setup: allow-public-import KiInnerSub, KiPrimEnv, BankGeom, cliHop1Transducer, cliHop1PhaseResidual_of_ramWidthOK appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiInst -- proof-setup: allow-public-import KiExitHyp appears in abortExit_couples
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind

/-!
# Flat-Link Stage-1 CLI Hop-1 Adapter Coroutine (`FlatCliModelInstAdapt`)

Untrusted, proofs only (`Computational/Proofs/`). Constructs the resumable Stage-1 `KiInnerSub`
coroutine (`depth = 0 → 1`) wrapping a bank-0 CLI adversary `A` (`BhCliGA S ℓ`) with the concrete
Hop-1 CLI adapter transducer `R_adapt := cliHop1Transducer ...` (`BhCliGA S ℓ → BhGA S ℓ`):

1. **Shared Guard Gadgets (`§1`):**
   * `bhKindGuardCode` (10 instructions): classifies `bhQueryKind gq ∈ {0, 1}` via
     `mem regOutPtr &&& 4095 = 860`, checks & decrements `sFuel2 j` (`c0`) / `sMode j` (`c1`), and
     jumps to `abortPC` on exhaustion. Reused verbatim by `FlatCliModelInstKind`.
   * `abortExitCode` (3 instructions): zeroes `(regAPtr, regALen)` and jumps to `hDonePC`
     (`decodeOrDefault false [] = false`). Reused verbatim by `FlatCliModelInstKind`.
   * `postLenGuardCode` (3 instructions): aborts on `outBits.length > nAns_in`, guaranteeing
     `ShortAnsAt` for child `execResume` without any fallback gadget.
   * `bhQueryKind_mask_iff_cli`: lifts `ModelAdvKLink.bhQueryKind_mask_iff` to `BhCliGA S ℓ`.
2. **Generic 2-Kind Abort-Capable 1-Stage Coroutine (`§2`, `kiInner_step1_adapt`):**
   * Polymorphic over `PE : KiPrimEnv`, `j : Fin 8`, and any 1-stage transducer `R` (`R.r ≤ 256`,
     `Q_init = Q_fin = ⟨0,0,0,0⟩`, `Q_step = ⟨0,1,0,0⟩`), reusing `FlatKeyIndCore.kiStagePhase_exec`
     and `FlatKeyIndCore.kiStagePhase_resume` verbatim for full cross-program `execResume`.
   * Tight description bound `sub.instrBitsBound + relocTransducer1BitsTight R + 130000` and
     split-aware time bound `min(qTot * 2 * R.tStep, cnt0 * 2 * k0 + cnt1 * 2 * k1)`.
3. **Concrete CLI Hop-1 Instantiation (`§3`, `kiInner_cliHop1_adapt`):**
   * Instantiates `kiInner_step1_adapt` at `j = 0` with `H := cliHop1PhaseResidual_of_ramWidthOK ...`,
     yielding `instrBitsBound ≤ 512 * D_A + 354500000`, `timeBudget ≤ cliTimeAdapted ...`,
     `numCallers = 3`, `0` `MPrimGA` queries, and `deqOnAnsPred (bhGoodAns w S ℓ)` equivalence to
     `cliDslBA_hop1 S ℓ b qStart A`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinBudget LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK
  RAMWordWindow ShortAnsAt TransducerWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase linkOverhead natFieldBits packBits ramCanonQueriesWhere
  ramInstrBits ramInstrPreCost ramKindIO ramLinkFactor ramLoad ramProgramBits ramQueryIOK
  ramRunHaltsAt ramRunPhase ramStep ramStepWithin ramTime ramTime0 ramTimeK restrictAnsAt specAnsAt
  stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliGameAnsBudget cliModelPrimsA cliTimeAdapted cliWireMin mprimAnsBudget sessionAnsSlack
  sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG adapterWire)
open _root_.ReductionDsl (CostedReduction Env GameCodec Iface atomicPureOps atomicSig)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInOpt PhaseOKG
  answersInOpt_liftImpl compileRedB phaseOKG_coup phaseOKG_of_genOKC
  transducer_eval_eq_opt_of_kernel)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  simulateQ_liftImpl wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (lawful_x25519Pt)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
  (cliGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliHop1PhaseResidual_of_ramWidthOK
  cliHop1_handle_halts_canon_flat cliHop1_resp_bits_le_cliBudget encode_bhCli_sigma_eq)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidual
  CliHop1PhaseResidualOK CliHop1PhaseResidualOKOf CliHop1PhaseWitness CliHop1QueryCodecSpec
  Hop1StepRelCanon adapterBridgeCompatJR adapterCompileIfaceR adapterSampCodeR adapterWireIsoR
  cliAdapterHop1PureSat cliAdapterHop1PureSat_queriesIn_active cliAdapterHop1PureSat_static_bounds
  cliHop1Transducer e2eBhAdapterCodecSat hop1ActiveTag hop1EMF hop1EMF_extOKOn hop1KFuel0 hop1KFuel1
  hop1OnlyBhQBufOK hop1StepMax hop1_stepMax_and_time_bounds lawful_bhGADomain
  qStart_and_width_bounds simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhAnsBudgetTight_le_sessionGameAnsBound
  bhGoodAns eqOnAnsPred_simMPrimAdv_of_restrictHonest hop1HonestW
  isQueryBoundP_cliGameAdversaryReassoc_counts)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliAdapterHop1Prog cliDslBA_hop1)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight
  deqOnAnsPred eqOnAnsPred restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (concreteCompileComp_okAtOn_on
  gen_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp phaseOKG_mono_rel phaseOKG_support_of_answersIn
   phaseOK_support_of_answersIn)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhQueryKind_mask_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
  (advQH_sum_le_length cliHop1Transducer_relocBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiInnerSub
  KiPrimEnv KiSavedAbove StagePhasePausedCtx kiFold kiFold_bind kiFold_congr_support kiFold_pure
  kiInner_of_advAt kiSavedAbove_embStage_self kiSavedAbove_mono kiSavedAbove_sBank
  kiSavedAbove_sFuel1 kiSavedMemAbove_stageBank_self kiStagePhase_exec kiStagePhase_resume
  ki_capReg_not_mem_loadGQRegs ki_capReg_not_mem_stageInRegs ki_fR_not_mem_loadGQRegs
  ki_fR_not_mem_stageInRegs ki_ramExec_short_of_halts_canon ki_ramRunHaltsAt_mono
  ki_savedAbove_not_mem_loadGQRegs ki_savedAbove_not_mem_stageInRegs
  ki_savedBelow_not_mem_loadGQRegs ki_savedBelow_not_mem_stageInRegs ramPhaseToPair
  stagePhasePaused stagePhasePaused_bRem_le stagePhasePaused_ext stagePhasePaused_mono_localInv)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocCallUnit2_instrSum_le_sites_immCapC
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec ramExec_step
  ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits capReg
  capReg_ne_fR capReg_ne_sys exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false
  exec_branch_lt_true exec_const exec_jump exec_load fA fR fR_injective isProtectedCapReg linkRegs
  not_isProtectedCapReg_fR packBits_nil queryDispatchLen ramDataFits_empty ramDataFits_ramLoad
  regALen regAOut regAPtr regBank regOne regOutLen regOutPtr regRetIdx regSrcB regTmp1 regTmp2 regW regZero
  sysReg sysReg_ne sysReg_ne_fR unpackWords_getElem unpackWords_length wordsFor_le_self
  wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advQuerySitesAux
  compileAdvUnit compileAdvUnit_length_le eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left progAllowed_append)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx RegSmall)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC bankSz embStage
  extractBoolBitCode_progSmallC hrChain hubBuf1Addr hubBuf2Addr immCapC isSavedAbove_ne_low_fR
  isSavedAbove_ne_sys_work isSavedMemAbove_mono liftGameToPrim progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit sFuel1 sFuel2 sMode sSaveOut sSavePh
  sSaveQLen sSaveRet slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow StageInFits
  StageInMode stageInBits stageInCode stageInCode_exec stageInCode_progAllowed
  stageInCode_progSmallC stageInStepBound stageScratchSlot isSavedBelow_mono
  isSavedBelow_ne_high_fR isSavedBelow_ne_sys isSavedMemBelow_mono isSavedMemBelow_not_highSlot
  isSavedMemBelow_not_stageBank upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2 relocCallUnit2
  relocCallUnit2_length_eq_zero relocCallUnit2_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere PhaseQSpec
  SplitQWithin StagePhaseQBound allGameQueriesShortWhere_bind
  allGameQueriesShortWhere_evalRAMPhase_of_halts_canon loadBoolForStageCode
  loadBoolForStageCode_exec loadBoolForStageCode_length loadBoolForStageCode_progAllowed
  loadBoolForStageCode_progSmallC loadGQWordsAtStageBankCode loadGQWordsAtStageBankCode_exec
  loadGQWordsAtStageBankCode_length loadGQWordsAtStageBankCode_progAllowed
  loadGQWordsAtStageBankCode_progSmallC relocCallDispPC2_stage_bounds relocCallUnit2_stage_length
  sBank shortAnsAt_of_pair_encode_append stageGameQueryGlue stageInCodeLen stageInCode_length
  stagePhaseCost stagePhaseRouterCode stagePhaseRouterCode_length stagePhaseRouterCode_progAllowed
  stagePhaseRouterCode_progSmallC stageQBufOKWhere stageRawQBridgeAndRetCode
  stageRawQBridgeAndRetCode_length stageRawQBridgeAndRetCode_progAllowed
  stageRawQBridgeAndRetCode_progSmallC stageUnitLen2 stepFuel_le_tStep
  support_restrictAnsAt_evalRAMPhase_of_halts support_restrictAnsAt_ramExec_of_halts)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest supportHonest)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiInst (KiExitHyp KiStepGameHyp
  embStage_fR_val embStage_val ki_capReg_ne_sys ki_mkGInv_data ki_mkGInv_frame ki_mkGInv_set_fR
  ki_regHubCaller_val ki_savedAbove_ne_sBank ki_savedAbove_ne_sBit ki_savedAbove_ne_sFuel1
  ki_savedAbove_ne_sFuel2 ki_savedAbove_ne_sMode ki_savedAbove_ne_sys ki_savedBelow_ne_sBank
  ki_savedBelow_ne_sFuel1 ki_savedBelow_ne_sFuel2 ki_savedBelow_ne_sMode ki_stepGame_pc_cast
  sBank_val sBit_val sFuel1_val sFuel2_val sMode_val sSaveOut_val sSavePh_val sSaveQLen_val
  sSaveRet_val)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.WireTransport (eval_transport)

local macro "ki_val" : tactic =>
  `(tactic| (
    have _ : rChain = 2176 := rfl
    simp only [regZero, regOne, regW, regBank, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regSrcB,
      sFuel1_val, sFuel2_val, sMode_val, sBit_val, sBank_val, sSaveOut_val, sSaveRet_val,
      sSavePh_val, sSaveQLen_val, embStage_fR_val, embStage_val, ki_regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, Fin.val_mk]
    first | decide | omega))

/-! ## §1. Shared Guard Gadgets & `BhCliGA` Bit-Mask Classification -/

section SharedGuards

/-- 10-instruction `bhQueryKind` guard at stage `j`: reads `mem regOutPtr`, tests
`mem regOutPtr &&& 4095 = 860` (`bhQueryKind = 1`), checks & decrements `sFuel2 j` (kind 0) or
`sMode j` (kind 1), jumping to `abortPC` if the corresponding kind counter is `0`. -/
@[expose] def bhKindGuardCode {r_A : ℕ} (j : Fin 8) (basePC abortPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .load regTmp1 regOutPtr,
    .const regTmp2 4095,
    .bin .and regTmp1 regTmp1 regTmp2,
    .const regTmp2 860,
    .branch (.eq regTmp1 regTmp2) (basePC + 8),
    .branch (.eq (sFuel2 j) regZero) abortPC,
    .bin .sub (sFuel2 j) (sFuel2 j) regOne,
    .jump (basePC + 10),
    .branch (.eq (sMode j) regZero) abortPC,
    .bin .sub (sMode j) (sMode j) regOne ]

@[simp] theorem bhKindGuardCode_length {r_A : ℕ} (j : Fin 8) (basePC abortPC : ℕ) :
    (bhKindGuardCode (r_A := r_A) j basePC abortPC).length = 10 := rfl

theorem bhKindGuardCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (j : Fin 8)
    (basePC abortPC : ℕ)
    (hAb : tgtOK abortPC) (h8 : tgtOK (basePC + 8)) (h10 : tgtOK (basePC + 10)) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (bhKindGuardCode j basePC abortPC) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  have pF2 : isProtectedCapReg (sFuel2 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pMd : isProtectedCapReg (sMode (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  simp [bhKindGuardCode, ProgAllowed, InstrAllowed, p16, p17, pF2, pMd, hAb, h8, h10]

theorem bhKindGuardCode_progSmallC {r_A : ℕ} (j : Fin 8) (basePC abortPC : ℕ)
    (hEnd : basePC + 10 < immCapC) (hAb : abortPC < immCapC) :
    ProgSmallC (bhKindGuardCode (r_A := r_A) j basePC abortPC) := by
  have h4095 : (4095 : ℕ) < immCapC := by unfold immCapC; decide
  have h860 : (860 : ℕ) < immCapC := by unfold immCapC; decide
  have h8 : basePC + 8 < immCapC := by omega
  have hR16 : RegSmall (regTmp1 (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR17 : RegSmall (regTmp2 (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR14 : RegSmall (regOutPtr (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR0  : RegSmall (regZero (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR1  : RegSmall (regOne (r_R := rChain) (r_A := r_A)) = true := rfl
  have hRF2 : RegSmall (sFuel2 (r_A := r_A) j) = true := regSmall_fR_chain _
  have hRMd : RegSmall (sMode (r_A := r_A) j) = true := regSmall_fR_chain _
  simp [bhKindGuardCode, ProgSmallC, InstrSmallC, h4095, h860, h8, hEnd, hAb,
    hR16, hR17, hR14, hR0, hR1, hRF2, hRMd]

theorem kiSavedAbove_sFuel2 {r_A : ℕ} (j : Fin 8) :
    KiSavedAbove j.val (sFuel2 (r_A := r_A) j) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨by have := j.isLt; dsimp [sFuel2]; omega,
    by have := j.isLt; dsimp [sFuel2]; omega⟩, rfl⟩))), (capReg_ne_fR 1 _).symm⟩

theorem kiSavedAbove_sMode {r_A : ℕ} (j : Fin 8) :
    KiSavedAbove j.val (sMode (r_A := r_A) j) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨by have := j.isLt; dsimp [sMode]; omega,
    by have := j.isLt; dsimp [sMode]; omega⟩, rfl⟩))), (capReg_ne_fR 1 _).symm⟩

/-- Exact execution of `bhKindGuardCode`: returns a single post-state `c'` at either `abortPC`
(if the selected kind counter `c0` or `c1` is `0`) or `basePC + 10` (with the selected counter
decremented by `1`), touching only `c.data.regs regOutPtr` and modifying only
`{regTmp1, regTmp2, sFuel2 j, sMode j}`. -/
theorem bhKindGuardCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC abortPC c0 c1 : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (bhKindGuardCode j basePC abortPC))
    (isKind1 : Bool) (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC) (hG : GlobalStateInv w c)
    (hOP : c.data.regs regOutPtr < 15 * bankSz w)
    (hC0 : c.data.regs (sFuel2 j) = c0) (hC1 : c.data.regs (sMode j) = c1)
    (hFitC0 : Fits w c0) (hFitC1 : Fits w c1)
    (hMask : c.data.mem (c.data.regs regOutPtr) &&& 4095 = 860 ↔ isKind1 = true)
    (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      (let ok := if isKind1 then 0 < c1 else 0 < c0
       c'.pc = (if ok then basePC + 10 else abortPC) ∧
       c'.data.regs (sFuel2 j) = (if isKind1 then c0 else c0 - 1) ∧
       c'.data.regs (sMode j) = (if isKind1 then c1 - 1 else c1)) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 8 ∧
      (∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ sFuel2 j → rg ≠ sMode j →
        c'.data.regs rg = c.data.regs rg) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hAt := fun (k : ℕ) (hk : k < 10) => hProg k (by simp [bhKindGuardCode]; exact hk)
  have hSlice : ∀ (off : ℕ) (sub : RAMProgram (linkRegs rChain r_A)) (_ : off + sub.length ≤ 10),
      (∀ idx (hi : idx < sub.length), (bhKindGuardCode (r_A := r_A) j basePC abortPC)[off + idx]'(by simp [bhKindGuardCode]; omega) = sub[idx]'hi) →
      ProgAt p (basePC + off) sub := fun off sub _ hEq idx hi => by rw [Nat.add_assoc, hAt (off + idx) (by omega), hEq idx hi]
  let w0 := c.data.mem (c.data.regs regOutPtr)
  let c1_cfg : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 1, c.data.set regTmp1 w0, c.time + 1, c.queries, insert (c.data.regs regOutPtr) c.touched⟩
  let c2_cfg : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 2, c1_cfg.data.set regTmp2 4095, c.time + 2, c.queries, c1_cfg.touched⟩
  let c3_cfg : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 3, c2_cfg.data.set regTmp1 (w0 &&& 4095), c.time + 3, c.queries, c1_cfg.touched⟩
  let c4 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 4, c3_cfg.data.set regTmp2 860, c.time + 4, c.queries, c1_cfg.touched⟩
  have d0 : AutoFlatlinkStep.DetNonQuery w p maxTime c c1_cfg := by
    simpa [c1_cfg, hpc] using AutoFlatlinkStep.dnq_load (w := w) (maxTime := maxTime) c (by rw [hpc]; exact hAt 0 (by decide)) rfl rfl (by omega)
  have d1 : AutoFlatlinkStep.DetNonQuery w p maxTime c1_cfg c2_cfg := by
    simpa [c2_cfg, c1_cfg, Nat.add_assoc] using AutoFlatlinkStep.dnq_const (w := w) (maxTime := maxTime) c1_cfg (hAt 1 (by decide)) (by unfold Fits; omega) (by dsimp [c1_cfg]; omega)
  have d2 : AutoFlatlinkStep.DetNonQuery w p maxTime c2_cfg c3_cfg := by
    simpa [c3_cfg, c2_cfg, Nat.add_assoc] using AutoFlatlinkStep.dnq_bin (w := w) (maxTime := maxTime) c2_cfg (hAt 2 (by decide))
      (by dsimp [c2_cfg, c1_cfg, RAMData.set, RAMBinOp.eval]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))]; simp)
      (lt_of_le_of_lt Nat.and_le_right (by unfold Fits; omega : Fits w 4095)) (by dsimp [c2_cfg]; omega)
  have d3 : AutoFlatlinkStep.DetNonQuery w p maxTime c3_cfg c4 := by
    simpa [c4, c3_cfg, Nat.add_assoc] using AutoFlatlinkStep.dnq_const (w := w) (maxTime := maxTime) c3_cfg (hAt 3 (by decide)) (by unfold Fits; omega) (by dsimp [c3_cfg]; omega)
  have hD4 := ((d0.trans d1).trans d2).trans d3
  have hFr4 : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c4.data.regs rg = c.data.regs rg := fun rg h1 h2 => by
    simp [c4, c3_cfg, c2_cfg, c1_cfg, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]
  have hTc4 : ∀ a ∈ c4.touched, a < 15 * bankSz w := fun a ha => by rcases Finset.mem_insert.1 ha with rfl | h0; exact hOP; exact hG.hTouched a h0
  have mkG : ∀ (c' : RAMCfg (linkRegs rChain r_A)), c'.data.mem = c.data.mem → c'.touched = c4.touched →
      (∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ sFuel2 j → rg ≠ sMode j → c'.data.regs rg = c.data.regs rg) →
      GlobalStateInv w c' := fun c' hm htc hfr =>
    ki_mkGInv_frame hG (P := fun rg => rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧ rg ≠ sFuel2 j ∧ rg ≠ sMode j)
      (fun rg h => hfr rg h.1 h.2.1 h.2.2.1 h.2.2.2)
      ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩
      ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩
      ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩
      (fun _ => ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩)
      (hm ▸ hG.hMemFits) (htc ▸ hTc4)
  have hZ4 : c4.data.regs regZero = 0 := (hFr4 regZero (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans hG.hZero
  have h14 : c4.data.regs regOne = 1 := (hFr4 regOne (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans hG.hOne
  have hR1_4 : c4.data.regs regTmp1 = w0 &&& 4095 := by dsimp [c4, c3_cfg, RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))]; simp
  have hR2_4 : c4.data.regs regTmp2 = 860 := by simp [c4, RAMData.set]
  have hF2_4 : c4.data.regs (sFuel2 j) = c0 := (hFr4 _ (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans hC0
  have hMd_4 : c4.data.regs (sMode j) = c1 := (hFr4 _ (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans hC1
  cases isKind1 with
  | true =>
      have d4 := AutoFlatlinkStep.dnq_branch_eq_true (w := w) (maxTime := maxTime) c4 (hAt 4 (by decide)) (by rw [hR1_4, hR2_4, hMask.2 rfl]) (by dsimp [c4]; omega)
      have hDec := AutoFlatlinkStep.capDecFall_dnq (w := w) (maxTime := maxTime) (abortPC := abortPC) (sMode j) regZero regOne
        ⟨basePC + 8, c4.data, c4.time + 1, c4.queries, c4.touched⟩
        (hSlice 8 [.branch (.eq (sMode j) regZero) abortPC, .bin .sub (sMode j) (sMode j) regOne] (by simp) fun idx hi => by simp at hi; interval_cases idx <;> rfl)
        rfl hZ4 h14 (by rw [hMd_4]; unfold Fits at hFitC1 ⊢; omega) (by dsimp [c4]; omega)
      dsimp only at hDec; rw [hMd_4] at hDec
      by_cases hZ : c1 = 0
      · simp only [hZ, ↓reduceIte] at hDec
        exact ⟨_, ((hD4.trans d4).trans hDec).ramExec_eq, mkG _ rfl rfl (fun rg h1 h2 _ _ => hFr4 rg h1 h2),
          ⟨by simp [hZ], hF2_4, by simp [hZ, hMd_4]⟩, rfl, rfl, by dsimp [c4]; omega, fun rg h1 h2 _ _ => hFr4 rg h1 h2⟩
      · simp only [hZ, ↓reduceIte] at hDec
        have hFrE : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ sFuel2 j → rg ≠ sMode j → (c4.data.set (sMode j) (c1 - 1)).regs rg = c.data.regs rg :=
          fun rg h1 h2 _ hM => by simp [RAMData.set, Function.update_of_ne hM, hFr4 rg h1 h2]
        exact ⟨_, ((hD4.trans d4).trans hDec).ramExec_eq, mkG _ rfl rfl hFrE,
          ⟨by simp [show 0 < c1 by omega], by dsimp [RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))]; exact hF2_4, by simp [RAMData.set]⟩,
          rfl, rfl, by dsimp [c4]; omega, hFrE⟩
  | false =>
      have d4 := AutoFlatlinkStep.dnq_branch_eq_false (w := w) (maxTime := maxTime) c4 (hAt 4 (by decide))
        (by rw [hR1_4, hR2_4]; exact fun h => Bool.noConfusion (hMask.1 h)) (by dsimp [c4]; omega)
      have hDec := AutoFlatlinkStep.capDecJump_dnq (w := w) (maxTime := maxTime) (abortPC := abortPC) (exitPC := basePC + 10)
        (sFuel2 j) regZero regOne ⟨c4.pc + 1, c4.data, c4.time + 1, c4.queries, c4.touched⟩
        (hSlice 5 [.branch (.eq (sFuel2 j) regZero) abortPC, .bin .sub (sFuel2 j) (sFuel2 j) regOne, .jump (basePC + 10)]
          (by simp) fun idx hi => by simp at hi; interval_cases idx <;> rfl)
        (by dsimp [c4]) hZ4 h14 (by rw [hF2_4]; unfold Fits at hFitC0 ⊢; omega) (by dsimp [c4]; omega)
      dsimp only at hDec; rw [hF2_4] at hDec
      by_cases hZ : c0 = 0
      · simp only [hZ, ↓reduceIte] at hDec
        exact ⟨_, ((hD4.trans d4).trans hDec).ramExec_eq, mkG _ rfl rfl (fun rg h1 h2 _ _ => hFr4 rg h1 h2),
          ⟨by simp [hZ], by simp [hZ, hF2_4], hMd_4⟩, rfl, rfl, by dsimp [c4]; omega, fun rg h1 h2 _ _ => hFr4 rg h1 h2⟩
      · simp only [hZ, ↓reduceIte] at hDec
        have hFrE : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ sFuel2 j → rg ≠ sMode j → (c4.data.set (sFuel2 j) (c0 - 1)).regs rg = c.data.regs rg :=
          fun rg h1 h2 hF _ => by simp [RAMData.set, Function.update_of_ne hF, hFr4 rg h1 h2]
        exact ⟨_, ((hD4.trans d4).trans hDec).ramExec_eq, mkG _ rfl rfl hFrE,
          ⟨by simp [show 0 < c0 by omega], by simp [RAMData.set], by dsimp [RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))]; exact hMd_4⟩,
          rfl, rfl, by dsimp [c4]; omega, hFrE⟩

/-- 3-instruction clean abort exit: zeroes `(regAPtr, regALen)` and jumps to `hDonePC`, where
`decodeOrDefault false [] = false` and `Finset.Ico 0 0 = ∅`. -/
@[expose] def abortExitCode {r_A : ℕ} (hDonePC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .const regAPtr 0, .const regALen 0, .jump hDonePC ]

@[simp] theorem abortExitCode_length {r_A : ℕ} (hDonePC : ℕ) :
    (abortExitCode (r_A := r_A) hDonePC).length = 3 := rfl

theorem abortExitCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (hDonePC : ℕ) (hHD : tgtOK hDonePC) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (abortExitCode hDonePC) := by
  have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [abortExitCode, ProgAllowed, InstrAllowed, p10, p11, hHD]

theorem abortExitCode_progSmallC {r_A : ℕ} (hDonePC : ℕ) (hHD : hDonePC < immCapC) :
    ProgSmallC (abortExitCode (r_A := r_A) hDonePC) := by
  have h0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hR10 : RegSmall (regAPtr (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR11 : RegSmall (regALen (r_R := rChain) (r_A := r_A)) = true := rfl
  simp [abortExitCode, ProgSmallC, InstrSmallC, h0, hHD, hR10, hR11]

theorem abortExitCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime abortPC hDonePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hProg : ProgAt p abortPC (abortExitCode hDonePC))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = abortPC) (hG : GlobalStateInv w c)
    (hTime : c.time + 3 ≤ maxTime) :
    ∃ c_done : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_done ∧
      GlobalStateInv w c_done ∧
      c_done.pc = hDonePC ∧
      c_done.data.regs regAPtr = 0 ∧
      c_done.data.regs regALen = 0 ∧
      c_done.data.mem = c.data.mem ∧
      c_done.queries = c.queries ∧
      c_done.time = c.time + 3 ∧
      (∀ rg, rg ≠ regAPtr → rg ≠ regALen → c_done.data.regs rg = c.data.regs rg) := by
  have hAt := fun (k : ℕ) (hk : k < 3) => hProg k (by simp [abortExitCode]; exact hk)
  let c1 : RAMCfg (linkRegs rChain r_A) := ⟨abortPC + 1, c.data.set regAPtr 0, c.time + 1, c.queries, c.touched⟩
  let c2 : RAMCfg (linkRegs rChain r_A) := ⟨abortPC + 2, c1.data.set regALen 0, c.time + 2, c.queries, c.touched⟩
  have d0 : AutoFlatlinkStep.DetNonQuery w p maxTime c c1 := by
    simpa [c1, hpc] using AutoFlatlinkStep.dnq_const (w := w) (maxTime := maxTime) c (by rw [hpc]; exact hAt 0 (by decide)) (Nat.two_pow_pos w) (by omega)
  have d1 : AutoFlatlinkStep.DetNonQuery w p maxTime c1 c2 := by
    simpa [c2, c1, Nat.add_assoc] using AutoFlatlinkStep.dnq_const (w := w) (maxTime := maxTime) c1 (hAt 1 (by decide)) (Nat.two_pow_pos w) (by dsimp [c1]; omega)
  have hD := (d0.trans d1).trans (AutoFlatlinkStep.dnq_jump (w := w) (maxTime := maxTime) c2 (hAt 2 (by decide)) (by dsimp [c2]; omega))
  have hFr : ∀ rg, rg ≠ regAPtr → rg ≠ regALen → c2.data.regs rg = c.data.regs rg := fun rg h1 h2 => by
    simp [c2, c1, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]
  exact ⟨_, hD.ramExec_eq,
    ki_mkGInv_frame hG (P := fun rg => rg ≠ regAPtr ∧ rg ≠ regALen) (fun rg h => hFr rg h.1 h.2)
      ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩ ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩
      ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩ (fun _ => ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩)
      hG.hMemFits hG.hTouched,
    rfl, by dsimp [c2, c1, RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))]; simp,
    by simp [c2, RAMData.set], rfl, rfl, rfl, hFr⟩

/-- 3-instruction post-handle answer-length guard: jumps to `abortPC` if `nAns < regALen`, else
jumps to `retPC` leaving all registers except `regTmp1` untouched. -/
@[expose] def postLenGuardCode {r_A : ℕ} (nAns abortPC retPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .const regTmp1 nAns, .branch (.lt regTmp1 regALen) abortPC, .jump retPC ]

@[simp] theorem postLenGuardCode_length {r_A : ℕ} (nAns abortPC retPC : ℕ) :
    (postLenGuardCode (r_A := r_A) nAns abortPC retPC).length = 3 := rfl

theorem postLenGuardCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (nAns abortPC retPC : ℕ)
    (hAb : tgtOK abortPC) (hRet : tgtOK retPC) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (postLenGuardCode nAns abortPC retPC) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [postLenGuardCode, ProgAllowed, InstrAllowed, p16, hAb, hRet]

theorem postLenGuardCode_progSmallC {r_A : ℕ} (nAns abortPC retPC : ℕ)
    (hN : nAns < immCapC) (hAb : abortPC < immCapC) (hRet : retPC < immCapC) :
    ProgSmallC (postLenGuardCode (r_A := r_A) nAns abortPC retPC) := by
  have hR16 : RegSmall (regTmp1 (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR11 : RegSmall (regALen (r_R := rChain) (r_A := r_A)) = true := rfl
  simp [postLenGuardCode, ProgSmallC, InstrSmallC, hN, hAb, hRet, hR16, hR11]

theorem postLenGuardCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime guardPC nAns abortPC retPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hProg : ProgAt p guardPC (postLenGuardCode nAns abortPC retPC))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = guardPC) (hG : GlobalStateInv w c)
    (hFitN : Fits w nAns) (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = (if c.data.regs regALen ≤ nAns then retPC else abortPC) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 3 ∧
      (∀ rg, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg) := by
  have hAt := fun (k : ℕ) (hk : k < 3) => hProg k (by simp [postLenGuardCode]; exact hk)
  have d0 := AutoFlatlinkStep.dnq_const (maxTime := maxTime) c (by rw [hpc]; exact hAt 0 (by decide)) hFitN (by omega)
  let c1 : RAMCfg (linkRegs rChain r_A) := ⟨c.pc + 1, c.data.set regTmp1 nAns, c.time + 1, c.queries, c.touched⟩
  have hFr1 : ∀ rg, rg ≠ regTmp1 → c1.data.regs rg = c.data.regs rg := fun rg h => by simp [c1, RAMData.set, Function.update_of_ne h]
  have hG1 : GlobalStateInv w c1 :=
    ki_mkGInv_frame hG hFr1 (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))
      (fun _ => reg_ne_of_val (by ki_val)) hG.hMemFits hG.hTouched
  have hAL1 : c1.data.regs regALen = c.data.regs regALen := hFr1 regALen (reg_ne_of_val (by ki_val))
  by_cases hLe : c.data.regs regALen ≤ nAns
  · have d1 := AutoFlatlinkStep.dnq_branch_lt_false (w := w) (maxTime := maxTime) c1 (by dsimp [c1]; rw [hpc]; exact hAt 1 (by decide))
      (by rw [hAL1]; simp [c1, RAMData.set]; omega) (by dsimp [c1]; omega)
    have d2 := AutoFlatlinkStep.dnq_jump (w := w) (maxTime := maxTime) ⟨c1.pc + 1, c1.data, c1.time + 1, c1.queries, c1.touched⟩
      (by dsimp [c1]; rw [hpc]; exact hAt 2 (by decide)) (by dsimp [c1]; omega)
    exact ⟨_, ((d0.trans d1).trans d2).ramExec_eq, ki_mkGInv_data hG1 rfl hG1.hTouched, by simp [hLe], rfl, rfl, by dsimp [c1]; omega, hFr1⟩
  · have d1 := AutoFlatlinkStep.dnq_branch_lt_true (w := w) (maxTime := maxTime) c1 (by dsimp [c1]; rw [hpc]; exact hAt 1 (by decide))
      (by rw [hAL1]; simp [c1, RAMData.set]; omega) (by dsimp [c1]; omega)
    exact ⟨_, (d0.trans d1).ramExec_eq, ki_mkGInv_data hG1 rfl hG1.hTouched, by simp [hLe], rfl, rfl, by dsimp [c1]; omega, hFr1⟩

/-- Shared memory disjointness: `IsSavedMemAbove (j + 1)` never hits stage `j`'s bank. -/
theorem isSavedMemAbove_succ_not_stageBank {w slotWords : ℕ} (j : Fin 8)
    {addr : ℕ} (hM : IsSavedMemAbove w slotWords (j.val + 1) addr) :
    addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr := by
  have hj8 := j.isLt
  rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · unfold stageBank; right
    have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by ring
    omega
  · unfold slotBase at h1; unfold stageBank; right
    have : (4 + j.val + 1) * bankSz w ≤ 14 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · unfold slotBase at h1; unfold stageBank; right
    have : (4 + j.val + 1) * bankSz w ≤ 14 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- Shared memory disjointness: `IsSavedMemAbove (j + 1)` never hits `stageScratchSlot j`. -/
theorem isSavedMemAbove_succ_not_stageScratchSlot {w slotWords : ℕ} (j : Fin 8)
    {addr : ℕ} (hM : IsSavedMemAbove w slotWords (j.val + 1) addr) :
    addr < stageScratchSlot w slotWords j.val ∨
      stageScratchSlot w slotWords j.val + slotWords ≤ addr := by
  unfold stageScratchSlot
  rcases hM with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · unfold slotBase; left; omega
  · unfold slotBase at h2 ⊢; left
    have : 2 * slotWords ≤ (4 + 3 * j.val) * slotWords := Nat.mul_le_mul_right _ (by omega); omega
  · unfold slotBase at h1 ⊢; right
    have : (4 + 3 * j.val + 1) * slotWords ≤ (4 + 3 * (j.val + 1)) * slotWords :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- Shared bank-write helper: rewriting `stageBank w j + u` after writing `ws` at offset `0`. -/
theorem memStart_writeWords_stageBank {w : ℕ} (j : Fin 8) {mem₁ mem₀ : ℕ → ℕ}
    (ws : List ℕ) (hBank : ∀ u < bankSz w, mem₁ (stageBank w j + u) = writeWords mem₀ 0 ws u)
    {snapMem : ℕ → ℕ} (hRest : ∀ u < bankSz w, mem₀ u = snapMem u) :
    ∀ u < bankSz w, mem₁ (stageBank w j + u) = writeWords snapMem 0 ws u := by
  intro u hu; rw [hBank u hu]
  by_cases huW : u < ws.length
  · rw [show u = 0 + u from (Nat.zero_add u).symm, writeWords_in _ 0 ws u huW, writeWords_in _ 0 ws u huW]
  · rw [writeWords_out _ 0 ws u (by omega), writeWords_out _ 0 ws u (by omega)]; exact hRest u hu

/-- Shared 4-instruction stage-control initializer (`sFuel1, sFuel2, sMode, sBank`). -/
theorem setCtrl4_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime pc qTot cnt0 cnt1 : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (hProg : ProgAt p pc [.const (sFuel1 j) qTot, .const (sFuel2 j) cnt0,
      .const (sMode j) cnt1, .const (sBank j) (stageBank w j)])
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = pc) (hG : GlobalStateInv w c)
    (hQ : Fits w qTot) (hC0 : Fits w cnt0) (hC1 : Fits w cnt1) (hBk : Fits w (stageBank w j))
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = pc + 4 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.time = c.time + 4 ∧
      c'.data.regs (sFuel1 j) = qTot ∧ c'.data.regs (sFuel2 j) = cnt0 ∧
      c'.data.regs (sMode j) = cnt1 ∧ c'.data.regs (sBank j) = stageBank w j ∧
      (∀ rg, rg ≠ sFuel1 j → rg ≠ sFuel2 j → rg ≠ sMode j → rg ≠ sBank j →
        c'.data.regs rg = c.data.regs rg) := by
  let pairs : List (Fin (linkRegs rChain r_A) × ℕ) :=
    [(sFuel1 j, qTot), (sFuel2 j, cnt0), (sMode j, cnt1), (sBank j, stageBank w j)]
  have hD := AutoFlatlinkStep.constInstrs_dnq (w := w) (maxTime := maxTime) pairs c hProg hpc
    (by simp [pairs, hQ, hC0, hC1, hBk]) hTime
  have hFr : ∀ rg, rg ≠ sFuel1 j → rg ≠ sFuel2 j → rg ≠ sMode j → rg ≠ sBank j →
      AutoFlatlinkStep.applyConsts c.data.regs pairs rg = c.data.regs rg := fun rg h1 h2 h3 h4 =>
    AutoFlatlinkStep.applyConsts_eq_of_not_mem c.data.regs pairs rg (by
      rintro ⟨a, v⟩ hm; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
  refine ⟨_, hD.ramExec_eq,
    ki_mkGInv_frame hG (P := fun rg => rg ≠ sFuel1 j ∧ rg ≠ sFuel2 j ∧ rg ≠ sMode j ∧ rg ≠ sBank j)
      (fun rg h => hFr rg h.1 h.2.1 h.2.2.1 h.2.2.2)
      ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩
      ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩
      ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩
      (fun _ => ⟨reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val), reg_ne_of_val (by ki_val)⟩)
      hG.hMemFits hG.hTouched,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hFr⟩ <;>
    (simp only [pairs, AutoFlatlinkStep.applyConsts];
     repeat rw [Function.update_of_ne (reg_ne_of_val (by ki_val))];
     simp)

/-- Shared clean-abort coupling helper (`abortExitCode_exec` + `hExit false`). -/
theorem abortExit_couples {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {r_A w slotWords maxTime hDonePC abortPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (G_geom : BankGeom w slotWords) (hProgAb : ProgAt p abortPC (abortExitCode hDonePC))
    {σ_ext β : Type} (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}, parentInv st c₁ →
      (∀ rg, KiSavedAbove (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hExit : KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime hDonePC (j.val + 1) p Rel_final parentReserve parentInv K_halt)
    (st : σ_ext) (caps : Fin 4 → ℕ) (c : RAMCfg (linkRegs rChain r_A))
    (hG : GlobalStateInv w c) (hP : parentInv st c) (hCaps : ∀ cls : Fin 4, c.data.regs (capReg cls) = caps cls)
    (hpc : c.pc = abortPC) (hT : c.time + 3 + parentReserve st ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c))
      (K_halt false st) := by
  obtain ⟨c_done, hsAb, hGD, hpcD, hAP0, hAL0, hMemD, _, htD, hFrD⟩ :=
    abortExitCode_exec (spec := spec_out) (maxTime := maxTime) hProgAb c hpc hG (by omega)
  rw [hsAb]
  have hWF0 : wordsFor w 0 = 0 := by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    unfold wordsFor; split_ifs with h0; omega; exact Nat.div_eq_of_lt (by omega)
  exact hExit false st caps c_done hGD
    (hParentPres hP (fun rg hS => hFrD rg (ki_savedAbove_ne_sys hS (by decide) (by decide)) (ki_savedAbove_ne_sys hS (by decide) (by decide)))
      (fun _ _ => by rw [hMemD]))
    (fun cls => (hFrD (capReg cls) (ki_capReg_ne_sys cls (by decide) (by decide)) (ki_capReg_ne_sys cls (by decide) (by decide))).trans (hCaps cls))
    hpcD (by rw [hAP0, hAL0, hWF0]; exact Nat.two_pow_pos w)
    (fun x hx => by rw [hAP0, hAL0, hWF0] at hx; simp at hx)
    (by rw [hAP0, hAL0]; simp [unpackWords, decodeOrDefault, BitCodec.decode]) (by omega)

/-- Shared child-halt preamble: `extractBoolBitCode` + `loadBoolForStageCode` in one call. -/
theorem extractLoadBool_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime basePC r₀ : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (extractBoolBitCode (sBit j) basePC ++ loadBoolForStageCode w j))
    (snap₁ : RAMSnapshot r₀) (b : Bool) (c_done : RAMCfg (linkRegs rChain r_A))
    (hpc : c_done.pc = basePC) (hG : GlobalStateInv w c_done)
    (hIco : ∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
      (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < (4 + j.val) * bankSz w)
    (hDec : decodeOrDefault false (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b)
    (hMem₁ : ∀ u < bankSz w, c_done.data.mem (stageBank w j + u) = snap₁.data.mem u)
    (hTime : c_done.time + 11 ≤ maxTime) :
    ∃ c_fu : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_done = ramExec (spec := spec_out) w p maxTime c_fu ∧
      GlobalStateInv w c_fu ∧ c_fu.pc = basePC + 9 ∧
      (∀ u < bankSz w, c_fu.data.mem (stageBank w j + u) = writeWords snap₁.data.mem 0 ([b].length :: packBits w [b]) u) ∧
      (∀ addr, addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr → c_fu.data.mem addr = c_done.data.mem addr) ∧
      c_fu.time ≤ c_done.time + 11 ∧
      (∀ rg, rg ≠ regBank → rg ≠ regTmp1 → rg ≠ sBit j → c_fu.data.regs rg = c_done.data.regs rg) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hj8 := j.isLt
  obtain ⟨pExtr, pLoad⟩ := ProgAt.split_append hProg
  obtain ⟨c_eb, hsEB, hpcEB, hBitEB, hFrEB, hmemEB, _, hTcZ, hTcSub, htEB⟩ :=
    extractBoolBitCode_exec (spec := spec_out) (maxTime := maxTime) (regBit := sBit j) hw1
      (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _)
      (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 11 (by decide) _)
      pExtr c_done hpc hG.hZero hG.hOne (by omega)
  rw [hDec] at hBitEB
  have hGEb : GlobalStateInv w c_eb :=
    { hZero := (hFrEB regZero (sysReg_ne_fR 0 (by decide) _)).trans hG.hZero
      hOne := (hFrEB regOne (sysReg_ne_fR 1 (by decide) _)).trans hG.hOne
      hW := (hFrEB regW (sysReg_ne_fR 2 (by decide) _)).trans hG.hW
      hMemFits := hmemEB ▸ hG.hMemFits
      hTouched := fun addr ha => by
        by_cases hLen0 : c_done.data.regs regALen = 0
        · rw [hTcZ hLen0] at ha; exact hG.hTouched addr ha
        · rcases Finset.mem_insert.1 (hTcSub ha) with rfl | ha0
          · have hWFPos : 0 < wordsFor w (c_done.data.regs regALen) := by
              unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
            have hPtrLt := hIco _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
            have h4j15 : (4 + j.val) * bankSz w ≤ 15 * bankSz w := Nat.mul_le_mul_right _ (by omega)
            omega
          · exact hG.hTouched addr ha0
      hCapsFit := fun cls => by rw [hFrEB (capReg cls) (capReg_ne_fR cls _)]; exact hG.hCapsFit cls }
  obtain ⟨c_fu, hsLF, hGFu, hpcFu, hMemInFu, hMemOutFu, _, htFu, hFrFu⟩ :=
    loadBoolForStageCode_exec (spec := spec_out) (maxTime := maxTime) j G_geom
      (by simpa [extractBoolBitCode_length] using pLoad) snap₁ b c_eb hpcEB hGEb hBitEB
      (fun u hu => by rw [hmemEB]; exact hMem₁ u hu) (by omega)
  exact ⟨c_fu, by rw [hsEB, hsLF], hGFu, by omega, hMemInFu,
    fun addr hOut => (hMemOutFu addr hOut).trans (by rw [hmemEB]), by omega,
    fun rg h1 h2 h3 => (hFrFu rg h1 h2).trans (hFrEB rg h3)⟩

/-- Exact `w ≥ 12` bit-mask classification of `bhQueryKind gq = 1` on `BhCliGA S ℓ`, lifted directly
from `ModelAdvKLink.bhQueryKind_mask_iff`. -/
theorem bhQueryKind_mask_iff_cli {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) (gq : (BhCliGA S ℓ).Domain)
    (hbs : unpackWords w mem addr len = BitCodec.encode gq) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind gq = 1 := by
  rcases gq with x | smq
  · have hEq : BitCodec.encode (Sum.inl x : (BhCliGA S ℓ).Domain) =
        BitCodec.encode (Sum.inl x : (BhG S ℓ).Domain) := rfl
    rw [hEq] at hbs
    exact bhQueryKind_mask_iff hw (Sum.inl x : (BhG S ℓ).Domain) hbs
  · have hw0 : 0 < w := by omega
    have hLen : (unpackWords w mem addr len).length = len :=
      unpackWords_length hw0 mem addr len
    have hEncSm : BitCodec.encode (Sum.inr smq : (BhCliGA S ℓ).Domain) = true :: BitCodec.encode smq := rfl
    have h0Lt : 0 < (BitCodec.encode (Sum.inr smq : (BhCliGA S ℓ).Domain)).length := by
      rw [hEncSm]; simp
    have h0Len : 0 < len := by rw [← hLen, hbs]; exact h0Lt
    have hGet : (unpackWords w mem addr len)[0]'(by rw [hLen]; exact h0Len) = true := by
      simp [hbs, hEncSm]
    rw [unpackWords_getElem hw0 mem addr len 0 h0Len, Nat.zero_div, Nat.add_zero,
      Nat.zero_mod] at hGet
    have hNe : mem addr &&& 4095 ≠ 860 := by
      intro hEq
      have ht := congrArg (fun n => Nat.testBit n 0) hEq
      rw [Nat.testBit_and, hGet] at ht
      simp at ht
    have hK : bhQueryKind (Sum.inr smq : (BhCliGA S ℓ).Domain) ≠ 1 := by simp [bhQueryKind]
    exact ⟨fun h => absurd h hNe, fun h => absurd h hK⟩

/-- Shared `InitBelow` + `(sFuel1, sFuel2, sMode)` preservation for stage `j` init phases. -/
theorem stage1InitLocalPres {r_A w slotWords qTot cnt0 cnt1 : ℕ} (j : Fin 8)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}
    (h : InitBelow w initP0 j.val c₁ ∧ c₁.data.regs (sFuel1 j) = qTot ∧
      c₁.data.regs (sFuel2 j) = cnt0 ∧ c₁.data.regs (sMode j) = cnt1)
    (hR : ∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg)
    (hM : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr)
    (hF1 : c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j))
    (hF2 : c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j))
    (hMd : c₂.data.regs (sMode j) = c₁.data.regs (sMode j))
    (_hBt : c₂.data.regs (sBit j) = c₁.data.regs (sBit j)) :
    InitBelow w initP0 j.val c₂ ∧ c₂.data.regs (sFuel1 j) = qTot ∧
      c₂.data.regs (sFuel2 j) = cnt0 ∧ c₂.data.regs (sMode j) = cnt1 :=
  ⟨⟨hInitP0Pres h.1.1 (fun a ha => hM a (isSavedMemBelow_mono (Nat.zero_le _) ha))
      (fun k => hR (fA k) (Or.inl ⟨k, rfl⟩)),
    fun a hLo hHi => (hM a (Or.inl hHi)).trans (h.1.2.1 a hLo hHi),
    fun i hLo hHi => (hR (fR i) (Or.inr ⟨i, Or.inr ⟨hLo, hHi⟩, rfl⟩)).trans (h.1.2.2 i hLo hHi)⟩,
   hF1.trans h.2.1, hF2.trans h.2.2.1, hMd.trans h.2.2.2⟩

/-- Shared finish-phase exit bridge from stage-`j` bank output to parent `hExit`. -/
theorem stage1FinExit_core {r_A w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (out₀ : List Bool) (c_ex : RAMCfg (linkRegs rChain r_A))
    (hAL : c_ex.data.regs regALen = out₀.length)
    (hAPHi : c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w)
    (hUnp : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀) :
    Fits w (c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen)) ∧
    (∀ x ∈ Finset.Ico (c_ex.data.regs regAPtr)
      (c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen)), x < (4 + (j.val + 1)) * bankSz w) ∧
    decodeOrDefault false (unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)) =
      decodeOrDefault false out₀ := by
  have hj8 := j.isLt
  have hPow := G_geom.pow_eq
  have hBankEq : stageBank w j + bankSz w = (4 + (j.val + 1)) * bankSz w := by unfold stageBank; ring
  have hEnd12 : (4 + (j.val + 1)) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
  have h12lt : 12 * bankSz w < 2 ^ w := by
    rw [← hPow]; exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos (w - 4))
  rw [hAL, hUnp]
  exact ⟨by unfold Fits; omega, fun x hx => by simp only [Finset.mem_Ico] at hx; omega, rfl⟩

/-- Shared `fuel = 0` abort step at `handleEntryOff` (`sFuel1 j = 0 → abortPC`). -/
theorem stage1HandleEntry_fuel0_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime hePC abortPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8)
    (hProg : ProgAt p hePC
      ([ .branch (.eq (sFuel1 j) regZero) abortPC,
         .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
        bhKindGuardCode j (hePC + 2) abortPC ++
        loadGQWordsAtStageBankCode w j (hePC + 12)))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = hePC) (hG : GlobalStateInv w c)
    (hF0 : c.data.regs (sFuel1 j) = 0) (hTime : c.time + 1 ≤ maxTime) :
    ∃ c_ab : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
      GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧ c_ab.data = c.data ∧ c_ab.time = c.time + 1 := by
  obtain ⟨p01, _⟩ := ProgAt.split_append hProg
  obtain ⟨pBr, _⟩ := ProgAt.split_append p01
  have hs := AutoFlatlinkStep.dnq_branch_eq_true (w := w) (maxTime := maxTime) c
    (by rw [hpc]; exact pBr 0 (by simp)) (by rw [hF0, hG.hZero]) hTime
  exact ⟨_, hs.ramExec_eq, ⟨hG.hZero, hG.hOne, hG.hW, hG.hMemFits, hG.hTouched, hG.hCapsFit⟩, rfl, rfl, rfl⟩

/-- Shared `fuel = fuel' + 1` execution of the 51-instruction `handleEntry` block
(`sFuel1` dec + `bhKindGuardCode` + `loadGQWordsAtStageBankCode` when kind counter `> 0`),
returning either an abort state at `abortPC` (if kind counter is `0`) or the ready-to-run handle
state at `hePC + 51` with complete register/memory frame preservation. -/
theorem stage1HandleEntry_succ_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime hePC abortPC fuel' c0 c1 : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p hePC
      ([ .branch (.eq (sFuel1 j) regZero) abortPC,
         .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
        bhKindGuardCode j (hePC + 2) abortPC ++
        loadGQWordsAtStageBankCode w j (hePC + 12)))
    (isK1 : Bool) (gqBits : List Bool) (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = hePC) (hG : GlobalStateInv w c)
    (hF : c.data.regs (sFuel1 j) = fuel' + 1) (hC0 : c.data.regs (sFuel2 j) = c0)
    (hC1 : c.data.regs (sMode j) = c1)
    (hFitF : Fits w (fuel' + 1)) (hFitC0 : Fits w c0) (hFitC1 : Fits w c1)
    (hOP : c.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOL : c.data.regs regOutLen = gqBits.length)
    (hUnp : unpackWords w c.data.mem (upGQSlot w slotWords j.val) gqBits.length = gqBits)
    (hMask : c.data.mem (upGQSlot w slotWords j.val) &&& 4095 = 860 ↔ isK1 = true)
    (hFitGQ : Fits w gqBits.length) (hSlotGQ : wordsFor w gqBits.length ≤ slotWords)
    (hTime : c.time + gqBits.length + 21 * w + 30 ≤ maxTime) :
    let kindOk : Bool := if isK1 then decide (0 < c1) else decide (0 < c0)
    if kindOk then
      ∃ c_hl : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_hl ∧
        GlobalStateInv w c_hl ∧ c_hl.pc = hePC + 51 ∧
        c_hl.data.regs (sFuel1 j) = fuel' ∧
        c_hl.data.regs (sFuel2 j) = (if isK1 then c0 else c0 - 1) ∧
        c_hl.data.regs (sMode j) = (if isK1 then c1 - 1 else c1) ∧
        c_hl.time ≤ c.time + gqBits.length + 21 * w + 25 ∧
        (∀ u < bankSz w, c_hl.data.mem (stageBank w j + u) =
          writeWords (fun k => c.data.mem (stageBank w j + k)) 0 (gqBits.length :: packBits w gqBits) u) ∧
        (∀ addr, addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr → c_hl.data.mem addr = c.data.mem addr) ∧
        (∀ rg, KiSavedAbove (j.val + 1) rg → c_hl.data.regs rg = c.data.regs rg) ∧
        (∀ rg, IsSavedBelow j.val rg → c_hl.data.regs rg = c.data.regs rg) ∧
        (∀ cls : Fin 4, c_hl.data.regs (capReg cls) = c.data.regs (capReg cls)) ∧
        (∀ idx : Fin rChain, fR (r_A := r_A) idx ≠ sFuel1 j → fR (r_A := r_A) idx ≠ sFuel2 j → fR (r_A := r_A) idx ≠ sMode j →
          c_hl.data.regs (fR idx) = c.data.regs (fR idx))
    else
      ∃ c_ab : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
        GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧
        c_ab.data.mem = c.data.mem ∧ c_ab.time ≤ c.time + 10 ∧
        (∀ rg, KiSavedAbove (j.val + 1) rg → c_ab.data.regs rg = c.data.regs rg) ∧
        (∀ cls : Fin 4, c_ab.data.regs (capReg cls) = c.data.regs (capReg cls)) := by
  have hj8 := j.isLt
  obtain ⟨p01, pLoad⟩ := ProgAt.split_append hProg
  obtain ⟨pBr, pKind⟩ := ProgAt.split_append p01
  simp only [List.length_append, bhKindGuardCode_length, List.length_cons, List.length_nil] at pKind pLoad
  have hDecF := AutoFlatlinkStep.capDecFall_dnq (w := w) (maxTime := maxTime) (sFuel1 j) regZero regOne c
    pBr hpc hG.hZero hG.hOne (by rw [hF]; unfold Fits at hFitF ⊢; omega) (by omega)
  rw [hF] at hDecF
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hDecF
  let c2 : RAMCfg (linkRegs rChain r_A) := ⟨hePC + 2, c.data.set (sFuel1 j) fuel', c.time + 2, c.queries, c.touched⟩
  have hG2 : GlobalStateInv w c2 := ki_mkGInv_set_fR hG _ fuel' hG.hTouched
  have hOP2 : c2.data.regs regOutPtr = upGQSlot w slotWords j.val := by
    dsimp [c2, RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))]; exact hOP
  have hOPLt15 : c2.data.regs regOutPtr < 15 * bankSz w := by
    rw [hOP2]; unfold upGQSlot slotBase
    have hSF := G_geom.hSlot_fit
    have : (3 + 3 * j.val) * slotWords < 32 * slotWords :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by have := G_geom.hSlot_lo; omega)
    omega
  obtain ⟨c_kg, hsKG, hGKG, ⟨hpcKG, hC0KG, hC1KG⟩, hMemKG, _, htKG, hFrKG⟩ :=
    bhKindGuardCode_exec (spec := spec) (maxTime := maxTime) (c0 := c0) (c1 := c1) j G_geom
      (by convert pKind using 1) isK1 c2 rfl hG2 hOPLt15
      (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))]; exact hC0)
      (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))]; exact hC1)
      hFitC0 hFitC1 (by rw [hOP2]; exact hMask) (by dsimp [c2]; omega)
  have hAboveKG : ∀ rg, KiSavedAbove (j.val + 1) rg → c_kg.data.regs rg = c.data.regs rg := fun rg hS =>
    (hFrKG rg (ki_savedAbove_ne_sys hS (by decide) (by decide)) (ki_savedAbove_ne_sys hS (by decide) (by decide))
      (ki_savedAbove_ne_sFuel2 hS) (ki_savedAbove_ne_sMode hS)).trans
    (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (ki_savedAbove_ne_sFuel1 hS)])
  have hCapsKG : ∀ cls : Fin 4, c_kg.data.regs (capReg cls) = c.data.regs (capReg cls) := fun cls =>
    (hFrKG (capReg cls) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans
    (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))])
  dsimp only
  by_cases hOk : (if isK1 then decide (0 < c1) else decide (0 < c0)) = true
  · simp only [hOk, ↓reduceIte]
    have hPos : if isK1 then 0 < c1 else 0 < c0 := by cases isK1 <;> simp_all
    simp only [hPos, ↓reduceIte] at hpcKG
    obtain ⟨c_hl, hsHL, hGHL, hpcHL, hMemIn, hMemOut, _, htHL, hFrHL⟩ :=
      loadGQWordsAtStageBankCode_exec (spec := spec) (maxTime := maxTime) j gqBits G_geom
        (by convert pLoad using 1) c_kg (by omega) hGKG
        ((hFrKG regOutPtr (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans hOP2)
        ((hFrKG regOutLen (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans
          (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by ki_val))]; exact hOL))
        (by rw [hMemKG]; exact hUnp) hFitGQ hSlotGQ (by dsimp [c2] at htKG; omega)
    refine ⟨c_hl, by rw [hDecF.ramExec_eq, hsKG, hsHL], hGHL, by omega,
      (hFrHL (sFuel1 j) (ki_fR_not_mem_loadGQRegs _)).trans
        ((hFrKG (sFuel1 j) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans (by simp [c2, RAMData.set])),
      (hFrHL (sFuel2 j) (ki_fR_not_mem_loadGQRegs _)).trans hC0KG,
      (hFrHL (sMode j) (ki_fR_not_mem_loadGQRegs _)).trans hC1KG,
      by dsimp [c2] at htKG; omega,
      fun u hu => by rw [hMemIn u hu, hMemKG]; rfl,
      fun addr hOut => (hMemOut addr hOut).trans (by rw [hMemKG]; rfl),
      fun rg hS => (hFrHL rg (ki_savedAbove_not_mem_loadGQRegs hS)).trans (hAboveKG rg hS),
      fun rg hB => (hFrHL rg (ki_savedBelow_not_mem_loadGQRegs hB)).trans
        ((hFrKG rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_sys hB (by decide))
            (ki_savedBelow_ne_sFuel2 hB) (ki_savedBelow_ne_sMode hB)).trans
          (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (ki_savedBelow_ne_sFuel1 hB)])),
      fun cls => (hFrHL (capReg cls) (ki_capReg_not_mem_loadGQRegs cls)).trans (hCapsKG cls),
      fun idx h1 h2 h3 => (hFrHL _ (ki_fR_not_mem_loadGQRegs _)).trans
        ((hFrKG _ (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) h2 h3).trans
          (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne h1]))⟩
  · simp only [hOk]
    have hNPos : ¬ (if isK1 then 0 < c1 else 0 < c0) := by cases isK1 <;> simp_all
    simp only [hNPos, ↓reduceIte] at hpcKG
    exact ⟨c_kg, by rw [hDecF.ramExec_eq, hsKG], hGKG, hpcKG, hMemKG, by dsimp [c2] at htKG; omega, hAboveKG, hCapsKG⟩

/-- Shared post-`setCtrl4` `stageInCode (.constBits [])` execution with all stage-`j` entry frames. -/
theorem stage1EntryStageIn_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime siPC qTot cnt0 cnt1 : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (hProg : ProgAt p siPC (stageInCode w slotWords j.val (stageBank w j) siPC (.constBits [])))
    (c_in c_pre : RAMCfg (linkRegs rChain r_A))
    (hpc : c_pre.pc = siPC) (hGPre : GlobalStateInv w c_pre)
    (hInitBelow : InitBelow w initP0 (j.val + 1) c_in)
    (hMemPre : c_pre.data.mem = c_in.data.mem)
    (hQFPre : c_pre.data.regs (sFuel1 j) = qTot) (hC0Pre : c_pre.data.regs (sFuel2 j) = cnt0)
    (hC1Pre : c_pre.data.regs (sMode j) = cnt1) (hBkPre : c_pre.data.regs (sBank j) = stageBank w j)
    (hAbovePre : ∀ rg, KiSavedAbove (j.val + 1) rg → c_pre.data.regs rg = c_in.data.regs rg)
    (hBelowPre : ∀ rg, IsSavedBelow j.val rg → c_pre.data.regs rg = c_in.data.regs rg)
    (hCapsPre : ∀ cls : Fin 4, c_pre.data.regs (capReg cls) = c_in.data.regs (capReg cls))
    (hTime : c_pre.time + stageInStepBound w (.constBits []) ≤ maxTime) :
    ∃ c_si : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c_pre = ramExec (spec := spec) w p maxTime c_si ∧
      GlobalStateInv w c_si ∧ c_si.pc = siPC + stageInCodeLen w (.constBits []) ∧
      c_si.time ≤ c_pre.time + stageInStepBound w (.constBits []) ∧
      (∀ rg, KiSavedAbove (j.val + 1) rg → c_si.data.regs rg = c_in.data.regs rg) ∧
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c_si.data.mem addr = c_in.data.mem addr) ∧
      (InitBelow w initP0 j.val c_si ∧ c_si.data.regs (sFuel1 j) = qTot ∧
        c_si.data.regs (sFuel2 j) = cnt0 ∧ c_si.data.regs (sMode j) = cnt1) ∧
      (∀ cls : Fin 4, c_si.data.regs (capReg cls) = c_in.data.regs (capReg cls)) ∧
      c_si.data.regs (sBank j) = stageBank w j ∧
      (∀ idx : Fin rChain, c_si.data.regs (fR (r_A := r_A) idx) = c_pre.data.regs (fR idx)) ∧
      (∀ u < bankSz w, c_si.data.mem (stageBank w j + u) =
        writeWords (fun _ => 0) 0 (([] : List Bool).length :: packBits w []) u) := by
  have hj8 := j.isLt
  obtain ⟨c_si, hsSI, hGSi, hpcSi, _, _, _, hMemBankSi, hMemOutSi, _, htSi, hFrSi⟩ :=
    stageInCode_exec (spec := spec) (maxTime := maxTime) (depth := j.val) j (.constBits [])
      G_geom ⟨Nat.two_pow_pos w, by simp [packBits_nil]; exact Nat.two_pow_pos (w - 4)⟩
      hProg c_pre hpc hGPre hTime
  have hMemSiBelow : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c_si.data.mem addr = c_in.data.mem addr := fun addr hM =>
    (hMemOutSi addr (isSavedMemBelow_not_stageBank j le_rfl hM) (by
      have hLt := isSavedMemBelow_not_highSlot (by omega) hM
      unfold stageScratchSlot slotBase at hLt ⊢; left
      have : (3 + 3 * j.val) * slotWords ≤ (4 + 3 * j.val) * slotWords := Nat.mul_le_mul_right _ (by omega); omega)).trans (by rw [hMemPre])
  have hRegSiBelow : ∀ rg, IsSavedBelow j.val rg → c_si.data.regs rg = c_in.data.regs rg := fun rg hB =>
    (hFrSi rg (ki_savedBelow_not_mem_stageInRegs hB)).trans (hBelowPre rg hB)
  refine ⟨c_si, hsSI, hGSi, by rw [stageInCode_length] at hpcSi; exact hpcSi, htSi,
    fun rg hS => (hFrSi rg (ki_savedAbove_not_mem_stageInRegs hS)).trans (hAbovePre rg hS),
    fun addr hM => (hMemOutSi addr (isSavedMemAbove_succ_not_stageBank j hM)
      (isSavedMemAbove_succ_not_stageScratchSlot j hM)).trans (by rw [hMemPre]),
    ⟨⟨hInitP0Pres hInitBelow.1 (fun a ha => hMemSiBelow a (isSavedMemBelow_mono (Nat.zero_le _) ha))
        (fun k => hRegSiBelow (fA k) (Or.inl ⟨k, rfl⟩)),
      fun a hLo hHi => (hMemSiBelow a (Or.inl hHi)).trans (hInitBelow.2.1 a hLo (lt_of_lt_of_le hHi (Nat.mul_le_mul_right _ (by omega)))),
      fun i hLo hHi => (hRegSiBelow (fR i) (Or.inr ⟨i, Or.inr ⟨hLo, hHi⟩, rfl⟩)).trans (hInitBelow.2.2 i hLo (by omega))⟩,
     (hFrSi (sFuel1 j) (ki_fR_not_mem_stageInRegs _)).trans hQFPre,
     (hFrSi (sFuel2 j) (ki_fR_not_mem_stageInRegs _)).trans hC0Pre,
     (hFrSi (sMode j) (ki_fR_not_mem_stageInRegs _)).trans hC1Pre⟩,
    fun cls => (hFrSi (capReg cls) (ki_capReg_not_mem_stageInRegs cls)).trans (hCapsPre cls),
    (hFrSi (sBank j) (ki_fR_not_mem_stageInRegs _)).trans hBkPre,
    fun idx => hFrSi _ (ki_fR_not_mem_stageInRegs idx),
    memStart_writeWords_stageBank j _ (by simpa [stageInBits] using hMemBankSi) fun k hk => by
      rw [hMemPre]; refine hInitBelow.2.1 _ ?_ ?_
      · unfold stageBank; have : 4 * bankSz w ≤ (4 + j.val) * bankSz w := Nat.mul_le_mul_right _ (by omega); omega
      · unfold stageBank; have : (4 + j.val + 1) * bankSz w ≤ (4 + (j.val + 1)) * bankSz w := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega⟩

/-- Unified parametric code builder for 2-kind abort-capable 1-stage transducers (`Adapt` and `Kind`),
parameterized by optional `extraEntry` (len `extraEntryLen`), `postHandle` (len `postHandleLen`),
and `midGuard` (len `midGuardLen`). -/
@[expose] def stage1AbortMkCode {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (qTot cnt0 cnt1 : ℕ)
    (extraEntry : RAMProgram (linkRegs rChain r_A)) (extraEntryLen : ℕ)
    (postHandle : (abortPC subQRetPC : ℕ) → RAMProgram (linkRegs rChain r_A)) (postHandleLen : ℕ)
    (midGuard : (guardPC abortPC rawBridgePC : ℕ) → RAMProgram (linkRegs rChain r_A)) (midGuardLen : ℕ)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let entryOff := subCodeLen
  let initUnitOff := entryOff + (4 + extraEntryLen) + stageInCodeLen w (.constBits [])
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + 1
  let handleUnitOff := handleEntryOff + 51
  let uHandle := stageUnitLen2 r_A j hr₀ R.handleP
  let postHandleOff := handleUnitOff + uHandle
  let childHaltOff := postHandleOff + postHandleLen
  let finUnitOff := childHaltOff + 9
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP
  let abortExitOff := finUnitOff + uFin
  let initRouterOff := abortExitOff + 3
  let handleRouterOff := initRouterOff + 6
  let finRouterOff := handleRouterOff + 6
  let midGuardOff := finRouterOff + 6
  let rawBridgeOff := midGuardOff + midGuardLen
  let phaseDispPCs :=
    [ relocCallDispPC2 (basePC + initUnitOff) R.initP,
      relocCallDispPC2 (basePC + handleUnitOff) R.handleP,
      relocCallDispPC2 (basePC + finUnitOff) R.finishP ]
  subMkCode basePC (basePC + handleEntryOff) (basePC + childHaltOff) midPrimPC faultPC ++
  (([ .const (sFuel1 j) qTot, .const (sFuel2 j) cnt0, .const (sMode j) cnt1,
      .const (sBank j) (stageBank w j) ] ++ extraEntry) ++
    stageInCode w slotWords j.val (stageBank w j) (basePC + entryOff + (4 + extraEntryLen)) (.constBits [])) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + initUnitOff) (basePC + initRouterOff) (basePC + passAOff) faultPC R.initP ++
  [ .jump (basePC + subEntryOff) ] ++
  ([ .branch (.eq (sFuel1 j) regZero) (basePC + abortExitOff),
     .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
    bhKindGuardCode j (basePC + handleEntryOff + 2) (basePC + abortExitOff) ++
    loadGQWordsAtStageBankCode w j (basePC + handleEntryOff + 12)) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + handleUnitOff) (basePC + handleRouterOff) (basePC + postHandleOff) faultPC R.handleP ++
  postHandle (basePC + abortExitOff) (basePC + subQRetOff) ++
  (extractBoolBitCode (sBit j) (basePC + childHaltOff) ++ loadBoolForStageCode w j) ++
  relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
    (basePC + finUnitOff) (basePC + finRouterOff) hDonePC faultPC R.finishP ++
  abortExitCode hDonePC ++
  (stagePhaseRouterCode j 0 (subNumCallers + 0) midPrimPC (basePC + midGuardOff) ++
   stagePhaseRouterCode j 1 (subNumCallers + 1) midPrimPC (basePC + midGuardOff) ++
   stagePhaseRouterCode j 2 (subNumCallers + 2) midPrimPC (basePC + midGuardOff)) ++
  midGuard (basePC + midGuardOff) (basePC + abortExitOff) (basePC + rawBridgeOff) ++
  stageRawQBridgeAndRetCode w slotWords j (basePC + rawBridgeOff) qUpPC phaseDispPCs faultPC

@[expose] def stage1AbortRawBridgeOff (r_A : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen w extraEntryLen postHandleLen midGuardLen : ℕ) : ℕ :=
  subCodeLen + (4 + extraEntryLen) + stageInCodeLen w (.constBits []) + stageUnitLen2 r_A j hr₀ R.initP +
    1 + 51 + stageUnitLen2 r_A j hr₀ R.handleP + postHandleLen + 9 +
    stageUnitLen2 r_A j hr₀ R.finishP + 3 + 18 + midGuardLen

@[expose] def stage1AbortCodeLen (r_A : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen w extraEntryLen postHandleLen midGuardLen : ℕ) : ℕ :=
  stage1AbortRawBridgeOff r_A j R hr₀ subCodeLen w extraEntryLen postHandleLen midGuardLen + 158

@[expose] def stage1AbortPhaseDispPCs {r_A : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen w extraEntryLen postHandleLen basePC : ℕ) : List ℕ :=
  let initUnitOff := subCodeLen + (4 + extraEntryLen) + stageInCodeLen w (.constBits [])
  let handleUnitOff := initUnitOff + stageUnitLen2 r_A j hr₀ R.initP + 1 + 51
  let finUnitOff := handleUnitOff + stageUnitLen2 r_A j hr₀ R.handleP + postHandleLen + 9
  [ relocCallDispPC2 (basePC + initUnitOff) R.initP,
    relocCallDispPC2 (basePC + handleUnitOff) R.handleP,
    relocCallDispPC2 (basePC + finUnitOff) R.finishP ]

@[simp] theorem stage1AbortPhaseDispPCs_length {r_A : ℕ} (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen w extraEntryLen postHandleLen basePC : ℕ) :
    (stage1AbortPhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w extraEntryLen postHandleLen basePC).length = 3 := rfl

theorem stage1AbortPhaseDispPCs_bounds {r_A : ℕ} (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen w extraEntryLen postHandleLen midGuardLen basePC : ℕ) :
    ∀ t ∈ stage1AbortPhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w extraEntryLen postHandleLen basePC,
      basePC ≤ t ∧ t ≤ basePC + stage1AbortCodeLen r_A j R hr₀ subCodeLen w extraEntryLen postHandleLen midGuardLen := by
  intro t ht
  let initUnitOff := subCodeLen + (4 + extraEntryLen) + stageInCodeLen w (.constBits [])
  let handleUnitOff := initUnitOff + stageUnitLen2 r_A j hr₀ R.initP + 1 + 51
  let finUnitOff := handleUnitOff + stageUnitLen2 r_A j hr₀ R.handleP + postHandleLen + 9
  have hD0 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + initUnitOff) R.initP
  have hD1 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + handleUnitOff) R.handleP
  have hD2 := relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ (basePC + finUnitOff) R.finishP
  simp only [stage1AbortPhaseDispPCs, List.mem_cons, List.not_mem_nil, or_false] at ht
  unfold stage1AbortCodeLen stage1AbortRawBridgeOff
  dsimp only [initUnitOff, handleUnitOff, finUnitOff] at hD0 hD1 hD2 ht ⊢
  rcases ht with rfl | rfl | rfl <;> omega

theorem stage1AbortMkCode_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (qTot cnt0 cnt1 : ℕ)
    (extraEntry : RAMProgram (linkRegs rChain r_A)) (extraEntryLen : ℕ) (hExLen : extraEntry.length = extraEntryLen)
    (postHandle : (abortPC subQRetPC : ℕ) → RAMProgram (linkRegs rChain r_A)) (postHandleLen : ℕ)
    (hPHLen : ∀ a r, (postHandle a r).length = postHandleLen)
    (midGuard : (guardPC abortPC rawBridgePC : ℕ) → RAMProgram (linkRegs rChain r_A)) (midGuardLen : ℕ)
    (hMGLen : ∀ g a r, (midGuard g a r).length = midGuardLen)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    (stage1AbortMkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
      R hr₀ qTot cnt0 cnt1 extraEntry extraEntryLen postHandle postHandleLen midGuard midGuardLen
      basePC qUpPC hDonePC midPrimPC faultPC).length =
      stage1AbortCodeLen r_A j R hr₀ subCodeLen w extraEntryLen postHandleLen midGuardLen := by
  unfold stage1AbortMkCode stage1AbortCodeLen stage1AbortRawBridgeOff
  simp only [List.length_append, hSubLen, hExLen, hPHLen, hMGLen, stageInCode_length,
    relocCallUnit2_stage_length, bhKindGuardCode_length, loadGQWordsAtStageBankCode_length,
    extractBoolBitCode_length, loadBoolForStageCode_length, abortExitCode_length,
    stagePhaseRouterCode_length, stageRawQBridgeAndRetCode_length, List.length_cons, List.length_nil]
  omega

theorem stage1AbortMkCode_progs {r_A : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (qTot cnt0 cnt1 : ℕ)
    (extraEntry : RAMProgram (linkRegs rChain r_A)) (extraEntryLen : ℕ) (hExLen : extraEntry.length = extraEntryLen)
    (postHandle : (abortPC subQRetPC : ℕ) → RAMProgram (linkRegs rChain r_A)) (postHandleLen : ℕ)
    (hPHLen : ∀ a r, (postHandle a r).length = postHandleLen)
    (midGuard : (guardPC abortPC rawBridgePC : ℕ) → RAMProgram (linkRegs rChain r_A)) (midGuardLen : ℕ)
    (hMGLen : ∀ g a r, (midGuard g a r).length = midGuardLen)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hProg : ProgAt p basePC
      (stage1AbortMkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ qTot cnt0 cnt1 extraEntry extraEntryLen postHandle postHandleLen midGuard midGuardLen
        basePC qUpPC hDonePC midPrimPC faultPC)) :
    let entryOff := subCodeLen
    let initUnitOff := entryOff + (4 + extraEntryLen) + stageInCodeLen w (.constBits [])
    let uInit := stageUnitLen2 r_A j hr₀ R.initP
    let passAOff := initUnitOff + uInit
    let handleEntryOff := passAOff + 1
    let handleUnitOff := handleEntryOff + 51
    let uHandle := stageUnitLen2 r_A j hr₀ R.handleP
    let postHandleOff := handleUnitOff + uHandle
    let childHaltOff := postHandleOff + postHandleLen
    let finUnitOff := childHaltOff + 9
    let uFin := stageUnitLen2 r_A j hr₀ R.finishP
    let abortExitOff := finUnitOff + uFin
    let initRouterOff := abortExitOff + 3
    let handleRouterOff := initRouterOff + 6
    let finRouterOff := handleRouterOff + 6
    let midGuardOff := finRouterOff + 6
    let rawBridgeOff := midGuardOff + midGuardLen
    let phaseDispPCs := stage1AbortPhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w extraEntryLen postHandleLen basePC
    ProgAt p basePC
      (subMkCode basePC (basePC + handleEntryOff) (basePC + childHaltOff) midPrimPC faultPC) ∧
    (ProgAt p (basePC + entryOff)
        [ .const (sFuel1 j) qTot, .const (sFuel2 j) cnt0, .const (sMode j) cnt1, .const (sBank j) (stageBank w j) ] ∧
      ProgAt p (basePC + entryOff + 4) extraEntry ∧
      ProgAt p (basePC + entryOff + (4 + extraEntryLen))
        (stageInCode w slotWords j.val (stageBank w j) (basePC + entryOff + (4 + extraEntryLen)) (.constBits []))) ∧
    ProgAt p (basePC + initUnitOff)
      (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
        (basePC + initUnitOff) (basePC + initRouterOff) (basePC + passAOff) faultPC R.initP) ∧
    ProgAt p (basePC + passAOff) [ .jump (basePC + subEntryOff) ] ∧
    ProgAt p (basePC + handleEntryOff)
      ([ .branch (.eq (sFuel1 j) regZero) (basePC + abortExitOff),
         .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
        bhKindGuardCode j (basePC + handleEntryOff + 2) (basePC + abortExitOff) ++
        loadGQWordsAtStageBankCode w j (basePC + handleEntryOff + 12)) ∧
    ProgAt p (basePC + handleUnitOff)
      (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
        (basePC + handleUnitOff) (basePC + handleRouterOff) (basePC + postHandleOff) faultPC R.handleP) ∧
    ProgAt p (basePC + postHandleOff) (postHandle (basePC + abortExitOff) (basePC + subQRetOff)) ∧
    ProgAt p (basePC + childHaltOff)
      (extractBoolBitCode (sBit j) (basePC + childHaltOff) ++ loadBoolForStageCode w j) ∧
    ProgAt p (basePC + finUnitOff)
      (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
        (basePC + finUnitOff) (basePC + finRouterOff) hDonePC faultPC R.finishP) ∧
    ProgAt p (basePC + abortExitOff) (abortExitCode hDonePC) ∧
    (ProgAt p (basePC + initRouterOff)
        (stagePhaseRouterCode j 0 (subNumCallers + 0) midPrimPC (basePC + midGuardOff)) ∧
      ProgAt p (basePC + handleRouterOff)
        (stagePhaseRouterCode j 1 (subNumCallers + 1) midPrimPC (basePC + midGuardOff)) ∧
      ProgAt p (basePC + finRouterOff)
        (stagePhaseRouterCode j 2 (subNumCallers + 2) midPrimPC (basePC + midGuardOff))) ∧
    ProgAt p (basePC + midGuardOff)
      (midGuard (basePC + midGuardOff) (basePC + abortExitOff) (basePC + rawBridgeOff)) ∧
    ProgAt p (basePC + rawBridgeOff)
      (stageRawQBridgeAndRetCode w slotWords j (basePC + rawBridgeOff) qUpPC phaseDispPCs faultPC) := by
  dsimp only [stage1AbortMkCode] at hProg
  obtain ⟨h011, p12⟩ := ProgAt.split_append hProg
  obtain ⟨h010, p11⟩ := ProgAt.split_append h011
  obtain ⟨h09, p10⟩ := ProgAt.split_append h010
  obtain ⟨h08, p9⟩ := ProgAt.split_append h09
  obtain ⟨h07, p8⟩ := ProgAt.split_append h08
  obtain ⟨h06, p7⟩ := ProgAt.split_append h07
  obtain ⟨h05, p6⟩ := ProgAt.split_append h06
  obtain ⟨h04, p5⟩ := ProgAt.split_append h05
  obtain ⟨h03, p4⟩ := ProgAt.split_append h04
  obtain ⟨h02, p3⟩ := ProgAt.split_append h03
  obtain ⟨h01, p2⟩ := ProgAt.split_append h02
  obtain ⟨p0, p1⟩ := ProgAt.split_append h01
  simp only [List.length_append, hSubLen, hExLen, hPHLen, hMGLen, stageInCode_length,
    relocCallUnit2_stage_length, bhKindGuardCode_length, loadGQWordsAtStageBankCode_length,
    extractBoolBitCode_length, loadBoolForStageCode_length, abortExitCode_length,
    stagePhaseRouterCode_length, List.length_cons, List.length_nil] at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  obtain ⟨p1a, p1si⟩ := ProgAt.split_append p1
  obtain ⟨p1ctrl, p1ex⟩ := ProgAt.split_append p1a
  simp only [List.length_append, hExLen, List.length_cons, List.length_nil] at p1ex p1si
  obtain ⟨p10a, p10c⟩ := ProgAt.split_append p10
  obtain ⟨p100, p101⟩ := ProgAt.split_append p10a
  simp only [List.length_append, stagePhaseRouterCode_length] at p101 p10c
  refine ⟨p0, ⟨p1ctrl, p1ex, by convert p1si using 1⟩,
    by convert p2 using 1; omega, by convert p3 using 1; omega,
    by convert p4 using 1; omega, by convert p5 using 1; omega,
    by convert p6 using 1; omega, by convert p7 using 1; omega,
    by convert p8 using 1; omega, by convert p9 using 1; omega,
    ⟨by convert p100 using 1; omega, by convert p101 using 1; omega, by convert p10c using 1; omega⟩,
    by convert p11 using 1; omega, ?_⟩
  have hDispEq : [ relocCallDispPC2 (basePC + (subCodeLen + (4 + extraEntryLen) + stageInCodeLen w (.constBits []))) R.initP,
      relocCallDispPC2 (basePC + (subCodeLen + (4 + extraEntryLen) + stageInCodeLen w (.constBits []) + stageUnitLen2 r_A j hr₀ R.initP + 1 + 51)) R.handleP,
      relocCallDispPC2 (basePC + (subCodeLen + (4 + extraEntryLen) + stageInCodeLen w (.constBits []) + stageUnitLen2 r_A j hr₀ R.initP + 1 + 51 + stageUnitLen2 r_A j hr₀ R.handleP + postHandleLen + 9)) R.finishP ] =
      stage1AbortPhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w extraEntryLen postHandleLen basePC := rfl
  rw [← hDispEq]; convert p12 using 1; omega

theorem stage1AbortMkCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (hSubAllowed : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      tgtOK qUpPC → tgtOK hDonePC → tgtOK midPrimPC → tgtOK faultPC →
      (∀ t, basePC ≤ t → tgtOK t) →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (subMkCode basePC qUpPC hDonePC midPrimPC faultPC))
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (qTot cnt0 cnt1 : ℕ)
    (extraEntry : RAMProgram (linkRegs rChain r_A)) (extraEntryLen : ℕ)
    (hExAllowed : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK extraEntry)
    (postHandle : (abortPC subQRetPC : ℕ) → RAMProgram (linkRegs rChain r_A)) (postHandleLen : ℕ)
    (hPHAllowed : ∀ ab ret, tgtOK ab → tgtOK ret →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK (postHandle ab ret))
    (midGuard : (guardPC abortPC rawBridgePC : ℕ) → RAMProgram (linkRegs rChain r_A)) (midGuardLen : ℕ)
    (hMGAllowed : ∀ gPC ab rbPC, (∀ t, gPC ≤ t → tgtOK t) → tgtOK ab → tgtOK rbPC →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK (midGuard gPC ab rbPC))
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hHD : tgtOK hDonePC) (hMid : tgtOK midPrimPC) (hFlt : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (stage1AbortMkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ qTot cnt0 cnt1 extraEntry extraEntryLen postHandle postHandleLen midGuard midGuardLen
        basePC qUpPC hDonePC midPrimPC faultPC) := by
  have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pF2 : isProtectedCapReg (sFuel2 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pMd : isProtectedCapReg (sMode (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pBk : isProtectedCapReg (sBank (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  dsimp only [stage1AbortMkCode]
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_
  · exact hSubAllowed basePC _ _ midPrimPC faultPC (hGe _ (by omega)) (hGe _ (by omega)) hMid hFlt hGe
  · exact progAllowed_append (progAllowed_append (by simp [ProgAllowed, InstrAllowed, pF1, pF2, pMd, pBk]) hExAllowed)
      (stageInCode_progAllowed w slotWords j.val (stageBank w j) _ (.constBits []) (fun t ht _ => hGe t (by omega)))
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.initP (hGe _ (by omega)) (hGe _ (by omega)) hFlt (fun t ht => hGe t (by omega))
  · intro ins hIns; simp only [List.mem_singleton] at hIns; subst hIns; exact hGe _ (Nat.le_add_right _ _)
  · refine progAllowed_append (progAllowed_append ?_
        (bhKindGuardCode_progAllowed j _ _ (hGe _ (by omega)) (hGe _ (by omega)) (hGe _ (by omega))))
      (loadGQWordsAtStageBankCode_progAllowed w j _ (fun t ht _ => hGe t (by omega)))
    intro ins hIns; simp only [List.mem_cons, List.not_mem_nil, or_false] at hIns
    rcases hIns with rfl | rfl; exact hGe _ (Nat.le_add_right _ _); simp [InstrAllowed, pF1]
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.handleP (hGe _ (by omega)) (hGe _ (by omega)) hFlt (fun t ht => hGe t (by omega))
  · exact hPHAllowed _ _ (hGe _ (by omega)) (hGe _ (by omega))
  · exact progAllowed_append (extractBoolBitCode_progAllowed (sBit j) _ (by simp [pBit]) (hGe _ (by omega)))
      (loadBoolForStageCode_progAllowed w j)
  · exact relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ R.finishP (hGe _ (by omega)) hHD hFlt (fun t ht => hGe t (by omega))
  · exact abortExitCode_progAllowed hDonePC hHD
  · exact progAllowed_append
      (progAllowed_append
        (stagePhaseRouterCode_progAllowed j 0 _ midPrimPC _ hMid (hGe _ (by omega)))
        (stagePhaseRouterCode_progAllowed j 1 _ midPrimPC _ hMid (hGe _ (by omega))))
      (stagePhaseRouterCode_progAllowed j 2 _ midPrimPC _ hMid (hGe _ (by omega)))
  · exact hMGAllowed _ _ _ (fun t ht => hGe t (by omega)) (hGe _ (by omega)) (hGe _ (by omega))
  · exact stageRawQBridgeAndRetCode_progAllowed w slotWords j _ qUpPC _ faultPC hQUp hFlt
      (fun t ht => hGe t (stage1AbortPhaseDispPCs_bounds j R hr₀ subCodeLen w extraEntryLen postHandleLen midGuardLen basePC t ht).1)
      (fun t ht _ => hGe t (by omega))

theorem stage1AbortMkCode_instrBits_le {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (subCodeLen subEntryOff subQRetOff subNumCallers subBits : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (hSubEntry : subEntryOff ≤ subCodeLen) (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubCallers : subNumCallers + 3 < immCapC)
    (hSubBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + subCodeLen + 10 < immCapC →
      qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
      ((subMkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ subBits)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (qTot cnt0 cnt1 : ℕ)
    (hQSmall : qTot < immCapC) (hC0Small : cnt0 < immCapC) (hC1Small : cnt1 < immCapC)
    (extraEntry : RAMProgram (linkRegs rChain r_A)) (extraEntryLen : ℕ)
    (hExLen : extraEntry.length = extraEntryLen) (hExSmall : ProgSmallC extraEntry)
    (postHandle : (abortPC subQRetPC : ℕ) → RAMProgram (linkRegs rChain r_A)) (postHandleLen : ℕ)
    (hPHLen : ∀ a r, (postHandle a r).length = postHandleLen)
    (hPHSmall : ∀ a r, a < immCapC → r < immCapC → ProgSmallC (postHandle a r))
    (midGuard : (guardPC abortPC rawBridgePC : ℕ) → RAMProgram (linkRegs rChain r_A)) (midGuardLen : ℕ)
    (hMGLen : ∀ g a r, (midGuard g a r).length = midGuardLen)
    (hMGSmall : ∀ g a r, g + midGuardLen < immCapC → a < immCapC → r < immCapC → ProgSmallC (midGuard g a r))
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + stage1AbortCodeLen r_A j R hr₀ subCodeLen w extraEntryLen postHandleLen midGuardLen + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC) (hMid : midPrimPC < immCapC) (hFlt : faultPC < immCapC) :
    ((stage1AbortMkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
      R hr₀ qTot cnt0 cnt1 extraEntry extraEntryLen postHandle postHandleLen midGuard midGuardLen
      basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤
      subBits + relocTransducer1BitsTight R + 128000 + 500 * (extraEntryLen + postHandleLen + midGuardLen) := by
  have hj8 := j.isLt
  have hStageInLen : stageInCodeLen w (.constBits []) = 4 := by simp [stageInCodeLen, packBits_nil]
  have hBankImm : stageBank w j + bankSz w < immCapC := by
    unfold stageBank
    have hEq : (4 + j.val) * bankSz w + bankSz w = (5 + j.val) * bankSz w := by ring
    rw [hEq]; exact G_geom.bank_lt_immCap (by omega)
  have hBankImm0 : stageBank w j < immCapC := by
    have := Nat.two_pow_pos (w - 4); unfold bankSz at hBankImm; omega
  have hBSzImm : bankSz w < immCapC := by
    have := G_geom.bank_lt_immCap (k := 1) (by decide); simpa using this
  have hEnd' : basePC + (subCodeLen + (4 + extraEntryLen) + 4 + stageUnitLen2 r_A j hr₀ R.initP +
        1 + 51 + stageUnitLen2 r_A j hr₀ R.handleP + postHandleLen + 9 +
        stageUnitLen2 r_A j hr₀ R.finishP + 3 + 18 + midGuardLen + 158) + 10 < immCapC := by
    unfold stage1AbortCodeLen stage1AbortRawBridgeOff at hEnd; rw [hStageInLen] at hEnd; exact hEnd
  let entryOff := subCodeLen
  let initUnitOff := entryOff + (4 + extraEntryLen) + stageInCodeLen w (.constBits [])
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + 1
  let handleUnitOff := handleEntryOff + 51
  let uHandle := stageUnitLen2 r_A j hr₀ R.handleP
  let postHandleOff := handleUnitOff + uHandle
  let childHaltOff := postHandleOff + postHandleLen
  let finUnitOff := childHaltOff + 9
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP
  let abortExitOff := finUnitOff + uFin
  let initRouterOff := abortExitOff + 3
  let handleRouterOff := initRouterOff + 6
  let finRouterOff := handleRouterOff + 6
  let midGuardOff := finRouterOff + 6
  let rawBridgeOff := midGuardOff + midGuardLen
  let phaseDispPCs :=
    [ relocCallDispPC2 (basePC + initUnitOff) R.initP,
      relocCallDispPC2 (basePC + handleUnitOff) R.handleP,
      relocCallDispPC2 (basePC + finUnitOff) R.finishP ]
  have hSub := hSubBits basePC (basePC + handleEntryOff) (basePC + childHaltOff) midPrimPC faultPC
    (by omega) (by omega) (by omega) hMid hFlt
  have hUInit := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + initUnitOff) (basePC + initRouterOff) (basePC + passAOff) faultPC R.initP
    (fun _ => regSmall_fR_chain _) (regSmall_fR_chain _) hBankImm0 hBSzImm
    (by rw [relocCallUnit2_stage_length]; omega) (by omega) (by omega) hFlt
  have hUHandle := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + handleUnitOff) (basePC + handleRouterOff) (basePC + postHandleOff) faultPC R.handleP
    (fun _ => regSmall_fR_chain _) (regSmall_fR_chain _) hBankImm0 hBSzImm
    (by rw [relocCallUnit2_stage_length]; omega) (by omega) (by omega) hFlt
  have hUFin := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) (basePC + finUnitOff) (basePC + finRouterOff) hDonePC faultPC R.finishP
    (fun _ => regSmall_fR_chain _) (regSmall_fR_chain _) hBankImm0 hBSzImm
    (by rw [relocCallUnit2_stage_length]; omega) (by omega) hHD hFlt
  have hDispSmall : ∀ t ∈ phaseDispPCs, t < immCapC := fun t ht =>
    lt_of_le_of_lt (stage1AbortPhaseDispPCs_bounds j R hr₀ subCodeLen w extraEntryLen postHandleLen midGuardLen basePC t ht).2 (by omega)
  have hSmallEntry : ProgSmallC
      (([ .const (sFuel1 (r_A := r_A) j) qTot, .const (sFuel2 j) cnt0, .const (sMode j) cnt1,
          .const (sBank j) (stageBank w j) ] ++ extraEntry) ++
        stageInCode w slotWords j.val (stageBank w j) (basePC + entryOff + (4 + extraEntryLen)) (.constBits [])) := by
    refine progSmallC_append (progSmallC_append ?_ hExSmall)
      (stageInCode_progSmallC G_geom (by omega) (.constBits []) hBankImm
        (by rw [stageInCode_length, hStageInLen]; omega)
        ⟨by unfold immCapC; decide, by simp [packBits_nil]; exact Nat.two_pow_pos (w - 4)⟩)
    have hRF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
    have hRF2 : RegSmall (sFuel2 (r_A := r_A) j) = true := regSmall_fR_chain _
    have hRMd : RegSmall (sMode (r_A := r_A) j) = true := regSmall_fR_chain _
    have hRBk : RegSmall (sBank (r_A := r_A) j) = true := regSmall_fR_chain _
    simp [ProgSmallC, InstrSmallC, hRF1, hRF2, hRMd, hRBk, hQSmall, hC0Small, hC1Small, hBankImm0]
  have hSmallHE : ProgSmallC
      ([ .branch (.eq (sFuel1 (r_A := r_A) j) regZero) (basePC + abortExitOff),
         .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
       bhKindGuardCode j (basePC + handleEntryOff + 2) (basePC + abortExitOff) ++
       loadGQWordsAtStageBankCode w j (basePC + handleEntryOff + 12)) := by
    refine progSmallC_append (progSmallC_append ?_ (bhKindGuardCode_progSmallC j _ _ (by omega) (by omega)))
      (loadGQWordsAtStageBankCode_progSmallC (slotWords := slotWords) j _ G_geom (by omega))
    have hRF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
    have hR0 : RegSmall (regZero (r_R := rChain) (r_A := r_A)) = true := rfl
    have hR1 : RegSmall (regOne (r_R := rChain) (r_A := r_A)) = true := rfl
    simp [ProgSmallC, InstrSmallC, hRF1, hR0, hR1]; omega
  have hSmallPA : ProgSmallC ([ RAMInstr.jump (basePC + subEntryOff) ] : RAMProgram (linkRegs rChain r_A)) := by
    simp [ProgSmallC, InstrSmallC]; omega
  have hSmallPH := hPHSmall (basePC + abortExitOff) (basePC + subQRetOff) (by omega) (by omega)
  have hSmallCH : ProgSmallC
      (extractBoolBitCode (r_R := rChain) (r_A := r_A) (sBit j) (basePC + childHaltOff) ++ loadBoolForStageCode w j) :=
    progSmallC_append (extractBoolBitCode_progSmallC (sBit j) _ (regSmall_fR_chain _) (by omega))
      (loadBoolForStageCode_progSmallC (slotWords := slotWords) j G_geom)
  have hSmallAb := abortExitCode_progSmallC (r_A := r_A) hDonePC hHD
  have hSmallRt : ProgSmallC
      (stagePhaseRouterCode (r_A := r_A) j 0 (subNumCallers + 0) midPrimPC (basePC + midGuardOff) ++
       stagePhaseRouterCode j 1 (subNumCallers + 1) midPrimPC (basePC + midGuardOff) ++
       stagePhaseRouterCode j 2 (subNumCallers + 2) midPrimPC (basePC + midGuardOff)) :=
    progSmallC_append (progSmallC_append
      (stagePhaseRouterCode_progSmallC j 0 _ midPrimPC _ (by unfold immCapC; decide) (by omega) hMid (by omega))
      (stagePhaseRouterCode_progSmallC j 1 _ midPrimPC _ (by unfold immCapC; decide) (by omega) hMid (by omega)))
      (stagePhaseRouterCode_progSmallC j 2 _ midPrimPC _ (by unfold immCapC; decide) (by omega) hMid (by omega))
  have hSmallMG := hMGSmall (basePC + midGuardOff) (basePC + abortExitOff) (basePC + rawBridgeOff)
    (by omega) (by omega) (by omega)
  have hSmallRB := stageRawQBridgeAndRetCode_progSmallC (r_A := r_A) j
    (basePC + rawBridgeOff) qUpPC phaseDispPCs faultPC G_geom
    (by simp [phaseDispPCs]; omega) hQUp hFlt (by simp [phaseDispPCs]; unfold immCapC; decide) hDispSmall
  have b1 := ramInstrBits_sum_le_of_progSmallC hSmallEntry
  have b2 := ramInstrBits_sum_le_of_progSmallC hSmallPA
  have b3 := ramInstrBits_sum_le_of_progSmallC hSmallHE
  have b4 := ramInstrBits_sum_le_of_progSmallC hSmallPH
  have b5 := ramInstrBits_sum_le_of_progSmallC hSmallCH
  have b6 := ramInstrBits_sum_le_of_progSmallC hSmallAb
  have b7 := ramInstrBits_sum_le_of_progSmallC hSmallRt
  have b8 := ramInstrBits_sum_le_of_progSmallC hSmallMG
  have b9 := ramInstrBits_sum_le_of_progSmallC hSmallRB
  simp only [List.length_append, hExLen, hPHLen, hMGLen, stageInCode_length, bhKindGuardCode_length,
    loadGQWordsAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length,
    abortExitCode_length, stagePhaseRouterCode_length, stageRawQBridgeAndRetCode_length,
    List.length_cons, List.length_nil] at b1 b2 b3 b4 b5 b6 b7 b8 b9
  rw [hStageInLen] at b1
  simp only [List.map_append, List.sum_append] at b1 b3 b5 b7
  dsimp only [entryOff, initUnitOff, uInit, passAOff, handleEntryOff, handleUnitOff, uHandle,
    postHandleOff, childHaltOff, finUnitOff, uFin, abortExitOff, initRouterOff, handleRouterOff,
    finRouterOff, midGuardOff, rawBridgeOff, phaseDispPCs] at hSub hUInit hUHandle hUFin b1 b2 b3 b4 b5 b6 b7 b8 b9
  simp only [List.length_cons, List.length_nil] at b9
  dsimp only [stage1AbortMkCode]
  simp only [List.map_append, List.sum_append]
  unfold relocTransducer1BitsTight
  omega

end SharedGuards

/-! ## §2. Generic 2-Kind Abort-Capable 1-Stage Coroutine (`kiInner_step1_adapt`) -/

section GenericAdaptStep

abbrev adaptMkCode {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (qTot cnt0 cnt1 nAns_in : ℕ) :=
  stage1AbortMkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
    R hr₀ qTot cnt0 cnt1 [] 0 (postLenGuardCode nAns_in) 3 (fun _ _ _ => []) 0

abbrev adaptRawBridgeOff (r_A : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen w : ℕ) : ℕ :=
  stage1AbortRawBridgeOff r_A j R hr₀ subCodeLen w 0 3 0

abbrev adaptCodeLen (r_A : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen w : ℕ) : ℕ :=
  stage1AbortCodeLen r_A j R hr₀ subCodeLen w 0 3 0

abbrev adaptPhaseDispPCs {r_A : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen w basePC : ℕ) : List ℕ :=
  stage1AbortPhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w 0 3 basePC

/-- Semantic 2-kind abort-capable handle loop matching `adaptMkCode` branch-for-branch. -/
@[expose] def adaptLoop {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιT : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In : Type}
    (w : ℕ) (ans_in : G_in.Domain → ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2)
    (fuel c0 c1 : ℕ) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool → RAMSnapshot R.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool
  | .pure b, snap =>
      evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin snap
        (ws.cAOut.encode b) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  | .queryBind (.inl u) cont, snap =>
      (liftM ((unifSpec + (MPrimGA ℓ Pt + G_out)).query (.inl u)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) (unifSpec.Range u)) >>=
      fun r => adaptLoop w ans_in R ws kindOf fuel c0 c1 (cont r) snap
  | .queryBind (.inr (.inl mpq)) cont, snap =>
      (liftM ((unifSpec + (MPrimGA ℓ Pt + G_out)).query (.inr (.inl mpq))) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) ((MPrimGA ℓ Pt).Range mpq)) >>=
      fun a => adaptLoop w ans_in R ws kindOf fuel c0 c1 (cont a) snap
  | .queryBind (.inr (.inr gq)) cont, snap =>
      match fuel with
      | 0 => pure false
      | fuel' + 1 =>
          if (if kindOf gq = 1 then c1 else c0) = 0 then pure false
          else
            let c0' := if kindOf gq = 1 then c0 else c0 - 1
            let c1' := if kindOf gq = 1 then c1 - 1 else c1
            evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
              (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq) >>=
            fun (outBits, snap') =>
              if outBits.length ≤ ans_in gq then
                adaptLoop w ans_in R ws kindOf fuel' c0' c1'
                  (cont (ws.game.decR gq outBits)) snap'
              else pure false

/-- Top-level semantic evaluation for `kiInner_step1_adapt`. -/
@[expose] def adaptEval {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιT : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In : Type}
    (w : ℕ) (ans_in : G_in.Domain → ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2)
    (xIn : In) (qTot cnt0 cnt1 : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool :=
  evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.initP R.tInit
    (RAMSnapshot.empty R.r) (ws.cIn.encode xIn) >>=
  fun (_, snap₀) => adaptLoop w ans_in R ws kindOf qTot cnt0 cnt1 oa snap₀

@[expose] def adaptTailFin {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιT : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    {In : Type} {r₀ : ℕ}
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool) :
    (List Bool × RAMSnapshot r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool :=
  fun (outBits, _) => pure (ws.cOut.decodeOut outBits)

@[expose] def adaptTailAfterInit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιT : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In : Type}
    (w : ℕ) (ans_in : G_in.Domain → ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2) (qTot cnt0 cnt1 : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool) :
    (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool :=
  fun (_, snap₀) => adaptLoop w ans_in R ws kindOf qTot cnt0 cnt1 oa snap₀

@[expose] def adaptTailAfterHandle {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιT : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In : Type}
    (w : ℕ) (ans_in : G_in.Domain → ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2)
    (fuel' c0' c1' : ℕ) (gq : G_in.Domain)
    (mx : G_in.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool) :
    (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool :=
  fun (outBits, snap') =>
    if outBits.length ≤ ans_in gq then
      adaptLoop w ans_in R ws kindOf fuel' c0' c1' (mx (ws.game.decR gq outBits)) snap'
    else pure false

/-- Specification for wrapping a 2-kind abort-capable 1-stage transducer `R` (`Q_init = Q_fin = 0`,
`Q_step = ⟨0, 1, 0, 0⟩`, `inMode = .constBits []`, `paMode = .unitAIn`) around `sub`. -/
structure KiStep1AdaptSpec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (n_in nAns_in : ℕ) (ans_in : G_in.Domain → ℕ)
    (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ)
    {In : Type} {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (xIn : In) (kindOf : G_in.Domain → Fin 2)
    (qTot cnt0 cnt1 : ℕ)
    (Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop) : Prop where
  hLawPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hLawOut : LawfulBitCodec G_out.Domain
  hInEnc : ws.cIn.encode xIn = []
  hAOutEnc : ∀ b : Bool, ws.cAOut.encode b = [b]
  hOutDec : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault false bs
  hGameEnc : ∀ gq : G_in.Domain, ws.game.encQ gq = BitCodec.encode gq
  hSubAInLen : sub.aInLen = 0
  hMask : ∀ (mem : ℕ → ℕ) (addr len : ℕ) (gq : G_in.Domain),
    unpackWords w mem addr len = BitCodec.encode gq →
    (mem addr &&& 4095 = 860 ↔ decide (kindOf gq = 1) = true)
  hSlotIn : wordsFor w n_in ≤ slotWords
  hFitIn : Fits w n_in
  hAnsInLe : ∀ gq : G_in.Domain, ans_in gq ≤ nAns_in
  hFitNAnsIn : Fits w nAns_in
  hNAnsInSmall : nAns_in < immCapC
  hSlotOut : wordsFor w n_out ≤ slotWords
  hAnsOutLe : ∀ gq : G_out.Domain, (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out
  hFitTotOut : Fits w (n_out + nAns_out + 1)
  hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w
  hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
    initP0 m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) →
    initP0 m₂ r₂
  hSitesInit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesHandle : (advQuerySitesAux 0 R.handleP).length < 2 ^ w
  hSitesFin : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hTInitBank : R.tInit ≤ bankSz w
  hwTInit : w * R.tInit < 2 ^ w
  hTStepBank : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in →
    (if kindOf gq = 1 then 0 < cnt1 else 0 < cnt0) →
    stepFuel w R.tStep R.tStepK ws.game gq ≤ bankSz w
  hwTStep : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in →
    (if kindOf gq = 1 then 0 < cnt1 else 0 < cnt0) →
    w * stepFuel w R.tStep R.tStepK ws.game gq < 2 ^ w
  hTFinBank : R.tFin ≤ bankSz w
  hwTFin : w * R.tFin < 2 ^ w
  hStepFuelK : ∀ (gq : G_in.Domain), (BitCodec.encode gq).length ≤ n_in →
    stepFuel w R.tStep R.tStepK ws.game gq ≤
      R.tStepK.getD (kindOf gq).val 0 + ramKindIO w n_in
  hQFit : Fits w qTot
  hQSmall : qTot < immCapC
  hC0Fit : Fits w cnt0
  hC0Small : cnt0 < immCapC
  hC1Fit : Fits w cnt1
  hC1Small : cnt1 < immCapC
  hInit :
    RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w R.initP R.tInit 0 (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
      (fun _ snap₀ => Inv qTot cnt0 cnt1 snap₀)
      (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
      (stageQBufOKWhere (MPrimGA ℓ Pt) G_out n_out (fun _ => True)) R.initP R.tInit
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (RAMSnapshot.empty R.r) [] ∧
    StagePhaseQBound (MPrimGA ℓ Pt) G_out w (mprimAnsBudget ℓ) ansG_out R.initP R.tInit
      ⟨0, 0, 0, 0⟩ (RAMSnapshot.empty R.r) []
  hStep : ∀ (fuel' c0 c1 : ℕ) (snap : RAMSnapshot R.r),
    Inv (fuel' + 1) c0 c1 snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in →
    (if kindOf gq = 1 then 0 < c1 else 0 < c0) →
      let T_g := stepFuel w R.tStep R.tStepK ws.game gq
      let c0' := if kindOf gq = 1 then c0 else c0 - 1
      let c1' := if kindOf gq = 1 then c1 - 1 else c1
      RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w R.handleP T_g 1 (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun outBits snap' =>
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧
          outBits.length ≤ ans_in gq ∧
          Inv fuel' c0' c1' snap')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
        (stageQBufOKWhere (MPrimGA ℓ Pt) G_out n_out (fun _ => True)) R.handleP T_g
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) snap (BitCodec.encode gq) ∧
      StagePhaseQBound (MPrimGA ℓ Pt) G_out w (mprimAnsBudget ℓ) ansG_out R.handleP T_g
        ⟨0, 1, 0, 0⟩ snap (BitCodec.encode gq)
  hFin : ∀ (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r),
    Inv fuel c0 c1 snap →
    ∀ b : Bool,
      RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w R.finishP R.tFin 0 (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ _ => True) snap [b] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
        (stageQBufOKWhere (MPrimGA ℓ Pt) G_out n_out (fun _ => True)) R.finishP R.tFin
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) snap [b] ∧
      StagePhaseQBound (MPrimGA ℓ Pt) G_out w (mprimAnsBudget ℓ) ansG_out R.finishP R.tFin
        ⟨0, 0, 0, 0⟩ snap [b]

/-- Split-aware remaining step-time budget for `adaptLoop`. -/
@[expose] def adaptRemStepTime (w subNumCallers n_in n_out nAns_out : ℕ)
    (R : OracleRAMTransducer) (fuel c0 c1 : ℕ) : ℕ :=
  let k0 := R.tStepK.getD 0 0 + ramKindIO w n_in
  let k1 := R.tStepK.getD 1 0 + ramKindIO w n_in
  let perQGlue := n_in + 21 * w + stageGameQueryGlue w subNumCallers n_out nAns_out + 60
  min (fuel * (2 * R.tStep)) (c0 * (2 * k0) + c1 * (2 * k1)) + fuel * perQGlue

private theorem adaptRemStepTime_step_le (w subNumCallers n_in n_out nAns_out : ℕ)
    (R : OracleRAMTransducer) (fuel' c0 c1 stepF : ℕ) (isK1 : Bool)
    (hUnif : stepF ≤ R.tStep)
    (hK : stepF ≤ R.tStepK.getD (if isK1 then 1 else 0) 0 + ramKindIO w n_in)
    (hPos : if isK1 then 0 < c1 else 0 < c0) :
    let c0' := if isK1 then c0 else c0 - 1
    let c1' := if isK1 then c1 - 1 else c1
    (n_in + 21 * w + 40) + stagePhaseCost w subNumCallers n_out nAns_out stepF ⟨0, 1, 0, 0⟩ +
      adaptRemStepTime w subNumCallers n_in n_out nAns_out R fuel' c0' c1' ≤
      adaptRemStepTime w subNumCallers n_in n_out nAns_out R (fuel' + 1) c0 c1 := by
  dsimp only [adaptRemStepTime, stagePhaseCost]
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.add_zero]
  set k0 := R.tStepK.getD 0 0 + ramKindIO w n_in
  set k1 := R.tStepK.getD 1 0 + ramKindIO w n_in
  set g := n_in + 21 * w + stageGameQueryGlue w subNumCallers n_out nAns_out + 60
  have hFuelG : (fuel' + 1) * g = fuel' * g + g := by rw [Nat.add_mul, Nat.one_mul]
  have hFuelT : (fuel' + 1) * (2 * R.tStep) = fuel' * (2 * R.tStep) + 2 * R.tStep := by rw [Nat.add_mul, Nat.one_mul]
  cases isK1 with
  | true =>
      simp only [↓reduceIte] at hK hPos ⊢
      have hMul1 : c1 * (2 * k1) = (c1 - 1) * (2 * k1) + 2 * k1 := by conv_lhs => rw [show c1 = (c1 - 1) + 1 by omega]; rw [Nat.add_mul, Nat.one_mul]
      have hMinLe : 2 * stepF + min (fuel' * (2 * R.tStep)) (c0 * (2 * k0) + (c1 - 1) * (2 * k1)) ≤
          min ((fuel' + 1) * (2 * R.tStep)) (c0 * (2 * k0) + c1 * (2 * k1)) := by
        rw [hFuelT, hMul1]; exact le_min (by have := Nat.min_le_left (fuel' * (2 * R.tStep)) (c0 * (2 * k0) + (c1 - 1) * (2 * k1)); omega)
          (by have := Nat.min_le_right (fuel' * (2 * R.tStep)) (c0 * (2 * k0) + (c1 - 1) * (2 * k1)); omega)
      omega
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hK hPos ⊢
      have hMul0 : c0 * (2 * k0) = (c0 - 1) * (2 * k0) + 2 * k0 := by conv_lhs => rw [show c0 = (c0 - 1) + 1 by omega]; rw [Nat.add_mul, Nat.one_mul]
      have hMinLe : 2 * stepF + min (fuel' * (2 * R.tStep)) ((c0 - 1) * (2 * k0) + c1 * (2 * k1)) ≤
          min ((fuel' + 1) * (2 * R.tStep)) (c0 * (2 * k0) + c1 * (2 * k1)) := by
        rw [hFuelT, hMul0]; exact le_min (by have := Nat.min_le_left (fuel' * (2 * R.tStep)) ((c0 - 1) * (2 * k0) + c1 * (2 * k1)); omega)
          (by have := Nat.min_le_right (fuel' * (2 * R.tStep)) ((c0 - 1) * (2 * k0) + c1 * (2 * k1)); omega)
      omega

/-- CPS child step handler for `kiInner_step1_adapt`. -/
@[expose] def adaptSubStepGame {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (ans_in : G_in.Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    {In : Type} (w : ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2)
    {σ_ext β : Type}
    (stepGame : (wq : G_out.Domain) →
      (G_out.Range wq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool) →
      σ_ext →
      (({ a : G_out.Range wq // ShortAnsAt G_out ansG_out wq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :
    (gq : G_in.Domain) →
      (G_in.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool) →
      ((ℕ × ℕ × ℕ × RAMSnapshot R.r) × σ_ext) →
      (({ a : G_in.Range gq // ShortAnsAt G_in ans_in gq a } →
          ((ℕ × ℕ × ℕ × RAMSnapshot R.r) × σ_ext) →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :=
  fun gq mx st K_sub =>
    match st.1.1 with
    | 0 => K_halt false st.2
    | fuel' + 1 =>
        let c0 := st.1.2.1
        let c1 := st.1.2.2.1
        let snap := st.1.2.2.2
        if (if kindOf gq = 1 then c1 else c0) = 0 then K_halt false st.2
        else
          let c0' := if kindOf gq = 1 then c0 else c0 - 1
          let c1' := if kindOf gq = 1 then c1 - 1 else c1
          kiFold PE.simMPrim
            (fun wq c_w s K => stepGame wq (fun a => c_w a >>=
              adaptTailAfterHandle w ans_in R ws kindOf fuel' c0' c1' gq mx) s K)
            (fun (outBits, snap') st' =>
              if hSh : ShortAnsAt G_in ans_in gq (ws.game.decR gq outBits) ∧
                  outBits.length ≤ ans_in gq then
                K_sub ⟨ws.game.decR gq outBits, hSh.1⟩ ((fuel', c0', c1', snap'), st')
              else K_halt false st')
            (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
              (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq))
            st.2

private theorem adaptLoop_short {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {n_in nAns_in : ℕ} {ans_in : G_in.Domain → ℕ} {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ}
    {In : Type} {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool}
    {xIn : In} {kindOf : G_in.Domain → Fin 2}
    {qTot cnt0 cnt1 : ℕ} {Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : KiStep1AdaptSpec PE n_in nAns_in ans_in ansG_out n_out nAns_out j G_geom sub R hr₀ ws xIn
      kindOf qTot cnt0 cnt1 Inv)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool)
    (hOA : AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_in (mprimAnsBudget ℓ) ans_in
      n_in (fun _ => True) oa)
    (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r) (hInv : Inv fuel c0 c1 snap) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG_out n_out
      (fun _ => True) (adaptLoop w ans_in R ws kindOf fuel c0 c1 oa snap) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  induction oa generalizing fuel c0 c1 snap with
  | pure b =>
      obtain ⟨hFH, hFC, _⟩ := S.hFin fuel c0 c1 snap hInv b
      dsimp only [adaptLoop]
      rw [S.hAOutEnc b]
      exact allGameQueriesShortWhere_bind
        (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hFH hFC)
        fun _ _ => trivial
  | queryBind q mx ih =>
      rcases q with u | (mpq | gq)
      · exact fun r => ih r (hOA r) fuel c0 c1 snap hInv
      · exact fun a ha => ih a (hOA a ha) fuel c0 c1 snap hInv
      · obtain ⟨_, hGQLen, hNextShort⟩ := hOA
        cases fuel with
        | zero => trivial
        | succ fuel' =>
            unfold adaptLoop
            by_cases hZ : (if kindOf gq = 1 then c1 else c0) = 0
            · simp only [hZ, ↓reduceIte]; trivial
            · simp only [hZ, ↓reduceIte]
              have hPos : if kindOf gq = 1 then 0 < c1 else 0 < c0 := by split_ifs at hZ ⊢ <;> omega
              obtain ⟨hSH, hSC, _⟩ := S.hStep fuel' c0 c1 snap hInv gq hGQLen hPos
              rw [S.hGameEnc gq]
              refine allGameQueriesShortWhere_bind
                (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hSH hSC)
                fun res hRes => ?_
              obtain ⟨hPairEnc, hOutLe, hInvNext⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hSH res hRes
              simp only [hOutLe, ↓reduceIte]
              have hSh := shortAnsAt_of_pair_encode_append (ansG := ans_in) hOutLe hPairEnc
              exact ih _ (hNextShort _ hSh) fuel' _ _ res.2 hInvNext

private theorem adaptLoop_query_game {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιT : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In : Type} (w : ℕ) (ans_in : G_in.Domain → ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2) (fuel' c0 c1 : ℕ) (gq : G_in.Domain)
    (mx : G_in.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool) (snap : RAMSnapshot R.r) :
    adaptLoop w ans_in R ws kindOf (fuel' + 1) c0 c1 (.queryBind (.inr (.inr gq)) mx) snap =
      (if (if kindOf gq = 1 then c1 else c0) = 0 then pure false
      else
        evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq) >>=
        adaptTailAfterHandle w ans_in R ws kindOf fuel'
          (if kindOf gq = 1 then c0 else c0 - 1) (if kindOf gq = 1 then c1 - 1 else c1) gq mx) := by
  unfold adaptLoop adaptTailAfterHandle; rfl

private theorem kiFold_query_game {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ} {α σ β : Type}
    (simMPrim : (mpq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a })
    (stepGame : (gq : G.Domain) →
      (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) →
      σ → (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (gq : G.Domain) (mx : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) (st : σ) :
    kiFold simMPrim stepGame K_halt (.queryBind (.inr (.inr gq)) mx) st =
      stepGame gq mx st (fun ans st' => kiFold simMPrim stepGame K_halt (mx ans.1) st') := rfl

private theorem kiFold_adaptLoop_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {n_in nAns_in : ℕ} {ans_in : G_in.Domain → ℕ} {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ}
    {In : Type} {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool}
    {xIn : In} {kindOf : G_in.Domain → Fin 2}
    {qTot cnt0 cnt1 : ℕ} {Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : KiStep1AdaptSpec PE n_in nAns_in ans_in ansG_out n_out nAns_out j G_geom sub R hr₀ ws xIn
      kindOf qTot cnt0 cnt1 Inv)
    {σ_ext β : Type}
    (stepGame : (wq : G_out.Domain) →
      (G_out.Range wq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool) →
      σ_ext →
      (({ a : G_out.Range wq // ShortAnsAt G_out ansG_out wq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool)
    (hOA : AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_in (mprimAnsBudget ℓ) ans_in
      n_in (fun _ => True) oa)
    (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r) (hInv : Inv fuel c0 c1 snap) (st_e : σ_ext) :
    kiFold PE.simMPrim stepGame K_halt (adaptLoop w ans_in R ws kindOf fuel c0 c1 oa snap) st_e =
      kiFold PE.simMPrim
        (adaptSubStepGame PE ans_in ansG_out w R ws kindOf stepGame K_halt)
        (fun b st₂ =>
          kiFold PE.simMPrim
            (fun wq c_w s K => stepGame wq (fun a => c_w a >>= adaptTailFin ws) s K)
            (fun (outBits, _) st₃ => K_halt (ws.cOut.decodeOut outBits) st₃)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin
              st₂.1.2.2.2 (ws.cAOut.encode b))
            st₂.2)
        oa ((fuel, c0, c1, snap), st_e) := by
  induction oa generalizing fuel c0 c1 snap st_e with
  | pure b =>
      dsimp only [adaptLoop]
      change kiFold PE.simMPrim stepGame K_halt
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin snap
          (ws.cAOut.encode b) >>= adaptTailFin ws) st_e = _
      rw [kiFold_bind]; rfl
  | queryBind q mx ih =>
      rcases q with u | (mpq | gq)
      · change ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
            fun r => kiFold PE.simMPrim stepGame K_halt
              (adaptLoop w ans_in R ws kindOf fuel c0 c1 (mx r) snap) st_e) = _
        exact bind_congr fun r => ih r (hOA r) fuel c0 c1 snap hInv st_e
      · change (PE.simMPrim mpq >>= fun ans =>
            kiFold PE.simMPrim stepGame K_halt
              (adaptLoop w ans_in R ws kindOf fuel c0 c1 (mx ans.1) snap) st_e) = _
        exact bind_congr fun ans => ih ans.1 (hOA ans.1 ans.2) fuel c0 c1 snap hInv st_e
      · obtain ⟨_, hGQLen, hNextShort⟩ := hOA
        cases fuel with
        | zero => rfl
        | succ fuel' =>
            rw [adaptLoop_query_game, kiFold_query_game]
            dsimp only [adaptSubStepGame]
            by_cases hZ : (if kindOf gq = 1 then c1 else c0) = 0
            · simp only [hZ, ↓reduceIte]; rfl
            · simp only [hZ, ↓reduceIte]
              have hPos : if kindOf gq = 1 then 0 < c1 else 0 < c0 := by split_ifs at hZ ⊢ <;> omega
              obtain ⟨hSH, _, _⟩ := S.hStep fuel' c0 c1 snap hInv gq hGQLen hPos
              rw [kiFold_bind]
              refine kiFold_congr_support PE.simMPrim _ _ _ _ (fun ⟨outBits, snap'⟩ hRes st' => ?_) st_e
              rw [S.hGameEnc gq] at hRes
              obtain ⟨hPairEnc, hOutLe, hInvNext⟩ :=
                support_restrictAnsAt_evalRAMPhase_of_halts hSH (outBits, snap') hRes
              dsimp only [adaptTailAfterHandle]
              have hSh := shortAnsAt_of_pair_encode_append (ansG := ans_in) hOutLe hPairEnc
              simp only [hOutLe, hSh, and_self, ↓reduceIte, ↓reduceDIte]
              exact ih _ (hNextShort _ hSh) fuel' _ _ snap' hInvNext st'

/-- Paused context for `kiInner_step1_adapt`, storing zero PCs. -/
inductive AdaptPausedCtx {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} (G_in : OracleSpec ιG) (r₀ : ℕ) (SubCtx : Type) : Type where
  | inInit (pCtx : StagePhasePausedCtx r₀)
  | inHandle (fuel' c0' c1' : ℕ) (gq_in : G_in.Domain)
      (subCont : G_in.Range gq_in → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool)
      (subBRem : ℕ) (subCtx : SubCtx) (pCtx : StagePhasePausedCtx r₀)
  | inFin (pCtx : StagePhasePausedCtx r₀)

/-- Paused invariant for `kiInner_step1_adapt`. -/
@[expose] def adaptPausedInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {n_in : ℕ} {ans_in : G_in.Domain → ℕ} (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ)
    {In : Type} {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2) (qTot cnt0 cnt1 : ℕ)
    (Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (wq : G_out.Domain)
    (cont : G_out.Range wq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (bRem : ℕ)
    (ctx : AdaptPausedCtx (ℓ := ℓ) (Pt := Pt) G_in R.r sub.PausedCtx)
    (c : RAMCfg (linkRegs rChain r_A)) : Prop :=
  let cFin := stagePhaseCost w sub.numCallers n_out nAns_out R.tFin ⟨0, 0, 0, 0⟩
  match ctx with
  | .inInit pCtx =>
      stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out (fun _ => True)
        w slotWords sub.numCallers 0 R.tInit 0 (bankSz w) ⟨0, 0, 0, 0⟩ j hr₀ R.initP
        (fun _ snap₀ => Inv qTot cnt0 cnt1 snap₀)
        (1 + sub.timeBudget + adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 +
          (cFin + 20) + 10)
        (fun c' => InitBelow w initP0 j.val c' ∧ c'.data.regs (sFuel1 j) = qTot ∧
          c'.data.regs (sFuel2 j) = cnt0 ∧ c'.data.regs (sMode j) = cnt1)
        (fun o => adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ()) (ramPhaseToPair o))
        wq cont bRem pCtx c
  | .inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx =>
      fuel' < qTot ∧ c0' ≤ cnt0 ∧ c1' ≤ cnt1 ∧
      (if kindOf gq_in = 1 then c1' < cnt1 else c0' < cnt0) ∧
      (BitCodec.encode gq_in).length ≤ n_in ∧
      stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out (fun _ => True)
        w slotWords sub.numCallers 1 (stepFuel w R.tStep R.tStepK ws.game gq_in)
        1 (bankSz w) ⟨0, 1, 0, 0⟩ j hr₀ R.handleP
        (fun outBits snap' =>
          BitCodec.encode (⟨gq_in, ws.game.decR gq_in outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq_in ++ outBits ∧
          outBits.length ≤ ans_in gq_in ∧
          Inv fuel' c0' c1' snap')
        (3 + subBRem +
          (adaptRemStepTime w sub.numCallers n_in n_out nAns_out R fuel' c0' c1' + (cFin + 20)))
        (fun c' => sub.pausedInv gq_in subCont subBRem subCtx c' ∧
          c'.data.regs (sFuel1 j) = fuel' ∧ c'.data.regs (sFuel2 j) = c0' ∧
          c'.data.regs (sMode j) = c1')
        (fun o => adaptTailAfterHandle w ans_in R ws kindOf fuel' c0' c1' gq_in subCont (ramPhaseToPair o))
        wq cont bRem pCtx c
  | .inFin pCtx =>
      stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out (fun _ => True)
        w slotWords sub.numCallers 2 R.tFin 0 (bankSz w) ⟨0, 0, 0, 0⟩ j hr₀ R.finishP
        (fun _ _ => True) 0 (fun _ => True)
        (fun o => adaptTailFin ws (ramPhaseToPair o))
        wq cont bRem pCtx c

set_option maxHeartbeats 1600000 in
private theorem kiInner_step1_adapt_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {n_in nAns_in : ℕ} {ans_in : G_in.Domain → ℕ} (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ)
    {In : Type} {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (_hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (xIn : In) (kindOf : G_in.Domain → Fin 2)
    (qTot cnt0 cnt1 : ℕ)
    {Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : KiStep1AdaptSpec PE n_in nAns_in ans_in ansG_out n_out nAns_out j G_geom sub R hr₀ ws xIn
      kindOf qTot cnt0 cnt1 Inv)
    {σ_ext β : Type}
    {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ((sub.mkRetTargets basePC ++
          adaptPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC) ++ extraRets)
      faultPC p)
    (hCallerFit : Fits w ((sub.numCallers + 3) + extraRets.length))
    (hProg : ProgAt p basePC
      (adaptMkCode w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode
        R hr₀ qTot cnt0 cnt1 nAns_in basePC qUpPC hDonePC
        (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      parentInv st c₁ →
      (∀ rg, KiSavedAbove (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    (stepGame : (gq : G_out.Domain) →
      (G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool) →
      σ_ext →
      (({ a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hStepGame : KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
      w slotWords maxTime qUpPC (basePC + (adaptRawBridgeOff r_A j R hr₀ sub.codeLen w + 58))
      ansG_out n_out (fun _ => True) (j.val + 1) p Rel_final parentReserve parentInv
      (adaptPausedInv ansG_out n_out nAns_out j sub R hr₀ ws kindOf qTot cnt0 cnt1 Inv) stepGame)
    (hExit : KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime hDonePC (j.val + 1) p Rel_final
      parentReserve parentInv K_halt) :
    (let cInit := stagePhaseCost w sub.numCallers n_out nAns_out R.tInit ⟨0, 0, 0, 0⟩
     let cFin  := stagePhaseCost w sub.numCallers n_out nAns_out R.tFin ⟨0, 0, 0, 0⟩
     let timeB := 4 + stageInStepBound w (.constBits []) + cInit + 1 + sub.timeBudget +
       adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 + (cFin + 20) + 20
     (∀ (a : Unit) (st₀ : σ_ext) (caps : Fin 4 → ℕ) (c_in : RAMCfg (linkRegs rChain r_A)),
        GlobalStateInv w c_in → InitBelow w initP0 (j.val + 1) c_in → parentInv st₀ c_in →
        (∀ cls : Fin 4, c_in.data.regs (capReg cls) = caps cls) →
        c_in.pc = basePC + sub.codeLen →
        unpackWords w c_in.data.mem (upGQSlot w slotWords (j.val + 1)) 0 = BitCodec.encode a →
        c_in.time + timeB + parentReserve st₀ ≤ maxTime →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_in))
          (kiFold PE.simMPrim stepGame K_halt
            (adaptEval w ans_in R ws kindOf xIn qTot cnt0 cnt1 (sub.comp ())) st₀))
     ∧
     (∀ (gq : G_out.Domain)
        (cont : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
        (bRem : ℕ) (ctx : AdaptPausedCtx (ℓ := ℓ) (Pt := Pt) G_in R.r sub.PausedCtx)
        (ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a })
        (ansBits : List Bool) (st₀ : σ_ext) (caps : Fin 4 → ℕ)
        (cRet : RAMCfg (linkRegs rChain r_A)),
        BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = BitCodec.encode gq ++ ansBits →
        ansBits.length ≤ ansG_out gq →
        GlobalStateInv w cRet → parentInv st₀ cRet →
        adaptPausedInv ansG_out n_out nAns_out j sub R hr₀ ws kindOf qTot cnt0 cnt1 Inv
          gq cont bRem ctx cRet →
        (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps cls) →
        cRet.pc = basePC + (adaptRawBridgeOff r_A j R hr₀ sub.codeLen w + 58) →
        cRet.data.regs regALen = ansBits.length →
        unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
        (4 + (j.val + 1)) * bankSz w ≤ cRet.data.regs regAPtr →
        (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
          (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
            cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
        cRet.time + bRem + parentReserve st₀ ≤ maxTime →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime cRet))
          (kiFold PE.simMPrim stepGame K_halt (cont ans.1) st₀))) := by
  let cInit := stagePhaseCost w sub.numCallers n_out nAns_out R.tInit ⟨0, 0, 0, 0⟩
  let cFin  := stagePhaseCost w sub.numCallers n_out nAns_out R.tFin ⟨0, 0, 0, 0⟩
  let entryOff := sub.codeLen
  let initUnitOff := entryOff + 4 + stageInCodeLen w (.constBits [])
  let uInit := stageUnitLen2 r_A j hr₀ R.initP
  let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + 1
  let handleUnitOff := handleEntryOff + 51
  let uHandle := stageUnitLen2 r_A j hr₀ R.handleP
  let postHandleOff := handleUnitOff + uHandle
  let childHaltOff := postHandleOff + 3
  let finUnitOff := childHaltOff + 9
  let uFin := stageUnitLen2 r_A j hr₀ R.finishP
  let abortExitOff := finUnitOff + uFin
  let initRouterOff := abortExitOff + 3
  let handleRouterOff := initRouterOff + 6
  let finRouterOff := handleRouterOff + 6
  let rawBridgeOff := finRouterOff + 6
  have hj8 := j.isLt
  have hPow := G_geom.pow_eq
  have hBankEnd12 : stageBank w j + bankSz w ≤ 12 * bankSz w := by
    unfold stageBank
    have : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hRawBrEq : basePC + rawBridgeOff + 58 =
      basePC + (adaptRawBridgeOff r_A j R hr₀ sub.codeLen w + 58) := by
    dsimp [rawBridgeOff, finRouterOff, handleRouterOff, initRouterOff, abortExitOff, finUnitOff,
      childHaltOff, postHandleOff, handleUnitOff, handleEntryOff, passAOff, initUnitOff, entryOff,
      adaptRawBridgeOff, stage1AbortRawBridgeOff]; omega
  obtain ⟨pSub, ⟨pSetCtrl, _, pStgIn⟩, pInitU, pPassA, pHandleE, pHandleU, pPostH, pChildH, pFinU, pAbEx,
    ⟨pR0, pR1, pR2⟩, _, pRawBr⟩ :=
    stage1AbortMkCode_progs w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode sub.hCodeLen R hr₀ qTot cnt0 cnt1 [] 0 rfl (postLenGuardCode nAns_in) 3
      (fun _ _ => postLenGuardCode_length nAns_in _ _) (fun _ _ _ => []) 0 (fun _ _ _ => rfl)
      basePC qUpPC hDonePC (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC hProg
  have H_sub : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (sub.mkRetTargets basePC ++ (adaptPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC ++ extraRets))
      faultPC p := by simpa [List.append_assoc] using H
  have hCallerFitSub : Fits w (sub.numCallers +
      (adaptPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC ++ extraRets).length) := by
    rw [List.length_append, stage1AbortPhaseDispPCs_length]; unfold Fits at hCallerFit ⊢; omega
  have hAbort := abortExit_couples (ansOut := ansOut) (clsP := clsP) j G_geom pAbEx Rel_final parentReserve parentInv hParentPres K_halt hExit
  let mkParentReserve_sub : ((ℕ × ℕ × ℕ × RAMSnapshot R.r) × σ_ext) → ℕ :=
    fun ((fuel, c0, c1, _), st_e) =>
      adaptRemStepTime w sub.numCallers n_in n_out nAns_out R fuel c0 c1 + (cFin + 20) + parentReserve st_e
  let mkParentInv_sub : ((ℕ × ℕ × ℕ × RAMSnapshot R.r) × σ_ext) → RAMCfg (linkRegs rChain r_A) → Prop :=
    fun ((fuel, c0, c1, snap), st_e) c =>
      parentInv st_e c ∧ fuel ≤ qTot ∧ c0 ≤ cnt0 ∧ c1 ≤ cnt1 ∧ RAMDataFits w snap.data ∧
      Inv fuel c0 c1 snap ∧ c.data.regs (sFuel1 j) = fuel ∧ c.data.regs (sFuel2 j) = c0 ∧
      c.data.regs (sMode j) = c1 ∧ c.data.regs (sBank j) = stageBank w j ∧
      (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx) ∧
      (∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
  have hSubParentPres : ∀ {st : (ℕ × ℕ × ℕ × RAMSnapshot R.r) × σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      mkParentInv_sub st c₁ →
      (∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      mkParentInv_sub st c₂ := by
    rintro ⟨⟨fuel, c0, c1, snap⟩, st_e⟩ c₁ c₂
      ⟨hP1, hFLe, hC0Le, hC1Le, hFit, hInv, hQF, hC0, hC1, hBk, hRg, hBm⟩ hR hM
    exact ⟨hParentPres hP1 (fun rg hS => hR rg (kiSavedAbove_mono (Nat.le_succ _) hS))
        (fun addr hMA => hM addr (isSavedMemAbove_mono (Nat.le_succ _) hMA)),
      hFLe, hC0Le, hC1Le, hFit, hInv,
      (hR _ (kiSavedAbove_sFuel1 j)).trans hQF, (hR _ (kiSavedAbove_sFuel2 j)).trans hC0,
      (hR _ (kiSavedAbove_sMode j)).trans hC1, (hR _ (kiSavedAbove_sBank j)).trans hBk,
      fun idx => (hR _ (kiSavedAbove_embStage_self j hr₀ idx)).trans (hRg idx),
      fun u hu => (hM _ (kiSavedMemAbove_stageBank_self j hu)).trans (hBm u hu)⟩
  have hInitLocalPres := @stage1InitLocalPres r_A w slotWords qTot cnt0 cnt1 j initP0 S.hInitP0Pres
  have hFinExit : ∀ (out₀ : List Bool) (snap' : RAMSnapshot R.r) (st' : σ_ext) (caps' : Fin 4 → ℕ)
      (c_ex : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w snap'.data → True → GlobalStateInv w c_ex → parentInv st' c_ex → True →
      (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) → c_ex.data.regs (sBank j) = stageBank w j →
      c_ex.pc = hDonePC → (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
      stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
      (∀ idx : Fin R.r, c_ex.data.regs (fR (embStage j hr₀ idx)) = snap'.data.regs idx) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
      c_ex.time + 0 + parentReserve st' ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
        (K_halt (ws.cOut.decodeOut out₀) st') := by
    intro out₀ _ st' caps' c_ex _ _ hGEx hPEx _ hCapsEx _ hpcEx ⟨hALEx, _⟩ _ hAPHiEx hUnpEx _ _ hTimeEx
    obtain ⟨hF, hIco, hDec⟩ := stage1FinExit_core j G_geom out₀ c_ex hALEx hAPHiEx hUnpEx
    exact hExit (ws.cOut.decodeOut out₀) st' caps' c_ex hGEx hPEx hCapsEx hpcEx hF hIco
      (by rw [hDec, S.hOutDec]) (by omega)
  have hStepGameAd := ki_stepGame_pc_cast hRawBrEq.symm hStepGame
  have hPostHandleExit : ∀ (fuel' c0' c1' : ℕ) (gq_in : G_in.Domain) (c_up : RAMCfg (linkRegs rChain r_A))
      (hFLe : fuel' ≤ qTot) (hC0Le : c0' ≤ cnt0) (hC1Le : c1' ≤ cnt1)
      (outBits : List Bool) (snap' : RAMSnapshot R.r) (st' : σ_ext) (caps' : Fin 4 → ℕ) (c_ex : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w snap'.data →
      (BitCodec.encode (⟨gq_in, ws.game.decR gq_in outBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq_in ++ outBits ∧ outBits.length ≤ ans_in gq_in ∧ Inv fuel' c0' c1' snap') →
      GlobalStateInv w c_ex → parentInv st' c_ex →
      (c_ex.data.regs (sFuel1 j) = fuel' ∧ c_ex.data.regs (sFuel2 j) = c0' ∧ c_ex.data.regs (sMode j) = c1') →
      (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) → c_ex.data.regs (sBank j) = stageBank w j →
      c_ex.pc = basePC + postHandleOff → c_ex.data.regs regALen = outBits.length →
      stageBank w j ≤ c_ex.data.regs regAPtr → c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ idx : Fin R.r, c_ex.data.regs (fR (embStage j hr₀ idx)) = snap'.data.regs idx) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
      c_ex.time + 3 + parentReserve st' ≤ maxTime →
      ∃ c_pg : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec_out) w p maxTime c_ex = ramExec (spec := spec_out) w p maxTime c_pg ∧
        GlobalStateInv w c_pg ∧ parentInv st' c_pg ∧ (∀ cls : Fin 4, c_pg.data.regs (capReg cls) = caps' cls) ∧
        c_pg.pc = (if outBits.length ≤ nAns_in then basePC + sub.qRetOff else basePC + abortExitOff) ∧
        c_pg.time ≤ c_ex.time + 3 ∧
        (∀ rg, rg ≠ regTmp1 → c_pg.data.regs rg = c_ex.data.regs rg) ∧ c_pg.data.mem = c_ex.data.mem ∧
        mkParentInv_sub ((fuel', c0', c1', snap'), st') c_pg ∧
        c_pg.data.regs regALen = outBits.length ∧
        unpackWords w c_pg.data.mem (c_pg.data.regs regAPtr) outBits.length = outBits ∧
        (4 + j.val) * bankSz w ≤ c_pg.data.regs regAPtr ∧
        c_pg.data.regs regAPtr + wordsFor w outBits.length ≤ 12 * bankSz w := by
    intro fuel' c0' c1' gq_in _ hFLe hC0Le hC1Le outBits snap' st' caps' c_ex hFits' ⟨_, _, hInv'⟩
      hGEx hPEx ⟨hQFEx, hC0Ex, hC1Ex⟩ hCapsEx hBankEx hpcEx hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx
    obtain ⟨c_pg, hsPG, hGPG, hpcPG, hMemPG, _, htPG, hFrPG⟩ :=
      postLenGuardCode_exec (spec := spec_out) (maxTime := maxTime) pPostH c_ex hpcEx hGEx S.hFitNAnsIn (by omega)
    rw [hALEx] at hpcPG
    have hPPG := hParentPres hPEx (fun rg hS => hFrPG rg (ki_savedAbove_ne_sys hS (by decide) (by decide))) (fun _ _ => by rw [hMemPG])
    exact ⟨c_pg, hsPG, hGPG, hPPG, fun cls => (hFrPG (capReg cls) (reg_ne_of_val (by ki_val))).trans (hCapsEx cls),
      hpcPG, htPG, hFrPG, hMemPG,
      ⟨hPPG, hFLe, hC0Le, hC1Le, hFits', hInv',
        (hFrPG _ (reg_ne_of_val (by ki_val))).trans hQFEx, (hFrPG _ (reg_ne_of_val (by ki_val))).trans hC0Ex,
        (hFrPG _ (reg_ne_of_val (by ki_val))).trans hC1Ex, (hFrPG _ (reg_ne_of_val (by ki_val))).trans hBankEx,
        fun idx => (hFrPG _ (reg_ne_of_val (by ki_val))).trans (hRegsEx idx), fun u hu => by rw [hMemPG]; exact hMemEx u hu⟩,
      (hFrPG regALen (reg_ne_of_val (by ki_val))).trans hALEx,
      by rw [hMemPG, hFrPG regAPtr (reg_ne_of_val (by ki_val))]; exact hUnpEx,
      by rw [hFrPG regAPtr (reg_ne_of_val (by ki_val))]; exact hAPLoEx,
      by rw [hFrPG regAPtr (reg_ne_of_val (by ki_val))]; exact le_trans hAPHiEx hBankEnd12⟩
  have hSubStepH : KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
      w slotWords maxTime (basePC + handleEntryOff) (basePC + sub.qRetOff)
      ans_in n_in (fun _ => True) j.val p Rel_final mkParentReserve_sub mkParentInv_sub
      sub.pausedInv (adaptSubStepGame PE ans_in ansG_out w R ws kindOf stepGame K_halt) := by
    intro gq subCont ⟨⟨fuel, c0, c1, snap⟩, st_e⟩ caps subBRem subCtx c_up K_sub
      _ hGQLen hGUp ⟨hPUp, hFLeUp, hC0LeUp, hC1LeUp, hFitsSnap, hInvSnap, hQFUp, hC0Up, hC1Up,
        hBankUp, hRegsUp, hMemUp⟩
      hSubPausedUp hCapsUp hpcUp hOPUp hOLUp hUnpUp hTimeUp hSubCont
    dsimp only [adaptSubStepGame, mkParentReserve_sub] at hTimeUp ⊢
    cases fuel with
    | zero =>
        obtain ⟨c_ab, hsAb, hGAb, hpcAb, hDataAb, htAb⟩ :=
          stage1HandleEntry_fuel0_exec (spec := spec_out) (maxTime := maxTime) j pHandleE c_up hpcUp hGUp hQFUp (by omega)
        rw [hsAb]
        exact hAbort st_e caps c_ab hGAb (hParentPres hPUp (fun _ _ => by rw [hDataAb]) (fun _ _ => by rw [hDataAb]))
          (fun cls => by rw [hDataAb]; exact hCapsUp cls) hpcAb (by omega)
    | succ fuel' =>
        let isK1 : Bool := decide (kindOf gq = 1)
        let c0' := if kindOf gq = 1 then c0 else c0 - 1
        let c1' := if kindOf gq = 1 then c1 - 1 else c1
        have hStepBnd0 := fun (hPos : if kindOf gq = 1 then 0 < c1 else 0 < c0) =>
          adaptRemStepTime_step_le w sub.numCallers n_in n_out nAns_out R
            fuel' c0 c1 (stepFuel w R.tStep R.tStepK ws.game gq) isK1
            (stepFuel_le_tStep w R.tStep R.tStepK ws.game gq)
            (by have hK := S.hStepFuelK gq hGQLen
                have hVal : (if isK1 = true then 1 else 0) = (kindOf gq).val := by
                  have hq := (kindOf gq).isLt; dsimp only [isK1]
                  by_cases h : kindOf gq = 1
                  · simp [h]
                  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
                    have : (kindOf gq).val ≠ 1 := fun hv => h (Fin.ext hv)
                    omega
                rw [hVal]; exact hK)
            (by by_cases hk : kindOf gq = 1 <;> simp [isK1, hk] at hPos ⊢ <;> omega)
        have hTimeHE : c_up.time + (BitCodec.encode gq).length + 21 * w + 30 ≤ maxTime := by
          have hG1 : n_in + 21 * w + 60 ≤ adaptRemStepTime w sub.numCallers n_in n_out nAns_out R (fuel' + 1) c0 c1 := by
            have hM : (fuel' + 1) * (n_in + 21 * w + stageGameQueryGlue w sub.numCallers n_out nAns_out + 60) =
                fuel' * (n_in + 21 * w + stageGameQueryGlue w sub.numCallers n_out nAns_out + 60) +
                (n_in + 21 * w + stageGameQueryGlue w sub.numCallers n_out nAns_out + 60) := by ring
            dsimp only [adaptRemStepTime]; omega
          omega
        have hHE := stage1HandleEntry_succ_exec (spec := spec_out) (maxTime := maxTime) j G_geom pHandleE isK1
          (BitCodec.encode gq) c_up hpcUp hGUp hQFUp hC0Up hC1Up
          (by have := S.hQFit; unfold Fits at this ⊢; omega) (by have := S.hC0Fit; unfold Fits at this ⊢; omega)
          (by have := S.hC1Fit; unfold Fits at this ⊢; omega) hOPUp hOLUp hUnpUp
          (S.hMask c_up.data.mem (upGQSlot w slotWords j.val) _ gq hUnpUp)
          (by have := S.hFitIn; unfold Fits at this ⊢; omega) (le_trans (wordsFor_mono w hGQLen) S.hSlotIn) hTimeHE
        by_cases hZ : (if kindOf gq = 1 then c1 else c0) = 0
        · have hOkF : (if isK1 = true then decide (0 < c1) else decide (0 < c0)) = false := by
            by_cases hk : kindOf gq = 1 <;> simp [isK1, hk] at hZ ⊢ <;> omega
          simp only [hOkF, Bool.false_eq_true, ↓reduceIte] at hHE; simp only [hZ, ↓reduceIte]
          obtain ⟨c_ab, hsAb, hGAb, hpcAb, hMemAb, htAb, hAboveAb, hCapsAb⟩ := hHE
          rw [hsAb]
          exact hAbort st_e caps c_ab hGAb (hParentPres hPUp hAboveAb fun _ _ => by rw [hMemAb])
            (fun cls => (hCapsAb cls).trans (hCapsUp cls)) hpcAb (by omega)
        · have hPosK : if kindOf gq = 1 then 0 < c1 else 0 < c0 := by split_ifs at hZ ⊢ <;> omega
          have hOkT : (if isK1 = true then decide (0 < c1) else decide (0 < c0)) = true := by
            by_cases hk : kindOf gq = 1 <;> simp [isK1, hk] at hPosK ⊢ <;> omega
          simp only [hOkT, ↓reduceIte] at hHE; simp only [hZ, ↓reduceIte]
          obtain ⟨c_hl, hsHL, hGHl, hpcHl, hF1Hl, hC0Hl, hC1Hl, htHl, hMemBankHl, hMemOutHl,
            hAboveHl, hBelowHl, hCapsHl, hFRHl⟩ := hHE
          have hStepBnd := hStepBnd0 hPosK
          have hEqC0 : (if isK1 = true then c0 else c0 - 1) = c0' := by by_cases hk : kindOf gq = 1 <;> simp [isK1, c0', hk]
          have hEqC1 : (if isK1 = true then c1 - 1 else c1) = c1' := by by_cases hk : kindOf gq = 1 <;> simp [isK1, c1', hk]
          rw [hEqC0] at hStepBnd hC0Hl; rw [hEqC1] at hStepBnd hC1Hl
          obtain ⟨hSH, hSC, hSQ⟩ := S.hStep fuel' c0 c1 snap hInvSnap gq hGQLen hPosK
          let localHandleInv : RAMCfg (linkRegs rChain r_A) → Prop := fun c =>
            (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_up.data.regs rg) ∧
            (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_up.data.mem addr) ∧
            c.data.regs (sFuel1 j) = fuel' ∧ c.data.regs (sFuel2 j) = c0' ∧ c.data.regs (sMode j) = c1'
          have hPosCnt : if kindOf gq = 1 then 0 < cnt1 else 0 < cnt0 := by by_cases hk : kindOf gq = 1 <;> simp [hk] at hPosK ⊢ <;> omega
          rw [hsHL, S.hGameEnc gq]
          exact kiStagePhase_exec S.hLawPrim S.hLawOut PE j hr₀ R.handleP G_geom hMode
            (sub.hRetLen basePC) (phIdx := 1) (by rw [stage1AbortPhaseDispPCs_length]; omega)
            (by rw [stage1AbortPhaseDispPCs_length]; omega) rfl H (by rw [stage1AbortPhaseDispPCs_length]; exact hCallerFit)
            S.hSitesHandle (S.hTStepBank gq hGQLen hPosCnt) (S.hwTStep gq hGQLen hPosCnt)
            S.hSlotOut (fun wq _ hL => S.hAnsOutLe wq hL) S.hFitTotOut S.hBufOut
            pHandleU pR1 pRawBr Rel_final parentReserve parentInv hParentPres localHandleInv
            (fun ⟨h1, h2, h3, h4, h5⟩ hR hM hF1 hF2 hMd _ =>
              ⟨fun rg hB => (hR rg hB).trans (h1 rg hB), fun addr hMB => (hM addr hMB).trans (h2 addr hMB),
               hF1.trans h3, hF2.trans h4, hMd.trans h5⟩)
            (adaptTailAfterHandle w ans_in R ws kindOf fuel' c0' c1' gq subCont)
            (3 + subBRem + (adaptRemStepTime w sub.numCallers n_in n_out nAns_out R fuel' c0' c1' + (cFin + 20)))
            stepGame _
            (fun wq cont st' caps' bRem pCtx c_up' K_after _ hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
              hStepGameAd wq cont st' caps' bRem (.inHandle fuel' c0' c1' gq subCont subBRem subCtx pCtx)
                c_up' K_after trivial hLen hGU hPU
                ⟨by omega, by dsimp [c0']; split_ifs <;> omega, by dsimp [c1']; split_ifs <;> omega,
                 by by_cases hk : kindOf gq = 1 <;> simp [c0', c1', hk] at hPosK ⊢ <;> omega,
                 hGQLen, stagePhasePaused_mono_localInv
                  (fun c' ⟨hSB, hSMB, hQF, hC0', hC1'⟩ => ⟨sub.pausedInv_ext hSubPausedUp hSB hSMB, hQF, hC0', hC1'⟩) hPauU⟩
                hCU hpcU hOPU hOLU hUnpU hTU hCont)
            (fun outBits snap' st' caps' c_ex hFits' hPost' hGEx hPEx ⟨hSBEx, hSMBEx, hQFEx, hC0Ex, hC1Ex⟩
              hCapsEx hBankEx hpcEx ⟨hALEx, _⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx => by
              obtain ⟨c_pg, hsPG, hGPG, hPPG, hCapsPG, hpcPG, htPG, hFrPG, hMemPG, hPSub, hALPG, hUnpPG, hLoPG, hHiPG⟩ :=
                hPostHandleExit fuel' c0' c1' gq c_up (by omega) (by dsimp [c0']; split_ifs <;> omega) (by dsimp [c1']; split_ifs <;> omega)
                  outBits snap' st' caps' c_ex hFits' hPost' hGEx hPEx ⟨hQFEx, hC0Ex, hC1Ex⟩
                  hCapsEx hBankEx hpcEx hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx (by omega)
              rw [hsPG]
              have hOutLeAns : outBits.length ≤ ans_in gq := hPost'.2.1
              have hOutLeN : outBits.length ≤ nAns_in := le_trans hOutLeAns (S.hAnsInLe gq)
              have hSh := shortAnsAt_of_pair_encode_append (ansG := ans_in) hOutLeAns hPost'.1
              simp only [hOutLeN, ↓reduceIte] at hpcPG
              simp only [hOutLeAns, hSh, and_self, ↓reduceDIte]
              exact hSubCont ⟨ws.game.decR gq outBits, hSh⟩ outBits ((fuel', c0', c1', snap'), st') caps' c_pg
                hPost'.1 hOutLeAns hGPG hPSub hCapsPG hpcPG hALPG hUnpPG hLoPG (Or.inl hHiPG)
                (fun rg hB => (hFrPG rg (isSavedBelow_ne_sys hB (by decide))).trans (hSBEx rg hB))
                (fun addr hMB => by rw [hMemPG]; exact hSMBEx addr hMB) (by dsimp [mkParentReserve_sub]; omega))
            hFitsSnap hSH hSC hSQ hGHl
            (hParentPres hPUp hAboveHl fun addr hMA => hMemOutHl addr (isSavedMemAbove_succ_not_stageBank j hMA))
            ⟨hBelowHl, fun addr hMB => hMemOutHl addr (isSavedMemBelow_not_stageBank j le_rfl hMB), hF1Hl, hC0Hl, hC1Hl⟩
            (fun cls => (hCapsHl cls).trans (hCapsUp cls))
            ((hFRHl _ (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans hBankUp)
            (by omega)
            (fun idx => by
              have := idx.isLt
              exact (hFRHl (embStage j hr₀ idx) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans (hRegsUp idx))
            (memStart_writeWords_stageBank j _ hMemBankHl hMemUp) (by omega)
  have hSubExitH : KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime (basePC + childHaltOff) j.val p Rel_final
      mkParentReserve_sub mkParentInv_sub
      (fun b st => kiFold PE.simMPrim (fun wq c_w s K => stepGame wq (fun a => c_w a >>= adaptTailFin ws) s K)
        (fun (outBits, _) st₃ => K_halt (ws.cOut.decodeOut outBits) st₃)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin st.1.2.2.2 (ws.cAOut.encode b)) st.2) := by
    intro b ⟨⟨fuel, c0, c1, snap₁⟩, st_e⟩ caps c_done
      hGDone ⟨hPDone, _, _, _, hFits₁, hInv₁, _, _, _, hBank₁, hRegs₁, hMem₁⟩
      hCapsDone hpcDone _ hIcoDone hDecDone hTimeDone
    dsimp only [mkParentReserve_sub] at hTimeDone ⊢
    obtain ⟨c_fu, hsEL, hGFu, hpcFu, hMemInFu, hMemOutFu, htFu, hFrFu⟩ :=
      extractLoadBool_exec (spec_out := spec_out) (maxTime := maxTime) j G_geom pChildH snap₁ b
        c_done hpcDone hGDone hIcoDone hDecDone hMem₁ (by omega)
    obtain ⟨hFH, hFC, hFQ⟩ := S.hFin fuel c0 c1 snap₁ hInv₁ b
    rw [hsEL, S.hAOutEnc b]
    exact kiStagePhase_exec S.hLawPrim S.hLawOut PE j hr₀ R.finishP G_geom hMode
      (sub.hRetLen basePC) (phIdx := 2) (by rw [stage1AbortPhaseDispPCs_length]; omega)
      (by rw [stage1AbortPhaseDispPCs_length]; omega) rfl H (by rw [stage1AbortPhaseDispPCs_length]; exact hCallerFit)
      S.hSitesFin S.hTFinBank S.hwTFin S.hSlotOut (fun wq _ hL => S.hAnsOutLe wq hL) S.hFitTotOut S.hBufOut
      pFinU pR2 pRawBr Rel_final parentReserve parentInv hParentPres
      (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) (adaptTailFin ws) 0 stepGame
      (fun (outBits, _) st' => K_halt (ws.cOut.decodeOut outBits) st')
      (fun wq cont st' caps' bRem pCtx c_up K_after _ hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGameAd wq cont st' caps' bRem (.inFin pCtx) c_up K_after trivial hLen hGU hPU hPauU
          hCU hpcU hOPU hOLU hUnpU hTU hCont)
      hFinExit hFits₁ hFH hFC hFQ hGFu
      (hParentPres hPDone (fun rg hS => hFrFu rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
          (ki_savedAbove_ne_sys hS (by decide) (by decide)) (ki_savedAbove_ne_sBit hS))
        (fun addr hM => hMemOutFu addr (isSavedMemAbove_succ_not_stageBank j hM)))
      trivial
      (fun cls => (hFrFu (capReg cls) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans (hCapsDone cls))
      ((hFrFu (sBank j) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans hBank₁)
      (by omega)
      (fun idx => by
        have := idx.isLt
        exact (hFrFu (fR (embStage j hr₀ idx)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans (hRegs₁ idx))
      hMemInFu (by dsimp [cFin]; omega)
  have hAfterInit : ∀ (aBits : List Bool) (snap₀ : RAMSnapshot R.r) (st₁ : σ_ext) (caps : Fin 4 → ℕ)
      (c_pa : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w snap₀.data → Inv qTot cnt0 cnt1 snap₀ → GlobalStateInv w c_pa → parentInv st₁ c_pa →
      (InitBelow w initP0 j.val c_pa ∧ c_pa.data.regs (sFuel1 j) = qTot ∧
        c_pa.data.regs (sFuel2 j) = cnt0 ∧ c_pa.data.regs (sMode j) = cnt1) →
      (∀ cls : Fin 4, c_pa.data.regs (capReg cls) = caps cls) →
      c_pa.data.regs (sBank j) = stageBank w j → c_pa.pc = basePC + passAOff →
      (∀ idx : Fin R.r, c_pa.data.regs (fR (embStage j hr₀ idx)) = snap₀.data.regs idx) →
      (∀ u < bankSz w, c_pa.data.mem (stageBank w j + u) = snap₀.data.mem u) →
      c_pa.time + (1 + sub.timeBudget + adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 +
        (cFin + 20) + 10) + parentReserve st₁ ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_pa))
        (kiFold PE.simMPrim stepGame K_halt
          (adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ()) (aBits, snap₀)) st₁) := by
    intro aBits snap₀ st₁ caps c_pa hFits₀ hInv₀ hGPa hPPa ⟨hInitPa, hQFPa, hC0Pa, hC1Pa⟩
      hCapsPa hBankPa hpcPa hRegsPa hMemPa hTimePa
    have hsJmp := AutoFlatlinkStep.dnq_jump (w := w) (maxTime := maxTime) c_pa (by rw [hpcPa]; exact pPassA 0 (by simp)) (by omega)
    dsimp only [adaptTailAfterInit]
    rw [hsJmp.ramExec_eq, kiFold_adaptLoop_eq S stepGame K_halt (sub.comp ()) (sub.hShort ()) qTot cnt0 cnt1 snap₀ hInv₀ st₁]
    exact sub.execStart hMode H_sub hCallerFitSub pSub Rel_final mkParentReserve_sub mkParentInv_sub hSubParentPres
      (adaptSubStepGame PE ans_in ansG_out w R ws kindOf stepGame K_halt) _
      hSubStepH hSubExitH () ((qTot, cnt0, cnt1, snap₀), st₁) caps _
      (ki_mkGInv_data hGPa rfl hGPa.hTouched)
      hInitPa ⟨hParentPres hPPa (fun _ _ => rfl) (fun _ _ => rfl), le_rfl, le_rfl, le_rfl, hFits₀, hInv₀,
        hQFPa, hC0Pa, hC1Pa, hBankPa, hRegsPa, hMemPa⟩
      hCapsPa rfl (by rw [S.hSubAInLen]; simp [unpackWords, BitCodec.encode]) (by dsimp [mkParentReserve_sub]; omega)
  refine ⟨fun _ st₀ caps c_in hGIn hInitBelow hPIn hCapsIn hpcIn _ hTimeIn => ?_,
          fun wq cont bRem ctx ans ansBits st₀ caps cRet hPairEnc hAnsBitsLe hGRet hPRet hPaused
            hCapsRet hpcRet hALRet hUnpRet _ hAnsLoc hTimeRet => ?_⟩
  · have hBankFit : Fits w (stageBank w j) := by
      unfold Fits stageBank
      have : (4 + j.val) * bankSz w < 16 * bankSz w := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos (w - 4))
      omega
    obtain ⟨c4, hs4, hG4, hpc4, hMem4, _, ht4, hQF4, hC04, hC14, hBk4, hFr4⟩ :=
      setCtrl4_exec (spec := spec_out) (maxTime := maxTime) j pSetCtrl c_in hpcIn hGIn
        S.hQFit S.hC0Fit S.hC1Fit hBankFit (by omega)
    obtain ⟨c_si, hsSI, hGSi, hpcSi, htSi, hAbSi, hMemAbSi, hLocSi, hCapsSi, hBkSi, hFRSi, hBankMemSi⟩ :=
      stage1EntryStageIn_exec (spec := spec_out) (maxTime := maxTime) j G_geom S.hInitP0Pres
        (by simpa using pStgIn) c_in c4 hpc4 hG4 hInitBelow hMem4 hQF4 hC04 hC14 hBk4
        (fun rg hS => hFr4 rg (ki_savedAbove_ne_sFuel1 hS) (ki_savedAbove_ne_sFuel2 hS)
          (ki_savedAbove_ne_sMode hS) (ki_savedAbove_ne_sBank hS))
        (fun rg hB => hFr4 rg (ki_savedBelow_ne_sFuel1 hB) (ki_savedBelow_ne_sFuel2 hB)
          (ki_savedBelow_ne_sMode hB) (ki_savedBelow_ne_sBank hB))
        (fun cls => hFr4 (capReg cls) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val)))
        (by omega)
    obtain ⟨hIH, hIC, hIQ⟩ := S.hInit
    have hEvalEq : adaptEval w ans_in R ws kindOf xIn qTot cnt0 cnt1 (sub.comp ()) =
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) [] >>=
          adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ())) := by
      unfold adaptEval adaptTailAfterInit; rw [S.hInEnc]
    rw [hs4, hsSI, hEvalEq, kiFold_bind]
    exact kiStagePhase_exec S.hLawPrim S.hLawOut PE j hr₀ R.initP G_geom hMode
      (sub.hRetLen basePC) (phIdx := 0) (by rw [stage1AbortPhaseDispPCs_length]; omega)
      (by rw [stage1AbortPhaseDispPCs_length]; omega) rfl H (by rw [stage1AbortPhaseDispPCs_length]; exact hCallerFit)
      S.hSitesInit S.hTInitBank S.hwTInit S.hSlotOut (fun wq _ hL => S.hAnsOutLe wq hL) S.hFitTotOut S.hBufOut
      pInitU pR0 pRawBr Rel_final parentReserve parentInv hParentPres _ hInitLocalPres
      (adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ()))
      (1 + sub.timeBudget + adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 + (cFin + 20) + 10)
      stepGame (fun res st' => kiFold PE.simMPrim stepGame K_halt
        (adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ()) res) st')
      (fun wq cont st' caps' bRem pCtx c_up K_after _ hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGameAd wq cont st' caps' bRem (.inInit pCtx) c_up K_after trivial hLen hGU hPU hPauU
          hCU hpcU hOPU hOLU hUnpU hTU hCont)
      (fun aBits snap₀ st₁ caps' c_pa hF0 hInv₀ hGPa hPPa hLPa hCPa hBkPa hpcPa _ _ _ _ hRegsPa hMemPa hTimePa =>
        hAfterInit aBits snap₀ st₁ caps' c_pa hF0 hInv₀ hGPa hPPa hLPa hCPa hBkPa hpcPa hRegsPa hMemPa hTimePa)
      (ramDataFits_empty w R.r) hIH hIC hIQ hGSi (hParentPres hPIn hAbSi hMemAbSi) hLocSi
      (fun cls => (hCapsSi cls).trans (hCapsIn cls)) hBkSi (by omega)
      (fun idx => by
        have := idx.isLt
        exact (hFRSi (embStage j hr₀ idx)).trans ((hFr4 (fR (embStage j hr₀ idx)) (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))
          (reg_ne_of_val (by ki_val)) (reg_ne_of_val (by ki_val))).trans
          (hInitBelow.2.2 (embStage j hr₀ idx) (by dsimp [embStage]; omega) (by dsimp [embStage]; omega))))
      hBankMemSi (by omega)
  · cases ctx with
    | inInit pCtx =>
        exact kiStagePhase_resume S.hLawPrim S.hLawOut PE j hr₀ R.initP G_geom hMode
          (sub.hRetLen basePC) (phIdx := 0) (by rw [stage1AbortPhaseDispPCs_length]; omega)
          (by rw [stage1AbortPhaseDispPCs_length]; omega) rfl H (by rw [stage1AbortPhaseDispPCs_length]; exact hCallerFit)
          S.hSitesInit S.hTInitBank S.hwTInit S.hSlotOut (fun wq' _ hL => S.hAnsOutLe wq' hL) S.hFitTotOut S.hBufOut
          pInitU pR0 pRawBr Rel_final parentReserve parentInv hParentPres _ hInitLocalPres
          (adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ()))
          (1 + sub.timeBudget + adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 + (cFin + 20) + 10)
          stepGame K_halt
          (fun wq' cont' st' caps' bRem' pCtx' c_up K_after _ hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
            hStepGameAd wq' cont' st' caps' bRem' (.inInit pCtx') c_up K_after trivial hLen hGU hPU hPauU
              hCU hpcU hOPU hOLU hUnpU hTU hCont)
          (fun aBits snap₀ st₁ caps' c_pa hF0 hInv₀ hGPa hPPa hLPa hCPa hBkPa hpcPa _ _ _ _ hRegsPa hMemPa hTimePa =>
            hAfterInit aBits snap₀ st₁ caps' c_pa hF0 hInv₀ hGPa hPPa hLPa hCPa hBkPa hpcPa hRegsPa hMemPa hTimePa)
          hPairEnc hAnsBitsLe hGRet hPRet hPaused hCapsRet (by omega) hALRet hUnpRet hAnsLoc hTimeRet
    | inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx =>
        obtain ⟨hFLt, hC0Le, hC1Le, hKLt, hLenIn, hP'⟩ := hPaused
        have hPosCnt : if kindOf gq_in = 1 then 0 < cnt1 else 0 < cnt0 := by
          by_cases hk : kindOf gq_in = 1 <;> simp [hk] at hKLt ⊢ <;> omega
        exact kiStagePhase_resume S.hLawPrim S.hLawOut PE j hr₀ R.handleP G_geom hMode
          (sub.hRetLen basePC) (phIdx := 1) (by rw [stage1AbortPhaseDispPCs_length]; omega)
          (by rw [stage1AbortPhaseDispPCs_length]; omega) rfl H (by rw [stage1AbortPhaseDispPCs_length]; exact hCallerFit)
          S.hSitesHandle (S.hTStepBank gq_in hLenIn hPosCnt) (S.hwTStep gq_in hLenIn hPosCnt)
          S.hSlotOut (fun wq' _ hL => S.hAnsOutLe wq' hL) S.hFitTotOut S.hBufOut
          pHandleU pR1 pRawBr Rel_final parentReserve parentInv hParentPres
          (fun c' => sub.pausedInv gq_in subCont subBRem subCtx c' ∧
            c'.data.regs (sFuel1 j) = fuel' ∧ c'.data.regs (sFuel2 j) = c0' ∧ c'.data.regs (sMode j) = c1')
          (fun ⟨hSP, hQF, hC0, hC1⟩ hR hM hF1 hF2 hMd _ =>
            ⟨sub.pausedInv_ext hSP hR hM, hF1.trans hQF, hF2.trans hC0, hMd.trans hC1⟩)
          (adaptTailAfterHandle w ans_in R ws kindOf fuel' c0' c1' gq_in subCont)
          (3 + subBRem + (adaptRemStepTime w sub.numCallers n_in n_out nAns_out R fuel' c0' c1' + (cFin + 20)))
          stepGame K_halt
          (fun wq' cont' st' caps' bRem' pCtx' c_up K_after _ hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
            hStepGameAd wq' cont' st' caps' bRem' (.inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx')
              c_up K_after trivial hLen hGU hPU ⟨hFLt, hC0Le, hC1Le, hKLt, hLenIn, hPauU⟩
              hCU hpcU hOPU hOLU hUnpU hTU hCont)
          (fun outBits snap' st' caps' c_ex hFits' hPost' hGEx hPEx ⟨hSubPauEx, hQFEx, hC0Ex, hC1Ex⟩
            hCapsEx hBankEx hpcEx ⟨hALEx, _⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx => by
            obtain ⟨c_pg, hsPG, hGPG, hPPG, hCapsPG, hpcPG, htPG, hFrPG, hMemPG, hPSub, hALPG, hUnpPG, hLoPG, hHiPG⟩ :=
              hPostHandleExit fuel' c0' c1' gq_in c_ex (by omega) hC0Le hC1Le outBits snap' st' caps' c_ex hFits' hPost'
                hGEx hPEx ⟨hQFEx, hC0Ex, hC1Ex⟩ hCapsEx hBankEx hpcEx hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx (by omega)
            rw [hsPG]; dsimp only [adaptTailAfterHandle]
            have hOutLeAns : outBits.length ≤ ans_in gq_in := hPost'.2.1
            have hOutLeN : outBits.length ≤ nAns_in := le_trans hOutLeAns (S.hAnsInLe gq_in)
            have hSh := shortAnsAt_of_pair_encode_append (ansG := ans_in) hOutLeAns hPost'.1
            simp only [hOutLeN, ↓reduceIte] at hpcPG
            simp only [hOutLeAns, ↓reduceIte]
            rw [kiFold_adaptLoop_eq S stepGame K_halt (subCont (ws.game.decR gq_in outBits))
              (sub.pausedContShort hSubPauEx _ hSh) fuel' c0' c1' snap' hPost'.2.2 st']
            exact sub.execResume hMode H_sub hCallerFitSub pSub Rel_final
              mkParentReserve_sub mkParentInv_sub hSubParentPres
              (adaptSubStepGame PE ans_in ansG_out w R ws kindOf stepGame K_halt) _
              hSubStepH hSubExitH gq_in subCont subBRem subCtx ⟨ws.game.decR gq_in outBits, hSh⟩
              outBits ((fuel', c0', c1', snap'), st') caps' c_pg hPost'.1 hOutLeAns hGPG hPSub
              (sub.pausedInv_ext hSubPauEx (fun rg hB => hFrPG rg (isSavedBelow_ne_sys hB (by decide))) (fun _ _ => by rw [hMemPG]))
              hCapsPG hpcPG hALPG hUnpPG hLoPG (Or.inl hHiPG) (by dsimp [mkParentReserve_sub]; omega))
          hPairEnc hAnsBitsLe hGRet hPRet hP' hCapsRet (by omega) hALRet hUnpRet hAnsLoc hTimeRet
    | inFin pCtx =>
        exact kiStagePhase_resume S.hLawPrim S.hLawOut PE j hr₀ R.finishP G_geom hMode
          (sub.hRetLen basePC) (phIdx := 2) (by rw [stage1AbortPhaseDispPCs_length]; omega)
          (by rw [stage1AbortPhaseDispPCs_length]; omega) rfl H (by rw [stage1AbortPhaseDispPCs_length]; exact hCallerFit)
          S.hSitesFin S.hTFinBank S.hwTFin S.hSlotOut (fun wq' _ hL => S.hAnsOutLe wq' hL) S.hFitTotOut S.hBufOut
          pFinU pR2 pRawBr Rel_final parentReserve parentInv hParentPres
          (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) (adaptTailFin ws) 0 stepGame K_halt
          (fun wq' cont' st' caps' bRem' pCtx' c_up K_after _ hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
            hStepGameAd wq' cont' st' caps' bRem' (.inFin pCtx') c_up K_after trivial hLen hGU hPU hPauU
              hCU hpcU hOPU hOLU hUnpU hTU hCont)
          (fun out₀ snap' st' caps' c_ex hF hP hG hPE hL hC hB hpc hAL hLo hHi hU hRg hMm hT => by
            dsimp only [adaptTailFin]; rw [kiFold_pure]
            exact hFinExit out₀ snap' st' caps' c_ex hF hP hG hPE hL hC hB hpc hAL hLo hHi hU hRg hMm hT)
          hPairEnc hAnsBitsLe hGRet hPRet hPaused hCapsRet (by omega) hALRet hUnpRet hAnsLoc hTimeRet

set_option maxHeartbeats 400000 in
/-- **2-Kind Abort-Capable 1-Stage Resumable Coroutine (`kiInner_step1_adapt`):**
wraps any 1-stage transducer `R` (`R.r ≤ 256`, `Q_init = Q_fin = 0`, `Q_step = ⟨0, 1, 0, 0⟩`)
around child `sub : KiInnerSub` at stage `j : Fin 8` with per-kind `(c0, c1)` enforcement,
`outBits.length > nAns_in` abort guard, split-aware time budget, tight `relocTransducer1BitsTight`
description bound, and full cross-program `execResume`. -/
private def kiInner_step1_adapt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {n_in nAns_in : ℕ} {ans_in : G_in.Domain → ℕ} (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ)
    {In : Type} {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (xIn : In) (kindOf : G_in.Domain → Fin 2)
    (qTot cnt0 cnt1 : ℕ)
    {Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : KiStep1AdaptSpec PE n_in nAns_in ans_in ansG_out n_out nAns_out j G_geom sub R hr₀ ws xIn
      kindOf qTot cnt0 cnt1 Inv) :
    KiInnerSub (G := G_out) PE ansG_out n_out (fun _ => True) Unit r_A w slotWords initP0 (j.val + 1) :=
  let cInit := stagePhaseCost w sub.numCallers n_out nAns_out R.tInit ⟨0, 0, 0, 0⟩
  let cFin  := stagePhaseCost w sub.numCallers n_out nAns_out R.tFin ⟨0, 0, 0, 0⟩
  { aInLen := 0
    comp := fun _ => adaptEval w ans_in R ws kindOf xIn qTot cnt0 cnt1 (sub.comp ())
    hShort := fun _ => by
      have hw0 : 0 < w := by have := G_geom.hw_lo; omega
      unfold adaptEval
      rw [S.hInEnc]
      obtain ⟨hIH, hIC, _⟩ := S.hInit
      refine allGameQueriesShortWhere_bind
        (allGameQueriesShortWhere_evalRAMPhase_of_halts_canon S.hLawOut hw0 hIH hIC)
        fun res hRes => ?_
      have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hIH res hRes
      exact adaptLoop_short S (sub.comp ()) (sub.hShort ()) qTot cnt0 cnt1 res.2 hInv₀
    numCallers := sub.numCallers + 3
    mkRetTargets := fun basePC =>
      sub.mkRetTargets basePC ++ adaptPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC
    hRetLen := fun basePC => by simp [sub.hRetLen basePC]
    codeLen := adaptCodeLen r_A j R hr₀ sub.codeLen w
    entryOff := sub.codeLen
    qRetOff := adaptRawBridgeOff r_A j R hr₀ sub.codeLen w + 58
    hEntryOff := by dsimp only [adaptCodeLen, adaptRawBridgeOff]; unfold stage1AbortCodeLen stage1AbortRawBridgeOff; omega
    hQRetOff := by dsimp only [adaptCodeLen, adaptRawBridgeOff]; unfold stage1AbortCodeLen; omega
    mkCode := adaptMkCode w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode R hr₀ qTot cnt0 cnt1 nAns_in
    hCodeLen := fun b q h m f =>
      stage1AbortMkCode_length w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.mkCode sub.hCodeLen R hr₀ qTot cnt0 cnt1 [] 0 rfl (postLenGuardCode nAns_in) 3
        (fun _ _ => postLenGuardCode_length nAns_in _ _) (fun _ _ _ => []) 0 (fun _ _ _ => rfl) b q h m f
    hRetBounds := fun basePC t ht => by
      rcases List.mem_append.1 ht with htS | htD
      · obtain ⟨h1, h2⟩ := sub.hRetBounds basePC t htS
        exact ⟨h1, le_trans h2 (by unfold adaptCodeLen stage1AbortCodeLen stage1AbortRawBridgeOff; omega)⟩
      · exact stage1AbortPhaseDispPCs_bounds j R hr₀ sub.codeLen w 0 3 0 basePC t htD
    hProgAllowed := fun {tgtOK} basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe =>
      stage1AbortMkCode_progAllowed w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.mkCode (fun b q h m f hq hh hm hf hg => sub.hProgAllowed b q h m f hq hh hm hf hg)
        R hr₀ qTot cnt0 cnt1 [] 0 (by simp [ProgAllowed]) (postLenGuardCode nAns_in) 3
        (fun ab ret hAb hRet => postLenGuardCode_progAllowed nAns_in ab ret hAb hRet)
        (fun _ _ _ => []) 0 (fun _ _ _ _ _ _ => by simp [ProgAllowed])
        basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe
    instrBitsBound := sub.instrBitsBound + relocTransducer1BitsTight R + 130000
    hInstrBits := fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      le_trans (stage1AbortMkCode_instrBits_le j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits
        R hr₀ qTot cnt0 cnt1 S.hQSmall S.hC0Small S.hC1Small [] 0 rfl (by simp [ProgSmallC])
        (postLenGuardCode nAns_in) 3 (fun _ _ => postLenGuardCode_length nAns_in _ _)
        (fun a r ha hr => postLenGuardCode_progSmallC nAns_in a r S.hNAnsInSmall ha hr)
        (fun _ _ _ => []) 0 (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => by simp [ProgSmallC])
        basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt) (by omega)
    timeBudget :=
      4 + stageInStepBound w (.constBits []) + cInit + 1 + sub.timeBudget +
        adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 + (cFin + 20) + 20
    PausedCtx := AdaptPausedCtx (ℓ := ℓ) (Pt := Pt) G_in R.r sub.PausedCtx
    pausedInv := adaptPausedInv ansG_out n_out nAns_out j sub R hr₀ ws kindOf qTot cnt0 cnt1 Inv
    pausedInv_ext := fun {wq cont bRem ctx c₁ c₂} hP hReg hMem => by
      dsimp only [adaptPausedInv] at hP ⊢
      cases ctx with
      | inInit pCtx =>
          exact stagePhasePaused_ext S.hSlotOut (@stage1InitLocalPres r_A w slotWords qTot cnt0 cnt1 j initP0 S.hInitP0Pres) hP hReg hMem
      | inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx =>
          obtain ⟨h1, h2, h3, h4, h5, hP'⟩ := hP
          exact ⟨h1, h2, h3, h4, h5, stagePhasePaused_ext S.hSlotOut
            (fun ⟨hSP, hQF, hC0, hC1⟩ hR hM hF1 hF2 hMd _ =>
              ⟨sub.pausedInv_ext hSP hR hM, hF1.trans hQF, hF2.trans hC0, hMd.trans hC1⟩)
            hP' hReg hMem⟩
      | inFin pCtx =>
          exact stagePhasePaused_ext S.hSlotOut (fun _ _ _ _ _ _ _ => trivial) hP hReg hMem
    pausedBRem_le := fun {wq cont bRem ctx c} hP => by
      dsimp only [adaptPausedInv] at hP
      cases ctx with
      | inInit pCtx =>
          have hLe := stagePhasePaused_bRem_le (phIdx := 0) (by decide) hP
          dsimp only [cInit, cFin] at hLe ⊢; omega
      | inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx =>
          obtain ⟨hFLt, hC0Le, hC1Le, hKLt, hGQLen, hP'⟩ := hP
          have hLe := stagePhasePaused_bRem_le (phIdx := 1) (by decide) hP'
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLoc, _⟩ := hP'
          have hSubLe : subBRem ≤ sub.timeBudget := sub.pausedBRem_le hLoc.1
          have hStepBnd := adaptRemStepTime_step_le w sub.numCallers n_in n_out nAns_out R
            fuel' (if kindOf gq_in = 1 then c0' else c0' + 1)
            (if kindOf gq_in = 1 then c1' + 1 else c1')
            (stepFuel w R.tStep R.tStepK ws.game gq_in) (decide (kindOf gq_in = 1))
            (stepFuel_le_tStep w R.tStep R.tStepK ws.game gq_in)
            (by
              have hK := S.hStepFuelK gq_in hGQLen
              have hVal : (if decide (kindOf gq_in = 1) = true then 1 else 0) = (kindOf gq_in).val := by
                rcases kindOf gq_in with ⟨_ | _ | k, hk⟩ <;> simp at hk ⊢
              rw [hVal]; exact hK)
            (by by_cases hk : kindOf gq_in = 1 <;> simp [hk])
          have hMono : adaptRemStepTime w sub.numCallers n_in n_out nAns_out R
              (fuel' + 1) (if kindOf gq_in = 1 then c0' else c0' + 1)
              (if kindOf gq_in = 1 then c1' + 1 else c1') ≤
              adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 := by
            unfold adaptRemStepTime
            have h1 : (fuel' + 1) * (2 * R.tStep) ≤ qTot * (2 * R.tStep) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (if kindOf gq_in = 1 then c0' else c0' + 1) *
                (2 * (R.tStepK.getD 0 0 + ramKindIO w n_in)) ≤
                cnt0 * (2 * (R.tStepK.getD 0 0 + ramKindIO w n_in)) :=
              Nat.mul_le_mul_right _ (by by_cases hk : kindOf gq_in = 1 <;> simp [hk] at hKLt ⊢ <;> omega)
            have h3 : (if kindOf gq_in = 1 then c1' + 1 else c1') *
                (2 * (R.tStepK.getD 1 0 + ramKindIO w n_in)) ≤
                cnt1 * (2 * (R.tStepK.getD 1 0 + ramKindIO w n_in)) :=
              Nat.mul_le_mul_right _ (by by_cases hk : kindOf gq_in = 1 <;> simp [hk] at hKLt ⊢ <;> omega)
            have h4 := Nat.mul_le_mul_right
              (n_in + 21 * w + stageGameQueryGlue w sub.numCallers n_out nAns_out + 60)
              (show fuel' + 1 ≤ qTot by omega)
            have hMin : min ((fuel' + 1) * (2 * R.tStep))
                  ((if kindOf gq_in = 1 then c0' else c0' + 1) * (2 * (R.tStepK.getD 0 0 + ramKindIO w n_in)) +
                   (if kindOf gq_in = 1 then c1' + 1 else c1') * (2 * (R.tStepK.getD 1 0 + ramKindIO w n_in))) ≤
                min (qTot * (2 * R.tStep))
                  (cnt0 * (2 * (R.tStepK.getD 0 0 + ramKindIO w n_in)) +
                   cnt1 * (2 * (R.tStepK.getD 1 0 + ramKindIO w n_in))) :=
              le_min (le_trans (Nat.min_le_left _ _) h1)
                (le_trans (Nat.min_le_right _ _) (Nat.add_le_add h2 h3))
            exact Nat.add_le_add hMin h4
          have hC0Back : (if decide (kindOf gq_in = 1) = true then
              (if kindOf gq_in = 1 then c0' else c0' + 1)
              else (if kindOf gq_in = 1 then c0' else c0' + 1) - 1) = c0' := by
            by_cases hk : kindOf gq_in = 1 <;> simp [hk]
          have hC1Back : (if decide (kindOf gq_in = 1) = true then
              (if kindOf gq_in = 1 then c1' + 1 else c1') - 1
              else (if kindOf gq_in = 1 then c1' + 1 else c1')) = c1' := by
            by_cases hk : kindOf gq_in = 1 <;> simp [hk]
          rw [hC0Back, hC1Back] at hStepBnd
          omega
      | inFin pCtx =>
          have hLe := stagePhasePaused_bRem_le (phIdx := 2) (by decide) hP
          dsimp only [cFin] at hLe ⊢; omega
    pausedContShort := fun {wq cont bRem ctx c} hP a ha => by
      have hw0 : 0 < w := by have := G_geom.hw_lo; omega
      cases ctx with
      | inInit pCtx =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _, _, _, _⟩ := hP
          obtain ⟨_, _, _, ⟨fN, _, hH, hC, _⟩, hContEq⟩ := hAnsAll ⟨a, ha⟩
          rw [hContEq]
          refine allGameQueriesShortWhere_bind (ki_ramExec_short_of_halts_canon S.hLawOut hw0 fN _ hH hC)
            fun o ho => ?_
          obtain ⟨_, cEnd, rfl, hInv₀⟩ := support_restrictAnsAt_ramExec_of_halts hH o ho
          exact adaptLoop_short S (sub.comp ()) (sub.hShort ()) qTot cnt0 cnt1
            ⟨cEnd.data, cEnd.touched⟩ hInv₀
      | inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx =>
          obtain ⟨_, _, _, _, _, hP'⟩ := hP
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _, _, hLoc, _⟩ := hP'
          obtain ⟨_, _, _, ⟨fN, _, hH, hC, _⟩, hContEq⟩ := hAnsAll ⟨a, ha⟩
          rw [hContEq]
          refine allGameQueriesShortWhere_bind (ki_ramExec_short_of_halts_canon S.hLawOut hw0 fN _ hH hC)
            fun o ho => ?_
          obtain ⟨out, cEnd, rfl, hPairEnc, hOutLe, hInv'⟩ := support_restrictAnsAt_ramExec_of_halts hH o ho
          dsimp only [adaptTailAfterHandle, ramPhaseToPair]
          simp only [hOutLe, ↓reduceIte]
          have hSh : ShortAnsAt G_in ans_in gq_in (ws.game.decR gq_in out) :=
            shortAnsAt_of_pair_encode_append (ansG := ans_in) hOutLe hPairEnc
          exact adaptLoop_short S (subCont (ws.game.decR gq_in out))
            (sub.pausedContShort hLoc.1 _ hSh) fuel' c0' c1' ⟨cEnd.data, cEnd.touched⟩ hInv'
      | inFin pCtx =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _, _, _, _⟩ := hP
          obtain ⟨_, _, _, ⟨fN, _, hH, hC, _⟩, hContEq⟩ := hAnsAll ⟨a, ha⟩
          rw [hContEq]
          exact allGameQueriesShortWhere_bind (ki_ramExec_short_of_halts_canon S.hLawOut hw0 fN _ hH hC)
            fun _ _ => trivial
    execStart := fun hMode H hCF hProg Rel pR pI hPP sG Kh hSG hE =>
      (kiInner_step1_adapt_exec ansG_out n_out nAns_out j G_geom sub hSubCallers R hr₀ ws xIn
        kindOf qTot cnt0 cnt1 S hMode H hCF hProg Rel pR pI hPP sG Kh hSG hE).1
    execResume := fun hMode H hCF hProg Rel pR pI hPP sG Kh hSG hE =>
      (kiInner_step1_adapt_exec ansG_out n_out nAns_out j G_geom sub hSubCallers R hr₀ ws xIn
        kindOf qTot cnt0 cnt1 S hMode H hCF hProg Rel pR pI hPP sG Kh hSG hE).2 }

/-! ### Generic Semantic Properties of `adaptEval` (Zero `MPrim`, `eqOnAnsAt` Congruence, Honest Equivalence) -/

private theorem adaptLoop_mprim_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιT : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In : Type}
    {w n_in : ℕ} {ans_in : G_in.Domain → ℕ} {R : OracleRAMTransducer}
    {ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool}
    {kindOf : G_in.Domain → Fin 2} {ansG_out : G_out.Domain → ℕ}
    {Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG_out)).Domain → Prop}
    [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u))
    (hStepM : ∀ fuel' c0 c1 snap gq, Inv (fuel' + 1) c0 c1 snap →
      (BitCodec.encode gq).length ≤ n_in →
      (if kindOf gq = 1 then 0 < c1 else 0 < c0) →
      let c0' := if kindOf gq = 1 then c0 else c0 - 1
      let c1' := if kindOf gq = 1 then c1 - 1 else c1
      let phase := simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq))
      IsQueryBoundP phase P 0 ∧
      ∀ res ∈ support phase, Inv fuel' c0' c1' res.2)
    (hFinM : ∀ fuel c0 c1 snap b, Inv fuel c0 c1 snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
            (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin snap
            (ws.cAOut.encode b)))
        P 0)
    (oa : OracleComp (unifSpec + G_in) Bool) (hFit : AllQueriesFit n_in oa)
    (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r)
    (hInv : Inv fuel c0 c1 snap) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (adaptLoop w ans_in R ws kindOf fuel c0 c1
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) oa) snap))
      P 0 := by
  induction oa using OracleComp.inductionOn generalizing fuel c0 c1 snap with
  | pure b =>
      simp only [simulateQ_pure]
      change IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin snap
          (ws.cAOut.encode b) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits))) P 0
      rw [simulateQ_bind]
      exact AutoFlatlinkQuery.aflIsQueryBoundP_bind_add (n₁ := 0) (n₂ := 0)
        (hFinM fuel c0 c1 snap b hInv) fun _ _ => isQueryBoundP_pure _ _ 0
  | query_bind q cont ih =>
      rcases q with u | gq
      · rw [simulateQ_bind, simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftGameToPrim]
        change IsQueryBoundP (simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
          (OracleComp.queryBind (.inl u) (fun r => simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (cont r)))
          snap)) P 0
        unfold adaptLoop
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, restrictAnsAt]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out) _).query (.inl u)) >>=
          fun r => _) P 0
        rw [isQueryBoundP_query_bind_iff]
        have hPu := hPUnif u
        simp only [hPu, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun r => ih r (hFit r) fuel c0 c1 snap hInv
      · obtain ⟨hGQLen, hFitCont⟩ := hFit
        rw [simulateQ_bind, simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftGameToPrim]
        change IsQueryBoundP (simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
          (OracleComp.queryBind (.inr (.inr gq)) (fun a => simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (cont a)))
          snap)) P 0
        cases fuel with
        | zero => unfold adaptLoop; simp [isQueryBoundP_pure]
        | succ fuel' =>
            unfold adaptLoop
            by_cases hZ : (if kindOf gq = 1 then c1 else c0) = 0
            · simp only [hZ, ↓reduceIte, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
            · simp only [hZ, ↓reduceIte, simulateQ_bind]
              have hPos : if kindOf gq = 1 then 0 < c1 else 0 < c0 := by split_ifs at hZ ⊢ <;> omega
              obtain ⟨hQB, hSupp⟩ := hStepM fuel' c0 c1 snap gq hInv hGQLen hPos
              refine AutoFlatlinkQuery.aflIsQueryBoundP_bind_add (n₁ := 0) (n₂ := 0) hQB fun res hRes => ?_
              by_cases hLe : res.1.length ≤ ans_in gq
              · simp only [hLe, ↓reduceIte]; exact ih _ (hFitCont _) fuel' _ _ res.2 (hSupp res hRes)
              · simp only [hLe, ↓reduceIte, simulateQ_pure]; exact isQueryBoundP_pure _ _ _

/-- `adaptLoop` on `liftGameToPrim oa` factors through `simulateQ (restrictAnsAt ans_in) oa`
whenever `R.handleP` outputs canonical encodings (`BitCodec.encode ⟨gq, decR gq outBits⟩ = BitCodec.encode gq ++ outBits`). -/
private theorem adaptLoop_eq_of_eqOnAnsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιT : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In : Type}
    {w n_in : ℕ} {ans_in : G_in.Domain → ℕ} {R : OracleRAMTransducer}
    {ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool}
    {kindOf : G_in.Domain → Fin 2} {ansG_out : G_out.Domain → ℕ}
    {Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (hStepEnc : ∀ fuel' c0 c1 snap gq, Inv (fuel' + 1) c0 c1 snap →
      (BitCodec.encode gq).length ≤ n_in →
      (if kindOf gq = 1 then 0 < c1 else 0 < c0) →
      let c0' := if kindOf gq = 1 then c0 else c0 - 1
      let c1' := if kindOf gq = 1 then c1 - 1 else c1
      ∀ res ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq))),
        BitCodec.encode (⟨gq, ws.game.decR gq res.1⟩ : Σ q', G_in.Range q') =
          BitCodec.encode gq ++ res.1 ∧
        Inv fuel' c0' c1' res.2) :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G_in) Bool) (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r),
      Inv fuel c0 c1 snap →
      AllQueriesFit n_in oa₂ →
      eqOnAnsAt (spec := G_in) ans_in oa₁ oa₂ →
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (adaptLoop w ans_in R ws kindOf fuel c0 c1
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) oa₁) snap) =
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (adaptLoop w ans_in R ws kindOf fuel c0 c1
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) oa₂) snap) := by
  intro oa₁
  induction oa₁ using OracleComp.inductionOn with
  | pure b =>
      intro oa₂ fuel c0 c1 snap _ _ hEq
      rw [eqOnAnsAt_pure_left hEq]
  | query_bind q₁ cont₁ ih =>
      intro oa₂ fuel c0 c1 snap hInv hFit₂ hEq
      rcases q₁ with u₁ | gq₁
      · obtain ⟨cont₂, rfl, hcEq⟩ := eqOnAnsAt_queryBind_inl_left hEq
        have hLift₂ : simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in)
            (OracleComp.queryBind (spec := unifSpec + G_in) (.inl u₁) cont₂) =
            OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G_in)) (.inl u₁)
              (fun r => simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (cont₂ r)) := by
          change simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in)
            (liftM ((unifSpec + G_in).query (.inl u₁)) >>= cont₂) = _
          rw [simulateQ_bind, simulateQ_query]; rfl
        rw [simulateQ_bind, simulateQ_query, hLift₂]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftGameToPrim]
        change simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
            (OracleComp.queryBind (.inl u₁) _) snap) =
          simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
            (OracleComp.queryBind (.inl u₁) _) snap)
        unfold adaptLoop
        rw [simulateQ_bind, simulateQ_bind]
        exact bind_congr fun r => ih r (cont₂ r) fuel c0 c1 snap hInv (hFit₂ r) (hcEq r)
      · obtain ⟨cont₂, rfl, hcEq⟩ := eqOnAnsAt_queryBind_inr_left hEq
        obtain ⟨hGQ1Len, hFit₂Cont⟩ := hFit₂
        have hLift₂ : simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in)
            (OracleComp.queryBind (spec := unifSpec + G_in) (.inr gq₁) cont₂) =
            OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G_in)) (.inr (.inr gq₁))
              (fun a => simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (cont₂ a)) := by
          change simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in)
            (liftM ((unifSpec + G_in).query (.inr gq₁)) >>= cont₂) = _
          rw [simulateQ_bind, simulateQ_query]; rfl
        rw [simulateQ_bind, simulateQ_query, hLift₂]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftGameToPrim]
        change simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
            (OracleComp.queryBind (.inr (.inr gq₁)) _) snap) =
          simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
            (OracleComp.queryBind (.inr (.inr gq₁)) _) snap)
        cases fuel with
        | zero => unfold adaptLoop; rfl
        | succ fuel' =>
            unfold adaptLoop
            by_cases hZ : (if kindOf gq₁ = 1 then c1 else c0) = 0
            · simp only [hZ, ↓reduceIte]
            · simp only [hZ, ↓reduceIte, simulateQ_bind]
              have hPos : if kindOf gq₁ = 1 then 0 < c1 else 0 < c0 := by split_ifs at hZ ⊢ <;> omega
              refine bind_congr_of_forall_mem_support _ fun res hRes => ?_
              obtain ⟨hPE, hInv'⟩ := hStepEnc fuel' c0 c1 snap gq₁ hInv hGQ1Len hPos res hRes
              by_cases hLe : res.1.length ≤ ans_in gq₁
              · simp only [hLe, ↓reduceIte]
                have hSh := shortAnsAt_of_pair_encode_append (ansG := ans_in) hLe hPE
                exact ih _ _ fuel' _ _ res.2 hInv' (hFit₂Cont _) (hcEq _ hSh)
              · simp only [hLe, ↓reduceIte]

/-- Under `restrictHonest honestW`, whenever `oa` respects `(qTot, cnt0, cnt1)` and `R.handleP`
always returns answers `≤ ans_in gq` on honest support, `adaptEval` matches `R.evalKernel`! -/
private theorem adaptLoop_honest_eq_runRAMHandleLoop {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιT : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In : Type}
    {w n_in : ℕ} {ans_in : G_in.Domain → ℕ} {R : OracleRAMTransducer}
    {ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool}
    {kindOf : G_in.Domain → Fin 2}
    {honestW : ∀ q : (MPrimGA ℓ Pt + G_out).Domain, (MPrimGA ℓ Pt + G_out).Range q → Prop}
    {InvH : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop}
    (hStepHon : ∀ fuel' (rem : Fin 2 → ℕ) snap gq, InvH (fuel' + 1) rem snap →
      0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n_in →
      ∀ p ∈ supportHonest honestW
          (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        p.1.length ≤ ans_in gq ∧
        InvH fuel' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2) :
    ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      InvH fuel rem snap →
      AllQueriesFit n_in oa →
      IsQueryBoundP oa (fun q => q.isRight = true) fuel →
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      simulateQ (restrictHonest honestW)
        (adaptLoop w ans_in R ws kindOf fuel (rem 0) (rem 1)
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) oa) snap) =
      simulateQ (restrictHonest honestW)
        (MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa fuel snap >>=
          fun (aOut, snap') =>
            evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin snap'
              (ws.cAOut.encode aOut) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits)) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro fuel rem snap _ _ _ _
      simp only [simulateQ_pure, MainSecurity.runRAMHandleLoop, construct_pure, pure_bind]
      rfl
  | query_bind q cont ih =>
      intro fuel rem snap hInv hFit hQTot hKind
      rcases q with u | gq
      · rw [isQueryBoundP_query_bind_iff] at hQTot
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and] at hQTot
        have hKind' : ∀ r (k : Fin 2), IsQueryBoundP (cont r)
            (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k) := by
          intro r k
          have hk := hKind k
          rw [isQueryBoundP_query_bind_iff] at hk
          simp only [liftPred, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
            true_and] at hk
          exact hk r
        rw [simulateQ_bind, simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftGameToPrim]
        change simulateQ (restrictHonest honestW)
            (adaptLoop w ans_in R ws kindOf fuel (rem 0) (rem 1)
              (OracleComp.queryBind (.inl u) (fun r => simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (cont r))) snap) = _
        unfold adaptLoop
        conv_rhs => rw [MainSecurity.runRAMHandleLoop, construct_query_bind, bind_assoc]
        rw [simulateQ_bind, simulateQ_bind]
        simp only [simulateQ_query, simulateQ_HasQuery_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, restrictHonest]
        exact bind_congr fun r => ih r fuel rem snap hInv (hFit r) (hQTot r) (hKind' r)
      · obtain ⟨hGQLen, hFitCont⟩ := hFit
        rw [isQueryBoundP_query_bind_iff] at hQTot
        simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hQTot
        obtain ⟨hFPos, hQTotCont⟩ := hQTot
        have hKPos : 0 < rem (kindOf gq) := by
          have hk := hKind (kindOf gq)
          rw [isQueryBoundP_query_bind_iff] at hk
          simp only [liftPred, decide_true, not_true_eq_false, false_or, ↓reduceIte] at hk
          exact hk.1
        have hKindCont : ∀ a (k : Fin 2), IsQueryBoundP (cont a)
            (fun q => liftPred (fun t => decide (kindOf t = k)) q = true)
            (Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k) := by
          intro a k
          have hk := hKind k
          rw [isQueryBoundP_query_bind_iff] at hk
          by_cases heq : kindOf gq = k
          · subst heq
            simp only [liftPred, decide_true, not_true_eq_false, false_or, ↓reduceIte] at hk
            rw [Function.update_self]; exact hk.2 a
          · simp only [liftPred, decide_eq_false heq, Bool.false_eq_true, not_false_eq_true,
              true_or, ↓reduceIte, true_and] at hk
            rw [Function.update_of_ne (Ne.symm heq)]; exact hk a
        cases fuel with
        | zero => omega
        | succ fuel' =>
            rw [simulateQ_bind, simulateQ_query]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftGameToPrim]
            change simulateQ (restrictHonest honestW)
                (adaptLoop w ans_in R ws kindOf (fuel' + 1) (rem 0) (rem 1)
                  (OracleComp.queryBind (.inr (.inr gq)) (fun a => simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (cont a))) snap) = _
            unfold adaptLoop
            have hNZ : (if kindOf gq = 1 then rem 1 else rem 0) ≠ 0 := by
              by_cases hk : kindOf gq = 1
              · rw [hk] at hKPos; simp only [hk, ↓reduceIte]; omega
              · have h0 : kindOf gq = 0 := Fin.ext (by
                  have hlt := (kindOf gq).isLt
                  have hne : (kindOf gq).val ≠ 1 := fun h => hk (Fin.ext h)
                  omega)
                rw [h0] at hKPos; simp only [hk, ↓reduceIte]; omega
            simp only [hNZ, ↓reduceIte, MainSecurity.runRAMHandleLoop, construct_query_bind, bind_assoc, simulateQ_bind]
            refine bind_congr_of_forall_mem_support _ fun res hRes => ?_
            obtain ⟨hOutLe, hInv'⟩ := hStepHon fuel' rem snap gq hInv hKPos hGQLen res hRes
            simp only [hOutLe, ↓reduceIte]
            have hc0' : (if kindOf gq = 1 then rem 0 else rem 0 - 1) = Function.update rem (kindOf gq) (rem (kindOf gq) - 1) 0 := by
              rcases kindOf gq with ⟨_ | _ | m, hm⟩ <;> [simp; simp; omega]
            have hc1' : (if kindOf gq = 1 then rem 1 - 1 else rem 1) = Function.update rem (kindOf gq) (rem (kindOf gq) - 1) 1 := by
              rcases kindOf gq with ⟨_ | _ | m, hm⟩ <;> [simp; simp; omega]
            rw [hc0', hc1']
            simpa only [MainSecurity.runRAMHandleLoop, simulateQ_bind, bind_assoc] using
              ih (ws.game.decR gq res.1) fuel' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) res.2 hInv'
                (hFitCont _) (hQTotCont _) (hKindCont _)

end GenericAdaptStep

/-! ## §3. Concrete CLI Hop-1 Stage-1 Coroutine (`kiInner_cliHop1_adapt`) -/

section ConcreteCliHop1

private theorem hop1OnlyBhQBufOK_to_stage {S : Setup} {ℓ nIO rawLen : ℕ} {bs : List Bool}
    (h : hop1OnlyBhQBufOK S ℓ nIO rawLen bs) :
    stageQBufOKWhere (MPrimGA ℓ X25519Pt) (BhGA S ℓ) nIO (fun _ => True) rawLen bs := by
  obtain ⟨hRaw, bq, rfl⟩ := h
  exact ⟨hRaw, bq, trivial, rfl⟩

private theorem ramCanonQueriesWhere_hop1_to_stage {r : ℕ} {S : Setup} {ℓ w nIO T : ℕ}
    {p : RAMProgram r} {ansW : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (hop1OnlyBhQBufOK S ℓ nIO) p T ansW fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (stageQBufOKWhere (MPrimGA ℓ X25519Pt) (BhGA S ℓ) nIO (fun _ => True)) p T ansW fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hHere, hNext⟩ => by
      refine ⟨?_, fun st hst => ?_⟩
      · cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len o1 o2 =>
                simp only [hp] at hHere ⊢
                intro hT; exact hop1OnlyBhQBufOK_to_stage (hHere hT)
            | _ => trivial
      · cases st with
        | next c' => exact ramCanonQueriesWhere_hop1_to_stage (hNext (.next c') hst)
        | _ => trivial

private theorem splitQWithin_mono_adapt {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α}
    {qP₁ qP₂ wE₁ wE₂ qG₁ qG₂ : ℕ}
    (hP : qP₁ ≤ qP₂) (hW : wE₁ ≤ wE₂) (hG : qG₁ ≤ qG₂)
    (h : SplitQWithin w bPrim ansG bPrimWords t qP₁ wE₁ qG₁) :
    SplitQWithin w bPrim ansG bPrimWords t qP₂ wE₂ qG₂ := by
  induction t using OracleComp.inductionOn generalizing qP₁ qP₂ wE₁ wE₂ qG₁ qG₂ with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [SplitQWithin, construct_query_bind] at h ⊢
      rcases q with u | (pq | gq)
      · exact fun r => ih r hP hW hG (h r)
      · exact ⟨by omega, by omega, fun a => ih a (by omega) (by omega) hG (h.2.2 a)⟩
      · exact ⟨by omega, fun a => ih a hP hW (by omega) (h.2 a)⟩

private theorem splitQWithin_bind_zero_adapt {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {α β : Type}
    {t : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α}
    {k : α → OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) β}
    {qG : ℕ}
    (ht : SplitQWithin w bPrim ansG bPrimWords t 0 0 qG)
    (hk : ∀ a ∈ support t, SplitQWithin w bPrim ansG bPrimWords (k a) 0 0 0) :
    SplitQWithin w bPrim ansG bPrimWords (t >>= k) 0 0 qG := by
  induction t using OracleComp.inductionOn generalizing qG with
  | pure a =>
      simp only [pure_bind]
      exact splitQWithin_mono_adapt le_rfl le_rfl (Nat.zero_le _) (hk a (by simp))
  | query_bind q mx ih =>
      rw [bind_assoc]
      simp only [SplitQWithin, construct_query_bind] at ht ⊢
      rcases q with u | (pq | gq)
      · exact fun r => ih r (ht r) fun a ha => hk a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)
      · exact absurd ht.1 (by omega)
      · exact ⟨ht.1, fun a => ih a (ht.2 a) fun b hb => hk b ((mem_support_bind_iff _ _ _).2 ⟨a, by simp, hb⟩)⟩

private theorem stagePhaseQBound_of_onlyBh_aux {r : ℕ} {S : Setup} {ℓ w nIO T Q Sp : ℕ}
    {p : RAMProgram r} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (_hw0 : 0 < w) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w p T Q Sp
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) memOK post fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w (hop1OnlyBhQBufOK S ℓ nIO) p T
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) fuel c →
      SplitQWithin w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) 0
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)))
          (ramExec (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w p T c))
        0 0 (Q - c.queries) := by
  intro fuel
  induction fuel with
  | zero => intro _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c hH hC
      obtain ⟨hcT, hcQ, _, _, hQPre, hStep⟩ := hH
      obtain ⟨hCHere, hCNext⟩ := hC
      have hLt : c.time < T := by
        by_contra hNLt
        apply hStep .fault
        unfold ramStepWithin
        rcases hp : p[c.pc]? with _ | ins
        · simp [supportAnsAt]
        · have hPos : 1 ≤ ramInstrPreCost w RAMMacros.none ins c.data.regs := by
            cases ins <;> (dsimp [ramInstrPreCost]; omega)
          have hNP : ¬ (c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T) := by omega
          simp [hNP, supportAnsAt]
      rw [ramExec_step w p T c hLt, simulateQ_bind]
      have hNextStep : ∀ (st : RAMStep r),
          st ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)))
            (ramStepWithin (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none T p c)) →
          ∀ qG, (match st with | .next c' => Q - c'.queries ≤ qG | _ => True) →
          SplitQWithin w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) 0
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)))
              (match st with
               | .next c' => ramExec w p T c'
               | .halt out c' => pure (some (out, c'))
               | .fault => pure none))
            0 0 qG := by
        intro st hst qG hqG
        have hN := hStep st hst
        have hCN := hCNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt out c' => simp [SplitQWithin]
        | next c' =>
            exact splitQWithin_mono_adapt le_rfl le_rfl hqG (ih hN hCN)
      have hDet : ∀ (st : RAMStep r),
          ramStepWithin (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none T p c = pure st →
          (match st with | .next c' => c'.queries = c.queries | _ => True) →
          SplitQWithin w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) 0
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)))
              (ramStepWithin (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none T p c) >>= fun st =>
              simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
                  (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)))
                (match st with | .next c' => ramExec w p T c' | .halt out c' => pure (some (out, c')) | .fault => pure none))
            0 0 (Q - c.queries) := fun st hEq hQ => by
        rw [hEq, simulateQ_pure, pure_bind]
        exact hNextStep st (by rw [hEq]; simp) _ (by cases st <;> simp_all)
      cases hp : p[c.pc]? with
      | none => exact hDet .fault (by simp [ramStepWithin, hp]) trivial
      | some ins =>
        cases ins with
        | const _ _ | bin _ _ _ _ | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
            have hStep : ∃ st : RAMStep r, ramStepWithin (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none T p c = pure st ∧
                (match st with | .next c' => c'.queries = c.queries | _ => True) := by
              unfold ramStepWithin MainSecurity.ramStep; simp only [hp]
              repeat (first | exact ⟨_, rfl, trivial⟩ | exact ⟨_, rfl, rfl⟩ | split_ifs | simp only [pure_bind])
            obtain ⟨st, hEq, hQ⟩ := hStep; exact hDet st hEq hQ
        | rand d s =>
            unfold ramStepWithin; simp only [hp]
            split_ifs with hPre
            · rw [simulateQ_bind, bind_assoc]; unfold MainSecurity.ramStep; rw [hp]
              dsimp only
              simp only [simulateQ_bind, bind_assoc, simulateQ_HasQuery_query, restrictAnsAt]
              change SplitQWithin _ _ _ _ (liftM ((unifSpec + specAnsAt _ _).query (.inl _)) >>= _) 0 0 _
              simp only [SplitQWithin, construct_query_bind]; intro r
              simp only [simulateQ_pure, pure_bind]
              split_ifs with hFitR
              · dsimp only
                let c1 : RAMCfg _ := { c with pc := c.pc + 1, data := c.data.set d r.val, time := c.time + 1 }
                have hMemS : (if c.time + 1 ≤ T then RAMStep.next c1 else .fault) ∈
                    support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
                        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)))
                      (ramStepWithin (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none T p c)) := by
                  unfold ramStepWithin; simp only [hp, hPre, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]
                  refine ⟨.next c1, ?_, by dsimp only [c1]; split_ifs <;> simp⟩
                  unfold MainSecurity.ramStep; simp only [hp, simulateQ_bind, simulateQ_HasQuery_query, restrictAnsAt, mem_support_bind_iff]
                  exact ⟨r, by simp, by simp [c1, hFitR]⟩
                split_ifs with hT'
                · simp only [simulateQ_pure, pure_bind]
                  exact hNextStep (.next c1) (by simpa [hT'] using hMemS) _ le_rfl
                · simp only [simulateQ_pure, pure_bind]
                  exact hNextStep .fault (by simpa [hT'] using hMemS) _ trivial
              · simp
            · simp [SplitQWithin]
        | query ptr len outR outLen =>
            unfold ramStepWithin; simp only [hp]
            split_ifs with hPre
            · rw [simulateQ_bind, bind_assoc]; unfold MainSecurity.ramStep; rw [hp]
              dsimp only
              split_ifs with hFitQ
              · rw [hp] at hCHere; simp only [ramInstrPreCost] at hPre
                obtain ⟨_, bq, hBsEq⟩ := hCHere (by omega)
                have hDec : BitCodec.decode (α := (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (.inr bq, []) := by
                  rw [hBsEq]
                  change Option.map (fun x => (Sum.inr x.1, x.2))
                    (BitCodec.decode (α := (BhGA S ℓ).Domain) (BitCodec.encode bq)) = some (.inr bq, [])
                  rw [← List.append_nil (BitCodec.encode bq), lawful_bhGADomain S ℓ bq []]; rfl
                rw [hDec]; dsimp only
                simp only [simulateQ_bind, bind_assoc, simulateQ_HasQuery_query,
                  restrictAnsAt, map_eq_bind_pure_comp, Function.comp_apply, pure_bind]
                have hQPos : 1 ≤ Q - c.queries := by
                  unfold MainSecurity.ramQueryPreOK at hQPre; rw [hp] at hQPre; have := hQPre.1; omega
                change SplitQWithin _ _ _ _ (liftM ((unifSpec + specAnsAt _ _).query (Sum.inr (Sum.inr bq))) >>= _) 0 0 _
                simp only [SplitQWithin, construct_query_bind]
                refine ⟨hQPos, fun a => ?_⟩
                split_ifs with hFA
                · simp only [simulateQ_pure, pure_bind]
                  let bits := BitCodec.encode (⟨.inr bq, a.1⟩ : Σ q' : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain,
                    (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q')
                  let ws := packBits w bits
                  let c1 : RAMCfg _ :=
                    { pc := c.pc + 1
                      data := ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) ws⟩
                      time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                      queries := c.queries + 1
                      touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                        Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                  have hMemQ : (if c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ T then RAMStep.next c1 else .fault) ∈
                      support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
                          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)))
                        (ramStepWithin (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) w RAMMacros.none T p c)) := by
                    unfold ramStepWithin; simp only [hp, ramInstrPreCost, hPre, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]
                    refine ⟨.next c1, ?_, by dsimp only [c1]; split_ifs <;> simp⟩
                    unfold MainSecurity.ramStep
                    simp only [hp, hFitQ, ↓reduceIte, hDec, simulateQ_bind, simulateQ_HasQuery_query,
                      restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff]
                    exact ⟨a, by simp, by simp [Function.comp_apply, hFA, c1, ws, bits]⟩
                  split_ifs with hTA
                  · exact hNextStep (.next c1) (by dsimp only [ws, bits] at hMemQ; simpa [hTA] using hMemQ) (Q - c.queries - 1) (by dsimp [c1]; omega)
                  · exact hNextStep .fault (by dsimp only [ws, bits] at hMemQ; simpa [hTA] using hMemQ) _ trivial
                · simp
              · simp [SplitQWithin]
            · simp [SplitQWithin]

private theorem stagePhaseQBound_of_onlyBh {r : ℕ} {S : Setup} {ℓ w nIO T Q Sp : ℕ}
    {p : RAMProgram r} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hw0 : 0 < w)
    (hH : RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w p T Q Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) memOK post snap bs)
    (hC : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w (hop1OnlyBhQBufOK S ℓ nIO)
      p T (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) snap bs) :
    StagePhaseQBound (MPrimGA ℓ X25519Pt) (BhGA S ℓ) w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      p T ⟨0, Q, 0, 0⟩ snap bs := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  have hQ0 : c₀.queries = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
    injection hLoad with hEq; subst hEq; rfl
  unfold StagePhaseQBound evalRAMPhase
  rw [ramRunPhase_eq_ramExec, hLoad]
  dsimp only
  rw [simulateQ_bind]
  have hSQ := stagePhaseQBound_of_onlyBh_aux (S := S) (ℓ := ℓ) (nIO := nIO) hw0 hRun (hC c₀ hLoad)
  rw [hQ0, Nat.sub_zero] at hSQ
  exact splitQWithin_bind_zero_adapt hSQ fun o _ => by rcases o with _ | ⟨_, _⟩ <;> simp [SplitQWithin]

private theorem isQueryBoundP_zero_mprim_of_splitQWithin {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w : ℕ} {ansG : G.Domain → ℕ} {α : Type}
    {P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG)).Domain → Prop}
    [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u))
    (hPGame : ∀ gq, ¬ P (.inr (.inr gq)))
    {t : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG)) α} :
    ∀ {qG : ℕ},
      SplitQWithin w (mprimAnsBudget ℓ) ansG 0 t 0 0 qG →
      IsQueryBoundP t P 0 := by
  induction t using OracleComp.inductionOn with
  | pure _ => intro _ _; exact isQueryBoundP_pure _ _ _
  | query_bind q cont ih =>
      intro qG hSQ
      rw [isQueryBoundP_query_bind_iff]
      rcases q with u | (mpq | gq)
      · have hPu := hPUnif u
        simp only [hPu, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun r => ih r (hSQ r)
      · exact absurd hSQ.1 (by omega)
      · have hPg := hPGame gq
        simp only [hPg, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun a => ih a (hSQ.2 a)

private theorem simulateQ_restrictHonest_eq_of_restrictAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansB : spec.Domain → ℕ}
    {honestW : ∀ q : spec.Domain, spec.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt spec ansB q a)
    {α : Type} {t₁ t₂ : OracleComp (unifSpec + spec) α}
    (hEq : simulateQ (restrictAnsAt (spec := spec) ansB) t₁ =
      simulateQ (restrictAnsAt (spec := spec) ansB) t₂) :
    simulateQ (restrictHonest honestW) t₁ = simulateQ (restrictHonest honestW) t₂ := by
  let proj : QueryImpl (unifSpec + specAnsAt spec ansB)
      (OracleComp (unifSpec + Computational.Proofs.WordRAM.Form1.RestrictSupport.specWhere spec honestW)) :=
    fun q => match q with
      | .inl u => (query (spec := unifSpec + Computational.Proofs.WordRAM.Form1.RestrictSupport.specWhere spec honestW) (.inl u) :
          OracleComp _ _)
      | .inr sq => (fun a : { r : spec.Range sq // honestW sq r } => ⟨a.1, hImp sq a.1 a.2⟩) <$>
          (query (spec := unifSpec + Computational.Proofs.WordRAM.Form1.RestrictSupport.specWhere spec honestW) (.inr sq) :
            OracleComp _ _)
  have hFactor : ∀ t : OracleComp (unifSpec + spec) α,
      simulateQ proj (simulateQ (restrictAnsAt (spec := spec) ansB) t) =
        simulateQ (restrictHonest honestW) t := fun t => by
    induction t using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q cont ih =>
        rcases q with u | sq
        · rw [simulateQ_bind, simulateQ_query]
          conv_rhs => rw [simulateQ_bind, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt,
            restrictHonest, simulateQ_bind, simulateQ_HasQuery_query, proj]
          exact bind_congr fun r => ih r
        · rw [simulateQ_bind, simulateQ_query]
          conv_rhs => rw [simulateQ_bind, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt,
            restrictHonest, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
            simulateQ_bind, simulateQ_HasQuery_query, proj]
          exact bind_congr fun a => ih a.1
  rw [← hFactor t₁, ← hFactor t₂, hEq]

private theorem ramPhaseHaltsStepAt_of_memOK_lt_bank {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q Sp B : ℕ} {ansW : spec.Domain → ℕ}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    (hBLt : B ≤ bankSz w)
    (hPost : ∀ out sn, (∀ a ∈ sn.touched, a < B) → post₁ out sn → post₂ out sn)
    (h : RAMPhaseHaltsStepAt spec w p T Q Sp ansW (fun s => ∀ a ∈ s, a < B) post₁ snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w) post₂ snap bs := by
  have hCard : ∀ s : Finset ℕ, (∀ a ∈ s, a < B) → s.card ≤ bankSz w := fun s hs =>
    le_trans (Finset.card_le_card fun a ha => Finset.mem_range.2 (hs a ha))
      (by rw [Finset.card_range]; exact hBLt)
  obtain ⟨c₀, hLoad, hRun⟩ := h
  refine ⟨c₀, hLoad, ?_⟩
  have go : ∀ (fuel : ℕ) {c : RAMCfg r},
      ramRunHaltsAt spec w p T Q Sp ansW (fun s => ∀ a ∈ s, a < B) post₁ fuel c →
      ramRunHaltsAt spec w p T Q (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w) post₂ fuel c := by
    intro fuel
    induction fuel with
    | zero => intro _ hf; exact False.elim hf
    | succ fuel ih =>
        intro c ⟨ht, hq, _, hm, hpre, hnext⟩
        refine ⟨ht, hq, hCard c.touched hm, fun a ha => lt_of_lt_of_le (hm a ha) hBLt, ?_, fun st hst => ?_⟩
        · unfold MainSecurity.ramQueryPreOK at hpre ⊢
          cases hp : p[c.pc]? with
          | none => trivial
          | some ins =>
              cases ins with
              | query ptr len o1 o2 =>
                  simp only [hp] at hpre ⊢
                  exact ⟨hpre.1, hCard _ hpre.2.2, fun a ha => lt_of_lt_of_le (hpre.2.2 a ha) hBLt⟩
              | _ => trivial
        · cases st with
          | fault => exact hnext .fault hst
          | halt out c' =>
              obtain ⟨ht', hq', _, hm', hp'⟩ := hnext (.halt out c') hst
              exact ⟨ht', hq', hCard c'.touched hm', fun a ha => lt_of_lt_of_le (hm' a ha) hBLt,
                hPost out _ hm' hp'⟩
          | next c' => exact ih (hnext (.next c') hst)
  exact go T hRun

private theorem hop1_perQ_glue_le (w n nAns nIO : ℕ)
    (hw192 : w ≤ 192) (h1 : n ≤ nAns) (h2 : nAns ≤ nIO) (h3 : 14 ≤ nIO) :
    (63 * n + 21 * nAns + 2 * w + 40) +
      (n + 21 * w + (4 * nIO + 22 * nAns + 46 * w + 2 * (0 + 6) + 200) + 60) ≤
      1024 * (nIO + 1) := by
  linarith

private theorem hop1_stage_time_le
    {w nIO nAns qTot T_A tInit tFin subTB minStep qGlueA qGlueB c0s0 c1s1 ramT cExec : ℕ}
    (hSplit : tInit + (c0s0 + c1s1) + tFin ≤ ramT)
    (hMin : minStep ≤ 2 * (c0s0 + c1s1))
    (hGlue : qGlueA + qGlueB + 100 ≤ 1024 * ((qTot + 1) * (nIO + 1)))
    (hSub : subTB ≤ T_A + qGlueA + 10) :
    4 + stageInStepBound w (.constBits []) +
      stagePhaseCost w 0 nIO nAns tInit ⟨0, 0, 0, 0⟩ + 1 + subTB +
      (minStep + qGlueB) +
      (stagePhaseCost w 0 nIO nAns tFin ⟨0, 0, 0, 0⟩ + 20) + 20 ≤
    T_A + 4 * ramT + linkOverhead qTot nIO + 2 ^ 17 * cExec := by
  simp only [stageInStepBound, packBits_nil, List.length_nil, stagePhaseCost, linkOverhead,
    Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  linarith

private theorem hop1_timeBudget_aux
    {w n nIO nAns qTot c0 c1 T_A subTB ramT cExec kf0 kf1 : ℕ}
    (R_base : OracleRAMTransducer) (stepMax : Fin 2 → ℕ)
    (hSM0 : stepMax 0 = kf0 + ramKindIO w nIO)
    (hSM1 : stepMax 1 = kf1 + ramKindIO w nIO)
    (hw192 : w ≤ 192) (h1 : n ≤ nAns) (h2 : nAns ≤ nIO) (h3 : 14 ≤ nIO)
    (hSplit : (withKindFuels R_base [kf0, kf1]).tInit +
      (c0 * stepMax 0 + c1 * stepMax 1) +
      (withKindFuels R_base [kf0, kf1]).tFin ≤ ramT)
    (hSub : subTB ≤ T_A + qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10) :
    let R := withKindFuels R_base [kf0, kf1]
    4 + stageInStepBound w (.constBits []) +
      stagePhaseCost w 0 nIO nAns R.tInit ⟨0, 0, 0, 0⟩ + 1 + subTB +
      adaptRemStepTime w 0 n nIO nAns R qTot c0 c1 +
      (stagePhaseCost w 0 nIO nAns R.tFin ⟨0, 0, 0, 0⟩ + 20) + 20 ≤
    T_A + 4 * ramT + linkOverhead qTot nIO + 2 ^ 17 * cExec := by
  intro R
  have hIO : ramKindIO w n ≤ ramKindIO w nIO := by
    unfold ramKindIO
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right (le_trans h1 h2)) 1)
  have hTsk : R.tStepK = [kf0, kf1] := rfl
  have hK0 : R.tStepK.getD 0 0 + ramKindIO w n ≤ stepMax 0 := by
    rw [hTsk, hSM0]; simp only [List.getD_cons_zero]; omega
  have hK1 : R.tStepK.getD 1 0 + ramKindIO w n ≤ stepMax 1 := by
    rw [hTsk, hSM1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega
  have hMinLe : min (qTot * (2 * R.tStep))
      (c0 * (2 * (R.tStepK.getD 0 0 + ramKindIO w n)) +
       c1 * (2 * (R.tStepK.getD 1 0 + ramKindIO w n))) ≤
      2 * (c0 * stepMax 0 + c1 * stepMax 1) := by
    refine le_trans (Nat.min_le_right _ _) ?_
    have h0 : c0 * (2 * (R.tStepK.getD 0 0 + ramKindIO w n)) ≤ 2 * (c0 * stepMax 0) := by
      rw [Nat.mul_left_comm c0 2 _]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hK0)
    have h1' : c1 * (2 * (R.tStepK.getD 1 0 + ramKindIO w n)) ≤ 2 * (c1 * stepMax 1) := by
      rw [Nat.mul_left_comm c1 2 _]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hK1)
    rw [Nat.mul_add 2 (c0 * stepMax 0) (c1 * stepMax 1)]; exact Nat.add_le_add h0 h1'
  have hGlueSum :
      qTot * (63 * n + 21 * nAns + 2 * w + 40) +
      qTot * (n + 21 * w + stageGameQueryGlue w 0 nIO nAns + 60) + 100 ≤
      1024 * ((qTot + 1) * (nIO + 1)) := by
    dsimp only [stageGameQueryGlue]
    have hPerQ := hop1_perQ_glue_le w n nAns nIO hw192 h1 h2 h3
    have hMul := Nat.mul_le_mul_left qTot hPerQ
    have hExp : qTot * (1024 * (nIO + 1)) + 1024 * (nIO + 1) = 1024 * ((qTot + 1) * (nIO + 1)) := by
      ring
    have hDist : qTot * (63 * n + 21 * nAns + 2 * w + 40) +
        qTot * (n + 21 * w + (4 * nIO + 22 * nAns + 46 * w + 2 * (0 + 6) + 200) + 60) =
        qTot * ((63 * n + 21 * nAns + 2 * w + 40) +
        (n + 21 * w + (4 * nIO + 22 * nAns + 46 * w + 2 * (0 + 6) + 200) + 60)) :=
      (Nat.mul_add qTot _ _).symm
    omega
  dsimp only [adaptRemStepTime]
  exact hop1_stage_time_le hSplit hMinLe hGlueSum hSub

set_option maxHeartbeats 1600000 in
/-- Abstract-`P_sat` Stage-1 CLI Hop-1 assembly (`cliHop1_adapt_of_residualOK`): constructs
`KiStep1AdaptSpec`, proves `timeBudget ≤ cliTimeAdapted`, `0` `MPrimGA` queries, and
`deqOnAnsPred (bhGoodAns w S ℓ)` equivalence to `cliDslBA_hop1 S ℓ b qStart A`, WITHOUT ever
`whnf`-expanding `cliAdapterHop1PureSat`! -/
private theorem cliHop1_adapt_of_residualOK {S : Setup} {ℓ qep : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    {w n T_A : ℕ} (hwWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (qcSpec : CliHop1QueryCodecSpec S ℓ w hwWin)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps
      (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.hop1PureOpOK ℓ) P_sat)
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (hEval : ∀ (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)),
      simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ()) =
      cliDslBA_hop1 S ℓ b qStart A)
    (W0 : CliHop1PhaseWitness S ℓ P_sat.σ (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q)
    (hOK : CliHop1PhaseResidualOKOf S ℓ qep b qStart qs w n hwWin qcSpec P_sat W0)
    (hRespCli : ∀ (m : ℕ) (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain),
      W0.Reach m s → (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin)) qcSpec.A
          (wireEval P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          cliGameAnsBudget S ℓ qep gq)
    (hHaltS_cli : ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k →
      0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) k) →
      (∀ a ∈ snap.touched, a < ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)) →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      let R₁ := withKindFuels (compileRedB 35 w (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qcSpec.qc)
        P_sat W0.rc)
        [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), hop1KFuel1 (sessionIOBound ℓ qep n)]
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.handleP
        (stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq) 1 W0.S_mem
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
        (fun touched => ∀ a ∈ touched, a < ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
        (fun out snap' =>
          out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, (adapterWire S ℓ).game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            W0.Reach m s')
        snap (BitCodec.encode gq))
    (R_in : OracleRAMTransducer)
    (hR_in : R_in =
      withKindFuels (compileRedB 35 w (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qcSpec.qc)
        P_sat W0.rc)
        [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), hop1KFuel1 (sessionIOBound ℓ qep n)])
    (hSites :
      relocTransducer1BitsTight R_in ≤ 354000000 ∧
      R_in.initP.length + R_in.handleP.length + R_in.finishP.length ≤ 91721 ∧
      (advQuerySitesAux 0 R_in.initP).length < 2 ^ w ∧
      (advQuerySitesAux 0 R_in.handleP).length < 2 ^ w ∧
      (advQuerySitesAux 0 R_in.finishP).length < 2 ^ w)
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ X25519Pt spec_out ansOut mode clsP)
    {r_A slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (hSlotIO : wordsFor w (sessionIOBound ℓ qep n) ≤ slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A))
    (sub : KiInnerSub (G := BhCliGA S ℓ) PE (cliGameAnsBudget S ℓ qep) n (fun _ => True) Unit r_A w
      slotWords initP0 0)
    (hSubAIn : sub.aInLen = 0)
    (hSubNum : sub.numCallers = 0)
    (hSubTime : sub.timeBudget ≤ T_A + (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) *
      (63 * n + 21 * sessionGameAnsBound ℓ qep n + 2 * w + 40) + 10)
    (hSubEq : ∃ oa_ram : OracleComp (unifSpec + BhCliGA S ℓ) Bool,
      sub.comp () = simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ)) oa_ram ∧
      eqOnAnsAt (spec := BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep)
        oa_ram (cliGameAdversaryReassoc A)) :
    ∃ sub_ad : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n) (fun _ => True)
        Unit r_A w slotWords initP0 1,
      sub_ad.comp () = adaptEval w (cliGameAnsBudget S ℓ qep) R_in (adapterWire S ℓ)
        bhQueryKind () (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 0)
        (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 1) (sub.comp ()) ∧
      sub_ad.aInLen = 0 ∧
      sub_ad.numCallers = 3 ∧
      sub_ad.codeLen ≤ sub.codeLen + 2299000 ∧
      sub_ad.instrBitsBound ≤ sub.instrBitsBound + 354300000 ∧
      sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)))
          (sub_ad.comp ()))
        (fun q => q matches .inr (.inl _)) 0 ∧
      ∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
          (cliDslBA_hop1 S ℓ b qStart A)
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) (sub_ad.comp ())) := by
  let hw0 := hwPos hwWin
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let counts := bhKindCounts b qStart qDR
  let R := withKindFuels (compileRedB 35 w E EC P_sat W0.rc)
    [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
  let hr₀ : R.r ≤ 256 := by show numRegs ≤ 256; unfold numRegs; decide
  have hR_in' : R_in = R := hR_in
  rw [hR_in'] at hSites
  obtain ⟨hRelocBits, hLenTot, hSitesI, hSitesH, hSitesF⟩ := hSites
  have hw64 : 64 ≤ w := hwWin.1
  have hw192 : w ≤ 192 := hwWin.2
  have hPow := G_geom.pow_eq
  let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
  let P_base := compileRedB 35 w E EC P_sat W0.rc
  let ws := adapterWire S ℓ
  let ansW := ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ)
  have ⟨_, _, _, hReqI, hReqS, hReqF, hFixFuel, hReachI, hReachS,
    hXbI, hXbILe, hXbS, hXbF, hXbFLe, hFitsI, hFitsS, hFitsF, hFsLe,
    hDsI, hDsS, hDsF, hHaltI, hHaltS, hHaltF⟩ := hOK
  obtain ⟨hTimeLe, _, hStepFuelLe⟩ :=
    hop1_stepMax_and_time_bounds S ℓ qep b qStart qDR w n hw64 P_base hFixFuel
  have hWVal : (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w := by
    have hlog : Nat.log 2 ((16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
    exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).1 hlog
  have hRamLtBank : ramTime c_exec qTot nIO < bankSz w := by
    have : 16 * ramTime c_exec qTot nIO < 16 * bankSz w := by
      rw [hPow]
      exact lt_of_le_of_lt (le_trans (by omega : 16 * ramTime c_exec qTot nIO ≤ 16 * ramTime c_exec qTot nIO + nIO + 1)
        (Nat.le_mul_of_pos_right _ (by omega))) hWVal
    omega
  have hwRamLt : w * ramTime c_exec qTot nIO < 2 ^ w := by
    have : w * ramTime c_exec qTot nIO ≤ (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) := by
      calc w * ramTime c_exec qTot nIO = ramTime c_exec qTot nIO * w := by ring
        _ ≤ (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hRamGe : 65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 = ramTime c_exec qTot nIO := by
    simp [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hQTotLtBank : qTot < bankSz w := by
    have : qTot < (qTot + 1) * (nIO + 1) := by
      calc qTot < qTot + 1 := Nat.lt_succ_self _
        _ = (qTot + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hNIOLtBank : nIO < bankSz w := by
    have : nIO < (qTot + 1) * (nIO + 1) := by
      calc nIO < nIO + 1 := Nat.lt_succ_self _
        _ = 1 * (nIO + 1) := (Nat.one_mul _).symm
        _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
  have hNIO23 : 2 ^ 23 ≤ nIO := by dsimp [nIO, sessionIOBound]; omega
  have hC0LeQTot : counts 0 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hC1LeQTot : counts 1 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hPowImm : 2 ^ w < immCapC := by
    have : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    unfold immCapC; omega
  have hSplitSum : R.tInit + (counts 0 * hop1StepMax w S ℓ b qStart nIO 0 +
      counts 1 * hop1StepMax w S ℓ b qStart nIO 1) + R.tFin ≤ ramTime c_exec qTot nIO := by
    rw [Fin.sum_univ_two] at hTimeLe
    simpa [R, P_base, ks, withKindFuels, counts, qTot, qDR] using hTimeLe
  have hTInitLe : R.tInit ≤ ramTime c_exec qTot nIO := by omega
  have hTFinLe : R.tFin ≤ ramTime c_exec qTot nIO := by omega
  have hStepMaxLe : ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      (if bhQueryKind gq = 1 then 0 < counts 1 else 0 < counts 0) →
      stepFuel w R.tStep R.tStepK ws.game gq ≤ ramTime c_exec qTot nIO := by
    intro gq hL hPos
    have hK := hStepFuelLe gq hL
    have hProd : hop1StepMax w S ℓ b qStart nIO (bhQueryKind gq) ≤
        counts 0 * hop1StepMax w S ℓ b qStart nIO 0 +
        counts 1 * hop1StepMax w S ℓ b qStart nIO 1 := by
      rcases hk : bhQueryKind gq with ⟨_ | _ | m, hm⟩
      · have hP0 : 0 < counts 0 := by simp [hk] at hPos; exact hPos
        exact le_trans (Nat.le_mul_of_pos_left _ hP0) (Nat.le_add_right _ _)
      · have hP1 : 0 < counts 1 := by simp [hk] at hPos; exact hPos
        exact le_trans (Nat.le_mul_of_pos_left _ hP1) (Nat.le_add_left _ _)
      · omega
    exact le_trans hK (le_trans hProd (by clear * - hSplitSum; omega))
  have hLawPrim : LawfulBitCodec (MPrimGA ℓ X25519Pt).Domain :=
    lawful_mPrimG_domain ℓ X25519Pt lawful_x25519Pt
  let mkRem : ℕ → ℕ → Fin 2 → ℕ := fun c0 c1 k => if k = 0 then c0 else c1
  have hMkRemCounts : mkRem (counts 0) (counts 1) = counts := by
    funext k; fin_cases k <;> rfl
  have hMkRemLe : ∀ (c0 c1 : ℕ), c0 ≤ counts 0 → c1 ≤ counts 1 →
      ∀ k : Fin 2, mkRem c0 c1 k ≤ counts k := by
    intro c0 c1 h0 h1 k; fin_cases k <;> simpa [mkRem]
  have hUpdMkRem : ∀ (c0 c1 : ℕ) (gq : (BhCliGA S ℓ).Domain),
      Function.update (mkRem c0 c1) (bhQueryKind gq) (mkRem c0 c1 (bhQueryKind gq) - 1) =
        mkRem (if bhQueryKind gq = 1 then c0 else c0 - 1)
              (if bhQueryKind gq = 1 then c1 - 1 else c1) := by
    intro c0 c1 gq; funext k
    rcases hk : bhQueryKind gq with ⟨_ | _ | m, hm⟩
    · fin_cases k <;> simp [mkRem]
    · fin_cases k <;> simp [mkRem]
    · omega
  let Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop := fun fuel c0 c1 snap =>
    fuel ≤ qTot ∧ c0 ≤ counts 0 ∧ c1 ≤ counts 1 ∧
    (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) ∧
    ∃ s, W0.InvN fuel (mkRem c0 c1) snap s ∧ W0.Reach fuel s
  have hStepFuelK' : ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R.tStep R.tStepK ws.game gq ≤
        R.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n := by
    intro gq hL
    have hKeq : R.tStepK = [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO] := rfl
    have hSF : stepFuel w R.tStep R.tStepK ws.game gq ≤
        R.tStepK.getD (bhQueryKind gq).val 0 +
          MainSecurity.runnerIOK * ((BitCodec.encode gq).length / w + 1) := by
      unfold stepFuel
      rw [hKeq]
      dsimp only
      have hG : [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO].getD (ws.game.kind gq) R.tStep =
          [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO].getD (bhQueryKind gq).val 0 := by
        have hK : ws.game.kind gq = (bhQueryKind gq).val := rfl
        rw [hK]; rcases bhQueryKind gq with ⟨_ | _ | m, hm⟩ <;> [rfl; rfl; omega]
      rw [hG]
      exact Nat.min_le_right _ _
    have hIOg : MainSecurity.runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w n := by
      unfold ramKindIO; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hL) 1)
    exact le_trans hSF (Nat.add_le_add_left hIOg _)
  have hInitAll :
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R.initP R.tInit 0 (bankSz w)
        ansW (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap₀ => Inv qTot (counts 0) (counts 1) snap₀)
        (RAMSnapshot.empty R.r) [] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (stageQBufOKWhere (MPrimGA ℓ X25519Pt) (BhGA S ℓ) nIO (fun _ => True)) R.initP R.tInit
        ansW (RAMSnapshot.empty R.r) [] ∧
      StagePhaseQBound (MPrimGA ℓ X25519Pt) (BhGA S ℓ) w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
        R.initP R.tInit ⟨0, 0, 0, 0⟩ (RAMSnapshot.empty R.r) [] := by
    have hEncU : BitCodec.encode () = ([] : List Bool) := rfl
    have hIH0 := hHaltI.1; have hIC0 := hHaltI.2
    rw [hEncU] at hIH0 hIC0
    refine ⟨?_,
      fun c₀ hL => ramCanonQueriesWhere_hop1_to_stage (hIC0 c₀ hL),
      stagePhaseQBound_of_onlyBh hw0 hIH0 hIC0⟩
    refine ramPhaseHaltsStepAt_of_memOK_lt_bank (le_of_lt hRamLtBank) ?_ hIH0
    rintro _ snap₀ hm ⟨s₀, hI₀, hR₀⟩
    exact ⟨le_rfl, le_rfl, le_rfl, hm, s₀, hMkRemCounts.symm ▸ hI₀, hR₀⟩
  have hStepAll : ∀ (fuel' c0 c1 : ℕ) (snap : RAMSnapshot R.r),
      Inv (fuel' + 1) c0 c1 snap →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      (if bhQueryKind gq = 1 then 0 < c1 else 0 < c0) →
        let T_g := stepFuel w R.tStep R.tStepK ws.game gq
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R.handleP T_g 1 (bankSz w)
          ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', (BhCliGA S ℓ).Range q') =
              BitCodec.encode gq ++ outBits ∧
            outBits.length ≤ cliGameAnsBudget S ℓ qep gq ∧
            Inv fuel' c0' c1' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
          (stageQBufOKWhere (MPrimGA ℓ X25519Pt) (BhGA S ℓ) nIO (fun _ => True)) R.handleP T_g
          ansW snap (BitCodec.encode gq) ∧
        StagePhaseQBound (MPrimGA ℓ X25519Pt) (BhGA S ℓ) w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
          R.handleP T_g ⟨0, 1, 0, 0⟩ snap (BitCodec.encode gq) := by
    intro fuel' c0 c1 snap ⟨hFLe, hC0Le, hC1Le, hTch, s, hI, hR⟩ gq hLen hPosK
    have hPosRem : 0 < mkRem c0 c1 (bhQueryKind gq) := by
      rcases hk : bhQueryKind gq with ⟨_ | _ | m, hm⟩
      · simp [hk] at hPosK; simpa [mkRem] using hPosK
      · simp [hk] at hPosK; simpa [mkRem] using hPosK
      · omega
    obtain ⟨hSH0, hSC0⟩ := hHaltS fuel' (mkRem c0 c1) snap s gq (Nat.lt_of_succ_le hFLe)
      hPosRem (hMkRemLe c0 c1 hC0Le hC1Le) hTch hI hR hLen
    have hSH_cli := hHaltS_cli fuel' (mkRem c0 c1) snap s gq (Nat.lt_of_succ_le hFLe)
      hPosRem (hMkRemLe c0 c1 hC0Le hC1Le) hTch hI hR hLen
    refine ⟨?_,
      fun c₀ hL => ramCanonQueriesWhere_hop1_to_stage (hSC0 c₀ hL),
      stagePhaseQBound_of_onlyBh hw0 hSH0 hSC0⟩
    refine ramPhaseHaltsStepAt_of_memOK_lt_bank (le_of_lt hRamLtBank) ?_ hSH_cli
    rintro outBits snap' hm ⟨hLenCli, hPairEq, s', hI', hR'⟩
    rw [hUpdMkRem c0 c1 gq] at hI'
    refine ⟨hPairEq.symm, hLenCli, Nat.le_of_succ_le hFLe,
      by split_ifs <;> omega,
      by split_ifs <;> omega,
      hm, s', hI', hR'⟩
  have hFinAll : ∀ (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r),
      Inv fuel c0 c1 snap →
      ∀ bOut : Bool,
        RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R.finishP R.tFin 0 (bankSz w)
          ansW (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [bOut] ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
          (stageQBufOKWhere (MPrimGA ℓ X25519Pt) (BhGA S ℓ) nIO (fun _ => True)) R.finishP R.tFin
          ansW snap [bOut] ∧
        StagePhaseQBound (MPrimGA ℓ X25519Pt) (BhGA S ℓ) w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
          R.finishP R.tFin ⟨0, 0, 0, 0⟩ snap [bOut] := by
    intro fuel c0 c1 snap ⟨hFLe, hC0Le, hC1Le, hTch, s, hI, hR⟩ bOut
    have hEncB : BitCodec.encode bOut = [bOut] := rfl
    obtain ⟨hFH0, hFC0⟩ := hHaltF fuel (mkRem c0 c1) snap s bOut hFLe (hMkRemLe c0 c1 hC0Le hC1Le) hTch hI hR
    rw [hEncB] at hFH0 hFC0
    exact ⟨ramPhaseHaltsStepAt_of_memOK_lt_bank (le_of_lt hRamLtBank) (fun _ _ _ _ => trivial) hFH0,
      fun c₀ hL => ramCanonQueriesWhere_hop1_to_stage (hFC0 c₀ hL),
      stagePhaseQBound_of_onlyBh hw0 hFH0 hFC0⟩
  let S_ad : KiStep1AdaptSpec PE n nAns (cliGameAnsBudget S ℓ qep) (bhAnsBudgetTight S ℓ) nIO nAns
      (⟨0, by decide⟩ : Fin 8) G_geom sub R hr₀ ws () bhQueryKind
      qTot (counts 0) (counts 1) Inv :=
    { hLawPrim := hLawPrim
      hLawOut := lawful_bhGADomain S ℓ
      hInEnc := rfl
      hAOutEnc := fun _ => rfl
      hOutDec := fun _ => rfl
      hGameEnc := fun _ => rfl
      hSubAInLen := hSubAIn
      hMask := fun _ _ _ gq hUnp =>
        (bhQueryKind_mask_iff_cli (by omega) gq hUnp).trans decide_eq_true_iff.symm
      hSlotIn := le_trans (wordsFor_mono w (le_trans hnLeAns hnAnsLeIO)) hSlotIO
      hFitIn := by unfold Fits; omega
      hAnsInLe := cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n
      hFitNAnsIn := by unfold Fits; omega
      hNAnsInSmall := by omega
      hSlotOut := hSlotIO
      hAnsOutLe := fun gq _ => bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n gq
      hFitTotOut := by unfold Fits; omega
      hBufOut := by
        have hW : wordsFor w (nIO + nAns) ≤ nIO + nAns := wordsFor_le_self w (nIO + nAns)
        have h2NIO : 2 * nIO ≤ ramTime c_exec qTot nIO := by
          have : nIO ≤ (qTot + 1) * (nIO + 1) := by
            calc nIO ≤ 1 * (nIO + 1) := by omega
              _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
          clear * - hRamGe this; omega
        clear * - hW hnAnsLeIO h2NIO hRamLtBank; omega
      hInitP0Pres := hInitP0Pres
      hSitesInit := hSitesI
      hSitesHandle := hSitesH
      hSitesFin := hSitesF
      hTInitBank := le_trans hTInitLe (le_of_lt hRamLtBank)
      hwTInit := lt_of_le_of_lt (Nat.mul_le_mul_left w hTInitLe) hwRamLt
      hTStepBank := fun gq hL hPos => le_trans (hStepMaxLe gq hL hPos) (le_of_lt hRamLtBank)
      hwTStep := fun gq hL hPos => lt_of_le_of_lt (Nat.mul_le_mul_left w (hStepMaxLe gq hL hPos)) hwRamLt
      hTFinBank := le_trans hTFinLe (le_of_lt hRamLtBank)
      hwTFin := lt_of_le_of_lt (Nat.mul_le_mul_left w hTFinLe) hwRamLt
      hStepFuelK := hStepFuelK'
      hQFit := by unfold Fits; omega
      hQSmall := by omega
      hC0Fit := by unfold Fits; omega
      hC0Small := by omega
      hC1Fit := by unfold Fits; omega
      hC1Small := by omega
      hInit := hInitAll
      hStep := hStepAll
      hFin := hFinAll }
  have hEqEval :
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW)
        (adaptEval w (cliGameAnsBudget S ℓ qep) R ws bhQueryKind () qTot (counts 0) (counts 1) (sub.comp ())) =
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW)
        (adaptEval w (cliGameAnsBudget S ℓ qep) R ws bhQueryKind () qTot (counts 0) (counts 1)
          (simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ))
            (cliGameAdversaryReassoc A))) := by
    obtain ⟨oa_ram, hSubComp, hEqRam⟩ := hSubEq
    dsimp only [adaptEval]; rw [hSubComp, simulateQ_bind, simulateQ_bind]
    refine bind_congr_of_forall_mem_support _ fun res₀ hRes₀ =>
      adaptLoop_eq_of_eqOnAnsAt (n_in := n)
        (fun fuel' c0 c1 snap gq hInv hLen hPos res hRes =>
          let ⟨h1, _, h3⟩ := support_restrictAnsAt_evalRAMPhase_of_halts (hStepAll fuel' c0 c1 snap hInv gq hLen hPos).1 res hRes
          ⟨h1, h3⟩)
        oa_ram (cliGameAdversaryReassoc A) qTot (counts 0) (counts 1) res₀.2
        (support_restrictAnsAt_evalRAMPhase_of_halts hInitAll.1 res₀ hRes₀) hFitA hEqRam
  let sub_ad := kiInner_step1_adapt (bhAnsBudgetTight S ℓ) nIO nAns ⟨0, by decide⟩ G_geom
    sub (by rw [hSubNum]; unfold immCapC; decide) R hr₀ ws () bhQueryKind
    qTot (counts 0) (counts 1) S_ad
  refine ⟨sub_ad, by rw [hR_in']; rfl, rfl, by change sub.numCallers + 3 = 3; rw [hSubNum], ?_, ?_, ?_, ?_, ?_⟩
  · change adaptCodeLen r_A ⟨0, by decide⟩ R hr₀ sub.codeLen w ≤ sub.codeLen + 2299000
    have hUI := Computational.Proofs.WordRAM.Link.BankedChainStages.stageUnitLen2_le_len r_A ⟨0, by decide⟩ hr₀ R.initP
    have hUH := Computational.Proofs.WordRAM.Link.BankedChainStages.stageUnitLen2_le_len r_A ⟨0, by decide⟩ hr₀ R.handleP
    have hUF := Computational.Proofs.WordRAM.Link.BankedChainStages.stageUnitLen2_le_len r_A ⟨0, by decide⟩ hr₀ R.finishP
    have hStageInLen : stageInCodeLen w (.constBits []) = 4 := by simp [stageInCodeLen, packBits_nil]
    dsimp only [adaptCodeLen, adaptRawBridgeOff, stage1AbortCodeLen, stage1AbortRawBridgeOff]
    rw [hStageInLen]; clear * - hUI hUH hUF hLenTot; omega
  · change sub.instrBitsBound + relocTransducer1BitsTight R + 130000 ≤ sub.instrBitsBound + 354300000
    clear * - hRelocBits; omega
  · change 4 + stageInStepBound w (.constBits []) +
        stagePhaseCost w sub.numCallers nIO nAns R.tInit ⟨0, 0, 0, 0⟩ + 1 + sub.timeBudget +
        adaptRemStepTime w sub.numCallers n nIO nAns R qTot (counts 0) (counts 1) +
        (stagePhaseCost w sub.numCallers nIO nAns R.tFin ⟨0, 0, 0, 0⟩ + 20) + 20 ≤
      T_A + 4 * ramTime c_exec qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * c_exec
    rw [hSubNum]
    exact hop1_timeBudget_aux P_base (hop1StepMax w S ℓ b qStart nIO)
      (by unfold hop1StepMax; exact Matrix.cons_val_zero _ _)
      (by unfold hop1StepMax; rw [Matrix.cons_val_one, Matrix.cons_val_zero])
      hw192 hnLeAns hnAnsLeIO (le_trans (by decide) hNIO23) hSplitSum hSubTime
  · change IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW)
      (adaptEval w (cliGameAnsBudget S ℓ qep) R ws bhQueryKind () qTot (counts 0) (counts 1) (sub.comp ()))) _ 0
    rw [hEqEval]; dsimp only [adaptEval, ansW]; rw [simulateQ_bind]
    have hEncU : ws.cIn.encode () = [] := rfl
    rw [hEncU]
    refine AutoFlatlinkQuery.aflIsQueryBoundP_bind_add
      (P := fun q => (match q with | .inr (.inl _) => true | _ => false) = true) (n₁ := 0) (n₂ := 0)
      (isQueryBoundP_zero_mprim_of_splitQWithin (fun _ => by simp) (fun _ => by simp) hInitAll.2.2)
      fun res₀ hRes₀ => adaptLoop_mprim_zero (n_in := n) (ans_in := cliGameAnsBudget S ℓ qep) (ansG_out := bhAnsBudgetTight S ℓ)
        (fun _ => by simp)
        (fun fuel' c0 c1 snap gq hInv hLen hPos =>
          ⟨isQueryBoundP_zero_mprim_of_splitQWithin (fun _ => by simp) (fun _ => by simp)
              (hStepAll fuel' c0 c1 snap hInv gq hLen hPos).2.2,
           fun res hRes => (support_restrictAnsAt_evalRAMPhase_of_halts (hStepAll fuel' c0 c1 snap hInv gq hLen hPos).1 res hRes).2.2⟩)
        (fun fuel c0 c1 snap bOut hInv =>
          isQueryBoundP_zero_mprim_of_splitQWithin (fun _ => by simp) (fun _ => by simp) (hFinAll fuel c0 c1 snap hInv bOut).2.2)
        (cliGameAdversaryReassoc A) hFitA qTot (counts 0) (counts 1) res₀.2
        (support_restrictAnsAt_evalRAMPhase_of_halts hInitAll.1 res₀ hRes₀)
  · intro X hP MP
    obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA_inst
    have hIsRight : IsQueryBoundP (cliGameAdversaryReassoc A) (fun q => q.isRight = true) qTot := by
      convert hQTotA using 2; rename_i q; rcases q with _ | _ <;> rfl
    let eW := adapterWireIsoR S ℓ w hw0
    obtain ⟨hInitOK, hStepOK_canon, hRemUpd, hAnsHonest', hHonestKernelEq⟩ :=
      AutoFlatlinkTwoKind.hop1_phaseOK_and_kernelEq S ℓ qep b qStart qs w n hwWin qcSpec P_sat
        (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.hop1PureOpOK ℓ) hOps
        (hop1EMF_extOKOn ℓ w 35 hw64 (by norm_num)) hU W0 hOK
    let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
      hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW q a
    have hKernelEq := hHonestKernelEq A hA_inst hFitA
    have hSubToA := simulateQ_restrictHonest_eq_of_restrictAnsAt (honestW := honestW') (fun _ _ h => h.2) hEqEval
    let InvH : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop := fun m rem snap =>
      m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧ ∃ s, W0.InvN m rem snap s ∧ W0.Reach m s
    have hAToKernel :
        simulateQ (restrictHonest honestW')
          (adaptEval w (cliGameAnsBudget S ℓ qep) R ws bhQueryKind () qTot (counts 0) (counts 1)
            (simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ))
              (cliGameAdversaryReassoc A))) =
        simulateQ (restrictHonest honestW')
          (R.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot) := by
      dsimp only [adaptEval, OracleRAMTransducer.evalKernel]
      rw [simulateQ_bind, simulateQ_bind]
      refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
      have hInvH₀ : InvH qTot counts p₀.2 := by
        obtain ⟨v₀, hv₀G, _, _, hI₀⟩ := phaseOK_support_of_answersIn eW w RAMMacros.none
          (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R.initP R.tInit (RAMSnapshot.empty numRegs)
          (BitCodec.encode ()) P_sat.init (.cons () .nil) id _ hInitOK
          (restrictHonest honestW') hAnsHonest' p₀ hp₀
        exact ⟨le_rfl, fun _ => le_rfl, v₀.2, hI₀, hReachI v₀ hv₀G⟩
      have hLoopEq := adaptLoop_honest_eq_runRAMHandleLoop (n_in := n) (ans_in := cliGameAnsBudget S ℓ qep) (R := R)
        (ws := ws) (kindOf := bhQueryKind) (honestW := honestW') (InvH := InvH)
        (fun fuel' rem snap gq ⟨hqLe, hrem, s, hI, hR⟩ hpos hlen p hp => by
          have hStepM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
            R.handleP (hFsLe gq hlen) snap (ws.game.encQ gq) P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
            (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
              (W0.InvN fuel' (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1))))
            (hStepOK_canon fuel' rem gq snap s (Nat.lt_of_succ_le hqLe) hpos hrem hlen hI hR)
          obtain ⟨v, hvG, _, hPairEq, hDecEq, _, hI'⟩ := phaseOKG_support_of_answersIn eW w RAMMacros.none
            (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R.handleP _ snap (BitCodec.encode gq)
            P_sat.handle _ id _ hStepM (restrictHonest honestW') hAnsHonest' p hp
          have hOutEq : p.1 = @BitCodec.encode ((BhCliGA S ℓ).Range gq)
              (_root_.MainSecurity.OracleRangeCodec.codec gq)
              ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) := by
            have h1 := hPairEq
            rw [hDecEq] at h1
            dsimp only [id] at h1
            rw [← encode_bhCli_sigma_eq gq ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)] at h1
            exact List.append_cancel_left h1
          have hLenCli : p.1.length ≤ cliGameAnsBudget S ℓ qep gq := by
            rw [hOutEq]
            exact hRespCli (fuel' + 1) s gq hR hlen v hvG
          exact ⟨hLenCli, Nat.le_of_succ_le hqLe, hRemUpd rem gq hrem, v.2, hI',
            hReachS fuel' s (Nat.lt_of_succ_le hqLe) hR gq hlen v hvG⟩)
        (cliGameAdversaryReassoc A) qTot counts p₀.2 hInvH₀ hFitA hIsRight hKindA
      have hDecUnit : ws.cAIn.decodeOut p₀.1 = () := rfl
      simpa only [hDecUnit, bind_assoc] using hLoopEq
    have hHonestEq :
        simulateQ (restrictHonest honestW') (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ()) =
        simulateQ (restrictHonest honestW')
          (adaptEval w (cliGameAnsBudget S ℓ qep) R ws bhQueryKind () qTot (counts 0) (counts 1) (sub.comp ())) :=
      hKernelEq.trans (hSubToA.trans hAToKernel).symm
    have hTreeEq := eqOnAnsPred_simMPrimAdv_of_restrictHonest S ℓ (modelPrims X realPEParams) hP
      (modelPrims_spqrOutBounded X realPEParams) hHonestEq
    exact deqOnAnsPred.of_eqOnAnsPred
      ((congrArg (simulateQ (restrictAnsPred (bhGoodAns w S ℓ))) (hEval MP A)).symm.trans hTreeEq)

/-- **Concrete Stage-1 CLI Hop-1 Coroutine (`kiInner_cliHop1_adapt`):**
wraps any native CLI game adversary `A` (`GameAdvRAMWithinBudget`) with the concrete Hop-1 CLI
adapter transducer `cliHop1Transducer`, producing a depth-1 `KiInnerSub` with:
* `instrBitsBound ≤ 512 * D_A + 354,500,000` bits (`≈ 42.3 MiB` additive overhead),
* `timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n` (exact `1×`),
* `numCallers = 3`, `aInLen = 0`, `codeLen ≤ 15 * D_A + 2,300,000`,
* `0` `MPrimGA` queries under `restrictAnsAt`, and
* `deqOnAnsPred (bhGoodAns w S ℓ)` equivalence to `cliDslBA_hop1 S ℓ b qStart A`. -/
theorem kiInner_cliHop1_adapt
    (S : Setup) (hS : SetupFits32 S) (ℓ qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n T_A D_A : ℕ) (hwWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (hFitDA : Fits w D_A)
    {slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (hSlotIO : wordsFor w (sessionIOBound ℓ qep n) ≤ slotWords)
    (hSlotA : wordsFor w (n + sessionGameAnsBound ℓ qep n + 1) ≤ slotWords)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hRamA : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A)) :
    ∃ (r_A : ℕ) (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
      (g_ad : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) Bool),
      natFieldBits r_A ≤ D_A ∧
      (∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r) ∧
      (∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
        (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
        (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) g_ad)
        (fun q => q matches .inr (.inl _)) 0 ∧
      (∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
          (cliDslBA_hop1 S ℓ b qStart A)
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) g_ad)) ∧
      ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
        [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
        {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
        (PE : KiPrimEnv ℓ X25519Pt spec_out ansOut mode clsP),
        ∃ sub_ad : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n)
            (fun _ => True) Unit r_A w slotWords initP0 1,
          sub_ad.comp () = g_ad ∧
          sub_ad.aInLen = 0 ∧
          sub_ad.numCallers = 3 ∧
          sub_ad.codeLen ≤ 15 * D_A + 2300000 ∧
          natFieldBits r_A + sub_ad.instrBitsBound ≤ 512 * D_A + 354500000 ∧
          sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n := by
  let hw0 := hwPos hwWin
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hProgBits, hCompA⟩, hFitA⟩ := hRamA
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  have hLenA : p_A.length ≤ (p_A.map ramInstrBits).sum := by
    have go : ∀ xs : RAMProgram r_A, xs.length ≤ (xs.map ramInstrBits).sum := fun xs => by
      induction xs with
      | nil => simp
      | cons ins rest ih =>
          have hPos : 1 ≤ ramInstrBits ins := by
            cases ins with
            | branch cnd _ => cases cnd <;> (dsimp [ramInstrBits]; omega)
            | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | rand _ _
            | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => dsimp [ramInstrBits]; omega
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact go p_A
  have hSumA : (p_A.map ramInstrBits).sum ≤ D_A := by
    unfold ramProgramBits at hProgBits; omega
  have hSitesA : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have hQH := advQH_sum_le_length 0 p_A
    unfold Fits at hFitDA; omega
  have hFitTotA : Fits w (n + nAns + 1) := by
    have hWVal : (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w := by
      have hlog : Nat.log 2 ((16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1)) < w :=
        Nat.lt_of_succ_le hW
      exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).1 hlog
    have hNIOLt : nIO < 2 ^ w := by
      have : nIO < (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) :=
        lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
    have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
    have hRamGe : 1024 * ((qTot + 1) * (nIO + 1)) ≤ ramTime c_exec qTot nIO := by
      simp [ramTime, ramTimeK, ramQueryIOK, ramTime0]; omega
    have h16 : 16 * (1024 * (nIO + 1)) < 2 ^ w := by
      have h1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := by
        calc nIO + 1 = 1 * (nIO + 1) := (Nat.one_mul _).symm
          _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : 16 * (1024 * (nIO + 1)) ≤ (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) := by
        exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    unfold Fits; omega
  have hLawCli : LawfulBitCodec (BhCliGA S ℓ).Domain :=
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker.lawful_bhCliGA_domain S ℓ
  let initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop :=
    fun mem regs => (∀ a < bankSz w, mem a = 0) ∧ ∀ k : Fin r_A, regs k = 0
  have hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂ := by
    intro m₁ m₂ r₁ r₂ ⟨hm, hr⟩ hMem hReg
    exact ⟨fun a ha => (hMem a (Or.inl (by omega))).trans (hm a ha),
           fun k => (hReg k).trans (hr k)⟩
  obtain ⟨hqSub2, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  obtain ⟨hOps, _, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  have hU := cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0
  have hEval := fun (MP : ModelPrimBundle ℓ X25519Pt) (A' : CliGameAdversary S ℓ (BitVec 512)) =>
    simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq S ℓ b hw0 hqSub2 MP A'
  let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
  let qc := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  obtain ⟨hRelocBits, hLenTot, hQSI, hQSH, hQSF, _, _, _⟩ :=
    cliHop1Transducer_relocBitsTight_le S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwWin.1
  let R_c := cliHop1Transducer S ℓ qep b qStart qs w n hwWin qc H
  have hR_c : R_c =
      withKindFuels (compileRedB 35 w (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin)) qc.qc)
        (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) H.w0.rc)
        [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), hop1KFuel1 (sessionIOBound ℓ qep n)] := rfl
  have hSitesR :
      relocTransducer1BitsTight R_c ≤ 354000000 ∧
      R_c.initP.length + R_c.handleP.length + R_c.finishP.length ≤ 91721 ∧
      (advQuerySitesAux 0 R_c.initP).length < 2 ^ w ∧
      (advQuerySitesAux 0 R_c.handleP).length < 2 ^ w ∧
      (advQuerySitesAux 0 R_c.finishP).length < 2 ^ w :=
    ⟨hRelocBits, hLenTot,
      lt_of_le_of_lt hQSI (lt_of_lt_of_le (by decide) hPow64),
      lt_of_le_of_lt hQSH (lt_of_lt_of_le (by decide) hPow64),
      lt_of_le_of_lt hQSF (lt_of_lt_of_le (by decide) hPow64)⟩
  let g_ad : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) Bool :=
    adaptEval w (cliGameAnsBudget S ℓ qep) R_c (adapterWire S ℓ) bhQueryKind () qTot
      (bhKindCounts b qStart qDR 0) (bhKindCounts b qStart qDR 1)
      (simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ))
        (evalOracleRAM w RAMMacros.none p_A dOut T_A ()))
  have hMkForPE : ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (PE : KiPrimEnv ℓ X25519Pt spec_out ansOut mode clsP),
      ∃ sub_ad : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n)
          (fun _ => True) Unit r_A w slotWords initP0 1,
        sub_ad.comp () = g_ad ∧
        sub_ad.aInLen = 0 ∧
        sub_ad.numCallers = 3 ∧
        sub_ad.codeLen ≤ 15 * D_A + 2300000 ∧
        natFieldBits r_A + sub_ad.instrBitsBound ≤ 512 * D_A + 354500000 ∧
        sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n ∧
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) g_ad)
          (fun q => q matches .inr (.inl _)) 0 ∧
        (∀ (X : UnreachedPqxdhPrimitives),
          CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
          let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
          deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
            (cliDslBA_hop1 S ℓ b qStart A)
            (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) g_ad)) := by
    intro ιOut spec_out _ _ ansOut mode clsP PE
    let sub₀ := kiInner_of_advAt (G := BhCliGA S ℓ) PE hLawCli
      (cliGameAnsBudget S ℓ qep) (cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
      p_A dOut G_geom
      (addrBound := bankSz w) (by omega) hSlotA hFitTotA hSitesA hHaltsA hCanonA
    have hSub0Time : sub₀.timeBudget ≤ T_A + (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) *
        (63 * n + 21 * sessionGameAnsBound ℓ qep n + 2 * w + 40) + 10 := le_rfl
    obtain ⟨sub_ad, hCompAd, hAInAd, hNumAd, hCodeAd, hBitsAd, hTimeAd, hZeroMP, hDeqAd⟩ :=
      cliHop1_adapt_of_residualOK hwWin hW qc
        (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) hOps hU hEval H.w0 H.ok
        (cliHop1_resp_bits_le_cliBudget S ℓ qep b qStart qs w n hwWin hS hℓ hW)
        (fun m rem snap s gq hm hpos hrem hTch hI hR hlen =>
          (cliHop1_handle_halts_canon_flat S ℓ qep b qStart qs w n hwWin hS hℓ hW
            m rem snap s gq hm hpos hrem hTch hI hR hlen).1)
        R_c hR_c hSitesR
        PE G_geom hSlotIO hInitP0Pres A hA_inst hFitA sub₀ rfl rfl hSub0Time
        ⟨evalOracleRAM w RAMMacros.none p_A dOut T_A (), rfl, hEqA⟩
    have hCompEq : sub_ad.comp () = g_ad := hCompAd
    rw [hCompEq] at hZeroMP hDeqAd
    refine ⟨sub_ad, hCompEq, hAInAd, hNumAd, ?_, ?_, hTimeAd, hZeroMP, hDeqAd⟩
    · have hUnitA : (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
          regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length ≤ 15 * D_A + 2 := by
        have h1 := compileAdvUnit_length_le (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen
          regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A
        have hQH := advQH_sum_le_length 0 p_A
        clear * - h1 hQH hLenA hSumA
        omega
      have hSub0Len : sub₀.codeLen ≤ 15 * D_A + 200 := by
        change (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
          regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length + 106 ≤ 15 * D_A + 200
        clear * - hUnitA
        omega
      clear * - hCodeAd hSub0Len
      omega
    · have hSumA' : natFieldBits r_A + (p_A.map ramInstrBits).sum ≤ D_A := by
        unfold ramProgramBits at hProgBits; omega
      have hSub0Bits : natFieldBits r_A + sub₀.instrBitsBound ≤ 512 * D_A + 53456 := by
        change natFieldBits r_A + (512 * (p_A.map ramInstrBits).sum + 53456) ≤ 512 * D_A + 53456
        clear * - hSumA'
        omega
      clear * - hBitsAd hSub0Bits
      omega
  obtain ⟨_, _, _, _, _, _, _, hZeroMP, hDeqAd⟩ :=
    hMkForPE (Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore.kiPrimEnv_sigDdh ℓ X25519Pt)
  exact ⟨r_A, initP0, g_ad, by unfold ramProgramBits at hProgBits; omega,
    fun m r hm hr => ⟨fun a ha => hm a (by omega), hr⟩,
    hInitP0Pres, hZeroMP, hDeqAd,
    fun PE => let ⟨sub_ad, h1, h2, h3, h4, h5, h6, _, _⟩ := hMkForPE PE; ⟨sub_ad, h1, h2, h3, h4, h5, h6⟩⟩

private theorem hop1_timeBudget_of_stepMax
    {w n nIO nAns qTot c0 c1 T_A subTB ramT cExec : ℕ}
    (R : OracleRAMTransducer) (stepMax : Fin 2 → ℕ)
    (hK0 : R.tStepK.getD 0 0 + ramKindIO w n ≤ stepMax 0)
    (hK1 : R.tStepK.getD 1 0 + ramKindIO w n ≤ stepMax 1)
    (hw192 : w ≤ 192) (h1 : n ≤ nAns) (h2 : nAns ≤ nIO) (h3 : 14 ≤ nIO)
    (hSplit : R.tInit + (c0 * stepMax 0 + c1 * stepMax 1) + R.tFin ≤ ramT)
    (hSub : subTB ≤ T_A + qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10) :
    4 + stageInStepBound w (.constBits []) +
      stagePhaseCost w 0 nIO nAns R.tInit ⟨0, 0, 0, 0⟩ + 1 + subTB +
      adaptRemStepTime w 0 n nIO nAns R qTot c0 c1 +
      (stagePhaseCost w 0 nIO nAns R.tFin ⟨0, 0, 0, 0⟩ + 20) + 20 ≤
    T_A + 4 * ramT + linkOverhead qTot nIO + 2 ^ 17 * cExec := by
  have hMinLe : min (qTot * (2 * R.tStep))
      (c0 * (2 * (R.tStepK.getD 0 0 + ramKindIO w n)) +
       c1 * (2 * (R.tStepK.getD 1 0 + ramKindIO w n))) ≤
      2 * (c0 * stepMax 0 + c1 * stepMax 1) := by
    refine le_trans (Nat.min_le_right _ _) ?_
    have h0 : c0 * (2 * (R.tStepK.getD 0 0 + ramKindIO w n)) ≤ 2 * (c0 * stepMax 0) := by
      rw [Nat.mul_left_comm c0 2 _]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hK0)
    have h1' : c1 * (2 * (R.tStepK.getD 1 0 + ramKindIO w n)) ≤ 2 * (c1 * stepMax 1) := by
      rw [Nat.mul_left_comm c1 2 _]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hK1)
    rw [Nat.mul_add 2 (c0 * stepMax 0) (c1 * stepMax 1)]; exact Nat.add_le_add h0 h1'
  have hGlueSum :
      qTot * (63 * n + 21 * nAns + 2 * w + 40) +
      qTot * (n + 21 * w + stageGameQueryGlue w 0 nIO nAns + 60) + 100 ≤
      1024 * ((qTot + 1) * (nIO + 1)) := by
    dsimp only [stageGameQueryGlue]
    have hPerQ := hop1_perQ_glue_le w n nAns nIO hw192 h1 h2 h3
    have hMul := Nat.mul_le_mul_left qTot hPerQ
    have hExp : qTot * (1024 * (nIO + 1)) + 1024 * (nIO + 1) = 1024 * ((qTot + 1) * (nIO + 1)) := by
      ring
    have hDist : qTot * (63 * n + 21 * nAns + 2 * w + 40) +
        qTot * (n + 21 * w + (4 * nIO + 22 * nAns + 46 * w + 2 * (0 + 6) + 200) + 60) =
        qTot * ((63 * n + 21 * nAns + 2 * w + 40) +
        (n + 21 * w + (4 * nIO + 22 * nAns + 46 * w + 2 * (0 + 6) + 200) + 60)) :=
      (Nat.mul_add qTot _ _).symm
    omega
  dsimp only [adaptRemStepTime]
  exact hop1_stage_time_le hSplit hMinLe hGlueSum hSub

private theorem supportHonest_subset_supportAnsAt_adapt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansB : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansB q a)
    {α : Type} (oa : OracleComp (unifSpec + W) α) :
    supportHonest honestW oa ⊆ support (simulateQ (restrictAnsAt (spec := W) ansB) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro x hx
      simpa [supportHonest] using hx
  | query_bind q mx ih =>
      intro x hx
      rcases q with u | wq
      · simp only [supportHonest, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictHonest, restrictAnsAt,
          mem_support_bind_iff] at hx ⊢
        obtain ⟨r, _, hmx⟩ := hx
        exact ⟨r, by simp, ih r hmx⟩
      · simp only [supportHonest, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, restrictHonest, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
          mem_support_bind_iff] at hx ⊢
        obtain ⟨⟨a, ha⟩, _, hmx⟩ := hx
        exact ⟨⟨a, hImp wq a ha⟩, by simp, ih a hmx⟩

set_option maxHeartbeats 1600000 in
private theorem hop1_adapt_of_stage1_sub {S : Setup} {ℓ qep : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    {w n T_A : ℕ} (hwWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (hRelocBits : relocTransducer1BitsTight R ≤ 354000000)
    (hLenTot : R.initP.length + R.handleP.length + R.finishP.length ≤ 160000)
    (S_mem : ℕ) (stepMax : Fin 2 → ℕ)
    (hTimeR1 :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n
      let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      R.tInit + (∑ k : Fin 2, counts k * stepMax k) + R.tFin ≤ ramTime c_exec qTot nIO)
    (hStepFuelK : ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R.tStep R.tStepK (adapterWire S ℓ).game gq ≤
        R.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n)
    (hKFuelLe : ∀ k : Fin 2, R.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k)
    (hPhases :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n
      let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let ws := adapterWire S ℓ
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO
      ∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop),
        (RAMPhaseHaltsStepAt W w R.initP R.tInit 0 S_mem ansW memOK
          (fun _ snap₀ => InvL qTot counts snap₀)
          (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R.initP R.tInit ansW
          (RAMSnapshot.empty R.r) (BitCodec.encode ())) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (gq : (BhCliGA S ℓ).Domain),
          InvL (m + 1) rem snap →
          0 < rem (bhQueryKind gq) →
          (BitCodec.encode gq).length ≤ n →
          let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
          let tH := stepFuel w R.tStep R.tStepK ws.game gq
          RAMPhaseHaltsStepAt W w R.handleP tH 1 S_mem ansW memOK
            (fun out snap' =>
              out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
              BitCodec.encode gq ++ out =
                BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
              InvL m rem' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO)
            R.handleP tH ansW snap (BitCodec.encode gq)) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
          InvL m rem snap →
          RAMPhaseHaltsStepAt W w R.finishP R.tFin 0 S_mem ansW memOK
            (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
            snap (BitCodec.encode bOut) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R.finishP R.tFin ansW
            snap (BitCodec.encode bOut)))
    (hDeqHop1 :
      let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
      ∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) B_A
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (R.evalKernel w RAMMacros.none (adapterWire S ℓ)
              (fun _ => cliGameAdversaryReassoc A) () qTot)))
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ X25519Pt spec_out ansOut mode clsP)
    {r_A slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (hSlotIO : wordsFor w (sessionIOBound ℓ qep n) ≤ slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (sub : KiInnerSub (G := BhCliGA S ℓ) PE (cliGameAnsBudget S ℓ qep) n (fun _ => True) Unit r_A w
      slotWords initP0 0)
    (hSubAIn : sub.aInLen = 0)
    (hSubNum : sub.numCallers = 0)
    (hSubTime : sub.timeBudget ≤ T_A + (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) *
      (63 * n + 21 * sessionGameAnsBound ℓ qep n + 2 * w + 40) + 10)
    (hSubEq : ∃ oa_ram : OracleComp (unifSpec + BhCliGA S ℓ) Bool,
      sub.comp () = simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ)) oa_ram ∧
      eqOnAnsAt (spec := BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep)
        oa_ram (cliGameAdversaryReassoc A)) :
    ∃ sub_ad : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n) (fun _ => True)
        Unit r_A w slotWords initP0 1,
      sub_ad.comp () = adaptEval w (cliGameAnsBudget S ℓ qep) R (adapterWire S ℓ)
        bhQueryKind () (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 0)
        (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 1) (sub.comp ()) ∧
      sub_ad.aInLen = 0 ∧
      sub_ad.numCallers = 3 ∧
      sub_ad.codeLen ≤ sub.codeLen + 4099000 ∧
      sub_ad.instrBitsBound ≤ sub.instrBitsBound + 354300000 ∧
      sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)))
          (sub_ad.comp ()))
        (fun q => q matches .inr (.inl _)) 0 ∧
      ∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) B_A
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) (sub_ad.comp ())) := by
  let hw0 := hwPos hwWin
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let counts := bhKindCounts b qStart qDR
  let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let ws := adapterWire S ℓ
  let ansW := ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ)
  have hw64 : 64 ≤ w := hwWin.1
  have hw192 : w ≤ 192 := hwWin.2
  have hPow := G_geom.pow_eq
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hSitesI : (advQuerySitesAux 0 R.initP).length < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_trans (Nat.le_add_right _ _) (advQH_sum_le_length 0 R.initP))
      (by omega : R.initP.length ≤ 160000)) (lt_of_lt_of_le (by decide) hPow64)
  have hSitesH : (advQuerySitesAux 0 R.handleP).length < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_trans (Nat.le_add_right _ _) (advQH_sum_le_length 0 R.handleP))
      (by omega : R.handleP.length ≤ 160000)) (lt_of_lt_of_le (by decide) hPow64)
  have hSitesF : (advQuerySitesAux 0 R.finishP).length < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_trans (Nat.le_add_right _ _) (advQH_sum_le_length 0 R.finishP))
      (by omega : R.finishP.length ≤ 160000)) (lt_of_lt_of_le (by decide) hPow64)
  have hWVal : (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w := by
    have hlog : Nat.log 2 ((16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
    exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).1 hlog
  have hRamLtBank : ramTime c_exec qTot nIO < bankSz w := by
    have : 16 * ramTime c_exec qTot nIO < 16 * bankSz w := by
      rw [hPow]
      exact lt_of_le_of_lt (le_trans (by omega : 16 * ramTime c_exec qTot nIO ≤ 16 * ramTime c_exec qTot nIO + nIO + 1)
        (Nat.le_mul_of_pos_right _ (by omega))) hWVal
    omega
  have hwRamLt : w * ramTime c_exec qTot nIO < 2 ^ w := by
    have : w * ramTime c_exec qTot nIO ≤ (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) := by
      calc w * ramTime c_exec qTot nIO = ramTime c_exec qTot nIO * w := by ring
        _ ≤ (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hRamGe : 65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 = ramTime c_exec qTot nIO := by
    simp [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hQTotLtBank : qTot < bankSz w := by
    have : qTot < (qTot + 1) * (nIO + 1) := by
      calc qTot < qTot + 1 := Nat.lt_succ_self _
        _ = (qTot + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hNIOLtBank : nIO < bankSz w := by
    have : nIO < (qTot + 1) * (nIO + 1) := by
      calc nIO < nIO + 1 := Nat.lt_succ_self _
        _ = 1 * (nIO + 1) := (Nat.one_mul _).symm
        _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
  have hNIO23 : 2 ^ 23 ≤ nIO := by dsimp [nIO, sessionIOBound]; omega
  have hC0LeQTot : counts 0 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hC1LeQTot : counts 1 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hPowImm : 2 ^ w < immCapC := by
    have : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    unfold immCapC; omega
  have hSplitSum : R.tInit + (counts 0 * stepMax 0 + counts 1 * stepMax 1) + R.tFin ≤
      ramTime c_exec qTot nIO := by
    have hT := hTimeR1
    dsimp only at hT
    rw [Fin.sum_univ_two] at hT
    exact hT
  have hTInitLe : R.tInit ≤ ramTime c_exec qTot nIO := by omega
  have hTFinLe : R.tFin ≤ ramTime c_exec qTot nIO := by omega
  have hStepMaxLe : ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      (if bhQueryKind gq = 1 then 0 < counts 1 else 0 < counts 0) →
      stepFuel w R.tStep R.tStepK ws.game gq ≤ ramTime c_exec qTot nIO := by
    intro gq hL hPos
    have hK : stepFuel w R.tStep R.tStepK ws.game gq ≤ stepMax (bhQueryKind gq) :=
      le_trans (hStepFuelK gq hL) (hKFuelLe (bhQueryKind gq))
    have hProd : stepMax (bhQueryKind gq) ≤ counts 0 * stepMax 0 + counts 1 * stepMax 1 := by
      rcases hk : bhQueryKind gq with ⟨_ | _ | m, hm⟩
      · have hP0 : 0 < counts 0 := by simp [hk] at hPos; exact hPos
        exact le_trans (Nat.le_mul_of_pos_left _ hP0) (Nat.le_add_right _ _)
      · have hP1 : 0 < counts 1 := by simp [hk] at hPos; exact hPos
        exact le_trans (Nat.le_mul_of_pos_left _ hP1) (Nat.le_add_left _ _)
      · omega
    exact le_trans hK (le_trans hProd (by clear * - hSplitSum; omega))
  have hLawPrim : LawfulBitCodec (MPrimGA ℓ X25519Pt).Domain :=
    lawful_mPrimG_domain ℓ X25519Pt lawful_x25519Pt
  obtain ⟨InvL, ⟨hR1I_s, hR1I_c⟩, hR1H_sc, hR1F_sc⟩ := hPhases
  let mkRem : ℕ → ℕ → Fin 2 → ℕ := fun c0 c1 k => if k = 0 then c0 else c1
  have hMkRemCounts : mkRem (counts 0) (counts 1) = counts := by
    funext k; fin_cases k <;> rfl
  have hUpdMkRem : ∀ (c0 c1 : ℕ) (gq : (BhCliGA S ℓ).Domain),
      Function.update (mkRem c0 c1) (bhQueryKind gq) (mkRem c0 c1 (bhQueryKind gq) - 1) =
        mkRem (if bhQueryKind gq = 1 then c0 else c0 - 1)
              (if bhQueryKind gq = 1 then c1 - 1 else c1) := by
    intro c0 c1 gq; funext k
    rcases hk : bhQueryKind gq with ⟨_ | _ | m, hm⟩
    · fin_cases k <;> simp [mkRem]
    · fin_cases k <;> simp [mkRem]
    · omega
  let Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop := fun fuel c0 c1 snap =>
    fuel ≤ qTot ∧ c0 ≤ counts 0 ∧ c1 ≤ counts 1 ∧ InvL fuel (mkRem c0 c1) snap
  have hInitAll :
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R.initP R.tInit 0 (bankSz w)
        ansW (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap₀ => Inv qTot (counts 0) (counts 1) snap₀)
        (RAMSnapshot.empty R.r) [] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (stageQBufOKWhere (MPrimGA ℓ X25519Pt) (BhGA S ℓ) nIO (fun _ => True)) R.initP R.tInit
        ansW (RAMSnapshot.empty R.r) [] ∧
      StagePhaseQBound (MPrimGA ℓ X25519Pt) (BhGA S ℓ) w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
        R.initP R.tInit ⟨0, 0, 0, 0⟩ (RAMSnapshot.empty R.r) [] := by
    have hEncU : BitCodec.encode () = ([] : List Bool) := rfl
    rw [hEncU] at hR1I_s hR1I_c
    refine ⟨?_,
      fun c₀ hL => ramCanonQueriesWhere_hop1_to_stage (hR1I_c c₀ hL),
      stagePhaseQBound_of_onlyBh hw0 hR1I_s hR1I_c⟩
    refine ramPhaseHaltsStepAt_of_memOK_lt_bank (le_of_lt hRamLtBank) ?_ hR1I_s
    rintro _ snap₀ _ hI₀
    exact ⟨le_rfl, le_rfl, le_rfl, hMkRemCounts.symm ▸ hI₀⟩
  have hStepAll : ∀ (fuel' c0 c1 : ℕ) (snap : RAMSnapshot R.r),
      Inv (fuel' + 1) c0 c1 snap →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      (if bhQueryKind gq = 1 then 0 < c1 else 0 < c0) →
        let T_g := stepFuel w R.tStep R.tStepK ws.game gq
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R.handleP T_g 1 (bankSz w)
          ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', (BhCliGA S ℓ).Range q') =
              BitCodec.encode gq ++ outBits ∧
            outBits.length ≤ cliGameAnsBudget S ℓ qep gq ∧
            Inv fuel' c0' c1' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
          (stageQBufOKWhere (MPrimGA ℓ X25519Pt) (BhGA S ℓ) nIO (fun _ => True)) R.handleP T_g
          ansW snap (BitCodec.encode gq) ∧
        StagePhaseQBound (MPrimGA ℓ X25519Pt) (BhGA S ℓ) w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
          R.handleP T_g ⟨0, 1, 0, 0⟩ snap (BitCodec.encode gq) := by
    intro fuel' c0 c1 snap ⟨hFLe, hC0Le, hC1Le, hI⟩ gq hLen hPosK
    have hPosRem : 0 < mkRem c0 c1 (bhQueryKind gq) := by
      rcases hk : bhQueryKind gq with ⟨_ | _ | m, hm⟩
      · simp [hk] at hPosK; simpa [mkRem] using hPosK
      · simp [hk] at hPosK; simpa [mkRem] using hPosK
      · omega
    obtain ⟨hSH0, hSC0⟩ := hR1H_sc fuel' (mkRem c0 c1) snap gq hI hPosRem hLen
    refine ⟨?_,
      fun c₀ hL => ramCanonQueriesWhere_hop1_to_stage (hSC0 c₀ hL),
      stagePhaseQBound_of_onlyBh hw0 hSH0 hSC0⟩
    refine ramPhaseHaltsStepAt_of_memOK_lt_bank (le_of_lt hRamLtBank) ?_ hSH0
    rintro outBits snap' _ ⟨hLenCli, hPairEq, hI'⟩
    rw [hUpdMkRem c0 c1 gq] at hI'
    refine ⟨hPairEq.symm, hLenCli, Nat.le_of_succ_le hFLe,
      by split_ifs <;> omega,
      by split_ifs <;> omega,
      hI'⟩
  have hFinAll : ∀ (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r),
      Inv fuel c0 c1 snap →
      ∀ bOut : Bool,
        RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R.finishP R.tFin 0 (bankSz w)
          ansW (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [bOut] ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
          (stageQBufOKWhere (MPrimGA ℓ X25519Pt) (BhGA S ℓ) nIO (fun _ => True)) R.finishP R.tFin
          ansW snap [bOut] ∧
        StagePhaseQBound (MPrimGA ℓ X25519Pt) (BhGA S ℓ) w (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
          R.finishP R.tFin ⟨0, 0, 0, 0⟩ snap [bOut] := by
    intro fuel c0 c1 snap ⟨_, _, _, hI⟩ bOut
    have hEncB : BitCodec.encode bOut = [bOut] := rfl
    obtain ⟨hFH0, hFC0⟩ := hR1F_sc fuel (mkRem c0 c1) snap bOut hI
    rw [hEncB] at hFH0 hFC0
    exact ⟨ramPhaseHaltsStepAt_of_memOK_lt_bank (le_of_lt hRamLtBank) (fun _ _ _ _ => trivial) hFH0,
      fun c₀ hL => ramCanonQueriesWhere_hop1_to_stage (hFC0 c₀ hL),
      stagePhaseQBound_of_onlyBh hw0 hFH0 hFC0⟩
  let S_ad : KiStep1AdaptSpec PE n nAns (cliGameAnsBudget S ℓ qep) (bhAnsBudgetTight S ℓ) nIO nAns
      (⟨0, by decide⟩ : Fin 8) G_geom sub R hr₀ ws () bhQueryKind
      qTot (counts 0) (counts 1) Inv :=
    { hLawPrim := hLawPrim
      hLawOut := lawful_bhGADomain S ℓ
      hInEnc := rfl
      hAOutEnc := fun _ => rfl
      hOutDec := fun _ => rfl
      hGameEnc := fun _ => rfl
      hSubAInLen := hSubAIn
      hMask := fun _ _ _ gq hUnp =>
        (bhQueryKind_mask_iff_cli (by omega) gq hUnp).trans decide_eq_true_iff.symm
      hSlotIn := le_trans (wordsFor_mono w (le_trans hnLeAns hnAnsLeIO)) hSlotIO
      hFitIn := by unfold Fits; omega
      hAnsInLe := cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n
      hFitNAnsIn := by unfold Fits; omega
      hNAnsInSmall := by omega
      hSlotOut := hSlotIO
      hAnsOutLe := fun gq _ => bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n gq
      hFitTotOut := by unfold Fits; omega
      hBufOut := by
        have hW : wordsFor w (nIO + nAns) ≤ nIO + nAns := wordsFor_le_self w (nIO + nAns)
        have h2NIO : 2 * nIO ≤ ramTime c_exec qTot nIO := by
          have : nIO ≤ (qTot + 1) * (nIO + 1) := by
            calc nIO ≤ 1 * (nIO + 1) := by omega
              _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
          clear * - hRamGe this; omega
        clear * - hW hnAnsLeIO h2NIO hRamLtBank; omega
      hInitP0Pres := hInitP0Pres
      hSitesInit := hSitesI
      hSitesHandle := hSitesH
      hSitesFin := hSitesF
      hTInitBank := le_trans hTInitLe (le_of_lt hRamLtBank)
      hwTInit := lt_of_le_of_lt (Nat.mul_le_mul_left w hTInitLe) hwRamLt
      hTStepBank := fun gq hL hPos => le_trans (hStepMaxLe gq hL hPos) (le_of_lt hRamLtBank)
      hwTStep := fun gq hL hPos => lt_of_le_of_lt (Nat.mul_le_mul_left w (hStepMaxLe gq hL hPos)) hwRamLt
      hTFinBank := le_trans hTFinLe (le_of_lt hRamLtBank)
      hwTFin := lt_of_le_of_lt (Nat.mul_le_mul_left w hTFinLe) hwRamLt
      hStepFuelK := hStepFuelK
      hQFit := by unfold Fits; omega
      hQSmall := by omega
      hC0Fit := by unfold Fits; omega
      hC0Small := by omega
      hC1Fit := by unfold Fits; omega
      hC1Small := by omega
      hInit := hInitAll
      hStep := hStepAll
      hFin := hFinAll }
  have hEqEval :
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW)
        (adaptEval w (cliGameAnsBudget S ℓ qep) R ws bhQueryKind () qTot (counts 0) (counts 1) (sub.comp ())) =
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW)
        (adaptEval w (cliGameAnsBudget S ℓ qep) R ws bhQueryKind () qTot (counts 0) (counts 1)
          (simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ))
            (cliGameAdversaryReassoc A))) := by
    obtain ⟨oa_ram, hSubComp, hEqRam⟩ := hSubEq
    dsimp only [adaptEval]
    rw [hSubComp, simulateQ_bind, simulateQ_bind]
    refine bind_congr_of_forall_mem_support _ fun res₀ hRes₀ =>
      adaptLoop_eq_of_eqOnAnsAt (n_in := n)
        (fun fuel' c0 c1 snap gq hInv hLen hPos res hRes =>
          let ⟨h1, _, h3⟩ := support_restrictAnsAt_evalRAMPhase_of_halts
            (hStepAll fuel' c0 c1 snap hInv gq hLen hPos).1 res hRes
          ⟨h1, h3⟩)
        oa_ram (cliGameAdversaryReassoc A) qTot (counts 0) (counts 1) res₀.2
        (support_restrictAnsAt_evalRAMPhase_of_halts hInitAll.1 res₀ hRes₀) hFitA hEqRam
  let sub_ad := kiInner_step1_adapt (bhAnsBudgetTight S ℓ) nIO nAns ⟨0, by decide⟩ G_geom
    sub (by rw [hSubNum]; unfold immCapC; decide) R hr₀ ws () bhQueryKind
    qTot (counts 0) (counts 1) S_ad
  refine ⟨sub_ad, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change sub.numCallers + 3 = 3
    rw [hSubNum]
  · -- `sub_ad.codeLen ≤ sub.codeLen + 4,099,000`
    change adaptCodeLen r_A ⟨0, by decide⟩ R hr₀ sub.codeLen w ≤ sub.codeLen + 4099000
    have hUI := Computational.Proofs.WordRAM.Link.BankedChainStages.stageUnitLen2_le_len
      r_A ⟨0, by decide⟩ hr₀ R.initP
    have hUH := Computational.Proofs.WordRAM.Link.BankedChainStages.stageUnitLen2_le_len
      r_A ⟨0, by decide⟩ hr₀ R.handleP
    have hUF := Computational.Proofs.WordRAM.Link.BankedChainStages.stageUnitLen2_le_len
      r_A ⟨0, by decide⟩ hr₀ R.finishP
    have hStageInLen : stageInCodeLen w (.constBits []) = 4 := by
      simp [stageInCodeLen, packBits_nil]
    dsimp only [adaptCodeLen, stage1AbortCodeLen, stage1AbortRawBridgeOff]
    rw [hStageInLen]
    clear * - hUI hUH hUF hLenTot
    omega
  · -- `sub_ad.instrBitsBound ≤ sub.instrBitsBound + 354,300,000`
    change sub.instrBitsBound + relocTransducer1BitsTight R + 130000 ≤ sub.instrBitsBound + 354300000
    clear * - hRelocBits
    omega
  · -- (1) Exact `1× cliTimeAdapted` time bound!
    change 4 + stageInStepBound w (.constBits []) +
        stagePhaseCost w sub.numCallers nIO nAns R.tInit ⟨0, 0, 0, 0⟩ + 1 + sub.timeBudget +
        adaptRemStepTime w sub.numCallers n nIO nAns R qTot (counts 0) (counts 1) +
        (stagePhaseCost w sub.numCallers nIO nAns R.tFin ⟨0, 0, 0, 0⟩ + 20) + 20 ≤
      T_A + 4 * ramTime c_exec qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * c_exec
    rw [hSubNum]
    exact hop1_timeBudget_of_stepMax R stepMax (hKFuelLe 0) (hKFuelLe 1)
      hw192 hnLeAns hnAnsLeIO (le_trans (by decide) hNIO23) hSplitSum hSubTime
  · -- (2) Zero `MPrimGA` queries under `restrictAnsAt ansW`!
    change IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW)
      (adaptEval w (cliGameAnsBudget S ℓ qep) R ws bhQueryKind () qTot (counts 0) (counts 1) (sub.comp ()))) _ 0
    rw [hEqEval]
    dsimp only [adaptEval, ansW]
    rw [simulateQ_bind]
    have hEncU : ws.cIn.encode () = [] := rfl
    rw [hEncU]
    refine AutoFlatlinkQuery.aflIsQueryBoundP_bind_add
      (P := fun q => (match q with | .inr (.inl _) => true | _ => false) = true) (n₁ := 0) (n₂ := 0)
      (isQueryBoundP_zero_mprim_of_splitQWithin (fun _ => by simp) (fun _ => by simp) hInitAll.2.2)
      fun res₀ hRes₀ => ?_
    have hInv₀ : Inv qTot (counts 0) (counts 1) res₀.2 :=
      support_restrictAnsAt_evalRAMPhase_of_halts hInitAll.1 res₀ hRes₀
    exact adaptLoop_mprim_zero (n_in := n) (ans_in := cliGameAnsBudget S ℓ qep) (ansG_out := bhAnsBudgetTight S ℓ)
      (fun _ => by simp)
      (fun fuel' c0 c1 snap gq hInv hLen hPos =>
        ⟨isQueryBoundP_zero_mprim_of_splitQWithin (fun _ => by simp) (fun _ => by simp)
            (hStepAll fuel' c0 c1 snap hInv gq hLen hPos).2.2,
         fun res hRes =>
           (support_restrictAnsAt_evalRAMPhase_of_halts
             (hStepAll fuel' c0 c1 snap hInv gq hLen hPos).1 res hRes).2.2⟩)
      (fun fuel c0 c1 snap bOut hInv =>
        isQueryBoundP_zero_mprim_of_splitQWithin (fun _ => by simp) (fun _ => by simp)
          (hFinAll fuel c0 c1 snap hInv bOut).2.2)
      (cliGameAdversaryReassoc A) hFitA qTot (counts 0) (counts 1) res₀.2 hInv₀
  · -- (3) `deqOnAnsPred (bhGoodAns w S ℓ)` equivalence to `B_A` via `hDeqHop1`!
    intro X hP MP
    obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA_inst
    have hIsRight : IsQueryBoundP (cliGameAdversaryReassoc A) (fun q => q.isRight = true) qTot := by
      convert hQTotA using 2
      rename_i q; rcases q with _ | _ <;> rfl
    let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
      hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW q a
    have hSubToA := simulateQ_restrictHonest_eq_of_restrictAnsAt (honestW := honestW') (fun _ _ h => h.2) hEqEval
    have hAToKernel :
        simulateQ (restrictHonest honestW')
          (adaptEval w (cliGameAnsBudget S ℓ qep) R ws bhQueryKind () qTot (counts 0) (counts 1)
            (simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ))
              (cliGameAdversaryReassoc A))) =
        simulateQ (restrictHonest honestW')
          (R.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot) := by
      dsimp only [adaptEval, OracleRAMTransducer.evalKernel]
      rw [simulateQ_bind, simulateQ_bind]
      refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
      have hInvL₀ : InvL qTot counts p₀.2 :=
        support_restrictAnsAt_evalRAMPhase_of_halts hR1I_s p₀
          (supportHonest_subset_supportAnsAt_adapt (fun _ _ h => h.2) _ hp₀)
      have hLoopEq := adaptLoop_honest_eq_runRAMHandleLoop (n_in := n) (ans_in := cliGameAnsBudget S ℓ qep) (R := R)
        (ws := ws) (kindOf := bhQueryKind) (honestW := honestW') (InvH := InvL)
        (fun fuel' rem snap gq hInv hpos hlen p hp => by
          obtain ⟨hLenOut, _, hInv'⟩ :=
            support_restrictAnsAt_evalRAMPhase_of_halts
              (hR1H_sc fuel' rem snap gq hInv hpos hlen).1 p
              (supportHonest_subset_supportAnsAt_adapt (fun _ _ h => h.2) _ hp)
          exact ⟨hLenOut, hInv'⟩)
        (cliGameAdversaryReassoc A) qTot counts p₀.2 hInvL₀ hFitA hIsRight hKindA
      have hDecUnit : ws.cAIn.decodeOut p₀.1 = () := rfl
      simpa only [hDecUnit, bind_assoc] using hLoopEq
    have hTreeEq := eqOnAnsPred_simMPrimAdv_of_restrictHonest S ℓ (modelPrims X realPEParams) hP
      (modelPrims_spqrOutBounded X realPEParams) (hSubToA.trans hAToKernel).symm
    exact (hDeqHop1 X hP).trans (deqOnAnsPred.of_eqOnAnsPred hTreeEq)

/-- **Parametric Stage-1 CLI Hop-1 Coroutine (`kiInner_hop1_adapt_of_stage1`):**
wraps any native CLI game adversary `A` (`GameAdvRAMWithinBudget`) with any Stage-1 adapter
`(B_A, R₁)` matching the public `cliHop1_flatStage1_bundle` phase contract (`R₁.r ≤ 256`,
`relocTransducer1BitsTight R₁ ≤ 354,000,000`, `totPhaseLen ≤ 160,000`, `hStepFuelK`, `hKFuelLe`),
producing a depth-1 `KiInnerSub` with:
* `codeLen ≤ 15 * D_A + 4,100,000`,
* `natFieldBits r_A + instrBitsBound ≤ 512 * D_A + 354,500,000`,
* `timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n` (exact `1×`),
* `numCallers = 3`, `aInLen = 0`, `0` `MPrimGA` queries, and
* `deqOnAnsPred (bhGoodAns w S ℓ)` equivalence to `B_A`. -/
theorem kiInner_hop1_adapt_of_stage1
    (S : Setup) (ℓ qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n T_A D_A : ℕ) (hwWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (hFitDA : Fits w D_A)
    {slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (hSlotIO : wordsFor w (sessionIOBound ℓ qep n) ≤ slotWords)
    (hSlotA : wordsFor w (n + sessionGameAnsBound ℓ qep n + 1) ≤ slotWords)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hRamA : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (R₁ : OracleRAMTransducer) (hr₀ : R₁.r ≤ 256)
    (hRelocBits : relocTransducer1BitsTight R₁ ≤ 354000000)
    (hLenTot : R₁.initP.length + R₁.handleP.length + R₁.finishP.length ≤ 160000)
    (S_mem : ℕ) (stepMax : Fin 2 → ℕ)
    (hTimeR1 :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n
      let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c_exec qTot nIO)
    (hStepFuelK : ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq ≤
        R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n)
    (hKFuelLe : ∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k)
    (hPhases :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n
      let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let ws := adapterWire S ℓ
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO
      ∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
        (RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 S_mem ansW memOK
          (fun _ snap₀ => InvL qTot counts snap₀)
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ())) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
          InvL (m + 1) rem snap →
          0 < rem (bhQueryKind gq) →
          (BitCodec.encode gq).length ≤ n →
          let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
          let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
          RAMPhaseHaltsStepAt W w R₁.handleP tH 1 S_mem ansW memOK
            (fun out snap' =>
              out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
              BitCodec.encode gq ++ out =
                BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
              InvL m rem' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO)
            R₁.handleP tH ansW snap (BitCodec.encode gq)) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
          InvL m rem snap →
          RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 S_mem ansW memOK
            (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
            snap (BitCodec.encode bOut) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
            snap (BitCodec.encode bOut)))
    (hDeqHop1 :
      let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
      ∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) B_A
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
              (fun _ => cliGameAdversaryReassoc A) () qTot))) :
    ∃ (r_A : ℕ) (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
      (g_ad : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) Bool),
      natFieldBits r_A ≤ D_A ∧
      (∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r) ∧
      (∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
        (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
        (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) g_ad)
        (fun q => q matches .inr (.inl _)) 0 ∧
      (∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) B_A
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) g_ad)) ∧
      ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
        [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
        {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
        (PE : KiPrimEnv ℓ X25519Pt spec_out ansOut mode clsP),
        ∃ sub_ad : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n)
            (fun _ => True) Unit r_A w slotWords initP0 1,
          sub_ad.comp () = g_ad ∧
          sub_ad.aInLen = 0 ∧
          sub_ad.numCallers = 3 ∧
          sub_ad.codeLen ≤ 15 * D_A + 4100000 ∧
          natFieldBits r_A + sub_ad.instrBitsBound ≤ 512 * D_A + 354500000 ∧
          sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n := by
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hProgBits, hCompA⟩, hFitA⟩ := hRamA
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  have hLenA : p_A.length ≤ (p_A.map ramInstrBits).sum := by
    have go : ∀ xs : RAMProgram r_A, xs.length ≤ (xs.map ramInstrBits).sum := fun xs => by
      induction xs with
      | nil => simp
      | cons ins rest ih =>
          have hPos : 1 ≤ ramInstrBits ins := by
            cases ins with
            | branch cnd _ => cases cnd <;> (dsimp [ramInstrBits]; omega)
            | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | rand _ _
            | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => dsimp [ramInstrBits]; omega
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact go p_A
  have hSumA : (p_A.map ramInstrBits).sum ≤ D_A := by
    unfold ramProgramBits at hProgBits; omega
  have hSitesA : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have hQH := advQH_sum_le_length 0 p_A
    unfold Fits at hFitDA; omega
  have hFitTotA : Fits w (n + nAns + 1) := by
    have hWVal : (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w := by
      have hlog : Nat.log 2 ((16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1)) < w :=
        Nat.lt_of_succ_le hW
      exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).1 hlog
    have hNIOLt : nIO < 2 ^ w := by
      have : nIO < (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) :=
        lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
    have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
    have hRamGe : 1024 * ((qTot + 1) * (nIO + 1)) ≤ ramTime c_exec qTot nIO := by
      simp [ramTime, ramTimeK, ramQueryIOK, ramTime0]; omega
    have h16 : 16 * (1024 * (nIO + 1)) < 2 ^ w := by
      have h1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := by
        calc nIO + 1 = 1 * (nIO + 1) := (Nat.one_mul _).symm
          _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : 16 * (1024 * (nIO + 1)) ≤ (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) := by
        exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    unfold Fits; omega
  have hLawCli : LawfulBitCodec (BhCliGA S ℓ).Domain :=
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker.lawful_bhCliGA_domain S ℓ
  let initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop :=
    fun mem regs => (∀ a < bankSz w, mem a = 0) ∧ ∀ k : Fin r_A, regs k = 0
  have hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂ := by
    intro m₁ m₂ r₁ r₂ ⟨hm, hr⟩ hMem hReg
    exact ⟨fun a ha => (hMem a (Or.inl (by omega))).trans (hm a ha),
           fun k => (hReg k).trans (hr k)⟩
  let g_ad : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) Bool :=
    adaptEval w (cliGameAnsBudget S ℓ qep) R₁ (adapterWire S ℓ) bhQueryKind () qTot
      (bhKindCounts b qStart qDR 0) (bhKindCounts b qStart qDR 1)
      (simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ))
        (evalOracleRAM w RAMMacros.none p_A dOut T_A ()))
  have hMkForPE : ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (PE : KiPrimEnv ℓ X25519Pt spec_out ansOut mode clsP),
      ∃ sub_ad : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n)
          (fun _ => True) Unit r_A w slotWords initP0 1,
        sub_ad.comp () = g_ad ∧
        sub_ad.aInLen = 0 ∧
        sub_ad.numCallers = 3 ∧
        sub_ad.codeLen ≤ 15 * D_A + 4100000 ∧
        natFieldBits r_A + sub_ad.instrBitsBound ≤ 512 * D_A + 354500000 ∧
        sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n ∧
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) g_ad)
          (fun q => q matches .inr (.inl _)) 0 ∧
        (∀ (X : UnreachedPqxdhPrimitives),
          CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
          let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
          deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) B_A
            (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) g_ad)) := by
    intro ιOut spec_out _ _ ansOut mode clsP PE
    let sub₀ := kiInner_of_advAt (G := BhCliGA S ℓ) PE hLawCli
      (cliGameAnsBudget S ℓ qep) (cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
      p_A dOut G_geom
      (addrBound := bankSz w) (by omega) hSlotA hFitTotA hSitesA hHaltsA hCanonA
    have hSub0Time : sub₀.timeBudget ≤ T_A + (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) *
        (63 * n + 21 * sessionGameAnsBound ℓ qep n + 2 * w + 40) + 10 := le_rfl
    obtain ⟨sub_ad, hCompAd, hAInAd, hNumAd, hCodeAd, hBitsAd, hTimeAd, hZeroMP, hDeqAd⟩ :=
      hop1_adapt_of_stage1_sub hwWin hW A hA_inst hFitA B_A R₁ hr₀ hRelocBits hLenTot S_mem stepMax hTimeR1
        hStepFuelK hKFuelLe hPhases hDeqHop1 PE G_geom hSlotIO hInitP0Pres sub₀
        rfl rfl hSub0Time ⟨evalOracleRAM w RAMMacros.none p_A dOut T_A (), rfl, hEqA⟩
    have hCompEq : sub_ad.comp () = g_ad := hCompAd
    rw [hCompEq] at hZeroMP hDeqAd
    refine ⟨sub_ad, hCompEq, hAInAd, hNumAd, ?_, ?_, hTimeAd, hZeroMP, hDeqAd⟩
    · have hUnitA : (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
          regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length ≤ 15 * D_A + 2 := by
        have h1 := compileAdvUnit_length_le (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen
          regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A
        have hQH := advQH_sum_le_length 0 p_A
        clear * - h1 hQH hLenA hSumA
        omega
      have hSub0Len : sub₀.codeLen ≤ 15 * D_A + 200 := by
        change (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
          regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length + 106 ≤ 15 * D_A + 200
        clear * - hUnitA
        omega
      clear * - hCodeAd hSub0Len
      omega
    · have hSumA' : natFieldBits r_A + (p_A.map ramInstrBits).sum ≤ D_A := by
        unfold ramProgramBits at hProgBits; omega
      have hSub0Bits : natFieldBits r_A + sub₀.instrBitsBound ≤ 512 * D_A + 53456 := by
        change natFieldBits r_A + (512 * (p_A.map ramInstrBits).sum + 53456) ≤ 512 * D_A + 53456
        clear * - hSumA'
        omega
      clear * - hBitsAd hSub0Bits
      omega
  obtain ⟨_, _, _, _, _, _, _, hZeroMP, hDeqAd⟩ :=
    hMkForPE (Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore.kiPrimEnv_sigDdh ℓ X25519Pt)
  exact ⟨r_A, initP0, g_ad, by unfold ramProgramBits at hProgBits; omega,
    fun m r hm hr => ⟨fun a ha => hm a (by omega), hr⟩,
    hInitP0Pres, hZeroMP, hDeqAd,
    fun PE => let ⟨sub_ad, h1, h2, h3, h4, h5, h6, _, _⟩ := hMkForPE PE; ⟨sub_ad, h1, h2, h3, h4, h5, h6⟩⟩

end ConcreteCliHop1

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt
