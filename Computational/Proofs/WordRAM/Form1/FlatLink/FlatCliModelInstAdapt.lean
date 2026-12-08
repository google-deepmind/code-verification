/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats -- proof-setup: allow-public-import KiInnerSub, KiPrimEnv, BankGeom, cliHop1Transducer, cliHop1PhaseResidual_of_ramWidthOK appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiExitHyp, KiSavedAbove, KiInnerSub, KiPrimEnv appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.KindFuel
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
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind

/-!
# Flat-Link Stage-1 CLI Hop-1 Adapter Coroutine (`FlatCliModelInstAdapt`)

Untrusted, proofs only (`Computational/Proofs/`). Constructs the resumable Stage-1 `KiInnerSub`
coroutine (`depth = 0 → 1`) wrapping a bank-0 CLI adversary `A` (`BhCliGA S ℓ`) with a Stage-1
Hop-1 CLI adapter transducer (`BhCliGA S ℓ → BhGA S ℓ`):
1. Shared guard gadgets & unified `Stage1AbortCfg` builder (`§1`), reused by `FlatCliModelInstKind`.
2. Generic 2-kind abort-capable 1-stage coroutine `kiInner_step1_adapt` (`§2`).
3. Parametric `kiInner_hop1_adapt_of_stage1` and concrete `kiInner_cliHop1_adapt` (`§3`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinBudget LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMData RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt TransducerWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase linkOverhead natFieldBits packBits ramCanonQueriesWhere
  ramInstrBits ramKindIO ramProgramBits ramQueryIOK ramRunHaltsAt ramTime ramTime0 ramTimeK
  restrictAnsAt specAnsAt stepFuel unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA cliAdapterStepCostMin
  cliGameAnsBudget cliModelPrimsA cliTimeAdapted mprimAnsBudget sessionGameAnsBound
  sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG adapterWire)
open _root_.ReductionDsl (atomicPureOps)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
  (cliGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliHop1PhaseResidual_of_ramWidthOK
  cliHop1_handle_halts_canon_flat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterSampCodeR
  cliAdapterHop1PureSat cliAdapterHop1PureSat_queriesIn_active cliAdapterHop1PureSat_static_bounds
  cliHop1Transducer hop1EMF hop1EMF_extOKOn hop1KFuel0 hop1KFuel1
  hop1OnlyBhQBufOK hop1StepMax hop1_stepMax_and_time_bounds lawful_bhGADomain
  qStart_and_width_bounds simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhAnsBudgetTight_le_sessionGameAnsBound
  bhGoodAns eqOnAnsPred_simMPrimAdv_of_restrictHonest hop1HonestW
  isQueryBoundP_cliGameAdversaryReassoc_counts)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight
  deqOnAnsPred restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhQueryKind_mask_iff)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
  (advQH_sum_le_length cliHop1Transducer_relocBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiCfg KiExitHyp
  KiInnerSub KiLocalPres KiOutComp KiParentPres KiPrimEnv KiProg KiReg KiSavedAbove KiSimOut
  KiStepGameFn KiStepGameHyp KiStageExitH StagePhasePausedCtx embStage_fR_val embStage_val kiFold kiFold_bind
  kiFold_congr_support kiFold_pure kiInner_of_advAt kiOnlyGameQBufOK kiSavedAbove_embStage_self
  kiSavedAbove_mono kiSavedAbove_sBank kiSavedAbove_sFuel1 kiSavedMemAbove_stageBank_self
  kiStagePhase_exec kiStagePhase_resume ki_capReg_ne_sys ki_capReg_not_mem_loadGQRegs
  ki_capReg_not_mem_stageInRegs ki_evalRAMPhase_zeroMPrim ki_fR_not_mem_loadGQRegs
  ki_fR_not_mem_stageInRegs ki_mkGInv_data ki_mkGInv_frame ki_mkGInv_set_fR
  ki_ramExec_short_and_zeroMPrim ki_regHubCaller_val ki_savedAbove_ne_sBank
  ki_savedAbove_ne_sBit ki_savedAbove_ne_sFuel1 ki_savedAbove_ne_sFuel2 ki_savedAbove_ne_sMode
  ki_savedAbove_ne_sys ki_savedAbove_not_mem_loadGQRegs ki_savedAbove_not_mem_stageInRegs
  ki_savedBelow_ne_sBank ki_savedBelow_ne_sFuel1 ki_savedBelow_ne_sFuel2
  ki_savedBelow_ne_sMode ki_savedBelow_not_mem_loadGQRegs ki_savedBelow_not_mem_stageInRegs
  ki_stepGame_pc_cast ramPhaseToPair sBank_val sBit_val sFuel1_val sFuel2_val sMode_val
  sSaveOut_val sSavePh_val sSaveQLen_val sSaveRet_val stagePhasePaused stagePhasePaused_bRem_le
  stagePhasePaused_ext stagePhasePaused_mono_localInv)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocCallUnit2_instrSum_le_sites_immCapC
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits capReg
  capReg_ne_fR fA fR isProtectedCapReg linkRegs not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_nil
  queryDispatchLen ramDataFits_empty regALen regAOut regAPtr regBank regOne regOutLen regOutPtr
  regRetIdx regSrcB regTmp1 regTmp2 regW regZero sysReg sysReg_ne_fR unpackWords_getElem
  unpackWords_length wordsFor_le_self wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advQuerySitesAux
  compileAdvUnit compileAdvUnit_length_le eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left progAllowed_append)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedMemAbove ProgSmallC bankSz embStage extractBoolBitCode_progSmallC hrChain
  hubBuf1Addr hubBuf2Addr immCapC isSavedMemAbove_mono liftGameToPrim progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit sFuel1 sFuel2 sMode slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow stageInBits
  stageInCode stageInCode_exec stageInCode_progAllowed stageInCode_progSmallC stageInStepBound
  stageScratchSlot isSavedBelow_ne_sys isSavedMemBelow_mono isSavedMemBelow_not_highSlot
  isSavedMemBelow_not_stageBank upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2 relocCallUnit2
  relocCallUnit2_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  allGameQueriesShortWhere_bind loadBoolForStageCode
  loadBoolForStageCode_exec loadBoolForStageCode_length loadBoolForStageCode_progAllowed
  loadBoolForStageCode_progSmallC loadGQWordsAtStageBankCode loadGQWordsAtStageBankCode_exec
  loadGQWordsAtStageBankCode_length loadGQWordsAtStageBankCode_progAllowed
  loadGQWordsAtStageBankCode_progSmallC relocCallDispPC2_stage_bounds relocCallUnit2_stage_length
  sBank shortAnsAt_of_pair_encode_append stageGameQueryGlue stageInCodeLen stageInCode_length
  stagePhaseRouterCode stagePhaseRouterCode_length stagePhaseRouterCode_progAllowed
  stagePhaseRouterCode_progSmallC stageRawQBridgeAndRetCode stageRawQBridgeAndRetCode_length
  stageRawQBridgeAndRetCode_progAllowed stageRawQBridgeAndRetCode_progSmallC stageUnitLen2
  stepFuel_le_tStep support_restrictAnsAt_evalRAMPhase_of_halts support_restrictAnsAt_ramExec_of_halts)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest supportHonest)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery applyConsts
  applyConsts_eq_of_not_mem capDecFall_dnq capDecJump_dnq capReg_val constInstrs_dnq
  dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true dnq_const dnq_jump
  dnq_load dnq_bin fA_val fR_val reg_ne_of_val sysReg_val)

local macro "ki_val" : tactic =>
  `(tactic| (
    have _ : rChain = 2176 := rfl
    simp only [regZero, regOne, regW, regBank, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regSrcB,
      sFuel1_val, sFuel2_val, sMode_val, sBit_val, sBank_val, sSaveOut_val, sSaveRet_val,
      sSavePh_val, sSaveQLen_val, embStage_fR_val, embStage_val, ki_regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, Fin.val_mk]
    first | decide | omega))

local macro "ki_ne" : tactic => `(tactic| exact reg_ne_of_val (by ki_val))

/-! ## §1. Shared Guard Gadgets & Unified `Stage1AbortCfg` -/

section SharedGuards

/-- 10-instruction `bhQueryKind` guard at stage `j`: reads `mem regOutPtr`, tests
`mem regOutPtr &&& 4095 = 860` (`bhQueryKind = 1`), checks & decrements `sFuel2 j` (kind 0) or
`sMode j` (kind 1), jumping to `abortPC` on exhaustion. -/
@[expose] def bhKindGuardCode {r_A : ℕ} (j : Fin 8) (basePC abortPC : ℕ) : KiProg r_A :=
  [ .load regTmp1 regOutPtr, .const regTmp2 4095, .bin .and regTmp1 regTmp1 regTmp2,
    .const regTmp2 860, .branch (.eq regTmp1 regTmp2) (basePC + 8),
    .branch (.eq (sFuel2 j) regZero) abortPC, .bin .sub (sFuel2 j) (sFuel2 j) regOne,
    .jump (basePC + 10),
    .branch (.eq (sMode j) regZero) abortPC, .bin .sub (sMode j) (sMode j) regOne ]

@[simp] theorem bhKindGuardCode_length {r_A : ℕ} (j : Fin 8) (basePC abortPC : ℕ) :
    (bhKindGuardCode (r_A := r_A) j basePC abortPC).length = 10 := rfl

theorem bhKindGuardCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (j : Fin 8)
    (basePC abortPC : ℕ) (hAb : tgtOK abortPC) (h8 : tgtOK (basePC + 8))
    (h10 : tgtOK (basePC + 10)) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (bhKindGuardCode j basePC abortPC) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [bhKindGuardCode, ProgAllowed, InstrAllowed, p16, p17, sFuel2, sMode,
    not_isProtectedCapReg_fR, hAb, h8, h10]

theorem bhKindGuardCode_progSmallC {r_A : ℕ} (j : Fin 8) (basePC abortPC : ℕ)
    (hEnd : basePC + 10 < immCapC) (hAb : abortPC < immCapC) :
    ProgSmallC (bhKindGuardCode (r_A := r_A) j basePC abortPC) := by
  have h4095 : (4095 : ℕ) < immCapC := by unfold immCapC; decide
  have h860 : (860 : ℕ) < immCapC := by unfold immCapC; decide
  simp [bhKindGuardCode, ProgSmallC, InstrSmallC, h4095, h860, show basePC + 8 < immCapC by omega,
    hEnd, hAb, regSmall_sys, sFuel2, sMode, regSmall_fR_chain]

theorem kiSavedAbove_sFuel2 {r_A : ℕ} (j : Fin 8) :
    KiSavedAbove j.val (sFuel2 (r_A := r_A) j) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨by have := j.isLt; dsimp [sFuel2]; omega,
    by have := j.isLt; dsimp [sFuel2]; omega⟩, rfl⟩))), (capReg_ne_fR 1 _).symm⟩

theorem kiSavedAbove_sMode {r_A : ℕ} (j : Fin 8) :
    KiSavedAbove j.val (sMode (r_A := r_A) j) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨by have := j.isLt; dsimp [sMode]; omega,
    by have := j.isLt; dsimp [sMode]; omega⟩, rfl⟩))), (capReg_ne_fR 1 _).symm⟩

/-- 3-instruction clean abort exit: zeroes `(regAPtr, regALen)` and jumps to `hDonePC`. -/
@[expose] def abortExitCode {r_A : ℕ} (hDonePC : ℕ) : KiProg r_A :=
  [ .const regAPtr 0, .const regALen 0, .jump hDonePC ]

@[simp] theorem abortExitCode_length {r_A : ℕ} (hDonePC : ℕ) :
    (abortExitCode (r_A := r_A) hDonePC).length = 3 := rfl

theorem abortExitCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (hDonePC : ℕ) (hHD : tgtOK hDonePC) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (abortExitCode hDonePC) := by
  have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [abortExitCode, ProgAllowed, InstrAllowed, p10, p11, hHD]

theorem abortExitCode_progSmallC {r_A : ℕ} (hDonePC : ℕ) (hHD : hDonePC < immCapC) :
    ProgSmallC (abortExitCode (r_A := r_A) hDonePC) := by
  have h0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  simp [abortExitCode, ProgSmallC, InstrSmallC, h0, hHD, regSmall_sys]

/-- 3-instruction post-handle answer-length guard: aborts if `nAns < regALen`, else jumps `retPC`. -/
private def postLenGuardCode {r_A : ℕ} (nAns abortPC retPC : ℕ) : KiProg r_A :=
  [ .const regTmp1 nAns, .branch (.lt regTmp1 regALen) abortPC, .jump retPC ]

private theorem postLenGuardCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (nAns abortPC retPC : ℕ)
    (hAb : tgtOK abortPC) (hRet : tgtOK retPC) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (postLenGuardCode nAns abortPC retPC) := by
  simp [postLenGuardCode, ProgAllowed, InstrAllowed, regTmp1, not_isProtectedCapReg_sys, hAb, hRet]

private theorem postLenGuardCode_progSmallC {r_A : ℕ} (nAns abortPC retPC : ℕ)
    (hN : nAns < immCapC) (hAb : abortPC < immCapC) (hRet : retPC < immCapC) :
    ProgSmallC (postLenGuardCode (r_A := r_A) nAns abortPC retPC) := by
  simp [postLenGuardCode, ProgSmallC, InstrSmallC, hN, hAb, hRet, regSmall_sys]

theorem isSavedMemAbove_succ_not_stageBank {w slotWords : ℕ} (j : Fin 8)
    {addr : ℕ} (hM : IsSavedMemAbove w slotWords (j.val + 1) addr) :
    addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr := by
  have hj8 := j.isLt; unfold stageBank
  rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · right; have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by ring
    omega
  · unfold slotBase at h1; right
    have : (4 + j.val + 1) * bankSz w ≤ 14 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · unfold slotBase at h1; right
    have : (4 + j.val + 1) * bankSz w ≤ 14 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem isSavedMemAbove_succ_not_stageScratchSlot {w slotWords : ℕ} (j : Fin 8)
    {addr : ℕ} (hM : IsSavedMemAbove w slotWords (j.val + 1) addr) :
    addr < stageScratchSlot w slotWords j.val ∨
      stageScratchSlot w slotWords j.val + slotWords ≤ addr := by
  unfold stageScratchSlot
  rcases hM with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · unfold slotBase; left; omega
  · unfold slotBase at h2 ⊢; left
    have : 2 * slotWords ≤ (4 + 3 * j.val) * slotWords := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold slotBase at h1 ⊢; right
    have : (4 + 3 * j.val + 1) * slotWords ≤ (4 + 3 * (j.val + 1)) * slotWords :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem memStart_writeWords_stageBank {w : ℕ} (j : Fin 8) {mem₁ mem₀ : ℕ → ℕ}
    (ws : List ℕ) (hBank : ∀ u < bankSz w, mem₁ (stageBank w j + u) = writeWords mem₀ 0 ws u)
    {snapMem : ℕ → ℕ} (hRest : ∀ u < bankSz w, mem₀ u = snapMem u) :
    ∀ u < bankSz w, mem₁ (stageBank w j + u) = writeWords snapMem 0 ws u := fun u hu => by
  rw [hBank u hu]
  by_cases huW : u < ws.length
  · rw [show u = 0 + u from (Nat.zero_add u).symm, writeWords_in _ 0 ws u huW,
      writeWords_in _ 0 ws u huW]
  · rw [writeWords_out _ 0 ws u (by omega), writeWords_out _ 0 ws u (by omega)]; exact hRest u hu

theorem stage1_bankFit {w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords) :
    Fits w (stageBank w j) := by
  have hj8 := j.isLt; have hPow := G_geom.pow_eq; unfold Fits stageBank
  have : (4 + j.val) * bankSz w < 16 * bankSz w :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos (w - 4))
  omega

theorem stage1InitLocalPres {r_A w slotWords qTot cnt0 cnt1 : ℕ} (j : Fin 8)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂) :
    KiLocalPres (r_A := r_A) w slotWords j fun c =>
      InitBelow w initP0 j.val c ∧ c.data.regs (sFuel1 j) = qTot ∧
      c.data.regs (sFuel2 j) = cnt0 ∧ c.data.regs (sMode j) = cnt1 :=
  fun h hR hM hF1 hF2 hMd _ =>
    ⟨⟨hInitP0Pres h.1.1 (fun a ha => hM a (isSavedMemBelow_mono (Nat.zero_le _) ha))
        (fun k => hR (fA k) (Or.inl ⟨k, rfl⟩)),
      fun a hLo hHi => (hM a (Or.inl hHi)).trans (h.1.2.1 a hLo hHi),
      fun i hLo hHi => (hR (fR i) (Or.inr ⟨i, Or.inr ⟨hLo, hHi⟩, rfl⟩)).trans (h.1.2.2 i hLo hHi)⟩,
     hF1.trans h.2.1, hF2.trans h.2.2.1, hMd.trans h.2.2.2⟩

theorem stage1FinExit_core {r_A w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (out₀ : List Bool) (c_ex : KiCfg r_A) (hAL : c_ex.data.regs regALen = out₀.length)
    (hAPHi : c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w)
    (hUnp : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀) :
    Fits w (c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen)) ∧
    (∀ x ∈ Finset.Ico (c_ex.data.regs regAPtr)
      (c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen)),
      x < (4 + (j.val + 1)) * bankSz w) ∧
    decodeOrDefault false (unpackWords w c_ex.data.mem
      (c_ex.data.regs regAPtr) (c_ex.data.regs regALen)) = decodeOrDefault false out₀ := by
  have hj8 := j.isLt; have hPow := G_geom.pow_eq
  have hBankEq : stageBank w j + bankSz w = (4 + (j.val + 1)) * bankSz w := by
    unfold stageBank; ring
  have hEnd12 : (4 + (j.val + 1)) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
  have h12lt : 12 * bankSz w < 2 ^ w := by
    rw [← hPow]; exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos (w - 4))
  rw [hAL, hUnp]
  exact ⟨by unfold Fits; omega, fun x hx => by simp only [Finset.mem_Ico] at hx; omega, rfl⟩

section GadgetExec
variable {ι : Type} {spec : OracleSpec.{0, 0} ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem bhKindGuardCode_exec {r_A w slotWords maxTime basePC abortPC c0 c1 : ℕ} {p : KiProg r_A}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (bhKindGuardCode j basePC abortPC))
    (isKind1 : Bool) (c : KiCfg r_A) (hpc : c.pc = basePC) (hG : GlobalStateInv w c)
    (hOP : c.data.regs regOutPtr < 15 * bankSz w)
    (hC0 : c.data.regs (sFuel2 j) = c0) (hC1 : c.data.regs (sMode j) = c1)
    (hFitC0 : Fits w c0) (hFitC1 : Fits w c1)
    (hMask : c.data.mem (c.data.regs regOutPtr) &&& 4095 = 860 ↔ isKind1 = true)
    (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      (let ok := if isKind1 then 0 < c1 else 0 < c0
       c'.pc = (if ok then basePC + 10 else abortPC) ∧
       c'.data.regs (sFuel2 j) = (if isKind1 then c0 else c0 - 1) ∧
       c'.data.regs (sMode j) = (if isKind1 then c1 - 1 else c1)) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time ≤ c.time + 8 ∧
      (∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ sFuel2 j → rg ≠ sMode j →
        c'.data.regs rg = c.data.regs rg) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hAt : ∀ (k : ℕ) (hk : k < 10),
      p[basePC + k]? = some ((bhKindGuardCode j basePC abortPC)[k]'(by simp; exact hk)) :=
    fun k hk => hProg k (by simp; exact hk)
  have hSlice : ∀ (off : ℕ) (sub : KiProg r_A) (_ : off + sub.length ≤ 10),
      (∀ idx (hi : idx < sub.length),
        (bhKindGuardCode (r_A := r_A) j basePC abortPC)[off + idx]'(by simp; omega) = sub[idx]'hi) →
      ProgAt p (basePC + off) sub := fun off sub _ hEq idx hi => by
    rw [Nat.add_assoc, hAt (off + idx) (by omega), hEq idx hi]
  let w0 := c.data.mem (c.data.regs regOutPtr)
  let c1c : KiCfg r_A :=
    ⟨basePC + 1, c.data.set regTmp1 w0, c.time + 1, c.queries, insert (c.data.regs regOutPtr) c.touched⟩
  let c2c : KiCfg r_A := ⟨basePC + 2, c1c.data.set regTmp2 4095, c.time + 2, c.queries, c1c.touched⟩
  let c3c : KiCfg r_A :=
    ⟨basePC + 3, c2c.data.set regTmp1 (w0 &&& 4095), c.time + 3, c.queries, c1c.touched⟩
  let c4 : KiCfg r_A := ⟨basePC + 4, c3c.data.set regTmp2 860, c.time + 4, c.queries, c1c.touched⟩
  have hD4 : DetNonQuery w p maxTime c c4 :=
    ((show DetNonQuery w p maxTime c c1c by
        simpa [c1c, hpc] using dnq_load (w := w) (maxTime := maxTime) c
          (by rw [hpc]; exact hAt 0 (by decide)) rfl rfl (by omega)).trans
      (show DetNonQuery w p maxTime c1c c2c by
        simpa [c2c, c1c, Nat.add_assoc] using dnq_const (w := w) (maxTime := maxTime) c1c
          (hAt 1 (by decide)) (by unfold Fits; omega) (by dsimp [c1c]; omega))).trans
      ((show DetNonQuery w p maxTime c2c c3c by
        simpa [c3c, c2c, Nat.add_assoc] using dnq_bin (w := w) (maxTime := maxTime) c2c
          (hAt 2 (by decide))
          (by dsimp [c2c, c1c, RAMData.set, RAMBinOp.eval]; rw [Function.update_of_ne (by ki_ne)]; simp)
          (lt_of_le_of_lt Nat.and_le_right (by unfold Fits; omega : Fits w 4095))
          (by dsimp [c2c]; omega)).trans
      (show DetNonQuery w p maxTime c3c c4 by
        simpa [c4, c3c, Nat.add_assoc] using dnq_const (w := w) (maxTime := maxTime) c3c
          (hAt 3 (by decide)) (by unfold Fits; omega) (by dsimp [c3c]; omega)))
  have hFr4 : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c4.data.regs rg = c.data.regs rg := fun rg h1 h2 => by
    simp [c4, c3c, c2c, c1c, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]
  have hTc4 : ∀ a ∈ c4.touched, a < 15 * bankSz w := fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | h0; exact hOP; exact hG.hTouched a h0
  have hZ4 : c4.data.regs regZero = 0 := (hFr4 _ (by ki_ne) (by ki_ne)).trans hG.hZero
  have h14 : c4.data.regs regOne = 1 := (hFr4 _ (by ki_ne) (by ki_ne)).trans hG.hOne
  have hR1 : c4.data.regs regTmp1 = w0 &&& 4095 := by
    dsimp [c4, c3c, RAMData.set]; rw [Function.update_of_ne (by ki_ne)]; simp
  have hR2 : c4.data.regs regTmp2 = 860 := by simp [c4, RAMData.set]
  have hF2 : c4.data.regs (sFuel2 j) = c0 := (hFr4 _ (by ki_ne) (by ki_ne)).trans hC0
  have hMd : c4.data.regs (sMode j) = c1 := (hFr4 _ (by ki_ne) (by ki_ne)).trans hC1
  have hStep : ∃ c' : KiCfg r_A, DetNonQuery w p maxTime c4 c' ∧
      (let ok := if isKind1 then 0 < c1 else 0 < c0
       c'.pc = (if ok then basePC + 10 else abortPC) ∧
       c'.data.regs (sFuel2 j) = (if isKind1 then c0 else c0 - 1) ∧
       c'.data.regs (sMode j) = (if isKind1 then c1 - 1 else c1)) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c4.touched ∧
      c'.time ≤ c.time + 8 ∧
      (∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → rg ≠ sFuel2 j → rg ≠ sMode j →
        c'.data.regs rg = c.data.regs rg) := by
    cases isKind1 with
    | true =>
        have d4 := dnq_branch_eq_true (w := w) (maxTime := maxTime) c4 (hAt 4 (by decide))
          (by rw [hR1, hR2, hMask.2 rfl]) (by dsimp [c4]; omega)
        have hDec := capDecFall_dnq (w := w) (maxTime := maxTime) (abortPC := abortPC) (sMode j)
          regZero regOne ⟨basePC + 8, c4.data, c4.time + 1, c4.queries, c4.touched⟩
          (hSlice 8 _ (by simp) fun idx hi => by simp at hi; interval_cases idx <;> rfl)
          rfl hZ4 h14 (by rw [hMd]; unfold Fits at hFitC1 ⊢; omega) (by dsimp [c4]; omega)
        dsimp only at hDec; rw [hMd] at hDec
        by_cases hZ : c1 = 0 <;> simp only [hZ, ↓reduceIte] at hDec
        · exact ⟨_, d4.trans hDec, ⟨by simp [hZ], hF2, by simp [hZ, hMd]⟩, rfl, rfl, rfl,
            by dsimp [c4]; omega, fun rg h1 h2 _ _ => hFr4 rg h1 h2⟩
        · exact ⟨_, d4.trans hDec,
            ⟨by simp [show 0 < c1 by omega],
              by dsimp [RAMData.set]; rw [Function.update_of_ne (by ki_ne)]; exact hF2,
              by simp [RAMData.set]⟩, rfl, rfl, rfl, by dsimp [c4]; omega,
            fun rg h1 h2 _ hM => by simp [RAMData.set, Function.update_of_ne hM, hFr4 rg h1 h2]⟩
    | false =>
        have d4 := dnq_branch_eq_false (w := w) (maxTime := maxTime) c4 (hAt 4 (by decide))
          (by rw [hR1, hR2]; exact fun h => Bool.noConfusion (hMask.1 h)) (by dsimp [c4]; omega)
        have hDec := capDecJump_dnq (w := w) (maxTime := maxTime) (abortPC := abortPC)
          (exitPC := basePC + 10) (sFuel2 j) regZero regOne
          ⟨c4.pc + 1, c4.data, c4.time + 1, c4.queries, c4.touched⟩
          (hSlice 5 _ (by simp) fun idx hi => by simp at hi; interval_cases idx <;> rfl)
          (by dsimp [c4]) hZ4 h14 (by rw [hF2]; unfold Fits at hFitC0 ⊢; omega) (by dsimp [c4]; omega)
        dsimp only at hDec; rw [hF2] at hDec
        by_cases hZ : c0 = 0 <;> simp only [hZ, ↓reduceIte] at hDec
        · exact ⟨_, d4.trans hDec, ⟨by simp [hZ], by simp [hZ, hF2], hMd⟩, rfl, rfl, rfl,
            by dsimp [c4]; omega, fun rg h1 h2 _ _ => hFr4 rg h1 h2⟩
        · exact ⟨_, d4.trans hDec,
            ⟨by simp [show 0 < c0 by omega], by simp [RAMData.set],
              by dsimp [RAMData.set]; rw [Function.update_of_ne (by ki_ne)]; exact hMd⟩,
            rfl, rfl, rfl, by dsimp [c4]; omega,
            fun rg h1 h2 hF _ => by simp [RAMData.set, Function.update_of_ne hF, hFr4 rg h1 h2]⟩
  obtain ⟨c', hD, hRes, hm, hq, htc, ht, hFrE⟩ := hStep
  exact ⟨c', (hD4.trans hD).ramExec_eq, ki_mkGInv_frame hG
    (P := fun rg => rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧ rg ≠ sFuel2 j ∧ rg ≠ sMode j)
    (fun rg h => hFrE rg h.1 h.2.1 h.2.2.1 h.2.2.2)
    ⟨by ki_ne, by ki_ne, by ki_ne, by ki_ne⟩ ⟨by ki_ne, by ki_ne, by ki_ne, by ki_ne⟩
    ⟨by ki_ne, by ki_ne, by ki_ne, by ki_ne⟩ (fun _ => ⟨by ki_ne, by ki_ne, by ki_ne, by ki_ne⟩)
    (hm ▸ hG.hMemFits) (htc ▸ hTc4), hRes, hm, hq, ht, hFrE⟩

theorem abortExitCode_exec {r_A w maxTime abortPC hDonePC : ℕ} {p : KiProg r_A}
    (hProg : ProgAt p abortPC (abortExitCode hDonePC))
    (c : KiCfg r_A) (hpc : c.pc = abortPC) (hG : GlobalStateInv w c) (hTime : c.time + 3 ≤ maxTime) :
    ∃ c_done : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_done ∧
      GlobalStateInv w c_done ∧ c_done.pc = hDonePC ∧
      c_done.data.regs regAPtr = 0 ∧ c_done.data.regs regALen = 0 ∧
      c_done.data.mem = c.data.mem ∧ c_done.queries = c.queries ∧ c_done.time = c.time + 3 ∧
      (∀ rg, rg ≠ regAPtr → rg ≠ regALen → c_done.data.regs rg = c.data.regs rg) := by
  let pairs : List (KiReg r_A × ℕ) := [(regAPtr, 0), (regALen, 0)]
  have pC : ProgAt p abortPC (pairs.map fun x => .const x.1 x.2) := fun k hk => by
    have hk2 : k < 2 := by simpa [pairs] using hk
    have h0 := hProg k (by simp [abortExitCode]; omega)
    interval_cases k <;> exact h0
  have hC := constInstrs_dnq (w := w) (maxTime := maxTime) pairs c pC hpc
    (by simp [pairs]; exact Nat.two_pow_pos w) (by dsimp [pairs]; omega)
  let c2 : KiCfg r_A := ⟨abortPC + 2, ⟨applyConsts c.data.regs pairs, c.data.mem⟩, c.time + 2, c.queries, c.touched⟩
  have hJ := dnq_jump (w := w) (maxTime := maxTime) c2
    (by dsimp [c2]; exact hProg 2 (by simp [abortExitCode])) (by dsimp [c2]; omega)
  have hFr : ∀ rg, rg ≠ regAPtr → rg ≠ regALen → applyConsts c.data.regs pairs rg = c.data.regs rg :=
    fun rg h1 h2 => applyConsts_eq_of_not_mem _ pairs rg (by rintro ⟨a, v⟩ hm; simp [pairs] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
  exact ⟨_, (hC.trans hJ).ramExec_eq,
    ki_mkGInv_frame hG (P := fun rg => rg ≠ regAPtr ∧ rg ≠ regALen) (fun rg h => hFr rg h.1 h.2)
      ⟨by ki_ne, by ki_ne⟩ ⟨by ki_ne, by ki_ne⟩ ⟨by ki_ne, by ki_ne⟩
      (fun _ => ⟨by ki_ne, by ki_ne⟩) hG.hMemFits hG.hTouched,
    rfl, by dsimp [c2, pairs, applyConsts]; rw [Function.update_of_ne (by ki_ne)]; simp,
    by simp [c2, pairs, applyConsts], rfl, rfl, rfl, hFr⟩

private theorem postLenGuardCode_exec {r_A w maxTime guardPC nAns abortPC retPC : ℕ} {p : KiProg r_A}
    (hProg : ProgAt p guardPC (postLenGuardCode nAns abortPC retPC))
    (c : KiCfg r_A) (hpc : c.pc = guardPC) (hG : GlobalStateInv w c)
    (hFitN : Fits w nAns) (hTime : c.time + 3 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = (if c.data.regs regALen ≤ nAns then retPC else abortPC) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time ≤ c.time + 3 ∧
      (∀ rg, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg) := by
  have hAt := fun (k : ℕ) (hk : k < 3) => hProg k (by simp [postLenGuardCode]; exact hk)
  have d0 := dnq_const (maxTime := maxTime) c (by rw [hpc]; exact hAt 0 (by decide)) hFitN (by omega)
  let c1 : KiCfg r_A := ⟨c.pc + 1, c.data.set regTmp1 nAns, c.time + 1, c.queries, c.touched⟩
  have hFr1 : ∀ rg, rg ≠ regTmp1 → c1.data.regs rg = c.data.regs rg :=
    fun rg h => by simp [c1, RAMData.set, Function.update_of_ne h]
  have hG1 := ki_mkGInv_frame hG hFr1 (by ki_ne) (by ki_ne) (by ki_ne) (fun _ => by ki_ne)
    hG.hMemFits hG.hTouched
  have hAL1 : c1.data.regs regALen = c.data.regs regALen := hFr1 _ (by ki_ne)
  by_cases hLe : c.data.regs regALen ≤ nAns
  · have d1 := dnq_branch_lt_false (w := w) (maxTime := maxTime) c1
      (by dsimp [c1]; rw [hpc]; exact hAt 1 (by decide))
      (by rw [hAL1]; simp [c1, RAMData.set]; omega) (by dsimp [c1]; omega)
    have d2 := dnq_jump (w := w) (maxTime := maxTime) ⟨c1.pc + 1, c1.data, c1.time + 1, c1.queries, c1.touched⟩
      (by dsimp [c1]; rw [hpc]; exact hAt 2 (by decide)) (by dsimp [c1]; omega)
    exact ⟨_, ((d0.trans d1).trans d2).ramExec_eq, ki_mkGInv_data hG1 rfl hG1.hTouched,
      by simp [hLe], rfl, rfl, by dsimp [c1]; omega, hFr1⟩
  · have d1 := dnq_branch_lt_true (w := w) (maxTime := maxTime) c1
      (by dsimp [c1]; rw [hpc]; exact hAt 1 (by decide))
      (by rw [hAL1]; simp [c1, RAMData.set]; omega) (by dsimp [c1]; omega)
    exact ⟨_, (d0.trans d1).ramExec_eq, ki_mkGInv_data hG1 rfl hG1.hTouched,
      by simp [hLe], rfl, rfl, by dsimp [c1]; omega, hFr1⟩

theorem setCtrl4_exec {r_A w maxTime pc qTot cnt0 cnt1 : ℕ} {p : KiProg r_A} (j : Fin 8)
    (hProg : ProgAt p pc [.const (sFuel1 j) qTot, .const (sFuel2 j) cnt0,
      .const (sMode j) cnt1, .const (sBank j) (stageBank w j)])
    (c : KiCfg r_A) (hpc : c.pc = pc) (hG : GlobalStateInv w c)
    (hQ : Fits w qTot) (hC0 : Fits w cnt0) (hC1 : Fits w cnt1) (hBk : Fits w (stageBank w j))
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = pc + 4 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.time = c.time + 4 ∧ c'.data.regs (sFuel1 j) = qTot ∧ c'.data.regs (sFuel2 j) = cnt0 ∧
      c'.data.regs (sMode j) = cnt1 ∧ c'.data.regs (sBank j) = stageBank w j ∧
      (∀ rg, rg ≠ sFuel1 j → rg ≠ sFuel2 j → rg ≠ sMode j → rg ≠ sBank j →
        c'.data.regs rg = c.data.regs rg) := by
  let pairs : List (KiReg r_A × ℕ) :=
    [(sFuel1 j, qTot), (sFuel2 j, cnt0), (sMode j, cnt1), (sBank j, stageBank w j)]
  have hD := constInstrs_dnq (w := w) (maxTime := maxTime) pairs c hProg hpc
    (by simp [pairs, hQ, hC0, hC1, hBk]) hTime
  have hFr : ∀ rg, rg ≠ sFuel1 j → rg ≠ sFuel2 j → rg ≠ sMode j → rg ≠ sBank j →
      applyConsts c.data.regs pairs rg = c.data.regs rg := fun rg h1 h2 h3 h4 =>
    applyConsts_eq_of_not_mem _ pairs rg (by
      rintro ⟨a, v⟩ hm; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)
  refine ⟨_, hD.ramExec_eq,
    ki_mkGInv_frame hG (P := fun rg => rg ≠ sFuel1 j ∧ rg ≠ sFuel2 j ∧ rg ≠ sMode j ∧ rg ≠ sBank j)
      (fun rg h => hFr rg h.1 h.2.1 h.2.2.1 h.2.2.2)
      ⟨by ki_ne, by ki_ne, by ki_ne, by ki_ne⟩ ⟨by ki_ne, by ki_ne, by ki_ne, by ki_ne⟩
      ⟨by ki_ne, by ki_ne, by ki_ne, by ki_ne⟩ (fun _ => ⟨by ki_ne, by ki_ne, by ki_ne, by ki_ne⟩)
      hG.hMemFits hG.hTouched, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hFr⟩ <;>
    (simp only [pairs, applyConsts]
     repeat rw [Function.update_of_ne (by ki_ne)]
     simp)

theorem stage1HandleEntry_fuel0_exec {r_A w maxTime hePC abortPC : ℕ} {p : KiProg r_A} (j : Fin 8)
    (hProg : ProgAt p hePC
      ([ .branch (.eq (sFuel1 j) regZero) abortPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
        bhKindGuardCode j (hePC + 2) abortPC ++ loadGQWordsAtStageBankCode w j (hePC + 12)))
    (c : KiCfg r_A) (hpc : c.pc = hePC) (hG : GlobalStateInv w c)
    (hF0 : c.data.regs (sFuel1 j) = 0) (hTime : c.time + 1 ≤ maxTime) :
    ∃ c_ab : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
      GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧ c_ab.data = c.data ∧ c_ab.time = c.time + 1 := by
  obtain ⟨p01, _⟩ := ProgAt.split_append hProg; obtain ⟨pBr, _⟩ := ProgAt.split_append p01
  have hs := dnq_branch_eq_true (w := w) (maxTime := maxTime) c
    (by rw [hpc]; exact pBr 0 (by simp)) (by rw [hF0, hG.hZero]) hTime
  exact ⟨_, hs.ramExec_eq, ki_mkGInv_data hG rfl hG.hTouched, rfl, rfl, rfl⟩

theorem stage1HandleEntry_succ_exec {r_A w slotWords maxTime hePC abortPC fuel' c0 c1 : ℕ}
    {p : KiProg r_A} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p hePC
      ([ .branch (.eq (sFuel1 j) regZero) abortPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
        bhKindGuardCode j (hePC + 2) abortPC ++ loadGQWordsAtStageBankCode w j (hePC + 12)))
    (isK1 : Bool) (gqBits : List Bool) (c : KiCfg r_A) (hpc : c.pc = hePC) (hG : GlobalStateInv w c)
    (hF : c.data.regs (sFuel1 j) = fuel' + 1) (hC0 : c.data.regs (sFuel2 j) = c0)
    (hC1 : c.data.regs (sMode j) = c1)
    (hFitF : Fits w (fuel' + 1)) (hFitC0 : Fits w c0) (hFitC1 : Fits w c1)
    (hOP : c.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOL : c.data.regs regOutLen = gqBits.length)
    (hUnp : unpackWords w c.data.mem (upGQSlot w slotWords j.val) gqBits.length = gqBits)
    (hMask : c.data.mem (upGQSlot w slotWords j.val) &&& 4095 = 860 ↔ isK1 = true)
    (hFitGQ : Fits w gqBits.length) (hSlotGQ : wordsFor w gqBits.length ≤ slotWords)
    (hTime : c.time + gqBits.length + 21 * w + 30 ≤ maxTime) :
    if (if isK1 then decide (0 < c1) else decide (0 < c0)) then
      ∃ c_hl : KiCfg r_A,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_hl ∧
        GlobalStateInv w c_hl ∧ c_hl.pc = hePC + 51 ∧
        c_hl.data.regs (sFuel1 j) = fuel' ∧
        c_hl.data.regs (sFuel2 j) = (if isK1 then c0 else c0 - 1) ∧
        c_hl.data.regs (sMode j) = (if isK1 then c1 - 1 else c1) ∧
        c_hl.time ≤ c.time + gqBits.length + 21 * w + 25 ∧
        (∀ u < bankSz w, c_hl.data.mem (stageBank w j + u) =
          writeWords (fun k => c.data.mem (stageBank w j + k)) 0
            (gqBits.length :: packBits w gqBits) u) ∧
        (∀ addr, addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr →
          c_hl.data.mem addr = c.data.mem addr) ∧
        (∀ rg, KiSavedAbove (j.val + 1) rg → c_hl.data.regs rg = c.data.regs rg) ∧
        (∀ rg, IsSavedBelow j.val rg → c_hl.data.regs rg = c.data.regs rg) ∧
        (∀ cls : Fin 4, c_hl.data.regs (capReg cls) = c.data.regs (capReg cls)) ∧
        (∀ idx : Fin rChain, fR (r_A := r_A) idx ≠ sFuel1 j →
          fR (r_A := r_A) idx ≠ sFuel2 j → fR (r_A := r_A) idx ≠ sMode j →
          c_hl.data.regs (fR idx) = c.data.regs (fR idx))
    else
      ∃ c_ab : KiCfg r_A,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
        GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧
        c_ab.data.mem = c.data.mem ∧ c_ab.time ≤ c.time + 10 ∧
        (∀ rg, KiSavedAbove (j.val + 1) rg → c_ab.data.regs rg = c.data.regs rg) ∧
        (∀ cls : Fin 4, c_ab.data.regs (capReg cls) = c.data.regs (capReg cls)) := by
  have hj8 := j.isLt
  obtain ⟨p01, pLoad⟩ := ProgAt.split_append hProg; obtain ⟨pBr, pKind⟩ := ProgAt.split_append p01
  simp only [List.length_append, bhKindGuardCode_length, List.length_cons, List.length_nil] at pKind pLoad
  have hDecF := capDecFall_dnq (w := w) (maxTime := maxTime) (sFuel1 j) regZero regOne c
    pBr hpc hG.hZero hG.hOne (by rw [hF]; unfold Fits at hFitF ⊢; omega) (by omega)
  rw [hF] at hDecF; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hDecF
  let c2 : KiCfg r_A := ⟨hePC + 2, c.data.set (sFuel1 j) fuel', c.time + 2, c.queries, c.touched⟩
  have hG2 : GlobalStateInv w c2 := ki_mkGInv_set_fR hG _ fuel' hG.hTouched
  have hOP2 : c2.data.regs regOutPtr = upGQSlot w slotWords j.val := by
    dsimp [c2, RAMData.set]; rw [Function.update_of_ne (by ki_ne)]; exact hOP
  have hOPLt15 : c2.data.regs regOutPtr < 15 * bankSz w := by
    rw [hOP2]; unfold upGQSlot slotBase
    have hSF := G_geom.hSlot_fit
    have : (3 + 3 * j.val) * slotWords < 32 * slotWords :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by have := G_geom.hSlot_lo; omega)
    omega
  obtain ⟨c_kg, hsKG, hGKG, ⟨hpcKG, hC0KG, hC1KG⟩, hMemKG, _, htKG, hFrKG⟩ :=
    bhKindGuardCode_exec (spec := spec) (maxTime := maxTime) (c0 := c0) (c1 := c1) j G_geom
      (by convert pKind using 1) isK1 c2 rfl hG2 hOPLt15
      (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (by ki_ne)]; exact hC0)
      (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (by ki_ne)]; exact hC1)
      hFitC0 hFitC1 (by rw [hOP2]; exact hMask) (by dsimp [c2]; omega)
  have hAboveKG : ∀ rg, KiSavedAbove (j.val + 1) rg → c_kg.data.regs rg = c.data.regs rg := fun rg hS =>
    (hFrKG rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
      (ki_savedAbove_ne_sys hS (by decide) (by decide))
      (ki_savedAbove_ne_sFuel2 hS) (ki_savedAbove_ne_sMode hS)).trans
      (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (ki_savedAbove_ne_sFuel1 hS)])
  have hCapsKG : ∀ cls : Fin 4, c_kg.data.regs (capReg cls) = c.data.regs (capReg cls) := fun cls =>
    (hFrKG _ (by ki_ne) (by ki_ne) (by ki_ne) (by ki_ne)).trans
      (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (by ki_ne)])
  by_cases hOk : (if isK1 then decide (0 < c1) else decide (0 < c0)) = true
  · simp only [hOk, ↓reduceIte]
    have hPos : if isK1 then 0 < c1 else 0 < c0 := by cases isK1 <;> simp_all
    simp only [hPos, ↓reduceIte] at hpcKG
    obtain ⟨c_hl, hsHL, hGHL, hpcHL, hMemIn, hMemOut, _, htHL, hFrHL⟩ :=
      loadGQWordsAtStageBankCode_exec (spec := spec) (maxTime := maxTime) j gqBits G_geom
        (by convert pLoad using 1) c_kg (by omega) hGKG
        ((hFrKG _ (by ki_ne) (by ki_ne) (by ki_ne) (by ki_ne)).trans hOP2)
        ((hFrKG _ (by ki_ne) (by ki_ne) (by ki_ne) (by ki_ne)).trans
          (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (by ki_ne)]; exact hOL))
        (by rw [hMemKG]; exact hUnp) hFitGQ hSlotGQ (by dsimp [c2] at htKG; omega)
    refine ⟨c_hl, by rw [hDecF.ramExec_eq, hsKG, hsHL], hGHL, by omega,
      (hFrHL (sFuel1 j) (ki_fR_not_mem_loadGQRegs _)).trans
        ((hFrKG (sFuel1 j) (by ki_ne) (by ki_ne) (by ki_ne) (by ki_ne)).trans (by simp [c2, RAMData.set])),
      (hFrHL (sFuel2 j) (ki_fR_not_mem_loadGQRegs _)).trans hC0KG,
      (hFrHL (sMode j) (ki_fR_not_mem_loadGQRegs _)).trans hC1KG,
      by dsimp [c2] at htKG; omega, fun u hu => by rw [hMemIn u hu, hMemKG]; rfl,
      fun addr hOut => (hMemOut addr hOut).trans (by rw [hMemKG]; rfl),
      fun rg hS => (hFrHL rg (ki_savedAbove_not_mem_loadGQRegs hS)).trans (hAboveKG rg hS),
      fun rg hB => (hFrHL rg (ki_savedBelow_not_mem_loadGQRegs hB)).trans
        ((hFrKG rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_sys hB (by decide))
            (ki_savedBelow_ne_sFuel2 hB) (ki_savedBelow_ne_sMode hB)).trans
          (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne (ki_savedBelow_ne_sFuel1 hB)])),
      fun cls => (hFrHL _ (ki_capReg_not_mem_loadGQRegs cls)).trans (hCapsKG cls),
      fun idx h1 h2 h3 => (hFrHL _ (ki_fR_not_mem_loadGQRegs _)).trans
        ((hFrKG _ (by ki_ne) (by ki_ne) h2 h3).trans (by dsimp [c2, RAMData.set]; rw [Function.update_of_ne h1]))⟩
  · simp only [hOk]
    have hNPos : ¬ (if isK1 then 0 < c1 else 0 < c0) := by cases isK1 <;> simp_all
    simp only [hNPos, ↓reduceIte] at hpcKG
    exact ⟨c_kg, by rw [hDecF.ramExec_eq, hsKG], hGKG, hpcKG, hMemKG,
      by dsimp [c2] at htKG; omega, hAboveKG, hCapsKG⟩

theorem stage1EntryStageIn_exec {r_A w slotWords maxTime siPC qTot cnt0 cnt1 : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {p : KiProg r_A} (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (hProg : ProgAt p siPC (stageInCode w slotWords j.val (stageBank w j) siPC (.constBits [])))
    (c_in c_pre : KiCfg r_A) (hpc : c_pre.pc = siPC) (hGPre : GlobalStateInv w c_pre)
    (hInitBelow : InitBelow w initP0 (j.val + 1) c_in) (hMemPre : c_pre.data.mem = c_in.data.mem)
    (hQFPre : c_pre.data.regs (sFuel1 j) = qTot) (hC0Pre : c_pre.data.regs (sFuel2 j) = cnt0)
    (hC1Pre : c_pre.data.regs (sMode j) = cnt1) (hBkPre : c_pre.data.regs (sBank j) = stageBank w j)
    (hAbovePre : ∀ rg, KiSavedAbove (j.val + 1) rg → c_pre.data.regs rg = c_in.data.regs rg)
    (hBelowPre : ∀ rg, IsSavedBelow j.val rg → c_pre.data.regs rg = c_in.data.regs rg)
    (hCapsPre : ∀ cls : Fin 4, c_pre.data.regs (capReg cls) = c_in.data.regs (capReg cls))
    (hTime : c_pre.time + stageInStepBound w (.constBits []) ≤ maxTime) :
    ∃ c_si : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c_pre = ramExec (spec := spec) w p maxTime c_si ∧
      GlobalStateInv w c_si ∧ c_si.pc = siPC + stageInCodeLen w (.constBits []) ∧
      c_si.time ≤ c_pre.time + stageInStepBound w (.constBits []) ∧
      (∀ rg, KiSavedAbove (j.val + 1) rg → c_si.data.regs rg = c_in.data.regs rg) ∧
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr →
        c_si.data.mem addr = c_in.data.mem addr) ∧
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
  have hMemSiBelow : ∀ addr, IsSavedMemBelow w slotWords j.val addr →
      c_si.data.mem addr = c_in.data.mem addr := fun addr hM =>
    (hMemOutSi addr (isSavedMemBelow_not_stageBank j le_rfl hM) (by
      have hLt := isSavedMemBelow_not_highSlot (by omega) hM
      unfold stageScratchSlot slotBase at hLt ⊢; left
      have : (3 + 3 * j.val) * slotWords ≤ (4 + 3 * j.val) * slotWords :=
        Nat.mul_le_mul_right _ (by omega)
      omega)).trans (by rw [hMemPre])
  have hRegSiBelow : ∀ rg, IsSavedBelow j.val rg → c_si.data.regs rg = c_in.data.regs rg :=
    fun rg hB => (hFrSi rg (ki_savedBelow_not_mem_stageInRegs hB)).trans (hBelowPre rg hB)
  refine ⟨c_si, hsSI, hGSi, by rw [stageInCode_length] at hpcSi; exact hpcSi, htSi,
    fun rg hS => (hFrSi rg (ki_savedAbove_not_mem_stageInRegs hS)).trans (hAbovePre rg hS),
    fun addr hM => (hMemOutSi addr (isSavedMemAbove_succ_not_stageBank j hM)
      (isSavedMemAbove_succ_not_stageScratchSlot j hM)).trans (by rw [hMemPre]),
    ⟨⟨hInitP0Pres hInitBelow.1 (fun a ha => hMemSiBelow a (isSavedMemBelow_mono (Nat.zero_le _) ha))
        (fun k => hRegSiBelow (fA k) (Or.inl ⟨k, rfl⟩)),
      fun a hLo hHi => (hMemSiBelow a (Or.inl hHi)).trans
        (hInitBelow.2.1 a hLo (lt_of_lt_of_le hHi (Nat.mul_le_mul_right _ (by omega)))),
      fun i hLo hHi => (hRegSiBelow (fR i) (Or.inr ⟨i, Or.inr ⟨hLo, hHi⟩, rfl⟩)).trans
        (hInitBelow.2.2 i hLo (by omega))⟩,
     (hFrSi _ (ki_fR_not_mem_stageInRegs _)).trans hQFPre,
     (hFrSi _ (ki_fR_not_mem_stageInRegs _)).trans hC0Pre,
     (hFrSi _ (ki_fR_not_mem_stageInRegs _)).trans hC1Pre⟩,
    fun cls => (hFrSi _ (ki_capReg_not_mem_stageInRegs cls)).trans (hCapsPre cls),
    (hFrSi _ (ki_fR_not_mem_stageInRegs _)).trans hBkPre,
    fun idx => hFrSi _ (ki_fR_not_mem_stageInRegs idx),
    memStart_writeWords_stageBank j _ (by simpa [stageInBits] using hMemBankSi) fun k hk => by
      rw [hMemPre]; refine hInitBelow.2.1 _ ?_ ?_
      · unfold stageBank
        have : 4 * bankSz w ≤ (4 + j.val) * bankSz w := Nat.mul_le_mul_right _ (by omega)
        omega
      · unfold stageBank
        have : (4 + j.val + 1) * bankSz w ≤ (4 + (j.val + 1)) * bankSz w :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega⟩

theorem extractLoadBool_exec {r_A w slotWords maxTime basePC r₀ : ℕ} {p : KiProg r_A} (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (extractBoolBitCode (sBit j) basePC ++ loadBoolForStageCode w j))
    (snap₁ : RAMSnapshot r₀) (b : Bool) (c_done : KiCfg r_A) (hpc : c_done.pc = basePC)
    (hG : GlobalStateInv w c_done)
    (hIco : ∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
      (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < (4 + j.val) * bankSz w)
    (hDec : decodeOrDefault false (unpackWords w c_done.data.mem
      (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b)
    (hMem₁ : ∀ u < bankSz w, c_done.data.mem (stageBank w j + u) = snap₁.data.mem u)
    (hTime : c_done.time + 11 ≤ maxTime) :
    ∃ c_fu : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c_done = ramExec (spec := spec) w p maxTime c_fu ∧
      GlobalStateInv w c_fu ∧ c_fu.pc = basePC + 9 ∧
      (∀ u < bankSz w, c_fu.data.mem (stageBank w j + u) =
        writeWords snap₁.data.mem 0 ([b].length :: packBits w [b]) u) ∧
      (∀ addr, addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr →
        c_fu.data.mem addr = c_done.data.mem addr) ∧
      c_fu.time ≤ c_done.time + 11 ∧
      (∀ rg, rg ≠ regBank → rg ≠ regTmp1 → rg ≠ sBit j →
        c_fu.data.regs rg = c_done.data.regs rg) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hj8 := j.isLt; obtain ⟨pExtr, pLoad⟩ := ProgAt.split_append hProg
  obtain ⟨c_eb, hsEB, hpcEB, hBitEB, hFrEB, hmemEB, _, hTcZ, hTcSub, htEB⟩ :=
    extractBoolBitCode_exec (spec := spec) (maxTime := maxTime) (regBit := sBit j) hw1
      (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _)
      (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 11 (by decide) _)
      pExtr c_done hpc hG.hZero hG.hOne (by omega)
  rw [hDec] at hBitEB
  have hGEb := ki_mkGInv_frame hG (P := fun rg => rg ≠ sBit j) hFrEB
    (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _) (sysReg_ne_fR 2 (by decide) _)
    (fun cls => capReg_ne_fR cls _) (hmemEB ▸ hG.hMemFits) fun addr ha => by
      by_cases hLen0 : c_done.data.regs regALen = 0
      · rw [hTcZ hLen0] at ha; exact hG.hTouched addr ha
      · rcases Finset.mem_insert.1 (hTcSub ha) with rfl | ha0
        · have hWFPos : 0 < wordsFor w (c_done.data.regs regALen) := by
            unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
            exact Nat.div_pos (by omega) (by omega)
          have hPtrLt := hIco _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          have h4j15 : (4 + j.val) * bankSz w ≤ 15 * bankSz w := Nat.mul_le_mul_right _ (by omega)
          omega
        · exact hG.hTouched addr ha0
  obtain ⟨c_fu, hsLF, hGFu, hpcFu, hMemInFu, hMemOutFu, _, htFu, hFrFu⟩ :=
    loadBoolForStageCode_exec (spec := spec) (maxTime := maxTime) j G_geom
      (by simpa [extractBoolBitCode_length] using pLoad) snap₁ b c_eb hpcEB hGEb hBitEB
      (fun u hu => by rw [hmemEB]; exact hMem₁ u hu) (by omega)
  exact ⟨c_fu, by rw [hsEB, hsLF], hGFu, by omega, hMemInFu,
    fun addr hOut => (hMemOutFu addr hOut).trans (by rw [hmemEB]), by omega,
    fun rg h1 h2 h3 => (hFrFu rg h1 h2).trans (hFrEB rg h3)⟩

end GadgetExec

section AbortCoupling
variable {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
  {σ_ext β : Type}

theorem abortExit_couples {r_A w slotWords maxTime hDonePC abortPC : ℕ} {p : KiProg r_A}
    (j : Fin 8) (G_geom : BankGeom w slotWords) (hProgAb : ProgAt p abortPC (abortExitCode hDonePC))
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
    (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β)
    (hExit : KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime hDonePC (j.val + 1) p Rel_final
      parentReserve parentInv K_halt)
    (st : σ_ext) (caps : Fin 4 → ℕ) (c : KiCfg r_A) (hG : GlobalStateInv w c) (hP : parentInv st c)
    (hCaps : ∀ cls : Fin 4, c.data.regs (capReg cls) = caps cls)
    (hpc : c.pc = abortPC) (hT : c.time + 3 + parentReserve st ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (KiSimOut spec_out ansOut w p maxTime c) (K_halt false st) := by
  obtain ⟨c_done, hsAb, hGD, hpcD, hAP0, hAL0, hMemD, _, htD, hFrD⟩ :=
    abortExitCode_exec (spec := spec_out) (maxTime := maxTime) hProgAb c hpc hG (by omega)
  dsimp only [KiSimOut]; rw [hsAb]
  have hWF0 : wordsFor w 0 = 0 := by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    unfold wordsFor; split_ifs with h0; omega; exact Nat.div_eq_of_lt (by omega)
  exact hExit false st caps c_done hGD
    (hParentPres hP (fun rg hS => hFrD rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
        (ki_savedAbove_ne_sys hS (by decide) (by decide))) (fun _ _ => by rw [hMemD]))
    (fun cls => (hFrD (capReg cls) (ki_capReg_ne_sys cls (by decide) (by decide))
      (ki_capReg_ne_sys cls (by decide) (by decide))).trans (hCaps cls))
    hpcD (by rw [hAP0, hAL0, hWF0]; exact Nat.two_pow_pos w)
    (fun x hx => by rw [hAP0, hAL0, hWF0] at hx; simp at hx)
    (by rw [hAP0, hAL0]; simp [unpackWords, decodeOrDefault, BitCodec.decode]) (by omega)

theorem stage1_handleEntry_fuel0_couples {r_A w slotWords maxTime hePC abortPC hDonePC : ℕ}
    {p : KiProg r_A} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (pHandleE : ProgAt p hePC
      ([ .branch (.eq (sFuel1 j) regZero) abortPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
        bhKindGuardCode j (hePC + 2) abortPC ++ loadGQWordsAtStageBankCode w j (hePC + 12)))
    (pAbEx : ProgAt p abortPC (abortExitCode hDonePC))
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
    (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β)
    (hExit : KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime hDonePC (j.val + 1) p Rel_final
      parentReserve parentInv K_halt)
    (st : σ_ext) (caps : Fin 4 → ℕ) (c : KiCfg r_A) (hG : GlobalStateInv w c) (hP : parentInv st c)
    (hCaps : ∀ cls : Fin 4, c.data.regs (capReg cls) = caps cls)
    (hpc : c.pc = hePC) (hF0 : c.data.regs (sFuel1 j) = 0)
    (hT : c.time + 4 + parentReserve st ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (KiSimOut spec_out ansOut w p maxTime c) (K_halt false st) := by
  obtain ⟨c_ab, hsAb, hGAb, hpcAb, hDataAb, htAb⟩ :=
    stage1HandleEntry_fuel0_exec (spec := spec_out) (maxTime := maxTime) j pHandleE c hpc hG hF0 (by omega)
  dsimp only [KiSimOut]; rw [hsAb]
  exact abortExit_couples (ansOut := ansOut) (clsP := clsP) j G_geom pAbEx Rel_final parentReserve
    parentInv hParentPres K_halt hExit st caps c_ab hGAb
    (hParentPres hP (fun _ _ => by rw [hDataAb]) (fun _ _ => by rw [hDataAb]))
    (fun cls => by rw [hDataAb]; exact hCaps cls) hpcAb (by omega)

end AbortCoupling

private theorem bhQueryKind_mask_iff_cli {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) (gq : (BhCliGA S ℓ).Domain)
    (hbs : unpackWords w mem addr len = BitCodec.encode gq) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind gq = 1 := by
  rcases gq with x | smq
  · exact bhQueryKind_mask_iff hw (Sum.inl x : (BhG S ℓ).Domain) hbs
  · have hw0 : 0 < w := by omega
    have hLen := unpackWords_length hw0 mem addr len
    have hEncSm : BitCodec.encode (Sum.inr smq : (BhCliGA S ℓ).Domain) = true :: BitCodec.encode smq := rfl
    have h0Len : 0 < len := by rw [← hLen, hbs, hEncSm]; simp
    have hGet : (unpackWords w mem addr len)[0]'(by rw [hLen]; exact h0Len) = true := by
      simp [hbs, hEncSm]
    rw [unpackWords_getElem hw0 mem addr len 0 h0Len, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at hGet
    have hNe : mem addr &&& 4095 ≠ 860 := fun hEq => by
      have ht := congrArg (fun n => Nat.testBit n 0) hEq; rw [Nat.testBit_and, hGet] at ht; simp at ht
    have hK : bhQueryKind (Sum.inr smq : (BhCliGA S ℓ).Domain) ≠ 1 := by simp [bhQueryKind]
    exact ⟨fun h => absurd h hNe, fun h => absurd h hK⟩

/-- Unified code-layout configuration for 2-kind abort-capable 1-stage transducers (`Adapt`/`Kind`). -/
structure Stage1AbortCfg (r_A w slotWords : ℕ) where
  j : Fin 8
  subCodeLen : ℕ
  subEntryOff : ℕ
  subQRetOff : ℕ
  subNumCallers : ℕ
  subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A
  R : OracleRAMTransducer
  hr₀ : R.r ≤ 256
  qTot : ℕ
  cnt0 : ℕ
  cnt1 : ℕ
  extraEntry : KiProg r_A
  extraEntryLen : ℕ
  postHandle : (abortPC subQRetPC : ℕ) → KiProg r_A
  postHandleLen : ℕ
  midGuard : (guardPC abortPC rawBridgePC : ℕ) → KiProg r_A
  midGuardLen : ℕ

namespace Stage1AbortCfg
variable {r_A w slotWords : ℕ} (C : Stage1AbortCfg r_A w slotWords)

@[expose] def initUnitOff : ℕ :=
  C.subCodeLen + (4 + C.extraEntryLen) + stageInCodeLen w (.constBits [])
@[expose] def passAOff : ℕ := C.initUnitOff + stageUnitLen2 r_A C.j C.hr₀ C.R.initP
@[expose] def handleEntryOff : ℕ := C.passAOff + 1
@[expose] def handleUnitOff : ℕ := C.handleEntryOff + 51
@[expose] def postHandleOff : ℕ := C.handleUnitOff + stageUnitLen2 r_A C.j C.hr₀ C.R.handleP
@[expose] def childHaltOff : ℕ := C.postHandleOff + C.postHandleLen
@[expose] def finUnitOff : ℕ := C.childHaltOff + 9
@[expose] def abortExitOff : ℕ := C.finUnitOff + stageUnitLen2 r_A C.j C.hr₀ C.R.finishP
@[expose] def initRouterOff : ℕ := C.abortExitOff + 3
@[expose] def handleRouterOff : ℕ := C.initRouterOff + 6
@[expose] def finRouterOff : ℕ := C.handleRouterOff + 6
@[expose] def midGuardOff : ℕ := C.finRouterOff + 6
@[expose] def rawBridgeOff : ℕ := C.midGuardOff + C.midGuardLen
@[expose] def codeLen : ℕ := C.rawBridgeOff + 158

@[expose] def phaseDispPCs (basePC : ℕ) : List ℕ :=
  [ relocCallDispPC2 (basePC + C.initUnitOff) C.R.initP,
    relocCallDispPC2 (basePC + C.handleUnitOff) C.R.handleP,
    relocCallDispPC2 (basePC + C.finUnitOff) C.R.finishP ]

@[simp] theorem phaseDispPCs_length (basePC : ℕ) : (C.phaseDispPCs basePC).length = 3 := rfl

theorem phaseDispPCs_bounds (basePC : ℕ) :
    ∀ t ∈ C.phaseDispPCs basePC, basePC ≤ t ∧ t ≤ basePC + C.codeLen := by
  intro t ht
  have hD0 := relocCallDispPC2_stage_bounds (r_A := r_A) C.j C.hr₀ (basePC + C.initUnitOff) C.R.initP
  have hD1 := relocCallDispPC2_stage_bounds (r_A := r_A) C.j C.hr₀ (basePC + C.handleUnitOff) C.R.handleP
  have hD2 := relocCallDispPC2_stage_bounds (r_A := r_A) C.j C.hr₀ (basePC + C.finUnitOff) C.R.finishP
  simp only [phaseDispPCs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;>
    (dsimp only [initUnitOff, handleUnitOff, finUnitOff, handleEntryOff, passAOff, childHaltOff,
      postHandleOff, codeLen, rawBridgeOff, midGuardOff, finRouterOff, handleRouterOff,
      initRouterOff, abortExitOff] at hD0 hD1 hD2 ⊢; omega)

@[expose] def mkCode (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) : KiProg r_A :=
  C.subMkCode basePC (basePC + C.handleEntryOff) (basePC + C.childHaltOff) midPrimPC faultPC ++
  (([ .const (sFuel1 C.j) C.qTot, .const (sFuel2 C.j) C.cnt0, .const (sMode C.j) C.cnt1,
      .const (sBank C.j) (stageBank w C.j) ] ++ C.extraEntry) ++
    stageInCode w slotWords C.j.val (stageBank w C.j)
      (basePC + C.subCodeLen + (4 + C.extraEntryLen)) (.constBits [])) ++
  relocCallUnit2 (embStage C.j C.hr₀) (sBank C.j) (stageBank w C.j) (bankSz w)
    (basePC + C.initUnitOff) (basePC + C.initRouterOff) (basePC + C.passAOff) faultPC C.R.initP ++
  [ .jump (basePC + C.subEntryOff) ] ++
  ([ .branch (.eq (sFuel1 C.j) regZero) (basePC + C.abortExitOff),
     .bin .sub (sFuel1 C.j) (sFuel1 C.j) regOne ] ++
    bhKindGuardCode C.j (basePC + C.handleEntryOff + 2) (basePC + C.abortExitOff) ++
    loadGQWordsAtStageBankCode w C.j (basePC + C.handleEntryOff + 12)) ++
  relocCallUnit2 (embStage C.j C.hr₀) (sBank C.j) (stageBank w C.j) (bankSz w)
    (basePC + C.handleUnitOff) (basePC + C.handleRouterOff) (basePC + C.postHandleOff)
    faultPC C.R.handleP ++
  C.postHandle (basePC + C.abortExitOff) (basePC + C.subQRetOff) ++
  (extractBoolBitCode (sBit C.j) (basePC + C.childHaltOff) ++ loadBoolForStageCode w C.j) ++
  relocCallUnit2 (embStage C.j C.hr₀) (sBank C.j) (stageBank w C.j) (bankSz w)
    (basePC + C.finUnitOff) (basePC + C.finRouterOff) hDonePC faultPC C.R.finishP ++
  abortExitCode hDonePC ++
  (stagePhaseRouterCode C.j 0 (C.subNumCallers + 0) midPrimPC (basePC + C.midGuardOff) ++
   stagePhaseRouterCode C.j 1 (C.subNumCallers + 1) midPrimPC (basePC + C.midGuardOff) ++
   stagePhaseRouterCode C.j 2 (C.subNumCallers + 2) midPrimPC (basePC + C.midGuardOff)) ++
  C.midGuard (basePC + C.midGuardOff) (basePC + C.abortExitOff) (basePC + C.rawBridgeOff) ++
  stageRawQBridgeAndRetCode w slotWords C.j (basePC + C.rawBridgeOff) qUpPC
    (C.phaseDispPCs basePC) faultPC

theorem mkCode_length (hSubLen : ∀ b q h m f, (C.subMkCode b q h m f).length = C.subCodeLen)
    (hExLen : C.extraEntry.length = C.extraEntryLen)
    (hPHLen : ∀ a r, (C.postHandle a r).length = C.postHandleLen)
    (hMGLen : ∀ g a r, (C.midGuard g a r).length = C.midGuardLen)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    (C.mkCode basePC qUpPC hDonePC midPrimPC faultPC).length = C.codeLen := by
  unfold mkCode codeLen rawBridgeOff midGuardOff finRouterOff handleRouterOff initRouterOff
    abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff
  simp only [List.length_append, hSubLen, hExLen, hPHLen, hMGLen, stageInCode_length,
    relocCallUnit2_stage_length, bhKindGuardCode_length, loadGQWordsAtStageBankCode_length,
    extractBoolBitCode_length, loadBoolForStageCode_length, abortExitCode_length,
    stagePhaseRouterCode_length, stageRawQBridgeAndRetCode_length, phaseDispPCs_length,
    List.length_cons, List.length_nil]
  omega

theorem codeLen_le_linear (hSIL : stageInCodeLen w (.constBits []) = 4) :
    C.codeLen ≤ C.subCodeLen +
      24 * (C.R.initP.length + C.R.handleP.length + C.R.finishP.length) +
      C.extraEntryLen + C.postHandleLen + C.midGuardLen + 260 := by
  have hU : ∀ p₀ : RAMProgram C.R.r, stageUnitLen2 r_A C.j C.hr₀ p₀ ≤ 24 * p₀.length + 2 := fun p₀ => by
    rw [← relocCallUnit2_stage_length]
    exact Computational.Proofs.WordRAM.Link.RelocCallUnit2.relocCallUnit2_length_le_linear
      (r_A := r_A) (embStage C.j C.hr₀) (sBank C.j) (stageBank w C.j) (bankSz w) 0 0 0 0 p₀
  have h1 := hU C.R.initP; have h2 := hU C.R.handleP; have h3 := hU C.R.finishP
  unfold codeLen rawBridgeOff midGuardOff finRouterOff handleRouterOff initRouterOff
    abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff
  rw [hSIL]; omega

theorem mkCode_progs {p : KiProg r_A}
    (hSubLen : ∀ b q h m f, (C.subMkCode b q h m f).length = C.subCodeLen)
    (hExLen : C.extraEntry.length = C.extraEntryLen)
    (hPHLen : ∀ a r, (C.postHandle a r).length = C.postHandleLen)
    (hMGLen : ∀ g a r, (C.midGuard g a r).length = C.midGuardLen)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hProg : ProgAt p basePC (C.mkCode basePC qUpPC hDonePC midPrimPC faultPC)) :
    ProgAt p basePC
      (C.subMkCode basePC (basePC + C.handleEntryOff) (basePC + C.childHaltOff) midPrimPC faultPC) ∧
    (ProgAt p (basePC + C.subCodeLen)
        [ .const (sFuel1 C.j) C.qTot, .const (sFuel2 C.j) C.cnt0, .const (sMode C.j) C.cnt1,
          .const (sBank C.j) (stageBank w C.j) ] ∧
      ProgAt p (basePC + C.subCodeLen + 4) C.extraEntry ∧
      ProgAt p (basePC + C.subCodeLen + (4 + C.extraEntryLen))
        (stageInCode w slotWords C.j.val (stageBank w C.j)
          (basePC + C.subCodeLen + (4 + C.extraEntryLen)) (.constBits []))) ∧
    ProgAt p (basePC + C.initUnitOff)
      (relocCallUnit2 (embStage C.j C.hr₀) (sBank C.j) (stageBank w C.j) (bankSz w)
        (basePC + C.initUnitOff) (basePC + C.initRouterOff) (basePC + C.passAOff) faultPC C.R.initP) ∧
    ProgAt p (basePC + C.passAOff) [ .jump (basePC + C.subEntryOff) ] ∧
    ProgAt p (basePC + C.handleEntryOff)
      ([ .branch (.eq (sFuel1 C.j) regZero) (basePC + C.abortExitOff),
         .bin .sub (sFuel1 C.j) (sFuel1 C.j) regOne ] ++
        bhKindGuardCode C.j (basePC + C.handleEntryOff + 2) (basePC + C.abortExitOff) ++
        loadGQWordsAtStageBankCode w C.j (basePC + C.handleEntryOff + 12)) ∧
    ProgAt p (basePC + C.handleUnitOff)
      (relocCallUnit2 (embStage C.j C.hr₀) (sBank C.j) (stageBank w C.j) (bankSz w)
        (basePC + C.handleUnitOff) (basePC + C.handleRouterOff)
        (basePC + C.postHandleOff) faultPC C.R.handleP) ∧
    ProgAt p (basePC + C.postHandleOff) (C.postHandle (basePC + C.abortExitOff) (basePC + C.subQRetOff)) ∧
    ProgAt p (basePC + C.childHaltOff)
      (extractBoolBitCode (sBit C.j) (basePC + C.childHaltOff) ++ loadBoolForStageCode w C.j) ∧
    ProgAt p (basePC + C.finUnitOff)
      (relocCallUnit2 (embStage C.j C.hr₀) (sBank C.j) (stageBank w C.j) (bankSz w)
        (basePC + C.finUnitOff) (basePC + C.finRouterOff) hDonePC faultPC C.R.finishP) ∧
    ProgAt p (basePC + C.abortExitOff) (abortExitCode hDonePC) ∧
    (ProgAt p (basePC + C.initRouterOff)
        (stagePhaseRouterCode C.j 0 (C.subNumCallers + 0) midPrimPC (basePC + C.midGuardOff)) ∧
      ProgAt p (basePC + C.handleRouterOff)
        (stagePhaseRouterCode C.j 1 (C.subNumCallers + 1) midPrimPC (basePC + C.midGuardOff)) ∧
      ProgAt p (basePC + C.finRouterOff)
        (stagePhaseRouterCode C.j 2 (C.subNumCallers + 2) midPrimPC (basePC + C.midGuardOff))) ∧
    ProgAt p (basePC + C.midGuardOff)
      (C.midGuard (basePC + C.midGuardOff) (basePC + C.abortExitOff) (basePC + C.rawBridgeOff)) ∧
    ProgAt p (basePC + C.rawBridgeOff)
      (stageRawQBridgeAndRetCode w slotWords C.j (basePC + C.rawBridgeOff) qUpPC
        (C.phaseDispPCs basePC) faultPC) := by
  dsimp only [mkCode] at hProg
  obtain ⟨h011, p12⟩ := ProgAt.split_append hProg; obtain ⟨h010, p11⟩ := ProgAt.split_append h011
  obtain ⟨h09, p10⟩ := ProgAt.split_append h010; obtain ⟨h08, p9⟩ := ProgAt.split_append h09
  obtain ⟨h07, p8⟩ := ProgAt.split_append h08; obtain ⟨h06, p7⟩ := ProgAt.split_append h07
  obtain ⟨h05, p6⟩ := ProgAt.split_append h06; obtain ⟨h04, p5⟩ := ProgAt.split_append h05
  obtain ⟨h03, p4⟩ := ProgAt.split_append h04; obtain ⟨h02, p3⟩ := ProgAt.split_append h03
  obtain ⟨h01, p2⟩ := ProgAt.split_append h02; obtain ⟨p0, p1⟩ := ProgAt.split_append h01
  simp only [List.length_append, hSubLen, hExLen, hPHLen, hMGLen, stageInCode_length,
    relocCallUnit2_stage_length, bhKindGuardCode_length, loadGQWordsAtStageBankCode_length,
    extractBoolBitCode_length, loadBoolForStageCode_length, abortExitCode_length,
    stagePhaseRouterCode_length, List.length_cons, List.length_nil]
    at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  obtain ⟨p1a, p1si⟩ := ProgAt.split_append p1; obtain ⟨p1ctrl, p1ex⟩ := ProgAt.split_append p1a
  simp only [List.length_append, hExLen, List.length_cons, List.length_nil] at p1ex p1si
  obtain ⟨p10a, p10c⟩ := ProgAt.split_append p10; obtain ⟨p100, p101⟩ := ProgAt.split_append p10a
  simp only [List.length_append, stagePhaseRouterCode_length] at p101 p10c
  have hcast : ∀ {a b : ℕ} {pr : KiProg r_A}, ProgAt p a pr → a = b → ProgAt p b pr :=
    fun h e => e ▸ h
  exact ⟨p0, ⟨p1ctrl, p1ex, hcast p1si rfl⟩,
    hcast p2 (by unfold initUnitOff; omega),
    hcast p3 (by unfold passAOff initUnitOff; omega),
    hcast p4 (by unfold handleEntryOff passAOff initUnitOff; omega),
    hcast p5 (by unfold handleUnitOff handleEntryOff passAOff initUnitOff; omega),
    hcast p6 (by unfold postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega),
    hcast p7 (by unfold childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega),
    hcast p8 (by unfold finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega),
    hcast p9 (by unfold abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega),
    ⟨hcast p100 (by unfold initRouterOff abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega),
     hcast p101 (by unfold handleRouterOff initRouterOff abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega),
     hcast p10c (by unfold finRouterOff handleRouterOff initRouterOff abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega)⟩,
    hcast p11 (by unfold midGuardOff finRouterOff handleRouterOff initRouterOff abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega),
    hcast p12 (by unfold rawBridgeOff midGuardOff finRouterOff handleRouterOff initRouterOff abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega)⟩

private theorem progAllowed_append_iff {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    {p₁ p₂ : RAMProgram r} :
    ProgAllowed regOK tgtOK (p₁ ++ p₂) ↔ ProgAllowed regOK tgtOK p₁ ∧ ProgAllowed regOK tgtOK p₂ :=
  ⟨fun h => ⟨fun ins hi => h ins (List.mem_append_left _ hi),
     fun ins hi => h ins (List.mem_append_right _ hi)⟩,
   fun ⟨h₁, h₂⟩ => progAllowed_append h₁ h₂⟩

theorem mkCode_progAllowed {tgtOK : ℕ → Prop}
    (hSubAllowed : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      tgtOK qUpPC → tgtOK hDonePC → tgtOK midPrimPC → tgtOK faultPC → (∀ t, basePC ≤ t → tgtOK t) →
      ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
        (C.subMkCode basePC qUpPC hDonePC midPrimPC faultPC))
    (hExAllowed : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK C.extraEntry)
    (hPHAllowed : ∀ ab ret, tgtOK ab → tgtOK ret →
      ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (C.postHandle ab ret))
    (hMGAllowed : ∀ gPC ab rbPC, (∀ t, gPC ≤ t → tgtOK t) → tgtOK ab → tgtOK rbPC →
      ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (C.midGuard gPC ab rbPC))
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hHD : tgtOK hDonePC) (hMid : tgtOK midPrimPC) (hFlt : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (C.mkCode basePC qUpPC hDonePC midPrimPC faultPC) := by
  have hG : ∀ k, tgtOK (basePC + k) := fun k => hGe _ (by omega)
  have hGG : ∀ a, basePC ≤ a → ∀ t, a ≤ t → tgtOK t := fun _ ha t ht => hGe t (by omega)
  have pF : ∀ idx : Fin rChain, isProtectedCapReg (fR (r_A := r_A) idx) = false := not_isProtectedCapReg_fR
  dsimp only [mkCode]; simp only [progAllowed_append_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSubAllowed basePC _ _ midPrimPC faultPC (hG _) (hG _) hMid hFlt hGe,
      ⟨⟨by simp [ProgAllowed, InstrAllowed, sFuel1, sFuel2, sMode, sBank, pF], hExAllowed⟩,
       stageInCode_progAllowed w slotWords C.j.val (stageBank w C.j) _ (.constBits [])
         (fun t ht _ => hGe t (by omega))⟩⟩,
      relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ C.R.initP (hG _) (hG _) hFlt (hGG _ (by omega))⟩,
      by simp [ProgAllowed, InstrAllowed, hG]⟩,
      ⟨⟨by simp [ProgAllowed, InstrAllowed, sFuel1, pF, hG],
        bhKindGuardCode_progAllowed C.j _ _ (hG _) (hGe _ (by omega)) (hGe _ (by omega))⟩,
       loadGQWordsAtStageBankCode_progAllowed w C.j _ (fun t ht _ => hGe t (by omega))⟩⟩,
      relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ C.R.handleP (hG _) (hG _) hFlt (hGG _ (by omega))⟩,
      hPHAllowed _ _ (hG _) (hG _)⟩,
      ⟨extractBoolBitCode_progAllowed (sBit C.j) _ (by simp [sBit, pF]) (hGe _ (by omega)),
       loadBoolForStageCode_progAllowed w C.j⟩⟩,
      relocCallUnit2_progAllowed _ _ _ _ _ _ _ _ C.R.finishP (hG _) hHD hFlt (hGG _ (by omega))⟩,
      abortExitCode_progAllowed hDonePC hHD⟩,
      ⟨⟨stagePhaseRouterCode_progAllowed C.j 0 _ midPrimPC _ hMid (hG _),
        stagePhaseRouterCode_progAllowed C.j 1 _ midPrimPC _ hMid (hG _)⟩,
       stagePhaseRouterCode_progAllowed C.j 2 _ midPrimPC _ hMid (hG _)⟩⟩,
      hMGAllowed _ _ _ (hGG _ (by omega)) (hG _) (hG _)⟩,
      stageRawQBridgeAndRetCode_progAllowed w slotWords C.j _ qUpPC _ faultPC hQUp hFlt
        (fun t ht => hGe t (C.phaseDispPCs_bounds basePC t ht).1) (fun t ht _ => hGe t (by omega))⟩

theorem mkCode_instrBits_le (G_geom : BankGeom w slotWords) (subBits : ℕ)
    (hSubEntry : C.subEntryOff ≤ C.subCodeLen) (hSubQRet : C.subQRetOff ≤ C.subCodeLen)
    (hSubCallers : C.subNumCallers + 3 < immCapC)
    (hSubBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + C.subCodeLen + 10 < immCapC →
      qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
      ((C.subMkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ subBits)
    (hQSmall : C.qTot < immCapC) (hC0Small : C.cnt0 < immCapC) (hC1Small : C.cnt1 < immCapC)
    (hExLen : C.extraEntry.length = C.extraEntryLen) (hExSmall : ProgSmallC C.extraEntry)
    (hPHLen : ∀ a r, (C.postHandle a r).length = C.postHandleLen)
    (hPHSmall : ∀ a r, a < immCapC → r < immCapC → ProgSmallC (C.postHandle a r))
    (hMGLen : ∀ g a r, (C.midGuard g a r).length = C.midGuardLen)
    (hMGSmall : ∀ g a r, g + C.midGuardLen < immCapC → a < immCapC → r < immCapC →
      ProgSmallC (C.midGuard g a r))
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + C.codeLen + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC) (hMid : midPrimPC < immCapC)
    (hFlt : faultPC < immCapC) :
    ((C.mkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤
      subBits + relocTransducer1BitsTight C.R + 128000 +
        500 * (C.extraEntryLen + C.postHandleLen + C.midGuardLen) := by
  have hj8 := C.j.isLt
  have hSIL : stageInCodeLen w (.constBits []) = 4 := by simp [stageInCodeLen, packBits_nil]
  have hBankImm : stageBank w C.j + bankSz w < immCapC := by
    unfold stageBank; rw [show (4 + C.j.val) * bankSz w + bankSz w = (5 + C.j.val) * bankSz w by ring]
    exact G_geom.bank_lt_immCap (by omega)
  have hBankImm0 : stageBank w C.j < immCapC := by
    have := Nat.two_pow_pos (w - 4); unfold bankSz at hBankImm; omega
  have hBSzImm : bankSz w < immCapC := by simpa using G_geom.bank_lt_immCap (k := 1) (by decide)
  have hRS : ∀ idx : Fin rChain, RegSmall (fR (r_A := r_A) idx) = true := regSmall_fR_chain
  have hR0 : RegSmall (regZero (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR1 : RegSmall (regOne (r_R := rChain) (r_A := r_A)) = true := rfl
  have hSm : ∀ (pr : KiProg r_A) (n : ℕ), ProgSmallC pr → pr.length = n →
      (pr.map ramInstrBits).sum ≤ 500 * n := fun pr _ hP hL => hL ▸ ramInstrBits_sum_le_of_progSmallC hP
  have hB : ∀ k, k ≤ C.codeLen → basePC + k + 10 < immCapC := fun k hk => by omega
  have hUnit := fun (uPC rPC ePC : ℕ) (pr : RAMProgram C.R.r)
      (hU : uPC + stageUnitLen2 r_A C.j C.hr₀ pr < immCapC) (hR : rPC < immCapC) (hE : ePC < immCapC) =>
    relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage C.j C.hr₀) (sBank C.j)
      (stageBank w C.j) (bankSz w) uPC rPC ePC faultPC pr (fun _ => hRS _) (hRS _) hBankImm0 hBSzImm
      (by rw [relocCallUnit2_stage_length]; exact hU) hR hE hFlt
  have hB1 : ∀ off len, off + len ≤ C.codeLen → basePC + off + len < immCapC := fun _ _ h => by omega
  have hB0 : ∀ off, off ≤ C.codeLen → basePC + off < immCapC := fun _ h => by omega
  have hOffAll : C.subCodeLen ≤ C.initUnitOff ∧ C.initUnitOff ≤ C.passAOff ∧
      C.passAOff ≤ C.handleEntryOff ∧ C.handleEntryOff ≤ C.handleUnitOff ∧
      C.handleUnitOff ≤ C.postHandleOff ∧ C.postHandleOff ≤ C.childHaltOff ∧
      C.childHaltOff ≤ C.finUnitOff ∧ C.finUnitOff ≤ C.abortExitOff ∧
      C.abortExitOff ≤ C.initRouterOff ∧ C.initRouterOff ≤ C.handleRouterOff ∧
      C.handleRouterOff ≤ C.finRouterOff ∧ C.finRouterOff ≤ C.midGuardOff ∧
      C.midGuardOff ≤ C.rawBridgeOff ∧ C.rawBridgeOff + 158 = C.codeLen := by
    unfold codeLen rawBridgeOff midGuardOff finRouterOff handleRouterOff initRouterOff
      abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff
    omega
  have hSub := hSubBits basePC (basePC + C.handleEntryOff) (basePC + C.childHaltOff) midPrimPC faultPC
    (hB _ (by omega)) (hB0 _ (by omega)) (hB0 _ (by omega)) hMid hFlt
  have hUI := hUnit (basePC + C.initUnitOff) (basePC + C.initRouterOff) (basePC + C.passAOff) C.R.initP
    (hB1 _ _ (by unfold passAOff at hOffAll; omega)) (hB0 _ (by omega)) (hB0 _ (by omega))
  have hUH := hUnit (basePC + C.handleUnitOff) (basePC + C.handleRouterOff) (basePC + C.postHandleOff)
    C.R.handleP (hB1 _ _ (by unfold postHandleOff at hOffAll; omega)) (hB0 _ (by omega)) (hB0 _ (by omega))
  have hUF := hUnit (basePC + C.finUnitOff) (basePC + C.finRouterOff) hDonePC C.R.finishP
    (hB1 _ _ (by unfold abortExitOff at hOffAll; omega)) (hB0 _ (by omega)) hHD
  have b1 := hSm [ .const (sFuel1 C.j) C.qTot, .const (sFuel2 C.j) C.cnt0, .const (sMode C.j) C.cnt1,
      .const (sBank C.j) (stageBank w C.j) ] 4
    (by simp [ProgSmallC, InstrSmallC, sFuel1, sFuel2, sMode, sBank, hRS, hQSmall, hC0Small, hC1Small, hBankImm0]) rfl
  have bEx := hSm C.extraEntry C.extraEntryLen hExSmall hExLen
  have bSI := hSm (stageInCode w slotWords C.j.val (stageBank w C.j)
      (basePC + C.subCodeLen + (4 + C.extraEntryLen)) (.constBits [])) 4
    (stageInCode_progSmallC (r_A := r_A) (depth := C.j.val) (bankBase := stageBank w C.j)
      (basePC := basePC + C.subCodeLen + (4 + C.extraEntryLen)) G_geom (by omega) (.constBits [])
      hBankImm (by rw [stageInCode_length, hSIL]; have := hB C.initUnitOff (by omega); unfold initUnitOff at this; rw [hSIL] at this; omega)
      ⟨by unfold immCapC; decide, by simp [packBits_nil]; exact Nat.two_pow_pos (w - 4)⟩)
    (by rw [stageInCode_length, hSIL])
  have bJ := hSm [ .jump (basePC + C.subEntryOff) ] 1
    (by simp [ProgSmallC, InstrSmallC]; exact hB0 _ (by omega)) rfl
  have bHE0 := hSm [ .branch (.eq (sFuel1 C.j) regZero) (basePC + C.abortExitOff),
      .bin .sub (sFuel1 C.j) (sFuel1 C.j) regOne ] 2
    (by simp [ProgSmallC, InstrSmallC, sFuel1, hRS, hR0, hR1]; exact hB0 _ (by omega)) rfl
  have bKG := hSm (bhKindGuardCode C.j (basePC + C.handleEntryOff + 2) (basePC + C.abortExitOff)) 10
    (bhKindGuardCode_progSmallC C.j _ _ (by have := hB1 C.handleEntryOff 51 (by unfold handleUnitOff at hOffAll; omega); omega) (hB0 _ (by omega))) rfl
  have bLGQ := hSm (loadGQWordsAtStageBankCode w C.j (basePC + C.handleEntryOff + 12)) 39
    (loadGQWordsAtStageBankCode_progSmallC (slotWords := slotWords) C.j _ G_geom
      (by have := hB1 C.handleEntryOff 51 (by unfold handleUnitOff at hOffAll; omega); omega))
    (loadGQWordsAtStageBankCode_length w C.j _)
  have bPH := hSm (C.postHandle (basePC + C.abortExitOff) (basePC + C.subQRetOff)) C.postHandleLen
    (hPHSmall _ _ (hB0 _ (by omega)) (hB0 _ (by omega))) (hPHLen _ _)
  have bEB := hSm (extractBoolBitCode (sBit C.j) (basePC + C.childHaltOff)) 5
    (extractBoolBitCode_progSmallC (sBit (r_A := r_A) C.j) _ (hRS _)
      (hB1 _ _ (by unfold finUnitOff at hOffAll; omega)))
    (extractBoolBitCode_length _ _)
  have bLB := hSm (loadBoolForStageCode w C.j) 4
    (loadBoolForStageCode_progSmallC (slotWords := slotWords) C.j G_geom) (loadBoolForStageCode_length w C.j)
  have bAb := hSm (abortExitCode hDonePC) 3 (abortExitCode_progSmallC (r_A := r_A) hDonePC hHD) rfl
  have bRt : ∀ k : ℕ, k < 3 → ((stagePhaseRouterCode (r_A := r_A) C.j k (C.subNumCallers + k)
      midPrimPC (basePC + C.midGuardOff)).map ramInstrBits).sum ≤ 500 * 6 := fun k hk =>
    hSm _ 6 (stagePhaseRouterCode_progSmallC (r_A := r_A) C.j k (C.subNumCallers + k) midPrimPC
      (basePC + C.midGuardOff) (by unfold immCapC; omega) (by omega) hMid (hB0 _ (by omega))) rfl
  have bMG := hSm (C.midGuard (basePC + C.midGuardOff) (basePC + C.abortExitOff) (basePC + C.rawBridgeOff))
    C.midGuardLen (hMGSmall _ _ _ (hB1 _ _ (by unfold rawBridgeOff at hOffAll; omega))
      (hB0 _ (by omega)) (hB0 _ (by omega))) (hMGLen _ _ _)
  have bRB := hSm (stageRawQBridgeAndRetCode w slotWords C.j (basePC + C.rawBridgeOff) qUpPC
      (C.phaseDispPCs basePC) faultPC) 158
    (stageRawQBridgeAndRetCode_progSmallC (r_A := r_A) C.j (basePC + C.rawBridgeOff) qUpPC _ faultPC
      G_geom (by rw [phaseDispPCs_length]; clear * - hEnd hOffAll; omega) hQUp hFlt
      (by rw [phaseDispPCs_length]; unfold immCapC; decide)
      fun t ht => lt_of_le_of_lt (C.phaseDispPCs_bounds basePC t ht).2 (by omega))
    (by simp [stageRawQBridgeAndRetCode_length])
  have hR0' := bRt 0 (by decide); have hR1' := bRt 1 (by decide); have hR2' := bRt 2 (by decide)
  dsimp only [mkCode]; simp only [List.map_append, List.sum_append]
  unfold relocTransducer1BitsTight
  clear * - hSub hUI hUH hUF b1 bEx bSI bJ bHE0 bKG bLGQ bPH bEB bLB bAb hR0' hR1' hR2' bMG bRB
  omega

/-- Shared `execStart ∧ execResume` contract for `Stage1AbortCfg` coroutines (`Adapt` & `Kind`). -/
abbrev ExecProp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW ιOut : Type} {G_out : OracleSpec.{0, 0} ιW} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (ansG_out : G_out.Domain → ℕ) (n_out : ℕ)
    (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (subMkRetTargets : ℕ → List ℕ) (subNumCallers : ℕ)
    (compOut : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (timeB : ℕ) (PausedCtx : Type)
    (pausedInv : (gq : G_out.Domain) →
      (G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool) →
      ℕ → PausedCtx → KiCfg r_A → Prop) : Prop :=
  ∀ {σ_ext β : Type} {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : KiProg r_A},
    ModeSpec mode spec_out w clsP →
    HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ((subMkRetTargets basePC ++ C.phaseDispPCs basePC) ++ extraRets) faultPC p →
    Fits w ((subNumCallers + 3) + extraRets.length) →
    ProgAt p basePC (C.mkCode basePC qUpPC hDonePC (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC) →
    ∀ (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
      (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop),
    KiParentPres w slotWords (C.j.val + 1) parentInv →
    ∀ (stepGame : KiStepGameFn ℓ Pt G_out spec_out ansG_out ansOut Bool σ_ext β)
      (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β),
    KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP) w slotWords maxTime qUpPC
      (basePC + (C.rawBridgeOff + 58)) ansG_out n_out (fun _ => True) (C.j.val + 1) p Rel_final
      parentReserve parentInv pausedInv stepGame →
    KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime hDonePC (C.j.val + 1) p Rel_final
      parentReserve parentInv K_halt →
    (∀ (a : Unit) (st₀ : σ_ext) (caps : Fin 4 → ℕ) (c_in : KiCfg r_A),
      GlobalStateInv w c_in → InitBelow w initP0 (C.j.val + 1) c_in → parentInv st₀ c_in →
      (∀ cls : Fin 4, c_in.data.regs (capReg cls) = caps cls) → c_in.pc = basePC + C.subCodeLen →
      unpackWords w c_in.data.mem (upGQSlot w slotWords (C.j.val + 1)) 0 = BitCodec.encode a →
      c_in.time + timeB + parentReserve st₀ ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (KiSimOut spec_out ansOut w p maxTime c_in) (kiFold PE.simMPrim stepGame K_halt compOut st₀)) ∧
    (∀ (gq : G_out.Domain)
      (cont : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
      (bRem : ℕ) (ctx : PausedCtx)
      (ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a })
      (ansBits : List Bool) (st₀ : σ_ext) (caps : Fin 4 → ℕ) (cRet : KiCfg r_A),
      BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = BitCodec.encode gq ++ ansBits →
      ansBits.length ≤ ansG_out gq → GlobalStateInv w cRet → parentInv st₀ cRet →
      pausedInv gq cont bRem ctx cRet →
      (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps cls) →
      cRet.pc = basePC + (C.rawBridgeOff + 58) → cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + (C.j.val + 1)) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * (C.j.val + 1)) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      cRet.time + bRem + parentReserve st₀ ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (KiSimOut spec_out ansOut w p maxTime cRet) (kiFold PE.simMPrim stepGame K_halt (cont ans.1) st₀))

/-- Shared static `KiInnerSub` builder from a `Stage1AbortCfg` (`Adapt` & `Kind`). -/
@[expose] def mkKiInnerSub {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιW ιOut : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {n_in : ℕ} {ans_in : G_in.Domain → ℕ} (ansG_out : G_out.Domain → ℕ) (n_out : ℕ)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (G_geom : BankGeom w slotWords)
    (sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 C.j.val)
    (hSubFields : C.subCodeLen = sub.codeLen ∧ C.subEntryOff = sub.entryOff ∧
      C.subQRetOff = sub.qRetOff ∧ C.subNumCallers = sub.numCallers ∧ C.subMkCode = sub.mkCode)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (hQSmall : C.qTot < immCapC) (hC0Small : C.cnt0 < immCapC) (hC1Small : C.cnt1 < immCapC)
    (hExLen : C.extraEntry.length = C.extraEntryLen)
    (hExAllowed : ∀ tgtOK : ℕ → Prop, ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK C.extraEntry)
    (hExSmall : ProgSmallC C.extraEntry)
    (hPHLen : ∀ a r, (C.postHandle a r).length = C.postHandleLen)
    (hPHAllowed : ∀ (tgtOK : ℕ → Prop) ab ret, tgtOK ab → tgtOK ret →
      ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (C.postHandle ab ret))
    (hPHSmall : ∀ a r, a < immCapC → r < immCapC → ProgSmallC (C.postHandle a r))
    (hMGLen : ∀ g a r, (C.midGuard g a r).length = C.midGuardLen)
    (hMGAllowed : ∀ (tgtOK : ℕ → Prop) gPC ab rbPC, (∀ t, gPC ≤ t → tgtOK t) → tgtOK ab → tgtOK rbPC →
      ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (C.midGuard gPC ab rbPC))
    (hMGSmall : ∀ g a r, g + C.midGuardLen < immCapC → a < immCapC → r < immCapC →
      ProgSmallC (C.midGuard g a r))
    (bitsExtra : ℕ) (hBitsSlack : 128000 + 500 * (C.extraEntryLen + C.postHandleLen + C.midGuardLen) ≤ bitsExtra)
    (compOut : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (hShortOut : AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG_out n_out
      (fun _ => True) compOut)
    (timeB : ℕ) (PausedCtx : Type)
    (pausedInv : (gq : G_out.Domain) → (G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool) →
      ℕ → PausedCtx → KiCfg r_A → Prop)
    (pausedInv_ext : ∀ {gq cont bRem ctx c₁ c₂}, pausedInv gq cont bRem ctx c₁ →
      (∀ rg, IsSavedBelow (C.j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords (C.j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) →
      pausedInv gq cont bRem ctx c₂)
    (pausedBRem_le : ∀ {gq cont bRem ctx c}, pausedInv gq cont bRem ctx c → bRem ≤ timeB)
    (pausedContShort : ∀ {gq cont bRem ctx c}, pausedInv gq cont bRem ctx c →
      ∀ a, ShortAnsAt G_out ansG_out gq a →
        AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG_out n_out (fun _ => True) (cont a))
    (hExec : C.ExecProp PE ansG_out n_out initP0 sub.mkRetTargets sub.numCallers compOut timeB PausedCtx pausedInv) :
    KiInnerSub (G := G_out) PE ansG_out n_out (fun _ => True) Unit r_A w slotWords initP0 (C.j.val + 1) :=
  { aInLen := 0, comp := fun _ => compOut, hShort := fun _ => hShortOut
    numCallers := sub.numCallers + 3
    mkRetTargets := fun basePC => sub.mkRetTargets basePC ++ C.phaseDispPCs basePC
    hRetLen := fun basePC => by simp [sub.hRetLen basePC]
    codeLen := C.codeLen, entryOff := C.subCodeLen, qRetOff := C.rawBridgeOff + 58
    hEntryOff := by
      unfold codeLen rawBridgeOff midGuardOff finRouterOff handleRouterOff initRouterOff abortExitOff
        finUnitOff childHaltOff postHandleOff handleUnitOff handleEntryOff passAOff initUnitOff; omega
    hQRetOff := by unfold codeLen; omega
    mkCode := C.mkCode
    hCodeLen := C.mkCode_length (fun b q h m f => by rw [hSubFields.2.2.2.2, hSubFields.1]; exact sub.hCodeLen b q h m f)
      hExLen hPHLen hMGLen
    hRetBounds := fun basePC t ht => by
      rcases List.mem_append.1 ht with htS | htD
      · obtain ⟨h1, h2⟩ := sub.hRetBounds basePC t htS
        have hCL : sub.codeLen ≤ C.codeLen := by
          rw [← hSubFields.1]; unfold codeLen rawBridgeOff midGuardOff finRouterOff handleRouterOff
            initRouterOff abortExitOff finUnitOff childHaltOff postHandleOff handleUnitOff
            handleEntryOff passAOff initUnitOff; omega
        exact ⟨h1, le_trans h2 (by omega)⟩
      · exact C.phaseDispPCs_bounds basePC t htD
    hProgAllowed := fun {tgtOK} basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe =>
      C.mkCode_progAllowed (fun b q h m f hq hh hm hf hg => by
          rw [hSubFields.2.2.2.2]; exact sub.hProgAllowed b q h m f hq hh hm hf hg)
        (hExAllowed tgtOK) (hPHAllowed tgtOK) (hMGAllowed tgtOK)
        basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe
    instrBitsBound := sub.instrBitsBound + relocTransducer1BitsTight C.R + bitsExtra
    hInstrBits := fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      le_trans (C.mkCode_instrBits_le G_geom sub.instrBitsBound
        (by rw [hSubFields.1, hSubFields.2.1]; exact sub.hEntryOff)
        (by rw [hSubFields.1, hSubFields.2.2.1]; exact sub.hQRetOff)
        (by rw [hSubFields.2.2.2.1]; exact hSubCallers)
        (fun b q h m f he hq hh hm hf => by
          rw [hSubFields.2.2.2.2]; rw [hSubFields.1] at he; exact sub.hInstrBits b q h m f he hq hh hm hf)
        hQSmall hC0Small hC1Small hExLen hExSmall hPHLen hPHSmall hMGLen hMGSmall
        basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt) (by omega)
    timeBudget := timeB, PausedCtx := PausedCtx, pausedInv := pausedInv
    pausedInv_ext := pausedInv_ext, pausedBRem_le := pausedBRem_le, pausedContShort := pausedContShort
    execStart := fun hM H hCF hP Rel pR pI hPP sG Kh hSG hE => (hExec hM H hCF hP Rel pR pI hPP sG Kh hSG hE).1
    execResume := fun hM H hCF hP Rel pR pI hPP sG Kh hSG hE => (hExec hM H hCF hP Rel pR pI hPP sG Kh hSG hE).2 }

end Stage1AbortCfg

theorem ramPhaseHaltsStepAt_of_memOK_le {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q Sp₁ Sp₂ B₁ B₂ : ℕ} {ansW : spec.Domain → ℕ}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    (hB : B₁ ≤ B₂) (hSp : ∀ s : Finset ℕ, s.card ≤ Sp₁ → (∀ a ∈ s, a < B₁) → s.card ≤ Sp₂)
    (hPost : ∀ out sn, (∀ a ∈ sn.touched, a < B₁) → post₁ out sn → post₂ out sn)
    (h : RAMPhaseHaltsStepAt spec w p T Q Sp₁ ansW (fun s => ∀ a ∈ s, a < B₁) post₁ snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q Sp₂ ansW (fun s => ∀ a ∈ s, a < B₂) post₂ snap bs := by
  obtain ⟨c₀, hLoad, hRun⟩ := h; refine ⟨c₀, hLoad, ?_⟩
  have go : ∀ (fuel : ℕ) {c : RAMCfg r},
      ramRunHaltsAt spec w p T Q Sp₁ ansW (fun s => ∀ a ∈ s, a < B₁) post₁ fuel c →
      ramRunHaltsAt spec w p T Q Sp₂ ansW (fun s => ∀ a ∈ s, a < B₂) post₂ fuel c := by
    intro fuel; induction fuel with
    | zero => intro _ hf; exact False.elim hf
    | succ fuel ih =>
        intro c ⟨ht, hq, hsc, hm, hpre, hnext⟩
        refine ⟨ht, hq, hSp _ hsc hm, fun a ha => lt_of_lt_of_le (hm a ha) hB, ?_, fun st hst => ?_⟩
        · unfold MainSecurity.ramQueryPreOK at hpre ⊢
          rcases hp : p[c.pc]? with _ | ins
          · trivial
          · cases ins with
            | query _ _ _ _ =>
                simp only [hp] at hpre ⊢
                exact ⟨hpre.1, hSp _ hpre.2.1 hpre.2.2, fun a ha => lt_of_lt_of_le (hpre.2.2 a ha) hB⟩
            | _ => trivial
        · cases st with
          | fault => exact hnext .fault hst
          | halt out c' =>
              obtain ⟨ht', hq', hsc', hm', hp'⟩ := hnext (.halt out c') hst
              exact ⟨ht', hq', hSp _ hsc' hm', fun a ha => lt_of_lt_of_le (hm' a ha) hB, hPost out _ hm' hp'⟩
          | next c' => exact ih (hnext (.next c') hst)
  exact go T hRun

theorem ramPhaseHaltsStepAt_of_memOK_lt_bank {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q Sp B : ℕ} {ansW : spec.Domain → ℕ}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    (hBLt : B ≤ bankSz w)
    (hPost : ∀ out sn, (∀ a ∈ sn.touched, a < B) → post₁ out sn → post₂ out sn)
    (h : RAMPhaseHaltsStepAt spec w p T Q Sp ansW (fun s => ∀ a ∈ s, a < B) post₁ snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q (bankSz w) ansW
      (fun s => ∀ a ∈ s, a < bankSz w) post₂ snap bs :=
  ramPhaseHaltsStepAt_of_memOK_le hBLt
    (fun s _ hs => le_trans (Finset.card_le_card fun a ha => Finset.mem_range.2 (hs a ha))
      (by rw [Finset.card_range]; exact hBLt)) hPost h

end SharedGuards

/-! ## §2. Generic 2-Kind Abort-Capable 1-Stage Coroutine (`kiInner_step1_adapt`) -/

section GenericAdaptStep

private def adaptCfg {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (qTot cnt0 cnt1 nAns_in : ℕ) :
    Stage1AbortCfg r_A w slotWords :=
  ⟨j, subCodeLen, subEntryOff, subQRetOff, subNumCallers, subMkCode, R, hr₀, qTot, cnt0, cnt1,
   [], 0, postLenGuardCode nAns_in, 3, fun _ _ _ => [], 0⟩

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {ιG ιW ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
  {T : OracleSpec.{0, 0} ιT}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]

/-- Semantic 2-kind abort-capable handle loop matching `adaptCfg.mkCode` branch-for-branch. -/
private def adaptLoop {In : Type} (w : ℕ) (ans_in : G_in.Domain → ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2) (fuel c0 c1 : ℕ) :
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
                adaptLoop w ans_in R ws kindOf fuel' c0' c1' (cont (ws.game.decR gq outBits)) snap'
              else pure false

private def adaptEval {In : Type} (w : ℕ) (ans_in : G_in.Domain → ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2) (xIn : In) (qTot cnt0 cnt1 : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool :=
  evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.initP R.tInit
    (RAMSnapshot.empty R.r) (ws.cIn.encode xIn) >>=
  fun (_, snap₀) => adaptLoop w ans_in R ws kindOf qTot cnt0 cnt1 oa snap₀

private def adaptTailFin {In : Type} {r₀ : ℕ}
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool) :
    (List Bool × RAMSnapshot r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool :=
  fun (outBits, _) => pure (ws.cOut.decodeOut outBits)

private def adaptTailAfterInit {In : Type} (w : ℕ) (ans_in : G_in.Domain → ℕ)
    (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2) (qTot cnt0 cnt1 : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool) :
    (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool :=
  fun (_, snap₀) => adaptLoop w ans_in R ws kindOf qTot cnt0 cnt1 oa snap₀

private def adaptTailAfterHandle {In : Type} (w : ℕ) (ans_in : G_in.Domain → ℕ)
    (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2) (fuel' c0' c1' : ℕ) (gq : G_in.Domain)
    (mx : G_in.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool) :
    (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool :=
  fun (outBits, snap') =>
    if outBits.length ≤ ans_in gq then
      adaptLoop w ans_in R ws kindOf fuel' c0' c1' (mx (ws.game.decR gq outBits)) snap'
    else pure false

private def adaptRemStepTime (w subNumCallers n_in n_out nAns_out : ℕ)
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
    (n_in + 21 * w + 40) +
      (2 * stepF + stageGameQueryGlue w subNumCallers n_out nAns_out + 20) +
      adaptRemStepTime w subNumCallers n_in n_out nAns_out R fuel'
        (if isK1 then c0 else c0 - 1) (if isK1 then c1 - 1 else c1) ≤
      adaptRemStepTime w subNumCallers n_in n_out nAns_out R (fuel' + 1) c0 c1 := by
  dsimp only [adaptRemStepTime]
  set k0 := R.tStepK.getD 0 0 + ramKindIO w n_in
  set k1 := R.tStepK.getD 1 0 + ramKindIO w n_in
  set g := n_in + 21 * w + stageGameQueryGlue w subNumCallers n_out nAns_out + 60
  have hFG : (fuel' + 1) * g = fuel' * g + g := by rw [Nat.add_mul, Nat.one_mul]
  have hFT : (fuel' + 1) * (2 * R.tStep) = fuel' * (2 * R.tStep) + 2 * R.tStep := by
    rw [Nat.add_mul, Nat.one_mul]
  have hMul : ∀ a b, 0 < a → a * b = (a - 1) * b + b := fun a b ha => by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]; rw [Nat.add_mul, Nat.one_mul]
  have hStepMin : ∀ b', 2 * stepF + b' ≤ c0 * (2 * k0) + c1 * (2 * k1) →
      2 * stepF + min (fuel' * (2 * R.tStep)) b' ≤
        min ((fuel' + 1) * (2 * R.tStep)) (c0 * (2 * k0) + c1 * (2 * k1)) := fun b' hb' =>
    le_min (by have := Nat.min_le_left (fuel' * (2 * R.tStep)) b'; omega)
      (by have := Nat.min_le_right (fuel' * (2 * R.tStep)) b'; omega)
  cases isK1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hK hPos ⊢
  · have := hMul c0 (2 * k0) hPos
    have := hStepMin ((c0 - 1) * (2 * k0) + c1 * (2 * k1)) (by omega); omega
  · have := hMul c1 (2 * k1) hPos
    have := hStepMin (c0 * (2 * k0) + (c1 - 1) * (2 * k1)) (by omega); omega

private theorem ki_evalRAMPhase_short {r w T Q S n_out : ℕ} {p : RAMProgram r}
    {ansG : G_out.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} (hLaw : LawfulBitCodec G_out.Domain) (hw0 : 0 < w)
    (hH : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w p T Q S (ansBudgetSum (mprimAnsBudget ℓ) ansG) memOK post snap bs)
    (hC : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w (kiOnlyGameQBufOK G_out n_out) p T
      (ansBudgetSum (mprimAnsBudget ℓ) ansG) snap bs) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG n_out (fun _ => True)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none p T snap bs) := by
  obtain ⟨c₀, hLoad, hH₀⟩ := hH
  unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
  exact allGameQueriesShortWhere_bind
    ((ki_ramExec_short_and_zeroMPrim hLaw hw0 T c₀ hH₀ (hC c₀ hLoad)).1)
    fun o _ => by cases o <;> trivial

section WithOutSpec
variable {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}

private structure KiStep1AdaptSpec (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (n_in nAns_in : ℕ) (ans_in : G_in.Domain → ℕ) (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ)
    {In : Type} {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (xIn : In) (kindOf : G_in.Domain → Fin 2) (qTot cnt0 cnt1 : ℕ)
    (Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop) : Prop where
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
  hSlotOut : wordsFor w n_out ≤ slotWords
  hAnsOutLe : ∀ gq : G_out.Domain, (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out
  hFitTotOut : Fits w (n_out + nAns_out + 1)
  hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w
  hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂
  hSitesInit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesHandle : (advQuerySitesAux 0 R.handleP).length < 2 ^ w
  hSitesFin : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hStepFuelK : ∀ (gq : G_in.Domain), (BitCodec.encode gq).length ≤ n_in →
    stepFuel w R.tStep R.tStepK ws.game gq ≤ R.tStepK.getD (kindOf gq).val 0 + ramKindIO w n_in
  hQFit : Fits w qTot
  hC0Fit : Fits w cnt0
  hC1Fit : Fits w cnt1
  hInit :
    RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w R.initP R.tInit 0 (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
      (fun _ snap₀ => Inv qTot cnt0 cnt1 snap₀) (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w (kiOnlyGameQBufOK G_out n_out) R.initP R.tInit
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (RAMSnapshot.empty R.r) []
  hStep : ∀ (fuel' c0 c1 : ℕ) (snap : RAMSnapshot R.r), Inv (fuel' + 1) c0 c1 snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in →
    (if kindOf gq = 1 then 0 < c1 else 0 < c0) →
      let T_g := stepFuel w R.tStep R.tStepK ws.game gq
      let c0' := if kindOf gq = 1 then c0 else c0 - 1
      let c1' := if kindOf gq = 1 then c1 - 1 else c1
      RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w R.handleP T_g 1 (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun outBits snap' =>
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧ outBits.length ≤ ans_in gq ∧ Inv fuel' c0' c1' snap')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w (kiOnlyGameQBufOK G_out n_out) R.handleP T_g
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) snap (BitCodec.encode gq)
  hFin : ∀ (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r), Inv fuel c0 c1 snap → ∀ b : Bool,
    RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w R.finishP R.tFin 0 (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
      (fun _ _ => True) snap [b] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w (kiOnlyGameQBufOK G_out n_out) R.finishP R.tFin
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) snap [b]

private def adaptSubStepGame (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (ans_in : G_in.Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    {In : Type} (w : ℕ) (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2) {σ_ext β : Type}
    (stepGame : KiStepGameFn ℓ Pt G_out spec_out ansG_out ansOut Bool σ_ext β)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β) :
    KiStepGameFn ℓ Pt G_in spec_out ans_in ansOut Bool ((ℕ × ℕ × ℕ × RAMSnapshot R.r) × σ_ext) β :=
  fun gq mx st K_sub =>
    match st.1.1 with
    | 0 => K_halt false st.2
    | fuel' + 1 =>
        let c0 := st.1.2.1; let c1 := st.1.2.2.1; let snap := st.1.2.2.2
        if (if kindOf gq = 1 then c1 else c0) = 0 then K_halt false st.2
        else
          let c0' := if kindOf gq = 1 then c0 else c0 - 1
          let c1' := if kindOf gq = 1 then c1 - 1 else c1
          kiFold PE.simMPrim
            (fun wq c_w s K => stepGame wq (fun a => c_w a >>=
              adaptTailAfterHandle w ans_in R ws kindOf fuel' c0' c1' gq mx) s K)
            (fun (outBits, snap') st' =>
              if hSh : ShortAnsAt G_in ans_in gq (ws.game.decR gq outBits) ∧ outBits.length ≤ ans_in gq then
                K_sub ⟨ws.game.decR gq outBits, hSh.1⟩ ((fuel', c0', c1', snap'), st')
              else K_halt false st')
            (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
              (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)) st.2

private inductive AdaptPausedCtx (G_in : OracleSpec ιG) (r₀ : ℕ) (SubCtx : Type) : Type where
  | inInit (pCtx : StagePhasePausedCtx r₀)
  | inHandle (fuel' c0' c1' : ℕ) (gq_in : G_in.Domain)
      (subCont : G_in.Range gq_in → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool)
      (subBRem : ℕ) (subCtx : SubCtx) (pCtx : StagePhasePausedCtx r₀)
  | inFin (pCtx : StagePhasePausedCtx r₀)

section WithAdaptSpec
variable {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
  {n_in nAns_in : ℕ} {ans_in : G_in.Domain → ℕ}
  {In : Type} {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ}
  {j : Fin 8} {G_geom : BankGeom w slotWords}
  {sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 j.val}
  {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
  {ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool}
  {xIn : In} {kindOf : G_in.Domain → Fin 2} {qTot cnt0 cnt1 : ℕ}
  {Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}

private theorem adaptLoop_short
    (S : KiStep1AdaptSpec PE n_in nAns_in ans_in ansG_out n_out nAns_out j G_geom sub R hr₀ ws xIn
      kindOf qTot cnt0 cnt1 Inv)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool)
    (hOA : AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_in (mprimAnsBudget ℓ) ans_in n_in (fun _ => True) oa)
    (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r) (hInv : Inv fuel c0 c1 snap) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG_out n_out
      (fun _ => True) (adaptLoop w ans_in R ws kindOf fuel c0 c1 oa snap) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  induction oa generalizing fuel c0 c1 snap with
  | pure b =>
      obtain ⟨hFH, hFC⟩ := S.hFin fuel c0 c1 snap hInv b; dsimp only [adaptLoop]; rw [S.hAOutEnc b]
      exact allGameQueriesShortWhere_bind (ki_evalRAMPhase_short S.hLawOut hw0 hFH hFC) fun _ _ => trivial
  | queryBind q mx ih =>
      rcases q with u | (mpq | gq)
      · exact fun r => ih r (hOA r) fuel c0 c1 snap hInv
      · exact fun a ha => ih a (hOA a ha) fuel c0 c1 snap hInv
      · obtain ⟨_, hGQLen, hNextShort⟩ := hOA
        cases fuel with
        | zero => trivial
        | succ fuel' =>
            unfold adaptLoop; by_cases hZ : (if kindOf gq = 1 then c1 else c0) = 0
            · simp only [hZ, ↓reduceIte]; trivial
            · simp only [hZ, ↓reduceIte]
              have hPos : if kindOf gq = 1 then 0 < c1 else 0 < c0 := by split_ifs at hZ ⊢ <;> omega
              obtain ⟨hSH, hSC⟩ := S.hStep fuel' c0 c1 snap hInv gq hGQLen hPos
              rw [S.hGameEnc gq]
              refine allGameQueriesShortWhere_bind (ki_evalRAMPhase_short S.hLawOut hw0 hSH hSC) fun res hRes => ?_
              obtain ⟨hPairEnc, hOutLe, hInvNext⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hSH res hRes
              simp only [hOutLe, ↓reduceIte]
              exact ih _ (hNextShort _ (shortAnsAt_of_pair_encode_append (ansG := ans_in) hOutLe hPairEnc))
                fuel' _ _ res.2 hInvNext

private theorem kiFold_adaptLoop_eq
    (S : KiStep1AdaptSpec PE n_in nAns_in ans_in ansG_out n_out nAns_out j G_geom sub R hr₀ ws xIn
      kindOf qTot cnt0 cnt1 Inv)
    {σ_ext β : Type} (stepGame : KiStepGameFn ℓ Pt G_out spec_out ansG_out ansOut Bool σ_ext β)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G_in)) Bool)
    (hOA : AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_in (mprimAnsBudget ℓ) ans_in n_in (fun _ => True) oa)
    (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r) (hInv : Inv fuel c0 c1 snap) (st_e : σ_ext) :
    kiFold PE.simMPrim stepGame K_halt (adaptLoop w ans_in R ws kindOf fuel c0 c1 oa snap) st_e =
      kiFold PE.simMPrim (adaptSubStepGame PE ans_in ansG_out w R ws kindOf stepGame K_halt)
        (fun b st₂ =>
          kiFold PE.simMPrim (fun wq c_w s K => stepGame wq (fun a => c_w a >>= adaptTailFin ws) s K)
            (fun (outBits, _) st₃ => K_halt (ws.cOut.decodeOut outBits) st₃)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin
              st₂.1.2.2.2 (ws.cAOut.encode b)) st₂.2)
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
      · exact bind_congr fun r => ih r (hOA r) fuel c0 c1 snap hInv st_e
      · exact bind_congr fun ans => ih ans.1 (hOA ans.1 ans.2) fuel c0 c1 snap hInv st_e
      · obtain ⟨_, hGQLen, hNextShort⟩ := hOA
        cases fuel with
        | zero => rfl
        | succ fuel' =>
            have hA : adaptLoop w ans_in R ws kindOf (fuel' + 1) c0 c1 (.queryBind (.inr (.inr gq)) mx) snap =
                (if (if kindOf gq = 1 then c1 else c0) = 0 then pure false
                 else evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
                   (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq) >>=
                   adaptTailAfterHandle w ans_in R ws kindOf fuel'
                     (if kindOf gq = 1 then c0 else c0 - 1) (if kindOf gq = 1 then c1 - 1 else c1) gq mx) := rfl
            rw [hA, show queryBind (.inr (.inr gq)) mx =
                (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G_in)) (.inr (.inr gq))) :
                  OracleComp _ _) >>= mx from rfl, FlatKeyIndCore.kiFold_query_game]
            dsimp only [adaptSubStepGame]
            by_cases hZ : (if kindOf gq = 1 then c1 else c0) = 0
            · simp only [hZ, ↓reduceIte]; rfl
            · simp only [hZ, ↓reduceIte]
              have hPos : if kindOf gq = 1 then 0 < c1 else 0 < c0 := by split_ifs at hZ ⊢ <;> omega
              obtain ⟨hSH, _⟩ := S.hStep fuel' c0 c1 snap hInv gq hGQLen hPos
              rw [kiFold_bind]
              refine kiFold_congr_support PE.simMPrim _ _ _ _ (fun ⟨outBits, snap'⟩ hRes st' => ?_) st_e
              rw [S.hGameEnc gq] at hRes
              obtain ⟨hPairEnc, hOutLe, hInvNext⟩ :=
                support_restrictAnsAt_evalRAMPhase_of_halts hSH (outBits, snap') hRes
              dsimp only [adaptTailAfterHandle]
              have hSh := shortAnsAt_of_pair_encode_append (ansG := ans_in) hOutLe hPairEnc
              simp only [hOutLe, hSh, and_self, ↓reduceIte, ↓reduceDIte]
              exact ih _ (hNextShort _ hSh) fuel' _ _ snap' hInvNext st'

private def adaptPausedInv (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ) (j : Fin 8)
    (sub : KiInnerSub (G := G_in) PE ans_in n_in (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool)
    (kindOf : G_in.Domain → Fin 2) (qTot cnt0 cnt1 : ℕ)
    (Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (wq : G_out.Domain)
    (cont : G_out.Range wq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (bRem : ℕ) (ctx : AdaptPausedCtx (ℓ := ℓ) (Pt := Pt) G_in R.r sub.PausedCtx)
    (c : KiCfg r_A) : Prop :=
  let cFin := 2 * R.tFin + 20
  match ctx with
  | .inInit pCtx =>
      stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
        w slotWords sub.numCallers 0 R.tInit 0 (bankSz w) j hr₀ R.initP
        (fun _ snap₀ => Inv qTot cnt0 cnt1 snap₀)
        (1 + sub.timeBudget + adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1
          + (cFin + 20) + 10)
        (fun c' => InitBelow w initP0 j.val c' ∧ c'.data.regs (sFuel1 j) = qTot ∧
          c'.data.regs (sFuel2 j) = cnt0 ∧ c'.data.regs (sMode j) = cnt1)
        (fun o => adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ()) (ramPhaseToPair o))
        wq cont bRem pCtx c
  | .inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx =>
      fuel' < qTot ∧ c0' ≤ cnt0 ∧ c1' ≤ cnt1 ∧
      (if kindOf gq_in = 1 then c1' < cnt1 else c0' < cnt0) ∧ (BitCodec.encode gq_in).length ≤ n_in ∧
      stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
        w slotWords sub.numCallers 1 (stepFuel w R.tStep R.tStepK ws.game gq_in)
        1 (bankSz w) j hr₀ R.handleP
        (fun outBits snap' =>
          BitCodec.encode (⟨gq_in, ws.game.decR gq_in outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq_in ++ outBits ∧ outBits.length ≤ ans_in gq_in ∧ Inv fuel' c0' c1' snap')
        (3 + subBRem +
          (adaptRemStepTime w sub.numCallers n_in n_out nAns_out R fuel' c0' c1' + (cFin + 20)))
        (fun c' => sub.pausedInv gq_in subCont subBRem subCtx c' ∧
          c'.data.regs (sFuel1 j) = fuel' ∧ c'.data.regs (sFuel2 j) = c0' ∧ c'.data.regs (sMode j) = c1')
        (fun o => adaptTailAfterHandle w ans_in R ws kindOf fuel' c0' c1' gq_in subCont (ramPhaseToPair o))
        wq cont bRem pCtx c
  | .inFin pCtx =>
      stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
        w slotWords sub.numCallers 2 R.tFin 0 (bankSz w) j hr₀ R.finishP
        (fun _ _ => True) 0 (fun _ => True) (fun o => adaptTailFin ws (ramPhaseToPair o))
        wq cont bRem pCtx c

set_option maxHeartbeats 800000 in
private theorem kiInner_step1_adapt_exec
    (S : KiStep1AdaptSpec PE n_in nAns_in ans_in ansG_out n_out nAns_out j G_geom sub R hr₀ ws xIn
      kindOf qTot cnt0 cnt1 Inv) :
    (adaptCfg w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode
      R hr₀ qTot cnt0 cnt1 nAns_in).ExecProp PE ansG_out n_out initP0 sub.mkRetTargets sub.numCallers
      (adaptEval w ans_in R ws kindOf xIn qTot cnt0 cnt1 (sub.comp ()))
      (4 + stageInStepBound w (.constBits []) + (2 * R.tInit + 20) + 1 + sub.timeBudget +
        adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 +
        ((2 * R.tFin + 20) + 20) + 20)
      (AdaptPausedCtx (ℓ := ℓ) (Pt := Pt) G_in R.r sub.PausedCtx)
      (adaptPausedInv ansG_out n_out nAns_out j sub R hr₀ ws kindOf qTot cnt0 cnt1 Inv) := by
  intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
    hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres stepGame K_halt hStepGame hExit
  let C := adaptCfg w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode
    R hr₀ qTot cnt0 cnt1 nAns_in
  let cInit := 2 * R.tInit + 20
  let cFin := 2 * R.tFin + 20
  have hj8 := j.isLt
  have hBankEnd12 : stageBank w j + bankSz w ≤ 12 * bankSz w := by
    unfold stageBank; have : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hRawBrEq : basePC + C.rawBridgeOff + 58 = basePC + (C.rawBridgeOff + 58) := by omega
  obtain ⟨pSub, ⟨pSetCtrl, _, pStgIn⟩, pInitU, pPassA, pHandleE, pHandleU, pPostH, pChildH,
      pFinU, pAbEx, ⟨pR0, pR1, pR2⟩, _, pRawBr⟩ :=
    C.mkCode_progs sub.hCodeLen rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
      basePC qUpPC hDonePC (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC hProg
  have H_sub : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (sub.mkRetTargets basePC ++ (C.phaseDispPCs basePC ++ extraRets)) faultPC p := by
    simpa [List.append_assoc] using H
  have hCallerFitSub : Fits w (sub.numCallers + (C.phaseDispPCs basePC ++ extraRets).length) := by
    rw [List.length_append, C.phaseDispPCs_length]; unfold Fits at hCallerFit ⊢; omega
  have hFitPhC : ∀ phIdx, phIdx < 3 → Fits w (sub.numCallers + phIdx) := fun _ _ => by
    unfold Fits at hCallerFit ⊢; omega
  have hAbort := abortExit_couples (ansOut := ansOut) (clsP := clsP) j G_geom pAbEx Rel_final
    parentReserve parentInv hParentPres K_halt hExit
  have hStepGameAd := ki_stepGame_pc_cast hRawBrEq.symm hStepGame
  let mkParentReserve_sub : ((ℕ × ℕ × ℕ × RAMSnapshot R.r) × σ_ext) → ℕ :=
    fun ((fuel, c0, c1, _), st_e) =>
      adaptRemStepTime w sub.numCallers n_in n_out nAns_out R fuel c0 c1 + (cFin + 20) + parentReserve st_e
  let mkParentInv_sub : ((ℕ × ℕ × ℕ × RAMSnapshot R.r) × σ_ext) → KiCfg r_A → Prop :=
    fun ((fuel, c0, c1, snap), st_e) c =>
      parentInv st_e c ∧ fuel ≤ qTot ∧ c0 ≤ cnt0 ∧ c1 ≤ cnt1 ∧ RAMDataFits w snap.data ∧
      Inv fuel c0 c1 snap ∧ c.data.regs (sFuel1 j) = fuel ∧ c.data.regs (sFuel2 j) = c0 ∧
      c.data.regs (sMode j) = c1 ∧ c.data.regs (sBank j) = stageBank w j ∧
      (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx) ∧
      (∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
  have hSubParentPres : KiParentPres w slotWords j.val mkParentInv_sub := by
    rintro ⟨⟨fuel, c0, c1, snap⟩, st_e⟩ c₁ c₂
      ⟨hP1, hFLe, hC0Le, hC1Le, hFit, hInv, hQF, hC0, hC1, hBk, hRg, hBm⟩ hR hM
    exact ⟨hParentPres hP1 (fun rg hS => hR rg (kiSavedAbove_mono (Nat.le_succ _) hS))
        (fun addr hMA => hM addr (isSavedMemAbove_mono (Nat.le_succ _) hMA)),
      hFLe, hC0Le, hC1Le, hFit, hInv, (hR _ (kiSavedAbove_sFuel1 j)).trans hQF,
      (hR _ (kiSavedAbove_sFuel2 j)).trans hC0, (hR _ (kiSavedAbove_sMode j)).trans hC1,
      (hR _ (kiSavedAbove_sBank j)).trans hBk,
      fun idx => (hR _ (kiSavedAbove_embStage_self j hr₀ idx)).trans (hRg idx),
      fun u hu => (hM _ (kiSavedMemAbove_stageBank_self j hu)).trans (hBm u hu)⟩
  have hInitLocalPres := @stage1InitLocalPres r_A w slotWords qTot cnt0 cnt1 j initP0 S.hInitP0Pres
  have hMG0 : C.midGuardOff = C.rawBridgeOff := rfl
  rw [hMG0] at pR0 pR1 pR2
  have runPh := fun {phIdx T₀ Q₀ unitPC routerPC exitPC : ℕ}
      (p₀ : RAMProgram R.r) {post₀ : List Bool → RAMSnapshot R.r → Prop}
      (hPhLt : phIdx < (C.phaseDispPCs basePC).length)
      (hPhDisp : (C.phaseDispPCs basePC)[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
      (hSites : (advQuerySitesAux 0 p₀).length < 2 ^ w)
      (pU : ProgAt p unitPC (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
        unitPC routerPC exitPC faultPC p₀))
      (pR : ProgAt p routerPC (stagePhaseRouterCode j phIdx (sub.numCallers + phIdx)
        (PE.midPrimHubPC (dPC + queryDispatchLen mode)) (basePC + C.rawBridgeOff))) =>
    kiStagePhase_exec (T₀ := T₀) (maxTime := maxTime) (Q₀ := Q₀) (Sp₀ := bankSz w) (clsP := clsP)
      S.hLawOut PE.simMPrim j hr₀ p₀ G_geom (phIdx := phIdx) hPhLt
      (by rw [C.phaseDispPCs_length]; omega) hPhDisp (hFitPhC phIdx (by rw [C.phaseDispPCs_length] at hPhLt; omega))
      hSites S.hSlotOut S.hAnsOutLe S.hFitTotOut S.hBufOut pU pR pRawBr Rel_final
      parentReserve parentInv hParentPres (post₀ := post₀)
  have resPh := fun {phIdx T₀ Q₀ unitPC routerPC exitPC : ℕ}
      (p₀ : RAMProgram R.r) {post₀ : List Bool → RAMSnapshot R.r → Prop}
      (hPhLt : phIdx < (C.phaseDispPCs basePC).length)
      (hPhDisp : (C.phaseDispPCs basePC)[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
      (hSites : (advQuerySitesAux 0 p₀).length < 2 ^ w)
      (pU : ProgAt p unitPC (relocCallUnit2 (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
        unitPC routerPC exitPC faultPC p₀))
      (pR : ProgAt p routerPC (stagePhaseRouterCode j phIdx (sub.numCallers + phIdx)
        (PE.midPrimHubPC (dPC + queryDispatchLen mode)) (basePC + C.rawBridgeOff))) =>
    kiStagePhase_resume (T₀ := T₀) (maxTime := maxTime) (Q₀ := Q₀) (Sp₀ := bankSz w) (clsP := clsP)
      S.hLawOut PE.simMPrim j hr₀ p₀ G_geom (phIdx := phIdx) hPhLt
      (by rw [C.phaseDispPCs_length]; omega) hPhDisp (hFitPhC phIdx (by rw [C.phaseDispPCs_length] at hPhLt; omega))
      hSites S.hSlotOut S.hAnsOutLe S.hFitTotOut S.hBufOut pU pR pRawBr Rel_final
      parentReserve parentInv hParentPres (post₀ := post₀)
  have hSG_init := fun wq cont st' caps' bRem pCtx c_up K_after (_ : True) hLen hGU hPU hPauU =>
    hStepGameAd wq cont st' caps' bRem (.inInit pCtx) c_up K_after trivial hLen hGU hPU hPauU
  have hSG_fin := fun wq cont st' caps' bRem pCtx c_up K_after (_ : True) hLen hGU hPU hPauU =>
    hStepGameAd wq cont st' caps' bRem (.inFin pCtx) c_up K_after trivial hLen hGU hPU hPauU
  have hFinExit : KiStageExitH ansOut clsP w maxTime hDonePC p j hr₀ (fun _ _ => True)
      Rel_final parentReserve parentInv (fun _ => True) 0
      (fun (outBits, _) st' => K_halt (ws.cOut.decodeOut outBits) st') := by
    intro out₀ _ st' caps' c_ex _ _ hGEx hPEx _ hCapsEx _ hpcEx ⟨hALEx, _⟩ _ hAPHiEx hUnpEx _ _ hTimeEx
    obtain ⟨hF, hIco, hDec⟩ := stage1FinExit_core j G_geom out₀ c_ex hALEx hAPHiEx hUnpEx
    exact hExit (ws.cOut.decodeOut out₀) st' caps' c_ex hGEx hPEx hCapsEx hpcEx hF hIco
      (by rw [hDec, S.hOutDec]) (by omega)
  have hPostHandleExit : ∀ (fuel' c0' c1' : ℕ) (gq_in : G_in.Domain)
      (_ : fuel' ≤ qTot) (_ : c0' ≤ cnt0) (_ : c1' ≤ cnt1) (outBits : List Bool)
      (snap' : RAMSnapshot R.r) (st' : σ_ext) (caps' : Fin 4 → ℕ) (c_ex : KiCfg r_A),
      RAMDataFits w snap'.data →
      (BitCodec.encode (⟨gq_in, ws.game.decR gq_in outBits⟩ : Σ q', G_in.Range q') =
          BitCodec.encode gq_in ++ outBits ∧ outBits.length ≤ ans_in gq_in ∧ Inv fuel' c0' c1' snap') →
      GlobalStateInv w c_ex → parentInv st' c_ex →
      (c_ex.data.regs (sFuel1 j) = fuel' ∧ c_ex.data.regs (sFuel2 j) = c0' ∧ c_ex.data.regs (sMode j) = c1') →
      (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
      c_ex.data.regs (sBank j) = stageBank w j → c_ex.pc = basePC + C.postHandleOff →
      c_ex.data.regs regALen = outBits.length → stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ idx : Fin R.r, c_ex.data.regs (fR (embStage j hr₀ idx)) = snap'.data.regs idx) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
      c_ex.time + 3 + parentReserve st' ≤ maxTime →
      ∃ c_pg : KiCfg r_A,
        ramExec (spec := spec_out) w p maxTime c_ex = ramExec (spec := spec_out) w p maxTime c_pg ∧
        GlobalStateInv w c_pg ∧ (∀ cls : Fin 4, c_pg.data.regs (capReg cls) = caps' cls) ∧
        c_pg.pc = basePC + sub.qRetOff ∧ c_pg.time ≤ c_ex.time + 3 ∧
        (∀ rg, rg ≠ regTmp1 → c_pg.data.regs rg = c_ex.data.regs rg) ∧ c_pg.data.mem = c_ex.data.mem ∧
        mkParentInv_sub ((fuel', c0', c1', snap'), st') c_pg ∧ c_pg.data.regs regALen = outBits.length ∧
        unpackWords w c_pg.data.mem (c_pg.data.regs regAPtr) outBits.length = outBits ∧
        (4 + j.val) * bankSz w ≤ c_pg.data.regs regAPtr ∧
        c_pg.data.regs regAPtr + wordsFor w outBits.length ≤ 12 * bankSz w := by
    intro fuel' c0' c1' gq_in hFLe hC0Le hC1Le outBits snap' st' caps' c_ex hFits' ⟨_, hOutLe, hInv'⟩
      hGEx hPEx ⟨hQFEx, hC0Ex, hC1Ex⟩ hCapsEx hBankEx hpcEx hALEx hAPLoEx hAPHiEx hUnpEx
      hRegsEx hMemEx hTimeEx
    obtain ⟨c_pg, hsPG, hGPG, hpcPG, hMemPG, _, htPG, hFrPG⟩ :=
      postLenGuardCode_exec (spec := spec_out) (maxTime := maxTime) pPostH c_ex hpcEx hGEx
        S.hFitNAnsIn (by omega)
    have hOutLeN : outBits.length ≤ nAns_in := le_trans hOutLe (S.hAnsInLe gq_in)
    rw [hALEx] at hpcPG; simp only [hOutLeN, ↓reduceIte] at hpcPG
    have hPPG := hParentPres hPEx
      (fun rg hS => hFrPG rg (ki_savedAbove_ne_sys hS (by decide) (by decide))) (fun _ _ => by rw [hMemPG])
    exact ⟨c_pg, hsPG, hGPG, fun cls => (hFrPG _ (by ki_ne)).trans (hCapsEx cls),
      hpcPG, htPG, hFrPG, hMemPG,
      ⟨hPPG, hFLe, hC0Le, hC1Le, hFits', hInv', (hFrPG _ (by ki_ne)).trans hQFEx,
        (hFrPG _ (by ki_ne)).trans hC0Ex, (hFrPG _ (by ki_ne)).trans hC1Ex,
        (hFrPG _ (by ki_ne)).trans hBankEx, fun idx => (hFrPG _ (by ki_ne)).trans (hRegsEx idx),
        fun u hu => by rw [hMemPG]; exact hMemEx u hu⟩,
      (hFrPG _ (by ki_ne)).trans hALEx, by rw [hMemPG, hFrPG _ (by ki_ne)]; exact hUnpEx,
      by rw [hFrPG _ (by ki_ne)]; exact hAPLoEx,
      by rw [hFrPG _ (by ki_ne)]; exact le_trans hAPHiEx hBankEnd12⟩
  have hSubStepH : KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
      w slotWords maxTime (basePC + C.handleEntryOff) (basePC + sub.qRetOff)
      ans_in n_in (fun _ => True) j.val p Rel_final mkParentReserve_sub mkParentInv_sub
      sub.pausedInv (adaptSubStepGame PE ans_in ansG_out w R ws kindOf stepGame K_halt) := by
    intro gq subCont ⟨⟨fuel, c0, c1, snap⟩, st_e⟩ caps subBRem subCtx c_up K_sub
      _ hGQLen hGUp ⟨hPUp, hFLeUp, hC0LeUp, hC1LeUp, hFitsSnap, hInvSnap, hQFUp, hC0Up, hC1Up,
        hBankUp, hRegsUp, hMemUp⟩ hSubPausedUp hCapsUp hpcUp hOPUp hOLUp hUnpUp hTimeUp hSubCont
    dsimp only [adaptSubStepGame, mkParentReserve_sub] at hTimeUp ⊢
    cases fuel with
    | zero =>
        exact stage1_handleEntry_fuel0_couples j G_geom pHandleE pAbEx Rel_final parentReserve
          parentInv hParentPres K_halt hExit st_e caps c_up hGUp hPUp hCapsUp hpcUp hQFUp (by omega)
    | succ fuel' =>
        let isK1 : Bool := decide (kindOf gq = 1)
        let c0' := if kindOf gq = 1 then c0 else c0 - 1
        let c1' := if kindOf gq = 1 then c1 - 1 else c1
        have hTimeHE : c_up.time + (BitCodec.encode gq).length + 21 * w + 30 ≤ maxTime := by
          have : (fuel' + 1) * (n_in + 21 * w + stageGameQueryGlue w sub.numCallers n_out nAns_out + 60) =
              fuel' * (n_in + 21 * w + stageGameQueryGlue w sub.numCallers n_out nAns_out + 60) +
              (n_in + 21 * w + stageGameQueryGlue w sub.numCallers n_out nAns_out + 60) := by ring
          dsimp only [adaptRemStepTime] at hTimeUp; omega
        have hHE := stage1HandleEntry_succ_exec (spec := spec_out) (maxTime := maxTime) j G_geom
          pHandleE isK1 (BitCodec.encode gq) c_up hpcUp hGUp hQFUp hC0Up hC1Up
          (by have := S.hQFit; unfold Fits at this ⊢; omega)
          (by have := S.hC0Fit; unfold Fits at this ⊢; omega)
          (by have := S.hC1Fit; unfold Fits at this ⊢; omega) hOPUp hOLUp hUnpUp
          (S.hMask c_up.data.mem (upGQSlot w slotWords j.val) _ gq hUnpUp)
          (by have := S.hFitIn; unfold Fits at this ⊢; omega)
          (le_trans (wordsFor_mono w hGQLen) S.hSlotIn) hTimeHE
        by_cases hZ : (if kindOf gq = 1 then c1 else c0) = 0
        · have hOkF : (if isK1 = true then decide (0 < c1) else decide (0 < c0)) = false := by
            by_cases hk : kindOf gq = 1 <;> simp [isK1, hk] at hZ ⊢ <;> omega
          simp only [hOkF, Bool.false_eq_true, ↓reduceIte] at hHE; simp only [hZ, ↓reduceIte]
          obtain ⟨c_ab, hsAb, hGAb, hpcAb, hMemAb, htAb, hAboveAb, hCapsAb⟩ := hHE
          dsimp only [KiSimOut]; rw [hsAb]
          exact hAbort st_e caps c_ab hGAb (hParentPres hPUp hAboveAb fun _ _ => by rw [hMemAb])
            (fun cls => (hCapsAb cls).trans (hCapsUp cls)) hpcAb (by omega)
        · have hPosK : if kindOf gq = 1 then 0 < c1 else 0 < c0 := by split_ifs at hZ ⊢ <;> omega
          have hOkT : (if isK1 = true then decide (0 < c1) else decide (0 < c0)) = true := by
            by_cases hk : kindOf gq = 1 <;> simp [isK1, hk] at hPosK ⊢ <;> omega
          simp only [hOkT, ↓reduceIte] at hHE; simp only [hZ, ↓reduceIte]
          obtain ⟨c_hl, hsHL, hGHl, hpcHl, hF1Hl, hC0Hl, hC1Hl, htHl, hMemBankHl, hMemOutHl,
            hAboveHl, hBelowHl, hCapsHl, hFRHl⟩ := hHE
          have hStepBnd := adaptRemStepTime_step_le w sub.numCallers n_in n_out nAns_out R
            fuel' c0 c1 (stepFuel w R.tStep R.tStepK ws.game gq) isK1
            (stepFuel_le_tStep w R.tStep R.tStepK ws.game gq)
            (by have hVal : (if isK1 = true then 1 else 0) = (kindOf gq).val := by
                  rcases hk : kindOf gq with ⟨_ | _ | m, hm⟩ <;> simp [isK1, hk] at hm ⊢
                rw [hVal]; exact S.hStepFuelK gq hGQLen)
            (by by_cases hk : kindOf gq = 1 <;> simp [isK1, hk] at hPosK ⊢ <;> omega)
          have hEqC0 : (if isK1 = true then c0 else c0 - 1) = c0' := by
            by_cases hk : kindOf gq = 1 <;> simp [isK1, c0', hk]
          have hEqC1 : (if isK1 = true then c1 - 1 else c1) = c1' := by
            by_cases hk : kindOf gq = 1 <;> simp [isK1, c1', hk]
          rw [hEqC0] at hStepBnd hC0Hl; rw [hEqC1] at hStepBnd hC1Hl
          obtain ⟨hSH, hSC⟩ := S.hStep fuel' c0 c1 snap hInvSnap gq hGQLen hPosK
          dsimp only [KiSimOut]; rw [hsHL, S.hGameEnc gq]
          exact runPh (phIdx := 1) (Q₀ := 1) R.handleP
            (by rw [C.phaseDispPCs_length]; omega) rfl S.hSitesHandle pHandleU pR1
            (fun c => (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_up.data.regs rg) ∧
              (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_up.data.mem addr) ∧
              c.data.regs (sFuel1 j) = fuel' ∧ c.data.regs (sFuel2 j) = c0' ∧ c.data.regs (sMode j) = c1')
            (fun ⟨h1, h2, h3, h4, h5⟩ hR hM hF1 hF2 hMd _ =>
              ⟨fun rg hB => (hR rg hB).trans (h1 rg hB),
               fun addr hMB => (hM addr hMB).trans (h2 addr hMB), hF1.trans h3, hF2.trans h4, hMd.trans h5⟩)
            (adaptTailAfterHandle w ans_in R ws kindOf fuel' c0' c1' gq subCont)
            (3 + subBRem + (adaptRemStepTime w sub.numCallers n_in n_out nAns_out R fuel' c0' c1' + (cFin + 20)))
            stepGame _
            (fun wq cont st' caps' bRem pCtx c_up' K_after _ hLen hGU hPU hPauU =>
              hStepGameAd wq cont st' caps' bRem (.inHandle fuel' c0' c1' gq subCont subBRem subCtx pCtx)
                c_up' K_after trivial hLen hGU hPU
                ⟨by omega, by dsimp [c0']; split_ifs <;> omega, by dsimp [c1']; split_ifs <;> omega,
                 by by_cases hk : kindOf gq = 1 <;> simp [c0', c1', hk] at hPosK ⊢ <;> omega,
                 hGQLen, stagePhasePaused_mono_localInv (fun c' ⟨hSB, hSMB, hQF, hC0', hC1'⟩ =>
                   ⟨sub.pausedInv_ext hSubPausedUp hSB hSMB, hQF, hC0', hC1'⟩) hPauU⟩)
            (fun outBits snap' st' caps' c_ex hFits' hPost' hGEx hPEx ⟨hSBEx, hSMBEx, hQFEx, hC0Ex, hC1Ex⟩
                hCapsEx hBankEx hpcEx ⟨hALEx, _⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx => by
              obtain ⟨c_pg, hsPG, hGPG, hCapsPG, hpcPG, htPG, hFrPG, hMemPG, hPSub,
                  hALPG, hUnpPG, hLoPG, hHiPG⟩ :=
                hPostHandleExit fuel' c0' c1' gq (by omega)
                  (by dsimp [c0']; split_ifs <;> omega) (by dsimp [c1']; split_ifs <;> omega)
                  outBits snap' st' caps' c_ex hFits' hPost' hGEx hPEx ⟨hQFEx, hC0Ex, hC1Ex⟩
                  hCapsEx hBankEx hpcEx hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx (by omega)
              have hSh := shortAnsAt_of_pair_encode_append (ansG := ans_in) hPost'.2.1 hPost'.1
              dsimp only [KiSimOut]; rw [hsPG]; simp only [hPost'.2.1, hSh, and_self, ↓reduceDIte]
              exact hSubCont ⟨ws.game.decR gq outBits, hSh⟩ outBits ((fuel', c0', c1', snap'), st')
                caps' c_pg hPost'.1 hPost'.2.1 hGPG hPSub hCapsPG hpcPG hALPG hUnpPG hLoPG (Or.inl hHiPG)
                (fun rg hB => (hFrPG rg (isSavedBelow_ne_sys hB (by decide))).trans (hSBEx rg hB))
                (fun addr hMB => by rw [hMemPG]; exact hSMBEx addr hMB) (by dsimp [mkParentReserve_sub]; omega))
            hFitsSnap hSH hSC hGHl
            (hParentPres hPUp hAboveHl fun addr hMA => hMemOutHl addr (isSavedMemAbove_succ_not_stageBank j hMA))
            ⟨hBelowHl, fun addr hMB => hMemOutHl addr (isSavedMemBelow_not_stageBank j le_rfl hMB), hF1Hl, hC0Hl, hC1Hl⟩
            (fun cls => (hCapsHl cls).trans (hCapsUp cls))
            ((hFRHl _ (by ki_ne) (by ki_ne) (by ki_ne)).trans hBankUp)
            (by dsimp only [C, Stage1AbortCfg.handleUnitOff]; omega)
            (fun idx => by have := idx.isLt; exact (hFRHl (embStage j hr₀ idx) (by ki_ne) (by ki_ne) (by ki_ne)).trans (hRegsUp idx))
            (memStart_writeWords_stageBank j _ hMemBankHl hMemUp) (by simp only [Nat.one_mul]; omega)
  have hSubExitH : KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime (basePC + C.childHaltOff)
      j.val p Rel_final mkParentReserve_sub mkParentInv_sub
      (fun b st => kiFold PE.simMPrim
        (fun wq c_w s K => stepGame wq (fun a => c_w a >>= adaptTailFin ws) s K)
        (fun (outBits, _) st₃ => K_halt (ws.cOut.decodeOut outBits) st₃)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin
          st.1.2.2.2 (ws.cAOut.encode b)) st.2) := by
    intro b ⟨⟨fuel, c0, c1, snap₁⟩, st_e⟩ caps c_done
      hGDone ⟨hPDone, _, _, _, hFits₁, hInv₁, _, _, _, hBank₁, hRegs₁, hMem₁⟩
      hCapsDone hpcDone _ hIcoDone hDecDone hTimeDone
    dsimp only [mkParentReserve_sub] at hTimeDone ⊢
    obtain ⟨c_fu, hsEL, hGFu, hpcFu, hMemInFu, hMemOutFu, htFu, hFrFu⟩ :=
      extractLoadBool_exec (spec := spec_out) (maxTime := maxTime) j G_geom pChildH snap₁ b
        c_done hpcDone hGDone hIcoDone hDecDone hMem₁ (by omega)
    obtain ⟨hFH, hFC⟩ := S.hFin fuel c0 c1 snap₁ hInv₁ b
    dsimp only [KiSimOut]; rw [hsEL, S.hAOutEnc b]
    exact runPh (phIdx := 2) (Q₀ := 0) R.finishP
      (by rw [C.phaseDispPCs_length]; omega) rfl S.hSitesFin pFinU pR2
      (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) (adaptTailFin ws) 0 stepGame
      (fun (outBits, _) st' => K_halt (ws.cOut.decodeOut outBits) st') hSG_fin
      hFinExit hFits₁ hFH hFC hGFu
      (hParentPres hPDone (fun rg hS => hFrFu rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
          (ki_savedAbove_ne_sys hS (by decide) (by decide)) (ki_savedAbove_ne_sBit hS))
        (fun addr hM => hMemOutFu addr (isSavedMemAbove_succ_not_stageBank j hM)))
      trivial (fun cls => (hFrFu _ (by ki_ne) (by ki_ne) (by ki_ne)).trans (hCapsDone cls))
      ((hFrFu _ (by ki_ne) (by ki_ne) (by ki_ne)).trans hBank₁)
      (by dsimp only [C, Stage1AbortCfg.finUnitOff]; omega)
      (fun idx => by have := idx.isLt; exact (hFrFu (fR (embStage j hr₀ idx)) (by ki_ne) (by ki_ne) (by ki_ne)).trans (hRegs₁ idx))
      hMemInFu (by dsimp [cFin]; omega)
  have hAfterInit : KiStageExitH ansOut clsP w maxTime (basePC + C.passAOff) p j hr₀
      (fun _ snap₀ => Inv qTot cnt0 cnt1 snap₀) Rel_final parentReserve parentInv
      (fun c' => InitBelow w initP0 j.val c' ∧ c'.data.regs (sFuel1 j) = qTot ∧
        c'.data.regs (sFuel2 j) = cnt0 ∧ c'.data.regs (sMode j) = cnt1)
      (1 + sub.timeBudget + adaptRemStepTime w sub.numCallers n_in n_out nAns_out R
        qTot cnt0 cnt1 + (cFin + 20) + 10)
      (fun res st' => kiFold PE.simMPrim stepGame K_halt
        (adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ()) res) st') := by
    intro aBits snap₀ st₁ caps c_pa hFits₀ hInv₀ hGPa hPPa ⟨hInitPa, hQFPa, hC0Pa, hC1Pa⟩
      hCapsPa hBankPa hpcPa _ _ _ _ hRegsPa hMemPa hTimePa
    have hsJmp := dnq_jump (w := w) (maxTime := maxTime) c_pa
      (by rw [hpcPa]; exact pPassA 0 (by simp)) (by omega)
    dsimp only [adaptTailAfterInit, KiSimOut]
    rw [hsJmp.ramExec_eq,
      kiFold_adaptLoop_eq S stepGame K_halt (sub.comp ()) (sub.hShort ()) qTot cnt0 cnt1 snap₀ hInv₀ st₁]
    exact sub.execStart hMode H_sub hCallerFitSub pSub Rel_final mkParentReserve_sub
      mkParentInv_sub hSubParentPres (adaptSubStepGame PE ans_in ansG_out w R ws kindOf stepGame K_halt) _
      hSubStepH hSubExitH () ((qTot, cnt0, cnt1, snap₀), st₁) caps _
      (ki_mkGInv_data hGPa rfl hGPa.hTouched) hInitPa
      ⟨hParentPres hPPa (fun _ _ => rfl) (fun _ _ => rfl), le_rfl, le_rfl, le_rfl,
        hFits₀, hInv₀, hQFPa, hC0Pa, hC1Pa, hBankPa, hRegsPa, hMemPa⟩
      hCapsPa rfl (by rw [S.hSubAInLen]; simp [unpackWords, BitCodec.encode])
      (by dsimp [mkParentReserve_sub]; omega)
  refine ⟨fun _ st₀ caps c_in hGIn hInitBelow hPIn hCapsIn hpcIn _ hTimeIn => ?_,
          fun wq cont bRem ctx ans ansBits st₀ caps cRet hPairEnc hAnsBitsLe hGRet hPRet hPaused
            hCapsRet hpcRet hALRet hUnpRet _ hAnsLoc hTimeRet => ?_⟩
  · obtain ⟨c4, hs4, hG4, hpc4, hMem4, _, ht4, hQF4, hC04, hC14, hBk4, hFr4⟩ :=
      setCtrl4_exec (spec := spec_out) (maxTime := maxTime) j pSetCtrl c_in hpcIn hGIn
        S.hQFit S.hC0Fit S.hC1Fit (stage1_bankFit j G_geom) (by omega)
    obtain ⟨c_si, hsSI, hGSi, hpcSi, htSi, hAbSi, hMemAbSi, hLocSi, hCapsSi, hBkSi, hFRSi, hBankMemSi⟩ :=
      stage1EntryStageIn_exec (spec := spec_out) (maxTime := maxTime) j G_geom S.hInitP0Pres
        (by simpa [C, adaptCfg] using pStgIn) c_in c4 hpc4 hG4 hInitBelow hMem4 hQF4 hC04 hC14 hBk4
        (fun rg hS => hFr4 rg (ki_savedAbove_ne_sFuel1 hS) (ki_savedAbove_ne_sFuel2 hS)
          (ki_savedAbove_ne_sMode hS) (ki_savedAbove_ne_sBank hS))
        (fun rg hB => hFr4 rg (ki_savedBelow_ne_sFuel1 hB) (ki_savedBelow_ne_sFuel2 hB)
          (ki_savedBelow_ne_sMode hB) (ki_savedBelow_ne_sBank hB))
        (fun cls => hFr4 _ (by ki_ne) (by ki_ne) (by ki_ne) (by ki_ne)) (by omega)
    obtain ⟨hIH, hIC⟩ := S.hInit
    have hEvalEq : adaptEval w ans_in R ws kindOf xIn qTot cnt0 cnt1 (sub.comp ()) =
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) [] >>=
          adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ())) := by
      unfold adaptEval adaptTailAfterInit; rw [S.hInEnc]
    dsimp only [KiSimOut]; rw [hs4, hsSI, hEvalEq, kiFold_bind]
    exact runPh (phIdx := 0) (Q₀ := 0) R.initP
      (by rw [C.phaseDispPCs_length]; omega) rfl S.hSitesInit pInitU pR0
      _ hInitLocalPres (adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ()))
      (1 + sub.timeBudget + adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 + (cFin + 20) + 10)
      stepGame _ hSG_init hAfterInit (ramDataFits_empty w R.r) hIH hIC hGSi
      (hParentPres hPIn hAbSi hMemAbSi) hLocSi (fun cls => (hCapsSi cls).trans (hCapsIn cls)) hBkSi
      (by dsimp only [C, Stage1AbortCfg.initUnitOff, adaptCfg] at hpcSi ⊢; omega)
      (fun idx => by
        have := idx.isLt
        exact (hFRSi (embStage j hr₀ idx)).trans
          ((hFr4 (fR (embStage j hr₀ idx)) (by ki_ne) (by ki_ne) (by ki_ne) (by ki_ne)).trans
            (hInitBelow.2.2 (embStage j hr₀ idx) (by dsimp [embStage]; omega)
              (by dsimp only [embStage, adaptCfg]; omega))))
      hBankMemSi (by dsimp only [cFin] at ht4 htSi ⊢; omega)
  · cases ctx with
    | inInit pCtx =>
        exact resPh (phIdx := 0) (Q₀ := 0) R.initP
          (by rw [C.phaseDispPCs_length]; omega) rfl S.hSitesInit pInitU pR0
          _ hInitLocalPres (adaptTailAfterInit w ans_in R ws kindOf qTot cnt0 cnt1 (sub.comp ()))
          (1 + sub.timeBudget + adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 + (cFin + 20) + 10)
          stepGame K_halt hSG_init hAfterInit hPairEnc hAnsBitsLe hGRet hPRet hPaused hCapsRet
          (by omega) hALRet hUnpRet hAnsLoc hTimeRet
    | inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx =>
        obtain ⟨hFLt, hC0Le, hC1Le, hKLt, hLenIn, hP'⟩ := hPaused
        exact resPh (phIdx := 1) (Q₀ := 1) R.handleP
          (by rw [C.phaseDispPCs_length]; omega) rfl S.hSitesHandle pHandleU pR1
          (fun c' => sub.pausedInv gq_in subCont subBRem subCtx c' ∧
            c'.data.regs (sFuel1 j) = fuel' ∧ c'.data.regs (sFuel2 j) = c0' ∧ c'.data.regs (sMode j) = c1')
          (fun ⟨hSP, hQF, hC0, hC1⟩ hR hM hF1 hF2 hMd _ =>
            ⟨sub.pausedInv_ext hSP hR hM, hF1.trans hQF, hF2.trans hC0, hMd.trans hC1⟩)
          (adaptTailAfterHandle w ans_in R ws kindOf fuel' c0' c1' gq_in subCont)
          (3 + subBRem + (adaptRemStepTime w sub.numCallers n_in n_out nAns_out R fuel' c0' c1' + (cFin + 20)))
          stepGame K_halt
          (fun wq' cont' st' caps' bRem' pCtx' c_up K_after _ hLen hGU hPU hPauU =>
            hStepGameAd wq' cont' st' caps' bRem' (.inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx')
              c_up K_after trivial hLen hGU hPU ⟨hFLt, hC0Le, hC1Le, hKLt, hLenIn, hPauU⟩)
          (fun outBits snap' st' caps' c_ex hFits' hPost' hGEx hPEx ⟨hSubPauEx, hQFEx, hC0Ex, hC1Ex⟩
              hCapsEx hBankEx hpcEx ⟨hALEx, _⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx => by
            obtain ⟨c_pg, hsPG, hGPG, hCapsPG, hpcPG, htPG, hFrPG, hMemPG, hPSub,
                hALPG, hUnpPG, hLoPG, hHiPG⟩ :=
              hPostHandleExit fuel' c0' c1' gq_in (by omega) hC0Le hC1Le outBits snap' st' caps'
                c_ex hFits' hPost' hGEx hPEx ⟨hQFEx, hC0Ex, hC1Ex⟩ hCapsEx hBankEx hpcEx hALEx
                hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx (by omega)
            have hSh := shortAnsAt_of_pair_encode_append (ansG := ans_in) hPost'.2.1 hPost'.1
            dsimp only [adaptTailAfterHandle, KiSimOut]; rw [hsPG]; simp only [hPost'.2.1, ↓reduceIte]
            rw [kiFold_adaptLoop_eq S stepGame K_halt (subCont (ws.game.decR gq_in outBits))
              (sub.pausedContShort hSubPauEx _ hSh) fuel' c0' c1' snap' hPost'.2.2 st']
            exact sub.execResume hMode H_sub hCallerFitSub pSub Rel_final
              mkParentReserve_sub mkParentInv_sub hSubParentPres
              (adaptSubStepGame PE ans_in ansG_out w R ws kindOf stepGame K_halt) _
              hSubStepH hSubExitH gq_in subCont subBRem subCtx ⟨ws.game.decR gq_in outBits, hSh⟩
              outBits ((fuel', c0', c1', snap'), st') caps' c_pg hPost'.1 hPost'.2.1 hGPG hPSub
              (sub.pausedInv_ext hSubPauEx (fun rg hB => hFrPG rg (isSavedBelow_ne_sys hB (by decide)))
                (fun _ _ => by rw [hMemPG]))
              hCapsPG hpcPG hALPG hUnpPG hLoPG (Or.inl hHiPG) (by dsimp [mkParentReserve_sub]; omega))
          hPairEnc hAnsBitsLe hGRet hPRet hP' hCapsRet (by omega) hALRet hUnpRet hAnsLoc hTimeRet
    | inFin pCtx =>
        exact resPh (phIdx := 2) (Q₀ := 0) R.finishP
          (by rw [C.phaseDispPCs_length]; omega) rfl S.hSitesFin pFinU pR2
          (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) (adaptTailFin ws) 0 stepGame K_halt hSG_fin
          (fun out₀ snap' st' caps' c_ex hF hP hG hPE hL hC hB hpc hAL hLo hHi hU hRg hMm hT => by
            dsimp only [adaptTailFin]; rw [kiFold_pure]
            exact hFinExit out₀ snap' st' caps' c_ex hF hP hG hPE hL hC hB hpc hAL hLo hHi hU hRg hMm hT)
          hPairEnc hAnsBitsLe hGRet hPRet hPaused hCapsRet (by omega) hALRet hUnpRet hAnsLoc hTimeRet

set_option maxHeartbeats 400000 in
private def kiInner_step1_adapt
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (S : KiStep1AdaptSpec PE n_in nAns_in ans_in ansG_out n_out nAns_out j G_geom sub R hr₀ ws xIn
      kindOf qTot cnt0 cnt1 Inv) :
    KiInnerSub (G := G_out) PE ansG_out n_out (fun _ => True) Unit r_A w slotWords initP0 (j.val + 1) :=
  have hPow195 : 2 ^ w < immCapC := by
    unfold immCapC; exact Nat.pow_lt_pow_right (by decide) (by have := G_geom.hw_hi; omega)
  (adaptCfg w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode
    R hr₀ qTot cnt0 cnt1 nAns_in).mkKiInnerSub ansG_out n_out G_geom sub
    ⟨rfl, rfl, rfl, rfl, rfl⟩ hSubCallers
    (lt_trans S.hQFit hPow195) (lt_trans S.hC0Fit hPow195) (lt_trans S.hC1Fit hPow195)
    rfl (fun _ => by simp [adaptCfg, ProgAllowed]) (by simp [adaptCfg, ProgSmallC])
    (fun _ _ => rfl) (fun _ ab ret hAb hRet => postLenGuardCode_progAllowed nAns_in ab ret hAb hRet)
    (fun a r ha hr => postLenGuardCode_progSmallC nAns_in a r (lt_trans S.hFitNAnsIn hPow195) ha hr)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ => by simp [adaptCfg, ProgAllowed])
    (fun _ _ _ _ _ _ => by simp [adaptCfg, ProgSmallC]) 130000 (by dsimp [adaptCfg]; omega)
    (adaptEval w ans_in R ws kindOf xIn qTot cnt0 cnt1 (sub.comp ()))
    (by
      have hw0 : 0 < w := by have := G_geom.hw_lo; omega
      unfold adaptEval; rw [S.hInEnc]; obtain ⟨hIH, hIC⟩ := S.hInit
      exact allGameQueriesShortWhere_bind (ki_evalRAMPhase_short S.hLawOut hw0 hIH hIC)
        fun res hRes => adaptLoop_short S (sub.comp ()) (sub.hShort ()) qTot cnt0 cnt1 res.2
          (support_restrictAnsAt_evalRAMPhase_of_halts hIH res hRes))
    (4 + stageInStepBound w (.constBits []) + (2 * R.tInit + 20) + 1 + sub.timeBudget +
      adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 +
      ((2 * R.tFin + 20) + 20) + 20)
    (AdaptPausedCtx (ℓ := ℓ) (Pt := Pt) G_in R.r sub.PausedCtx)
    (adaptPausedInv ansG_out n_out nAns_out j sub R hr₀ ws kindOf qTot cnt0 cnt1 Inv)
    (fun {wq cont bRem ctx c₁ c₂} hP hReg hMem => by
      dsimp only [adaptPausedInv] at hP ⊢
      cases ctx with
      | inInit pCtx => exact stagePhasePaused_ext S.hSlotOut (stage1InitLocalPres j S.hInitP0Pres) hP hReg hMem
      | inHandle fuel' c0' c1' gq_in subCont subBRem subCtx pCtx =>
          obtain ⟨h1, h2, h3, h4, h5, hP'⟩ := hP
          exact ⟨h1, h2, h3, h4, h5, stagePhasePaused_ext S.hSlotOut
            (fun ⟨hSP, hQF, hC0, hC1⟩ hR hM hF1 hF2 hMd _ =>
              ⟨sub.pausedInv_ext hSP hR hM, hF1.trans hQF, hF2.trans hC0, hMd.trans hC1⟩) hP' hReg hMem⟩
      | inFin pCtx => exact stagePhasePaused_ext S.hSlotOut (fun _ _ _ _ _ _ _ => trivial) hP hReg hMem)
    (fun {wq cont bRem ctx c} hP => by
      dsimp only [adaptPausedInv] at hP
      cases ctx with
      | inInit _ => have hLe := stagePhasePaused_bRem_le (phIdx := 0) (by decide) hP; omega
      | inHandle fuel' c0' c1' gq_in subCont subBRem subCtx _ =>
          obtain ⟨hFLt, hC0Le, hC1Le, hKLt, hGQLen, hP'⟩ := hP
          have hLe := stagePhasePaused_bRem_le (phIdx := 1) (by decide) hP'
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLoc, _⟩ := hP'
          have hSubLe : subBRem ≤ sub.timeBudget := sub.pausedBRem_le hLoc.1
          have hStepBnd := adaptRemStepTime_step_le w sub.numCallers n_in n_out nAns_out R
            fuel' (if kindOf gq_in = 1 then c0' else c0' + 1) (if kindOf gq_in = 1 then c1' + 1 else c1')
            (stepFuel w R.tStep R.tStepK ws.game gq_in) (decide (kindOf gq_in = 1))
            (stepFuel_le_tStep w R.tStep R.tStepK ws.game gq_in)
            (by have hVal : (if decide (kindOf gq_in = 1) = true then 1 else 0) = (kindOf gq_in).val := by
                  rcases kindOf gq_in with ⟨_ | _ | k, hk⟩ <;> simp at hk ⊢
                rw [hVal]; exact S.hStepFuelK gq_in hGQLen)
            (by by_cases hk : kindOf gq_in = 1 <;> simp [hk])
          have hMono : adaptRemStepTime w sub.numCallers n_in n_out nAns_out R
              (fuel' + 1) (if kindOf gq_in = 1 then c0' else c0' + 1)
              (if kindOf gq_in = 1 then c1' + 1 else c1') ≤
              adaptRemStepTime w sub.numCallers n_in n_out nAns_out R qTot cnt0 cnt1 := by
            unfold adaptRemStepTime
            exact Nat.add_le_add (le_min
              (le_trans (Nat.min_le_left _ _) (Nat.mul_le_mul_right _ (by omega)))
              (le_trans (Nat.min_le_right _ _) (Nat.add_le_add
                (Nat.mul_le_mul_right _ (by by_cases hk : kindOf gq_in = 1 <;> simp [hk] at hKLt ⊢ <;> omega))
                (Nat.mul_le_mul_right _ (by by_cases hk : kindOf gq_in = 1 <;> simp [hk] at hKLt ⊢ <;> omega)))))
              (Nat.mul_le_mul_right _ (by omega))
          by_cases hk : kindOf gq_in = 1 <;> simp only [hk, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hStepBnd hMono <;>
            (simp only [Nat.one_mul] at hLe; omega)
      | inFin _ => have hLe := stagePhasePaused_bRem_le (phIdx := 2) (by decide) hP; omega)
    (fun {wq cont bRem ctx c} hP a ha => by
      have hw0 : 0 < w := by have := G_geom.hw_lo; omega
      cases ctx with
      | inInit _ =>
          obtain ⟨_, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _, _, _, _⟩ := hP
          obtain ⟨_, _, _, ⟨fN, _, hH, hC⟩, hContEq⟩ := hAnsAll ⟨a, ha⟩; rw [hContEq]
          exact allGameQueriesShortWhere_bind (ki_ramExec_short_and_zeroMPrim S.hLawOut hw0 fN _ hH hC).1
            fun o ho => let ⟨_, cEnd, hEq, hInv₀⟩ := support_restrictAnsAt_ramExec_of_halts hH o ho
              hEq ▸ adaptLoop_short S (sub.comp ()) (sub.hShort ()) qTot cnt0 cnt1 ⟨cEnd.data, cEnd.touched⟩ hInv₀
      | inHandle fuel' c0' c1' gq_in subCont subBRem subCtx _ =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _, _, hLoc, _⟩ := hP
          obtain ⟨_, _, _, ⟨fN, _, hH, hC⟩, hContEq⟩ := hAnsAll ⟨a, ha⟩; rw [hContEq]
          refine allGameQueriesShortWhere_bind (ki_ramExec_short_and_zeroMPrim S.hLawOut hw0 fN _ hH hC).1 fun o ho => ?_
          obtain ⟨out, cEnd, rfl, hPairEnc, hOutLe, hInv'⟩ := support_restrictAnsAt_ramExec_of_halts hH o ho
          dsimp only [adaptTailAfterHandle, ramPhaseToPair]; simp only [hOutLe, ↓reduceIte]
          exact adaptLoop_short S (subCont (ws.game.decR gq_in out))
            (sub.pausedContShort hLoc.1 _ (shortAnsAt_of_pair_encode_append (ansG := ans_in) hOutLe hPairEnc))
            fuel' c0' c1' ⟨cEnd.data, cEnd.touched⟩ hInv'
      | inFin _ =>
          obtain ⟨_, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _, _, _, _⟩ := hP
          obtain ⟨_, _, _, ⟨fN, _, hH, hC⟩, hContEq⟩ := hAnsAll ⟨a, ha⟩; rw [hContEq]
          exact allGameQueriesShortWhere_bind (ki_ramExec_short_and_zeroMPrim S.hLawOut hw0 fN _ hH hC).1
            fun _ _ => trivial)
    (kiInner_step1_adapt_exec S)

end WithAdaptSpec

end WithOutSpec

/-! ### Generic Semantic Properties of `adaptEval` -/

private theorem liftGameToPrim_queryBind_inl {ℓ : ℕ} {Pt : Type} {ιG : Type} {G : OracleSpec ιG}
    {α : Type} (u : unifSpec.Domain) (cont : unifSpec.Range u → OracleComp (unifSpec + G) α) :
    simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
        ((liftM ((unifSpec + G).query (.inl u)) : OracleComp (unifSpec + G) (unifSpec.Range u)) >>= cont) =
      OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl u)
        (fun r => simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (cont r)) := by
  rw [simulateQ_bind, simulateQ_query]; rfl

private theorem liftGameToPrim_queryBind_inr {ℓ : ℕ} {Pt : Type} {ιG : Type} {G : OracleSpec ιG}
    {α : Type} (gq : G.Domain) (cont : G.Range gq → OracleComp (unifSpec + G) α) :
    simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
        ((liftM ((unifSpec + G).query (.inr gq)) : OracleComp (unifSpec + G) (G.Range gq)) >>= cont) =
      OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr gq))
        (fun a => simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (cont a)) := by
  rw [simulateQ_bind, simulateQ_query]; rfl

section AdaptSemanticProps
variable {In : Type} {w n_in : ℕ} {ans_in : G_in.Domain → ℕ} {R : OracleRAMTransducer}
  {ws : TransducerWireSpec G_in (MPrimGA ℓ Pt + G_out) T In Unit Bool Bool}
  {kindOf : G_in.Domain → Fin 2} {ansG_out : G_out.Domain → ℕ}

omit [BitCodec (Σ q : G_in.Domain, G_in.Range q)] in
private theorem adaptLoop_mprim_zero
    {Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out)).Domain → Prop} [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u))
    (hStepM : ∀ fuel' c0 c1 snap gq, Inv (fuel' + 1) c0 c1 snap →
      (BitCodec.encode gq).length ≤ n_in → (if kindOf gq = 1 then 0 < c1 else 0 < c0) →
      let phase := simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq))
      IsQueryBoundP phase P 0 ∧ ∀ res ∈ support phase,
        Inv fuel' (if kindOf gq = 1 then c0 else c0 - 1) (if kindOf gq = 1 then c1 - 1 else c1) res.2)
    (hFinM : ∀ fuel c0 c1 snap b, Inv fuel c0 c1 snap →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin snap
          (ws.cAOut.encode b))) P 0)
    (oa : OracleComp (unifSpec + G_in) Bool) (hFit : AllQueriesFit n_in oa)
    (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r) (hInv : Inv fuel c0 c1 snap) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
      (adaptLoop w ans_in R ws kindOf fuel c0 c1
        (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) oa) snap)) P 0 := by
  induction oa using OracleComp.inductionOn generalizing fuel c0 c1 snap with
  | pure b =>
      simp only [simulateQ_pure]
      change IsQueryBoundP (simulateQ _ (evalRAMPhase w RAMMacros.none R.finishP R.tFin snap
        (ws.cAOut.encode b) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits))) P 0
      rw [simulateQ_bind]
      exact AutoFlatlinkQuery.aflIsQueryBoundP_bind_add (n₁ := 0) (n₂ := 0)
        (hFinM fuel c0 c1 snap b hInv) fun _ _ => isQueryBoundP_pure _ _ 0
  | query_bind q cont ih =>
      rcases q with u | gq
      · rw [liftGameToPrim_queryBind_inl]; unfold adaptLoop
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, restrictAnsAt]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out) _).query (.inl u))
          >>= fun r => _) P 0
        rw [isQueryBoundP_query_bind_iff]
        simp only [hPUnif u, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun r => ih r (hFit r) fuel c0 c1 snap hInv
      · obtain ⟨hGQLen, hFitCont⟩ := hFit; rw [liftGameToPrim_queryBind_inr]
        cases fuel with
        | zero => unfold adaptLoop; simp [isQueryBoundP_pure]
        | succ fuel' =>
            unfold adaptLoop; by_cases hZ : (if kindOf gq = 1 then c1 else c0) = 0
            · simp only [hZ, ↓reduceIte, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
            · simp only [hZ, ↓reduceIte, simulateQ_bind]
              obtain ⟨hQB, hSupp⟩ := hStepM fuel' c0 c1 snap gq hInv hGQLen (by split_ifs at hZ ⊢ <;> omega)
              refine AutoFlatlinkQuery.aflIsQueryBoundP_bind_add (n₁ := 0) (n₂ := 0) hQB fun res hRes => ?_
              by_cases hLe : res.1.length ≤ ans_in gq
              · simp only [hLe, ↓reduceIte]; exact ih _ (hFitCont _) fuel' _ _ res.2 (hSupp res hRes)
              · simp only [hLe, ↓reduceIte, simulateQ_pure]; exact isQueryBoundP_pure _ _ _

private theorem adaptLoop_eq_of_eqOnAnsAt {Inv : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (hStepEnc : ∀ fuel' c0 c1 snap gq, Inv (fuel' + 1) c0 c1 snap →
      (BitCodec.encode gq).length ≤ n_in → (if kindOf gq = 1 then 0 < c1 else 0 < c0) →
      ∀ res ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq))),
        BitCodec.encode (⟨gq, ws.game.decR gq res.1⟩ : Σ q', G_in.Range q') =
          BitCodec.encode gq ++ res.1 ∧
        Inv fuel' (if kindOf gq = 1 then c0 else c0 - 1) (if kindOf gq = 1 then c1 - 1 else c1) res.2) :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G_in) Bool) (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r),
      Inv fuel c0 c1 snap → AllQueriesFit n_in oa₂ → eqOnAnsAt (spec := G_in) ans_in oa₁ oa₂ →
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (adaptLoop w ans_in R ws kindOf fuel c0 c1
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) oa₁) snap) =
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG_out))
        (adaptLoop w ans_in R ws kindOf fuel c0 c1
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) oa₂) snap) := by
  intro oa₁; induction oa₁ using OracleComp.inductionOn with
  | pure b => intro oa₂ fuel c0 c1 snap _ _ hEq; rw [eqOnAnsAt_pure_left hEq]
  | query_bind q₁ cont₁ ih =>
      intro oa₂ fuel c0 c1 snap hInv hFit₂ hEq
      rcases q₁ with u₁ | gq₁
      · obtain ⟨cont₂, rfl, hcEq⟩ := eqOnAnsAt_queryBind_inl_left hEq
        change simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
            (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (liftM ((unifSpec + G_in).query (.inl u₁)) >>= cont₁)) snap) =
          simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
            (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (liftM ((unifSpec + G_in).query (.inl u₁)) >>= cont₂)) snap)
        rw [liftGameToPrim_queryBind_inl, liftGameToPrim_queryBind_inl]
        unfold adaptLoop; rw [simulateQ_bind, simulateQ_bind]
        exact bind_congr fun r => ih r (cont₂ r) fuel c0 c1 snap hInv (hFit₂ r) (hcEq r)
      · obtain ⟨cont₂, rfl, hcEq⟩ := eqOnAnsAt_queryBind_inr_left hEq
        obtain ⟨hGQ1Len, hFit₂Cont⟩ := hFit₂
        change simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
            (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (liftM ((unifSpec + G_in).query (.inr gq₁)) >>= cont₁)) snap) =
          simulateQ _ (adaptLoop w ans_in R ws kindOf fuel c0 c1
            (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) (liftM ((unifSpec + G_in).query (.inr gq₁)) >>= cont₂)) snap)
        rw [liftGameToPrim_queryBind_inr, liftGameToPrim_queryBind_inr]
        cases fuel with
        | zero => unfold adaptLoop; rfl
        | succ fuel' =>
            unfold adaptLoop; by_cases hZ : (if kindOf gq₁ = 1 then c1 else c0) = 0
            · simp only [hZ, ↓reduceIte]
            · simp only [hZ, ↓reduceIte, simulateQ_bind]
              refine bind_congr_of_forall_mem_support _ fun res hRes => ?_
              obtain ⟨hPE, hInv'⟩ := hStepEnc fuel' c0 c1 snap gq₁ hInv hGQ1Len (by split_ifs at hZ ⊢ <;> omega) res hRes
              by_cases hLe : res.1.length ≤ ans_in gq₁
              · simp only [hLe, ↓reduceIte]
                exact ih _ _ fuel' _ _ res.2 hInv' (hFit₂Cont _)
                  (hcEq _ (shortAnsAt_of_pair_encode_append (ansG := ans_in) hLe hPE))
              · simp only [hLe, ↓reduceIte]

omit [BitCodec (Σ q : G_in.Domain, G_in.Range q)] in
private theorem adaptLoop_honest_eq_runRAMHandleLoop
    {honestW : ∀ q : (MPrimGA ℓ Pt + G_out).Domain, (MPrimGA ℓ Pt + G_out).Range q → Prop}
    {InvH : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop}
    (hStepHon : ∀ fuel' (rem : Fin 2 → ℕ) snap gq, InvH (fuel' + 1) rem snap →
      0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n_in →
      ∀ p ∈ supportHonest honestW
          (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        p.1.length ≤ ans_in gq ∧
        InvH fuel' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2) :
    ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r), InvH fuel rem snap → AllQueriesFit n_in oa →
      IsQueryBoundP oa (fun q => q.isRight = true) fuel →
      (∀ k : Fin 2, IsQueryBoundP oa
        (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      simulateQ (restrictHonest honestW)
        (adaptLoop w ans_in R ws kindOf fuel (rem 0) (rem 1)
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G_in) oa) snap) =
      simulateQ (restrictHonest honestW)
        (MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa fuel snap >>=
          fun (aOut, snap') =>
            evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin snap'
              (ws.cAOut.encode aOut) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure b => intro fuel rem snap _ _ _ _; simp only [simulateQ_pure, MainSecurity.runRAMHandleLoop, construct_pure, pure_bind]; rfl
  | query_bind q cont ih =>
      intro fuel rem snap hInv hFit hQTot hKind
      rcases q with u | gq
      · rw [isQueryBoundP_query_bind_iff] at hQTot
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hQTot
        have hKind' : ∀ r (k : Fin 2), IsQueryBoundP (cont r)
            (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k) := fun r k => by
          have hk := hKind k; rw [isQueryBoundP_query_bind_iff] at hk
          simp only [liftPred, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hk
          exact hk r
        rw [liftGameToPrim_queryBind_inl]; unfold adaptLoop
        conv_rhs => rw [MainSecurity.runRAMHandleLoop, construct_query_bind, bind_assoc]
        rw [simulateQ_bind, simulateQ_bind]
        simp only [simulateQ_query, simulateQ_HasQuery_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, restrictHonest]
        exact bind_congr fun r => ih r fuel rem snap hInv (hFit r) (hQTot r) (hKind' r)
      · obtain ⟨hGQLen, hFitCont⟩ := hFit; rw [isQueryBoundP_query_bind_iff] at hQTot
        simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hQTot
        obtain ⟨hFPos, hQTotCont⟩ := hQTot
        have hKPos : 0 < rem (kindOf gq) := by
          have hk := hKind (kindOf gq); rw [isQueryBoundP_query_bind_iff] at hk
          simp only [liftPred, decide_true, not_true_eq_false, false_or, ↓reduceIte] at hk; exact hk.1
        have hKindCont : ∀ a (k : Fin 2), IsQueryBoundP (cont a)
            (fun q => liftPred (fun t => decide (kindOf t = k)) q = true)
            (Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k) := fun a k => by
          have hk := hKind k; rw [isQueryBoundP_query_bind_iff] at hk
          by_cases heq : kindOf gq = k
          · subst heq; simp only [liftPred, decide_true, not_true_eq_false, false_or, ↓reduceIte] at hk
            rw [Function.update_self]; exact hk.2 a
          · simp only [liftPred, decide_eq_false heq, Bool.false_eq_true, not_false_eq_true,
              true_or, ↓reduceIte, true_and] at hk
            rw [Function.update_of_ne (Ne.symm heq)]; exact hk a
        cases fuel with
        | zero => omega
        | succ fuel' =>
            rw [liftGameToPrim_queryBind_inr]; unfold adaptLoop
            have hNZ : (if kindOf gq = 1 then rem 1 else rem 0) ≠ 0 := by
              rcases hk : kindOf gq with ⟨_ | _ | m, hm⟩ <;> [simp [hk] at hKPos ⊢; simp [hk] at hKPos ⊢; omega] <;> omega
            simp only [hNZ, ↓reduceIte, MainSecurity.runRAMHandleLoop, construct_query_bind, bind_assoc, simulateQ_bind]
            refine bind_congr_of_forall_mem_support _ fun res hRes => ?_
            obtain ⟨hOutLe, hInv'⟩ := hStepHon fuel' rem snap gq hInv hKPos hGQLen res hRes
            simp only [hOutLe, ↓reduceIte]
            have hc0' : (if kindOf gq = 1 then rem 0 else rem 0 - 1) =
                Function.update rem (kindOf gq) (rem (kindOf gq) - 1) 0 := by
              rcases kindOf gq with ⟨_ | _ | m, hm⟩ <;> [simp; simp; omega]
            have hc1' : (if kindOf gq = 1 then rem 1 - 1 else rem 1) =
                Function.update rem (kindOf gq) (rem (kindOf gq) - 1) 1 := by
              rcases kindOf gq with ⟨_ | _ | m, hm⟩ <;> [simp; simp; omega]
            rw [hc0', hc1']
            simpa only [MainSecurity.runRAMHandleLoop, simulateQ_bind, bind_assoc] using
              ih (ws.game.decR gq res.1) fuel' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1))
                res.2 hInv' (hFitCont _) (hQTotCont _) (hKindCont _)

end AdaptSemanticProps

end GenericAdaptStep

/-! ## §3. Parametric & Concrete CLI Hop-1 Stage-1 Coroutine -/

section ConcreteCliHop1

private theorem ramCanonQueriesWhere_mono {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {P₁ P₂ : ℕ → List Bool → Prop} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    (hImp : ∀ rawLen bs, P₁ rawLen bs → P₂ rawLen bs) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere spec w P₁ p T ansW fuel c →
      ramCanonQueriesWhere spec w P₂ p T ansW fuel c
  | 0, _, _ => trivial
  | _ + 1, c, ⟨hHere, hNext⟩ => by
      refine ⟨?_, fun st hst => ?_⟩
      · rcases hp : p[c.pc]? with _ | ins
        · trivial
        · cases ins with
          | query _ _ _ _ => simp only [hp] at hHere ⊢; exact fun hT => hImp _ _ (hHere hT)
          | _ => trivial
      · cases st with
        | next c' => exact ramCanonQueriesWhere_mono hImp (hNext (.next c') hst)
        | _ => trivial

private theorem simulateQ_restrictHonest_eq_of_restrictAnsAt {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansB : spec.Domain → ℕ} {honestW : ∀ q : spec.Domain, spec.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt spec ansB q a)
    {α : Type} {t₁ t₂ : OracleComp (unifSpec + spec) α}
    (hEq : simulateQ (restrictAnsAt (spec := spec) ansB) t₁ =
      simulateQ (restrictAnsAt (spec := spec) ansB) t₂) :
    simulateQ (restrictHonest honestW) t₁ = simulateQ (restrictHonest honestW) t₂ := by
  let proj : QueryImpl (unifSpec + specAnsAt spec ansB)
      (OracleComp (unifSpec + Computational.Proofs.WordRAM.Form1.RestrictSupport.specWhere spec honestW)) :=
    fun q => match q with
      | .inl u => (query (spec := unifSpec +
          Computational.Proofs.WordRAM.Form1.RestrictSupport.specWhere spec honestW) (.inl u) : OracleComp _ _)
      | .inr sq => (fun a : { r : spec.Range sq // honestW sq r } => ⟨a.1, hImp sq a.1 a.2⟩) <$>
          (query (spec := unifSpec +
            Computational.Proofs.WordRAM.Form1.RestrictSupport.specWhere spec honestW) (.inr sq) : OracleComp _ _)
  have hFactor : ∀ t : OracleComp (unifSpec + spec) α,
      simulateQ proj (simulateQ (restrictAnsAt (spec := spec) ansB) t) = simulateQ (restrictHonest honestW) t := fun t => by
    induction t using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q cont ih =>
        rcases q with u | sq
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, restrictAnsAt, restrictHonest, simulateQ_HasQuery_query, proj]
          exact bind_congr fun r => ih r
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            restrictAnsAt, restrictHonest, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
            pure_bind, simulateQ_HasQuery_query, proj]
          exact bind_congr fun a => ih a.1
  rw [← hFactor t₁, ← hFactor t₂, hEq]

private theorem hop1_timeBudget_of_stepMax {w n nIO nAns qTot c0 c1 T_A subTB ramT cExec : ℕ}
    (R : OracleRAMTransducer) (stepMax : Fin 2 → ℕ)
    (hK0 : R.tStepK.getD 0 0 + ramKindIO w n ≤ stepMax 0)
    (hK1 : R.tStepK.getD 1 0 + ramKindIO w n ≤ stepMax 1)
    (hw192 : w ≤ 192) (h1 : n ≤ nAns) (h2 : nAns ≤ nIO) (h3 : 14 ≤ nIO)
    (hSplit : R.tInit + (c0 * stepMax 0 + c1 * stepMax 1) + R.tFin ≤ ramT)
    (hSub : subTB ≤ T_A + qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10) :
    4 + stageInStepBound w (.constBits []) + (2 * R.tInit + 20) + 1 + subTB +
      adaptRemStepTime w 0 n nIO nAns R qTot c0 c1 + ((2 * R.tFin + 20) + 20) + 20 ≤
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
  have hGlue : qTot * (63 * n + 21 * nAns + 2 * w + 40) +
      qTot * (n + 21 * w + stageGameQueryGlue w 0 nIO nAns + 60) + 100 ≤
      1024 * ((qTot + 1) * (nIO + 1)) := by
    dsimp only [stageGameQueryGlue]
    have hPerQ : (63 * n + 21 * nAns + 2 * w + 40) +
        (n + 21 * w + (4 * nIO + 22 * nAns + 46 * w + 2 * (0 + 6) + 200) + 60) ≤ 1024 * (nIO + 1) := by omega
    have hMul := Nat.mul_le_mul_left qTot hPerQ
    have hExp : qTot * (1024 * (nIO + 1)) + 1024 * (nIO + 1) = 1024 * ((qTot + 1) * (nIO + 1)) := by ring
    have hDist := (Nat.mul_add qTot (63 * n + 21 * nAns + 2 * w + 40)
      (n + 21 * w + (4 * nIO + 22 * nAns + 46 * w + 2 * (0 + 6) + 200) + 60)).symm
    omega
  dsimp only [adaptRemStepTime]
  simp only [stageInStepBound, packBits_nil, List.length_nil, linkOverhead]
  omega

private theorem supportHonest_subset_supportAnsAt_adapt {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansB : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansB q a)
    {α : Type} (oa : OracleComp (unifSpec + W) α) :
    supportHonest honestW oa ⊆ support (simulateQ (restrictAnsAt (spec := W) ansB) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; simpa [supportHonest] using hx
  | query_bind q mx ih =>
      intro x hx; rcases q with u | wq
      · simp only [supportHonest, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, restrictHonest, restrictAnsAt, mem_support_bind_iff] at hx ⊢
        obtain ⟨r, _, hmx⟩ := hx; exact ⟨r, by simp, ih r hmx⟩
      · simp only [supportHonest, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, restrictHonest, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
          Function.comp_apply, pure_bind, mem_support_bind_iff] at hx ⊢
        obtain ⟨⟨a, ha⟩, _, hmx⟩ := hx; exact ⟨⟨a, hImp wq a ha⟩, by simp, ih a hmx⟩

set_option maxHeartbeats 1600000 in
/-- **Parametric Stage-1 CLI Hop-1 Coroutine (`kiInner_hop1_adapt_of_stage1`):**
wraps any native CLI game adversary `A` (`GameAdvRAMWithinBudget`) with any Stage-1 adapter
`(B_A, R₁)` matching the public `cliHop1_flatStage1_bundle` phase contract. -/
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
  let nIO := sessionIOBound ℓ qep n; let nAns := sessionGameAnsBound ℓ qep n
  let qDR := ∑ k ∈ Finset.range qStart, qs k; let qTot := b.q_total + qStart + qDR
  let counts := bhKindCounts b qStart qDR; let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let ws := adapterWire S ℓ; let ansW := ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (bhAnsBudgetTight S ℓ)
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hProgBits, hCompA⟩, hFitA⟩ := hRamA
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  have hw64 : 64 ≤ w := hwWin.1; have hw192 : w ≤ 192 := hwWin.2
  have hPow := G_geom.pow_eq; have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hLenA : p_A.length ≤ (p_A.map ramInstrBits).sum := by
    have go : ∀ xs : RAMProgram r_A, xs.length ≤ (xs.map ramInstrBits).sum := fun xs => by
      induction xs with
      | nil => simp
      | cons ins _ ih =>
          have hPos : 1 ≤ ramInstrBits ins := by
            cases ins with | branch cnd _ => cases cnd <;> (dsimp [ramInstrBits]; omega) | _ => dsimp [ramInstrBits]; omega
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact go p_A
  have hSumA : (p_A.map ramInstrBits).sum ≤ D_A := by unfold ramProgramBits at hProgBits; omega
  have hSitesA : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have hQH := advQH_sum_le_length 0 p_A; unfold Fits at hFitDA; omega
  have mkSite : ∀ (pr : RAMProgram R₁.r), pr.length ≤ 160000 → (advQuerySitesAux 0 pr).length < 2 ^ w :=
    fun pr hL => lt_of_le_of_lt (le_trans (le_trans (Nat.le_add_right _ _) (advQH_sum_le_length 0 pr)) hL)
      (lt_of_lt_of_le (by decide) hPow64)
  have hWVal : (16 * ramTime c_exec qTot nIO + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).1 (Nat.lt_of_succ_le hW)
  have hRamLtBank : ramTime c_exec qTot nIO < bankSz w := by
    have : 16 * ramTime c_exec qTot nIO < 16 * bankSz w := by
      rw [hPow]; exact lt_of_le_of_lt (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hWVal
    omega
  have hRamGe : 65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 = ramTime c_exec qTot nIO := by
    simp [ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hQTotLtBank : qTot < bankSz w := by
    have : qTot < (qTot + 1) * (nIO + 1) := lt_of_lt_of_le (Nat.lt_succ_self _)
      (by have := Nat.mul_le_mul_left (qTot + 1) (show 1 ≤ nIO + 1 by omega); omega)
    omega
  have hNIOLtBank : nIO < bankSz w := by
    have : nIO < (qTot + 1) * (nIO + 1) := lt_of_lt_of_le (Nat.lt_succ_self _)
      (by have := Nat.mul_le_mul_right (nIO + 1) (show 1 ≤ qTot + 1 by omega); omega)
    omega
  have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
  have hNIO23 : 2 ^ 23 ≤ nIO := by dsimp [nIO, sessionIOBound]; omega
  have hC0LeQTot : counts 0 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hC1LeQTot : counts 1 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hPowImm : 2 ^ w < immCapC := by
    have : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192; unfold immCapC; omega
  have hFitTotA : Fits w (n + nAns + 1) := by unfold Fits; omega
  have hSplitSum : R₁.tInit + (counts 0 * stepMax 0 + counts 1 * stepMax 1) + R₁.tFin ≤ ramTime c_exec qTot nIO := by
    have hT := hTimeR1; dsimp only at hT; rwa [Fin.sum_univ_two] at hT
  obtain ⟨InvL, ⟨hR1I_s, hR1I_c⟩, hR1H_sc, hR1F_sc⟩ := hPhases
  let mkRem : ℕ → ℕ → Fin 2 → ℕ := fun c0 c1 k => if k = 0 then c0 else c1
  have hMkRemCounts : mkRem (counts 0) (counts 1) = counts := by funext k; fin_cases k <;> rfl
  have hUpdMkRem : ∀ (c0 c1 : ℕ) (gq : (BhCliGA S ℓ).Domain),
      Function.update (mkRem c0 c1) (bhQueryKind gq) (mkRem c0 c1 (bhQueryKind gq) - 1) =
        mkRem (if bhQueryKind gq = 1 then c0 else c0 - 1) (if bhQueryKind gq = 1 then c1 - 1 else c1) := fun c0 c1 gq => by
    funext k; rcases bhQueryKind gq with ⟨_ | _ | m, hm⟩ <;> [fin_cases k <;> simp [mkRem]; fin_cases k <;> simp [mkRem]; omega]
  let Inv : ℕ → ℕ → ℕ → RAMSnapshot R₁.r → Prop := fun fuel c0 c1 snap =>
    fuel ≤ qTot ∧ c0 ≤ counts 0 ∧ c1 ≤ counts 1 ∧ InvL fuel (mkRem c0 c1) snap
  have hInitAll :
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.initP R₁.tInit 0 (bankSz w)
        ansW (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap₀ => Inv qTot (counts 0) (counts 1) snap₀)
        (RAMSnapshot.empty R₁.r) [] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (kiOnlyGameQBufOK (BhGA S ℓ) nIO) R₁.initP R₁.tInit ansW (RAMSnapshot.empty R₁.r) [] := by
    have hEncU : BitCodec.encode () = ([] : List Bool) := rfl; rw [hEncU] at hR1I_s hR1I_c
    exact ⟨ramPhaseHaltsStepAt_of_memOK_lt_bank (le_of_lt hRamLtBank)
        (fun _ _ _ hI₀ => ⟨le_rfl, le_rfl, le_rfl, hMkRemCounts.symm ▸ hI₀⟩) hR1I_s, hR1I_c⟩
  have hStepAll : ∀ (fuel' c0 c1 : ℕ) (snap : RAMSnapshot R₁.r), Inv (fuel' + 1) c0 c1 snap →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      (if bhQueryKind gq = 1 then 0 < c1 else 0 < c0) →
        let T_g := stepFuel w R₁.tStep R₁.tStepK ws.game gq
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.handleP T_g 1 (bankSz w)
          ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', (BhCliGA S ℓ).Range q') =
              BitCodec.encode gq ++ outBits ∧ outBits.length ≤ cliGameAnsBudget S ℓ qep gq ∧ Inv fuel' c0' c1' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
          (kiOnlyGameQBufOK (BhGA S ℓ) nIO) R₁.handleP T_g ansW snap (BitCodec.encode gq) := by
    intro fuel' c0 c1 snap ⟨hFLe, hC0Le, hC1Le, hI⟩ gq hLen hPosK
    have hPosRem : 0 < mkRem c0 c1 (bhQueryKind gq) := by
      rcases hk : bhQueryKind gq with ⟨_ | _ | m, hm⟩
      · simp [hk] at hPosK; simpa [mkRem] using hPosK
      · simp [hk] at hPosK; simpa [mkRem] using hPosK
      · omega
    obtain ⟨hSH0, hSC0⟩ := hR1H_sc fuel' (mkRem c0 c1) snap gq hI hPosRem hLen
    refine ⟨ramPhaseHaltsStepAt_of_memOK_lt_bank (le_of_lt hRamLtBank) ?_ hSH0, hSC0⟩
    rintro outBits snap' _ ⟨hLenCli, hPairEq, hI'⟩; rw [hUpdMkRem c0 c1 gq] at hI'
    exact ⟨hPairEq.symm, hLenCli, Nat.le_of_succ_le hFLe, by split_ifs <;> omega, by split_ifs <;> omega, hI'⟩
  have hFinAll : ∀ (fuel c0 c1 : ℕ) (snap : RAMSnapshot R₁.r), Inv fuel c0 c1 snap → ∀ bOut : Bool,
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R₁.finishP R₁.tFin 0 (bankSz w)
        ansW (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [bOut] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (kiOnlyGameQBufOK (BhGA S ℓ) nIO) R₁.finishP R₁.tFin ansW snap [bOut] := by
    intro fuel c0 c1 snap ⟨_, _, _, hI⟩ bOut
    have hEncB : BitCodec.encode bOut = [bOut] := rfl
    obtain ⟨hFH0, hFC0⟩ := hR1F_sc fuel (mkRem c0 c1) snap bOut hI; rw [hEncB] at hFH0 hFC0
    exact ⟨ramPhaseHaltsStepAt_of_memOK_lt_bank (le_of_lt hRamLtBank) (fun _ _ _ _ => trivial) hFH0, hFC0⟩
  let initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop :=
    fun mem regs => (∀ a < bankSz w, mem a = 0) ∧ ∀ k : Fin r_A, regs k = 0
  have hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂ :=
    fun ⟨hm, hr⟩ hMem hReg => ⟨fun a ha => (hMem a (Or.inl (by omega))).trans (hm a ha), fun k => (hReg k).trans (hr k)⟩
  let oa_ram := evalOracleRAM (spec := BhCliGA S ℓ) w RAMMacros.none p_A dOut T_A ()
  let g_ad : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) Bool :=
    adaptEval w (cliGameAnsBudget S ℓ qep) R₁ ws bhQueryKind () qTot (counts 0) (counts 1)
      (simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ)) oa_ram)
  have hEqEval :
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW) g_ad =
      simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW)
        (adaptEval w (cliGameAnsBudget S ℓ qep) R₁ ws bhQueryKind () qTot (counts 0) (counts 1)
          (simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ)) (cliGameAdversaryReassoc A))) := by
    dsimp only [g_ad, adaptEval]; rw [simulateQ_bind, simulateQ_bind]
    refine bind_congr_of_forall_mem_support _ fun res₀ hRes₀ =>
      adaptLoop_eq_of_eqOnAnsAt (n_in := n)
        (fun fuel' c0 c1 snap gq hInv hLen hPos res hRes =>
          let ⟨h1, _, h3⟩ := support_restrictAnsAt_evalRAMPhase_of_halts
            (hStepAll fuel' c0 c1 snap hInv gq hLen hPos).1 res hRes
          ⟨h1, h3⟩)
        oa_ram (cliGameAdversaryReassoc A) qTot (counts 0) (counts 1) res₀.2
        (support_restrictAnsAt_evalRAMPhase_of_halts hInitAll.1 res₀ hRes₀) hFitA hEqA
  have hZeroMP : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW) g_ad)
      (fun q => q matches .inr (.inl _)) 0 := by
    have hw0 : 0 < w := by omega
    have hLawBh := lawful_bhGADomain S ℓ
    rw [hEqEval]; dsimp only [adaptEval, ansW]; rw [simulateQ_bind]
    have hEncU : ws.cIn.encode () = [] := rfl; rw [hEncU]
    refine AutoFlatlinkQuery.aflIsQueryBoundP_bind_add
      (P := fun q => (match q with | .inr (.inl _) => true | _ => false) = true) (n₁ := 0) (n₂ := 0)
      (ki_evalRAMPhase_zeroMPrim hLawBh hw0 hInitAll.1 hInitAll.2 (fun _ => by simp) (fun _ => by simp))
      fun res₀ hRes₀ => adaptLoop_mprim_zero (n_in := n) (ans_in := cliGameAnsBudget S ℓ qep)
        (ansG_out := bhAnsBudgetTight S ℓ) (fun _ => by simp)
        (fun fuel' c0 c1 snap gq hInv hLen hPos =>
          let hS := hStepAll fuel' c0 c1 snap hInv gq hLen hPos
          ⟨ki_evalRAMPhase_zeroMPrim hLawBh hw0 hS.1 hS.2 (fun _ => by simp) (fun _ => by simp),
           fun res hRes => (support_restrictAnsAt_evalRAMPhase_of_halts hS.1 res hRes).2.2⟩)
        (fun fuel c0 c1 snap bOut hInv =>
          let hF := hFinAll fuel c0 c1 snap hInv bOut
          ki_evalRAMPhase_zeroMPrim hLawBh hw0 hF.1 hF.2 (fun _ => by simp) (fun _ => by simp))
        (cliGameAdversaryReassoc A) hFitA qTot (counts 0) (counts 1) res₀.2
        (support_restrictAnsAt_evalRAMPhase_of_halts hInitAll.1 res₀ hRes₀)
  have hDeqAd : ∀ (X : UnreachedPqxdhPrimitives), CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
      let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
      deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) B_A
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) g_ad) := fun X hP => by
    intro MP
    obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA_inst
    have hIsRight : IsQueryBoundP (cliGameAdversaryReassoc A) (fun q => q.isRight = true) qTot := by
      convert hQTotA using 2; rename_i q; rcases q with _ | _ <;> rfl
    let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
      hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) ansW q a
    have hSubToA := simulateQ_restrictHonest_eq_of_restrictAnsAt (honestW := honestW') (fun _ _ h => h.2) hEqEval
    have hAToKernel :
        simulateQ (restrictHonest honestW')
          (adaptEval w (cliGameAnsBudget S ℓ qep) R₁ ws bhQueryKind () qTot (counts 0) (counts 1)
            (simulateQ (liftGameToPrim (MPrimGA ℓ X25519Pt) (BhCliGA S ℓ)) (cliGameAdversaryReassoc A))) =
        simulateQ (restrictHonest honestW')
          (R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot) := by
      dsimp only [adaptEval, OracleRAMTransducer.evalKernel]; rw [simulateQ_bind, simulateQ_bind]
      refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
      have hInvL₀ := support_restrictAnsAt_evalRAMPhase_of_halts hR1I_s p₀
        (supportHonest_subset_supportAnsAt_adapt (fun _ _ h => h.2) _ hp₀)
      have hLoopEq := adaptLoop_honest_eq_runRAMHandleLoop (n_in := n)
        (ans_in := cliGameAnsBudget S ℓ qep) (R := R₁) (ws := ws) (kindOf := bhQueryKind)
        (honestW := honestW') (InvH := InvL)
        (fun fuel' rem snap gq hInv hpos hlen p hp => by
          obtain ⟨hLenOut, _, hInv'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts
            (hR1H_sc fuel' rem snap gq hInv hpos hlen).1 p
            (supportHonest_subset_supportAnsAt_adapt (fun _ _ h => h.2) _ hp)
          exact ⟨hLenOut, hInv'⟩)
        (cliGameAdversaryReassoc A) qTot counts p₀.2 hInvL₀ hFitA hIsRight hKindA
      have hDecUnit : ws.cAIn.decodeOut p₀.1 = () := rfl
      simpa only [hDecUnit, bind_assoc] using hLoopEq
    exact (hDeqHop1 X hP).trans (deqOnAnsPred.of_eqOnAnsPred
      (eqOnAnsPred_simMPrimAdv_of_restrictHonest S ℓ (modelPrims X realPEParams) hP
        (modelPrims_spqrOutBounded X realPEParams) (hSubToA.trans hAToKernel).symm))
  have hLawCli := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker.lawful_bhCliGA_domain S ℓ
  refine ⟨r_A, initP0, g_ad, by unfold ramProgramBits at hProgBits; omega,
    fun m r hm hr => ⟨fun a ha => hm a (by omega), hr⟩, hInitP0Pres, hZeroMP, hDeqAd, fun PE => ?_⟩
  let sub₀ := kiInner_of_advAt (G := BhCliGA S ℓ) PE hLawCli
    (cliGameAnsBudget S ℓ qep) (cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
    p_A dOut G_geom (addrBound := bankSz w) (by omega) hSlotA hFitTotA hSitesA hHaltsA hCanonA
  let S_ad : KiStep1AdaptSpec PE n nAns (cliGameAnsBudget S ℓ qep) (bhAnsBudgetTight S ℓ) nIO nAns
      ⟨0, by decide⟩ G_geom sub₀ R₁ hr₀ ws () bhQueryKind qTot (counts 0) (counts 1) Inv :=
    { hLawOut := lawful_bhGADomain S ℓ
      hInEnc := rfl, hAOutEnc := fun _ => rfl, hOutDec := fun _ => rfl, hGameEnc := fun _ => rfl
      hSubAInLen := rfl
      hMask := fun _ _ _ gq hUnp => (bhQueryKind_mask_iff_cli (by omega) gq hUnp).trans decide_eq_true_iff.symm
      hSlotIn := le_trans (wordsFor_mono w (le_trans hnLeAns hnAnsLeIO)) hSlotIO
      hFitIn := by unfold Fits; omega, hAnsInLe := cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n
      hFitNAnsIn := by unfold Fits; omega, hSlotOut := hSlotIO
      hAnsOutLe := fun gq _ => bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n gq
      hFitTotOut := by unfold Fits; omega
      hBufOut := by
        have hW' := wordsFor_le_self w (nIO + nAns)
        have h2NIO : 2 * nIO ≤ ramTime c_exec qTot nIO := by
          have : nIO ≤ (qTot + 1) * (nIO + 1) :=
            le_trans (by omega) (Nat.mul_le_mul_right (nIO + 1) (show 1 ≤ qTot + 1 by omega))
          clear * - hRamGe this; omega
        clear * - hW' hnAnsLeIO h2NIO hRamLtBank; omega
      hInitP0Pres := hInitP0Pres
      hSitesInit := mkSite R₁.initP (by omega), hSitesHandle := mkSite R₁.handleP (by omega)
      hSitesFin := mkSite R₁.finishP (by omega)
      hStepFuelK := hStepFuelK
      hQFit := by unfold Fits; omega, hC0Fit := by unfold Fits; omega, hC1Fit := by unfold Fits; omega
      hInit := hInitAll, hStep := hStepAll, hFin := hFinAll }
  let sub_ad := kiInner_step1_adapt (by change 0 + 3 < immCapC; unfold immCapC; decide) S_ad
  refine ⟨sub_ad, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · have h1 := compileAdvUnit_length_le (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen
      regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A
    have hQH := advQH_sum_le_length 0 p_A
    have hLin := (adaptCfg w slotWords ⟨0, by decide⟩ sub₀.codeLen sub₀.entryOff sub₀.qRetOff
      sub₀.numCallers sub₀.mkCode R₁ hr₀ qTot (counts 0) (counts 1) nAns).codeLen_le_linear
      (by simp [stageInCodeLen, packBits_nil])
    have hSub0Len : sub₀.codeLen ≤ 15 * D_A + 200 := by
      change (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
        regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length + 106 ≤ 15 * D_A + 200
      clear * - h1 hQH hLenA hSumA; omega
    have hEq : sub_ad.codeLen = (adaptCfg w slotWords ⟨0, by decide⟩ sub₀.codeLen sub₀.entryOff
        sub₀.qRetOff sub₀.numCallers sub₀.mkCode R₁ hr₀ qTot (counts 0) (counts 1) nAns).codeLen := rfl
    rw [hEq]; dsimp only [adaptCfg] at hLin ⊢
    clear * - hLin hSub0Len hLenTot; omega
  · have hSumA' : natFieldBits r_A + (p_A.map ramInstrBits).sum ≤ D_A := by
      unfold ramProgramBits at hProgBits; omega
    change natFieldBits r_A + ((512 * (p_A.map ramInstrBits).sum + 53456) +
      relocTransducer1BitsTight R₁ + 130000) ≤ 512 * D_A + 354500000
    clear * - hSumA' hRelocBits; omega
  · exact hop1_timeBudget_of_stepMax R₁ stepMax (hKFuelLe 0) (hKFuelLe 1)
      hw192 hnLeAns hnAnsLeIO (le_trans (by decide) hNIO23) hSplitSum le_rfl

private theorem stepFuel_withKindFuels_le_adapt {S : Setup} {ℓ w n : ℕ}
    (R_base : OracleRAMTransducer) (k0 k1 : ℕ) (gq : (BhCliGA S ℓ).Domain)
    (hL : (BitCodec.encode gq).length ≤ n) :
    let R := withKindFuels R_base [k0, k1]
    stepFuel w R.tStep R.tStepK (adapterWire S ℓ).game gq ≤
      R.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n := by
  have hG : [k0, k1].getD ((adapterWire S ℓ).game.kind gq) R_base.tStep = [k0, k1].getD (bhQueryKind gq).val 0 := by
    change [k0, k1].getD (bhQueryKind gq).val _ = _
    rcases bhQueryKind gq with ⟨_ | _ | m, hm⟩ <;> [rfl; rfl; omega]
  have hIOg : MainSecurity.runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w n :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hL) 1)
  exact le_trans (by unfold stepFuel; dsimp [withKindFuels]; rw [hG]; exact Nat.min_le_right _ _)
    (Nat.add_le_add_left hIOg _)

private theorem withKindFuels_tStepK_le_hop1StepMax {S : Setup} {ℓ w n nIO : ℕ} {b : QueryBudget}
    {qStart : ℕ} (R_base : OracleRAMTransducer) (hnLeIO : n ≤ nIO) (k : Fin 2) :
    (withKindFuels R_base [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]).tStepK.getD k.val 0 +
      ramKindIO w n ≤ hop1StepMax w S ℓ b qStart nIO k := by
  have hIO : ramKindIO w n ≤ ramKindIO w nIO :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hnLeIO) 1)
  fin_cases k <;> exact Nat.add_le_add_left hIO _

/-- Concrete Stage-1 CLI Hop-1 coroutine delegating directly to `kiInner_hop1_adapt_of_stage1`. -/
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
          sub_ad.codeLen ≤ 15 * D_A + 4100000 ∧
          natFieldBits r_A + sub_ad.instrBitsBound ≤ 512 * D_A + 354500000 ∧
          sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n := by
  let qDR := ∑ k ∈ Finset.range qStart, qs k; let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n; let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let counts := bhKindCounts b qStart qDR; let hw0 := hwPos hwWin
  obtain ⟨hqSub2, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  obtain ⟨hOps, _, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
  let qc := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let R_c := cliHop1Transducer S ℓ qep b qStart qs w n hwWin qc H
  obtain ⟨hRelocBits, hLenTot, _, _, _, _, _, _⟩ :=
    cliHop1Transducer_relocBitsTight_le S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hr₀ : R_c.r ≤ 256 := by show numRegs ≤ 256; unfold numRegs; decide
  obtain ⟨_, _, _, _, _, _, hFixFuel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHaltI, _, hHaltF⟩ := H.ok
  let P_base := compileRedB 35 w (hop1EMF ℓ w)
    (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qc.qc)
    (cliAdapterHop1PureSat S ℓ b qStart w hw0) H.w0.rc
  obtain ⟨hTimeLe, _, _⟩ := hop1_stepMax_and_time_bounds S ℓ qep b qStart qDR w n hwWin.1 P_base hFixFuel
  obtain ⟨_, _, hRemUpd, _, hHonestKernelEq⟩ :=
    AutoFlatlinkTwoKind.hop1_phaseOK_and_kernelEq S ℓ qep b qStart qs w n hwWin qc
      (cliAdapterHop1PureSat S ℓ b qStart w hw0)
      (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.hop1PureOpOK ℓ) hOps
      (hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num))
      (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0) H.w0 H.ok
  have hHandleFlat := cliHop1_handle_halts_canon_flat S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hnLeIO : n ≤ nIO := by dsimp [nIO, sessionIOBound, sessionGameAnsBound]; omega
  let InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R_c.r → Prop := fun m rem snap =>
    m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧ (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) ∧
    ∃ s, H.w0.InvN m rem snap s ∧ H.w0.Reach m s
  exact kiInner_hop1_adapt_of_stage1 S ℓ qep b qStart qs w n T_A D_A hwWin hW hFitDA G_geom
    hSlotIO hSlotA A hA_inst hRamA (cliDslBA_hop1 S ℓ b qStart A) R_c hr₀
    hRelocBits (le_trans hLenTot (by decide)) H.w0.S_mem (hop1StepMax w S ℓ b qStart nIO) hTimeLe
    (fun gq hL => stepFuel_withKindFuels_le_adapt P_base _ _ gq hL)
    (fun k => withKindFuels_tStepK_le_hop1StepMax P_base hnLeIO k)
    ⟨InvL,
      ⟨ramPhaseHaltsStepAt_of_memOK_le le_rfl (fun _ h _ => h)
        (fun _ _ hm hEx => by rcases hEx with ⟨s₀, hI₀, hR₀⟩; exact ⟨le_rfl, fun _ => le_rfl, hm, s₀, hI₀, hR₀⟩)
        hHaltI.1,
       hHaltI.2⟩,
      fun m rem snap gq hInv hPos hL => by
        rcases hInv with ⟨hM, hR, hTc, s, hI, hRc⟩
        obtain ⟨hSH, hCH⟩ := hHandleFlat m rem snap s gq (Nat.lt_of_succ_le hM) hPos hR hTc hI hRc hL
        exact ⟨ramPhaseHaltsStepAt_of_memOK_le le_rfl (fun _ h _ => h)
          (fun _ _ hm hEx => by rcases hEx with ⟨h1, h2, s', hI', hRc'⟩; exact ⟨h1, h2, Nat.le_of_succ_le hM, hRemUpd rem gq hR, hm, s', hI', hRc'⟩)
          hSH,
         fun c₀ hLd => ramCanonQueriesWhere_mono (fun _ _ ⟨bq, _, hL', hRaw, hEq⟩ => ⟨by omega, bq, hEq⟩) (hCH c₀ hLd)⟩,
      fun m rem snap bOut hInv => by
        rcases hInv with ⟨hM, hR, hTc, s, hI, hRc⟩
        exact hHaltF m rem snap s bOut hM hR hTc hI hRc⟩
    (fun X hP => by
      intro MP
      have hTreeEq := eqOnAnsPred_simMPrimAdv_of_restrictHonest S ℓ (modelPrims X realPEParams) hP
        (modelPrims_spqrOutBounded X realPEParams) (hHonestKernelEq A hA_inst hRamA.2)
      have hEval := simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq S ℓ b hw0 hqSub2 MP A
      exact deqOnAnsPred.of_eqOnAnsPred
        ((congrArg (simulateQ (restrictAnsPred (bhGoodAns w S ℓ))) hEval).symm.trans hTreeEq))

end ConcreteCliHop1

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt
