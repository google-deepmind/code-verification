/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon -- proof-setup: allow-public-import CoupPureQB4, KiInnerSub, kiPrimEnv_shcr, evalPhaseAbort, regKiFuel appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer2BitsTight appears in public description bounds
public import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting -- proof-setup: allow-public-import MPrimAnsHonest, mprimStage1, mprimStage2, restrictAnsToHonest appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import AdvGameBounded, RAMStage1ChainHaltsByKind, RAMStage1ChainHonestResp, keyIndNIO appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Mathlib.Tactic.Linarith

/-!
# Flat Multi-Stage 2-Stage KeyInd Closer (`FlatKeyIndClose2`: `KemShCr` Layout, Bounds, & Abort Model)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Defines the paired Stage-1 / Stage-2 banked word-RAM programs `(kiClose2Prog1, kiClose2Prog2)`
closing any `depth ≤ 6` `KiInnerSub` (over `kiPrimEnv_shcr`) flatly alongside an outer 2-stage
PQXDH `KeyInd` transducer `R : TwoStageRAMTransducer` (`KemShCr`):

1. **§1. Shared 2-Stage Gadgets:** `ki2RouterCode` (2-instr `primSpec` cap guard),
   `shr1FromRegCode` (23-instr 9-step/word shift-right-1 from dynamic `regAPtr` to `regOutPtr`),
   `ki2Boot1Code` (28-instr Stage-1 init), `ki2PreExitCode` (73-instr Stage-1 `true`/`false`
   tag dispatcher with Bank-0 backup on pause), `ki2Boot2Code` (42-instr Stage-2 init/restore),
   and `ki2LoadFinCode` (88-instr `b :: x₂` loader using `fastShiftLeft1Code` + bit-0 OR).
2. **§2. Programs, Syntactic 2-Class Query Bounds, Tight Description Bounds, & Segments:**
   `kiClose2Prog1_queryBound` (`constBootHeader`), `kiClose2Prog2_queryBound` (`clampBootHeader`,
   unconditional from ANY snapshot), `kiClose2Prog12_ramProgramBits_le`
   (`2 * natFieldBits r_A + 2 * subInstrBitsBound + relocTransducer2BitsTight R + 2000 * subNumCallers + 900000`),
   and `kiClose2Prog1_segments` / `kiClose2Prog2_segments`.
3. **§3. Semantic 2-Stage Abort Model:** `Ki2MidAbort`, `mprimStage1Abort`, `mprimStage2Abort`,
   unconditional `IsQueryBoundP`, `eqOnAnsAt` congruence, and exact `restrictHonest` equivalence
   to `(mprimStage1, mprimStage2)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMKindBudget2 RAMMacros
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMTransducerMid RAMTwoStageTotalTime
  RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin2 TwoStageRAMTransducer TwoStageWireSpec
  WireCodec ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase
  instBitCodecAddOracleSigma linkOverhead natFieldBits natToBits nativeGameCodec nativeWire
  packBits ramInstrBits ramInstrPreCost ramKindIO ramLoad ramProgramBits ramQueryIOK ramRunHaltsAt
  ramRunPhase ramRunWithin ramStep ramStepWithin ramTime ramTime0 ramTimeK ramWireMax
  restrictAnsAt runRAMHandleLoop runRAMStage1Loop runnerIOK specAnsAt stepFuel supportAnsAt
  unpackWords wordBits wordsFor writeWords)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KemShCr KemShCrAdv
  KeyIndAdversary KeyIndQuery PrimBaseSpec QueryBudget Setup keyIndSpec primSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhTimeH primAnsBudget
  ramWireMin)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (KemShCrMPrimRAMWithin MPrimGA ModelPrimBundle
  mprimAnsBudget routeMPrimToPrimBase sessPrimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt
  isQueryBoundP_mono_nat
  liftPred natFieldBits_le_of_lt_pow natFieldBits_mono ramExec ramExec_det_halt ramExec_step
  ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ConstBootInv ModeSpec RAMDataFits
  ValidCapTarget WellFormedCapProg WellFormedDispatchProg bootPrefixOK_const boot_step_pc_const
  capReg capReg_injective capReg_ne_fA capReg_ne_fR capReg_ne_sys
  clsPredTwoSum constBootHeader constBootHeader_length copyWordsCode copyWordsCode_length exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_copy exec_jump exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA
  isProtectedCapReg isQueryBoundP_evalRAMPhase_of_wellFormed linkRegs modeNumClasses
  modeSpec_twoSum not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys
  packBits_length packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep
  ramDataFits_ramStepWithin regALen regAOut regAPtr regBank regCap0 regCap1 regCap2 regCap3 regCur
  regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW
  regZero supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR
  unpackWords_congr unpackWords_length wordsFor_ge wordsFor_le_self wordsFor_mono
  writeWords_bank_eq writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt CoupPure InstrAllowed
  ProgAllowed ProgAt.instrAllowed_of_range advDispBasePC advDispFuel advDispFuel_le_of_lt_pow
  advDispLeaves advHaltSitesAux advQuerySitesAux allQueriesFitShortAt_of_allQueriesFit
  capInertInstr_of_instrAllowed compileAdvUnit compileAdvUnit_length_le
  compileAdvUnit_progAllowed copyWordsCode_progAllowed eqOnAnsAt_pure_left
  eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left le_two_pow_advDispFuel
  np_ramRunHaltsAt_iff progAllowed_append progAllowed_cons progAllowed_nil zeroWordsCode
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed
  hubPassEntryPC hubStripFalseEntryPC primHubTailCode
  primHubTailCode_length primHubTailCode_progAllowed regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regOne
  isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero regSmall_cap regSmall_fR
  regSmall_sys writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC bankSz constBootHeader_progSmallC
  copyWordsCode_progSmallC embStage embStage_injective extractBoolBitCode_progSmallC hrChain
  hubBuf1Addr hubBuf2Addr immCapC isSavedAbove_mono isSavedMemAbove_mono primHubTailCode_progSmallC
  progSmallC_append queryDispatchCode_progSmallC rChain ramInstrBits_sum_le_of_progSmallC
  regSmall_fR_chain sBit slotBase stageBank zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isSavedBelow_ne_high_fR isSavedMemBelow_not_hub isSavedMemBelow_not_stageBank upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDispPC2
  relocCallUnit2 relocCallUnit2_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  loadBoolForStageCode loadBoolForStageCode_exec loadBoolForStageCode_length
  loadBoolForStageCode_progAllowed loadBoolForStageCode_progSmallC loadGQWordsAtStageBankCode
  loadGQWordsAtStageBankCode_exec loadGQWordsAtStageBankCode_length
  loadGQWordsAtStageBankCode_progAllowed loadGQWordsAtStageBankCode_progSmallC
  relocCallDispPC2_stage_bounds stageUnitLen2)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (natFieldBits_linkRegs_rChain_le)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (pqPrimAnsBudget_eq_primAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  PrimAnsHonest RAMPhaseHaltsAt RAMRed2ForAbstract RAMStage1ChainHaltsByKind
  RAMStage1ChainHonestResp RAMStage1LoopHaltsByKind RAMStage1LoopHonestResp
  RAMStage2DoneHaltsByKind RAMStage2PausedHaltsByKind RAMStage2PausedHonestResp
  RAMStage2PostLoopHaltsByKind RAMStage2PostLoopHonestResp ShcrIn₁Honest ShcrIn₂Honest isGameKind
  isQueryBoundP_add_of_or keyIndNIO pqPrimAnsBudget restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (MPrimAnsHonest
  embedPrimOnly isQueryBoundP_routeMPrimToPrimBase_prim_of kemShCr_adv_le_of_mprimStage12
  mprimAnsHonest_shortAnsAt mprimCoinHandleLoop mprimCoinStage1Loop mprimProbImpl mprimStage1
  mprimStage2 restrictAnsToHonest simulateQ_restrictAnsToHonest_restrictAnsAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (
  relocCallUnit2_instrSum_le_sites_immCapC relocPhaseBitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_liftM_prob_mem
  aflSimulateQ_restrictAnsAt_liftM_probComp)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (runRAMHandleLoop_liftComp_bind
  runRAMHandleLoop_query_succ runRAMHandleLoop_query_zero runRAMHandleLoop_rand
  runRAMStage1Loop_liftComp_bind runRAMStage1Loop_query_succ runRAMStage1Loop_query_zero
  runRAMStage1Loop_rand simMPrimAdv_inl_bind)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiInnerSub KiPrimEnv
  KiSavedAbove isQueryBoundP_inr_step4 kiFold kiFold_bind
  kiFold_pure kiPrimEnv_shcr mprimCls)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (advGameBounded_keyInd_step
  advGameBounded_mprim_step advGameBounded_unif_step evalPhaseAbort evalPhaseAbort_bind
  evalPhaseAbort_honest_step evalPhaseAbort_pure fastShiftLeft1Code fastShiftLeft1Code_length
  fastShiftLeft1Code_progAllowed fastShiftLeft1Code_progSmallC fastShiftRight1Code
  fastShiftRight1Code_length fastShiftRight1Code_progAllowed fastShiftRight1Code_progSmallC
  isQueryBoundP_evalPhaseAbort isQueryBoundP_kiFold_gen isQueryBoundP_kiPrimEnv_shcr_step
  kiAbortCode kiAbortCode_length kiAbortCode_progAllowed kiAbortCode_progSmallC kiAbortSlot
  kiBank0BakSlot kiFold_congr_eqOnAnsAt kiInSlot kiKindGuardCode kiKindGuardCode_length
  kiKindGuardCode_progAllowed kiKindGuardCode_progSmallC kiReg_isHubSavedReg kiReg_kiSavedAbove
  kiReg_ne_embStage kiReg_ne_isSavedBelow kiReg_ne_of_ne kiSlot_isSavedMemAbove
  kiSlot_not_isSavedMemBelow ki_geom_immCapC regKi3 regKiDdhRem regKiFuel regKiMask regKiMode
  regKiPrimRem regKiRem0 regKiRem1 regKiSaveOut regKiSavePh regKiSigRem regKiWSub1
  relocCallUnit2_regBank_length shortAnsAt_keyInd_of_enc twoBlock_isQueryBoundP_twoSum
  twoBlock_isQueryBoundP_twoSum_anySnap)

/-! ## §1. Shared 2-Stage Gadgets -/

section Gadgets

private theorem isProt_ki2_reg {r_A : ℕ} :
    isProtectedCapReg (regW (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regBank (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regOutLen (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regTmp3 (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regCur (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regSrcB (r_R := rChain) (r_A := r_A)) = false ∧
    isProtectedCapReg (regPaused (r_R := rChain) (r_A := r_A)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem immCapC_lt_small {k : ℕ} (hk : k ≤ 3) : k < immCapC := by unfold immCapC; omega

private theorem copyWords_allow_std {r_A : ℕ} {tgtOK : ℕ → Prop}
    (rCnt : Fin (linkRegs rChain r_A)) (basePC : ℕ)
    (hT1 : tgtOK (basePC + 1)) (hT8 : tgtOK (basePC + 8)) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (copyWordsCode regSrcB regOutPtr rCnt regOne regCur regTmp1 regTmp2 basePC) := by
  have hP := isProt_ki2_reg (r_A := r_A)
  simp [copyWordsCode, ProgAllowed, InstrAllowed, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.1, hT1, hT8]

private theorem copyWords_small_std {r_A basePC : ℕ}
    (rCnt : Fin (linkRegs rChain r_A)) (hCnt : RegSmall rCnt = true) (hPC : basePC + 9 < immCapC) :
    ProgSmallC (copyWordsCode regSrcB regOutPtr rCnt regOne regCur regTmp1 regTmp2 basePC) :=
  copyWordsCode_progSmallC regSrcB regOutPtr rCnt regOne regCur regTmp1 regTmp2 basePC
    (regSmall_sys _) (regSmall_sys _) hCnt (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) hPC

/-- `2`-instruction software `primSpec` cap guard for `R_shcr`: aborts if `regKiPrimRem = 0`,
otherwise decrements `regKiPrimRem` and falls through to `fastShiftLeft1Code`. -/
@[expose] def ki2RouterCode {r_A : ℕ} (abortPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .branch (.eq regKiPrimRem regZero) abortPC,
    .bin .sub regKiPrimRem regKiPrimRem regOne ]

@[simp] theorem ki2RouterCode_length {r_A : ℕ} (abortPC : ℕ) :
    (ki2RouterCode (r_A := r_A) abortPC).length = 2 := rfl

theorem ki2RouterCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (abortPC : ℕ) (hAb : tgtOK abortPC) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (ki2RouterCode abortPC) := by
  simp [ki2RouterCode, ProgAllowed, InstrAllowed, regKiPrimRem, not_isProtectedCapReg_fR, hAb]

theorem ki2RouterCode_progSmallC {r_A abortPC : ℕ} (hAb : abortPC < immCapC) :
    ProgSmallC (ki2RouterCode (r_A := r_A) abortPC) := by
  simp [ki2RouterCode, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiPrimRem, hAb]

/-- `8`-instruction dynamic-pointer 1-word right-shift step (`shr1FromRegCode` body):
loads `vNext := mem[regAPtr]`, masks bit `0` (`regPaused := vNext &&& 1` so `shiftLeft` by
`w - 1` ALWAYS fits in `w` bits!), merges into `vCur >>> 1`, stores at `regCur`, and advances
`regAPtr` and `regCur`. -/
@[expose] def shr1StepDyn {r_A : ℕ} (vCur vNext : Fin (linkRegs rChain r_A)) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .load vNext regAPtr,
    .bin .and regPaused vNext regOne,
    .bin .shiftLeft regPaused regPaused regKiWSub1,
    .bin .shiftRight vCur vCur regOne,
    .bin .or vCur vCur regPaused,
    .store regCur vCur,
    .bin .add regAPtr regAPtr regOne,
    .bin .add regCur regCur regOne ]

@[simp] theorem shr1StepDyn_length {r_A : ℕ} (vCur vNext : Fin (linkRegs rChain r_A)) :
    (shr1StepDyn vCur vNext).length = 8 := rfl

/-- `43`-instruction 2×-unrolled `8.5`-step/word 1-bit right-shift gadget from dynamic
`(regAPtr, regALen)` (`regALen ≥ 1`) into `regOutPtr`, setting `regOutLen := regALen - 1`.
Since `4 * 8.5 = 34 ≤ 39`, every word pays for itself out of `R.handlePreP`'s `.halt` budget,
and every `.shiftLeft` operates on a `1`-bit value (`regPaused ∈ {0, 1}`), so it never overflows! -/
@[expose] def shr1FromRegCode {r_A : ℕ} (basePC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let loopPC := basePC + 9
  let remPC  := basePC + 26
  let tailPC := basePC + 36
  -- Setup (9 instrs: `basePC + 0 .. 8`)
  [ .bin .sub regOutLen regALen regOne,
    .bin .div regSrcB regOutLen regW,
    .load regTmp1 regAPtr,
    .bin .add regAPtr regAPtr regOne,
    .bin .and regTmp3 regSrcB regOne,
    .bin .sub regSrcB regSrcB regTmp3,
    .bin .add regSrcB regAPtr regSrcB,
    .copy regCur regOutPtr,
    .branch (.eq regAPtr regSrcB) remPC ] ++
  -- 2×-unrolled loop (`loopPC = basePC + 9 .. 25`, 17 instrs / 2 words)
  shr1StepDyn regTmp1 regTmp2 ++
  shr1StepDyn regTmp2 regTmp1 ++
  [ .branch (.lt regAPtr regSrcB) loopPC ] ++
  -- Parity remainder (`remPC = basePC + 26 .. 35`, 10 instrs)
  [ .branch (.eq regTmp3 regZero) tailPC ] ++
  shr1StepDyn regTmp1 regTmp2 ++
  [ .copy regTmp1 regTmp2 ] ++
  -- 7-instruction tail (`tailPC = basePC + 36 .. 42`, exit at `basePC + 43`)
  [ .bin .mod regTmp2 regOutLen regW,
    .branch (.eq regTmp2 regZero) (basePC + 43),
    .bin .shiftRight regTmp1 regTmp1 regOne,
    .bin .shiftLeft regTmp2 regOne regTmp2,
    .bin .sub regTmp2 regTmp2 regOne,
    .bin .and regTmp1 regTmp1 regTmp2,
    .store regCur regTmp1 ]

@[simp] theorem shr1FromRegCode_length {r_A : ℕ} (basePC : ℕ) :
    (shr1FromRegCode (r_A := r_A) basePC).length = 43 := by
  simp [shr1FromRegCode, shr1StepDyn]

theorem shr1FromRegCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 43 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (shr1FromRegCode basePC) := by
  obtain ⟨_, _, pAP, _, _, pOL, pT1, pT2, pT3, pCu, pSB, pPa⟩ := isProt_ki2_reg (r_A := r_A)
  simp [shr1FromRegCode, shr1StepDyn, ProgAllowed, InstrAllowed,
    pAP, pOL, pSB, pCu, pPa, pT1, pT2, pT3,
    hIn (basePC + 9) (by omega) (by omega), hIn (basePC + 26) (by omega) (by omega),
    hIn (basePC + 36) (by omega) (by omega), hIn (basePC + 43) (by omega) (by omega)]

theorem shr1FromRegCode_progSmallC {r_A basePC : ℕ} (hPC : basePC + 43 < immCapC) :
    ProgSmallC (shr1FromRegCode (r_A := r_A) basePC) := by
  simp [shr1FromRegCode, shr1StepDyn, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain,
    regKiWSub1, show basePC + 9 < immCapC by omega, show basePC + 26 < immCapC by omega,
    show basePC + 36 < immCapC by omega, hPC]

/-- `28`-instruction Stage-1 post-boot initialization: sets constants, software caps, `regKiMode := 2`
(abort default), copies `[0 .. 1 + wordsFor w ramWireMin)` from Bank `0` into `stageBank w j`,
zeros Bank `0`'s loaded input prefix back to `0` for `sub`, and jumps to `initPC`. -/
@[expose] def ki2Boot1Code {r_A : ℕ} (w : ℕ) (j : Fin 8)
    (qFuel₁ cnt0 cnt1 qPrimR initPC bootPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .const regKi3 3,
    .const regKiWSub1 (w - 1),
    .const regKiMask (2 ^ (w - 1) - 1),
    .const regKiFuel qFuel₁,
    .const regKiRem0 cnt0,
    .const regKiRem1 cnt1,
    .const regKiPrimRem qPrimR,
    .const regKiMode 2,
    .const regBank (stageBank w j),
    .const regKiSavePh 0,
    .const regSrcB 0,
    .const regOutPtr (stageBank w j),
    .const regOutLen (1 + wordsFor w ramWireMin) ] ++
  copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + 13) ++
  zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin) (bootPC + 21) ++
  [ .jump initPC ]

@[simp] theorem ki2Boot1Code_length {r_A : ℕ} (w : ℕ) (j : Fin 8)
    (qFuel₁ cnt0 cnt1 qPrimR initPC bootPC : ℕ) :
    (ki2Boot1Code (r_A := r_A) w j qFuel₁ cnt0 cnt1 qPrimR initPC bootPC).length = 28 := by
  simp [ki2Boot1Code]

theorem ki2Boot1Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w : ℕ) (j : Fin 8)
    (qFuel₁ cnt0 cnt1 qPrimR initPC bootPC : ℕ)
    (hInit : tgtOK initPC)
    (hIn : ∀ t, bootPC ≤ t → t ≤ bootPC + 28 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (ki2Boot1Code w j qFuel₁ cnt0 cnt1 qPrimR initPC bootPC) := by
  obtain ⟨_, pBk, _, _, pOP, pOL, pT1, pT2, _, _, pSB, _⟩ := isProt_ki2_reg (r_A := r_A)
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · simp [ProgAllowed, InstrAllowed, regKi3, regKiWSub1, regKiMask, regKiFuel, regKiRem0,
      regKiRem1, regKiPrimRem, regKiMode, regKiSavePh, not_isProtectedCapReg_fR, pBk, pSB, pOP, pOL]
  · exact copyWords_allow_std regOutLen (bootPC + 13) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · exact zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin)
      (bootPC + 21) (by simp [pT1]) (by simp [pT2]) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hInit]

theorem ki2Boot1Code_progSmallC {r_A w slotWords qFuel₁ cnt0 cnt1 qPrimR initPC bootPC : ℕ}
    (G_geom : BankGeom w slotWords) (j : Fin 8)
    (hQF : qFuel₁ < immCapC) (hC0 : cnt0 < immCapC) (hC1 : cnt1 < immCapC)
    (hQP : qPrimR < immCapC) (hInit : initPC < immCapC) (hBoot : bootPC + 28 < immCapC) :
    ProgSmallC (ki2Boot1Code (r_A := r_A) w j qFuel₁ cnt0 cnt1 qPrimR initPC bootPC) := by
  have hw192 := G_geom.hw_hi
  obtain ⟨_, hBank, _, _, _, _, hMask, hInW⟩ := ki_geom_immCapC G_geom j
  refine progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain,
      regKi3, regKiWSub1, regKiMask, regKiFuel, regKiRem0, regKiRem1, regKiPrimRem, regKiMode,
      regKiSavePh, immCapC_lt_small (by omega : 3 ≤ 3), immCapC_lt_small (by omega : 2 ≤ 3),
      immCapC_lt_small (by omega : 0 ≤ 3), show w - 1 < immCapC by unfold immCapC; omega,
      hMask, hQF, hC0, hC1, hQP, hBank, hInW]
  · exact copyWords_small_std regOutLen (regSmall_sys _) (by omega)
  · exact zeroWordsCode_progSmallC regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin)
      (bootPC + 21) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (by omega) (by omega)
  · simp [ProgSmallC, InstrSmallC, hInit]

/-- `113`-instruction Stage-1 `handlePreP` exit handler:
* `regALen = 0` → `abortPC`.
* bit `0 = 1` (`true :: chBits` → PAUSE): sets `regKiMode := 1`, backs up Bank `0`
  `[0 .. 1 + wordsFor w ramWireMin)` into `kiBank0BakSlot w slotWords`, strips bit `0` directly
  from `regAPtr` into `hubBuf1Addr w` via `shr1FromRegCode`, and halts with `chBits`.
* bit `0 = 0` (`false :: respBits` → CONTINUE): checks `regALen - 1 ≤ n` (else `abortPC`),
  strips bit `0` directly from `regAPtr` into `kiInSlot w slotWords` via `shr1FromRegCode`,
  and jumps to `subQRetPC`. -/
@[expose] def ki2PreExitCode {r_A : ℕ} (w slotWords n abortPC subQRetPC basePC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let falsePC := basePC + 63
  [ .branch (.eq regALen regZero) abortPC,
    .load regTmp1 regAPtr,
    .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regZero) falsePC ] ++
  -- True branch (`basePC + 4 .. basePC + 62`, 59 instrs)
  [ .const regKiMode 1,
    .const regSrcB 0,
    .const regOutPtr (kiBank0BakSlot w slotWords),
    .const regTmp3 (1 + wordsFor w ramWireMin) ] ++
  copyWordsCode regSrcB regOutPtr regTmp3 regOne regCur regTmp1 regTmp2 (basePC + 8) ++
  [ .const regOutPtr (hubBuf1Addr w) ] ++
  shr1FromRegCode (basePC + 17) ++
  [ .const regAPtr (hubBuf1Addr w),
    .copy regALen regOutLen,
    .halt regAPtr regALen ] ++
  -- False branch (`falsePC = basePC + 63 .. basePC + 112`, 50 instrs)
  [ .bin .sub regTmp2 regALen regOne,
    .const regTmp1 n,
    .branch (.lt regTmp1 regTmp2) abortPC,
    .const regOutPtr (kiInSlot w slotWords) ] ++
  shr1FromRegCode (basePC + 67) ++
  [ .const regAPtr (kiInSlot w slotWords),
    .copy regALen regOutLen,
    .jump subQRetPC ]

@[simp] theorem ki2PreExitCode_length {r_A : ℕ} (w slotWords n abortPC subQRetPC basePC : ℕ) :
    (ki2PreExitCode (r_A := r_A) w slotWords n abortPC subQRetPC basePC).length = 113 := by
  simp [ki2PreExitCode]

theorem ki2PreExitCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords n abortPC subQRetPC basePC : ℕ)
    (hAb : tgtOK abortPC) (hRet : tgtOK subQRetPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 113 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (ki2PreExitCode w slotWords n abortPC subQRetPC basePC) := by
  obtain ⟨_, _, pAP, pAL, pOP, _, pT1, pT2, pT3, _, pSB, _⟩ := isProt_ki2_reg (r_A := r_A)
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · simp [ProgAllowed, InstrAllowed, pT1, hAb, hIn (basePC + 63) (by omega) (by omega)]
  · simp [ProgAllowed, InstrAllowed, regKiMode, not_isProtectedCapReg_fR, pSB, pOP, pT3]
  · exact copyWords_allow_std regTmp3 (basePC + 8) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, pOP]
  · exact shr1FromRegCode_progAllowed (basePC + 17) (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, pAP, pAL]
  · simp [ProgAllowed, InstrAllowed, pT1, pT2, pOP, hAb]
  · exact shr1FromRegCode_progAllowed (basePC + 67) (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, pAP, pAL, hRet]

theorem ki2PreExitCode_progSmallC {r_A w slotWords n abortPC subQRetPC basePC : ℕ}
    (G_geom : BankGeom w slotWords)
    (hn : n < immCapC) (hAb : abortPC < immCapC) (hRet : subQRetPC < immCapC)
    (hPC : basePC + 113 < immCapC) :
    ProgSmallC (ki2PreExitCode (r_A := r_A) w slotWords n abortPC subQRetPC basePC) := by
  obtain ⟨_, _, _, hBuf1, _, _, _, hInW⟩ := ki_geom_immCapC G_geom ⟨0, by decide⟩
  have hInS : kiInSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by omega)
  have hBakS : kiBank0BakSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by omega)
  refine progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
    (progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
      ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hAb, show basePC + 63 < immCapC by omega]
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiMode,
      immCapC_lt_small (by omega : 1 ≤ 3), immCapC_lt_small (by omega : 0 ≤ 3), hBakS, hInW]
  · exact copyWords_small_std regTmp3 (regSmall_sys _) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hBuf1]
  · exact shr1FromRegCode_progSmallC (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hBuf1]
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hn, hAb, hInS]
  · exact shr1FromRegCode_progSmallC (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hInS, hRet]

/-- `45`-instruction Stage-2 post-boot initialization: reloads constants + fresh `qFuel₂`,
copies `x₂` from Bank `0` `[0 .. 1 + wordsFor w ramWireMin)` into `kiInSlot w slotWords`,
and dispatches on `regKiMode`:
* `0` (`done` in Stage 1) → `loadFinPC`
* `1` (`paused` in Stage 1) → restores Bank `0` from `kiBank0BakSlot w slotWords`, copies exact
  `1 + wordsFor w x2Len` words of `x₂` from `kiInSlot w slotWords` into `stageBank w j` (preserving
  all other `stageBank w j` memory!), sets `regBank := stageBank w j, regKiSavePh := 0`, falls
  into `resumePC`
* `≥ 2` → `abortPC`. -/
@[expose] def ki2Boot2Code {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (qFuel₂ loadFinPC abortPC bootPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .const regKi3 3,
    .const regKiWSub1 (w - 1),
    .const regKiMask (2 ^ (w - 1) - 1),
    .const regKiFuel qFuel₂,
    .const regSrcB 0,
    .const regOutPtr (kiInSlot w slotWords),
    .const regOutLen (1 + wordsFor w ramWireMin) ] ++
  copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + 7) ++
  [ .branch (.eq regKiMode regZero) loadFinPC,
    .branch (.eq regKiMode regOne) (bootPC + 18),
    .jump abortPC ] ++
  [ .const regSrcB (kiBank0BakSlot w slotWords),
    .const regOutPtr 0,
    .const regOutLen (1 + wordsFor w ramWireMin) ] ++
  copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + 21) ++
  [ .const regSrcB (kiInSlot w slotWords),
    .const regOutPtr (stageBank w j),
    .load regOutLen regSrcB,
    .bin .add regOutLen regOutLen regKiWSub1,
    .bin .div regOutLen regOutLen regW,
    .bin .add regOutLen regOutLen regOne ] ++
  copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + 35) ++
  [ .const regBank (stageBank w j),
    .const regKiSavePh 0 ]

@[simp] theorem ki2Boot2Code_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (qFuel₂ loadFinPC abortPC bootPC : ℕ) :
    (ki2Boot2Code (r_A := r_A) w slotWords j qFuel₂ loadFinPC abortPC bootPC).length = 45 := by
  simp [ki2Boot2Code]

theorem ki2Boot2Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords : ℕ) (j : Fin 8)
    (qFuel₂ loadFinPC abortPC bootPC : ℕ)
    (hLF : tgtOK loadFinPC) (hAb : tgtOK abortPC)
    (hIn : ∀ t, bootPC ≤ t → t ≤ bootPC + 45 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (ki2Boot2Code w slotWords j qFuel₂ loadFinPC abortPC bootPC) := by
  obtain ⟨_, pBk, _, _, pOP, pOL, _, _, _, _, pSB, _⟩ := isProt_ki2_reg (r_A := r_A)
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · simp [ProgAllowed, InstrAllowed, regKi3, regKiWSub1, regKiMask, regKiFuel,
      not_isProtectedCapReg_fR, pSB, pOP, pOL]
  · exact copyWords_allow_std regOutLen (bootPC + 7) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hLF, hAb, hIn (bootPC + 18) (by omega) (by omega)]
  · simp [ProgAllowed, InstrAllowed, pSB, pOP, pOL]
  · exact copyWords_allow_std regOutLen (bootPC + 21) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, pSB, pOP, pOL]
  · exact copyWords_allow_std regOutLen (bootPC + 35) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, regKiSavePh, not_isProtectedCapReg_fR, pBk]

theorem ki2Boot2Code_progSmallC {r_A w slotWords qFuel₂ loadFinPC abortPC bootPC : ℕ}
    (G_geom : BankGeom w slotWords) (j : Fin 8)
    (hQF : qFuel₂ < immCapC) (hLF : loadFinPC < immCapC) (hAb : abortPC < immCapC)
    (hBoot : bootPC + 45 < immCapC) :
    ProgSmallC (ki2Boot2Code (r_A := r_A) w slotWords j qFuel₂ loadFinPC abortPC bootPC) := by
  have hw192 := G_geom.hw_hi
  obtain ⟨_, hBank, _, _, _, _, hMask, hInW⟩ := ki_geom_immCapC G_geom j
  have hInS : kiInSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by omega)
  have hBakS : kiBank0BakSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by omega)
  refine progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
    (progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain,
      regKi3, regKiWSub1, regKiMask, regKiFuel, immCapC_lt_small (by omega : 3 ≤ 3),
      immCapC_lt_small (by omega : 0 ≤ 3), show w - 1 < immCapC by unfold immCapC; omega,
      hMask, hQF, hInS, hInW]
  · exact copyWords_small_std regOutLen (regSmall_sys _) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiMode, hLF, hAb,
      show bootPC + 18 < immCapC by omega]
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, hBakS, immCapC_lt_small (by omega : 0 ≤ 3), hInW]
  · exact copyWords_small_std regOutLen (regSmall_sys _) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiWSub1, hInS, hBank]
  · exact copyWords_small_std regOutLen (regSmall_sys _) (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hBank,
      immCapC_lt_small (by omega : 0 ≤ 3)]

/-- `88`-instruction Stage-2 `finishP` input loader: reads `x₂` from `kiInSlot w slotWords`,
prepends `sBit j` via `fastShiftLeft1Code (stageBank w j + 1)` + 4-instruction bit-0 OR,
stores `(1 + x₂.length)` at `stageBank w j`, sets `regBank := stageBank w j, regKiSavePh := 2`,
and falls straight into `finPC`. -/
@[expose] def ki2LoadFinCode {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (basePC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .const regTmp1 (kiInSlot w slotWords),
    .load regALen regTmp1,
    .const regAPtr (kiInSlot w slotWords + 1) ] ++
  fastShiftLeft1Code (stageBank w j + 1) (basePC + 3) ++
  [ .const regBank (stageBank w j),
    .store regBank regALen,
    .bin .add regTmp1 regBank regOne,
    .load regTmp2 regTmp1,
    .bin .or regTmp2 regTmp2 (sBit j),
    .store regTmp1 regTmp2,
    .const regKiSavePh 2 ]

@[simp] theorem ki2LoadFinCode_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (basePC : ℕ) :
    (ki2LoadFinCode (r_A := r_A) w slotWords j basePC).length = 88 := by
  simp [ki2LoadFinCode]

theorem ki2LoadFinCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords : ℕ) (j : Fin 8)
    (basePC : ℕ) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 88 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (ki2LoadFinCode w slotWords j basePC) := by
  obtain ⟨_, pBk, pAP, pAL, _, _, pT1, pT2, _, _, _, _⟩ := isProt_ki2_reg (r_A := r_A)
  refine progAllowed_append (progAllowed_append ?_ ?_) ?_
  · simp [ProgAllowed, InstrAllowed, pT1, pAL, pAP]
  · exact fastShiftLeft1Code_progAllowed (stageBank w j + 1) (basePC + 3)
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, regKiSavePh, not_isProtectedCapReg_fR, pBk, pT1, pT2]

theorem ki2LoadFinCode_progSmallC {r_A w slotWords basePC : ℕ}
    (G_geom : BankGeom w slotWords) (j : Fin 8) (hPC : basePC + 88 < immCapC) :
    ProgSmallC (ki2LoadFinCode (r_A := r_A) w slotWords j basePC) := by
  have hw192 := G_geom.hw_hi
  have hPow := G_geom.pow_eq
  have hPow192 : 2 ^ w ≤ immCapC := by unfold immCapC; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hBank1 : stageBank w j + 1 < immCapC := by
    have hj8 := j.isLt; have hGe4 := G_geom.bank_ge_four
    have hMul : (4 + j.val + 1) * bankSz w ≤ 16 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hMul; unfold stageBank; omega
  have hInS1 : kiInSlot w slotWords + 1 < immCapC := by
    have h25 := G_geom.slot_lt_immCap (s := 25) (by omega); have hLo := G_geom.hSlot_lo
    unfold kiInSlot slotBase at *; omega
  refine progSmallC_append (progSmallC_append ?_ ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, show kiInSlot w slotWords < immCapC by omega, hInS1]
  · exact fastShiftLeft1Code_progSmallC hBank1 (by omega)
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, sBit,
      show stageBank w j < immCapC by omega, immCapC_lt_small (by omega : 2 ≤ 3)]

end Gadgets

/-! ## §2. `kiClose2Prog1` & `kiClose2Prog2`: Layouts, Query Bounds, Bit Bounds, & Segments -/

section Programs

abbrev ki2Base (subNumCallers : ℕ) : ℕ :=
  8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82 + queryDispatchLen .twoSum

/-- Full layout addresses for Stage-1 `kiClose2Prog1` (`CapMode.twoSum`, 2 dispatch blocks). -/
structure KiClose2Layout1 (r_A w : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) where
  dPC₀ : ℕ := 8
  afterD0 : ℕ := 8 + queryDispatchLen .twoSum
  rCallPC : ℕ := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers)
  rPrimShlPC : ℕ := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 2
  dPC₁ : ℕ := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82
  afterD1 : ℕ := ki2Base subNumCallers
  phaseRetPC : ℕ := ki2Base subNumCallers + 78
  abortPC : ℕ := ki2Base subNumCallers + 81
  bootPC : ℕ := ki2Base subNumCallers + 85
  subBasePC : ℕ := ki2Base subNumCallers + 113
  initPC : ℕ := ki2Base subNumCallers + 113 + subCodeLen
  initExitPC : ℕ := ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP
  handlePreEntryPC : ℕ := ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 1
  handlePrePC : ℕ := ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55
  handlePreExitPC : ℕ := ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
    stageUnitLen2 r_A j hr₀ R.handlePreP
  doneEntryPC : ℕ := ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
    stageUnitLen2 r_A j hr₀ R.handlePreP + 113
  doneDefaultPC : ℕ := ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
    stageUnitLen2 r_A j hr₀ R.handlePreP + 119
  loadCDPC : ℕ := ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
    stageUnitLen2 r_A j hr₀ R.handlePreP + 120
  chDonePC : ℕ := ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
    stageUnitLen2 r_A j hr₀ R.handlePreP + 126
  chDoneExitPC : ℕ := ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
    stageUnitLen2 r_A j hr₀ R.handlePreP + 126 + stageUnitLen2 r_A j hr₀ R.chDoneP

/-- Full layout addresses for Stage-2 `kiClose2Prog2` (`CapMode.twoSum`, `constBootHeader` len 6,
2 dispatch blocks). -/
structure KiClose2Layout2 (r_A w : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) where
  dPC₀ : ℕ := 8
  afterD0 : ℕ := 8 + queryDispatchLen .twoSum
  rCallPC : ℕ := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers)
  rPrimShlPC : ℕ := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 2
  dPC₁ : ℕ := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82
  afterD1 : ℕ := ki2Base subNumCallers
  phaseRetPC : ℕ := ki2Base subNumCallers + 78
  abortPC : ℕ := ki2Base subNumCallers + 81
  bootPC : ℕ := ki2Base subNumCallers + 85
  resumePC : ℕ := ki2Base subNumCallers + 130
  resumeExitPC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP
  subBasePC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3
  handlePostEntryPC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen
  handlePostPC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54
  handlePostExitPC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
    stageUnitLen2 r_A j hr₀ R.handlePostP
  doneEntryPC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
    stageUnitLen2 r_A j hr₀ R.handlePostP + 3
  doneDefaultPC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
    stageUnitLen2 r_A j hr₀ R.handlePostP + 9
  loadFinPC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
    stageUnitLen2 r_A j hr₀ R.handlePostP + 10
  finPC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
    stageUnitLen2 r_A j hr₀ R.handlePostP + 98
  finExitPC : ℕ := ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
    stageUnitLen2 r_A j hr₀ R.handlePostP + 98 + stageUnitLen2 r_A j hr₀ R.finishP

/-- Shared 2-block `CapMode.twoSum` prefix up to `bootPC` (`649 + 2 * subNumCallers` instrs). -/
@[expose] def kiClose2Prefix {r_A : ℕ} (w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ)
    (subMkRets : ℕ → List ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let d₀ := 8
  let afterD0 := 8 + queryDispatchLen .twoSum
  let rPrimShlPC := afterD0 + (448 + 2 * subNumCallers) + 2
  let d₁ := afterD0 + (448 + 2 * subNumCallers) + 82
  let afterD1 := ki2Base subNumCallers
  let abortPC := afterD1 + 81
  let bootPC := afterD1 + 85
  constBootHeader w (qPrimR + cExec) cExec 0 0 ++
  ([ .const regW w, .jump bootPC ] ++
  (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀ ++
  (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) d₀ afterD0 (subMkRets subBasePC) abortPC ++
  (ki2RouterCode abortPC ++
  (fastShiftLeft1Code (hubBuf1Addr w) rPrimShlPC ++
  ([ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ] ++
  (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₁ ++
  (fastShiftRight1Code (hubBuf2Addr w) afterD1 ++
  ([ .branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1, .jump t2 ] ++
  kiAbortCode w slotWords 1)))))))))

/-- Shared `54`-instruction fuel/kindGuard/loadGQ/setBank handle-entry block. -/
@[expose] def kiClose2HandleEntry {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (hePC doneDefaultPC abortPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .branch (.eq regKiFuel regZero) doneDefaultPC, .bin .sub regKiFuel regKiFuel regOne ] ++
  (kiKindGuardCode (upGQSlot w slotWords j.val) abortPC (hePC + 2) ++
  (loadGQWordsAtStageBankCode w j (hePC + 13) ++
  [ .const regBank (stageBank w j), .const regKiSavePh 1 ]))

@[simp] private theorem kiClose2HandleEntry_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (hePC doneDefaultPC abortPC : ℕ) :
    (kiClose2HandleEntry (r_A := r_A) w slotWords j hePC doneDefaultPC abortPC).length = 54 := by
  simp [kiClose2HandleEntry, kiKindGuardCode_length, loadGQWordsAtStageBankCode_length]

/-- Stage-1 tail starting at `L.bootPC` (right-associated for `O(1)` segment peeling). -/
@[expose] def kiClose2Tail1 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (n qFuel₁ cnt0 cnt1 qPrimR : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
  ki2Boot1Code w j qFuel₁ cnt0 cnt1 qPrimR L.initPC L.bootPC ++
  (subMkCode L.subBasePC L.handlePreEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0) L.abortPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.initPC L.rCallPC L.initExitPC L.abortPC R.initP ++
  ([ .jump (L.subBasePC + subEntryOff) ] ++
  (kiClose2HandleEntry w slotWords j L.handlePreEntryPC L.doneDefaultPC L.abortPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.handlePrePC L.rCallPC L.handlePreExitPC L.abortPC R.handlePreP ++
  (ki2PreExitCode w slotWords n L.abortPC (L.subBasePC + subQRetOff) L.handlePreExitPC ++
  (extractBoolBitCode (sBit j) L.doneEntryPC ++
  ([ .jump L.loadCDPC ] ++
  ([ .const (sBit j) 0 ] ++
  (loadBoolForStageCode w j ++
  ([ .const regBank (stageBank w j), .const regKiSavePh 2 ] ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.chDonePC L.rCallPC L.chDoneExitPC L.abortPC R.chDoneP ++
  [ .const regKiMode 0, .halt regAPtr regALen ]))))))))))))

/-- Complete 2-block `CapMode.twoSum` Stage-1 flat-linked program for `KemShCr`. -/
@[expose] def kiClose2Prog1 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ) (n qFuel₁ cnt0 cnt1 qPrimR cExec : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
  kiClose2Prefix w slotWords subNumCallers L.subBasePC
    (relocCallDispPC2 L.initPC R.initP) (relocCallDispPC2 L.handlePrePC R.handlePreP)
    (relocCallDispPC2 L.chDonePC R.chDoneP) qPrimR cExec subMkRets ++
  kiClose2Tail1 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
    n qFuel₁ cnt0 cnt1 qPrimR

/-- Stage-2 tail starting at `L.bootPC` (right-associated for `O(1)` segment peeling). -/
@[expose] def kiClose2Tail2 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (n qFuel₂ : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
  ki2Boot2Code w slotWords j qFuel₂ L.loadFinPC L.abortPC L.bootPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.resumePC L.rCallPC L.resumeExitPC L.abortPC R.resumeP ++
  ([ .const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC, .jump (L.subBasePC + subQRetOff) ] ++
  (subMkCode L.subBasePC L.handlePostEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0) L.abortPC ++
  (kiClose2HandleEntry w slotWords j L.handlePostEntryPC L.doneDefaultPC L.abortPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.handlePostPC L.rCallPC L.handlePostExitPC L.abortPC R.handlePostP ++
  ([ .const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC, .jump (L.subBasePC + subQRetOff) ] ++
  (extractBoolBitCode (sBit j) L.doneEntryPC ++
  ([ .jump L.loadFinPC ] ++
  ([ .const (sBit j) 0 ] ++
  (ki2LoadFinCode w slotWords j L.loadFinPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP ++
  [ .halt regAPtr regALen ])))))))))))

/-- Complete 2-block `CapMode.twoSum` Stage-2 flat-linked program for `KemShCr` (`constBootHeader`,
unconditionally query-bounded from ANY `RAMSnapshot` with fresh Stage-2 hardware caps!). -/
@[expose] def kiClose2Prog2 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ) (n qFuel₂ qPrimR cExec : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
  kiClose2Prefix w slotWords subNumCallers L.subBasePC
    (relocCallDispPC2 L.resumePC R.resumeP) (relocCallDispPC2 L.handlePostPC R.handlePostP)
    (relocCallDispPC2 L.finPC R.finishP) qPrimR cExec subMkRets ++
  kiClose2Tail2 w slotWords j R hr₀ subCodeLen subQRetOff subNumCallers subMkCode n qFuel₂

private theorem kiClose2HandleEntry_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords : ℕ) (j : Fin 8) (hePC doneDefaultPC abortPC : ℕ)
    (hDD : tgtOK doneDefaultPC) (hAb : tgtOK abortPC)
    (hIn : ∀ t, hePC ≤ t → t ≤ hePC + 54 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (kiClose2HandleEntry w slotWords j hePC doneDefaultPC abortPC) := by
  obtain ⟨_, pBk, _⟩ := isProt_ki2_reg (r_A := r_A)
  refine progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ ?_))
  · simp [ProgAllowed, InstrAllowed, regKiFuel, not_isProtectedCapReg_fR, hDD]
  · exact kiKindGuardCode_progAllowed _ abortPC (hePC + 2) hAb
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · exact loadGQWordsAtStageBankCode_progAllowed w j (hePC + 13) (fun t h1 h2 => hIn t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, regKiSavePh, not_isProtectedCapReg_fR, pBk]

/-- Shared 2-block `CapMode.twoSum` query-bound prefix for `kiClose2Prog1` and `kiClose2Prog2`. -/
private theorem kiClose2Prefix_queryBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r_A w slotWords : ℕ} (subCodeLen subNumCallers subBasePC t0 t1 t2 : ℕ)
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (rest : RAMProgram (linkRegs rChain r_A))
    (qPrimR cExec T : ℕ) (hw : 1 ≤ w) (cls : Fin 2)
    (snap : RAMSnapshot (linkRegs rChain r_A)) (bs : List Bool)
    (hSubGe : ki2Base subNumCallers ≤ subBasePC)
    (ht0 : ki2Base subNumCallers ≤ t0) (ht1 : ki2Base subNumCallers ≤ t1) (ht2 : ki2Base subNumCallers ≤ t2)
    (hRest : let tgtOK := ValidCapTarget 6 (queryDispatchLen .twoSum)
               [8, 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82]
             (∀ t, ki2Base subNumCallers ≤ t → tgtOK t) →
             tgtOK (ki2Base subNumCallers + 81) →
             tgtOK (hubStripFalseEntryPC (8 + queryDispatchLen .twoSum)) →
             tgtOK (8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers)) →
             ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK rest) :
    IsQueryBoundP
      (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none
        (kiClose2Prefix w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets ++ rest)
        T snap bs)
      (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
      ((![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := by
  let d := queryDispatchLen .twoSum
  let d₀ := 8; let afterD0 := 8 + d
  let rCallPC := afterD0 + (448 + 2 * subNumCallers); let rPrimShlPC := rCallPC + 2
  let d₁ := rCallPC + 82; let afterD1 := ki2Base subNumCallers
  let abortPC := afterD1 + 81; let bootPC := afterD1 + 85
  let tgtOK := ValidCapTarget 6 d [d₀, d₁]
  have hTgtGeD1 : ∀ t, afterD1 ≤ t → tgtOK t := fun t ht =>
    ⟨by dsimp [afterD1, ki2Base] at ht ⊢; omega, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> (dsimp [d, d₀, d₁, rCallPC, afterD0, afterD1, ki2Base] at ht ⊢; omega)⟩
  have hTgtIn1 : ∀ t, afterD0 ≤ t → t ≤ d₁ → tgtOK t := fun t h1 h2 =>
    ⟨by omega, fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega⟩
  have hTgtD0 : tgtOK d₀ :=
    ⟨by omega, fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega⟩
  have hTgtAb : tgtOK abortPC := hTgtGeD1 _ (by omega)
  have hTgtMid : tgtOK (hubStripFalseEntryPC afterD0) :=
    hTgtIn1 _ (by unfold hubStripFalseEntryPC; omega) (by unfold hubStripFalseEntryPC; omega)
  have hTgtRCall : tgtOK rCallPC := hTgtIn1 _ (by omega) (by omega)
  obtain ⟨pW, _, _, _, _, _, pT1, pT2, _⟩ := isProt_ki2_reg (r_A := r_A)
  let seg0 : RAMProgram (linkRegs rChain r_A) := [ .const regW w, .jump bootPC ]
  let seg1 : RAMProgram (linkRegs rChain r_A) :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) d₀ afterD0 (subMkRets subBasePC) abortPC ++
    ki2RouterCode abortPC ++ fastShiftLeft1Code (hubBuf1Addr w) rPrimShlPC ++
    [ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ]
  let seg2 : RAMProgram (linkRegs rChain r_A) :=
    fastShiftRight1Code (hubBuf2Addr w) afterD1 ++
    [ .branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1, .jump t2 ] ++
    kiAbortCode w slotWords 1 ++ rest
  have hReassoc : kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets ++ rest =
      constBootHeader w (qPrimR + cExec) cExec 0 0 ++ seg0 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀ ++ seg1 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₁ ++ seg2 := by
    simp only [kiClose2Prefix, seg0, seg1, seg2, List.append_assoc]; rfl
  rw [hReassoc]
  have hAllow0 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK seg0 := by
    simp [seg0, ProgAllowed, InstrAllowed, pW, hTgtGeD1 bootPC (by omega)]
  have hAllow1 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK seg1 :=
    progAllowed_append (progAllowed_append (progAllowed_append
      (primHubTailCode_progAllowed hrChain (hubBuf1Addr w) (hubBuf2Addr w) d₀ afterD0
        (subMkRets subBasePC) abortPC hTgtD0 hTgtAb (fun t h1 h2 => hTgtIn1 t h1 (by omega))
        (fun t ht => hTgtGeD1 t (le_trans hSubGe (hRetBounds subBasePC t ht).1)))
      (ki2RouterCode_progAllowed abortPC hTgtAb))
      (fastShiftLeft1Code_progAllowed (hubBuf1Addr w) rPrimShlPC
        (hTgtIn1 _ (by omega) (by omega)) (hTgtIn1 _ (by omega) (by omega))
        (hTgtIn1 _ (by omega) (by omega)) (hTgtIn1 _ (by omega) (by omega))))
      (by simp [ProgAllowed, InstrAllowed, pT1, pT2])
  have hAllow2 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK seg2 :=
    progAllowed_append (progAllowed_append (progAllowed_append
      (fastShiftRight1Code_progAllowed (hubBuf2Addr w) afterD1
        (hTgtGeD1 _ (by omega)) (hTgtGeD1 _ (by omega)) (hTgtGeD1 _ (by omega))
        (hTgtGeD1 _ (by omega)) (hTgtGeD1 _ (by omega)))
      (by simp [ProgAllowed, InstrAllowed, hTgtGeD1 t0 ht0, hTgtGeD1 t1 ht1, hTgtGeD1 t2 ht2]))
      (kiAbortCode_progAllowed w slotWords 1))
      (hRest hTgtGeD1 hTgtAb hTgtMid hTgtRCall)
  have hd0 : 6 + seg0.length = d₀ := rfl
  have hd1 : d₀ + d + seg1.length = d₁ := by
    simp [seg1, primHubTailCode_length, hRetLen, d₀, d₁, rCallPC, afterD0, d]; omega
  have hMain := twoBlock_isQueryBoundP_twoSum_anySnap primSpec (sessPrimSpec ℓ Pt)
    (r_R := rChain) (r_A := r_A) (w := w) (cap0 := qPrimR + cExec) (cap1 := cExec)
    (abortPC := abortPC) (T := T) (seg0 := seg0) (seg1 := seg1) (seg2 := seg2) hw cls snap bs
  dsimp only at hMain; rw [hd0, hd1] at hMain
  exact hMain (by dsimp [d, d₁, rCallPC, afterD0, abortPC, afterD1, ki2Base]; omega) hAllow0 hAllow1 hAllow2

/-- Unconditional syntactic 2-class `IsQueryBoundP` for Stage-1 `kiClose2Prog1`. -/
theorem kiClose2Prog1_queryBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r_A w slotWords : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubAllow : ∀ {tgtOK : ℕ → Prop} (b q h m f : ℕ),
      tgtOK q → tgtOK h → tgtOK m → tgtOK f → (∀ t, b ≤ t → tgtOK t) →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (subMkCode b q h m f))
    (n qFuel₁ cnt0 cnt1 qPrimR cExec T : ℕ)
    (hw : 1 ≤ w) (cls : Fin 2) (bs : List Bool) :
    IsQueryBoundP
      (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none
        (kiClose2Prog1 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
          subMkCode subMkRets n qFuel₁ cnt0 cnt1 qPrimR cExec)
        T (RAMSnapshot.empty (linkRegs rChain r_A)) bs)
      (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
      ((![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := by
  let L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
  refine kiClose2Prefix_queryBound subCodeLen subNumCallers L.subBasePC
    (relocCallDispPC2 L.initPC R.initP) (relocCallDispPC2 L.handlePrePC R.handlePreP)
    (relocCallDispPC2 L.chDonePC R.chDoneP) subMkRets hRetLen hRetBounds _ qPrimR cExec T hw cls _ bs
    (by dsimp [L]; omega)
    (le_trans (by dsimp [L]; omega) (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.initPC R.initP).1)
    (le_trans (by dsimp [L]; omega) (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePrePC R.handlePreP).1)
    (le_trans (by dsimp [L]; omega) (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.chDonePC R.chDoneP).1)
    fun hT1 hTgtAb hTgtMid hTgtRCall => ?_
  obtain ⟨_, pBk, _⟩ := isProt_ki2_reg (r_A := r_A)
  have pSB : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  refine progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_
    (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_
      (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_
        (progAllowed_append ?_ ?_))))))))))))
  · exact ki2Boot1Code_progAllowed w j qFuel₁ cnt0 cnt1 qPrimR L.initPC L.bootPC
      (hT1 _ (by dsimp [L]; omega)) (fun t h1 _ => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · exact hSubAllow L.subBasePC L.handlePreEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0)
      L.abortPC (hT1 _ (by dsimp [L]; omega)) (hT1 _ (by dsimp [L]; omega)) hTgtMid hTgtAb
      (fun t h1 => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · exact relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.initPC L.rCallPC L.initExitPC L.abortPC R.initP hTgtRCall
      (hT1 _ (by dsimp [L]; omega)) hTgtAb (fun t h1 => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · simp [ProgAllowed, InstrAllowed]; exact hT1 _ (by omega)
  · exact kiClose2HandleEntry_progAllowed w slotWords j L.handlePreEntryPC L.doneDefaultPC L.abortPC
      (hT1 _ (by dsimp [L]; omega)) hTgtAb (fun t h1 _ => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · exact relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.handlePrePC L.rCallPC L.handlePreExitPC L.abortPC R.handlePreP hTgtRCall
      (hT1 _ (by dsimp [L]; omega)) hTgtAb (fun t h1 => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · exact ki2PreExitCode_progAllowed w slotWords n L.abortPC (L.subBasePC + subQRetOff)
      L.handlePreExitPC hTgtAb (hT1 _ (by dsimp [L]; omega)) (fun t h1 _ => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · exact extractBoolBitCode_progAllowed (sBit j) L.doneEntryPC (by simp [pSB]) (hT1 _ (by dsimp [L]; omega))
  · simp [ProgAllowed, InstrAllowed]; exact hT1 _ (by omega)
  · simp [ProgAllowed, InstrAllowed, pSB]
  · exact loadBoolForStageCode_progAllowed w j
  · simp [ProgAllowed, InstrAllowed, regKiSavePh, not_isProtectedCapReg_fR, pBk]
  · exact relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.chDonePC L.rCallPC L.chDoneExitPC L.abortPC R.chDoneP hTgtRCall
      (hT1 _ (by dsimp [L]; omega)) hTgtAb (fun t h1 => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · simp [ProgAllowed, InstrAllowed, regKiMode, not_isProtectedCapReg_fR]

/-- Unconditional syntactic 2-class `IsQueryBoundP` for Stage-2 `kiClose2Prog2` starting from an
**arbitrary** `RAMSnapshot` `snap`. -/
theorem kiClose2Prog2_queryBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r_A w slotWords : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubAllow : ∀ {tgtOK : ℕ → Prop} (b q h m f : ℕ),
      tgtOK q → tgtOK h → tgtOK m → tgtOK f → (∀ t, b ≤ t → tgtOK t) →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (subMkCode b q h m f))
    (n qFuel₂ qPrimR cExec T : ℕ)
    (hw : 1 ≤ w) (cls : Fin 2) (snap : RAMSnapshot (linkRegs rChain r_A)) (bs : List Bool) :
    IsQueryBoundP
      (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none
        (kiClose2Prog2 w slotWords j R hr₀ subCodeLen subQRetOff subNumCallers
          subMkCode subMkRets n qFuel₂ qPrimR cExec)
        T snap bs)
      (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
      ((![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := by
  let L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
  refine kiClose2Prefix_queryBound subCodeLen subNumCallers L.subBasePC
    (relocCallDispPC2 L.resumePC R.resumeP) (relocCallDispPC2 L.handlePostPC R.handlePostP)
    (relocCallDispPC2 L.finPC R.finishP) subMkRets hRetLen hRetBounds _ qPrimR cExec T hw cls snap bs
    (by dsimp [L]; omega)
    (le_trans (by dsimp [L]; omega) (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.resumePC R.resumeP).1)
    (le_trans (by dsimp [L]; omega) (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePostPC R.handlePostP).1)
    (le_trans (by dsimp [L]; omega) (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.finPC R.finishP).1)
    fun hT1 hTgtAb hTgtMid hTgtRCall => ?_
  obtain ⟨_, _, _, _, _, _, pT1, _⟩ := isProt_ki2_reg (r_A := r_A)
  have pSB : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  refine progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_
    (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_
      (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ (progAllowed_append ?_ ?_)))))))))))
  · exact ki2Boot2Code_progAllowed w slotWords j qFuel₂ L.loadFinPC L.abortPC L.bootPC
      (hT1 _ (by dsimp [L]; omega)) hTgtAb (fun t h1 _ => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · exact relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.resumePC L.rCallPC L.resumeExitPC L.abortPC R.resumeP hTgtRCall
      (hT1 _ (by dsimp [L]; omega)) hTgtAb (fun t h1 => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · simp [ProgAllowed, InstrAllowed, pT1, hTgtAb]; exact hT1 _ (by omega)
  · exact hSubAllow L.subBasePC L.handlePostEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0)
      L.abortPC (hT1 _ (by dsimp [L]; omega)) (hT1 _ (by dsimp [L]; omega)) hTgtMid hTgtAb
      (fun t h1 => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · exact kiClose2HandleEntry_progAllowed w slotWords j L.handlePostEntryPC L.doneDefaultPC L.abortPC
      (hT1 _ (by dsimp [L]; omega)) hTgtAb (fun t h1 _ => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · exact relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.handlePostPC L.rCallPC L.handlePostExitPC L.abortPC R.handlePostP hTgtRCall
      (hT1 _ (by dsimp [L]; omega)) hTgtAb (fun t h1 => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · simp [ProgAllowed, InstrAllowed, pT1, hTgtAb]; exact hT1 _ (by omega)
  · exact extractBoolBitCode_progAllowed (sBit j) L.doneEntryPC (by simp [pSB]) (hT1 _ (by dsimp [L]; omega))
  · simp [ProgAllowed, InstrAllowed]; exact hT1 _ (by omega)
  · simp [ProgAllowed, InstrAllowed, pSB]
  · exact ki2LoadFinCode_progAllowed w slotWords j L.loadFinPC (fun t h1 _ => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · exact relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP hTgtRCall
      (hT1 _ (by dsimp [L]; omega)) hTgtAb (fun t h1 => hT1 t (by dsimp [L] at h1 ⊢; omega))
  · simp [ProgAllowed, InstrAllowed]

private theorem ki2_bits_append {r : ℕ} {p q : RAMProgram r} {a b : ℕ}
    (hp : (p.map ramInstrBits).sum ≤ a) (hq : (q.map ramInstrBits).sum ≤ b) :
    ((p ++ q).map ramInstrBits).sum ≤ a + b := by
  rw [List.map_append, List.sum_append]; exact Nat.add_le_add hp hq

private theorem ki2_bits_reloc {r_A w slotWords r₀ : ℕ} {hr₀ : r₀ ≤ 256}
    (G_geom : BankGeom w slotWords) (j : Fin 8) (basePC rCallPC exitPC abortPC : ℕ)
    (p₀ : RAMProgram r₀)
    (hEnd : basePC + stageUnitLen2 r_A j hr₀ p₀ < immCapC)
    (hRC : rCallPC < immCapC) (hEx : exitPC < immCapC) (hAb : abortPC < immCapC) :
    ((relocCallUnit2 (r_A := r_A) (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      basePC rCallPC exitPC abortPC p₀).map ramInstrBits).sum ≤ relocPhaseBitsTight p₀ := by
  obtain ⟨_, hBankLt, hBszLt, _⟩ := ki_geom_immCapC G_geom j
  exact relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) regBank
    (stageBank w j) (bankSz w) basePC rCallPC exitPC abortPC p₀
    (fun _ => regSmall_fR_chain _) (regSmall_sys _) hBankLt hBszLt
    (by rw [relocCallUnit2_regBank_length j hr₀]; exact hEnd) hRC hEx hAb

private theorem kiClose2Prefix_length {r_A : ℕ} (w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers) :
    (kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets).length =
      649 + 2 * subNumCallers := by
  have hDispLen : queryDispatchLen .twoSum = 13 := rfl
  simp only [kiClose2Prefix, List.length_append, constBootHeader_length, queryDispatchCode_length,
    hDispLen, primHubTailCode_length, hRetLen, ki2RouterCode_length, fastShiftLeft1Code_length,
    fastShiftRight1Code_length, kiAbortCode_length, List.length_cons, List.length_nil]
  omega

/-- Shared prefix instruction-bit bound for `kiClose2Prog1` and `kiClose2Prog2`. -/
private theorem kiClose2Prefix_bits {r_A w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (subCodeLen subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ)
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubCLen : subNumCallers < 2 ^ 64)
    (hSubEnd : subBasePC + subCodeLen < immCapC)
    (ht0 : t0 < immCapC) (ht1 : t1 < immCapC) (ht2 : t2 < immCapC)
    (hBoot : ki2Base subNumCallers + 85 < immCapC) :
    ((kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets).map
      ramInstrBits).sum ≤ 500 * (649 + 2 * subNumCallers) := by
  have hw192 := G_geom.hw_hi
  obtain ⟨_, _, _, hBuf1Lt, hBuf2Lt, _, _, _⟩ := ki_geom_immCapC G_geom j
  have hBoot' := hBoot
  unfold ki2Base at hBoot'
  have hSmall : ProgSmallC (kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets) := by
    refine progSmallC_append ?_ (progSmallC_append ?_ (progSmallC_append ?_ (progSmallC_append ?_
      (progSmallC_append ?_ (progSmallC_append ?_ (progSmallC_append ?_ (progSmallC_append ?_
        (progSmallC_append ?_ (progSmallC_append ?_ ?_)))))))))
    · exact constBootHeader_progSmallC hw192
    · simp [ProgSmallC, InstrSmallC, regSmall_sys, show w < immCapC by unfold immCapC; omega, hBoot]
    · exact queryDispatchCode_progSmallC (w := w) (n_q := 2 ^ w - 1) .twoSum regALen regOutLen _ 8
        hw192 (regSmall_sys _) (regSmall_sys _) (by omega) (by unfold immCapC; decide)
    · exact primHubTailCode_progSmallC hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 _
        (subMkRets subBasePC) _ hBuf1Lt hBuf2Lt (by unfold immCapC; decide) (by omega) (by omega)
        (by rw [hRetLen]; exact hSubCLen) (fun t ht => lt_of_le_of_lt (hRetBounds subBasePC t ht).2 hSubEnd)
    · exact ki2RouterCode_progSmallC (by omega)
    · exact fastShiftLeft1Code_progSmallC hBuf1Lt (by omega)
    · simp [ProgSmallC, InstrSmallC, regSmall_sys, hBuf1Lt, hBuf2Lt]
    · exact queryDispatchCode_progSmallC (w := w) (n_q := 2 ^ w - 1) .twoSum regALen regOutLen _ _
        hw192 (regSmall_sys _) (regSmall_sys _) (by omega) (by omega)
    · exact fastShiftRight1Code_progSmallC hBuf2Lt (by omega)
    · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, ht0, ht1, ht2]
    · exact kiAbortCode_progSmallC G_geom (immCapC_lt_small (by omega : 1 ≤ 3))
  simpa only [kiClose2Prefix_length w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets hRetLen] using
    ramInstrBits_sum_le_of_progSmallC hSmall

private theorem kiClose2HandleEntry_bits {r_A w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hePC doneDefaultPC abortPC : ℕ) (hDD : doneDefaultPC < immCapC) (hAb : abortPC < immCapC)
    (hHE : hePC + 54 < immCapC) :
    ((kiClose2HandleEntry (r_A := r_A) w slotWords j hePC doneDefaultPC abortPC).map ramInstrBits).sum ≤ 500 * 54 := by
  obtain ⟨_, hBankLt, _, _, _, hGQSlotLt, _, _⟩ := ki_geom_immCapC G_geom j
  have hS : ProgSmallC (kiClose2HandleEntry (r_A := r_A) w slotWords j hePC doneDefaultPC abortPC) :=
    progSmallC_append (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiFuel, hDD])
      (progSmallC_append (kiKindGuardCode_progSmallC hGQSlotLt hAb (by omega))
        (progSmallC_append (loadGQWordsAtStageBankCode_progSmallC j (hePC + 13) G_geom (by omega))
          (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hBankLt,
                immCapC_lt_small (by omega : 1 ≤ 3)])))
  simpa only [kiClose2HandleEntry_length] using ramInstrBits_sum_le_of_progSmallC hS

/-- Shared `ramProgramBits` assembly from prefix + tail bit-sum and total-length bounds. -/
private theorem kiClose2_ramProgramBits_of_tail {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) (subCodeLen subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ)
    (subMkRets : ℕ → List ℕ) (tail : RAMProgram (linkRegs rChain r_A)) (tailBitsBound : ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubCLen : subNumCallers < 2 ^ 64)
    (hSubEnd : subBasePC + subCodeLen < immCapC)
    (ht0 : t0 < immCapC) (ht1 : t1 < immCapC) (ht2 : t2 < immCapC)
    (hBoot : ki2Base subNumCallers + 85 < immCapC)
    (hTailBits : (tail.map ramInstrBits).sum ≤ tailBitsBound)
    (hTotalLen : 649 + 2 * subNumCallers + tail.length < 2 ^ 195) :
    ramProgramBits (kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets ++ tail) ≤
      natFieldBits r_A + tailBitsBound + 1000 * subNumCallers + 325000 := by
  have hPre := kiClose2Prefix_bits (r_A := r_A) j G_geom subCodeLen subNumCallers subBasePC t0 t1 t2
    qPrimR cExec subMkRets hRetLen hRetBounds hSubCLen hSubEnd ht0 ht1 ht2 hBoot
  have hSum := ki2_bits_append hPre hTailBits
  have hPLenLt : (kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets ++ tail).length < 2 ^ 195 := by
    rw [List.length_append, kiClose2Prefix_length w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets hRetLen]
    exact hTotalLen
  have hRegB := natFieldBits_linkRegs_rChain_le r_A
  have hLenB := le_trans (natFieldBits_le_of_lt_pow (k := 195) hPLenLt) (by decide : 2 * 195 + 2 ≤ 392)
  unfold ramProgramBits; clear * - hRegB hLenB hSum; omega

/-- Tight linear description-size bound for Stage-1 `kiClose2Prog1`. -/
theorem kiClose2Prog1_ramProgramBits_le {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subEntryOff subQRetOff subNumCallers subInstrBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (hSubEntry : subEntryOff ≤ subCodeLen) (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + subCodeLen + 10 < immCapC →
      qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
      ((subMkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ subInstrBitsBound)
    {n qFuel₁ cnt0 cnt1 qPrimR cExec : ℕ}
    (hn : n < immCapC) (hQF : qFuel₁ < immCapC) (hC0 : cnt0 < immCapC) (hC1 : cnt1 < immCapC)
    (hQP : qPrimR < immCapC) (hSubCLen : subNumCallers < 2 ^ 64)
    (hEnd1 : 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82 +
      queryDispatchLen .twoSum + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
      stageUnitLen2 r_A j hr₀ R.handlePreP + 127 + stageUnitLen2 r_A j hr₀ R.chDoneP + 20 < immCapC) :
    ramProgramBits (kiClose2Prog1 (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff
      subQRetOff subNumCallers subMkCode subMkRets n qFuel₁ cnt0 cnt1 qPrimR cExec) ≤
      natFieldBits r_A + subInstrBitsBound +
        (relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handlePreP +
          relocPhaseBitsTight R.chDoneP) +
        1000 * subNumCallers + 440000 := by
  let L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
  obtain ⟨_, hBankLt, _⟩ := ki_geom_immCapC G_geom j
  have hLt : ∀ x, x ≤ ki2Base subNumCallers + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
      stageUnitLen2 r_A j hr₀ R.handlePreP + 127 + stageUnitLen2 r_A j hr₀ R.chDoneP + 20 →
      x < immCapC := fun _ hx => lt_of_le_of_lt hx hEnd1
  have hAb := hLt L.abortPC (by dsimp [L]; omega)
  have hRC := hLt L.rCallPC (by dsimp [L, ki2Base]; omega)
  have hTailBits : ((kiClose2Tail1 (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff
      subNumCallers subMkCode n qFuel₁ cnt0 cnt1 qPrimR).map ramInstrBits).sum ≤
      500 * 28 + (subInstrBitsBound + (relocPhaseBitsTight R.initP + (500 * 1 + (500 * 54 +
        (relocPhaseBitsTight R.handlePreP + (500 * 113 + (500 * 5 + (500 * 1 + (500 * 1 +
          (500 * 4 + (500 * 2 + (relocPhaseBitsTight R.chDoneP + 500 * 2)))))))))))) := by
    refine ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append ?_
      (ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append ?_
        (ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append ?_
          (ki2_bits_append ?_ ?_))))))))))))
    · simpa only [ki2Boot1Code_length] using ramInstrBits_sum_le_of_progSmallC
        (ki2Boot1Code_progSmallC G_geom j hQF hC0 hC1 hQP (hLt _ (by omega)) (hLt _ (by omega)))
    · exact hSubBits L.subBasePC L.handlePreEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0) L.abortPC
        (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega))
        (hLt _ (by unfold hubStripFalseEntryPC; dsimp [L, ki2Base]; omega)) hAb
    · exact ki2_bits_reloc G_geom j L.initPC L.rCallPC L.initExitPC L.abortPC R.initP
        (hLt _ (by dsimp [L]; omega)) hRC (hLt _ (by dsimp [L]; omega)) hAb
    · exact ramInstrBits_sum_le_of_progSmallC (by simp [ProgSmallC, InstrSmallC]; exact hLt _ (by omega))
    · exact kiClose2HandleEntry_bits j G_geom L.handlePreEntryPC L.doneDefaultPC L.abortPC
        (hLt _ (by dsimp [L]; omega)) hAb (hLt _ (by dsimp [L]; omega))
    · exact ki2_bits_reloc G_geom j L.handlePrePC L.rCallPC L.handlePreExitPC L.abortPC R.handlePreP
        (hLt _ (by dsimp [L]; omega)) hRC (hLt _ (by dsimp [L]; omega)) hAb
    · simpa only [ki2PreExitCode_length] using ramInstrBits_sum_le_of_progSmallC
        (ki2PreExitCode_progSmallC G_geom hn hAb (hLt _ (by omega)) (hLt _ (by omega)))
    · simpa only [extractBoolBitCode_length] using ramInstrBits_sum_le_of_progSmallC
        (extractBoolBitCode_progSmallC (sBit j) L.doneEntryPC (regSmall_fR_chain _) (hLt _ (by dsimp [L]; omega)))
    · exact ramInstrBits_sum_le_of_progSmallC (by simp [ProgSmallC, InstrSmallC]; exact hLt _ (by omega))
    · exact ramInstrBits_sum_le_of_progSmallC (by simp [ProgSmallC, InstrSmallC, sBit, regSmall_fR_chain, immCapC_lt_small (by omega : 0 ≤ 3)])
    · simpa only [loadBoolForStageCode_length] using ramInstrBits_sum_le_of_progSmallC (loadBoolForStageCode_progSmallC j G_geom)
    · exact ramInstrBits_sum_le_of_progSmallC (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hBankLt, immCapC_lt_small (by omega : 2 ≤ 3)])
    · exact ki2_bits_reloc G_geom j L.chDonePC L.rCallPC L.chDoneExitPC L.abortPC R.chDoneP
        (hLt _ (by dsimp [L]; omega)) hRC (hLt _ (by dsimp [L]; omega)) hAb
    · exact ramInstrBits_sum_le_of_progSmallC (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiMode, immCapC_lt_small (by omega : 0 ≤ 3)])
  have hTailLen : (kiClose2Tail1 (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff
      subNumCallers subMkCode n qFuel₁ cnt0 cnt1 qPrimR).length =
      211 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + stageUnitLen2 r_A j hr₀ R.handlePreP +
        stageUnitLen2 r_A j hr₀ R.chDoneP := by
    simp only [kiClose2Tail1, List.length_append, ki2Boot1Code_length, hSubLen,
      relocCallUnit2_regBank_length j hr₀, kiClose2HandleEntry_length, ki2PreExitCode_length,
      extractBoolBitCode_length, loadBoolForStageCode_length, List.length_cons, List.length_nil]
    omega
  have hDispLen : queryDispatchLen .twoSum = 13 := rfl
  have hMain := kiClose2_ramProgramBits_of_tail j G_geom subCodeLen subNumCallers L.subBasePC
    (relocCallDispPC2 L.initPC R.initP) (relocCallDispPC2 L.handlePrePC R.handlePreP)
    (relocCallDispPC2 L.chDonePC R.chDoneP) qPrimR cExec subMkRets _ _ hRetLen hRetBounds hSubCLen
    (hLt _ (by dsimp [L]; omega))
    (lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.initPC R.initP).2 (hLt _ (by dsimp [L]; omega)))
    (lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePrePC R.handlePreP).2 (hLt _ (by dsimp [L]; omega)))
    (lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.chDonePC R.chDoneP).2 (hLt _ (by dsimp [L]; omega)))
    (hLt _ (by omega)) hTailBits
    (by rw [hTailLen]; unfold immCapC at hEnd1; rw [hDispLen] at hEnd1; omega)
  exact le_trans hMain (by omega)

/-- Tight linear description-size bound for Stage-2 `kiClose2Prog2`. -/
theorem kiClose2Prog2_ramProgramBits_le {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subQRetOff subNumCallers subInstrBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + subCodeLen + 10 < immCapC →
      qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
      ((subMkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ subInstrBitsBound)
    {n qFuel₂ qPrimR cExec : ℕ}
    (hn : n < immCapC) (hQF : qFuel₂ < immCapC) (hSubCLen : subNumCallers < 2 ^ 64)
    (hEnd2 : 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82 +
      queryDispatchLen .twoSum + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
      stageUnitLen2 r_A j hr₀ R.handlePostP + 98 + stageUnitLen2 r_A j hr₀ R.finishP + 20 < immCapC) :
    ramProgramBits (kiClose2Prog2 (r_A := r_A) w slotWords j R hr₀ subCodeLen subQRetOff
      subNumCallers subMkCode subMkRets n qFuel₂ qPrimR cExec) ≤
      natFieldBits r_A + subInstrBitsBound +
        (relocPhaseBitsTight R.resumeP + relocPhaseBitsTight R.handlePostP +
          relocPhaseBitsTight R.finishP) +
        1000 * subNumCallers + 455000 := by
  let L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
  have hLt : ∀ x, x ≤ ki2Base subNumCallers + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
      stageUnitLen2 r_A j hr₀ R.handlePostP + 98 + stageUnitLen2 r_A j hr₀ R.finishP + 20 →
      x < immCapC := fun _ hx => lt_of_le_of_lt hx hEnd2
  have hAb := hLt L.abortPC (by dsimp [L]; omega)
  have hRC := hLt L.rCallPC (by dsimp [L, ki2Base]; omega)
  have hResExB : (([ .const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC,
      .jump (L.subBasePC + subQRetOff) ] : RAMProgram (linkRegs rChain r_A)).map ramInstrBits).sum ≤ 500 * 3 :=
    ramInstrBits_sum_le_of_progSmallC (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hn, hAb, hLt (L.subBasePC + subQRetOff) (by dsimp [L]; omega)])
  have hTailBits : ((kiClose2Tail2 (r_A := r_A) w slotWords j R hr₀ subCodeLen subQRetOff
      subNumCallers subMkCode n qFuel₂).map ramInstrBits).sum ≤
      500 * 45 + (relocPhaseBitsTight R.resumeP + (500 * 3 + (subInstrBitsBound + (500 * 54 +
        (relocPhaseBitsTight R.handlePostP + (500 * 3 + (500 * 5 + (500 * 1 + (500 * 1 +
          (500 * 88 + (relocPhaseBitsTight R.finishP + 500 * 1))))))))))) := by
    refine ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append hResExB (ki2_bits_append ?_
      (ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append hResExB (ki2_bits_append ?_
        (ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append ?_ (ki2_bits_append ?_ ?_)))))))))))
    · simpa only [ki2Boot2Code_length] using ramInstrBits_sum_le_of_progSmallC
        (ki2Boot2Code_progSmallC G_geom j hQF (hLt _ (by omega)) hAb (hLt _ (by omega)))
    · exact ki2_bits_reloc G_geom j L.resumePC L.rCallPC L.resumeExitPC L.abortPC R.resumeP
        (hLt _ (by dsimp [L]; omega)) hRC (hLt _ (by dsimp [L]; omega)) hAb
    · exact hSubBits L.subBasePC L.handlePostEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0) L.abortPC
        (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega))
        (hLt _ (by unfold hubStripFalseEntryPC; dsimp [L, ki2Base]; omega)) hAb
    · exact kiClose2HandleEntry_bits j G_geom L.handlePostEntryPC L.doneDefaultPC L.abortPC
        (hLt _ (by dsimp [L]; omega)) hAb (hLt _ (by dsimp [L]; omega))
    · exact ki2_bits_reloc G_geom j L.handlePostPC L.rCallPC L.handlePostExitPC L.abortPC R.handlePostP
        (hLt _ (by dsimp [L]; omega)) hRC (hLt _ (by dsimp [L]; omega)) hAb
    · simpa only [extractBoolBitCode_length] using ramInstrBits_sum_le_of_progSmallC
        (extractBoolBitCode_progSmallC (sBit j) L.doneEntryPC (regSmall_fR_chain _) (hLt _ (by dsimp [L]; omega)))
    · exact ramInstrBits_sum_le_of_progSmallC (by simp [ProgSmallC, InstrSmallC]; exact hLt _ (by omega))
    · exact ramInstrBits_sum_le_of_progSmallC (by simp [ProgSmallC, InstrSmallC, sBit, regSmall_fR_chain, immCapC_lt_small (by omega : 0 ≤ 3)])
    · simpa only [ki2LoadFinCode_length] using ramInstrBits_sum_le_of_progSmallC
        (ki2LoadFinCode_progSmallC G_geom j (hLt _ (by omega)))
    · exact ki2_bits_reloc G_geom j L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP
        (hLt _ (by dsimp [L]; omega)) hRC (hLt _ (by dsimp [L]; omega)) hAb
    · exact ramInstrBits_sum_le_of_progSmallC (by simp [ProgSmallC, InstrSmallC, regSmall_sys])
  have hTailLen : (kiClose2Tail2 (r_A := r_A) w slotWords j R hr₀ subCodeLen subQRetOff
      subNumCallers subMkCode n qFuel₂).length =
      201 + subCodeLen + stageUnitLen2 r_A j hr₀ R.resumeP + stageUnitLen2 r_A j hr₀ R.handlePostP +
        stageUnitLen2 r_A j hr₀ R.finishP := by
    simp only [kiClose2Tail2, List.length_append, ki2Boot2Code_length,
      relocCallUnit2_regBank_length j hr₀, hSubLen, kiClose2HandleEntry_length,
      extractBoolBitCode_length, ki2LoadFinCode_length, List.length_cons, List.length_nil]
    omega
  have hDispLen : queryDispatchLen .twoSum = 13 := rfl
  have hMain := kiClose2_ramProgramBits_of_tail j G_geom subCodeLen subNumCallers L.subBasePC
    (relocCallDispPC2 L.resumePC R.resumeP) (relocCallDispPC2 L.handlePostPC R.handlePostP)
    (relocCallDispPC2 L.finPC R.finishP) qPrimR cExec subMkRets _ _ hRetLen hRetBounds hSubCLen
    (hLt _ (by dsimp [L]; omega))
    (lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.resumePC R.resumeP).2 (hLt _ (by dsimp [L]; omega)))
    (lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePostPC R.handlePostP).2 (hLt _ (by dsimp [L]; omega)))
    (lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.finPC R.finishP).2 (hLt _ (by dsimp [L]; omega)))
    (hLt _ (by omega)) hTailBits
    (by rw [hTailLen]; unfold immCapC at hEnd2; rw [hDispLen] at hEnd2; omega)
  exact le_trans hMain (by omega)

/-- Combined tight linear description-size bound for `(kiClose2Prog1, kiClose2Prog2)` + default
outputs (`1 + 1 = 2` bits): ZERO `1024×` blowup on `sub` OR `R`! -/
theorem kiClose2Prog12_ramProgramBits_le {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subEntryOff subQRetOff subNumCallers subInstrBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (hSubEntry : subEntryOff ≤ subCodeLen) (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + subCodeLen + 10 < immCapC →
      qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
      ((subMkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ subInstrBitsBound)
    {n qFuel₁ qFuel₂ cnt0 cnt1 qPrimR cExec : ℕ}
    (hn : n < immCapC) (hQF1 : qFuel₁ < immCapC) (hQF2 : qFuel₂ < immCapC)
    (hC0 : cnt0 < immCapC) (hC1 : cnt1 < immCapC) (hQP : qPrimR < immCapC)
    (hSubCLen : subNumCallers < 2 ^ 64)
    (hEnd1 : 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82 +
      queryDispatchLen .twoSum + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
      stageUnitLen2 r_A j hr₀ R.handlePreP + 127 + stageUnitLen2 r_A j hr₀ R.chDoneP + 20 < immCapC)
    (hEnd2 : 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82 +
      queryDispatchLen .twoSum + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
      stageUnitLen2 r_A j hr₀ R.handlePostP + 98 + stageUnitLen2 r_A j hr₀ R.finishP + 20 < immCapC) :
    ramProgramBits (kiClose2Prog1 (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff
      subQRetOff subNumCallers subMkCode subMkRets n qFuel₁ cnt0 cnt1 qPrimR cExec) +
    ramProgramBits (kiClose2Prog2 (r_A := r_A) w slotWords j R hr₀ subCodeLen subQRetOff
      subNumCallers subMkCode subMkRets n qFuel₂ qPrimR cExec) + 2 ≤
      2 * natFieldBits r_A + 2 * subInstrBitsBound + relocTransducer2BitsTight R +
        2000 * subNumCallers + 900000 := by
  have h1 := kiClose2Prog1_ramProgramBits_le j G_geom R hr₀ subCodeLen subEntryOff subQRetOff
    subNumCallers subInstrBitsBound subMkCode subMkRets hRetLen hRetBounds hSubLen hSubEntry
    hSubQRet hSubBits hn hQF1 hC0 hC1 hQP hSubCLen hEnd1 (cExec := cExec)
  have h2 := kiClose2Prog2_ramProgramBits_le j G_geom R hr₀ subCodeLen subQRetOff subNumCallers
    subInstrBitsBound subMkCode subMkRets hRetLen hRetBounds hSubLen hSubQRet hSubBits hn hQF2
    hSubCLen hEnd2 (qPrimR := qPrimR) (cExec := cExec)
  unfold relocTransducer2BitsTight; omega

private theorem progAt_step {r : ℕ} {p seg rest : RAMProgram r} {a b : ℕ}
    (h : ProgAt p a (seg ++ rest)) (hb : a + seg.length = b) :
    ProgAt p a seg ∧ ProgAt p b rest := by
  obtain ⟨h1, h2⟩ := ProgAt.split_append h; exact ⟨h1, hb ▸ h2⟩

/-- Shared `O(1)`-per-segment left-to-right `ProgAt` extraction for `kiClose2Prefix ++ restSeg`. -/
private theorem kiClose2Prefix_segments {r_A w slotWords : ℕ}
    (subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (restSeg : RAMProgram (linkRegs rChain r_A)) :
    let dPC₀ := 8
    let afterD0 := 8 + queryDispatchLen .twoSum
    let rCallPC := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers)
    let rPrimShlPC := rCallPC + 2
    let dPC₁ := rCallPC + 82
    let afterD1 := ki2Base subNumCallers
    let phaseRetPC := afterD1 + 78
    let abortPC := afterD1 + 81
    let bootPC := afterD1 + 85
    let p := kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets ++ restSeg
    ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec 0 0) ∧
    ProgAt p 6 [ .const regW w, .jump bootPC ] ∧
    ProgAt p dPC₀ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC dPC₀) ∧
    ProgAt p afterD0 (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) dPC₀ afterD0
      (subMkRets subBasePC) abortPC) ∧
    ProgAt p rCallPC (ki2RouterCode abortPC) ∧
    ProgAt p rPrimShlPC (fastShiftLeft1Code (hubBuf1Addr w) rPrimShlPC) ∧
    ProgAt p (rPrimShlPC + 78) [ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ] ∧
    ProgAt p dPC₁ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC dPC₁) ∧
    ProgAt p afterD1 (fastShiftRight1Code (hubBuf2Addr w) afterD1) ∧
    ProgAt p phaseRetPC [ .branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1, .jump t2 ] ∧
    ProgAt p abortPC (kiAbortCode w slotWords 1) ∧
    ProgAt p bootPC restSeg := by
  intro dPC₀ afterD0 rCallPC rPrimShlPC dPC₁ afterD1 phaseRetPC abortPC bootPC p
  have hAll : ProgAt p 0 (kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets ++ restSeg) :=
    fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  obtain ⟨hPref, hRest0⟩ := ProgAt.split_append hAll
  have hDispLen : queryDispatchLen .twoSum = 13 := rfl
  have hRest : ProgAt p bootPC restSeg := by
    rwa [Nat.zero_add, kiClose2Prefix_length w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets hRetLen,
      show 649 + 2 * subNumCallers = bootPC by dsimp [bootPC, afterD1, ki2Base]; rw [hDispLen]; omega] at hRest0
  obtain ⟨hBoot, r0⟩ := progAt_step (b := 6) hPref (by simp only [constBootHeader_length])
  obtain ⟨hSeg0, r1⟩ := progAt_step (b := dPC₀) r0 (by simp only [List.length_cons, List.length_nil, dPC₀])
  obtain ⟨hD0, r2⟩ := progAt_step (b := afterD0) r1 (by simp only [queryDispatchCode_length, dPC₀, afterD0])
  obtain ⟨hHub, r3⟩ := progAt_step (b := rCallPC) r2 (by simp only [primHubTailCode_length, hRetLen, afterD0, rCallPC])
  obtain ⟨hRtr, r4⟩ := progAt_step (b := rPrimShlPC) r3 (by simp only [ki2RouterCode_length, rPrimShlPC])
  obtain ⟨hShl, r5⟩ := progAt_step (b := rPrimShlPC + 78) r4 (by simp only [fastShiftLeft1Code_length])
  obtain ⟨hPrep1, r6⟩ := progAt_step (b := dPC₁) r5 (by simp only [List.length_cons, List.length_nil, dPC₁, rPrimShlPC])
  obtain ⟨hD1, r7⟩ := progAt_step (b := afterD1) r6 (by simp only [queryDispatchCode_length, dPC₁, afterD1, rCallPC, ki2Base])
  obtain ⟨hShr, r8⟩ := progAt_step (b := phaseRetPC) r7 (by simp only [fastShiftRight1Code_length, phaseRetPC])
  obtain ⟨hPh, hAb⟩ := progAt_step (b := abortPC) r8 (by simp only [List.length_cons, List.length_nil, phaseRetPC, abortPC])
  exact ⟨hBoot, hSeg0, hD0, hHub, hRtr, hShl, hPrep1, hD1, hShr, hPh, hAb, hRest⟩

private theorem progAt_handleEntry {r_A w slotWords : ℕ} (j : Fin 8)
    {p : RAMProgram (linkRegs rChain r_A)} (hePC doneDefaultPC abortPC : ℕ)
    (h : ProgAt p hePC (kiClose2HandleEntry w slotWords j hePC doneDefaultPC abortPC)) :
    ProgAt p hePC [ .branch (.eq regKiFuel regZero) doneDefaultPC, .bin .sub regKiFuel regKiFuel regOne ] ∧
    ProgAt p (hePC + 2) (kiKindGuardCode (upGQSlot w slotWords j.val) abortPC (hePC + 2)) ∧
    ProgAt p (hePC + 13) (loadGQWordsAtStageBankCode w j (hePC + 13)) ∧
    ProgAt p (hePC + 52) [ .const regBank (stageBank w j), .const regKiSavePh 1 ] := by
  obtain ⟨hFuel, r1⟩ := progAt_step (b := hePC + 2) h (by simp only [List.length_cons, List.length_nil])
  obtain ⟨hKind, r2⟩ := progAt_step (b := hePC + 13) r1 (by simp only [kiKindGuardCode_length])
  obtain ⟨hLoad, hSet⟩ := progAt_step (b := hePC + 52) r2 (by simp only [loadGQWordsAtStageBankCode_length])
  exact ⟨hFuel, hKind, hLoad, hSet⟩

/-- Segment extraction (`ProgAt`) for every component of Stage-1 `kiClose2Prog1`. -/
theorem kiClose2Prog1_segments {r_A w slotWords : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (n qFuel₁ cnt0 cnt1 qPrimR cExec : ℕ) :
    let L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
    let p := kiClose2Prog1 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode subMkRets n qFuel₁ cnt0 cnt1 qPrimR cExec
    ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec 0 0) ∧
    ProgAt p 6 [ .const regW w, .jump L.bootPC ] ∧
    ProgAt p L.dPC₀ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen L.abortPC L.dPC₀) ∧
    ProgAt p L.afterD0 (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0
      (subMkRets L.subBasePC) L.abortPC) ∧
    ProgAt p L.rCallPC (ki2RouterCode L.abortPC) ∧
    ProgAt p L.rPrimShlPC (fastShiftLeft1Code (hubBuf1Addr w) L.rPrimShlPC) ∧
    ProgAt p (L.rPrimShlPC + 78) [ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ] ∧
    ProgAt p L.dPC₁ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen L.abortPC L.dPC₁) ∧
    ProgAt p L.afterD1 (fastShiftRight1Code (hubBuf2Addr w) L.afterD1) ∧
    ProgAt p L.phaseRetPC [ .branch (.eq regKiSavePh regZero) (relocCallDispPC2 L.initPC R.initP),
      .branch (.eq regKiSavePh regOne) (relocCallDispPC2 L.handlePrePC R.handlePreP),
      .jump (relocCallDispPC2 L.chDonePC R.chDoneP) ] ∧
    ProgAt p L.abortPC (kiAbortCode w slotWords 1) ∧
    ProgAt p L.bootPC (ki2Boot1Code w j qFuel₁ cnt0 cnt1 qPrimR L.initPC L.bootPC) ∧
    ProgAt p L.subBasePC (subMkCode L.subBasePC L.handlePreEntryPC L.doneEntryPC
      (hubStripFalseEntryPC L.afterD0) L.abortPC) ∧
    ProgAt p L.initPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.initPC L.rCallPC L.initExitPC L.abortPC R.initP) ∧
    ProgAt p L.initExitPC [ .jump (L.subBasePC + subEntryOff) ] ∧
    ProgAt p L.handlePreEntryPC [ .branch (.eq regKiFuel regZero) L.doneDefaultPC,
      .bin .sub regKiFuel regKiFuel regOne ] ∧
    ProgAt p (L.handlePreEntryPC + 2) (kiKindGuardCode (upGQSlot w slotWords j.val) L.abortPC
      (L.handlePreEntryPC + 2)) ∧
    ProgAt p (L.handlePreEntryPC + 13) (loadGQWordsAtStageBankCode w j (L.handlePreEntryPC + 13)) ∧
    ProgAt p (L.handlePreEntryPC + 52) [ .const regBank (stageBank w j), .const regKiSavePh 1 ] ∧
    ProgAt p L.handlePrePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.handlePrePC L.rCallPC L.handlePreExitPC L.abortPC R.handlePreP) ∧
    ProgAt p L.handlePreExitPC (ki2PreExitCode w slotWords n L.abortPC (L.subBasePC + subQRetOff)
      L.handlePreExitPC) ∧
    ProgAt p L.doneEntryPC (extractBoolBitCode (sBit j) L.doneEntryPC) ∧
    ProgAt p (L.doneEntryPC + 5) [ .jump L.loadCDPC ] ∧
    ProgAt p L.doneDefaultPC [ .const (sBit j) 0 ] ∧
    ProgAt p L.loadCDPC (loadBoolForStageCode w j) ∧
    ProgAt p (L.loadCDPC + 4) [ .const regBank (stageBank w j), .const regKiSavePh 2 ] ∧
    ProgAt p L.chDonePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.chDonePC L.rCallPC L.chDoneExitPC L.abortPC R.chDoneP) ∧
    ProgAt p L.chDoneExitPC [ .const regKiMode 0, .halt regAPtr regALen ] := by
  intro L p
  obtain ⟨hBoot, hSeg0, hD0, hHub, hRtr, hShl, hPrep1, hD1, hShr, hPhRet, hAb, r0⟩ :=
    kiClose2Prefix_segments (r_A := r_A) (w := w) (slotWords := slotWords)
      subNumCallers L.subBasePC (relocCallDispPC2 L.initPC R.initP)
      (relocCallDispPC2 L.handlePrePC R.handlePreP) (relocCallDispPC2 L.chDonePC R.chDoneP)
      qPrimR cExec subMkRets hRetLen
      (kiClose2Tail1 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers subMkCode n qFuel₁ cnt0 cnt1 qPrimR)
  obtain ⟨hB1, r1⟩ := progAt_step (b := L.subBasePC) r0 (by rw [ki2Boot1Code_length])
  obtain ⟨hSub, r2⟩ := progAt_step (b := L.initPC) r1 (by rw [hSubLen])
  obtain ⟨hUInit, r3⟩ := progAt_step (b := L.initExitPC) r2 (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hIEx, r4⟩ := progAt_step (b := L.handlePreEntryPC) r3 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hHEnt, r5⟩ := progAt_step (b := L.handlePrePC) r4 (by rw [kiClose2HandleEntry_length])
  obtain ⟨hHEFuel, hHEKind, hHELoad, hHESet⟩ := progAt_handleEntry j L.handlePreEntryPC L.doneDefaultPC L.abortPC hHEnt
  obtain ⟨hUPre, r6⟩ := progAt_step (b := L.handlePreExitPC) r5 (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hPreEx, r7⟩ := progAt_step (b := L.doneEntryPC) r6 (by rw [ki2PreExitCode_length])
  obtain ⟨hDE1, r8⟩ := progAt_step (b := L.doneEntryPC + 5) r7 (by rw [extractBoolBitCode_length])
  obtain ⟨hDE2, r9⟩ := progAt_step (b := L.doneDefaultPC) r8 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hDDef, r10⟩ := progAt_step (b := L.loadCDPC) r9 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hLCD1, r11⟩ := progAt_step (b := L.loadCDPC + 4) r10 (by rw [loadBoolForStageCode_length])
  obtain ⟨hLCD2, r12⟩ := progAt_step (b := L.chDonePC) r11 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hUCD, hCDEx⟩ := progAt_step (b := L.chDoneExitPC) r12 (by rw [relocCallUnit2_regBank_length j hr₀])
  exact ⟨hBoot, hSeg0, hD0, hHub, hRtr, hShl, hPrep1, hD1, hShr, hPhRet, hAb, hB1, hSub, hUInit, hIEx,
    hHEFuel, hHEKind, hHELoad, hHESet, hUPre, hPreEx, hDE1, hDE2, hDDef, hLCD1, hLCD2, hUCD, hCDEx⟩

/-- Segment extraction (`ProgAt`) for every component of Stage-2 `kiClose2Prog2`. -/
theorem kiClose2Prog2_segments {r_A w slotWords : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (n qFuel₂ qPrimR cExec : ℕ) :
    let L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
    let p := kiClose2Prog2 w slotWords j R hr₀ subCodeLen subQRetOff subNumCallers
      subMkCode subMkRets n qFuel₂ qPrimR cExec
    ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec 0 0) ∧
    ProgAt p 6 [ .const regW w, .jump L.bootPC ] ∧
    ProgAt p L.dPC₀ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen L.abortPC L.dPC₀) ∧
    ProgAt p L.afterD0 (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0
      (subMkRets L.subBasePC) L.abortPC) ∧
    ProgAt p L.rCallPC (ki2RouterCode L.abortPC) ∧
    ProgAt p L.rPrimShlPC (fastShiftLeft1Code (hubBuf1Addr w) L.rPrimShlPC) ∧
    ProgAt p (L.rPrimShlPC + 78) [ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ] ∧
    ProgAt p L.dPC₁ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen L.abortPC L.dPC₁) ∧
    ProgAt p L.afterD1 (fastShiftRight1Code (hubBuf2Addr w) L.afterD1) ∧
    ProgAt p L.phaseRetPC [ .branch (.eq regKiSavePh regZero) (relocCallDispPC2 L.resumePC R.resumeP),
      .branch (.eq regKiSavePh regOne) (relocCallDispPC2 L.handlePostPC R.handlePostP),
      .jump (relocCallDispPC2 L.finPC R.finishP) ] ∧
    ProgAt p L.abortPC (kiAbortCode w slotWords 1) ∧
    ProgAt p L.bootPC (ki2Boot2Code w slotWords j qFuel₂ L.loadFinPC L.abortPC L.bootPC) ∧
    ProgAt p L.resumePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.resumePC L.rCallPC L.resumeExitPC L.abortPC R.resumeP) ∧
    ProgAt p L.resumeExitPC [ .const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC,
      .jump (L.subBasePC + subQRetOff) ] ∧
    ProgAt p L.subBasePC (subMkCode L.subBasePC L.handlePostEntryPC L.doneEntryPC
      (hubStripFalseEntryPC L.afterD0) L.abortPC) ∧
    ProgAt p L.handlePostEntryPC [ .branch (.eq regKiFuel regZero) L.doneDefaultPC,
      .bin .sub regKiFuel regKiFuel regOne ] ∧
    ProgAt p (L.handlePostEntryPC + 2) (kiKindGuardCode (upGQSlot w slotWords j.val) L.abortPC
      (L.handlePostEntryPC + 2)) ∧
    ProgAt p (L.handlePostEntryPC + 13) (loadGQWordsAtStageBankCode w j (L.handlePostEntryPC + 13)) ∧
    ProgAt p (L.handlePostEntryPC + 52) [ .const regBank (stageBank w j), .const regKiSavePh 1 ] ∧
    ProgAt p L.handlePostPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.handlePostPC L.rCallPC L.handlePostExitPC L.abortPC R.handlePostP) ∧
    ProgAt p L.handlePostExitPC [ .const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC,
      .jump (L.subBasePC + subQRetOff) ] ∧
    ProgAt p L.doneEntryPC (extractBoolBitCode (sBit j) L.doneEntryPC) ∧
    ProgAt p (L.doneEntryPC + 5) [ .jump L.loadFinPC ] ∧
    ProgAt p L.doneDefaultPC [ .const (sBit j) 0 ] ∧
    ProgAt p L.loadFinPC (ki2LoadFinCode w slotWords j L.loadFinPC) ∧
    ProgAt p L.finPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP) ∧
    ProgAt p L.finExitPC [ .halt regAPtr regALen ] := by
  intro L p
  obtain ⟨hBoot, hSeg0, hD0, hHub, hRtr, hShl, hPrep1, hD1, hShr, hPhRet, hAb, r0⟩ :=
    kiClose2Prefix_segments (r_A := r_A) (w := w) (slotWords := slotWords)
      subNumCallers L.subBasePC (relocCallDispPC2 L.resumePC R.resumeP)
      (relocCallDispPC2 L.handlePostPC R.handlePostP) (relocCallDispPC2 L.finPC R.finishP)
      qPrimR cExec subMkRets hRetLen
      (kiClose2Tail2 w slotWords j R hr₀ subCodeLen subQRetOff subNumCallers subMkCode n qFuel₂)
  obtain ⟨hB2, r1⟩ := progAt_step (b := L.resumePC) r0 (by rw [ki2Boot2Code_length])
  obtain ⟨hURes, r2⟩ := progAt_step (b := L.resumeExitPC) r1 (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hResEx, r3⟩ := progAt_step (b := L.subBasePC) r2 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hSub, r4⟩ := progAt_step (b := L.handlePostEntryPC) r3 (by rw [hSubLen])
  obtain ⟨hHEnt, r5⟩ := progAt_step (b := L.handlePostPC) r4 (by rw [kiClose2HandleEntry_length])
  obtain ⟨hHEFuel, hHEKind, hHELoad, hHESet⟩ := progAt_handleEntry j L.handlePostEntryPC L.doneDefaultPC L.abortPC hHEnt
  obtain ⟨hUPost, r6⟩ := progAt_step (b := L.handlePostExitPC) r5 (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hPostEx, r7⟩ := progAt_step (b := L.doneEntryPC) r6 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hDE1, r8⟩ := progAt_step (b := L.doneEntryPC + 5) r7 (by rw [extractBoolBitCode_length])
  obtain ⟨hDE2, r9⟩ := progAt_step (b := L.doneDefaultPC) r8 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hDDef, r10⟩ := progAt_step (b := L.loadFinPC) r9 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hLFin, r11⟩ := progAt_step (b := L.finPC) r10 (by rw [ki2LoadFinCode_length])
  obtain ⟨hUFin, hFEx⟩ := progAt_step (b := L.finExitPC) r11 (by rw [relocCallUnit2_regBank_length j hr₀])
  exact ⟨hBoot, hSeg0, hD0, hHub, hRtr, hShl, hPrep1, hD1, hShr, hPhRet, hAb, hB2, hURes, hResEx, hSub,
    hHEFuel, hHEKind, hHELoad, hHESet, hUPost, hPostEx, hDE1, hDE2, hDDef, hLFin, hUFin, hFEx⟩

end Programs

/-! ## §3. Semantic 2-Stage Abort Model (`mprimStage1Abort`, `mprimStage2Abort`) & Honest Equivalence -/

section SemanticAbort

/-- Class classifier for `primSpec` queries (always class `0` of `MPrimGA ℓ Pt`). -/
@[expose] def ki2SrcCls (_ : primSpec.Domain) : Fin 4 := 0

/-- Embed a single `specAnsAt primSpec primAnsBudget` query into
`unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)`. -/
@[expose] def ki2SimSrc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (pq : primSpec.Domain) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      { a : primSpec.Range pq // ShortAnsAt primSpec primAnsBudget pq a } :=
  (fun a : { a : primSpec.Range pq //
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (.inl pq) a } =>
    ⟨a.1, (shortAnsAt_sum_inl_iff primAnsBudget (sessPrimAnsBudget ℓ) pq a.1).1 a.2⟩) <$>
    (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      (.inr (.inl pq))) : OracleComp _ _)

theorem ki2SimSrc_qb4 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type}
    (pq : primSpec.Domain)
    (K : { a : primSpec.Range pq // ShortAnsAt primSpec primAnsBudget pq a } →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (caps : Fin 4 → ℕ)
    (hPos : 0 < caps (ki2SrcCls pq))
    (hK : ∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsPredTwoSum cls) t = true)
      (Function.update caps (ki2SrcCls pq) (caps (ki2SrcCls pq) - 1) cls)) :
    ∀ cls : Fin 4,
      IsQueryBoundP (ki2SimSrc ℓ Pt pq >>= K)
        (fun t => liftPred (clsPredTwoSum cls) t = true) (caps cls) := by
  intro cls
  dsimp only [ki2SimSrc, ki2SrcCls] at hPos hK ⊢
  rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind, isQueryBoundP_query_bind_iff]
  by_cases h0 : cls = 0
  · subst h0
    refine ⟨Or.inr hPos, fun a => isQueryBoundP_mono_nat (hK _ 0) ?_⟩
    simp only [Function.update_self]; split <;> omega
  · have hF : liftPred (clsPredTwoSum cls) (.inr (.inl pq) :
        (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).Domain) = false := by
      fin_cases cls <;> first | exact absurd rfl h0 | rfl
    refine ⟨Or.inl (by simp [hF]), fun a => ?_⟩
    simpa [hF, Function.update_of_ne h0] using hK _ cls

/-- Intermediate state passed from `mprimStage1Abort` to `mprimStage2Abort`, tracking both the
`TwoStageRAMTransducer` snapshot + remaining per-kind/primitive budgets and any paused `oa`
continuation. -/
inductive Ki2MidAbort (ℓ : ℕ) (Pt : Type) (S : Setup) (r : ℕ) where
  | aborted
  | done (b : Bool) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot r)
  | paused (kq : (keyIndSpec S).Domain)
      (cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot r)

/-- Projection from a non-aborted `Ki2MidAbort` to the semantic `RAMTransducerMid`. -/
@[expose] def Ki2MidAbort.toMid {ℓ : ℕ} {Pt : Type} {S : Setup} {r : ℕ} :
    Ki2MidAbort ℓ Pt S r → Option (RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool r)
  | .aborted => none
  | .done b _ _ snap => some (.done b snap)
  | .paused kq cont _ _ snap => some (.paused (.inr kq) snap cont)

/-- State threaded through `kiFold` in both Stage 1 and Stage 2 of `KemShCr`:
`(fuel, kRem, rCaps, snap)`. -/
abbrev Ki2LoopState (r : ℕ) := ℕ × (Fin 2 → ℕ) × (Fin 4 → ℕ) × RAMSnapshot r

/-- Stage-1 `chDoneP` abort-aware step (`done b` or `fuel = 0` default `false`). -/
@[expose] def ki2ChDoneAbort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w : ℕ) (b : Bool) (st : Ki2LoopState R.r) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      (Option Bytes × Ki2MidAbort ℓ Pt S R.r) :=
  evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure (none, .aborted))
    (fun res rCaps' =>
      match res with
      | none => pure (none, .aborted)
      | some (chBits, c_end) =>
          pure (some (decodeOrDefault [] chBits), .done b st.2.1 rCaps' ⟨c_end.data, c_end.touched⟩))
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
      (ramRunPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD st.2.2.2 [b]))
    st.2.2.1

/-- Stage-1 `handlePreP` abort-aware step inside `kiFold`. -/
@[expose] def ki2PreStepAbort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n : ℕ)
    (kq : (keyIndSpec S).Domain)
    (cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (st : Ki2LoopState R.r)
    (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } →
      Ki2LoopState R.r →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (Option Bytes × Ki2MidAbort ℓ Pt S R.r)) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      (Option Bytes × Ki2MidAbort ℓ Pt S R.r) :=
  match st.1 with
  | 0 => ki2ChDoneAbort ℓ Pt R w false st
  | fuel' + 1 =>
      let k := keyIndQueryKind kq
      if st.2.1 k = 0 then pure (none, .aborted)
      else
        let kRem' := Function.update st.2.1 k (st.2.1 k - 1)
        evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure (none, .aborted))
          (fun res rCaps' =>
            match res with
            | none => pure (none, .aborted)
            | some (outBits, c_end) =>
                match outBits with
                | true :: chBits =>
                    pure (some (decodeOrDefault [] chBits),
                      .paused kq cont kRem' rCaps' ⟨c_end.data, c_end.touched⟩)
                | false :: respBits =>
                    if hLen : respBits.length ≤ n then
                      if hEnc : respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) then
                        K_after ⟨(keyIndGame S).decR kq respBits, shortAnsAt_keyInd_of_enc hLen hEnc⟩
                          (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩)
                      else pure (none, .aborted)
                    else pure (none, .aborted)
                | [] => pure (none, .aborted))
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (ramRunPhase (spec := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK (keyIndGame S) kq) st.2.2.2 (BitCodec.encode kq)))
          st.2.2.1

/-- Stage-1 abort-aware semantic model `mprimStage1Abort` matching `kiClose2Prog1`. -/
@[expose] def mprimStage1Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₁ : ℕ) (counts : Fin 2 → ℕ) (rCaps₀ : Fin 4 → ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (x₁ : Bytes × Bytes) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      (Option Bytes × Ki2MidAbort ℓ Pt S R.r) :=
  evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure (none, .aborted))
    (fun res rCaps₁ =>
      match res with
      | none => pure (none, .aborted)
      | some (_, c_init) =>
          kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim
            (ki2PreStepAbort ℓ Pt R w n)
            (ki2ChDoneAbort ℓ Pt R w)
            oa (qFuel₁, counts, rCaps₁, ⟨c_init.data, c_init.touched⟩))
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
      (ramRunPhase (spec := primSpec) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) (BitCodec.encode x₁)))
    rCaps₀

/-- Stage-2 `finishP` abort-aware step. -/
@[expose] def ki2FinishAbort (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (R : TwoStageRAMTransducer) (w : ℕ) (x₂ : Bytes × Bytes) (b : Bool) (st : Ki2LoopState R.r) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (Option Bytes) :=
  evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none)
    (fun res _ =>
      match res with
      | none => pure none
      | some (outBits, _) => pure (some (decodeOrDefault [] outBits)))
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
      (ramRunPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin st.2.2.2
        (b :: BitCodec.encode x₂)))
    st.2.2.1

/-- Stage-2 `handlePostP` abort-aware step inside `kiFold`. -/
@[expose] def ki2PostStepAbort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n : ℕ) (x₂ : Bytes × Bytes)
    (kq : (keyIndSpec S).Domain)
    (_cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (st : Ki2LoopState R.r)
    (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } →
      Ki2LoopState R.r →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (Option Bytes)) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (Option Bytes) :=
  match st.1 with
  | 0 => ki2FinishAbort ℓ Pt R w x₂ false st
  | fuel' + 1 =>
      let k := keyIndQueryKind kq
      if st.2.1 k = 0 then pure none
      else
        let kRem' := Function.update st.2.1 k (st.2.1 k - 1)
        evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none)
          (fun res rCaps' =>
            match res with
            | none => pure none
            | some (outBits, c_end) =>
                if hLen : outBits.length ≤ n then
                  if hEnc : outBits = BitCodec.encode ((keyIndGame S).decR kq outBits) then
                    K_after ⟨(keyIndGame S).decR kq outBits, shortAnsAt_keyInd_of_enc hLen hEnc⟩
                      (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩)
                  else pure none
                else pure none)
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (ramRunPhase (spec := primSpec) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK (keyIndGame S) kq) st.2.2.2 (BitCodec.encode kq)))
          st.2.2.1

/-- Stage-2 abort-aware semantic model `mprimStage2Abort` matching `kiClose2Prog2`. -/
@[expose] def mprimStage2Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₂ : ℕ)
    (mid : Ki2MidAbort ℓ Pt S R.r) (x₂ : Bytes × Bytes) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (Option Bytes) :=
  match mid with
  | .aborted => pure none
  | .done b rem rCaps snap =>
      ki2FinishAbort ℓ Pt R w x₂ b (0, rem, rCaps, snap)
  | .paused kq cont rem rCaps snap =>
      evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none)
        (fun res rCaps₁ =>
          match res with
          | none => pure none
          | some (respBits, c_res) =>
              if _hLen : respBits.length ≤ n then
                if _hEnc : respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) then
                  kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim
                    (ki2PostStepAbort ℓ Pt R w n x₂)
                    (ki2FinishAbort ℓ Pt R w x₂)
                    (cont ((keyIndGame S).decR kq respBits))
                    (qFuel₂, rem, rCaps₁, ⟨c_res.data, c_res.touched⟩)
                else pure none
              else pure none)
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (ramRunPhase (spec := primSpec) w RAMMacros.none R.resumeP R.tRes snap (BitCodec.encode x₂)))
        rCaps

private theorem ki2_evalPhaseAbort_qb4_pure (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type}
    {r₀ : ℕ} (abVal : β)
    (k : Option (List Bool × RAMCfg r₀) → (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (Z : OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) (Option (List Bool × RAMCfg r₀)))
    (rCaps extra : Fin 4 → ℕ)
    (hk : ∀ res rCaps' cls, IsQueryBoundP (k res rCaps') (fun t => liftPred (clsPredTwoSum cls) t = true) 0)
    (cls : Fin 4) :
    IsQueryBoundP
      (evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure abVal) k Z rCaps)
      (fun t => liftPred (clsPredTwoSum cls) t = true) (rCaps cls + extra cls) :=
  isQueryBoundP_evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (ki2SimSrc_qb4 ℓ Pt) (pure abVal) k extra
    (fun _ => isQueryBoundP_pure _ _ _) Z rCaps
    (fun res rCaps' _ cls' => isQueryBoundP_mono_nat (hk res rCaps' cls') (Nat.zero_le _)) cls

private theorem isQueryBoundP_kiFold_stage1 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n : ℕ) :
    ∀ (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (cExec : ℕ) (st : Ki2LoopState R.r),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa)
        (fun q => q matches .inr (.inl _)) cExec →
      ∀ cls : Fin 4,
        IsQueryBoundP
          (kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PreStepAbort ℓ Pt R w n)
            (ki2ChDoneAbort ℓ Pt R w) oa st)
          (fun t => liftPred (clsPredTwoSum cls) t = true)
          (st.2.2.1 cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) :=
  isQueryBoundP_kiFold_gen (kiPrimEnv_shcr ℓ Pt).simMPrim clsPredTwoSum (fun st => st.2.2.1)
    (ki2PreStepAbort ℓ Pt R w n) (ki2ChDoneAbort ℓ Pt R w)
    (fun mpq K rCaps cExec hcPos hK => isQueryBoundP_kiPrimEnv_shcr_step ℓ Pt mpq K rCaps cExec hcPos hK)
    (fun b st cExec cls => by
      dsimp only [ki2ChDoneAbort]
      refine ki2_evalPhaseAbort_qb4_pure ℓ Pt (β := Option Bytes × Ki2MidAbort ℓ Pt S R.r)
        (none, .aborted) _ _ st.2.2.1 ![cExec, cExec, 0, 0]
        (fun res _ _ => by cases res <;> exact isQueryBoundP_pure _ _ _) cls)
    (fun kq cont st cExec K_after hK cls => by
      rcases st with ⟨fuel, kRem, rCaps, snap⟩
      cases fuel with
      | zero =>
          dsimp only [ki2PreStepAbort, ki2ChDoneAbort]
          refine ki2_evalPhaseAbort_qb4_pure ℓ Pt (β := Option Bytes × Ki2MidAbort ℓ Pt S R.r)
            (none, .aborted) _ _ rCaps ![cExec, cExec, 0, 0]
            (fun res _ _ => by cases res <;> exact isQueryBoundP_pure _ _ _) cls
      | succ fuel' =>
          dsimp only [ki2PreStepAbort]; split_ifs
          · exact isQueryBoundP_pure _ _ _
          · refine isQueryBoundP_evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (ki2SimSrc_qb4 ℓ Pt)
              (pure (none, (Ki2MidAbort.aborted : Ki2MidAbort ℓ Pt S R.r))) _ (![cExec, cExec, 0, 0] : Fin 4 → ℕ)
              (fun _ => isQueryBoundP_pure _ _ _) _ rCaps (fun res rCaps' _ cls' => ?_) cls
            rcases res with _ | ⟨_ | ⟨_ | _, tl⟩, c_end⟩
            · exact isQueryBoundP_pure _ _ _
            · exact isQueryBoundP_pure _ _ _
            · dsimp only; split_ifs with hLen hEnc
              · exact hK ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _ cls'
              · exact isQueryBoundP_pure _ _ _
              · exact isQueryBoundP_pure _ _ _
            · exact isQueryBoundP_pure _ _ _)

private theorem isQueryBoundP_kiFold_stage2 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n : ℕ) (x₂ : Bytes × Bytes) :
    ∀ (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (cExec : ℕ) (st : Ki2LoopState R.r),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa)
        (fun q => q matches .inr (.inl _)) cExec →
      ∀ cls : Fin 4,
        IsQueryBoundP
          (kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PostStepAbort ℓ Pt R w n x₂)
            (ki2FinishAbort ℓ Pt R w x₂) oa st)
          (fun t => liftPred (clsPredTwoSum cls) t = true)
          (st.2.2.1 cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) :=
  isQueryBoundP_kiFold_gen (kiPrimEnv_shcr ℓ Pt).simMPrim clsPredTwoSum (fun st => st.2.2.1)
    (ki2PostStepAbort ℓ Pt R w n x₂) (ki2FinishAbort ℓ Pt R w x₂)
    (fun mpq K rCaps cExec hcPos hK => isQueryBoundP_kiPrimEnv_shcr_step ℓ Pt mpq K rCaps cExec hcPos hK)
    (fun b st cExec cls => by
      dsimp only [ki2FinishAbort]
      refine ki2_evalPhaseAbort_qb4_pure ℓ Pt (β := Option Bytes) none _ _ st.2.2.1 ![cExec, cExec, 0, 0]
        (fun res _ _ => by cases res <;> exact isQueryBoundP_pure _ _ _) cls)
    (fun kq cont st cExec K_after hK cls => by
      rcases st with ⟨fuel, kRem, rCaps, snap⟩
      cases fuel with
      | zero =>
          dsimp only [ki2PostStepAbort, ki2FinishAbort]
          refine ki2_evalPhaseAbort_qb4_pure ℓ Pt (β := Option Bytes) none _ _ rCaps ![cExec, cExec, 0, 0]
            (fun res _ _ => by cases res <;> exact isQueryBoundP_pure _ _ _) cls
      | succ fuel' =>
          dsimp only [ki2PostStepAbort]; split_ifs
          · exact isQueryBoundP_pure _ _ _
          · refine isQueryBoundP_evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (ki2SimSrc_qb4 ℓ Pt)
              (pure none) _ (![cExec, cExec, 0, 0] : Fin 4 → ℕ)
              (fun _ => isQueryBoundP_pure _ _ _) _ rCaps (fun res rCaps' _ cls' => ?_) cls
            rcases res with _ | ⟨outBits, c_end⟩
            · exact isQueryBoundP_pure _ _ _
            · dsimp only; split_ifs with hLen hEnc
              · exact hK ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _ cls'
              · exact isQueryBoundP_pure _ _ _
              · exact isQueryBoundP_pure _ _ _)

/-- Unconditional 4-class `IsQueryBoundP` for `mprimStage1Abort` (`[qPrimR + cExec, cExec, 0, 0]`). -/
theorem isQueryBoundP_mprimStage1Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₁ cExec : ℕ) (counts : Fin 2 → ℕ) (qPrimR : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (x₁ : Bytes × Bytes)
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa)
      (fun q => q matches .inr (.inl _)) cExec) :
    ∀ cls : Fin 4,
      IsQueryBoundP
        (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] oa x₁)
        (fun t => liftPred (clsPredTwoSum cls) t = true)
        ((![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := by
  intro cls
  have hCapsEq : (![qPrimR, 0, 0, 0] : Fin 4 → ℕ) cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls =
      (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls := by fin_cases cls <;> simp
  rw [← hCapsEq]
  refine isQueryBoundP_evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (ki2SimSrc_qb4 ℓ Pt)
    (pure (none, (Ki2MidAbort.aborted : Ki2MidAbort ℓ Pt S R.r))) _ (![cExec, cExec, 0, 0] : Fin 4 → ℕ)
    (fun _ => isQueryBoundP_pure _ _ _) _ ![qPrimR, 0, 0, 0] (fun res rCaps₁ _ cls' => ?_) cls
  cases res with
  | none => exact isQueryBoundP_pure _ _ _
  | some pInit =>
      exact isQueryBoundP_kiFold_stage1 ℓ Pt R w n oa cExec
        (qFuel₁, counts, rCaps₁, ⟨pInit.2.data, pInit.2.touched⟩) hSubQB cls'

/-- Unconditional 4-class `IsQueryBoundP` for `mprimStage2Abort` (`[rCaps 0 + cS, cS, 0, 0]`). -/
theorem isQueryBoundP_mprimStage2Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₂ cS : ℕ)
    (mid : Ki2MidAbort ℓ Pt S R.r) (x₂ : Bytes × Bytes) (caps₂ : Fin 4 → ℕ)
    (hMidQB : match mid with
      | .aborted => True
      | .done _ _ rCaps _ => ∀ cls, rCaps cls ≤ caps₂ cls
      | .paused kq cont _ rCaps _ =>
          (∀ cls, rCaps cls + (![cS, cS, 0, 0] : Fin 4 → ℕ) cls ≤ caps₂ cls) ∧
          ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
            IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
                  (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (cont a.1))
              (fun q => q matches .inr (.inl _)) cS) :
    ∀ cls : Fin 4,
      IsQueryBoundP
        (mprimStage2Abort ℓ Pt R w n qFuel₂ mid x₂)
        (fun t => liftPred (clsPredTwoSum cls) t = true)
        (caps₂ cls) := by
  intro cls
  cases mid with
  | aborted => exact isQueryBoundP_pure _ _ _
  | done b rem rCaps snap =>
      dsimp only [mprimStage2Abort, ki2FinishAbort]
      refine isQueryBoundP_mono_nat
        (isQueryBoundP_evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (ki2SimSrc_qb4 ℓ Pt)
          (pure none) _ (![0, 0, 0, 0] : Fin 4 → ℕ)
          (fun _ => isQueryBoundP_pure _ _ _) _ rCaps
          (fun res _ _ _ => by cases res <;> exact isQueryBoundP_pure _ _ _) cls) ?_
      have := hMidQB cls; fin_cases cls <;> simp at this ⊢ <;> omega
  | paused kq cont rem rCaps snap =>
      obtain ⟨hRL, hContQB⟩ := hMidQB
      refine isQueryBoundP_mono_nat
        (isQueryBoundP_evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (ki2SimSrc_qb4 ℓ Pt)
          (pure none) _ (![cS, cS, 0, 0] : Fin 4 → ℕ)
          (fun _ => isQueryBoundP_pure _ _ _) _ rCaps (fun res rCaps₁ _ cls' => ?_) cls)
        (hRL cls)
      cases res with
      | none => exact isQueryBoundP_pure _ _ _
      | some pRes =>
          dsimp only; split_ifs with hLen hEnc
          · exact isQueryBoundP_kiFold_stage2 ℓ Pt R w n x₂ (cont _) cS
              (qFuel₂, rem, rCaps₁, ⟨pRes.2.data, pRes.2.touched⟩)
              (hContQB ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩) cls'
          · exact isQueryBoundP_pure _ _ _
          · exact isQueryBoundP_pure _ _ _

/-- Pointwise `eqOnAnsAt` relation between two `Ki2MidAbort` intermediate states. -/
@[expose] def Ki2MidEqAt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup} {r : ℕ} (n : ℕ) :
    Ki2MidAbort ℓ Pt S r → Ki2MidAbort ℓ Pt S r → Prop
  | .aborted, .aborted => True
  | .done b₁ rem₁ rC₁ s₁, .done b₂ rem₂ rC₂ s₂ =>
      b₁ = b₂ ∧ rem₁ = rem₂ ∧ rC₁ = rC₂ ∧ s₁ = s₂
  | .paused kq₁ cont₁ rem₁ rC₁ s₁, .paused kq₂ cont₂ rem₂ rC₂ s₂ =>
      ∃ h : kq₁ = kq₂,
        rem₁ = rem₂ ∧ rC₁ = rC₂ ∧ s₁ = s₂ ∧
        ∀ a : (keyIndSpec S).Range kq₁,
          ShortAnsAt (keyIndSpec S) (fun _ => n) kq₁ a →
          eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (cont₁ a) (cont₂ (h ▸ a))
  | _, _ => False

private theorem coupPure_evalPhaseAbort_refl {ιSrc ιOut : Type}
    {spec_src : OracleSpec ιSrc} {spec_out : OracleSpec ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α β₁ β₂ : Type} {Rel : β₁ → β₂ → Prop}
    (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (K_ab₁ : OracleComp (unifSpec + specAnsAt spec_out ansOut) β₁)
    (K_ab₂ : OracleComp (unifSpec + specAnsAt spec_out ansOut) β₂)
    (K₁ : α → (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β₁)
    (K₂ : α → (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β₂)
    (hAb : CoupPure Rel K_ab₁ K_ab₂)
    (hDone : ∀ a rCaps', CoupPure Rel (K₁ a rCaps') (K₂ a rCaps'))
    (Z : OracleComp (unifSpec + specAnsAt spec_src ansSrc) α) (rCaps : Fin 4 → ℕ) :
    CoupPure Rel (evalPhaseAbort srcCls simSrc K_ab₁ K₁ Z rCaps)
      (evalPhaseAbort srcCls simSrc K_ab₂ K₂ Z rCaps) := by
  induction Z using OracleComp.inductionOn generalizing rCaps with
  | pure a => exact hDone a rCaps
  | query_bind t mx ih =>
      rcases t with u | q
      · exact CoupPure.bind (CoupPure.refl _) fun v₁ v₂ hv => by subst hv; exact ih v₁ rCaps
      · change CoupPure Rel (if rCaps (srcCls q) = 0 then K_ab₁ else _) (if rCaps (srcCls q) = 0 then K_ab₂ else _)
        split_ifs
        · exact hAb
        · exact CoupPure.bind (CoupPure.refl _) fun a₁ a₂ ha => by subst ha; exact ih a₁ _

/-- `eqOnAnsAt` Stage-1 coupling for `mprimStage1Abort`: two adversaries agreeing on `ansBudgetSum`
produce identically the same Stage-1 output `Option Bytes` and `Ki2MidEqAt`-related states! -/
theorem mprimStage1Abort_coup_eqOnAnsAt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₁ : ℕ) (counts : Fin 2 → ℕ) (rCaps₀ : Fin 4 → ℕ)
    {X_B g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B g_B)
    (x₁ : Bytes × Bytes) :
    CoupPure (fun p₁ p₂ => p₁.1 = p₂.1 ∧ Ki2MidEqAt ℓ Pt n p₁.2 p₂.2)
      (mprimStage1Abort ℓ Pt R w n qFuel₁ counts rCaps₀ X_B x₁)
      (mprimStage1Abort ℓ Pt R w n qFuel₁ counts rCaps₀ g_B x₁) := by
  have hReflDone : ∀ b st,
      CoupPure (fun p₁ p₂ => p₁.1 = p₂.1 ∧ Ki2MidEqAt ℓ Pt n p₁.2 p₂.2)
        (ki2ChDoneAbort ℓ Pt (S := S) R w b st) (ki2ChDoneAbort ℓ Pt (S := S) R w b st) := fun b st =>
    CoupPure.mono (CoupPure.refl _) fun p₁ p₂ hEqP => by
      subst hEqP; refine ⟨rfl, ?_⟩
      cases p₁.2 with
      | aborted => trivial
      | done _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | paused _ _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hFold := kiFold_congr_eqOnAnsAt (S := S) (n := n) (kiPrimEnv_shcr ℓ Pt).simMPrim
    (ki2PreStepAbort ℓ Pt R w n) (ki2ChDoneAbort ℓ Pt R w)
    (CoupPure (fun p₁ p₂ => p₁.1 = p₂.1 ∧ Ki2MidEqAt ℓ Pt n p₁.2 p₂.2))
    hReflDone
    (fun _ _ _ hk => CoupPure.bind (CoupPure.refl _) fun v₁ v₂ hv => by subst hv; exact hk v₁)
    (fun _ _ _ hk => CoupPure.bind (CoupPure.refl _) fun a₁ a₂ ha => by subst ha; exact hk a₁)
    (fun kq mx my st k₁ k₂ hmy hk => by
      rcases st with ⟨fuel, kRem, rCaps, snap⟩
      cases fuel with
      | zero => exact hReflDone false (0, kRem, rCaps, snap)
      | succ fuel' =>
          dsimp only [ki2PreStepAbort]; split_ifs
          · exact CoupPure.pure ⟨rfl, trivial⟩
          · refine coupPure_evalPhaseAbort_refl ki2SrcCls (ki2SimSrc ℓ Pt)
              (pure (none, (Ki2MidAbort.aborted : Ki2MidAbort ℓ Pt S R.r)))
              (pure (none, (Ki2MidAbort.aborted : Ki2MidAbort ℓ Pt S R.r))) _ _
              (CoupPure.pure ⟨rfl, trivial⟩) (fun res rCaps' => ?_) _ rCaps
            rcases res with _ | ⟨_ | ⟨_ | _, tl⟩, c_end⟩
            · exact CoupPure.pure ⟨rfl, trivial⟩
            · exact CoupPure.pure ⟨rfl, trivial⟩
            · dsimp only; split_ifs with hLen hEnc
              · exact hk ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _
              · exact CoupPure.pure ⟨rfl, trivial⟩
              · exact CoupPure.pure ⟨rfl, trivial⟩
            · exact CoupPure.pure ⟨rfl, rfl, rfl, rfl, rfl, hmy⟩)
  unfold mprimStage1Abort
  refine coupPure_evalPhaseAbort_refl ki2SrcCls (ki2SimSrc ℓ Pt)
    (pure (none, (Ki2MidAbort.aborted : Ki2MidAbort ℓ Pt S R.r)))
    (pure (none, (Ki2MidAbort.aborted : Ki2MidAbort ℓ Pt S R.r))) _ _
    (CoupPure.pure ⟨rfl, trivial⟩) (fun res rCaps₁ => ?_) _ rCaps₀
  cases res with
  | none => exact CoupPure.pure ⟨rfl, trivial⟩
  | some pInit => exact hFold X_B g_B (qFuel₁, counts, rCaps₁, ⟨pInit.2.data, pInit.2.touched⟩) hEq

/-- Exact Stage-2 equality across `Ki2MidEqAt`-related `Ki2MidAbort` states! -/
theorem mprimStage2Abort_congr_mid (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₂ : ℕ)
    {mid₁ mid₂ : Ki2MidAbort ℓ Pt S R.r} (hMid : Ki2MidEqAt ℓ Pt n mid₁ mid₂)
    (x₂ : Bytes × Bytes) :
    mprimStage2Abort ℓ Pt R w n qFuel₂ mid₁ x₂ =
      mprimStage2Abort ℓ Pt R w n qFuel₂ mid₂ x₂ := by
  have hFold := kiFold_congr_eqOnAnsAt (S := S) (n := n) (kiPrimEnv_shcr ℓ Pt).simMPrim
    (ki2PostStepAbort ℓ Pt R w n x₂) (ki2FinishAbort ℓ Pt R w x₂) Eq
    (fun _ _ => rfl) (fun _ _ _ hk => bind_congr hk) (fun _ _ _ hk => bind_congr hk)
    (fun kq _ _ st k₁ k₂ _ hk => by
      rcases st with ⟨fuel, kRem, rCaps, snap⟩
      cases fuel with
      | zero => rfl
      | succ fuel' =>
          dsimp only [ki2PostStepAbort]; split_ifs
          · rfl
          · refine congrArg (fun K => evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none) K _ rCaps) ?_
            funext res rCaps'; rcases res with _ | ⟨outBits, c_end⟩
            · rfl
            · dsimp only; split_ifs with hLen hEnc
              · exact hk ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _
              · rfl
              · rfl)
  cases mid₁ <;> cases mid₂ <;> try exact False.elim hMid
  · rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hMid; rfl
  · obtain ⟨rfl, rfl, rfl, rfl, hCont⟩ := hMid
    dsimp only [mprimStage2Abort]
    refine congrArg (fun K => evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none) K _ _) ?_
    funext res rCaps₁; cases res with
    | none => rfl
    | some pRes =>
        dsimp only; split_ifs with hLen hEnc
        · exact hFold _ _ _ (hCont _ (shortAnsAt_keyInd_of_enc hLen hEnc))
        · rfl
        · rfl

/-- `restrictAnsToHonest` specialized to `MPrimGA ℓ Pt` (`MPrimAnsHonest ℓ Pt MP`). -/
@[expose] def restrictAnsToHonestMPrim (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl
      (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP))) :=
  Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest
    (mprimAnsHonest_shortAnsAt (MP := MP))

/-- Shared honest-oracle phase coupling for `evalPhaseAbort` over `primSpec` → `MPrimGA ℓ Pt`,
tracking a family of future `primSpec` query bounds indexed by an inhabited `ιX`. -/
private theorem ki2PhaseAbortStep (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {MP : ModelPrimBundle ℓ Pt} (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {r w T₀ Q₀ Sp : ℕ} {α β γ ιX : Type} {Rel : α → β → Prop}
    (x₀ : ιX) (p₀ : RAMProgram r)
    (post₀ : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool)
    (K_ab : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) α)
    (K_run : Option (List Bool × RAMCfg r) → (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) α)
    (K_ref : List Bool × RAMSnapshot r →
      OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP)) β)
    (K_qb : ιX → List Bool × RAMSnapshot r → OracleComp (unifSpec + primSpec) γ)
    (rCaps : Fin 4 → ℕ)
    (hHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none p₀ T₀ Q₀ Sp primAnsBudget post₀ snap bs)
    (hQBAll : ∀ ix : ιX,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (evalRAMPhase (spec := primSpec) w RAMMacros.none p₀ T₀ snap bs >>= K_qb ix))
        (fun t => t.isRight = true) (rCaps 0))
    (hCont : ∀ (outBits : List Bool) (c_end : RAMCfg r) (rCaps' : Fin 4 → ℕ),
      post₀ outBits ⟨c_end.data, c_end.touched⟩ →
      (outBits, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot r)) ∈
        supportHonest PrimAnsHonest
          (evalRAMPhase (spec := primSpec) w RAMMacros.none p₀ T₀ snap bs) →
      (∀ ix : ιX,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (K_qb ix (outBits, ⟨c_end.data, c_end.touched⟩)))
          (fun t => t.isRight = true) (rCaps' 0)) →
      CoupPure Rel
        (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) (K_run (some (outBits, c_end)) rCaps'))
        (K_ref (outBits, ⟨c_end.data, c_end.touched⟩))) :
    CoupPure Rel
      (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
        (evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) K_ab K_run
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (ramRunPhase (spec := primSpec) w RAMMacros.none p₀ T₀ snap bs))
          rCaps))
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (evalRAMPhase (spec := primSpec) w RAMMacros.none p₀ T₀ snap bs)) >>= K_ref) :=
  evalPhaseAbort_honest_step (H_out := MPrimAnsHonest ℓ Pt MP)
    (H_src := fun pq u => MPrimAnsHonest ℓ Pt MP (.inl pq) u) (H_hon := PrimAnsHonest)
    ki2SrcCls (ki2SimSrc ℓ Pt) (restrictAnsToHonestMPrim ℓ Pt MP) (embedPrimOnly ℓ Pt) (CoupPure Rel)
    (fun _ _ _ hk => CoupPure.bind (CoupPure.refl _) fun v₁ v₂ hv => by subst hv; exact hk v₁)
    (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => ⟨MP.P, hP, hSpqr, h.1⟩) (fun _ _ h => h.2)
    (fun pq k₁ k₂ hk => by
      dsimp only [ki2SimSrc, embedPrimOnly]
      rw [simulateQ_map, simulateQ_spec_query, simulateQ_spec_query]
      dsimp only [restrictAnsToHonestMPrim,
        Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest,
        Computational.Proofs.WordRAM.Link.TransducerLink1.restrictHonest]
      rw [Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
      exact CoupPure.bind (CoupPure.refl _) fun s₁ s₂ hs => by
        subst hs; simp only [Function.comp_apply, pure_bind]; exact hk s₁.1 s₁.2)
    (fun _ => 0) (fun _ t => t.isRight) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => ⟨x₀, rfl⟩)
    p₀ post₀ snap bs K_ab K_run K_ref K_qb rCaps hHalt hQBAll hCont

/-- Coupled Stage-1 → Stage-2 honest invariant between `Ki2MidAbort` and `RAMTransducerMid`,
carrying the exact Stage-2 halting, honest-response, `AdvGameBounded`, and remaining `primSpec`
query-bound certificates. -/
@[expose] def Ki2MidHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup}
    (MP : ModelPrimBundle ℓ Pt)
    (R : TwoStageRAMTransducer) (w n qFuel₂ qRes qFin : ℕ) (qPostK : Fin 2 → ℕ) (Sp : ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (honestIn₂ : Bytes → (Bytes × Bytes) → Prop) (ch : Bytes) :
    Ki2MidAbort ℓ Pt S R.r → RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r → Prop
  | .done b _ rCaps snap₁, .done b₂ snap₂ =>
      b = b₂ ∧ snap₁ = snap₂ ∧
      RAMStage2DoneHaltsByKind ws R w RAMMacros.none qFin (keyIndNIO n) Sp primAnsBudget b snap₁ ∧
      ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ keyIndNIO n →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (R.eval2Kernel w RAMMacros.none ws (.done b snap₁) x₂ qFuel₂))
          (fun t => t.isRight = true) (rCaps 0)
  | .paused kq₁ cont₁ rem rCaps snap₁, .paused (.inr kq₂) snap₂ cont₂ =>
      ∃ h : kq₁ = kq₂,
        snap₁ = snap₂ ∧ (∀ a, cont₁ a = cont₂ (h ▸ a)) ∧
        RAMStage2PausedHaltsByKind ws R w RAMMacros.none 2 qFuel₂ rem qRes qPostK qFin
          n (keyIndNIO n) Sp primAnsBudget kq₁ snap₁ ∧
        RAMStage2PausedHonestResp ws R w RAMMacros.none 2 qFuel₂ rem n honestIn₂ PrimAnsHonest
          ch kq₁ snap₁ ∧
        (∀ a : (keyIndSpec S).Range kq₁,
          AdvGameBounded (keyIndGame S) qFuel₂ rem n
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (cont₁ a))) ∧
        (∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ keyIndNIO n →
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
              (R.eval2Kernel w RAMMacros.none ws
                (.paused kq₁ snap₁ (fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (cont₁ a)))
                x₂ qFuel₂))
            (fun t => t.isRight = true) (rCaps 0))
  | _, _ => False

/-- Exact Stage-1 honest-oracle coupling: under `restrictHonest (MPrimAnsHonest ℓ Pt MP)`,
`mprimStage1Abort` NEVER aborts on honest `x₁` and couples to `mprimStage1` with `Ki2MidHonest`! -/
theorem mprimStage1Abort_honest_coup (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup}
    {MP : ModelPrimBundle ℓ Pt} (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : TwoStageRAMTransducer) (w n qFuel₁ qFuel₂ : ℕ) (hn1 : 1 ≤ n) (hFuelLe : qFuel₁ ≤ qFuel₂)
    (counts : Fin 2 → ℕ) (qPrimR qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ) (Sp : ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (hGame : ws.game = keyIndGame S)
    (hCIn₁ : ∀ x : Bytes × Bytes, ws.cIn₁.encode x = BitCodec.encode x)
    (_hCIn₂ : ∀ x : Bytes × Bytes, ws.cIn₂.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b])
    (hCAOutDef : ws.cAOut.defaultVal = false)
    (hCCh : ∀ bs : List Bool, ws.cCh.decodeOut bs = decodeOrDefault [] bs)
    (honestIn₁ : (Bytes × Bytes) → Prop) (honestIn₂ : Bytes → (Bytes × Bytes) → Prop)
    (chOK : Bytes → Prop)
    (hChainByKind : RAMStage1ChainHaltsByKind ws R w RAMMacros.none 2 qFuel₁ qFuel₂ counts
      qInit qCD qRes qFin qPreK qPostK n (keyIndNIO n) Sp primAnsBudget primAnsBudget chOK)
    (hHonResp : RAMStage1ChainHonestResp ws R w RAMMacros.none 2 qFuel₁ qFuel₂ counts n
      honestIn₁ honestIn₂ PrimAnsHonest PrimAnsHonest chOK)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (hAdvBnd : AdvGameBounded (keyIndGame S) qFuel₁ counts n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa))
    (x₁ : Bytes × Bytes) (hHonX₁ : honestIn₁ x₁) (hX₁IO : (BitCodec.encode x₁).length ≤ keyIndNIO n)
    (hRQB : ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ keyIndNIO n →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (R.eval1Kernel w RAMMacros.none ws
            (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa) x₁ qFuel₁ >>=
            fun (_, mid) => R.eval2Kernel w RAMMacros.none ws mid x₂ qFuel₂))
        (fun t => t.isRight = true) qPrimR) :
    CoupPure
      (fun a b => a.1 = some b.1 ∧
        Ki2MidHonest ℓ Pt MP R w n qFuel₂ qRes qFin qPostK Sp ws honestIn₂ b.1 a.2 b.2)
      (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
        (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] oa x₁))
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimStage1 ℓ Pt R w ws oa x₁ qFuel₁)) := by
  let X₂ := { x₂ : Bytes × Bytes // (BitCodec.encode x₂).length ≤ keyIndNIO n }
  have hx₂0 : X₂ := ⟨([], []), by
    have hE : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length = 2 := by decide
    rw [hE]; dsimp [keyIndNIO]; omega⟩
  have hCD : ∀ (b : Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      (∀ b' : Bool, (ws.cAOut.encode b').length ≤ n →
        RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD Sp primAnsBudget
          (fun chBits snap' => (∀ a ∈ snap'.touched, a < Sp) ∧
            (∃ ch tail, ws.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind ws R w RAMMacros.none qFin (keyIndNIO n) Sp primAnsBudget b' snap')
          snap (ws.cAOut.encode b')) →
      (∀ ix : X₂,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap [b] >>=
              fun p => R.eval2Kernel w RAMMacros.none ws (.done b p.2) ix.1 qFuel₂))
          (fun t => t.isRight = true) (rCaps 0)) →
      CoupPure
        (fun a b => a.1 = some b.1 ∧
          Ki2MidHonest ℓ Pt MP R w n qFuel₂ qRes qFin qPostK Sp ws honestIn₂ b.1 a.2 b.2)
        (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
          (ki2ChDoneAbort ℓ Pt (S := S) R w b (fuel, rem, rCaps, snap)))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap (ws.cAOut.encode b)) >>=
            fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2))) := by
    intro b fuel rem rCaps snap hCDH hCDQB
    have hH1 := hCDH b (by rw [hCAOut]; exact hn1)
    rw [hCAOut] at hH1 ⊢; rw [simulateQ_bind]
    refine ki2PhaseAbortStep ℓ Pt hP hSpqr hx₂0 R.chDoneP _ snap [b] _ _ _
      (fun ix p => R.eval2Kernel w RAMMacros.none ws (.done b p.2) ix.1 qFuel₂) rCaps
      hH1 hCDQB fun chBits c_end rCaps' hPost _ hQBNext => ?_
    simp only [simulateQ_pure]
    exact CoupPure.pure ⟨by rw [hCCh], rfl, rfl, hPost.2.2, fun x₂ hx₂ => hQBNext ⟨x₂, hx₂⟩⟩
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      fuel ≤ qFuel₂ →
      AdvGameBounded (keyIndGame S) fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') →
      RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
        n (keyIndNIO n) Sp primAnsBudget primAnsBudget chOK fuel rem snap →
      RAMStage1LoopHonestResp ws R w RAMMacros.none 2 qFuel₂ n honestIn₂
        PrimAnsHonest PrimAnsHonest chOK fuel rem snap →
      (∀ ix : X₂,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') fuel snap >>=
              fun p => R.eval2Kernel w RAMMacros.none ws p.2 ix.1 qFuel₂))
          (fun t => t.isRight = true) (rCaps 0)) →
      CoupPure
        (fun a b => a.1 = some b.1 ∧
          Ki2MidHonest ℓ Pt MP R w n qFuel₂ qRes qFin qPostK Sp ws honestIn₂ b.1 a.2 b.2)
        (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
          (kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PreStepAbort ℓ Pt R w n)
            (ki2ChDoneAbort ℓ Pt R w) oa' (fuel, rem, rCaps, snap)))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (mprimCoinStage1Loop ℓ Pt w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game)
            R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa' fuel snap)) := by
    intro oa'
    induction oa' using OracleComp.inductionOn with
    | pure b =>
        intro fuel rem rCaps snap _ _ hLoopH _ hQB
        have hCDH := match fuel, hLoopH with | 0, h => h | _ + 1, h => h.1
        dsimp only [kiFold, mprimCoinStage1Loop, OracleComp.construct_pure]
        refine hCD b fuel rem rCaps snap hCDH fun ix => ?_
        have h0 := hQB ix
        simpa only [simulateQ_pure, runRAMStage1Loop, OracleComp.construct_pure, bind_assoc, pure_bind, hCAOut] using h0
    | query_bind t mx ih =>
        intro fuel rem rCaps snap hfl hAdv hLoopH hHon hQB
        rcases t with u | (mpq | kq)
        · change CoupPure _
            (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
              ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (.inl u)) : OracleComp _ _) >>= _))
            (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
              ((liftM (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u)) : OracleComp _ _) >>= _))
          rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictAnsToHonestMPrim,
            Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest, restrictHonest]
          refine CoupPure.bind (CoupPure.refl _) fun v₁ v₂ hv => by
            subst hv
            refine ih v₁ fuel rem rCaps snap hfl (advGameBounded_unif_step hAdv v₁) hLoopH hHon fun ix => ?_
            have h0 := hQB ix
            rw [simMPrimAdv_inl_bind, runRAMStage1Loop_rand, bind_assoc, simulateQ_bind, simulateQ_spec_query] at h0
            dsimp only [restrictAnsAt] at h0
            simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 v₁
        · change CoupPure _
            (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) ((kiPrimEnv_shcr ℓ Pt).simMPrim mpq >>= _))
            (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
              ((liftM (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq)) : OracleComp _ _) >>= _))
          rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
          dsimp only [kiPrimEnv_shcr, restrictAnsToHonestMPrim,
            Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest, restrictHonest]
          rw [simulateQ_spec_query]
          dsimp only [Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest]
          rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
          refine CoupPure.bind (CoupPure.refl _) fun s₁ s₂ hs => by
            subst hs; simp only [Function.comp_apply, pure_bind]
            have hSimEq : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq))) : OracleComp _ _) >>= mx) =
                (liftM (mprimProbImpl ℓ Pt MP mpq) : OracleComp (unifSpec + keyIndSpec S) _) >>=
                  fun a' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a') := by
              rw [simulateQ_bind, simulateQ_spec_query]; rcases mpq with _ | _ <;> rfl
            have haMem : s₁.1 ∈ support (mprimProbImpl ℓ Pt MP mpq) := by rcases mpq with _ | _ <;> exact s₁.2.1
            refine ih s₁.1 fuel rem rCaps snap hfl (advGameBounded_mprim_step hAdv haMem) hLoopH hHon fun ix => ?_
            have h0 := hQB ix
            rw [hSimEq, ← liftComp_eq_liftM, runRAMStage1Loop_liftComp_bind, liftComp_eq_liftM,
              bind_assoc, simulateQ_bind, aflSimulateQ_restrictAnsAt_liftM_probComp] at h0
            exact aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp) _ h0 haMem
        · have hSimK : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))) : OracleComp _ _) >>= mx) =
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : OracleComp _ _) >>=
                fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a) := by
            rw [simulateQ_bind, simulateQ_spec_query]; rfl
          cases fuel with
          | zero =>
              dsimp only [kiFold, ki2PreStepAbort, mprimCoinStage1Loop, OracleComp.construct_query_bind]
              rw [hCAOutDef]
              refine hCD false 0 rem rCaps snap hLoopH fun ix => ?_
              have h0 := hQB ix; rw [hSimK, runRAMStage1Loop_query_zero] at h0
              simpa [hCAOutDef, hCAOut, bind_assoc] using h0
          | succ fuel' =>
              obtain ⟨hFitK, hRemPos, hAdvNext⟩ := advGameBounded_keyInd_step hAdv
              have hPreH := hLoopH.2 kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos (by rw [hGame]; exact hFitK)
              rw [hGame] at hPreH
              have hEncEq : ws.game.encQ kq = BitCodec.encode kq := by rw [hGame]; rfl
              have hStepEq : stepFuel w R.tPre R.tPreK ws.game kq = stepFuel w R.tPre R.tPreK (keyIndGame S) kq := by rw [hGame]
              have hDecEq : ∀ bs, ws.game.decR kq bs = (keyIndGame S).decR kq bs := fun _ => by rw [hGame]
              let K_qb_pre (ix : X₂) (p : List Bool × RAMSnapshot R.r) : OracleComp (unifSpec + primSpec) Bytes :=
                (match p.1 with
                  | true :: chBits => pure (ws.cCh.decodeOut chBits,
                      RAMTransducerMid.paused kq p.2 (fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)))
                  | false :: respBits =>
                      runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                        (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
                        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx ((keyIndGame S).decR kq respBits))) fuel' p.2
                  | [] =>
                      runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                        (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
                        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx ((keyIndGame S).decR kq []))) fuel' p.2) >>=
                  fun q => R.eval2Kernel w RAMMacros.none ws q.2 ix.1 qFuel₂
              have hQBPre : ∀ ix : X₂,
                  IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
                    (evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
                      (stepFuel w R.tPre R.tPreK (keyIndGame S) kq) snap (BitCodec.encode kq) >>= K_qb_pre ix))
                    (fun t => t.isRight = true) (rCaps 0) := fun ix => by
                have h0 := hQB ix; rw [hSimK, runRAMStage1Loop_query_succ, bind_assoc] at h0
                convert h0 using 2; rw [hEncEq, hStepEq]
                exact bind_congr fun p => by rcases p with ⟨_ | ⟨_ | _, _⟩, _⟩ <;> simp [K_qb_pre, hDecEq]
              dsimp only [kiFold, ki2PreStepAbort, mprimCoinStage1Loop, OracleComp.construct_query_bind]
              simp only [show ¬(rem (keyIndQueryKind kq) = 0) by omega, ↓reduceIte, hEncEq, hStepEq, simulateQ_bind]
              refine ki2PhaseAbortStep ℓ Pt hP hSpqr hx₂0 R.handlePreP _ snap (BitCodec.encode kq) _ _ _
                K_qb_pre rCaps hPreH hQBPre fun outBits c_end rCaps' hPost hMem hQBNext => ?_
              have hResp := hHon.2 kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos
                (by rw [hGame]; exact hFitK) (outBits, ⟨c_end.data, c_end.touched⟩) (by rw [hStepEq, hEncEq]; exact hMem)
              rw [hGame] at hResp
              rcases outBits with _ | ⟨_ | _, tl⟩
              · exact False.elim hResp
              · obtain ⟨hCan, hLen, hHonNext⟩ := hResp
                dsimp only
                simp only [hLen, eq_true hCan, ↓reduceDIte]
                rw [hDecEq]
                exact ih ((keyIndGame S).decR kq tl) fuel'
                  (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
                  rCaps' ⟨c_end.data, c_end.touched⟩ (by omega) (hAdvNext _) hPost.2.2 hHonNext
                  fun ix => by simpa only [K_qb_pre] using hQBNext ix
              · obtain ⟨_, hPausedHR⟩ := hResp
                simp only [simulateQ_pure]
                refine CoupPure.pure ⟨by rw [hCCh], rfl, rfl, fun _ => rfl, hPost.2.2, hPausedHR, fun a => ?_, fun x₂ hx₂ => ?_⟩
                · obtain ⟨hT, hK, hFt⟩ := hAdvNext a
                  exact ⟨isQueryBoundP_mono_nat hT (by omega), hK, hFt⟩
                · have h0 := hQBNext ⟨x₂, hx₂⟩; dsimp only [K_qb_pre] at h0; simp only [pure_bind] at h0; exact h0
  have hInitH := hChainByKind x₁ (by rw [hCIn₁]; exact hX₁IO); rw [hCIn₁] at hInitH
  unfold mprimStage1Abort mprimStage1; rw [hCIn₁, simulateQ_bind]
  dsimp only [TwoStageRAMTransducer.eval1Kernel] at hRQB; rw [hCIn₁] at hRQB
  refine ki2PhaseAbortStep ℓ Pt hP hSpqr hx₂0 R.initP _ (RAMSnapshot.empty R.r) (BitCodec.encode x₁) _ _ _
    (fun ix p => runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa) qFuel₁ p.2 >>=
      fun q => R.eval2Kernel w RAMMacros.none ws q.2 ix.1 qFuel₂)
    ![qPrimR, 0, 0, 0] hInitH (fun ix => by have h0 := hRQB ix.1 ix.2; rw [bind_assoc] at h0; exact h0)
    fun outBits c_init rCaps₁ hPost₀ hMem₀ hQB₁ => ?_
  have hHon₀ := hHonResp x₁ hHonX₁ (outBits, ⟨c_init.data, c_init.touched⟩) (by rw [hCIn₁]; exact hMem₀)
  exact hLoop oa qFuel₁ counts rCaps₁ ⟨c_init.data, c_init.touched⟩ hFuelLe hAdvBnd hPost₀.2.2 hHon₀ hQB₁

/-- Exact Stage-2 honest-oracle equality: for any `Ki2MidHonest`-coupled `(midAbort, mid)` and
honest `x₂`, `mprimStage2Abort` NEVER aborts and agrees identically with `some <$> mprimStage2`! -/
theorem mprimStage2Abort_honest_eq (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup}
    {MP : ModelPrimBundle ℓ Pt} (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : TwoStageRAMTransducer) (w n qFuel₂ qRes qFin : ℕ) (hn1 : 1 ≤ n)
    (qPostK : Fin 2 → ℕ) (Sp : ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (hGame : ws.game = keyIndGame S)
    (hCIn₂ : ∀ x : Bytes × Bytes, ws.cIn₂.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b])
    (hCAOutDef : ws.cAOut.defaultVal = false)
    (hCOut : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault [] bs)
    (honestIn₂ : Bytes → (Bytes × Bytes) → Prop) (ch : Bytes)
    {midAbort : Ki2MidAbort ℓ Pt S R.r}
    {mid : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r}
    (hMid : Ki2MidHonest ℓ Pt MP R w n qFuel₂ qRes qFin qPostK Sp ws honestIn₂ ch midAbort mid)
    (x₂ : Bytes × Bytes) (hHonX₂ : honestIn₂ ch x₂) (hX₂IO : (BitCodec.encode x₂).length ≤ keyIndNIO n) :
    simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) (mprimStage2Abort ℓ Pt R w n qFuel₂ midAbort x₂) =
      some <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimStage2 ℓ Pt R w ws mid x₂ qFuel₂) := by
  have hFin : ∀ (b : Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp primAnsBudget
        (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp) ∧
          (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
        snap (b :: BitCodec.encode x₂) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap (b :: BitCodec.encode x₂) >>=
            fun p => pure (ws.cOut.decodeOut p.1)))
        (fun t => t.isRight = true) (rCaps 0) →
      simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
          (ki2FinishAbort ℓ Pt R w x₂ b (fuel, rem, rCaps, snap)) =
        some <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
              (ws.cAOut.encode b ++ ws.cIn₂.encode x₂)) >>= fun p => pure (ws.cOut.decodeOut p.1)) := by
    intro b fuel rem rCaps snap hFinH hFinQB
    rw [hCAOut, hCIn₂, List.singleton_append, simulateQ_bind, map_bind]
    refine CoupPure.eq (ki2PhaseAbortStep ℓ Pt hP hSpqr () R.finishP _ snap (b :: BitCodec.encode x₂) _ _ _
      (fun _ p => pure (ws.cOut.decodeOut p.1)) rCaps hFinH (fun _ => hFinQB) fun _ _ _ _ _ _ => ?_)
    simp only [simulateQ_pure, map_pure, hCOut]; exact CoupPure.pure rfl
  rcases midAbort with _ | ⟨b₁, rem₁, rCaps₁, snap₁⟩ | ⟨kq₁, cont₁, rem₁, rCaps₁, snap₁⟩ <;>
    rcases mid with ⟨b₂, snap₂⟩ | ⟨t₂ | kq₂, snap₂, cont₂⟩ <;> try exact False.elim hMid
  · obtain ⟨rfl, rfl, hDoneH, hDoneQB⟩ := hMid
    have hH := hDoneH x₂ (by rw [hCIn₂]; exact hX₂IO); rw [hCAOut, hCIn₂] at hH
    have hQ := hDoneQB x₂ hX₂IO; dsimp only [TwoStageRAMTransducer.eval2Kernel] at hQ; rw [hCAOut, hCIn₂] at hQ
    exact hFin b₁ 0 rem₁ rCaps₁ snap₁ hH hQ
  · obtain ⟨rfl, rfl, hContEq, hPausedH, hPausedHR, hAdvCont, hQB2⟩ := hMid
    have hContFun : cont₁ = cont₂ := funext hContEq; subst hContFun
    have hPostLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
        (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
        AdvGameBounded (keyIndGame S) fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') →
        RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp primAnsBudget x₂ fuel rem snap →
        RAMStage2PostLoopHonestResp ws R w RAMMacros.none 2 n PrimAnsHonest fuel rem snap →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') fuel snap >>= fun q =>
              evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin q.2
                (ws.cAOut.encode q.1 ++ ws.cIn₂.encode x₂) >>= fun r => pure (ws.cOut.decodeOut r.1)))
          (fun t => t.isRight = true) (rCaps 0) →
        simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
            (kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PostStepAbort ℓ Pt R w n x₂)
              (ki2FinishAbort ℓ Pt R w x₂) oa' (fuel, rem, rCaps, snap)) =
          some <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (mprimCoinHandleLoop ℓ Pt w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game)
              ws.game ws.cAOut oa' fuel snap >>= fun q =>
              simulateQ (embedPrimOnly ℓ Pt)
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin q.2
                  (ws.cAOut.encode q.1 ++ ws.cIn₂.encode x₂)) >>= fun r => pure (ws.cOut.decodeOut r.1)) := by
      intro oa'
      induction oa' using OracleComp.inductionOn with
      | pure b =>
          intro fuel rem rCaps snap _ hPL _ hQB
          have hFH := (match fuel, hPL with | 0, h => h | _ + 1, h => h.1) b (by rw [hCAOut]; exact hn1)
          rw [hCAOut, hCIn₂] at hFH
          dsimp only [kiFold, mprimCoinHandleLoop, OracleComp.construct_pure]; simp only [pure_bind]
          refine hFin b fuel rem rCaps snap hFH ?_
          simpa only [simulateQ_pure, runRAMHandleLoop, OracleComp.construct_pure, pure_bind,
            hCAOut, hCIn₂, List.singleton_append] using hQB
      | query_bind t mx ih =>
          intro fuel rem rCaps snap hAdv hPL hHon hQB
          rcases t with u | (mpq | kq)
          · change simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
                ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (.inl u)) : OracleComp _ _) >>= _) =
              some <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                (((liftM (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u)) : OracleComp _ _) >>= _) >>= _)
            rw [simulateQ_bind, simulateQ_spec_query, bind_assoc, simulateQ_bind, simulateQ_spec_query, map_bind]
            dsimp only [restrictAnsToHonestMPrim,
              Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest, restrictHonest]
            refine bind_congr fun v => ih v fuel rem rCaps snap (advGameBounded_unif_step hAdv v) hPL hHon ?_
            rw [simMPrimAdv_inl_bind, runRAMHandleLoop_rand, bind_assoc, simulateQ_bind, simulateQ_spec_query] at hQB
            dsimp only [restrictAnsAt] at hQB
            simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2 v
          · change simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) ((kiPrimEnv_shcr ℓ Pt).simMPrim mpq >>= _) =
              some <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                (((liftM (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq)) : OracleComp _ _) >>= _) >>= _)
            rw [simulateQ_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query, map_bind]
            dsimp only [kiPrimEnv_shcr, restrictAnsToHonestMPrim,
              Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest, restrictHonest]
            rw [simulateQ_spec_query]
            dsimp only [Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest]
            rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
            refine bind_congr fun s => ?_
            simp only [Function.comp_apply, pure_bind]
            have hSimEq : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq))) : OracleComp _ _) >>= mx) =
                (liftM (mprimProbImpl ℓ Pt MP mpq) : OracleComp (unifSpec + keyIndSpec S) _) >>=
                  fun a' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a') := by
              rw [simulateQ_bind, simulateQ_spec_query]; rcases mpq with _ | _ <;> rfl
            have haMem : s.1 ∈ support (mprimProbImpl ℓ Pt MP mpq) := by rcases mpq with _ | _ <;> exact s.2.1
            refine ih s.1 fuel rem rCaps snap (advGameBounded_mprim_step hAdv haMem) hPL hHon ?_
            rw [hSimEq, ← liftComp_eq_liftM, runRAMHandleLoop_liftComp_bind, liftComp_eq_liftM,
              bind_assoc, simulateQ_bind, aflSimulateQ_restrictAnsAt_liftM_probComp] at hQB
            exact aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp) _ hQB haMem
          · have hSimK : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))) : OracleComp _ _) >>= mx) =
                (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : OracleComp _ _) >>=
                  fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a) := by
              rw [simulateQ_bind, simulateQ_spec_query]; rfl
            cases fuel with
            | zero =>
                dsimp only [kiFold, ki2PostStepAbort, mprimCoinHandleLoop, OracleComp.construct_query_bind]
                simp only [pure_bind, hCAOutDef]
                have hFH := hPL false (by rw [hCAOut]; exact hn1); rw [hCAOut, hCIn₂] at hFH
                refine hFin false 0 rem rCaps snap hFH ?_
                rw [hSimK, runRAMHandleLoop_query_zero] at hQB; simpa [hCAOutDef, hCAOut, hCIn₂] using hQB
            | succ fuel' =>
                obtain ⟨hFitK, hRemPos, hAdvNext⟩ := advGameBounded_keyInd_step hAdv
                have hPostH := hPL.2 kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos (by rw [hGame]; exact hFitK)
                rw [hGame] at hPostH
                have hEncEq : ws.game.encQ kq = BitCodec.encode kq := by rw [hGame]; rfl
                have hStepEq : stepFuel w R.tPost R.tPostK ws.game kq = stepFuel w R.tPost R.tPostK (keyIndGame S) kq := by rw [hGame]
                have hDecEq : ∀ bs, ws.game.decR kq bs = (keyIndGame S).decR kq bs := fun _ => by rw [hGame]
                dsimp only [kiFold, ki2PostStepAbort, mprimCoinHandleLoop, OracleComp.construct_query_bind]
                simp only [show ¬(rem (keyIndQueryKind kq) = 0) by omega, ↓reduceIte, hEncEq, hStepEq]
                rw [bind_assoc, simulateQ_bind, map_bind]
                refine CoupPure.eq (ki2PhaseAbortStep ℓ Pt hP hSpqr () R.handlePostP _ snap (BitCodec.encode kq) _ _ _
                  (fun _ p => runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                      (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
                      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx ((keyIndGame S).decR kq p.1))) fuel' p.2 >>=
                    fun q => evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin q.2
                      (ws.cAOut.encode q.1 ++ ws.cIn₂.encode x₂) >>= fun r => pure (ws.cOut.decodeOut r.1))
                  rCaps hPostH
                  (fun _ => by rw [hSimK, runRAMHandleLoop_query_succ, bind_assoc] at hQB; simpa only [hEncEq, hStepEq, hDecEq] using hQB)
                  fun outBits c_end rCaps' hPost hMem hQBNext => ?_)
                have hResp := hHon kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos
                  (by rw [hGame]; exact hFitK) (outBits, ⟨c_end.data, c_end.touched⟩) (by rw [hStepEq, hEncEq]; exact hMem)
                rw [hGame] at hResp; obtain ⟨hCan, hLen, hHonNext⟩ := hResp
                dsimp only; simp only [hLen, eq_true hCan, ↓reduceDIte]; rw [hDecEq]
                exact CoupPure.of_eq (ih ((keyIndGame S).decR kq outBits) fuel'
                  (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
                  rCaps' ⟨c_end.data, c_end.touched⟩ (hAdvNext _) hPost.2.2 hHonNext (hQBNext ()))
    have hResH := hPausedH x₂ (by rw [hCIn₂]; exact hX₂IO); rw [hCIn₂] at hResH
    have hDecEq : ∀ bs, ws.game.decR kq₁ bs = (keyIndGame S).decR kq₁ bs := fun _ => by rw [hGame]
    dsimp only [mprimStage2Abort, mprimStage2]; rw [hCIn₂, simulateQ_bind, map_bind]
    refine CoupPure.eq (ki2PhaseAbortStep ℓ Pt hP hSpqr () R.resumeP _ snap₁ (BitCodec.encode x₂) _ _ _
      (fun _ p => runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (cont₁ ((keyIndGame S).decR kq₁ p.1))) qFuel₂ p.2 >>=
        fun q => evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin q.2
          (ws.cAOut.encode q.1 ++ ws.cIn₂.encode x₂) >>= fun r => pure (ws.cOut.decodeOut r.1))
      rCaps₁ hResH
      (fun _ => by have hQ := hQB2 x₂ hX₂IO; dsimp only [TwoStageRAMTransducer.eval2Kernel] at hQ; simpa only [hCIn₂, hDecEq, bind_assoc] using hQ)
      fun respBits c_res rCaps₂ hPost hMem hQBNext => ?_)
    have hResp := hPausedHR x₂ hHonX₂ (respBits, ⟨c_res.data, c_res.touched⟩) (by rw [hCIn₂]; exact hMem)
    rw [hGame] at hResp; obtain ⟨hCan, hLen, hHonPost⟩ := hResp
    dsimp only; simp only [hLen, eq_true hCan, ↓reduceDIte]; rw [hDecEq, ← hCIn₂ x₂]
    exact CoupPure.of_eq (hPostLoop (cont₁ ((keyIndGame S).decR kq₁ respBits)) qFuel₂ rem₁ rCaps₂
      ⟨c_res.data, c_res.touched⟩ (hAdvCont _) hPost.2.2 hHonPost (hQBNext ()))

end SemanticAbort

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2
