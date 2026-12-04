/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon -- proof-setup: allow-public-import CoupPureQB4, KiInnerSub, kiPrimEnv_sigDdh, evalPhaseAbort, regKiFuel appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public description bounds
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
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Mathlib.Tactic.Linarith

/-!
# Flat Multi-Stage 1-Stage KeyInd Closer (`FlatKeyIndClose1`: `GapSig` & `GapDh`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Closes any `depth ≤ 6` `KiInnerSub` (covering Model `d = 1`: `A → R_kind`, CLI `d = 2`:
`A → R_adapt → R_kind`, and direct `d = 0`: `B`) flatly alongside an outer 1-stage PQXDH
`KeyInd` transducer `R` (`R_sig` for `GapSigEufCma`, `R_gdh` for `GapDhWithSign`) in a single
banked word-RAM program (`CapMode.fourSum2`, 3 query-dispatch blocks) with:
* **Exponent `1` on `ramLinkFactor` (`512 * ramProgramBits p_A`)** and strictly additive
  `RelocTight` relocated stage sizes (`relocTransducer1BitsTight R`, ZERO nested `1024×` blowup!).
* **Unconditional syntactic 4-class `IsQueryBoundP`** via `threeBlock_isQueryBoundP_fourSum2`.
* **Exact `restrictHonest (MPrimSigDdhHonest ℓ Pt MP)` equivalence** to `mprimEval1` via
  `mprimEval1Abort_honest_eq_some`, closing directly into `GapSigMPrimRAMWithin` /
  `GapDhMPrimRAMWithin` via `KeyIndMPrimRouting.{gapSig,gapDh}_adv_le_of_mprimEval1`.
* **Both parametric `T_H` theorems (`flatLink_gapSig_mprim`, `flatLink_gapDh_mprim`)** for
  arbitrary `dispFuel` AND **`_at_pqxdhTimeH` corollaries** matching `pqxdhTimeH` verbatim when
  `dispFuel ≤ 6` (`≤ 64` query sites per phase).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMKindBudget RAMMacros
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt
  TargetRAMWithin TransducerWireSpec WireCodec ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma linkOverhead natFieldBits natToBits
  nativeGameCodec nativeWire packBits ramInstrBits ramInstrPreCost ramKindIO ramLoad ramProgramBits
  ramQueryIOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin ramTime ramTime0
  ramTimeK ramWireMax restrictAnsAt runRAMHandleLoop runnerIOK specAnsAt stepFuel supportAnsAt
  unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign
  GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KeyIndAdversary KeyIndQuery PrimQuery QueryBudget
  Setup gapDhOracleSpec isDdhChalQuery isPrimQuery isSigChalQuery keyIndSpec primSpec
  sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit
  sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded pqxdhTimeH primAnsBudget
  ramWireMin sigAndDdhAnsBudget)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (GapDhMPrimRAMWithin GapSigMPrimRAMWithin MPrimGA
  ModelPrimBundle SessPrimBundle mprimAnsBudget routeMPrimToSigDdh sessPrimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  KeyIndAdvOK RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMHandleLoopHaltsByKind
  RAMHandleLoopHonestResp RAMPhaseHaltsAt RAMRedForAbstract SigDdhAnsHonest SigInHonest
  gdhChalPreds isGameKind isQueryBoundP_add_of_or isQueryBoundP_mono_pred
  keyIndBoundedAdv_advGameBounded keyIndNIO liftChalPred pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (MPrimAnsHonest
  MPrimSigDdhHonest coupPure_restrictHonest_of_ansAt embedSigDdh gapDh_adv_le_of_mprimEval1
  gapSig_adv_le_of_mprimEval1 isQueryBoundP_routeMPrimToSigDdh_ddh_of
  isQueryBoundP_routeMPrimToSigDdh_prim_of isQueryBoundP_routeMPrimToSigDdh_sig_of mprimEval1
  mprimHandleLoop mprimProbImpl mprimSigDdhHonest_shortAnsAt mprimSigDdh_shortAns_nonempty)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow natFieldBits_mono ramExec ramExec_det_halt ramExec_step
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec
  RAMDataFits ShortAnsNonemptyAt ValidCapTarget and_one_eq_zero_iff and_two_eq_zero_iff capReg
  capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredFourSum2 constBootHeader constBootHeader_exec
  constBootHeader_length copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem
  exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true
  exec_const exec_copy exec_jump exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA
  isProtectedCapReg leafBitTag linkRegs modeSpec_fourSum2 natFieldBits_pos_two
  not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_length
  packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length queryDispatchLen
  ramDataFits_empty ramDataFits_ramLoad ramInstrBits_ge_six ramRunHaltsAt_of_supportAnsAt regALen
  regAOut regAPtr regBank regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage
  regTmp1 regTmp2 regTmp3 regW regZero supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA
  sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length unpackWords_zero
  wordsFor_ge wordsFor_le_self wordsFor_mono wordsFor_succ wordsFor_zero writeWords_cons
  writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispFuel advQuerySitesAux eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left np_ramRunHaltsAt_iff progAllowed_append progAllowed_cons
  progAllowed_nil unpackWords_writeWords_packBits zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed
  halts_and_eqOnAnsAt_of_coup hubPassEntryPC primHubTailCode primHubTailCode_length
  primHubTailCode_progAllowed queryDispatch_exec_short regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  decode_sum_eq_inl decode_sum_inl_cons isHubSavedReg_fR regSmall_cap regSmall_fR regSmall_sys
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC bankSz constBootHeader_progSmallC
  copyWordsCode_progSmallC embStage embStage_injective extractBoolBitCode_progSmallC hrChain
  hubBuf1Addr hubBuf2Addr immCapC isSavedAbove_mono isSavedMemAbove_mono primHubTailCode_progSmallC
  progSmallC_append queryDispatchCode_progSmallC rChain ramInstrBits_sum_le_of_progSmallC
  regSmall_fR_chain sBit slotBase stageBank zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isSavedBelow_ne_high_fR isSavedMemBelow_not_highSlot isSavedMemBelow_not_hub
  isSavedMemBelow_not_stageBank upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero
  relocCallDisp2_exec relocCallDispPC2 relocCallUnit2 relocCallUnit2_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainStages (loadBoolForStageCode
  loadBoolForStageCode_exec loadBoolForStageCode_length loadBoolForStageCode_progAllowed
  loadBoolForStageCode_progSmallC loadGQWordsAtStageBankCode loadGQWordsAtStageBankCode_exec
  loadGQWordsAtStageBankCode_length loadGQWordsAtStageBankCode_progAllowed
  loadGQWordsAtStageBankCode_progSmallC relocCallDispPC2_stage_bounds relocCallUnit2_stage_length
  stageUnitLen2 stepFuel_le_tStep)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (halts_and_eqOnAnsAt_of_coup_noQ
  natFieldBits_linkRegs_rChain_le)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (pqChalAnsBudget_eq_sigAndDdh)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocCallUnit2_instrSum_le_sites_immCapC
  relocPhaseBitsTight relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_liftM_prob_mem
  aflSimulateQ_restrictAnsAt_liftM_probComp)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (runRAMHandleLoop_liftComp_bind)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiInnerSub KiPrimEnv
  KiSavedAbove isQueryBoundP_inr_step4 kiFold kiFold_bind kiFold_congr_support kiPrimEnv_sigDdh
  mprimCls)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (advGameBounded_keyInd_step
  advGameBounded_mprim_step advGameBounded_unif_step evalPhaseAbort evalPhaseAbort_bind
  evalPhaseAbort_honest_step evalPhaseAbort_pure fastShiftLeft1Code fastShiftLeft1Code_exec
  fastShiftLeft1Code_length fastShiftLeft1Code_progAllowed fastShiftLeft1Code_progSmallC
  fastShiftRight1Code fastShiftRight1Code_exec fastShiftRight1Code_length
  fastShiftRight1Code_progAllowed fastShiftRight1Code_progSmallC isQueryBoundP_evalPhaseAbort
  isQueryBoundP_kiFold_gen isQueryBoundP_kiPrimEnv_sigDdh_step kiAbortCode kiAbortCode_exec
  kiAbortCode_length kiAbortCode_progAllowed kiAbortCode_progSmallC kiAbortSlot kiFold_congr_eqOnAnsAt
  kiKindGuardCode kiKindGuardCode_exec kiKindGuardCode_length kiKindGuardCode_progAllowed
  kiKindGuardCode_progSmallC kiRPrimCall_exec kiReg_isHubSavedReg kiReg_kiSavedAbove
  kiReg_ne_embStage kiReg_ne_isSavedBelow kiReg_ne_of_ne kiSlot_isSavedMemAbove
  kiSlot_not_isSavedMemBelow ki_geom_immCapC regKi3 regKiDdhRem regKiFuel regKiMask regKiPrimRem
  regKiRem0 regKiRem1 regKiSaveOut regKiSavePh regKiSigRem regKiWSub1 relocCallUnit2_exec_abortQB4
  relocCallUnit2_regBank_length shortAnsAt_keyInd_of_enc threeBlock_isQueryBoundP_fourSum2)

/-! ## §1. Program Layout, Lengths, `ProgAllowed`, `ProgSmallC`, & Description Bounds -/

section ProgramLayout

/-- `14`-instruction 3-way router for `R : OracleRAMTransducer` over `primSpec + sigAndDdhSpec`:
* `.inl` (bit `0 = false`): checks/decrements `regKiPrimRem` (`5` steps) and falls through to
  `fastShiftLeft1Code` (`rCallPC + 14`).
* `.inr (.inl _)` (bits `0, 1 = true, false`, `sigOracleSpec`): checks/decrements `regKiSigRem`
  (`9` steps) and jumps to `rChalPrepPC`.
* `.inr (.inr _)` (bits `0, 1 = true, true`, `gapDhOracleSpec`): checks/decrements `regKiDdhRem`
  (`9` steps) and jumps to `rChalPrepPC`. -/
@[expose] def ki1RouterCode {r_A : ℕ} (abortPC rChalPrepPC basePC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .load regTmp1 regAPtr,
    .bin .and regTmp2 regTmp1 regOne,
    .branch (.eq regTmp2 regZero) (basePC + 12),
    .const regTmp3 2,
    .bin .and regTmp2 regTmp1 regTmp3,
    .branch (.eq regTmp2 regZero) (basePC + 9),
    .branch (.eq regKiDdhRem regZero) abortPC,
    .bin .sub regKiDdhRem regKiDdhRem regOne,
    .jump rChalPrepPC,
    .branch (.eq regKiSigRem regZero) abortPC,
    .bin .sub regKiSigRem regKiSigRem regOne,
    .jump rChalPrepPC,
    .branch (.eq regKiPrimRem regZero) abortPC,
    .bin .sub regKiPrimRem regKiPrimRem regOne ]

@[simp] theorem ki1RouterCode_length {r_A : ℕ} (abortPC rChalPrepPC basePC : ℕ) :
    (ki1RouterCode (r_A := r_A) abortPC rChalPrepPC basePC).length = 14 := rfl

theorem ki1RouterCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (abortPC rChalPrepPC basePC : ℕ)
    (hAb : tgtOK abortPC) (hCh : tgtOK rChalPrepPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 14 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (ki1RouterCode abortPC rChalPrepPC basePC) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p18 : isProtectedCapReg (regTmp3 (r_R := rChain) (r_A := r_A)) = false := rfl
  have pP  : isProtectedCapReg (regKiPrimRem (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pS  : isProtectedCapReg (regKiSigRem  (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pD  : isProtectedCapReg (regKiDdhRem  (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have t9  := hIn (basePC + 9)  (by omega) (by omega)
  have t12 := hIn (basePC + 12) (by omega) (by omega)
  simp [ki1RouterCode, ProgAllowed, InstrAllowed, p16, p17, p18, pP, pS, pD, hAb, hCh, t9, t12]

theorem ki1RouterCode_progSmallC {r_A abortPC rChalPrepPC basePC : ℕ}
    (hAb : abortPC < immCapC) (hCh : rChalPrepPC < immCapC) (hPC : basePC + 14 < immCapC) :
    ProgSmallC (ki1RouterCode (r_A := r_A) abortPC rChalPrepPC basePC) := by
  have h2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  simp [ki1RouterCode, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain,
    regKiPrimRem, regKiSigRem, regKiDdhRem, hAb, hCh, h2,
    show basePC + 9 < immCapC by omega, show basePC + 12 < immCapC by omega]

/-- `29`-instruction post-boot initialization: sets constants and software caps, copies
`[0 .. 1 + wordsFor w ramWireMin)` from Bank `0` into `stageBank w j`, zeros Bank `0`'s loaded
input prefix back to `0` for `sub`, and jumps to `initPC`. -/
@[expose] def ki1BootCode {r_A : ℕ} (w : ℕ) (j : Fin 8)
    (qFuel cnt0 cnt1 qPrimR qSigR qDdhR initPC bootPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .const regKi3 3,
    .const regKiWSub1 (w - 1),
    .const regKiMask (2 ^ (w - 1) - 1),
    .const regKiFuel qFuel,
    .const regKiRem0 cnt0,
    .const regKiRem1 cnt1,
    .const regKiPrimRem qPrimR,
    .const regKiSigRem qSigR,
    .const regKiDdhRem qDdhR,
    .const regBank (stageBank w j),
    .const regKiSavePh 0,
    .const regSrcB 0,
    .const regOutPtr (stageBank w j),
    .const regOutLen (1 + wordsFor w ramWireMin) ] ++
  copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + 14) ++
  zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin) (bootPC + 22) ++
  [ .jump initPC ]

@[simp] theorem ki1BootCode_length {r_A : ℕ} (w : ℕ) (j : Fin 8)
    (qFuel cnt0 cnt1 qPrimR qSigR qDdhR initPC bootPC : ℕ) :
    (ki1BootCode (r_A := r_A) w j qFuel cnt0 cnt1 qPrimR qSigR qDdhR initPC bootPC).length = 29 := by
  simp [ki1BootCode]

theorem ki1BootCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w : ℕ) (j : Fin 8)
    (qFuel cnt0 cnt1 qPrimR qSigR qDdhR initPC bootPC : ℕ)
    (hInit : tgtOK initPC)
    (hIn : ∀ t, bootPC ≤ t → t ≤ bootPC + 29 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (ki1BootCode w j qFuel cnt0 cnt1 qPrimR qSigR qDdhR initPC bootPC) := by
  have pBk : isProtectedCapReg (regBank   (r_R := rChain) (r_A := r_A)) = false := rfl
  have pSB : isProtectedCapReg (regSrcB   (r_R := rChain) (r_A := r_A)) = false := rfl
  have pOP : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have pOL : isProtectedCapReg (regOutLen (r_R := rChain) (r_A := r_A)) = false := rfl
  have pCu : isProtectedCapReg (regCur    (r_R := rChain) (r_A := r_A)) = false := rfl
  have pT1 : isProtectedCapReg (regTmp1   (r_R := rChain) (r_A := r_A)) = false := rfl
  have pT2 : isProtectedCapReg (regTmp2   (r_R := rChain) (r_A := r_A)) = false := rfl
  have pK3 : isProtectedCapReg (regKi3       (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pKW : isProtectedCapReg (regKiWSub1   (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pKM : isProtectedCapReg (regKiMask    (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pKF : isProtectedCapReg (regKiFuel    (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pK0 : isProtectedCapReg (regKiRem0    (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pK1 : isProtectedCapReg (regKiRem1    (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pKP : isProtectedCapReg (regKiPrimRem (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pKS : isProtectedCapReg (regKiSigRem  (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pKD : isProtectedCapReg (regKiDdhRem  (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pPh : isProtectedCapReg (regKiSavePh  (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  dsimp only [ki1BootCode]
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · simp [ProgAllowed, InstrAllowed, pBk, pSB, pOP, pOL, pK3, pKW, pKM, pKF, pK0, pK1, pKP, pKS,
      pKD, pPh]
  · have t1 := hIn (bootPC + 14 + 8) (by omega) (by omega)
    have t2 := hIn (bootPC + 14 + 1) (by omega) (by omega)
    simp [copyWordsCode, ProgAllowed, InstrAllowed, pCu, pT1, pT2, t1, t2]
  · exact zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin)
      (bootPC + 22) (by simp [pT1]) (by simp [pT2])
      (hIn (bootPC + 22 + 2) (by omega) (by omega)) (hIn (bootPC + 22 + 6) (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hInit]

theorem ki1BootCode_progSmallC {r_A w slotWords : ℕ} (G_geom : BankGeom w slotWords) (j : Fin 8)
    {qFuel cnt0 cnt1 qPrimR qSigR qDdhR initPC bootPC : ℕ}
    (hQF : qFuel < immCapC) (hC0 : cnt0 < immCapC) (hC1 : cnt1 < immCapC)
    (hQP : qPrimR < immCapC) (hQS : qSigR < immCapC) (hQD : qDdhR < immCapC)
    (hInit : initPC < immCapC) (hBoot : bootPC + 29 < immCapC) :
    ProgSmallC (ki1BootCode (r_A := r_A) w j qFuel cnt0 cnt1 qPrimR qSigR qDdhR initPC bootPC) := by
  have hw192 := G_geom.hw_hi
  obtain ⟨_, hBank, _, _, _, _, hMask, hInW⟩ := ki_geom_immCapC G_geom j
  have h3 : (3 : ℕ) < immCapC := by unfold immCapC; decide
  have h0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hW1 : w - 1 < immCapC := by unfold immCapC; omega
  dsimp only [ki1BootCode]
  refine progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain,
      regKi3, regKiWSub1, regKiMask, regKiFuel, regKiRem0, regKiRem1, regKiPrimRem, regKiSigRem,
      regKiDdhRem, regKiSavePh, h3, h0, hW1, hMask, hQF, hC0, hC1, hQP, hQS, hQD, hBank, hInW]
  · exact copyWordsCode_progSmallC regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2
      (bootPC + 14) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)
  · exact zeroWordsCode_progSmallC regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin)
      (bootPC + 22) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (by omega) (by omega)
  · simp [ProgSmallC, InstrSmallC, hInit]

/-- Full layout addresses for `kiClose1Prog` (all 3 `CapMode.fourSum2` query dispatch blocks sit
STRICTLY BEFORE `abortPC < bootPC < subBasePC`, so `sub.mkCode` has zero dispatch blocks at or
after `subBasePC`!). -/
structure KiClose1Layout (r_A w : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) where
  letD : ℕ := queryDispatchLen .fourSum2
  dPC₀ : ℕ := 8
  afterD0 : ℕ := 8 + queryDispatchLen .fourSum2
  rCallPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers)
  rPrimShlPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 14
  dPC₁ : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94
  afterD1 : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2
  phaseRetPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 78
  rChalPrepPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 81
  dPC₂ : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83
  afterD2 : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2
  abortPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 1
  bootPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 5
  subBasePC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34
  initPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen
  uInit : ℕ := stageUnitLen2 r_A j hr₀ R.initP
  initExitPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
    stageUnitLen2 r_A j hr₀ R.initP
  handleEntryPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
    stageUnitLen2 r_A j hr₀ R.initP + 1
  handlePC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
    stageUnitLen2 r_A j hr₀ R.initP + 55
  uHandle : ℕ := stageUnitLen2 r_A j hr₀ R.handleP
  handleExitPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
    stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP
  doneEntryPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
    stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP + 3
  doneDefaultPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
    stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP + 9
  loadFinPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
    stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP + 10
  finPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
    stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP + 16
  uFin : ℕ := stageUnitLen2 r_A j hr₀ R.finishP
  finExitPC : ℕ := 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
    queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
    stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP + 16 +
    stageUnitLen2 r_A j hr₀ R.finishP

/-- The four non-dispatch segments `(seg0, seg1, seg2, seg3)` of `kiClose1Prog`. -/
@[expose] def kiClose1Seg0 {r_A : ℕ} (w : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  [ .const regW w, .jump L.bootPC ]

@[expose] def kiClose1Seg1 {r_A : ℕ} (w : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) (subMkRets : ℕ → List ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0
    (subMkRets L.subBasePC) L.abortPC ++
  ki1RouterCode L.abortPC L.rChalPrepPC L.rCallPC ++
  fastShiftLeft1Code (hubBuf1Addr w) L.rPrimShlPC ++
  [ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ]

@[expose] def kiClose1Seg2 {r_A : ℕ} (w : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  fastShiftRight1Code (hubBuf2Addr w) L.afterD1 ++
  [ .branch (.eq regKiSavePh regZero) (relocCallDispPC2 L.initPC R.initP),
    .branch (.eq regKiSavePh regOne) (relocCallDispPC2 L.handlePC R.handleP),
    .jump (relocCallDispPC2 L.finPC R.finishP),
    .copy regTmp1 regAPtr,
    .copy regTmp2 regAOut ]

@[expose] def kiClose1Seg3 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  [ .jump L.phaseRetPC ] ++
  kiAbortCode w slotWords outLen ++
  ki1BootCode w j qFuel cnt0 cnt1 qPrimR qSigR qDdhR L.initPC L.bootPC ++
  subMkCode L.subBasePC L.handleEntryPC L.doneEntryPC (hubPassEntryPC L.afterD0) L.abortPC ++
  relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
    L.initPC L.rCallPC L.initExitPC L.abortPC R.initP ++
  [ .jump (L.subBasePC + subEntryOff) ] ++
  ([ .branch (.eq regKiFuel regZero) L.doneDefaultPC,
     .bin .sub regKiFuel regKiFuel regOne ] ++
   kiKindGuardCode (upGQSlot w slotWords j.val) L.abortPC (L.handleEntryPC + 2) ++
   loadGQWordsAtStageBankCode w j (L.handleEntryPC + 13) ++
   [ .const regBank (stageBank w j), .const regKiSavePh 1 ]) ++
  relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
    L.handlePC L.rCallPC L.handleExitPC L.abortPC R.handleP ++
  [ .const regTmp1 n,
    .branch (.lt regTmp1 regALen) L.abortPC,
    .jump (L.subBasePC + subQRetOff) ] ++
  (extractBoolBitCode (sBit j) L.doneEntryPC ++ [ .jump L.loadFinPC ]) ++
  [ .const (sBit j) 0 ] ++
  (loadBoolForStageCode w j ++ [ .const regBank (stageBank w j), .const regKiSavePh 2 ]) ++
  relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
    L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP ++
  [ .halt regAPtr regALen ]

/-- Complete 3-block `CapMode.fourSum2` flat-linked program for `GapSig` / `GapDh`. -/
@[expose] def kiClose1Prog {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  constBootHeader w (qPrimR + cExec) cExec qSigR qDdhR ++
  kiClose1Seg0 w j R hr₀ subCodeLen subNumCallers ++
  queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₀ ++
  kiClose1Seg1 w j R hr₀ subCodeLen subNumCallers subMkRets ++
  queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₁ ++
  kiClose1Seg2 w j R hr₀ subCodeLen subNumCallers ++
  queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₂ ++
  kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
    n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen

theorem kiClose1Seg0_length {r_A w : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) :
    (kiClose1Seg0 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = 2 := rfl

theorem kiClose1Seg1_length {r_A w : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers) :
    (kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets).length =
      448 + 2 * subNumCallers + 94 := by
  simp [kiClose1Seg1, primHubTailCode_length, hRetLen]

theorem kiClose1Seg2_length {r_A w : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) :
    (kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = 83 := by
  simp [kiClose1Seg2]

/-- Unconditional syntactic 4-class `IsQueryBoundP` for `kiClose1Prog` on all 4 classes of
`(primSpec + sessPrimSpec ℓ Pt) + (sigOracleSpec + gapDhOracleSpec)`. -/
theorem kiClose1Prog_queryBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {In Out : Type} [BitCodec In] [BitCodec Out]
    {r_A w slotWords : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubAllow : ∀ {tgtOK : ℕ → Prop} (b q h m f : ℕ),
      tgtOK q → tgtOK h → tgtOK m → tgtOK f → (∀ t, b ≤ t → tgtOK t) →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (subMkCode b q h m f))
    (n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen T : ℕ)
    (hw : 2 ≤ w) (cls : Fin 4) (dOut : Out) (x : In) :
    IsQueryBoundP
      (evalOracleRAM (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w RAMMacros.none
        (kiClose1Prog w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
          subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen)
        dOut T x)
      (fun t => liftPred (clsPredFourSum2 cls) t = true)
      ((![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls) := by
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  have hS0Len : (kiClose1Seg0 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = 2 :=
    kiClose1Seg0_length j R hr₀ subCodeLen subNumCallers
  have hS1Len : (kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets).length =
      448 + 2 * subNumCallers + 94 := kiClose1Seg1_length j R hr₀ subCodeLen subNumCallers subMkRets hRetLen
  have hS2Len : (kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = 83 :=
    kiClose1Seg2_length j R hr₀ subCodeLen subNumCallers
  have hd0 : 6 + (kiClose1Seg0 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = L.dPC₀ := rfl
  have hd1 : L.dPC₀ + queryDispatchLen .fourSum2 +
      (kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets).length = L.dPC₁ := by
    rw [hS1Len]; dsimp [L]; omega
  have hd2 : L.dPC₁ + queryDispatchLen .fourSum2 +
      (kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = L.dPC₂ := by
    rw [hS2Len]
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .fourSum2) [L.dPC₀, L.dPC₁, L.dPC₂]
  have hTgtGeD2 : ∀ t, L.afterD2 ≤ t → tgtOK t := by
    intro t ht
    refine ⟨by dsimp [L] at ht ⊢; omega, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> (dsimp [L] at ht ⊢; omega)
  have hTgtIn1 : ∀ t, L.afterD0 ≤ t → t ≤ L.dPC₁ → tgtOK t := by
    intro t h1 h2
    refine ⟨by dsimp [L] at h1 ⊢; omega, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> (dsimp [L] at h1 h2 ⊢; omega)
  have hTgtIn2 : ∀ t, L.afterD1 ≤ t → t ≤ L.dPC₂ → tgtOK t := by
    intro t h1 h2
    refine ⟨by dsimp [L] at h1 ⊢; omega, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> (dsimp [L] at h1 h2 ⊢; omega)
  have hTgtD0 : tgtOK L.dPC₀ := by
    refine ⟨by dsimp [L]; omega, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> (dsimp [L]; omega)
  have hTgtAb : tgtOK L.abortPC := hTgtGeD2 _ (by dsimp [L]; omega)
  have hTgtCh : tgtOK L.rChalPrepPC := hTgtIn2 _ (by dsimp [L]; omega) (by dsimp [L]; omega)
  have hTgtRet : tgtOK L.phaseRetPC := hTgtIn2 _ (by dsimp [L]; omega) (by dsimp [L]; omega)
  have hTgtMid : tgtOK (hubPassEntryPC L.afterD0) :=
    hTgtIn1 _ (by unfold hubPassEntryPC; dsimp [L]; omega) (by unfold hubPassEntryPC; dsimp [L]; omega)
  have hTgtRCall : tgtOK L.rCallPC := hTgtIn1 _ (by dsimp [L]; omega) (by dsimp [L]; omega)
  have hAllow0 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (kiClose1Seg0 w j R hr₀ subCodeLen subNumCallers) := by
    have p2 : isProtectedCapReg (regW (r_R := rChain) (r_A := r_A)) = false := rfl
    have hBt : tgtOK L.bootPC := hTgtGeD2 _ (by dsimp [L]; omega)
    dsimp only [L] at hBt
    simp [kiClose1Seg0, ProgAllowed, InstrAllowed, p2, hBt]
  have hAllow1 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (kiClose1Seg1 w j R hr₀ subCodeLen subNumCallers subMkRets) := by
    have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
    have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
    dsimp only [kiClose1Seg1]
    refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
    · exact primHubTailCode_progAllowed hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0
        (subMkRets L.subBasePC) L.abortPC hTgtD0 hTgtAb
        (fun t h1 h2 => hTgtIn1 t h1 (by dsimp [L] at h2 ⊢; omega))
        (fun t ht => hTgtGeD2 t (by have := (hRetBounds L.subBasePC t ht).1; dsimp [L] at this ⊢; omega))
    · exact ki1RouterCode_progAllowed L.abortPC L.rChalPrepPC L.rCallPC hTgtAb hTgtCh
        (fun t h1 h2 => hTgtIn1 t (by dsimp [L] at h1 ⊢; omega) (by dsimp [L] at h2 ⊢; omega))
    · exact fastShiftLeft1Code_progAllowed (hubBuf1Addr w) L.rPrimShlPC
        (hTgtIn1 _ (by dsimp [L]; omega) (by dsimp [L]; omega))
        (hTgtIn1 _ (by dsimp [L]; omega) (by dsimp [L]; omega))
        (hTgtIn1 _ (by dsimp [L]; omega) (by dsimp [L]; omega))
        (hTgtIn1 _ (by dsimp [L]; omega) (by dsimp [L]; omega))
    · simp [ProgAllowed, InstrAllowed, p16, p17]
  have hAllow2 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (kiClose1Seg2 w j R hr₀ subCodeLen subNumCallers) := by
    have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
    have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
    dsimp only [kiClose1Seg2]
    refine progAllowed_append ?_ ?_
    · exact fastShiftRight1Code_progAllowed (hubBuf2Addr w) L.afterD1
        (hTgtIn2 _ (by dsimp [L]; omega) (by dsimp [L]; omega))
        (hTgtIn2 _ (by dsimp [L]; omega) (by dsimp [L]; omega))
        (hTgtIn2 _ (by dsimp [L]; omega) (by dsimp [L]; omega))
        (hTgtIn2 _ (by dsimp [L]; omega) (by dsimp [L]; omega))
        (hTgtIn2 _ (by dsimp [L]; omega) (by dsimp [L]; omega))
    · have hD0 : tgtOK (relocCallDispPC2 L.initPC R.initP) :=
        hTgtGeD2 _ (by have h := (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.initPC R.initP).1; dsimp [L] at h ⊢; omega)
      have hD1 : tgtOK (relocCallDispPC2 L.handlePC R.handleP) :=
        hTgtGeD2 _ (by have h := (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePC R.handleP).1; dsimp [L] at h ⊢; omega)
      have hD2 : tgtOK (relocCallDispPC2 L.finPC R.finishP) :=
        hTgtGeD2 _ (by have h := (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.finPC R.finishP).1; dsimp [L] at h ⊢; omega)
      dsimp only [L] at hD0 hD1 hD2
      simp [ProgAllowed, InstrAllowed, p16, p17, hD0, hD1, hD2]
  have hAllow3 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen) := by
    have pBk  : isProtectedCapReg (regBank (r_R := rChain) (r_A := r_A)) = false := rfl
    have pT1  : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
    have pKF  : isProtectedCapReg (regKiFuel   (r_A := r_A)) = false := not_isProtectedCapReg_fR _
    have pPh  : isProtectedCapReg (regKiSavePh (r_A := r_A)) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit        (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    dsimp only [kiClose1Seg3]
    refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · have hRet' := hTgtRet; dsimp only [L] at hRet'; simp [ProgAllowed, InstrAllowed, hRet']
    · exact kiAbortCode_progAllowed w slotWords outLen
    · exact ki1BootCode_progAllowed w j qFuel cnt0 cnt1 qPrimR qSigR qDdhR L.initPC L.bootPC
        (hTgtGeD2 _ (by dsimp [L]; omega)) (fun t h1 _ => hTgtGeD2 t (by dsimp [L] at h1 ⊢; omega))
    · exact hSubAllow L.subBasePC L.handleEntryPC L.doneEntryPC (hubPassEntryPC L.afterD0) L.abortPC
        (hTgtGeD2 _ (by dsimp [L]; omega)) (hTgtGeD2 _ (by dsimp [L]; omega)) hTgtMid hTgtAb
        (fun t ht => hTgtGeD2 t (by dsimp [L] at ht ⊢; omega))
    · exact relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
        L.initPC L.rCallPC L.initExitPC L.abortPC R.initP hTgtRCall
        (hTgtGeD2 _ (by dsimp [L]; omega)) hTgtAb (fun t ht => hTgtGeD2 t (by dsimp [L] at ht ⊢; omega))
    · have hEnt := hTgtGeD2 (L.subBasePC + subEntryOff) (by dsimp [L]; omega)
      dsimp only [L] at hEnt; simp [ProgAllowed, InstrAllowed, hEnt]
    · refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
      · have hDD := hTgtGeD2 L.doneDefaultPC (by dsimp [L]; omega)
        dsimp only [L] at hDD; simp [ProgAllowed, InstrAllowed, pKF, hDD]
      · exact kiKindGuardCode_progAllowed (upGQSlot w slotWords j.val) L.abortPC (L.handleEntryPC + 2)
          hTgtAb (hTgtGeD2 _ (by dsimp [L]; omega)) (hTgtGeD2 _ (by dsimp [L]; omega))
      · exact loadGQWordsAtStageBankCode_progAllowed w j (L.handleEntryPC + 13)
          (fun t h1 _ => hTgtGeD2 t (by dsimp [L] at h1 ⊢; omega))
      · simp [ProgAllowed, InstrAllowed, pBk, pPh]
    · exact relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
        L.handlePC L.rCallPC L.handleExitPC L.abortPC R.handleP hTgtRCall
        (hTgtGeD2 _ (by dsimp [L]; omega)) hTgtAb (fun t ht => hTgtGeD2 t (by dsimp [L] at ht ⊢; omega))
    · have hAb' := hTgtAb
      have hQR := hTgtGeD2 (L.subBasePC + subQRetOff) (by dsimp [L]; omega)
      dsimp only [L] at hAb' hQR; simp [ProgAllowed, InstrAllowed, pT1, hAb', hQR]
    · refine progAllowed_append ?_ ?_
      · exact extractBoolBitCode_progAllowed (sBit j) L.doneEntryPC (by simp [pBit])
          (hTgtGeD2 _ (by dsimp [L]; omega))
      · have hLF := hTgtGeD2 L.loadFinPC (by dsimp [L]; omega)
        dsimp only [L] at hLF; simp [ProgAllowed, InstrAllowed, hLF]
    · simp [ProgAllowed, InstrAllowed, pBit]
    · exact progAllowed_append (loadBoolForStageCode_progAllowed w j)
        (by simp [ProgAllowed, InstrAllowed, pBk, pPh])
    · exact relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
        L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP hTgtRCall
        (hTgtGeD2 _ (by dsimp [L]; omega)) hTgtAb (fun t ht => hTgtGeD2 t (by dsimp [L] at ht ⊢; omega))
    · simp [ProgAllowed, InstrAllowed]
  have hMain := threeBlock_isQueryBoundP_fourSum2 primSpec (sessPrimSpec ℓ Pt)
    sigOracleSpec gapDhOracleSpec
    (r_R := rChain) (r_A := r_A) (w := w)
    (cap0 := qPrimR + cExec) (cap1 := cExec) (cap2 := qSigR) (cap3 := qDdhR)
    (abortPC := L.abortPC) (T := T)
    (seg0 := kiClose1Seg0 w j R hr₀ subCodeLen subNumCallers)
    (seg1 := kiClose1Seg1 w j R hr₀ subCodeLen subNumCallers subMkRets)
    (seg2 := kiClose1Seg2 w j R hr₀ subCodeLen subNumCallers)
    (seg3 := kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen)
    hw cls dOut x
  dsimp only at hMain
  have hMain' := hMain (by rw [hd0, hd1, hd2]; dsimp [L]; omega)
    (by rw [hd0, hd1, hd2]; exact hAllow0)
    (by rw [hd0, hd1, hd2]; exact hAllow1)
    (by rw [hd0, hd1, hd2]; exact hAllow2)
    (by rw [hd0, hd1, hd2]; exact hAllow3)
  simpa only [kiClose1Prog, hd0, hd1, hd2] using hMain'

set_option maxHeartbeats 400000 in
/-- **Tight linear description-size bound for `kiClose1Prog`:**
`ramProgramBits p + outLen ≤ natFieldBits r_A + subInstrBitsBound + relocTransducer1BitsTight R + 1000 * subNumCallers + 430000`
— ZERO `1024×` blowup on `sub` OR on `R`! -/
theorem kiClose1Prog_ramProgramBits_le {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subEntryOff subQRetOff subNumCallers subInstrBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (hSubEntry : subEntryOff ≤ subCodeLen)
    (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + subCodeLen + 10 < immCapC →
      qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
      ((subMkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ subInstrBitsBound)
    {n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen : ℕ}
    (hn : n < immCapC) (hQF : qFuel < immCapC) (hC0 : cnt0 < immCapC) (hC1 : cnt1 < immCapC)
    (hQP : qPrimR < immCapC) (hQS : qSigR < immCapC) (hQD : qDdhR < immCapC)
    (_hCE : cExec < immCapC) (hOut : outLen ≤ 8)
    (hSubCLen : subNumCallers < 2 ^ 64)
    (hEndSmall : 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
      queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
      stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP + 16 +
      stageUnitLen2 r_A j hr₀ R.finishP + 20 < immCapC) :
    ramProgramBits (kiClose1Prog (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff
      subQRetOff subNumCallers subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen)
      + outLen ≤
      natFieldBits r_A + subInstrBitsBound + relocTransducer1BitsTight R +
        1000 * subNumCallers + 430000 := by
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  have hw192 := G_geom.hw_hi
  obtain ⟨_, hBankLt, hBszLt, hBuf1Lt, hBuf2Lt, hGQSlotLt, _, _⟩ := ki_geom_immCapC G_geom j
  have hOutImm : outLen < immCapC := by unfold immCapC; omega
  have hDispLen : queryDispatchLen .fourSum2 = 27 := rfl
  have hLt : ∀ x, x ≤ 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
      queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
      stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP + 16 +
      stageUnitLen2 r_A j hr₀ R.finishP + 20 → x < immCapC := fun _ hx => lt_of_le_of_lt hx hEndSmall
  have hL_abort : L.abortPC < immCapC := hLt _ (by dsimp [L]; omega)
  have hGlue3 : ∀ (q : RAMProgram (linkRegs rChain r_A)), ProgSmallC q →
      (q.map ramInstrBits).sum ≤ 500 * q.length := fun _ h => ramInstrBits_sum_le_of_progSmallC h
  have hBootBits : ((constBootHeader (r_R := rChain) (r_A := r_A) w (qPrimR + cExec) cExec
      qSigR qDdhR).map ramInstrBits).sum ≤ 500 * 6 := by
    simpa [constBootHeader_length] using hGlue3 _ (constBootHeader_progSmallC (r_R := rChain) (r_A := r_A) hw192)
  have hS0Bits : ((kiClose1Seg0 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).map ramInstrBits).sum ≤
      500 * 2 := by
    have hBt : L.bootPC < immCapC := hLt _ (by dsimp [L]; omega)
    dsimp only [L] at hBt
    simpa [kiClose1Seg0_length] using hGlue3 _ (show ProgSmallC (kiClose1Seg0 w j R hr₀ subCodeLen subNumCallers) by
      simp [kiClose1Seg0, ProgSmallC, InstrSmallC, regSmall_sys, show w < immCapC by unfold immCapC; omega, hBt])
  have hDispBits : ∀ dPC, dPC + 30 < immCapC →
      ((queryDispatchCode (r_R := rChain) (r_A := r_A) w (2 ^ w - 1) .fourSum2 regALen regOutLen
        L.abortPC dPC).map ramInstrBits).sum ≤ 500 * 27 := fun dPC hdPC => by
    simpa [queryDispatchCode_length, hDispLen] using hGlue3 _
      (queryDispatchCode_progSmallC (r_R := rChain) (r_A := r_A) (w := w) (n_q := 2 ^ w - 1)
        .fourSum2 regALen regOutLen L.abortPC dPC hw192 (regSmall_sys _) (regSmall_sys _) hL_abort hdPC)
  have hS1Bits : ((kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets).map
      ramInstrBits).sum ≤ 500 * (448 + 2 * subNumCallers + 94) := by
    have hS : ProgSmallC (kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets) := by
      dsimp only [kiClose1Seg1]
      refine progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_
      · exact primHubTailCode_progSmallC hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0
          (subMkRets L.subBasePC) L.abortPC hBuf1Lt hBuf2Lt
          (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega)) hL_abort
          (by rw [hRetLen]; exact hSubCLen)
          (fun t ht => lt_of_le_of_lt (hRetBounds L.subBasePC t ht).2 (hLt _ (by dsimp [L]; omega)))
      · exact ki1RouterCode_progSmallC hL_abort (hLt _ (by omega)) (hLt _ (by omega))
      · exact fastShiftLeft1Code_progSmallC hBuf1Lt (hLt _ (by omega))
      · simp [ProgSmallC, InstrSmallC, regSmall_sys, hBuf1Lt, hBuf2Lt]
    simpa [kiClose1Seg1_length j R hr₀ subCodeLen subNumCallers subMkRets hRetLen] using hGlue3 _ hS
  have hS2Bits : ((kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).map ramInstrBits).sum ≤
      500 * 83 := by
    have hS : ProgSmallC (kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers) := by
      dsimp only [kiClose1Seg2]
      refine progSmallC_append (fastShiftRight1Code_progSmallC hBuf2Lt (hLt _ (by omega))) ?_
      have hD0 := lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.initPC R.initP).2 (hLt _ (by dsimp [L]; omega))
      have hD1 := lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePC R.handleP).2 (hLt _ (by dsimp [L]; omega))
      have hD2 := lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.finPC R.finishP).2 (hLt _ (by dsimp [L]; omega))
      dsimp only [L] at hD0 hD1 hD2
      simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hD0, hD1, hD2]
    simpa [kiClose1Seg2_length] using hGlue3 _ hS
  have hSubB := hSubBits L.subBasePC L.handleEntryPC L.doneEntryPC (hubPassEntryPC L.afterD0) L.abortPC
    (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega))
    (hLt _ (by unfold hubPassEntryPC; dsimp [L]; omega)) hL_abort
  have hUInitB := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) regBank
    (stageBank w j) (bankSz w) L.initPC L.rCallPC L.initExitPC L.abortPC R.initP
    (fun _ => regSmall_fR_chain _) (regSmall_sys _) hBankLt hBszLt
    (by rw [relocCallUnit2_regBank_length j hr₀]; exact hLt _ (by dsimp [L]; omega))
    (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega)) hL_abort
  have hUHandleB := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) regBank
    (stageBank w j) (bankSz w) L.handlePC L.rCallPC L.handleExitPC L.abortPC R.handleP
    (fun _ => regSmall_fR_chain _) (regSmall_sys _) hBankLt hBszLt
    (by rw [relocCallUnit2_regBank_length j hr₀]; exact hLt _ (by dsimp [L]; omega))
    (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega)) hL_abort
  have hUFinB := relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) regBank
    (stageBank w j) (bankSz w) L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP
    (fun _ => regSmall_fR_chain _) (regSmall_sys _) hBankLt hBszLt
    (by rw [relocCallUnit2_regBank_length j hr₀]; exact hLt _ (by dsimp [L]; omega))
    (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega)) hL_abort
  have hJmpRetB : (([.jump L.phaseRetPC] : RAMProgram (linkRegs rChain r_A)).map ramInstrBits).sum ≤ 500 * 1 :=
    hGlue3 _ (by simp [ProgSmallC, InstrSmallC, hLt L.phaseRetPC (by dsimp [L]; omega)])
  have hAbB : ((kiAbortCode (r_A := r_A) w slotWords outLen).map ramInstrBits).sum ≤ 500 * 4 := by
    simpa [kiAbortCode_length] using hGlue3 _ (kiAbortCode_progSmallC G_geom hOutImm)
  have hBoot3B : ((ki1BootCode (r_A := r_A) w j qFuel cnt0 cnt1 qPrimR qSigR qDdhR L.initPC L.bootPC).map
      ramInstrBits).sum ≤ 500 * 29 := by
    simpa [ki1BootCode_length] using hGlue3 _ (ki1BootCode_progSmallC G_geom j hQF hC0 hC1 hQP hQS hQD
      (hLt _ (by dsimp [L]; omega)) (hLt _ (by dsimp [L]; omega)))
  have hInitExB : (([.jump (L.subBasePC + subEntryOff)] : RAMProgram (linkRegs rChain r_A)).map
      ramInstrBits).sum ≤ 500 * 1 :=
    hGlue3 _ (by simp [ProgSmallC, InstrSmallC, hLt (L.subBasePC + subEntryOff) (by dsimp [L]; omega)])
  have hHEntB : ((([ .branch (.eq regKiFuel regZero) L.doneDefaultPC,
       .bin .sub regKiFuel regKiFuel regOne ] ++
     kiKindGuardCode (upGQSlot w slotWords j.val) L.abortPC (L.handleEntryPC + 2) ++
     loadGQWordsAtStageBankCode w j (L.handleEntryPC + 13) ++
     [ .const regBank (stageBank w j), .const regKiSavePh 1 ] : RAMProgram (linkRegs rChain r_A)).map
      ramInstrBits)).sum ≤ 500 * 54 := by
    have hS : ProgSmallC ([ .branch (.eq regKiFuel regZero) L.doneDefaultPC,
        .bin .sub regKiFuel regKiFuel regOne ] ++
      kiKindGuardCode (upGQSlot w slotWords j.val) L.abortPC (L.handleEntryPC + 2) ++
      loadGQWordsAtStageBankCode w j (L.handleEntryPC + 13) ++
      [ .const regBank (stageBank w j), .const regKiSavePh 1 ] : RAMProgram (linkRegs rChain r_A)) := by
      refine progSmallC_append (progSmallC_append (progSmallC_append ?_ ?_) ?_) ?_
      · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiFuel, hLt L.doneDefaultPC (by dsimp [L]; omega)]
      · exact kiKindGuardCode_progSmallC hGQSlotLt hL_abort (hLt _ (by dsimp [L]; omega))
      · exact loadGQWordsAtStageBankCode_progSmallC j (L.handleEntryPC + 13) G_geom (hLt _ (by dsimp [L]; omega))
      · simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hBankLt,
          show (1 : ℕ) < immCapC by unfold immCapC; decide]
    have hLen : ([ .branch (.eq regKiFuel regZero) L.doneDefaultPC,
        .bin .sub regKiFuel regKiFuel regOne ] ++
      kiKindGuardCode (upGQSlot w slotWords j.val) L.abortPC (L.handleEntryPC + 2) ++
      loadGQWordsAtStageBankCode w j (L.handleEntryPC + 13) ++
      [ .const regBank (stageBank w j), .const regKiSavePh 1 ] : RAMProgram (linkRegs rChain r_A)).length = 54 := by
      simp [kiKindGuardCode_length, loadGQWordsAtStageBankCode_length]
    simpa [hLen] using hGlue3 _ hS
  have hHExB : (([ .const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC,
      .jump (L.subBasePC + subQRetOff) ] : RAMProgram (linkRegs rChain r_A)).map ramInstrBits).sum ≤ 500 * 3 :=
    hGlue3 _ (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hn, hL_abort, hLt (L.subBasePC + subQRetOff) (by dsimp [L]; omega)])
  have hDEntB : (((extractBoolBitCode (r_A := r_A) (sBit j) L.doneEntryPC ++
      ([ .jump L.loadFinPC ] : RAMProgram (linkRegs rChain r_A))).map
      ramInstrBits)).sum ≤ 500 * 6 := by
    have hS : ProgSmallC (extractBoolBitCode (r_A := r_A) (sBit j) L.doneEntryPC ++ [ .jump L.loadFinPC ]) :=
      progSmallC_append (extractBoolBitCode_progSmallC (sBit j) L.doneEntryPC (regSmall_fR_chain _) (hLt _ (by dsimp [L]; omega)))
        (by simp [ProgSmallC, InstrSmallC, hLt L.loadFinPC (by dsimp [L]; omega)])
    simpa [extractBoolBitCode_length] using hGlue3 _ hS
  have hDDefB : (([ .const (sBit (r_A := r_A) j) 0 ] : RAMProgram (linkRegs rChain r_A)).map
      ramInstrBits).sum ≤ 500 * 1 :=
    hGlue3 _ (by simp [ProgSmallC, InstrSmallC, sBit, regSmall_fR_chain, show (0 : ℕ) < immCapC by unfold immCapC; decide])
  have hLFinB : (((loadBoolForStageCode (r_A := r_A) w j ++
      ([ .const regBank (stageBank w j), .const regKiSavePh 2 ] : RAMProgram (linkRegs rChain r_A))).map
      ramInstrBits)).sum ≤ 500 * 6 := by
    have hS : ProgSmallC (loadBoolForStageCode (r_A := r_A) w j ++ [ .const regBank (stageBank w j), .const regKiSavePh 2 ]) :=
      progSmallC_append (loadBoolForStageCode_progSmallC j G_geom)
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hBankLt,
          show (2 : ℕ) < immCapC by unfold immCapC; decide])
    simpa [loadBoolForStageCode_length] using hGlue3 _ hS
  have hFExB : (([ .halt regAPtr regALen ] : RAMProgram (linkRegs rChain r_A)).map ramInstrBits).sum ≤
      500 * 1 :=
    hGlue3 _ (by simp [ProgSmallC, InstrSmallC, regSmall_sys])
  have hRegB := natFieldBits_linkRegs_rChain_le r_A
  have hD0B := hDispBits L.dPC₀ (hLt _ (by dsimp [L]; omega))
  have hD1B := hDispBits L.dPC₁ (hLt _ (by dsimp [L]; omega))
  have hD2B := hDispBits L.dPC₂ (hLt _ (by dsimp [L]; omega))
  have hApp : ∀ {p q : RAMProgram (linkRegs rChain r_A)} {a b : ℕ},
      (p.map ramInstrBits).sum ≤ a → (q.map ramInstrBits).sum ≤ b →
      ((p ++ q).map ramInstrBits).sum ≤ a + b := fun hp hq => by
    rw [List.map_append, List.sum_append]; exact Nat.add_le_add hp hq
  have hSum3 : ((kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen).map ramInstrBits).sum ≤
      500 * 1 + 500 * 4 + 500 * 29 + subInstrBitsBound +
      relocPhaseBitsTight R.initP + 500 * 1 + 500 * 54 +
      relocPhaseBitsTight R.handleP + 500 * 3 + 500 * 6 + 500 * 1 + 500 * 6 +
      relocPhaseBitsTight R.finishP + 500 * 1 := by
    unfold kiClose1Seg3
    exact hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp
      hJmpRetB hAbB) hBoot3B) hSubB) hUInitB) hInitExB) hHEntB) hUHandleB) hHExB) hDEntB)
      hDDefB) hLFinB) hUFinB) hFExB
  have hSumAll : ((kiClose1Prog w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen).map ramInstrBits).sum ≤
      500 * 6 + 500 * 2 + 500 * 27 + 500 * (448 + 2 * subNumCallers + 94) + 500 * 27 + 500 * 83 +
      500 * 27 +
      (500 * 1 + 500 * 4 + 500 * 29 + subInstrBitsBound +
       relocPhaseBitsTight R.initP + 500 * 1 + 500 * 54 +
       relocPhaseBitsTight R.handleP + 500 * 3 + 500 * 6 + 500 * 1 + 500 * 6 +
       relocPhaseBitsTight R.finishP + 500 * 1) := by
    unfold kiClose1Prog
    exact hApp (hApp (hApp (hApp (hApp (hApp (hApp
      hBootBits hS0Bits) hD0B) hS1Bits) hD1B) hS2Bits) hD2B) hSum3
  have hPLenLt : (kiClose1Prog (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff
      subNumCallers subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen).length <
      2 ^ 195 := by
    have hEq : (kiClose1Prog (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff
        subNumCallers subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen).length =
        8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
        queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
        stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP + 16 +
        stageUnitLen2 r_A j hr₀ R.finishP + 1 := by
      simp only [kiClose1Prog, kiClose1Seg3, List.length_append, constBootHeader_length,
        kiClose1Seg0_length, kiClose1Seg1_length j R hr₀ subCodeLen subNumCallers subMkRets hRetLen,
        kiClose1Seg2_length, queryDispatchCode_length, kiAbortCode_length, ki1BootCode_length,
        hSubLen, relocCallUnit2_regBank_length j hr₀, kiKindGuardCode_length,
        loadGQWordsAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length,
        List.length_cons, List.length_nil]
      generalize queryDispatchLen .fourSum2 = d
      generalize stageUnitLen2 r_A j hr₀ R.initP = uI
      generalize stageUnitLen2 r_A j hr₀ R.handleP = uH
      generalize stageUnitLen2 r_A j hr₀ R.finishP = uF
      clear * -
      omega
    rw [hEq]
    unfold immCapC at hEndSmall
    generalize queryDispatchLen .fourSum2 = d at hEndSmall ⊢
    generalize stageUnitLen2 r_A j hr₀ R.initP = uI at hEndSmall ⊢
    generalize stageUnitLen2 r_A j hr₀ R.handleP = uH at hEndSmall ⊢
    generalize stageUnitLen2 r_A j hr₀ R.finishP = uF at hEndSmall ⊢
    clear * - hEndSmall
    omega
  have hLenB : natFieldBits (kiClose1Prog (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff
      subQRetOff subNumCallers subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec
      outLen).length ≤ 392 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 195) hPLenLt) (by decide)
  unfold ramProgramBits relocTransducer1BitsTight
  clear * - hRegB hLenB hSumAll hOut
  omega

set_option maxHeartbeats 600000 in
/-- Segment extraction (`ProgAt`) for every component of `kiClose1Prog`. -/
theorem kiClose1Prog_segments {r_A w slotWords : ℕ} (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen : ℕ) :
    let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
    let p := kiClose1Prog w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen
    ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec qSigR qDdhR) ∧
    ProgAt p 6 [ .const regW w, .jump L.bootPC ] ∧
    ProgAt p L.dPC₀ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₀) ∧
    ProgAt p L.afterD0 (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0
      (subMkRets L.subBasePC) L.abortPC) ∧
    ProgAt p L.rCallPC (ki1RouterCode L.abortPC L.rChalPrepPC L.rCallPC) ∧
    ProgAt p L.rPrimShlPC (fastShiftLeft1Code (hubBuf1Addr w) L.rPrimShlPC) ∧
    ProgAt p (L.rPrimShlPC + 78) [ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ] ∧
    ProgAt p L.dPC₁ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₁) ∧
    ProgAt p L.afterD1 (fastShiftRight1Code (hubBuf2Addr w) L.afterD1) ∧
    ProgAt p L.phaseRetPC
      [ .branch (.eq regKiSavePh regZero) (relocCallDispPC2 L.initPC R.initP),
        .branch (.eq regKiSavePh regOne) (relocCallDispPC2 L.handlePC R.handleP),
        .jump (relocCallDispPC2 L.finPC R.finishP) ] ∧
    ProgAt p L.rChalPrepPC [ .copy regTmp1 regAPtr, .copy regTmp2 regAOut ] ∧
    ProgAt p L.dPC₂ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₂) ∧
    ProgAt p L.afterD2 [ .jump L.phaseRetPC ] ∧
    ProgAt p L.abortPC (kiAbortCode w slotWords outLen) ∧
    ProgAt p L.bootPC (ki1BootCode w j qFuel cnt0 cnt1 qPrimR qSigR qDdhR L.initPC L.bootPC) ∧
    ProgAt p L.subBasePC (subMkCode L.subBasePC L.handleEntryPC L.doneEntryPC
      (hubPassEntryPC L.afterD0) L.abortPC) ∧
    ProgAt p L.initPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.initPC L.rCallPC L.initExitPC L.abortPC R.initP) ∧
    ProgAt p L.initExitPC [ .jump (L.subBasePC + subEntryOff) ] ∧
    ProgAt p L.handleEntryPC [ .branch (.eq regKiFuel regZero) L.doneDefaultPC,
      .bin .sub regKiFuel regKiFuel regOne ] ∧
    ProgAt p (L.handleEntryPC + 2) (kiKindGuardCode (upGQSlot w slotWords j.val) L.abortPC
      (L.handleEntryPC + 2)) ∧
    ProgAt p (L.handleEntryPC + 13) (loadGQWordsAtStageBankCode w j (L.handleEntryPC + 13)) ∧
    ProgAt p (L.handleEntryPC + 52) [ .const regBank (stageBank w j), .const regKiSavePh 1 ] ∧
    ProgAt p L.handlePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.handlePC L.rCallPC L.handleExitPC L.abortPC R.handleP) ∧
    ProgAt p L.handleExitPC [ .const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC,
      .jump (L.subBasePC + subQRetOff) ] ∧
    ProgAt p L.doneEntryPC (extractBoolBitCode (sBit j) L.doneEntryPC) ∧
    ProgAt p (L.doneEntryPC + 5) [ .jump L.loadFinPC ] ∧
    ProgAt p L.doneDefaultPC [ .const (sBit j) 0 ] ∧
    ProgAt p L.loadFinPC (loadBoolForStageCode w j) ∧
    ProgAt p (L.loadFinPC + 4) [ .const regBank (stageBank w j), .const regKiSavePh 2 ] ∧
    ProgAt p L.finPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP) ∧
    ProgAt p L.finExitPC [ .halt regAPtr regALen ] := by
  intro L p
  have hAll : ProgAt p 0 p := Computational.Proofs.WordRAM.Link.NativeRelocCap.ProgAt.of_eq p
  have hS0L : (kiClose1Seg0 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = 2 := rfl
  have hS1L : (kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets).length =
      448 + 2 * subNumCallers + 94 := kiClose1Seg1_length j R hr₀ subCodeLen subNumCallers subMkRets hRetLen
  have hS2L : (kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = 83 :=
    kiClose1Seg2_length j R hr₀ subCodeLen subNumCallers
  have h0 := hAll
  change ProgAt p 0 (((((((constBootHeader w (qPrimR + cExec) cExec qSigR qDdhR ++
    kiClose1Seg0 w j R hr₀ subCodeLen subNumCallers) ++
    queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₀) ++
    kiClose1Seg1 w j R hr₀ subCodeLen subNumCallers subMkRets) ++
    queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₁) ++
    kiClose1Seg2 w j R hr₀ subCodeLen subNumCallers) ++
    queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₂) ++
    kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
      n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen) at h0
  obtain ⟨h0a, hSeg3⟩ := h0.split_append
  obtain ⟨h0b, hD2⟩ := h0a.split_append
  obtain ⟨h0c, hSeg2⟩ := h0b.split_append
  obtain ⟨h0d, hD1⟩ := h0c.split_append
  obtain ⟨h0e, hSeg1⟩ := h0d.split_append
  obtain ⟨h0f, hD0⟩ := h0e.split_append
  obtain ⟨hBoot, hSeg0⟩ := h0f.split_append
  simp only [List.length_append, constBootHeader_length, hS0L, hS1L, hS2L,
    queryDispatchCode_length, Nat.zero_add] at hSeg0 hD0 hSeg1 hD1 hSeg2 hD2 hSeg3
  have hSeg0' : ProgAt p 6 [ .const regW w, .jump L.bootPC ] := by simpa [kiClose1Seg0, L] using hSeg0
  have hD0' : ProgAt p L.dPC₀ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₀) := by
    simpa [L] using hD0
  have hSeg1' : ProgAt p L.afterD0 (kiClose1Seg1 w j R hr₀ subCodeLen subNumCallers subMkRets) := by
    convert hSeg1 using 1
  have hD1' : ProgAt p L.dPC₁ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₁) := by
    convert hD1 using 1
  have hSeg2' : ProgAt p L.afterD1 (kiClose1Seg2 w j R hr₀ subCodeLen subNumCallers) := by
    convert hSeg2 using 1
  have hD2' : ProgAt p L.dPC₂ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₂) := by
    convert hD2 using 1
  have hSeg3' : ProgAt p L.afterD2 (kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff
      subNumCallers subMkCode n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen) := by
    convert hSeg3 using 1
  -- Split `Seg1`
  dsimp only [kiClose1Seg1] at hSeg1'
  obtain ⟨h1a, hPrep1⟩ := hSeg1'.split_append
  obtain ⟨h1b, hShl⟩ := h1a.split_append
  obtain ⟨hHub, hRtr⟩ := h1b.split_append
  simp only [List.length_append, primHubTailCode_length, hRetLen, ki1RouterCode_length,
    fastShiftLeft1Code_length] at hRtr hShl hPrep1
  -- Split `Seg2`
  dsimp only [kiClose1Seg2] at hSeg2'
  obtain ⟨hShr, hTail2⟩ := hSeg2'.split_append
  simp only [fastShiftRight1Code_length] at hTail2
  have hTail2' : ProgAt p L.phaseRetPC
      ([ .branch (.eq regKiSavePh regZero) (relocCallDispPC2 L.initPC R.initP),
         .branch (.eq regKiSavePh regOne) (relocCallDispPC2 L.handlePC R.handleP),
         .jump (relocCallDispPC2 L.finPC R.finishP) ] ++
       [ .copy regTmp1 regAPtr, .copy regTmp2 regAOut ]) := by
    simpa only [List.cons_append, List.nil_append, L] using hTail2
  obtain ⟨hPhRet, hChalPrep⟩ := hTail2'.split_append
  simp only [List.length_cons, List.length_nil] at hChalPrep
  -- Split `Seg3`
  dsimp only [kiClose1Seg3] at hSeg3'
  obtain ⟨h3_13, hFinExit⟩ := hSeg3'.split_append
  obtain ⟨h3_12, hFinU⟩ := h3_13.split_append
  obtain ⟨h3_11, hLFinAll⟩ := h3_12.split_append
  obtain ⟨h3_10, hDoneDef⟩ := h3_11.split_append
  obtain ⟨h3_9, hDoneEntAll⟩ := h3_10.split_append
  obtain ⟨h3_8, hHEx⟩ := h3_9.split_append
  obtain ⟨h3_7, hHandU⟩ := h3_8.split_append
  obtain ⟨h3_6, hHEntAll⟩ := h3_7.split_append
  obtain ⟨h3_5, hInitEx⟩ := h3_6.split_append
  obtain ⟨h3_4, hInitU⟩ := h3_5.split_append
  obtain ⟨h3_3, hSub⟩ := h3_4.split_append
  obtain ⟨h3_2, hKiBoot⟩ := h3_3.split_append
  obtain ⟨hJmpRet, hAb⟩ := h3_2.split_append
  simp only [List.length_append, List.length_cons, List.length_nil, kiAbortCode_length,
    ki1BootCode_length, hSubLen, relocCallUnit2_regBank_length, kiKindGuardCode_length,
    loadGQWordsAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length]
    at hAb hKiBoot hSub hInitU hInitEx hHEntAll hHandU hHEx hDoneEntAll hDoneDef hLFinAll hFinU hFinExit
  have hHEntAll' : ProgAt p L.handleEntryPC
      (([ .branch (.eq regKiFuel regZero) L.doneDefaultPC,
          .bin .sub regKiFuel regKiFuel regOne ] ++
        kiKindGuardCode (upGQSlot w slotWords j.val) L.abortPC (L.handleEntryPC + 2)) ++
       loadGQWordsAtStageBankCode w j (L.handleEntryPC + 13) ++
       [ .const regBank (stageBank w j), .const regKiSavePh 1 ]) := by
    convert hHEntAll using 1; dsimp [L]; omega
  obtain ⟨hH1, hH4⟩ := hHEntAll'.split_append
  obtain ⟨hH2, hH3⟩ := hH1.split_append
  obtain ⟨hHFuel, hHKind⟩ := hH2.split_append
  simp only [List.length_append, List.length_cons, List.length_nil, kiKindGuardCode_length,
    loadGQWordsAtStageBankCode_length] at hHKind hH3 hH4
  have hDoneEntAll' : ProgAt p L.doneEntryPC
      (extractBoolBitCode (sBit j) L.doneEntryPC ++ [ .jump L.loadFinPC ]) := by
    convert hDoneEntAll using 1; dsimp [L]; omega
  obtain ⟨hDE1, hDE2⟩ := hDoneEntAll'.split_append
  simp only [extractBoolBitCode_length] at hDE2
  have hLFinAll' : ProgAt p L.loadFinPC
      (loadBoolForStageCode w j ++ [ .const regBank (stageBank w j), .const regKiSavePh 2 ]) := by
    convert hLFinAll using 1; dsimp [L]; omega
  obtain ⟨hLF1, hLF2⟩ := hLFinAll'.split_append
  simp only [loadBoolForStageCode_length] at hLF2
  refine ⟨hBoot, hSeg0', hD0', hHub, ?_, ?_, ?_, hD1', hShr, hPhRet, ?_, hD2', hJmpRet, ?_, ?_,
    ?_, ?_, ?_, hHFuel, ?_, ?_, ?_, ?_, ?_, hDE1, hDE2, ?_, hLF1, hLF2, ?_, ?_⟩
  · convert hRtr using 1
  · convert hShl using 1
  · convert hPrep1 using 1
  · convert hChalPrep using 1
  · convert hAb using 1
  · convert hKiBoot using 1
  · convert hSub using 1
  · convert hInitU using 1; dsimp [L]; omega
  · convert hInitEx using 1; dsimp [L]; omega
  · convert hHKind using 1
  · convert hH3 using 1
  · convert hH4 using 1
  · convert hHandU using 1; dsimp [L]; omega
  · convert hHEx using 1; dsimp [L]; omega
  · convert hDoneDef using 1; dsimp [L]; omega
  · convert hFinU using 1; dsimp [L]; omega
  · convert hFinExit using 1; dsimp [L]; omega

end ProgramLayout

/-! ## §2. Capped Semantic Model `mprimEval1Abort` & Unconditional 4-Class `IsQueryBoundP` -/

section SemanticAbortModel

/-- Query class on `primSpec + sigAndDdhSpec` matching `CapMode.fourSum2` on
`(primSpec + sessPrimSpec) + (sigOracleSpec + gapDhOracleSpec)`:
`.inl _` → `0` (`primSpec`), `.inr (.inl _)` → `2` (`sigOracleSpec`), `.inr (.inr _)` → `3` (`gapDhOracleSpec`). -/
@[expose] def ki1SrcCls : (primSpec + sigAndDdhSpec).Domain → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

/-- Decidable `Bool`-valued class predicate on `unifSpec + specAnsAt (primSpec + sigAndDdhSpec) ...`. -/
@[expose] def isKi1SrcCls (cls : Fin 4) :
    (unifSpec + specAnsAt (primSpec + sigAndDdhSpec)
      (ansBudgetSum primAnsBudget sigAndDdhAnsBudget)).Domain → Bool
  | .inl _ => false
  | .inr q => decide (ki1SrcCls q = cls)

/-- Embed a single `specAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget)`
query into `unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)`. -/
@[expose] def ki1SimSrc (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (q : (primSpec + sigAndDdhSpec).Domain) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
        (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
      { a : (primSpec + sigAndDdhSpec).Range q //
        ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q a } :=
  match q with
  | .inl pq =>
      (fun a : { a : primSpec.Range pq //
          ShortAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
            (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) (.inl (.inl pq)) a } =>
        ⟨a.1, (shortAnsAt_sum_inl_iff primAnsBudget sigAndDdhAnsBudget pq a.1).2
          ((shortAnsAt_sum_inl_iff primAnsBudget (sessPrimAnsBudget ℓ) pq a.1).1
            ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget (.inl pq) a.1).1 a.2))⟩) <$>
      (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
          (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (.inr (.inl (.inl pq)))) :
        OracleComp _ _)
  | .inr cq =>
      (fun a : { a : sigAndDdhSpec.Range cq //
          ShortAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
            (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) (.inr cq) a } =>
        ⟨a.1, (shortAnsAt_sum_inr_iff primAnsBudget sigAndDdhAnsBudget cq a.1).2
          ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget cq a.1).1 a.2)⟩) <$>
      (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
          (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (.inr (.inr cq))) :
        OracleComp _ _)

theorem ki1SimSrc_qb4 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type}
    (q : (primSpec + sigAndDdhSpec).Domain)
    (K : { a : (primSpec + sigAndDdhSpec).Range q //
        ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q a } →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
        (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) β)
    (caps : Fin 4 → ℕ)
    (hPos : 0 < caps (ki1SrcCls q))
    (hK : ∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsPredFourSum2 cls) t = true)
      (Function.update caps (ki1SrcCls q) (caps (ki1SrcCls q) - 1) cls)) :
    ∀ cls : Fin 4,
      IsQueryBoundP (ki1SimSrc ℓ Pt q >>= K)
        (fun t => liftPred (clsPredFourSum2 cls) t = true) (caps cls) := by
  intro cls
  rcases q with pq | (sq | dq)
  · dsimp only [ki1SimSrc, ki1SrcCls] at hPos hK ⊢
    rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind, isQueryBoundP_query_bind_iff]
    by_cases h0 : cls = 0
    · subst h0; refine ⟨Or.inr hPos, fun _ => isQueryBoundP_mono_nat (hK _ 0) ?_⟩
      simp only [Function.update_self]; split <;> omega
    · have hF : liftPred (clsPredFourSum2 cls) (.inr (.inl (.inl pq)) :
          (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) _).Domain) = false := by
        fin_cases cls <;> first | exact absurd rfl h0 | rfl
      refine ⟨Or.inl (by simp [hF]), fun _ => by simpa [hF, Function.update_of_ne h0] using hK _ cls⟩
  · dsimp only [ki1SimSrc, ki1SrcCls] at hPos hK ⊢
    rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind, isQueryBoundP_query_bind_iff]
    by_cases h2 : cls = 2
    · subst h2; refine ⟨Or.inr hPos, fun _ => isQueryBoundP_mono_nat (hK _ 2) ?_⟩
      simp only [Function.update_self]; split <;> omega
    · have hF : liftPred (clsPredFourSum2 cls) (.inr (.inr (.inl sq)) :
          (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) _).Domain) = false := by
        fin_cases cls <;> first | exact absurd rfl h2 | rfl
      refine ⟨Or.inl (by simp [hF]), fun _ => by simpa [hF, Function.update_of_ne h2] using hK _ cls⟩
  · dsimp only [ki1SimSrc, ki1SrcCls] at hPos hK ⊢
    rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind, isQueryBoundP_query_bind_iff]
    by_cases h3 : cls = 3
    · subst h3; refine ⟨Or.inr hPos, fun _ => isQueryBoundP_mono_nat (hK _ 3) ?_⟩
      simp only [Function.update_self]; split <;> omega
    · have hF : liftPred (clsPredFourSum2 cls) (.inr (.inr (.inr dq)) :
          (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) _).Domain) = false := by
        fin_cases cls <;> first | exact absurd rfl h3 | rfl
      refine ⟨Or.inl (by simp [hF]), fun _ => by simpa [hF, Function.update_of_ne h3] using hK _ cls⟩

/-- `ki1` CPS external state: `(fuel, kRem, rCaps, snap)`. -/
abbrev Ki1State (r₀ : ℕ) := ℕ × (Fin 2 → ℕ) × (Fin 4 → ℕ) × RAMSnapshot r₀

/-- Finish continuation of `mprimEval1Abort`: runs `R.finishP` via `evalPhaseAbort`, returning
`some (decodeOrDefault dOut outBits)` on normal completion or `none` on abort. -/
@[expose] def ki1AbortFinish (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {Out : Type} [BitCodec Out] (dOut : Out)
    (R : OracleRAMTransducer) (w : ℕ) (b : Bool) (st : Ki1State R.r) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (Option Out) :=
  evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none)
    (fun res _ =>
      match res with
      | some (outBits, _) => pure (some (decodeOrDefault dOut outBits))
      | none => pure none)
    (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
        (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
      (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin st.2.2.2
        [b]))
    st.2.2.1

/-- Game-query continuation of `mprimEval1Abort`: enforces `fuel`, `kRem (keyIndQueryKind kq)`,
runs `R.handleP` via `evalPhaseAbort`, checks `outBits.length ≤ n` and canonical response, and
resumes `K_after` (or aborts cleanly with `pure none`). -/
@[expose] def ki1AbortStepGame (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {S : Setup} {Out : Type} [BitCodec Out] (dOut : Out)
    (R : OracleRAMTransducer) (w n : ℕ)
    (kq : KeyIndQuery S)
    (_cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (st : Ki1State R.r)
    (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } →
      Ki1State R.r →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
        (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (Option Out)) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (Option Out) :=
  match st.1 with
  | 0 => ki1AbortFinish ℓ Pt dOut R w false st
  | fuel' + 1 =>
      let k := keyIndQueryKind kq
      if st.2.1 k = 0 then pure none
      else
        let kRem' := Function.update st.2.1 k (st.2.1 k - 1)
        evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none)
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
          (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
              (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
            (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
              (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) st.2.2.2 (BitCodec.encode kq)))
          st.2.2.1

/-- Complete cap-guarded semantic model for `kiClose1Prog`. -/
@[expose] def mprimEval1Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {S : Setup} {In Out : Type} [BitCodec In] [BitCodec Out] (dOut : Out)
    (R : OracleRAMTransducer) (w n qFuel : ℕ) (counts : Fin 2 → ℕ)
    (rCaps₀ : Fin 4 → ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (x : In) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (Option Out) :=
  evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none)
    (fun res rCaps₁ =>
      match res with
      | none => pure none
      | some (_, c_init) =>
          kiFold (kiPrimEnv_sigDdh ℓ Pt).simMPrim
            (ki1AbortStepGame ℓ Pt dOut R w n)
            (ki1AbortFinish ℓ Pt dOut R w)
            oa (qFuel, counts, rCaps₁, ⟨c_init.data, c_init.touched⟩))
    (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
        (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
      (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) (BitCodec.encode x)))
    rCaps₀

/-- Unconditional 4-class `IsQueryBoundP` for `kiFold` with `ki1AbortStepGame` / `ki1AbortFinish`:
whenever `oa` makes `≤ cExec` `MPrimGA` queries (restricted to `ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)`),
the folded computation respects `rCaps + ![cExec, cExec, 0, 0]`. -/
private theorem isQueryBoundP_kiFold_ki1Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {S : Setup} {Out : Type} [BitCodec Out] (dOut : Out)
    (R : OracleRAMTransducer) (w n : ℕ) :
    ∀ (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (cExec : ℕ) (st : Ki1State R.r),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa)
        (fun q => q matches .inr (.inl _)) cExec →
      ∀ cls : Fin 4,
        IsQueryBoundP
          (kiFold (kiPrimEnv_sigDdh ℓ Pt).simMPrim
            (ki1AbortStepGame ℓ Pt dOut R w n)
            (ki1AbortFinish ℓ Pt dOut R w) oa st)
          (fun t => liftPred (clsPredFourSum2 cls) t = true)
          (st.2.2.1 cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := by
  have hFin : ∀ b (st : Ki1State R.r) cExec cls,
      IsQueryBoundP (ki1AbortFinish ℓ Pt dOut R w b st)
        (fun t => liftPred (clsPredFourSum2 cls) t = true)
        (st.2.2.1 cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := fun _ st cExec cls =>
    isQueryBoundP_evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (ki1SimSrc_qb4 ℓ Pt) (pure none) _
      (![cExec, cExec, 0, 0] : Fin 4 → ℕ) (fun _ => isQueryBoundP_pure _ _ _) _ st.2.2.1
      (fun res _ _ _ => by cases res <;> exact isQueryBoundP_pure _ _ _) cls
  refine isQueryBoundP_kiFold_gen (n := n) (kiPrimEnv_sigDdh ℓ Pt).simMPrim clsPredFourSum2
    (fun st => st.2.2.1) (ki1AbortStepGame ℓ Pt dOut R w n) (ki1AbortFinish ℓ Pt dOut R w)
    (isQueryBoundP_kiPrimEnv_sigDdh_step ℓ Pt) hFin fun kq _ st cExec K_after hAfter cls => ?_
  rcases st with ⟨fuel, kRem, rCaps, snap⟩
  cases fuel with
  | zero => exact hFin false (0, kRem, rCaps, snap) cExec cls
  | succ fuel' =>
      dsimp only [ki1AbortStepGame]; split_ifs
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (ki1SimSrc_qb4 ℓ Pt) (pure none) _
          (![cExec, cExec, 0, 0] : Fin 4 → ℕ) (fun _ => isQueryBoundP_pure _ _ _) _ rCaps
          (fun res rCaps' _ cls' => ?_) cls
        cases res with
        | none => exact isQueryBoundP_pure _ _ _
        | some pEnd =>
            dsimp only; split_ifs with hLen hEnc
            · exact hAfter ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _ cls'
            · exact isQueryBoundP_pure _ _ _
            · exact isQueryBoundP_pure _ _ _

/-- Unconditional 4-class `IsQueryBoundP` for `mprimEval1Abort`. -/
theorem isQueryBoundP_mprimEval1Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {S : Setup} {In Out : Type} [BitCodec In] [BitCodec Out] (dOut : Out)
    (R : OracleRAMTransducer) (w n qFuel cExec : ℕ) (counts : Fin 2 → ℕ)
    (qPrimR qSigR qDdhR : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (x : In)
    (hQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa)
      (fun q => q matches .inr (.inl _)) cExec) :
    ∀ cls : Fin 4,
      IsQueryBoundP
        (mprimEval1Abort ℓ Pt dOut R w n qFuel counts ![qPrimR, 0, qSigR, qDdhR] oa x)
        (fun t => liftPred (clsPredFourSum2 cls) t = true)
        ((![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls) := by
  intro cls
  have hCapsEq : (![qPrimR, 0, qSigR, qDdhR] : Fin 4 → ℕ) cls +
      (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls =
      (![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls := by
    fin_cases cls <;> simp
  rw [← hCapsEq]
  refine isQueryBoundP_evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (ki1SimSrc_qb4 ℓ Pt)
    (pure none) _ (![cExec, cExec, 0, 0] : Fin 4 → ℕ)
    (fun _ => isQueryBoundP_pure _ _ _) _ ![qPrimR, 0, qSigR, qDdhR]
    (fun res rCaps₁ _ cls' => ?_) cls
  cases res with
  | none => exact isQueryBoundP_pure _ _ _
  | some pInit =>
      exact isQueryBoundP_kiFold_ki1Abort ℓ Pt dOut R w n oa cExec
        (qFuel, counts, rCaps₁, ⟨pInit.2.data, pInit.2.touched⟩) hQB cls'

end SemanticAbortModel

/-! ## §3. Honest-Oracle Equivalence (`mprimEval1Abort_honest_eq_some`) -/

section HonestEquiv

/-- Embed `unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) ...` into
`unifSpec + specHonest (MPrimGA ℓ Pt + sigAndDdhSpec) (MPrimSigDdhHonest ℓ Pt MP)`. -/
@[expose] def restrictAnsToHonestSigDdh (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl
      (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
        (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + sigAndDdhSpec)
        (MPrimSigDdhHonest ℓ Pt MP))) :=
  Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest
    (mprimSigDdhHonest_shortAnsAt (MP := MP))

/-- Exact honest-oracle equivalence: under `restrictHonest (MPrimSigDdhHonest ℓ Pt MP)`,
`mprimEval1Abort` NEVER aborts on honest inputs and agrees identically with `some <$> mprimEval1`! -/
theorem mprimEval1Abort_honest_eq_some (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {In Out : Type} [BitCodec In] [BitCodec Out] (dOut : Out)
    {MP : ModelPrimBundle ℓ Pt} (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : OracleRAMTransducer) (w n qFuel : ℕ) (hn1 : 1 ≤ n) (counts : Fin 2 → ℕ)
    (qPrimR qSigR qDdhR : ℕ)
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) In Unit Bool Out)
    (hGame : ws.game = keyIndGame S)
    (hCIn : ∀ x : In, ws.cIn.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b])
    (hCAOutDef : ws.cAOut.defaultVal = false)
    (hCOut : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault dOut bs)
    (honestIn : In → Prop)
    (hHonResp : RAMHandleChainHonestResp ws R w RAMMacros.none 2 qFuel counts n honestIn SigDdhAnsHonest)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (hAdvBnd : AdvGameBounded (keyIndGame S) qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa))
    (x : In) (hHonX : honestIn x)
    (hRQB : ∀ cls : Fin 4, cls ≠ 1 →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
            (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
          (R.evalKernel w RAMMacros.none ws
            (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa) x qFuel))
        (fun t => isKi1SrcCls cls t = true)
        ((![qPrimR, 0, qSigR, qDdhR] : Fin 4 → ℕ) cls))
    (qInit qFin : ℕ) (qKind : Fin 2 → ℕ) (Sp : ℕ)
    (hChainByKind : RAMHandleChainHaltsByKind ws R w RAMMacros.none 2 qFuel counts qInit qKind qFin
      n (keyIndNIO n) Sp (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
    (hXIO : (BitCodec.encode x).length ≤ keyIndNIO n) :
    simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
        (mprimEval1Abort ℓ Pt dOut R w n qFuel counts ![qPrimR, 0, qSigR, qDdhR] oa x) =
      some <$>
        simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
          (mprimEval1 ℓ Pt R w ws oa x qFuel) := by
  let hP_src : (q : (primSpec + sigAndDdhSpec).Domain) → (primSpec + sigAndDdhSpec).Range q → Prop :=
    fun q u => match q with
      | .inl pq => MPrimAnsHonest ℓ Pt MP (.inl pq) u
      | .inr cq => SigDdhAnsHonest (.inr cq) u ∧ ShortAnsAt sigAndDdhSpec sigAndDdhAnsBudget cq u
  have hP_to_SigDdh : ∀ q u, hP_src q u → SigDdhAnsHonest q u := fun q u h => by
    rcases q with _ | _; exact ⟨MP.P, hP, hSpqr, h.1⟩; exact h.1
  have hP_to_Short : ∀ q u, hP_src q u →
      ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q u := fun q u h => by
    rcases q with pq | cq
    · exact (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget pq u).2 h.2
    · exact (shortAnsAt_sum_inr_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget cq u).2 h.2
  -- Delegate `evalPhaseAbort` over `ramRunPhase` directly to shared `evalPhaseAbort_honest_step` (`RComp := Eq`)!
  have hPhaseAbortStep :
      ∀ {β γ : Type} (p₀ : RAMProgram R.r) (T₀ Q₀ : ℕ)
        (post₀ : List Bool → RAMSnapshot R.r → Prop) (snap : RAMSnapshot R.r) (bs : List Bool)
        (K_run : Option (List Bool × RAMCfg R.r) → (Fin 4 → ℕ) →
          OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
            (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (Option β))
        (K_ref : List Bool × RAMSnapshot R.r →
          OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + sigAndDdhSpec)
            (MPrimSigDdhHonest ℓ Pt MP)) (Option β))
        (K_qb : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + (primSpec + sigAndDdhSpec)) γ)
        (rCaps : Fin 4 → ℕ),
      RAMPhaseHaltsAt (primSpec + sigAndDdhSpec) w RAMMacros.none p₀ T₀ Q₀ Sp
        (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) post₀ snap bs →
      (∀ cls : Fin 4, cls ≠ 1 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
              (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
            (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none p₀ T₀ snap bs >>= K_qb))
          (fun t => isKi1SrcCls cls t = true) (rCaps cls)) →
      (∀ (outBits : List Bool) (c_end : RAMCfg R.r) (rCaps' : Fin 4 → ℕ),
        post₀ outBits ⟨c_end.data, c_end.touched⟩ →
        (outBits, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot R.r)) ∈
          supportHonest SigDdhAnsHonest
            (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none p₀ T₀ snap bs) →
        (∀ cls : Fin 4, cls ≠ 1 →
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
                (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
              (K_qb (outBits, ⟨c_end.data, c_end.touched⟩)))
            (fun t => isKi1SrcCls cls t = true) (rCaps' cls)) →
        simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP) (K_run (some (outBits, c_end)) rCaps') =
          K_ref (outBits, ⟨c_end.data, c_end.touched⟩)) →
      simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
          (evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none) K_run
            (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
                (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
              (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none p₀ T₀ snap bs))
            rCaps) =
        simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
            (simulateQ (embedSigDdh ℓ Pt)
              (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none p₀ T₀ snap bs)) >>=
          K_ref := fun p₀ T₀ Q₀ post₀ snap bs K_run K_ref K_qb rCaps hHalt hQBAll hCont =>
    evalPhaseAbort_honest_step (H_src := hP_src) (H_hon := SigDdhAnsHonest) (ιC := { cls : Fin 4 // cls ≠ 1 })
      ki1SrcCls (ki1SimSrc ℓ Pt) (restrictAnsToHonestSigDdh ℓ Pt MP) (embedSigDdh ℓ Pt) Eq
      (fun _ _ _ h => bind_congr h) (fun _ => rfl) (fun _ => rfl) hP_to_SigDdh hP_to_Short
      (fun q _ _ hk => by
        rcases q with pq | cq <;>
          (dsimp only [ki1SimSrc, embedSigDdh]
           rw [simulateQ_map, simulateQ_spec_query, simulateQ_spec_query]
           dsimp only [restrictAnsToHonestSigDdh,
             Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest, restrictHonest]
           rw [Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
           exact bind_congr fun s => by simpa only [Function.comp_apply, pure_bind] using hk s.1 s.2))
      Subtype.val (fun ic => isKi1SrcCls ic.1) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun q => ⟨⟨ki1SrcCls q, by rcases q with _ | (_ | _) <;> simp [ki1SrcCls]⟩, rfl⟩)
      p₀ post₀ snap bs (pure none) K_run K_ref (fun _ => K_qb) rCaps hHalt
      (fun ic => hQBAll ic.1 ic.2)
      (fun out c rc hp hm hq => hCont out c rc hp hm (fun cls hne => hq ⟨cls, hne⟩))
  -- Apply `hPhaseAbortStep` to `initP`, then induct over `oa` for the handle loop + `finishP`!
  have hInitHalt := hChainByKind x (by rw [hCIn]; exact hXIO)
  rw [hCIn] at hInitHalt
  unfold mprimEval1Abort mprimEval1
  rw [simulateQ_bind, map_bind]
  dsimp only [OracleRAMTransducer.evalKernel] at hRQB
  rw [hCIn] at hRQB
  have hFinEq : ∀ (b : Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      (∀ b' : Bool, (ws.cAOut.encode b').length ≤ n →
        RAMPhaseHaltsAt (primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin qFin Sp
          (ansBudgetSum primAnsBudget sigAndDdhAnsBudget)
          (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp) ∧
            (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
          snap (ws.cAOut.encode b')) →
      (∀ cls : Fin 4, cls ≠ 1 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
              (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
            (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin snap
              [b] >>= fun p => pure (ws.cOut.decodeOut p.1)))
          (fun t => isKi1SrcCls cls t = true) (rCaps cls)) →
      1 ≤ n →
      simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
          (ki1AbortFinish ℓ Pt dOut R w b (fuel, rem, rCaps, snap)) =
        some <$>
          simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
            (simulateQ (embedSigDdh ℓ Pt)
              (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin snap
                (ws.cAOut.encode b)) >>= fun q => pure (ws.cOut.decodeOut q.1)) := by
    intro b fuel rem rCaps snap hFinH hFinQB hn1
    have hF1 := hFinH b (by rw [hCAOut]; exact hn1)
    rw [hCAOut] at hF1 ⊢; rw [simulateQ_bind, map_bind]
    refine hPhaseAbortStep R.finishP R.tFin qFin _ snap [b] _ _ (fun p => pure (ws.cOut.decodeOut p.1))
      rCaps hF1 hFinQB fun outBits _ _ _ _ _ => by simp only [simulateQ_pure, map_pure, hCOut]
  have hLoopEq : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      AdvGameBounded (keyIndGame S) fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') →
      RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp
        (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) fuel rem snap →
      RAMHandleLoopHonestResp ws R w RAMMacros.none 2 n SigDdhAnsHonest fuel rem snap →
      (∀ cls : Fin 4, cls ≠ 1 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
              (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
            (runRAMHandleLoop (W_chal := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
              (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') fuel snap >>= fun q =>
              evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin
                q.2 (ws.cAOut.encode q.1) >>= fun r => pure (ws.cOut.decodeOut r.1)))
          (fun t => isKi1SrcCls cls t = true) (rCaps cls)) →
      simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
          (kiFold (kiPrimEnv_sigDdh ℓ Pt).simMPrim
            (ki1AbortStepGame ℓ Pt dOut R w n)
            (ki1AbortFinish ℓ Pt dOut R w) oa' (fuel, rem, rCaps, snap)) =
        some <$>
          simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
            (mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
              oa' fuel snap >>= fun q =>
              simulateQ (embedSigDdh ℓ Pt)
                (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin
                  q.2 (ws.cAOut.encode q.1)) >>= fun r => pure (ws.cOut.decodeOut r.1)) := by
    intro oa'
    induction oa' using OracleComp.inductionOn with
    | pure b =>
        intro fuel rem rCaps snap _ hLoopH _ hQB
        have hFinH := match fuel, hLoopH with | 0, h => h | _ + 1, h => h.1
        dsimp only [kiFold, mprimHandleLoop, OracleComp.construct_pure]; simp only [pure_bind]
        exact hFinEq b fuel rem rCaps snap hFinH (fun cls hne => by
          simpa only [simulateQ_pure, runRAMHandleLoop, OracleComp.construct_pure, pure_bind, hCAOut] using hQB cls hne) hn1
    | query_bind t mx ih =>
        intro fuel rem rCaps snap hAdv hLoopH hHon hQB
        rcases t with u | (mpq | kq)
        · change simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
              ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
                  (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (.inl u)) : OracleComp _ _) >>=
                fun v => kiFold (kiPrimEnv_sigDdh ℓ Pt).simMPrim (ki1AbortStepGame ℓ Pt dOut R w n)
                  (ki1AbortFinish ℓ Pt dOut R w) (mx v) (fuel, rem, rCaps, snap)) = _
          rw [simulateQ_bind, simulateQ_spec_query]
          change _ = some <$> simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
              (((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inl u)) : OracleComp _ _) >>=
                fun v => mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                  (mx v) fuel snap) >>= _)
          rw [bind_assoc, simulateQ_bind, simulateQ_spec_query, map_bind]
          dsimp only [restrictAnsToHonestSigDdh,
            Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest, restrictHonest]
          refine bind_congr fun v => ih v fuel rem rCaps snap (advGameBounded_unif_step hAdv v) hLoopH hHon fun cls hne => ?_
          have h0 := hQB cls hne
          rw [show simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) : OracleComp _ _) >>= mx) =
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : OracleComp _ _) >>=
                fun v' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v') by rw [simulateQ_bind, simulateQ_spec_query]; rfl] at h0
          change IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
              (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
            (((liftM (OracleSpec.query (spec := unifSpec + (primSpec + sigAndDdhSpec)) (.inl u)) : OracleComp _ _) >>=
              fun v' => runRAMHandleLoop (W_chal := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
                (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v')) fuel snap) >>= _)) _ _ at h0
          rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at h0; dsimp only [restrictAnsAt] at h0
          simpa [isKi1SrcCls] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 v
        · change simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
              ((kiPrimEnv_sigDdh ℓ Pt).simMPrim mpq >>= fun a =>
                kiFold (kiPrimEnv_sigDdh ℓ Pt).simMPrim (ki1AbortStepGame ℓ Pt dOut R w n)
                  (ki1AbortFinish ℓ Pt dOut R w) (mx a.1) (fuel, rem, rCaps, snap)) = _
          rw [simulateQ_bind]
          change _ = some <$> simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
              (((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (.inr (.inl mpq))) : OracleComp _ _) >>=
                fun a => mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                  (mx a) fuel snap) >>= _)
          rw [bind_assoc, simulateQ_bind, simulateQ_spec_query, map_bind]
          dsimp only [restrictHonest]; rw [map_eq_bind_pure_comp, bind_assoc]
          have hSimEq : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq))) : OracleComp _ _) >>= mx) =
              liftComp (mprimProbImpl ℓ Pt MP mpq) (unifSpec + keyIndSpec S) >>=
                fun a' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a') := by
            rw [simulateQ_bind, simulateQ_spec_query, liftComp_eq_liftM]; rcases mpq with _ | _ <;> rfl
          rcases mpq with pq | spq <;>
            (dsimp only [kiPrimEnv_sigDdh]; rw [simulateQ_map, simulateQ_spec_query]
             dsimp only [restrictAnsToHonestSigDdh,
               Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest]
             rw [Functor.map_map, map_eq_bind_pure_comp, bind_assoc]
             refine bind_congr fun s => ?_; simp only [Function.comp_apply, pure_bind]
             refine ih s.1 fuel rem rCaps snap (advGameBounded_mprim_step hAdv s.2.1) hLoopH hHon fun cls hne => ?_
             have h0 := hQB cls hne
             rw [hSimEq, runRAMHandleLoop_liftComp_bind, liftComp_eq_liftM, bind_assoc,
               simulateQ_bind, aflSimulateQ_restrictAnsAt_liftM_probComp] at h0
             exact aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp [isKi1SrcCls]) _ h0 s.2.1)
        · have hSimK : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))) : OracleComp _ _) >>= mx) =
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : OracleComp _ _) >>=
                fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a) := by
            rw [simulateQ_bind, simulateQ_spec_query]; rfl
          cases fuel with
          | zero =>
              dsimp only [kiFold, ki1AbortStepGame, mprimHandleLoop, OracleComp.construct_query_bind]
              simp only [pure_bind, hCAOutDef]
              exact hFinEq false 0 rem rCaps snap hLoopH (fun cls hne => by
                have h0 := hQB cls hne; rw [hSimK] at h0; dsimp only [runRAMHandleLoop] at h0
                rw [OracleComp.construct_query_bind] at h0; simpa [hCAOutDef, hCAOut] using h0) hn1
          | succ fuel' =>
              obtain ⟨hFitK, hRemPos, hAdvNext⟩ := advGameBounded_keyInd_step hAdv
              have hHandleH := hLoopH.2 kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos (by rw [hGame]; exact hFitK)
              rw [hGame] at hHandleH
              have hEncEq : ws.game.encQ kq = BitCodec.encode kq := by rw [hGame]; rfl
              have hStepEq : stepFuel w R.tStep R.tStepK ws.game kq = stepFuel w R.tStep R.tStepK (keyIndGame S) kq := by rw [hGame]
              have hDecEq : ∀ bs, ws.game.decR kq bs = (keyIndGame S).decR kq bs := fun _ => by rw [hGame]
              have hQBHandle : ∀ cls : Fin 4, cls ≠ 1 →
                  IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
                      (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
                    (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
                      (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) snap (BitCodec.encode kq) >>= fun p =>
                      runRAMHandleLoop (W_chal := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
                        (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx ((keyIndGame S).decR kq p.1))) fuel' p.2 >>= fun q =>
                      evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin
                        q.2 (ws.cAOut.encode q.1) >>= fun r => pure (ws.cOut.decodeOut r.1)))
                    (fun t => isKi1SrcCls cls t = true) (rCaps cls) := fun cls hne => by
                have h0 := hQB cls hne; rw [hSimK] at h0
                change IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
                    (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
                  ((evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
                      (stepFuel w R.tStep R.tStepK ws.game kq) snap (ws.game.encQ kq) >>= fun p =>
                    runRAMHandleLoop (W_chal := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
                      (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx (ws.game.decR kq p.1))) fuel' p.2) >>= _)) _ _ at h0
                rw [bind_assoc] at h0; simpa only [hEncEq, hStepEq, hDecEq] using h0
              change simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
                  (if rem (keyIndQueryKind kq) = 0 then pure none
                    else evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none) _
                      (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
                          (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
                        (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
                          (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) snap (BitCodec.encode kq))) rCaps) =
                some <$> simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
                  ((simulateQ (embedSigDdh ℓ Pt) (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
                      (stepFuel w R.tStep R.tStepK ws.game kq) snap (ws.game.encQ kq)) >>= fun p =>
                    mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                      (mx (ws.game.decR kq p.1)) fuel' p.2) >>= _)
              split_ifs with hZ
              · exact absurd hZ (by omega)
              rw [bind_assoc, simulateQ_bind, map_bind, hEncEq, hStepEq]
              refine hPhaseAbortStep R.handleP (stepFuel w R.tStep R.tStepK (keyIndGame S) kq)
                (qKind (keyIndQueryKind kq)) _ snap (BitCodec.encode kq) _ _ _ rCaps
                hHandleH hQBHandle fun outBits c_end rCaps' hPost hMem hQBNext => ?_
              have hResp := hHon kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos
                (by rw [hGame]; exact hFitK) (outBits, ⟨c_end.data, c_end.touched⟩)
                (by rw [hStepEq, hEncEq]; exact hMem)
              rw [hGame] at hResp; obtain ⟨hCan, hLen, hHonNext⟩ := hResp
              dsimp only; split_ifs with h1
              · rw [hDecEq]; exact ih ((keyIndGame S).decR kq outBits) fuel'
                  (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
                  rCaps' ⟨c_end.data, c_end.touched⟩ (hAdvNext _) hPost.2.2 hHonNext hQBNext
              · exact absurd hLen h1
  rw [hCIn]
  refine hPhaseAbortStep R.initP R.tInit qInit _ (RAMSnapshot.empty R.r) (BitCodec.encode x) _ _ _
    ![qPrimR, 0, qSigR, qDdhR] hInitHalt hRQB fun outBits c_init rCaps₁ hPost₀ hMem₀ hQB₁ => ?_
  have hHon₀ := hHonResp x hHonX (outBits, ⟨c_init.data, c_init.touched⟩) (by rw [hCIn]; exact hMem₀)
  exact hLoopEq oa qFuel counts rCaps₁ ⟨c_init.data, c_init.touched⟩ hAdvBnd hPost₀.2.2 hHon₀ hQB₁

/-- `eqOnAnsAt` congruence for `mprimEval1Abort`: since `kiPrimEnv_sigDdh` and `ki1AbortStepGame`
only ever pass `ShortAnsAt` answers into `oa`, two adversaries agreeing on `ansBudgetSum`
produce identically the same `mprimEval1Abort` distribution! -/
theorem mprimEval1Abort_congr_eqOnAnsAt (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {S : Setup} {In Out : Type} [BitCodec In] [BitCodec Out] (dOut : Out)
    (R : OracleRAMTransducer) (w n qFuel : ℕ) (counts : Fin 2 → ℕ)
    (rCaps₀ : Fin 4 → ℕ)
    {X_B g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B g_B) (x : In) :
    mprimEval1Abort ℓ Pt dOut R w n qFuel counts rCaps₀ X_B x =
      mprimEval1Abort ℓ Pt dOut R w n qFuel counts rCaps₀ g_B x := by
  have hFold := kiFold_congr_eqOnAnsAt (S := S) (n := n) (kiPrimEnv_sigDdh ℓ Pt).simMPrim
    (ki1AbortStepGame ℓ Pt dOut R w n) (ki1AbortFinish ℓ Pt dOut R w) Eq
    (fun _ _ => rfl) (fun _ _ _ h => bind_congr h) (fun _ _ _ h => bind_congr h)
    fun kq _ _ st _ _ _ hk => by
      rcases st with ⟨fuel, kRem, rCaps, snap⟩
      cases fuel with
      | zero => rfl
      | succ fuel' =>
          dsimp only [ki1AbortStepGame]; split_ifs
          · rfl
          · refine congrArg (fun K => evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none) K _ rCaps) ?_
            funext res rCaps'; cases res with
            | none => rfl
            | some pEnd =>
                dsimp only; split_ifs with hLen hEnc
                · exact hk ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _
                · rfl
                · rfl
  unfold mprimEval1Abort
  refine congrArg (fun K => evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none) K _ rCaps₀) ?_
  funext res rCaps₁; cases res with
  | none => rfl
  | some pInit => exact hFold X_B g_B _ hEq

end HonestEquiv

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1
