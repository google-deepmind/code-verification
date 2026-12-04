/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1 -- proof-setup: allow-public-import kiClose1Prog, mprimEval1Abort, KiClose1Layout appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiInnerSub, kiPrimEnv_sigDdh appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public description bounds
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import RAMRedForAbstract, KeyIndAdvOK appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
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
import Mathlib.Tactic.Ring

/-!
# Flat Multi-Stage 1-Stage KeyInd Closer Execution & Linking Theorems (`FlatKeyIndClose1Exec`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Proves the execution coupling (`kiClose1_exec`) for `kiClose1Prog` and exports the top-level
flat multi-stage linking theorems for `GapSigEufCma` and `GapDhWithSign`:
* `flatLink_gapSig_mprim`, `flatLink_gapDh_mprim` (parametric `T_H`, arbitrary `dispFuel`,
  tight additive `D_H` with exponent `1` on `ramLinkFactor`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMKindBudget RAMMacros
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt
  TargetRAMWithin TransducerWireSpec WireCodec ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma linkOverhead natFieldBits natToBits
  nativeGameCodec nativeWire packBits ramInstrBits ramInstrPreCost ramKindIO ramLoad ramProgramBits
  ramQueryIOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin ramTime ramTime0
  ramTimeK ramWireMax restrictAnsAt runnerIOK specAnsAt stepFuel supportAnsAt unpackWords wordsFor
  writeWords)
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
  MPrimSigDdhHonest coupPure_restrictHonest_of_ansAt coupPure_simulateQ embedSigDdh
  gapDh_adv_le_of_mprimEval1 gapSig_adv_le_of_mprimEval1 isQueryBoundP_routeMPrimToSigDdh_ddh_of
  isQueryBoundP_routeMPrimToSigDdh_prim_of isQueryBoundP_routeMPrimToSigDdh_sig_of mprimEval1
  mprimSigDdhHonest_shortAnsAt mprimSigDdh_shortAns_nonempty
  simulateQ_restrictAnsToHonest_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow natFieldBits_mono ramExec ramExec_det_halt ramExec_step
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec
  RAMDataFits ShortAnsNonemptyAt ValidCapTarget and_one_eq_zero_iff and_two_eq_zero_iff capReg
  capReg_injective capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredFourSum2 constBootHeader
  constBootHeader_exec constBootHeader_length copyWordsCode copyWordsCode_exec copyWordsCode_length
  copyWordsMem exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false
  exec_branch_lt_true exec_const exec_copy exec_jump exec_load exec_store fA fA_injective fR
  fR_injective fR_ne_fA isProtectedCapReg leafBitTag linkRegs modeSpec_fourSum2 packBits_length
  packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length queryDispatchLen
  ramDataFits_empty ramDataFits_ramLoad ramInstrBits_ge_six ramRunHaltsAt_of_supportAnsAt regALen
  regAOut regAPtr regBank regCap0 regCap1 regCap2 regCap3 regCur regOne regOutLen regOutPtr
  regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA
  sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length unpackWords_zero wordsFor_ge
  wordsFor_le_self wordsFor_mono wordsFor_succ wordsFor_zero writeWords_cons writeWords_in
  writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispFuel advQuerySitesAux np_ramRunHaltsAt_iff unpackWords_writeWords_packBits zeroMemRange
  zeroWordsCode zeroWordsCode_exec zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length hubPassEntryPC primHubTailCode
  primHubTailCode_length queryDispatch_exec_short regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  decode_sum_eq_inl decode_sum_inl_cons isHubSavedReg_fR writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  IsSavedAbove IsSavedMemAbove bankSz embStage embStage_injective hrChain hubBuf1Addr hubBuf2Addr
  immCapC isSavedAbove_mono isSavedMemAbove_mono rChain sBit slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isSavedBelow_ne_high_fR isSavedMemBelow_not_highSlot isSavedMemBelow_not_hub
  isSavedMemBelow_not_stageBank upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2_zero relocCallDisp2_exec
  relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (loadBoolForStageCode
  loadBoolForStageCode_exec loadBoolForStageCode_length loadGQWordsAtStageBankCode
  loadGQWordsAtStageBankCode_exec loadGQWordsAtStageBankCode_length relocCallDispPC2_stage_bounds
  relocCallUnit2_stage_length stageUnitLen2 stepFuel_le_tStep)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (halts_and_eqOnAnsAt_of_coup_noQ
  halts_and_eqOnAnsAt_of_coup_noQ_at15 natFieldBits_linkRegs_rChain_le targetRAMWithin_mono)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (pqChalAnsBudget_eq_sigAndDdh
  shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery applyConsts
  applyConsts_eq_of_not_mem applyConsts_getElem_of_nodup capDecFall_dnq capDecJump_dnq capReg_val
  constInstrs constInstrs_dnq dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false
  dnq_branch_lt_true dnq_const dnq_copy dnq_jump fA_val fR_val instrNoMemOp instrNoStore
  instrStraightTag instrWrittenRegs reg_ne_of_val reg_not_mem_of_val straightCfgRun
  straightCfgRun_dnq straightCfgRun_dnq_branch_eq straightCfgRun_dnq_jump straightCfgRun_mem
  straightCfgRun_pc straightCfgRun_queries straightCfgRun_reg_frame straightCfgRun_time
  straightCfgRun_touched straightCfgStep straightRunOK straightStepOK sysReg_val writtenRegs)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose (decode_sum_prefix
  isSavedBelow_ne_sys kiClose_checkLenJump_exec kiClose_doneExit_exec kiClose_fR_of_phase
  kiClose_fuel0_exec kiClose_haltRegAPtr_exec kiClose_handlePrefix_exec
  kiClose_honest_eq_of_coup_some kiClose_hubCtx_mk kiClose_loadBoolAndSetPh2_exec kiClose_potDrop
  kiClose_saved_of_phase kiClose_stageMem_write mkLoad_of_le_ramWireMin stepFuel_le_perKind2
  update_sub1_le wordsFor_pos_of_pos)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiInnerSub KiPrimEnv
  KiSavedAbove isQueryBoundP_inr_step4 kiFold kiPrimEnv_sigDdh mprimCls)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (applyConsts_eq_of_not_mem_fst
  evalPhaseAbort evalPhaseAbort_pure fastShiftLeft1Code fastShiftLeft1Code_length
  fastShiftRight1Code fastShiftRight1Code_length kiAbortCode kiAbortCode_exec kiAbortCode_length
  kiAbortSlot kiBoot_common_exec kiKindGuardCode kiKindGuardCode_exec kiKindGuardCode_length
  kiRPrimCall_exec kiReg_isHubSavedReg kiReg_kiSavedAbove kiReg_ne_embStage kiReg_ne_isSavedBelow
  kiReg_ne_of_ne kiSlot_isSavedMemAbove kiSlot_not_isSavedMemBelow ki_fits_of_lt_64
  ki_len_le_w_mul_wordsFor ki_nodup_of_val_map ki_phaseRet_exec ki_stageBank_bounds
  mkGInv_frame_caps regKi3 regKiDdhRem regKiFuel regKiMask regKiPrimRem regKiRem0 regKiRem1
  regKiSaveOut regKiSavePh regKiSigRem regKiWSub1 relocCallUnit2_exec_abortQB4
  shortAnsAt_keyInd_of_enc)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1 (Ki1State KiClose1Layout
  isKi1SrcCls isQueryBoundP_mprimEval1Abort ki1AbortFinish ki1AbortStepGame ki1BootCode
  ki1BootCode_length ki1RouterCode ki1RouterCode_length ki1SimSrc ki1SrcCls kiClose1Prog
  kiClose1Prog_queryBound kiClose1Prog_ramProgramBits_le kiClose1Prog_segments kiClose1Seg0
  kiClose1Seg0_length kiClose1Seg1 kiClose1Seg1_length kiClose1Seg2 kiClose1Seg2_length
  kiClose1Seg3 mprimEval1Abort mprimEval1Abort_congr_eqOnAnsAt mprimEval1Abort_honest_eq_some
  restrictAnsToHonestSigDdh)

/-! ## §0. Local Register-Disjointness, Arithmetic & `GlobalStateInv` Helpers -/

section Helpers

private theorem ki1Src_word0_bits {w ptr len : ℕ} {mem : ℕ → ℕ}
    {q_src : (primSpec + sigAndDdhSpec).Domain} {rem : List Bool} (hw : 2 ≤ w)
    (hDec : BitCodec.decode (α := (primSpec + sigAndDdhSpec).Domain) (unpackWords w mem ptr len) = some (q_src, rem)) :
    let w0 := mem ptr
    match q_src with
    | .inl _ => 1 ≤ len ∧ w0.testBit 0 = false
    | .inr (.inl _) => 2 ≤ len ∧ w0.testBit 0 = true ∧ w0.testBit 1 = false
    | .inr (.inr _) => 2 ≤ len ∧ w0.testBit 0 = true ∧ w0.testBit 1 = true := by
  have hw0 : 0 < w := by omega
  have hLenU : (unpackWords w mem ptr len).length = len := unpackWords_length hw0 mem ptr len
  have hP := decode_sum_prefix hDec
  rcases q_src with pq | cq
  · obtain ⟨rest, hEq, _⟩ := hP
    have h1 : 1 ≤ len := by rw [← hLenU, hEq]; simp
    have hb0 : (unpackWords w mem ptr len)[0]'(by omega) = false := by simp [hEq]
    rw [unpackWords_getElem hw0 mem ptr len 0 (by omega)] at hb0
    simpa [Nat.zero_div, Nat.zero_mod] using And.intro h1 hb0
  · obtain ⟨rest, hEq, hDecC⟩ := hP
    have hP2 := decode_sum_prefix hDecC
    rcases cq with sq | dq
    · obtain ⟨rest2, rfl, _⟩ := hP2
      have h2 : 2 ≤ len := by rw [← hLenU, hEq]; simp
      have hb0 : (unpackWords w mem ptr len)[0]'(by omega) = true := by simp [hEq]
      have hb1 : (unpackWords w mem ptr len)[1]'(by omega) = false := by simp [hEq]
      rw [unpackWords_getElem hw0 mem ptr len 0 (by omega)] at hb0
      rw [unpackWords_getElem hw0 mem ptr len 1 (by omega)] at hb1
      simp only [Nat.zero_div, Nat.zero_mod, Nat.div_eq_of_lt (by omega : 1 < w),
        Nat.mod_eq_of_lt (by omega : 1 < w), Nat.add_zero] at hb0 hb1
      exact ⟨h2, hb0, hb1⟩
    · obtain ⟨rest2, rfl, _⟩ := hP2
      have h2 : 2 ≤ len := by rw [← hLenU, hEq]; simp
      have hb0 : (unpackWords w mem ptr len)[0]'(by omega) = true := by simp [hEq]
      have hb1 : (unpackWords w mem ptr len)[1]'(by omega) = true := by simp [hEq]
      rw [unpackWords_getElem hw0 mem ptr len 0 (by omega)] at hb0
      rw [unpackWords_getElem hw0 mem ptr len 1 (by omega)] at hb1
      simp only [Nat.zero_div, Nat.zero_mod, Nat.div_eq_of_lt (by omega : 1 < w),
        Nat.mod_eq_of_lt (by omega : 1 < w), Nat.add_zero] at hb0 hb1
      exact ⟨h2, hb0, hb1⟩

end Helpers

local macro "ki1_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map,
      List.getElem_cons_zero, List.getElem_cons_succ,
      Function.comp_def, writtenRegs, instrWrittenRegs, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_cons, List.nodup_nil, not_false_eq_true, and_true,
      regZero, regOne, regW, regBank, regCap0, regCap1, regCap2, regCap3,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2,
      regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiPrimRem, regKiSigRem, regKiDdhRem,
      regKiSaveOut, regKiSavePh, regKi3, regKiMask, regKiWSub1, sBit, embStage,
      capReg_val, sysReg, fR, fA, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

/-! ## §1. Local Execution Helpers (`ki1Router_exec`, `ki1Boot_exec`) -/

section LocalExec

private theorem ki1Router_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime abortPC rChalPrepPC basePC : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    {q_src : (primSpec + sigAndDdhSpec).Domain} {rem : List Bool}
    (hw : 2 ≤ w)
    (hProg : ProgAt p basePC (ki1RouterCode abortPC rChalPrepPC basePC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (_hMemW : c.data.mem (c.data.regs regAPtr) < 2 ^ w)
    (hFitP : Fits w (c.data.regs regKiPrimRem))
    (hFitS : Fits w (c.data.regs regKiSigRem))
    (hFitD : Fits w (c.data.regs regKiDdhRem))
    (hDec : BitCodec.decode (α := (primSpec + sigAndDdhSpec).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (q_src, rem))
    (hTime : c.time + 9 ≤ maxTime) :
    let remReg := match q_src with
      | .inl _ => regKiPrimRem (r_A := r_A)
      | .inr (.inl _) => regKiSigRem (r_A := r_A)
      | .inr (.inr _) => regKiDdhRem (r_A := r_A)
    if c.data.regs remReg = 0 then
      ∃ c' : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = abortPC ∧
        c'.data.mem = c.data.mem ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧
        c'.time ≤ c.time + 7 ∧
        (∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg)
    else
      ∃ c' : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = (match q_src with | .inl _ => basePC + 14 | .inr _ => rChalPrepPC) ∧
        c'.data.mem = c.data.mem ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧
        c'.time ≤ c.time + (match q_src with | .inl _ => 5 | .inr _ => 9) ∧
        c'.data.regs remReg = c.data.regs remReg - 1 ∧
        (∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, remReg] : List _) → c'.data.regs rg = c.data.regs rg) := by
  have hwBits := ki1Src_word0_bits hw hDec
  have hPow2 : 2 < 2 ^ w := lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
  let w0 := c.data.mem (c.data.regs regAPtr)
  have hFitAnd1 : Fits w (w0 &&& 1) := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have hFitAnd2 : Fits w (w0 &&& 2) := Nat.lt_of_le_of_lt Nat.and_le_right hPow2
  let seg0 : RAMProgram (linkRegs rChain r_A) :=
    [.load regTmp1 regAPtr, .bin .and regTmp2 regTmp1 regOne, .branch (.eq regTmp2 regZero) (basePC + 12)]
  let seg1 : RAMProgram (linkRegs rChain r_A) :=
    [.const regTmp3 2, .bin .and regTmp2 regTmp1 regTmp3, .branch (.eq regTmp2 regZero) (basePC + 9)]
  let segD : RAMProgram (linkRegs rChain r_A) :=
    [.branch (.eq regKiDdhRem regZero) abortPC, .bin .sub regKiDdhRem regKiDdhRem regOne, .jump rChalPrepPC]
  let segS : RAMProgram (linkRegs rChain r_A) :=
    [.branch (.eq regKiSigRem regZero) abortPC, .bin .sub regKiSigRem regKiSigRem regOne, .jump rChalPrepPC]
  let segP : RAMProgram (linkRegs rChain r_A) :=
    [.branch (.eq regKiPrimRem regZero) abortPC, .bin .sub regKiPrimRem regKiPrimRem regOne]
  have hSplit : ki1RouterCode (r_A := r_A) abortPC rChalPrepPC basePC = seg0 ++ (seg1 ++ (segD ++ (segS ++ segP))) := rfl
  rw [hSplit] at hProg
  obtain ⟨hP0, hPR1⟩ := ProgAt.split_append hProg
  obtain ⟨hP1, hPR2⟩ := ProgAt.split_append hPR1
  obtain ⟨hPD, hPR3⟩ := ProgAt.split_append hPR2
  obtain ⟨hPS, hPP⟩ := ProgAt.split_append hPR3
  have hP01 : ProgAt p basePC (seg0 ++ seg1) := by
    have h := ProgAt.split_append (s₁ := seg0 ++ seg1) (s₂ := segD ++ (segS ++ segP)) (by simpa [List.append_assoc] using hProg)
    exact h.1
  rcases q_src with pq | (sq | dq)
  · have hAnd0 : w0 &&& 1 = 0 := (and_one_eq_zero_iff w0).2 hwBits.2
    let pre2 : RAMProgram (linkRegs rChain r_A) := [.load regTmp1 regAPtr, .bin .and regTmp2 regTmp1 regOne]
    have dPre := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime) pre2 regTmp2 regZero c hP0 hpc (by simp [pre2]; omega)
      ⟨trivial, by simpa [straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
         Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regOne (r_A := r_A) ≠ regTmp1), hOne] using hFitAnd1, trivial⟩
      (by simp [pre2, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regOne (r_A := r_A) ≠ regTmp1),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp2),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp1), hOne, hZero, hAnd0, w0])
    let c3 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 12, (straightCfgRun pre2 c).data, (straightCfgRun pre2 c).time + 1, c.queries, (straightCfgRun pre2 c).touched⟩
    have hFr3 : ∀ rg, rg ∉ ([regTmp1, regTmp2] : List _) → c3.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact straightCfgRun_reg_frame pre2 c rg (by simp [pre2, writtenRegs, instrWrittenRegs, hrg])
    have hC3_t : c3.time = c.time + 3 := by dsimp [c3]; rw [straightCfgRun_time pre2 c (by simp [pre2, instrStraightTag])]; rfl
    have hC3_tc : c3.touched = insert (c.data.regs regAPtr) c.touched := by simp [c3, pre2, straightCfgRun, straightCfgStep]
    have hPR3 : c3.data.regs regKiPrimRem = c.data.regs regKiPrimRem := hFr3 regKiPrimRem (reg_not_mem_of_val (by ki1_reg_val))
    have dCap := capDecFall_dnq (w := w) (maxTime := maxTime) regKiPrimRem regZero regOne c3
      (by simpa [seg0, seg1, segD, segS, Nat.add_assoc] using hPP) rfl
      ((hFr3 regZero (reg_not_mem_of_val (by ki1_reg_val))).trans hZero)
      ((hFr3 regOne (reg_not_mem_of_val (by ki1_reg_val))).trans hOne)
      (by rw [hPR3]; unfold Fits at hFitP ⊢; omega) (by omega)
    rw [hPR3] at dCap; dsimp only; split_ifs with hZ
    · simp only [hZ, ↓reduceIte] at dCap
      exact ⟨_, (dPre.trans dCap).ramExec_eq (spec := spec), rfl, straightCfgRun_mem pre2 c (by simp [pre2, instrNoStore]),
        rfl, by rw [hC3_tc], by dsimp; omega, fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hFr3 rg (by simp [hrg])⟩
    · simp only [hZ, ↓reduceIte] at dCap
      exact ⟨_, (dPre.trans dCap).ramExec_eq (spec := spec), rfl, straightCfgRun_mem pre2 c (by simp [pre2, instrNoStore]),
        rfl, by rw [hC3_tc], by dsimp; omega, by simp [RAMData.set], fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [RAMData.set, Function.update_of_ne hrg.2.2.2]; exact hFr3 rg (by simp [hrg])⟩
  · have hAnd1Ne : w0 &&& 1 ≠ 0 := fun h => absurd ((and_one_eq_zero_iff w0).1 h) (by rw [hwBits.2.1]; decide)
    have hAnd2Z : w0 &&& 2 = 0 := (and_two_eq_zero_iff w0).2 hwBits.2.2
    let pre5 : RAMProgram (linkRegs rChain r_A) :=
      [.load regTmp1 regAPtr, .bin .and regTmp2 regTmp1 regOne, .branch (.eq regTmp2 regZero) (basePC + 12),
       .const regTmp3 2, .bin .and regTmp2 regTmp1 regTmp3]
    have dPre := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime) pre5 regTmp2 regZero c hP01 hpc (by simp [pre5]; omega)
      (by simp only [pre5, straightRunOK, straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval, Function.update_self,
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regOne (r_A := r_A) ≠ regTmp1),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp2),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp1),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regTmp1 (r_A := r_A) ≠ regTmp3),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regTmp1 (r_A := r_A) ≠ regTmp2), hOne, hZero]
          exact ⟨trivial, hFitAnd1, hAnd1Ne, hPow2, hFitAnd2, trivial⟩)
      (by simp [pre5, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regTmp1 (r_A := r_A) ≠ regTmp3),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regTmp1 (r_A := r_A) ≠ regTmp2),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp2),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp3),
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp1), hZero, hAnd2Z, w0])
    let c6 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 9, (straightCfgRun pre5 c).data, (straightCfgRun pre5 c).time + 1, c.queries, (straightCfgRun pre5 c).touched⟩
    have hFr6 : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3] : List _) → c6.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact straightCfgRun_reg_frame pre5 c rg (by simp [pre5, writtenRegs, instrWrittenRegs, hrg])
    have hC6_t : c6.time = c.time + 6 := by dsimp [c6]; rw [straightCfgRun_time pre5 c (by simp [pre5, instrStraightTag])]; rfl
    have hC6_tc : c6.touched = insert (c.data.regs regAPtr) c.touched := by simp [c6, pre5, straightCfgRun, straightCfgStep]
    have hSR6 : c6.data.regs regKiSigRem = c.data.regs regKiSigRem := hFr6 regKiSigRem (reg_not_mem_of_val (by ki1_reg_val))
    have dCap := capDecJump_dnq (w := w) (maxTime := maxTime) regKiSigRem regZero regOne c6
      (by simpa [seg0, seg1, segD, Nat.add_assoc] using hPS) rfl
      ((hFr6 regZero (reg_not_mem_of_val (by ki1_reg_val))).trans hZero)
      ((hFr6 regOne (reg_not_mem_of_val (by ki1_reg_val))).trans hOne)
      (by rw [hSR6]; unfold Fits at hFitS ⊢; omega) (by omega)
    rw [hSR6] at dCap; dsimp only; split_ifs with hZ
    · simp only [hZ, ↓reduceIte] at dCap
      exact ⟨_, (dPre.trans dCap).ramExec_eq (spec := spec), rfl, straightCfgRun_mem pre5 c (by simp [pre5, instrNoStore]),
        rfl, by rw [hC6_tc], by dsimp; omega, hFr6⟩
    · simp only [hZ, ↓reduceIte] at dCap
      exact ⟨_, (dPre.trans dCap).ramExec_eq (spec := spec), rfl, straightCfgRun_mem pre5 c (by simp [pre5, instrNoStore]),
        rfl, by rw [hC6_tc], by dsimp; omega, by simp [RAMData.set], fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [RAMData.set, Function.update_of_ne hrg.2.2.2]; exact hFr6 rg (by simp [hrg])⟩
  · have hAnd1Ne : w0 &&& 1 ≠ 0 := fun h => absurd ((and_one_eq_zero_iff w0).1 h) (by rw [hwBits.2.1]; decide)
    have hAnd2Ne : w0 &&& 2 ≠ 0 := fun h => absurd ((and_two_eq_zero_iff w0).1 h) (by rw [hwBits.2.2]; decide)
    let c6 := straightCfgRun (seg0 ++ seg1) c
    have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) (seg0 ++ seg1) c hP01 hpc (by simp [seg0, seg1]; omega) (by
      simp only [seg0, seg1, List.cons_append, List.nil_append, straightRunOK, straightStepOK, straightCfgStep,
        RAMData.set, RAMBinOp.eval, Function.update_self,
        Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regOne (r_A := r_A) ≠ regTmp1),
        Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp2),
        Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp3),
        Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regZero (r_A := r_A) ≠ regTmp1),
        Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regTmp1 (r_A := r_A) ≠ regTmp3),
        Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regTmp1 (r_A := r_A) ≠ regTmp2), hOne, hZero]
      exact ⟨trivial, hFitAnd1, hAnd1Ne, hPow2, hFitAnd2, hAnd2Ne, trivial⟩)
    have hFr6 : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3] : List _) → c6.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact straightCfgRun_reg_frame (seg0 ++ seg1) c rg (by simp [seg0, seg1, writtenRegs, instrWrittenRegs, hrg])
    have hC6_pc : c6.pc = basePC + 6 := by rw [straightCfgRun_pc (seg0 ++ seg1) c (by simp [seg0, seg1, instrStraightTag]), hpc]; rfl
    have hC6_t : c6.time = c.time + 6 := straightCfgRun_time (seg0 ++ seg1) c (by simp [seg0, seg1, instrStraightTag])
    have hC6_q : c6.queries = c.queries := straightCfgRun_queries (seg0 ++ seg1) c
    have hC6_tc : c6.touched = insert (c.data.regs regAPtr) c.touched := by simp [c6, seg0, seg1, straightCfgRun, straightCfgStep]
    have hDR6 : c6.data.regs regKiDdhRem = c.data.regs regKiDdhRem := hFr6 regKiDdhRem (reg_not_mem_of_val (by ki1_reg_val))
    have dCap := capDecJump_dnq (w := w) (maxTime := maxTime) regKiDdhRem regZero regOne c6
      (by simpa [seg0, seg1, Nat.add_assoc] using hPD) hC6_pc
      ((hFr6 regZero (reg_not_mem_of_val (by ki1_reg_val))).trans hZero)
      ((hFr6 regOne (reg_not_mem_of_val (by ki1_reg_val))).trans hOne)
      (by rw [hDR6]; unfold Fits at hFitD ⊢; omega) (by omega)
    rw [hDR6] at dCap; dsimp only; split_ifs with hZ
    · simp only [hZ, ↓reduceIte] at dCap
      exact ⟨_, (dPre.trans dCap).ramExec_eq (spec := spec), rfl, straightCfgRun_mem (seg0 ++ seg1) c (by simp [seg0, seg1, instrNoStore]),
        hC6_q, by rw [hC6_tc], by dsimp; omega, hFr6⟩
    · simp only [hZ, ↓reduceIte] at dCap
      exact ⟨_, (dPre.trans dCap).ramExec_eq (spec := spec), rfl, straightCfgRun_mem (seg0 ++ seg1) c (by simp [seg0, seg1, instrNoStore]),
        hC6_q, by rw [hC6_tc], by dsimp; omega, by simp [RAMData.set], fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          simp [RAMData.set, Function.update_of_ne hrg.2.2.2]; exact hFr6 rg (by simp [hrg])⟩

private theorem ki1Boot_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime bootPC initPC qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hPBoot : ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec qSigR qDdhR))
    (hPSeg0 : ProgAt p 6 [ .const regW w, .jump bootPC ])
    (hPKiBoot : ProgAt p bootPC (ki1BootCode w j qFuel cnt0 cnt1 qPrimR qSigR qDdhR initPC bootPC))
    (hQF : Fits w qFuel) (hC0 : Fits w cnt0) (hC1 : Fits w cnt1)
    (hQP : Fits w qPrimR) (hQS : Fits w qSigR) (hQD : Fits w qDdhR)
    (hCap0 : Fits w (qPrimR + cExec)) (hCap1 : Fits w cExec)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    {xBits : List Bool} (hXLen : xBits.length ≤ ramWireMin)
    {c₀ : RAMCfg (linkRegs rChain r_A)}
    (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) xBits = some c₀)
    (hTime : 11 * wordsFor w ramWireMin + 40 ≤ maxTime) :
    ∃ c_init : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c_init ∧
      GlobalStateInv w c_init ∧
      c_init.pc = initPC ∧
      c_init.queries = 0 ∧
      c_init.time ≤ 11 * wordsFor w ramWireMin + 40 ∧
      c_init.data.regs regKi3 = 3 ∧
      c_init.data.regs regKiWSub1 = w - 1 ∧
      c_init.data.regs regKiMask = 2 ^ (w - 1) - 1 ∧
      c_init.data.regs regKiFuel = qFuel ∧
      c_init.data.regs regKiRem0 = cnt0 ∧
      c_init.data.regs regKiRem1 = cnt1 ∧
      c_init.data.regs regKiPrimRem = qPrimR ∧
      c_init.data.regs regKiSigRem = qSigR ∧
      c_init.data.regs regKiDdhRem = qDdhR ∧
      c_init.data.regs regBank = stageBank w j ∧
      c_init.data.regs regKiSavePh = 0 ∧
      (∀ cls : Fin 4, c_init.data.regs (capReg cls) = (![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls) ∧
      (∀ k : Fin r_A, c_init.data.regs (fA k) = 0) ∧
      (∀ i : Fin rChain, (i.val < 100 ∨ 112 ≤ i.val) → c_init.data.regs (fR i) = 0) ∧
      (∀ u < bankSz w, c_init.data.mem (stageBank w j + u) =
        (writeWords (fun _ => 0) 0 (xBits.length :: packBits w xBits)) u) ∧
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c_init.data.mem addr = 0) := by
  have hw64 := G_geom.hw_lo; have hw192 := G_geom.hw_hi; have hPow := G_geom.pow_eq
  obtain ⟨_, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  let nW := 1 + wordsFor w ramWireMin
  let pairs14 : List (Fin (linkRegs rChain r_A) × ℕ) :=
    [(regKi3, 3), (regKiWSub1, w - 1), (regKiMask, 2 ^ (w - 1) - 1), (regKiFuel, qFuel),
     (regKiRem0, cnt0), (regKiRem1, cnt1), (regKiPrimRem, qPrimR), (regKiSigRem, qSigR), (regKiDdhRem, qDdhR),
     (regBank, stageBank w j), (regKiSavePh, 0), (regSrcB, 0), (regOutPtr, stageBank w j), (regOutLen, nW)]
  have hND14 : (pairs14.map Prod.fst).Nodup := ki_nodup_of_val_map (by simp only [pairs14]; ki1_reg_val)
  have hFitW : Fits w w := ki_fits_of_lt_64 hw64 (by omega)
  have hFitMask : Fits w (2 ^ (w - 1) - 1) := by
    unfold Fits; have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  obtain ⟨c_init, hs, hG, hpc, hq, ht, hAt, hCaps, hZeroOther, hMemIn, hMemOut⟩ :=
    kiBoot_common_exec (spec := spec) (maxTime := maxTime) j G_geom pairs14 (by simp [pairs14]) hND14
      (by intro kv hkv; simp only [pairs14, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ki_fits_of_lt_64 hw64 (show 3 < 2 ^ 64 by decide)
          · unfold Fits at hFitW ⊢; omega
          · exact hFitMask
          · exact hQF
          · exact hC0
          · exact hC1
          · exact hQP
          · exact hQS
          · exact hQD
          · unfold Fits; omega
          · exact Nat.two_pow_pos w
          · exact Nat.two_pow_pos w
          · unfold Fits; omega
          · unfold Fits; dsimp [nW]; omega)
      ⟨reg_not_mem_of_val (by simp only [pairs14]; ki1_reg_val),
       reg_not_mem_of_val (by simp only [pairs14]; ki1_reg_val),
       reg_not_mem_of_val (by simp only [pairs14]; ki1_reg_val),
       fun cls => reg_not_mem_of_val (by simp only [pairs14]; ki1_reg_val)⟩
      (by simpa [pairs14] using applyConsts_getElem_of_nodup (Function.update (fun _ => 0) regW w) pairs14 11 (by simp [pairs14]) hND14)
      (by simpa [pairs14] using applyConsts_getElem_of_nodup (Function.update (fun _ => 0) regW w) pairs14 12 (by simp [pairs14]) hND14)
      (by simpa [pairs14] using applyConsts_getElem_of_nodup (Function.update (fun _ => 0) regW w) pairs14 13 (by simp [pairs14]) hND14)
      hPBoot hPSeg0 (by simpa [pairs14, nW, constInstrs, ki1BootCode, List.append_assoc] using hPKiBoot)
      hCap0 hCap1 hQS hQD hInBank hXLen hLoad hTime
  refine ⟨c_init, hs, hG, hpc, hq, ht,
    hAt 0 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 1 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 2 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 3 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 4 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 5 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 6 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 7 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 8 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 9 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hAt 10 (by simp [pairs14]) (reg_not_mem_of_val (by dsimp only [pairs14]; ki1_reg_val)),
    hCaps,
    fun k => hZeroOther (fA k) (reg_not_mem_of_val (by ki1_reg_val)) (fun cls => reg_ne_of_val (by ki1_reg_val))
      (reg_not_mem_of_val (by simp only [pairs14]; ki1_reg_val)),
    fun i hi => hZeroOther (fR i) (reg_not_mem_of_val (by ki1_reg_val)) (fun cls => reg_ne_of_val (by ki1_reg_val))
      (reg_not_mem_of_val (by simp only [pairs14]; ki1_reg_val)),
    hMemIn, hMemOut⟩

end LocalExec

/-! ## §2. Unified 3-Phase Execution Engine (`ki1Phase_exec`) -/

section PhaseEngine

private theorem evalOracleRAM_eq_map {ι : Type} {spec : OracleSpec ι} {r : ℕ} {In Out : Type}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    [BitCodec In] [BitCodec Out]
    (w : ℕ) (p : RAMProgram r) (dOut : Out) (T : ℕ) (x : In)
    {c₀ : RAMCfg r} (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀) :
    evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x =
      (fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
        ramExec (spec := spec) w p T c₀ := by
  unfold evalOracleRAM; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only; rw [map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_; rcases o with _ | ⟨out, _⟩
  · rfl
  · dsimp only [Function.comp_apply, decodeOrDefault]; cases BitCodec.decode (α := Out) out <;> rfl

set_option maxHeartbeats 600000 in
private theorem ki1Phase_exec (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {r_A w slotWords maxTime outLen : ℕ} {β : Type}
    (j : Fin 8) (hj7 : j.val < 7) (G_geom : BankGeom w slotWords)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ)
    {p : RAMProgram (linkRegs rChain r_A)}
    (phIdx : Fin 3) (p₀ : RAMProgram R.r) (basePC exitPC T₀ Q₀ Sp₀ df tailReserve4 : ℕ)
    (post₀ : List Bool → RAMSnapshot R.r → Prop)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (K_abort : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) β)
    (K_cont : List Bool → RAMCfg R.r → (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
        (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) β)
    (K_none : (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
        (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) β)
    (L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers)
    (hLDef : L = {})
    (hPhMatch : (phIdx = 0 → basePC = L.initPC ∧ p₀ = R.initP ∧ exitPC = L.initExitPC) ∧
      (phIdx = 1 → basePC = L.handlePC ∧ p₀ = R.handleP ∧ exitPC = L.handleExitPC) ∧
      (phIdx = 2 → basePC = L.finPC ∧ p₀ = R.finishP ∧ exitPC = L.finExitPC))
    (hDf : advDispFuel (advQuerySitesAux 0 p₀).length ≤ df)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hT0Bank : T₀ ≤ bankSz w)
    (hWT0 : w * T₀ + 1 < 2 ^ w)
    (_hSp0 : Sp₀ ≤ bankSz w)
    (hTailMin : 100 ≤ tailReserve4)
    (_hOutPos : 1 ≤ outLen) (_hOutLe : outLen ≤ 2)
    (hPUnit : ProgAt p basePC
      (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
        basePC L.rCallPC exitPC L.abortPC p₀))
    (hPRouter : ProgAt p L.rCallPC (ki1RouterCode L.abortPC L.rChalPrepPC L.rCallPC))
    (hPShl : ProgAt p L.rPrimShlPC (fastShiftLeft1Code (hubBuf1Addr w) L.rPrimShlPC))
    (hPPrep1 : ProgAt p (L.rPrimShlPC + 78) [ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ])
    (hPD1 : ProgAt p L.dPC₁ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₁))
    (hPShr : ProgAt p L.afterD1 (fastShiftRight1Code (hubBuf2Addr w) L.afterD1))
    (hPRetPh : ProgAt p L.phaseRetPC
      [ .branch (.eq regKiSavePh regZero) (relocCallDispPC2 L.initPC R.initP),
        .branch (.eq regKiSavePh regOne) (relocCallDispPC2 L.handlePC R.handleP),
        .jump (relocCallDispPC2 L.finPC R.finishP) ])
    (hPChalPrep : ProgAt p L.rChalPrepPC [ .copy regTmp1 regAPtr, .copy regTmp2 regAOut ])
    (hPD2 : ProgAt p L.dPC₂ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₂))
    (hPJmpRet : ProgAt p L.afterD2 [ .jump L.phaseRetPC ])
    (_hPAbort : ProgAt p L.abortPC (kiAbortCode w slotWords outLen))
    (hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_ab → c_ab.pc = L.abortPC → c_ab.time + 5 ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec)
            (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
          (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p maxTime c_ab))
        K_abort)
    (snap : RAMSnapshot R.r) (inBits : List Bool)
    (rCaps₀ caps₀ : Fin 4 → ℕ) (c_start : RAMCfg (linkRegs rChain r_A))
    (hFitsSnap : RAMDataFits w snap.data)
    (_hSnapTouched : ∀ a ∈ snap.touched, a < bankSz w)
    (hInLenFit : Fits w inBits.length)
    (hInMem : 1 + (packBits w inBits).length ≤ bankSz w)
    (hPostMem : ∀ out snap', post₀ out snap' → ∀ a ∈ snap'.touched, a < bankSz w)
    (hHalts : RAMPhaseHaltsAt (primSpec + sigAndDdhSpec) w RAMMacros.none p₀ T₀ Q₀ Sp₀
      (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) post₀ snap inBits)
    (hGStart : GlobalStateInv w c_start)
    (hpcStart : c_start.pc = basePC)
    (hBankStart : c_start.data.regs regBank = stageBank w j)
    (hKi3Start : c_start.data.regs regKi3 = 3)
    (hKiW1Start : c_start.data.regs regKiWSub1 = w - 1)
    (hKiMStart : c_start.data.regs regKiMask = 2 ^ (w - 1) - 1)
    (hPhStart : c_start.data.regs regKiSavePh = phIdx.val)
    (hPRStart : c_start.data.regs regKiPrimRem = rCaps₀ 0)
    (hSRStart : c_start.data.regs regKiSigRem = rCaps₀ 2)
    (hDRStart : c_start.data.regs regKiDdhRem = rCaps₀ 3)
    (hFitR0 : Fits w (rCaps₀ 0)) (hFitR2 : Fits w (rCaps₀ 2)) (hFitR3 : Fits w (rCaps₀ 3))
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hRegsStart : ∀ i : Fin R.r, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w j + u) =
      (writeWords snap.data.mem 0 (inBits.length :: packBits w inBits)) u)
    (hTimeStart : 4 * c_start.time + 39 * T₀ + (270 + 8 * df) * Q₀ + tailReserve4 ≤ 4 * maxTime)
    (hExit : ∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (rCaps' caps' : Fin 4 → ℕ)
        (c_ex : RAMCfg (linkRegs rChain r_A)),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ → c₀'.time ≤ T₀ → c₀'.queries ≤ Q₀ →
      (∀ a ∈ c₀'.touched, a < bankSz w) → RAMDataFits w c₀'.data →
      GlobalStateInv w c_ex → c_ex.pc = exitPC →
      c_ex.data.regs regBank = stageBank w j → c_ex.data.regs regKi3 = 3 →
      c_ex.data.regs regKiWSub1 = w - 1 → c_ex.data.regs regKiMask = 2 ^ (w - 1) - 1 →
      c_ex.data.regs regKiPrimRem = rCaps' 0 → c_ex.data.regs regKiSigRem = rCaps' 2 →
      c_ex.data.regs regKiDdhRem = rCaps' 3 →
      rCaps' 0 ≤ rCaps₀ 0 ∧ rCaps' 2 ≤ rCaps₀ 2 ∧ rCaps' 3 ≤ rCaps₀ 3 →
      (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
      c_ex.data.regs regALen = outBits.length →
      stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R.r, c_ex.data.regs (fR (embStage j hr₀ i)) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = c₀'.data.mem u) →
      (∀ rg, rg ≠ regBank → rg ≠ regKiSavePh → rg ≠ regKiPrimRem → rg ≠ regKiSigRem →
        rg ≠ regKiDdhRem → (∀ cls, rg ≠ capReg cls) →
        (∀ i : Fin R.r, rg ≠ fR (embStage j hr₀ i)) →
        rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regCur, regPaused,
          regSrcB, regTmp1, regTmp2, regTmp3, regKiSaveOut] : List _) →
        c_ex.data.regs rg = c_start.data.regs rg) →
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) →
        (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
        c_ex.data.mem addr = c_start.data.mem addr) →
      4 * c_ex.time + 39 * (T₀ - c₀'.time) + 39 * (1 + wordsFor w outBits.length) + tailReserve4 ≤
        4 * maxTime + 24 →
      CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps'
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec)
            (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
          (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p maxTime c_ex))
        (K_cont outBits c₀' rCaps')) :
    CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps₀
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec)
          (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
        (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p maxTime c_start))
      (evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) K_abort
        (fun res rCaps' => match res with | none => K_none rCaps' | some (out, c') => K_cont out c' rCaps')
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec)
            (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
          (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none p₀ T₀ snap inBits))
        rCaps₀) := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hw2 : 2 ≤ w := by omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  obtain ⟨_, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  let c₀Init : RAMCfg R.r :=
    ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (inBits.length :: packBits w inBits)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w inBits).length + 1)⟩
  have hLoad₀ : ramLoad w snap inBits = some c₀Init := by
    unfold ramLoad; dsimp only; simp [hInLenFit, show Fits w ((packBits w inBits).length + 1) by unfold Fits; omega, c₀Init]
  have hRunEq : ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none p₀ T₀ snap inBits =
      ramExec (spec := primSpec + sigAndDdhSpec) w p₀ T₀ c₀Init := by rw [ramRunPhase_eq_ramExec, hLoad₀]
  rw [hRunEq]
  have hH0 : ramRunHaltsAt (primSpec + sigAndDdhSpec) w p₀ T₀ Q₀ Sp₀
      (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) (fun s => ∀ x ∈ s, x < bankSz w) post₀ T₀ c₀Init :=
    (np_ramRunHaltsAt_iff (primSpec + sigAndDdhSpec) w p₀ T₀ Q₀ Sp₀
      (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) (fun s => ∀ x ∈ s, x < bankSz w) post₀ T₀ c₀Init).1
      (ramRunHaltsAt_of_supportAnsAt (primSpec + sigAndDdhSpec) (memOK := fun s => ∀ x ∈ s, x < bankSz w)
        (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh)
        (fun hSub h a ha => h a (hSub ha)) fun o ho => by
        have ho' : o ∈ supportAnsAt (spec := primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget)
            (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none p₀ T₀ snap inBits) := by
          rw [hRunEq]; rwa [ramRunWithin_eq_ramExec w p₀ T₀ T₀ c₀Init (by dsimp [c₀Init]; omega)] at ho
        obtain ⟨out, c', rfl, ht, hq, hCard, hp⟩ := hHalts o ho'
        exact ⟨out, c', rfl, ht, hq, hCard, hp, hPostMem out ⟨c'.data, c'.touched⟩ hp⟩)
  let PresReg : Fin (linkRegs rChain r_A) → Prop := fun rg =>
    rg ≠ regBank ∧ rg ≠ regKiSavePh ∧ rg ≠ regKiPrimRem ∧ rg ≠ regKiSigRem ∧
    rg ≠ regKiDdhRem ∧ (∀ cls, rg ≠ capReg cls) ∧ (∀ i : Fin R.r, rg ≠ fR (embStage j hr₀ i)) ∧
    rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regCur, regPaused,
      regSrcB, regTmp1, regTmp2, regTmp3, regKiSaveOut] : List _)
  let Inv_ext : ℕ → ℕ → (Fin 4 → ℕ) → (Fin 4 → ℕ) → RAMCfg (linkRegs rChain r_A) → Prop :=
    fun tRem qRem rCaps caps c_L =>
      GlobalStateInv w c_L ∧ c_L.data.regs regBank = stageBank w j ∧
      c_L.data.regs regKi3 = 3 ∧ c_L.data.regs regKiWSub1 = w - 1 ∧
      c_L.data.regs regKiMask = 2 ^ (w - 1) - 1 ∧ c_L.data.regs regKiSavePh = phIdx.val ∧
      c_L.data.regs regKiPrimRem = rCaps 0 ∧ c_L.data.regs regKiSigRem = rCaps 2 ∧
      c_L.data.regs regKiDdhRem = rCaps 3 ∧
      rCaps 0 ≤ rCaps₀ 0 ∧ rCaps 2 ≤ rCaps₀ 2 ∧ rCaps 3 ≤ rCaps₀ 3 ∧
      (∀ cls : Fin 4, c_L.data.regs (capReg cls) = caps cls) ∧
      (∀ rg, PresReg rg → c_L.data.regs rg = c_start.data.regs rg) ∧
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) →
        (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) → c_L.data.mem addr = c_start.data.mem addr) ∧
      4 * c_L.time + 39 * tRem + (270 + 8 * df) * qRem + tailReserve4 ≤ 4 * maxTime
  have hPhaseRetExec : ∀ (c_r : RAMCfg (linkRegs rChain r_A)),
      c_r.pc = L.phaseRetPC → c_r.data.regs regZero = 0 → c_r.data.regs regOne = 1 →
      c_r.data.regs regKiSavePh = phIdx.val → c_r.time + 3 ≤ maxTime →
      ∃ c_d : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p maxTime c_r =
          ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p maxTime c_d ∧
        c_d.pc = relocCallDispPC2 basePC p₀ ∧ c_d.data = c_r.data ∧ c_d.queries = c_r.queries ∧
        c_d.touched = c_r.touched ∧ c_d.time ≤ c_r.time + 3 := fun c_r hpcR hZR hOR hPhR hTR => by
    obtain ⟨c_d, hsD, hpcD, hDataD, hqD, hTcD, htD⟩ :=
      ki_phaseRet_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (maxTime := maxTime) phIdx hPRetPh c_r hpcR hZR hOR hPhR hTR
    refine ⟨c_d, hsD, ?_, hDataD, hqD, hTcD, htD⟩
    fin_cases phIdx
    · obtain ⟨hB, hP, _⟩ := hPhMatch.1 rfl; subst hB; subst hP; exact hpcD
    · obtain ⟨hB, hP, _⟩ := hPhMatch.2.1 rfl; subst hB; subst hP; exact hpcD
    · obtain ⟨hB, hP, _⟩ := hPhMatch.2.2 rfl; subst hB; subst hP; exact hpcD
  have hInvStep : ∀ {tRem₁ tRem₂ qRem : ℕ} {rCaps caps : Fin 4 → ℕ} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem₁ qRem rCaps caps c₁ → tRem₂ + 1 ≤ tRem₁ → c₂.time ≤ c₁.time + 2 → c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico (stageBank w j) (stageBank w j + bankSz w) →
      (∀ rg : Fin (linkRegs rChain r_A), rg ≠ regTmp1 → (∀ i : Fin R.r, rg ≠ fR (embStage j hr₀ i)) → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c₂.data.mem addr = c₁.data.mem addr) →
      (∀ addr, stageBank w j ≤ addr → addr < stageBank w j + bankSz w → c₂.data.mem addr < 2 ^ w) →
      Inv_ext tRem₂ qRem rCaps caps c₂ := by
    intro tRem₁ tRem₂ qRem rCaps caps c₁ c₂
      ⟨hG1, hBk1, hK31, hW11, hM1, hPh1, hP1, hS1, hD1, hLe0, hLe2, hLe3, hCp1, hPr1, hMm1, hTm1⟩
      htD htC _ hTcC hRegC hMemC hMemIn
    have hG2 : GlobalStateInv w c₂ :=
      ⟨(hRegC regZero (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hG1.hZero,
       (hRegC regOne (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hG1.hOne,
       (hRegC regW (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hG1.hW,
       fun a => by by_cases hIn : stageBank w j ≤ a ∧ a < stageBank w j + bankSz w; exact hMemIn a hIn.1 hIn.2; rw [hMemC a (by omega)]; exact hG1.hMemFits a,
       fun a ha => by have ha' := hTcC ha; simp only [Finset.mem_union, Finset.mem_Ico] at ha'; rcases ha' with ha1 | ⟨_, _⟩; exact hG1.hTouched a ha1; omega,
       fun cls => by rw [hRegC (capReg cls) (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))]; exact hG1.hCapsFit cls⟩
    refine ⟨hG2,
      (hRegC regBank (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hBk1,
      (hRegC regKi3 (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hK31,
      (hRegC regKiWSub1 (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hW11,
      (hRegC regKiMask (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hM1,
      (hRegC regKiSavePh (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hPh1,
      (hRegC regKiPrimRem (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hP1,
      (hRegC regKiSigRem (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hS1,
      (hRegC regKiDdhRem (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans hD1,
      hLe0, hLe2, hLe3,
      fun cls => (hRegC (capReg cls) (reg_ne_of_val (by ki1_reg_val)) (fun i => reg_ne_of_val (by ki1_reg_val))).trans (hCp1 cls),
      fun rg hrg => (hRegC rg (fun h => hrg.2.2.2.2.2.2.2 (by simp [h])) hrg.2.2.2.2.2.2.1).trans (hPr1 rg hrg),
      fun a hOutB hOutH => (hMemC a hOutB).trans (hMm1 a hOutB hOutH), by omega⟩
  have hExecEq := relocCallUnit2_exec_abortQB4 (r_A := r_A)
    (ansSrc := ansBudgetSum primAnsBudget sigAndDdhAnsBudget)
    (ansOut := ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)
    (clsP := clsPredFourSum2) (T₀ := T₀) (Q₀ := Q₀) (Sp₀ := Sp₀) (maxTime := maxTime) (post₀ := post₀)
    (embStage j hr₀) (fun _ _ h => embStage_injective j hr₀ h)
    regBank (stageBank w j) (bankSz w) basePC L.rCallPC exitPC L.abortPC p₀
    ki1SrcCls (ki1SimSrc ℓ Pt) Inv_ext Rel_final K_abort (fun out c' rCaps' => K_cont out c' rCaps') (fun rCaps' => K_none rCaps')
    (by omega) (by omega) (by unfold Fits; omega) (by unfold Fits; omega) hSitesLt hPUnit
    hInvStep (fun hI => hI.2.1) (fun hI => by have := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)
    -- `hQueryAbort`
    (fun qRem rCaps caps c₀ c_q ptr len outR outLen k hk q_src rem hCap0 hFits0 hDec hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ hPre => by
      obtain ⟨c_pre, ⟨hGPre, _, _, _, _, _, hPPre, hSPre, hDPre, hLe0, hLe2, hLe3, _, _, _, hTmPre⟩,
        htQ, _, hTcQ, hMemQ, hFrQ⟩ := hPre
      have hPRQ : c_q.data.regs regKiPrimRem = rCaps 0 := (hFrQ regKiPrimRem (reg_not_mem_of_val (by ki1_reg_val))).trans hPPre
      have hSRQ : c_q.data.regs regKiSigRem = rCaps 2 := (hFrQ regKiSigRem (reg_not_mem_of_val (by ki1_reg_val))).trans hSPre
      have hDRQ : c_q.data.regs regKiDdhRem = rCaps 3 := (hFrQ regKiDdhRem (reg_not_mem_of_val (by ki1_reg_val))).trans hDPre
      have hRtr := ki1Router_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (w := w) (maxTime := maxTime)
        hw2 hPRouter c_q hpcQ hZQ ((hFrQ regOne (reg_not_mem_of_val (by ki1_reg_val))).trans hGPre.hOne)
        (by rw [hMemQ]; exact hGPre.hMemFits _) (by rw [hPRQ]; unfold Fits at hFitR0 ⊢; omega)
        (by rw [hSRQ]; unfold Fits at hFitR2 ⊢; omega) (by rw [hDRQ]; unfold Fits at hFitR3 ⊢; omega)
        (by rw [hUnpQ]; exact hDec) (by omega)
      dsimp only at hRtr
      split_ifs at hRtr with hZ
      swap
      · exfalso; apply hZ; rcases q_src with _ | (_ | _) <;> simp [ki1SrcCls] at hCap0 ⊢ <;> [rw [hPRQ, hCap0]; rw [hSRQ, hCap0]; rw [hDRQ, hCap0]]
      obtain ⟨c_ab, hsAb, hpcAb, hMemAb, _, hTcAb, htAb, hFrAb⟩ := hRtr
      have hAPBound : c_q.data.regs regAPtr < 15 * bankSz w := by
        have hBits := ki1Src_word0_bits hw2 (by rw [hUnpQ]; exact hDec)
        have : 1 ≤ wordsFor w (c_q.data.regs regALen) := wordsFor_pos_of_pos hw0 (by rcases q_src with _ | (_ | _) <;> omega); omega
      have hGAb : GlobalStateInv w c_ab :=
        mkGInv_frame_caps (W := [regTmp1, regTmp2, regTmp3, regAPtr, regALen, regAOut, regRetIdx]) hGPre (fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          exact (hFrAb rg (by simp [hrg])).trans (hFrQ rg (by simp [hrg])))
          (reg_not_mem_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))
          (reg_not_mem_of_val (by ki1_reg_val)) (fun cls => reg_not_mem_of_val (by ki1_reg_val))
          (fun a => by rw [hMemAb, hMemQ]; exact hGPre.hMemFits a)
          (fun a ha => by rcases Finset.mem_insert.1 (hTcAb ha) with rfl | haQ; exact hAPBound; rw [hTcQ] at haQ; exact hGPre.hTouched a haQ)
      rw [hsAb]; exact hAbortCoup caps c_ab hGAb hpcAb (by omega))
    -- `hQuery`
    (fun qRem rCaps caps c₀ c_q ptr len outR outLen k hk q_src rem K_after
        hPosR hFits0 hSite hAtQ hPreT0 hPreQ0 hDec hInBank0 hAns
        hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ hAOutQ hRetQ hRegsQ hMemQ hPre hResume => by
      obtain ⟨c_pre, ⟨hGPre, hBkPre, hK3Pre, hW1Pre, hMPre, hPhPre, hPPre, hSPre, hDPre,
        hLe0, hLe2, hLe3, hCpPre, hPrPre, hMmPre, hTmPre⟩, htQ, hqQ, hTcQ, hMemQ_pre, hFrQ⟩ := hPre
      have hPRQ : c_q.data.regs regKiPrimRem = rCaps 0 := (hFrQ regKiPrimRem (reg_not_mem_of_val (by ki1_reg_val))).trans hPPre
      have hSRQ : c_q.data.regs regKiSigRem = rCaps 2 := (hFrQ regKiSigRem (reg_not_mem_of_val (by ki1_reg_val))).trans hSPre
      have hDRQ : c_q.data.regs regKiDdhRem = rCaps 3 := (hFrQ regKiDdhRem (reg_not_mem_of_val (by ki1_reg_val))).trans hDPre
      have hCapQ : ∀ cls : Fin 4, c_q.data.regs (capReg cls) = caps cls := fun cls =>
        (hFrQ (capReg cls) (reg_not_mem_of_val (by ki1_reg_val))).trans (hCpPre cls)
      have hDecQ : BitCodec.decode (α := (primSpec + sigAndDdhSpec).Domain)
          (unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) = some (q_src, rem) := by rw [hUnpQ]; exact hDec
      have hW0Bits := ki1Src_word0_bits hw2 hDecQ
      have hQWordsPos : 1 ≤ wordsFor w (c_q.data.regs regALen) := wordsFor_pos_of_pos hw0 (by rcases q_src with _ | (_ | _) <;> omega)
      have hAPBound : c_q.data.regs regAPtr < 15 * bankSz w := by omega
      have hRtr := ki1Router_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (w := w) (maxTime := maxTime)
        hw2 hPRouter c_q hpcQ hZQ ((hFrQ regOne (reg_not_mem_of_val (by ki1_reg_val))).trans hGPre.hOne)
        (by rw [hMemQ_pre]; exact hGPre.hMemFits _) (by rw [hPRQ]; unfold Fits at hFitR0 ⊢; omega)
        (by rw [hSRQ]; unfold Fits at hFitR2 ⊢; omega) (by rw [hDRQ]; unfold Fits at hFitR3 ⊢; omega) hDecQ (by omega)
      dsimp only at hRtr
      split_ifs at hRtr with hZ
      · exfalso; rcases q_src with _ | (_ | _) <;> simp [ki1SrcCls] at hPosR hZ <;> [rw [hPRQ] at hZ; rw [hSRQ] at hZ; rw [hDRQ] at hZ] <;> omega
      obtain ⟨c_r1, hsR1, hpcR1, hMemR1, hqR1, hTcR1, htR1, hDecRemR1, hFrR1⟩ := hRtr
      rw [Nat.mul_succ] at hTmPre
      have hFrR1_nonKi : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, regKiPrimRem, regKiSigRem, regKiDdhRem] : List _) →
          c_r1.data.regs rg = c_q.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact hFrR1 rg (by rcases q_src with _ | (_ | _) <;> simp [hrg])
      have hAP_r1 : c_r1.data.regs regAPtr = c_q.data.regs regAPtr := hFrR1_nonKi regAPtr (reg_not_mem_of_val (by ki1_reg_val))
      have hAL_r1 : c_r1.data.regs regALen = c_q.data.regs regALen := hFrR1_nonKi regALen (reg_not_mem_of_val (by ki1_reg_val))
      have hAO_r1 : c_r1.data.regs regAOut = c_q.data.regs regAOut := hFrR1_nonKi regAOut (reg_not_mem_of_val (by ki1_reg_val))
      have hRet_r1 : c_r1.data.regs regRetIdx = c_q.data.regs regRetIdx := hFrR1_nonKi regRetIdx (reg_not_mem_of_val (by ki1_reg_val))
      have hCap_r1 : ∀ cls : Fin 4, c_r1.data.regs (capReg cls) = caps cls := fun cls =>
        (hFrR1_nonKi (capReg cls) (reg_not_mem_of_val (by ki1_reg_val))).trans (hCapQ cls)
      have hGR1 : GlobalStateInv w c_r1 :=
        mkGInv_frame_caps (W := [regTmp1, regTmp2, regTmp3, regKiPrimRem, regKiSigRem, regKiDdhRem, regAPtr, regALen, regAOut, regRetIdx]) hGPre (fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          exact (hFrR1_nonKi rg (by simp [hrg])).trans (hFrQ rg (by simp [hrg])))
          (reg_not_mem_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))
          (reg_not_mem_of_val (by ki1_reg_val)) (fun cls => reg_not_mem_of_val (by ki1_reg_val))
          (fun a => by rw [hMemR1, hMemQ_pre]; exact hGPre.hMemFits a)
          (fun a ha => by rcases Finset.mem_insert.1 (hTcR1 ha) with rfl | haQ; exact hAPBound; rw [hTcQ] at haQ; exact hGPre.hTouched a haQ)
      intro hQB; rw [hsR1]
      rcases q_src with pq | cq
      · dsimp only [ki1SrcCls] at hPosR ⊢; dsimp only at htR1
        have hQB0 := isQueryBoundP_inr_step4 (fun cls => liftPred (clsPredFourSum2 cls))
          (.inl (.inl pq) : (specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)).Domain)
          (fun ans => K_after ⟨ans.1, (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget pq ans.1).2
            ((shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt) primAnsBudget (sessPrimAnsBudget ℓ) pq ans.1).1
              ((shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget (.inl pq) ans.1).1 ans.2))⟩)
          caps 0 rfl (fun cls hne => by fin_cases cls <;> simp at hne <;> rfl) (fun cls => by
            have h0 := hQB cls; dsimp only [ki1SimSrc] at h0; rw [map_eq_bind_pure_comp, bind_assoc] at h0
            dsimp only [Function.comp_apply, pure_bind] at h0 ⊢; exact h0)
        have hLenFit1 : Fits w (c_r1.data.regs regALen + 1) := by
          have hLe := ki_len_le_w_mul_wordsFor hw0 (c_r1.data.regs regALen)
          rw [hAL_r1, hALQ] at hLe ⊢; have := Nat.mul_le_mul_left w (show wordsFor w (c₀.data.regs len) ≤ T₀ by omega); unfold Fits; omega
        have hInBuf1 : wordsFor w (c_r1.data.regs regALen + 1) ≤ bankSz w := by
          have h1 := wordsFor_succ hw0 (c_r1.data.regs regALen); have h2 := wordsFor_ge hw0 (c_r1.data.regs regALen)
          rw [hAL_r1, hALQ] at h1 h2 ⊢; omega
        have hDec_r1 : BitCodec.decode (α := (primSpec + sigAndDdhSpec).Domain)
            (unpackWords w c_r1.data.mem (c_r1.data.regs regAPtr) (c_r1.data.regs regALen)) = some (.inl pq, rem) := by
          rw [hMemR1, hAP_r1, hAL_r1]; exact hDecQ
        have hCall := kiRPrimCall_exec (spec_src := primSpec + sigAndDdhSpec) (spec_out := MPrimGA ℓ Pt + sigAndDdhSpec)
          (ansOut := ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) (mode := .fourSum2)
          (prePC := L.rPrimShlPC) (abortPC := L.abortPC) (maxTime := maxTime) G_geom (by decide) (by decide)
          hPShl hPPrep1 (by rw [show L.rPrimShlPC + 80 = L.dPC₁ by rw [hLDef]]; exact hPD1)
          (by rw [show L.rPrimShlPC + 80 + queryDispatchLen .fourSum2 = L.afterD1 by rw [hLDef]]; exact hPShr)
          (q_src := .inl pq) (q_out := .inl (.inl pq)) (rem := rem)
          (fun bs hbs => by obtain ⟨rest, rfl, hRest⟩ := decode_sum_prefix hbs; change ((BitCodec.decode (α := primSpec.Domain) rest).map _).map _ = _; rw [hRest]; rfl)
          (fun v _ hb0 hb1 => ⟨hb0, hb1⟩) id (fun _ => rfl) c_r1 hGR1 (by rw [hpcR1, hLDef])
          ((hFrR1_nonKi regKi3 (reg_not_mem_of_val (by ki1_reg_val))).trans ((hFrQ regKi3 (reg_not_mem_of_val (by ki1_reg_val))).trans hK3Pre))
          ((hFrR1_nonKi regKiMask (reg_not_mem_of_val (by ki1_reg_val))).trans ((hFrQ regKiMask (reg_not_mem_of_val (by ki1_reg_val))).trans hMPre))
          ((hFrR1_nonKi regKiWSub1 (reg_not_mem_of_val (by ki1_reg_val))).trans ((hFrQ regKiWSub1 (reg_not_mem_of_val (by ki1_reg_val))).trans hW1Pre))
          (by rw [hCap_r1 0]; exact hQB0.1) (by rw [hAP_r1, hAL_r1]; omega) (by rw [hAO_r1, hAOutQ]; split_ifs <;> omega)
          hLenFit1 hInBuf1 hDec_r1 (fun _ => by obtain ⟨rest, hBs, _⟩ := decode_sum_prefix hDec_r1; rw [hBs]; rfl)
          (fun a ha => by
            have haSrc : ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) (.inl pq) a :=
              (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget pq a).2
                ((shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt) primAnsBudget (sessPrimAnsBudget ℓ) pq a).1
                  ((shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget (.inl pq) a).1 ha))
            obtain ⟨hAT, _, hAMem⟩ := hAns ⟨a, haSrc⟩; dsimp only [id] at hAT hAMem ⊢
            set outBits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (primSpec + sigAndDdhSpec).Range q')
            rw [packBits_length hw0] at hAT hAMem
            have hWOutPos : 1 ≤ wordsFor w outBits.length := wordsFor_pos_of_pos hw0 (by change 1 ≤ (false :: _).length; simp)
            have hOutRIn : c₀.data.regs outR < bankSz w := hAMem (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_refl _, by omega⟩)
            have hLast := hAMem (c₀.data.regs outR + wordsFor w outBits.length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            have hOutLe := ki_len_le_w_mul_wordsFor hw0 outBits.length
            have := Nat.mul_le_mul_left w (show wordsFor w outBits.length ≤ T₀ by omega)
            have hS := wordsFor_succ hw0 outBits.length; have hD := wordsFor_ge hw0 outBits.length
            exact ⟨by unfold Fits; omega, by omega, by rw [hAO_r1, hAOutQ]; simp only [hOutRIn, ↓reduceIte]; omega, by rw [hAL_r1, hALQ]; omega⟩)
          (by rw [hAL_r1, hALQ]; omega)
        obtain ⟨nextC, hSimCall, hNextSpec⟩ := hCall
        rw [hSimCall]; dsimp only [ki1SimSrc]; rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
        refine CoupPure.bind (CoupPure.refl _) fun ans ans' hAnsEq => ?_; subst hAnsEq
        obtain ⟨hGN, hpcN, hOLN, hCap0N, hFrN, hMemNIn, hMemNOut, hqN, htN⟩ := hNextSpec ans
        dsimp only [id] at hOLN hMemNIn hMemNOut htN
        set outBits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (primSpec + sigAndDdhSpec).Range q')
        have haSrc : ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) (.inl pq) ans.1 :=
          (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget pq ans.1).2
            ((shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt) primAnsBudget (sessPrimAnsBudget ℓ) pq ans.1).1
              ((shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget (.inl pq) ans.1).1 ans.2))
        obtain ⟨hAT, _, hAMem⟩ := hAns ⟨ans.1, haSrc⟩; dsimp only at hAT hAMem
        have hPLen : (packBits w outBits).length = wordsFor w outBits.length := packBits_length hw0 _
        rw [hPLen] at hAT hAMem
        have hWOutPos : 1 ≤ wordsFor w outBits.length := wordsFor_pos_of_pos hw0 (by change 1 ≤ (false :: _).length; simp)
        have hOutRIn : c₀.data.regs outR < bankSz w := hAMem (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_refl _, by omega⟩)
        have hLast := hAMem (c₀.data.regs outR + wordsFor w outBits.length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        have hAOutEq : c_r1.data.regs regAOut = c₀.data.regs outR + stageBank w j := by rw [hAO_r1, hAOutQ]; simp only [hOutRIn, ↓reduceIte]
        have hPhN : (nextC ans).data.regs regKiSavePh = phIdx.val :=
          (hFrN regKiSavePh (reg_not_mem_of_val (by ki1_reg_val))).trans
            ((hFrR1_nonKi regKiSavePh (reg_not_mem_of_val (by ki1_reg_val))).trans ((hFrQ regKiSavePh (reg_not_mem_of_val (by ki1_reg_val))).trans hPhPre))
        obtain ⟨c_d, hsD, hpcD, hDataD, hqD, hTcD, htD⟩ :=
          hPhaseRetExec (nextC ans) (by rw [hpcN, hLDef]) hGN.hZero hGN.hOne hPhN (by rw [hAL_r1, hALQ] at htN; omega)
        rw [hsD]
        exact hResume ⟨ans.1, haSrc⟩ c_d hpcD (by rw [hDataD]; exact hGN.hZero) (by rw [hDataD]; exact hOLN)
          (by rw [hDataD, hFrN regRetIdx (reg_not_mem_of_val (by ki1_reg_val)), hRet_r1]; exact hRetQ)
          (fun i => by rw [hDataD, hFrN _ (reg_not_mem_of_val (by ki1_reg_val)), hFrR1_nonKi _ (reg_not_mem_of_val (by ki1_reg_val))]; exact hRegsQ i)
          (fun u hu => by
            rw [hDataD]
            by_cases hIn : c₀.data.regs outR ≤ u ∧ u < c₀.data.regs outR + (packBits w outBits).length
            · have hjLt : u - c₀.data.regs outR < (packBits w outBits).length := by omega
              rw [show stageBank w j + u = c_r1.data.regs regAOut + (u - c₀.data.regs outR) by omega, hMemNIn _ hjLt]
              have hWIn := writeWords_in c₀.data.mem (c₀.data.regs outR) (packBits w outBits) (u - c₀.data.regs outR) hjLt
              rw [show c₀.data.regs outR + (u - c₀.data.regs outR) = u by omega] at hWIn; exact hWIn.symm
            · rw [hMemNOut _ (Or.inl (by unfold hubBuf1Addr; omega)) (by rw [hAOutEq]; omega), hMemR1, hMemQ u hu, writeWords_out _ _ _ u (by dsimp only [outBits] at hIn ⊢; omega)])
          (by rw [hAL_r1, hALQ] at htN; omega)
          (fun c_L' htL' hqL' hTcL' hMemL' hFrL' => by
            have hRegPass : ∀ rg : Fin (linkRegs rChain r_A), rg ≠ fR (embStage j hr₀ outLen) →
                rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regCur, regPaused,
                  regSrcB, regTmp1, regTmp2, regTmp3, capReg 0, regKiPrimRem, regAOut, regRetIdx] : List _) →
                c_L'.data.regs rg = c_pre.data.regs rg := fun rg hEmb hL => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hL
              exact (hFrL' rg hL.2.2.2.2.2.2.2.2.1 hEmb).trans (by
                rw [hDataD, hFrN rg (by simp [hL]), hFrR1 rg (by simp [hL]), hFrQ rg (by simp [hL])])
            have hCapL' : ∀ cls : Fin 4, c_L'.data.regs (capReg cls) = Function.update caps 0 (caps 0 - 1) cls := fun cls => by
              rw [hFrL' (capReg cls) (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hDataD]
              fin_cases cls
              · simpa [Function.update_self, hCap_r1 0] using hCap0N
              · exact (hFrN (capReg 1) (reg_not_mem_of_val (by ki1_reg_val))).trans (hCap_r1 1)
              · exact (hFrN (capReg 2) (reg_not_mem_of_val (by ki1_reg_val))).trans (hCap_r1 2)
              · exact (hFrN (capReg 3) (reg_not_mem_of_val (by ki1_reg_val))).trans (hCap_r1 3)
            have hGL' : GlobalStateInv w c_L' :=
              ⟨(hFrL' regZero (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans (by rw [hDataD]; exact hGN.hZero),
               (hFrL' regOne (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans (by rw [hDataD]; exact hGN.hOne),
               (hFrL' regW (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans (by rw [hDataD]; exact hGN.hW),
               fun a => by rw [hMemL', hDataD]; exact hGN.hMemFits a,
               fun a ha => by rw [hTcL', hTcD] at ha; exact hGN.hTouched a ha,
               fun cls => by rw [hFrL' (capReg cls) (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hDataD]; exact hGN.hCapsFit cls⟩
            refine ⟨hGL',
              (hRegPass regBank (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hBkPre,
              (hRegPass regKi3 (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hK3Pre,
              (hRegPass regKiWSub1 (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hW1Pre,
              (hRegPass regKiMask (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hMPre,
              (hRegPass regKiSavePh (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hPhPre,
              by rw [hFrL' regKiPrimRem (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hDataD,
                   hFrN regKiPrimRem (reg_not_mem_of_val (by ki1_reg_val)), hDecRemR1, hPRQ]; dsimp only [ki1SrcCls]; rw [Function.update_self],
              by rw [(hRegPass regKiSigRem (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hSPre]; dsimp only [ki1SrcCls]; rw [Function.update_of_ne (by decide)],
              by rw [(hRegPass regKiDdhRem (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hDPre]; dsimp only [ki1SrcCls]; rw [Function.update_of_ne (by decide)],
              by dsimp only [ki1SrcCls]; rw [Function.update_self]; omega,
              by dsimp only [ki1SrcCls]; rw [Function.update_of_ne (by decide)]; exact hLe2,
              by dsimp only [ki1SrcCls]; rw [Function.update_of_ne (by decide)]; exact hLe3,
              hCapL',
              fun rg hrg => by
                have hNotL := hrg.2.2.2.2.2.2.2; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotL
                exact (hRegPass rg (hrg.2.2.2.2.2.2.1 outLen) (by simp [hNotL, hrg.2.2.2.2.2.1 0, hrg.2.2.1])).trans (hPrPre rg hrg),
              fun a hOutB hOutH => by
                rw [hMemL', hDataD, hMemNOut a hOutH (by rw [hAOutEq, hPLen]; omega), hMemR1, hMemQ_pre]; exact hMmPre a hOutB hOutH,
              by rw [hAL_r1, hALQ] at htN; rw [hPLen]; omega⟩) (hQB0.2 ans)
      · let clsL : Fin 4 := match cq with | .inl _ => 2 | .inr _ => 3
        have hClsEq : ki1SrcCls (.inr cq) = clsL := by rcases cq with _ | _ <;> rfl
        dsimp only at htR1
        have hQB_c := isQueryBoundP_inr_step4 (fun cls => liftPred (clsPredFourSum2 cls))
          (.inr cq : (specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)).Domain)
          (fun ans => K_after ⟨ans.1, (shortAnsAt_sum_inr_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget cq ans.1).2
            ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget cq ans.1).1 ans.2)⟩)
          caps clsL (by rcases cq with _ | _ <;> rfl)
          (fun cls hne => by rcases cq with _ | _ <;> (fin_cases cls <;> simp [clsL] at hne <;> rfl)) (fun cls => by
            have h0 := hQB cls; rcases cq with _ | _ <;> (dsimp only [ki1SimSrc] at h0; rw [map_eq_bind_pure_comp, bind_assoc] at h0; dsimp only [Function.comp_apply, pure_bind] at h0 ⊢; exact h0))
        let prep2 : RAMProgram (linkRegs rChain r_A) := [.copy regTmp1 regAPtr, .copy regTmp2 regAOut]
        let c_d2 := straightCfgRun prep2 c_r1
        have dPrep2 := straightCfgRun_dnq (w := w) (maxTime := maxTime) prep2 c_r1 hPChalPrep hpcR1 (by simp [prep2]; omega) ⟨trivial, trivial, trivial⟩
        have hFrD2 : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c_d2.data.regs rg = c_r1.data.regs rg := fun rg h1 h2 =>
          straightCfgRun_reg_frame prep2 c_r1 rg (by simp [prep2, writtenRegs, instrWrittenRegs, h1, h2])
        have hT1D2 : c_d2.data.regs regTmp1 = c_q.data.regs regAPtr := by
          simp [c_d2, prep2, straightCfgRun, straightCfgStep, RAMData.set,
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regTmp1 (r_A := r_A) ≠ regTmp2), hAP_r1]
        have hT2D2 : c_d2.data.regs regTmp2 = c_q.data.regs regAOut := by
          simp [c_d2, prep2, straightCfgRun, straightCfgStep, RAMData.set,
            Function.update_of_ne (reg_ne_of_val (by ki1_reg_val) : regAOut (r_A := r_A) ≠ regTmp1), hAO_r1]
        have hALD2 : c_d2.data.regs regALen = c_q.data.regs regALen :=
          (hFrD2 regALen (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans hAL_r1
        have hD2_m : c_d2.data.mem = c_r1.data.mem := straightCfgRun_mem prep2 c_r1 (by simp [prep2, instrNoStore])
        have hD2_t : c_d2.time = c_r1.time + 2 := straightCfgRun_time prep2 c_r1 (by simp [prep2, instrStraightTag])
        have hD2_tc : c_d2.touched = c_r1.touched := straightCfgRun_touched prep2 c_r1 (by simp [prep2, instrNoMemOp])
        have hDecD2 : BitCodec.decode (α := (MPrimGA ℓ Pt + sigAndDdhSpec).Domain)
            (unpackWords w c_d2.data.mem (c_d2.data.regs regTmp1) (c_d2.data.regs regALen)) = some (.inr cq, rem) := by
          rw [hD2_m, hT1D2, hALD2, hMemR1]; obtain ⟨rest, hBs, hRest⟩ := decode_sum_prefix hDecQ; rw [hBs]
          change (BitCodec.decode (α := sigAndDdhSpec.Domain) rest).map _ = _; rw [hRest]; rfl
        have hTagD2 : leafBitTag .fourSum2 clsL (c_d2.data.mem (c_d2.data.regs regTmp1)) := by
          rw [hD2_m, hT1D2, hMemR1]; rcases cq with _ | _ <;> exact ⟨hW0Bits.2.1, hW0Bits.2.2⟩
        have hDisp := queryDispatch_exec_short (spec := MPrimGA ℓ Pt + sigAndDdhSpec)
          (ansBudget := ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) (maxTime := maxTime)
          (mode := .fourSum2) (clsL := clsL) (q := .inr cq) (rem := rem) hw2 (by decide) clsL.isLt hPD2 c_d2
          (by rw [straightCfgRun_pc prep2 c_r1 (by simp [prep2, instrStraightTag]), hpcR1, hLDef]; rfl)
          ((hFrD2 regZero (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans hGR1.hZero)
          ((hFrD2 regOne (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans hGR1.hOne)
          (by rw [hFrD2 (capReg clsL) (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hCap_r1 clsL]; exact hQB_c.1)
          (by rw [hFrD2 (capReg clsL) (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))]; exact hGR1.hCapsFit clsL)
          (by rw [hALD2, hALQ]; exact hFits0.1 len) (by rw [hT1D2, hALD2]; unfold Fits; omega)
          (by rw [hD2_m]; exact hGR1.hMemFits _) hTagD2 hDecD2
          (fun ans => by
            have haSrc : ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) (.inr cq) ans.1 :=
              (shortAnsAt_sum_inr_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget cq ans.1).2
                ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget cq ans.1).1 ans.2)
            obtain ⟨hAT, hAFit, hAMem⟩ := hAns ⟨ans.1, haSrc⟩; dsimp only at hAT hAFit hAMem ⊢
            set outBits := BitCodec.encode (⟨.inr cq, ans.1⟩ : Σ q', (primSpec + sigAndDdhSpec).Range q')
            have hWOutPos : 1 ≤ (packBits w outBits).length := by rw [packBits_length hw0]; exact wordsFor_pos_of_pos hw0 (by change 1 ≤ (true :: _).length; simp)
            have hOutRIn : c₀.data.regs outR < bankSz w := hAMem (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_refl _, by omega⟩)
            have hLast := hAMem (c₀.data.regs outR + (packBits w outBits).length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            have hBitsEq : BitCodec.encode (⟨.inr cq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + sigAndDdhSpec).Range q') = outBits := rfl
            exact ⟨hAFit, by rw [hT2D2, hAOutQ, hBitsEq]; simp only [hOutRIn, ↓reduceIte]; unfold Fits; omega, by rw [hALD2, hALQ, hBitsEq]; omega⟩)
          (by rw [hALD2, hALQ]; omega)
        obtain ⟨nextC, hSimD, hNextD⟩ := hDisp
        rw [dPrep2.ramExec_eq (spec := MPrimGA ℓ Pt + sigAndDdhSpec), hSimD]
        have hSimSrcEq : ki1SimSrc ℓ Pt (.inr cq) =
            (fun a : { a : sigAndDdhSpec.Range cq // ShortAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
                (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) (.inr cq) a } =>
              ⟨a.1, (shortAnsAt_sum_inr_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget cq a.1).2
                ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget cq a.1).1 a.2)⟩) <$>
            (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
              (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (.inr (.inr cq))) : OracleComp _ _) := by rcases cq with _ | _ <;> rfl
        rw [hSimSrcEq, map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
        refine CoupPure.bind (CoupPure.refl _) fun ans ans' hAnsEq => ?_; subst hAnsEq
        obtain ⟨hpcN, hOLN, hCapN, hFrN, hMemN, hqN, hTcN, htN⟩ := hNextD ans
        have haSrc : ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) (.inr cq) ans.1 :=
          (shortAnsAt_sum_inr_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget cq ans.1).2
            ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget cq ans.1).1 ans.2)
        obtain ⟨hAT, _, hAMem⟩ := hAns ⟨ans.1, haSrc⟩; dsimp only at hAT hAMem
        have hBitsEq : BitCodec.encode (⟨.inr cq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + sigAndDdhSpec).Range q') =
            BitCodec.encode (⟨.inr cq, ans.1⟩ : Σ q', (primSpec + sigAndDdhSpec).Range q') := rfl
        set outBits := BitCodec.encode (⟨.inr cq, ans.1⟩ : Σ q', (primSpec + sigAndDdhSpec).Range q')
        have hWOutPos : 1 ≤ (packBits w outBits).length := by rw [packBits_length hw0]; exact wordsFor_pos_of_pos hw0 (by change 1 ≤ (true :: _).length; simp)
        have hOutRIn : c₀.data.regs outR < bankSz w := hAMem (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_refl _, by omega⟩)
        have hLast := hAMem (c₀.data.regs outR + (packBits w outBits).length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        have hT2Eq : c_d2.data.regs regTmp2 = c₀.data.regs outR + stageBank w j := by rw [hT2D2, hAOutQ]; simp only [hOutRIn, ↓reduceIte]
        let c_j : RAMCfg (linkRegs rChain r_A) := ⟨L.phaseRetPC, (nextC ans).data, (nextC ans).time + 1, (nextC ans).queries, (nextC ans).touched⟩
        have dJ : DetNonQuery w p maxTime (nextC ans) c_j :=
          dnq_jump (nextC ans) (by rw [show (nextC ans).pc = L.afterD2 by rw [hpcN, hLDef]]; simpa using hPJmpRet 0 (by simp))
            (by rw [hALD2, hALQ, hBitsEq] at htN; omega)
        have hZN : (nextC ans).data.regs regZero = 0 :=
          (hFrN regZero (reg_not_mem_of_val (by ki1_reg_val))).trans ((hFrD2 regZero (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans hGR1.hZero)
        have hON : (nextC ans).data.regs regOne = 1 :=
          (hFrN regOne (reg_not_mem_of_val (by ki1_reg_val))).trans ((hFrD2 regOne (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans hGR1.hOne)
        have hWN : (nextC ans).data.regs regW = w :=
          (hFrN regW (reg_not_mem_of_val (by ki1_reg_val))).trans ((hFrD2 regW (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans hGR1.hW)
        have hPhN : (nextC ans).data.regs regKiSavePh = phIdx.val :=
          (hFrN regKiSavePh (reg_not_mem_of_val (by ki1_reg_val))).trans
            ((hFrD2 regKiSavePh (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans
              ((hFrR1_nonKi regKiSavePh (reg_not_mem_of_val (by ki1_reg_val))).trans ((hFrQ regKiSavePh (reg_not_mem_of_val (by ki1_reg_val))).trans hPhPre)))
        obtain ⟨c_d, hsD, hpcD, hDataD, hqD, hTcD, htD⟩ :=
          hPhaseRetExec c_j rfl hZN hON hPhN (by rw [hALD2, hALQ, hBitsEq] at htN; dsimp [c_j]; omega)
        rw [dJ.ramExec_eq (spec := MPrimGA ℓ Pt + sigAndDdhSpec), hsD]
        exact hResume ⟨ans.1, haSrc⟩ c_d hpcD (by rw [hDataD]; exact hZN) (by rw [hDataD]; dsimp [c_j]; rwa [hBitsEq] at hOLN)
          (by rw [hDataD]; dsimp [c_j]; rw [hFrN regRetIdx (reg_not_mem_of_val (by ki1_reg_val)),
                hFrD2 regRetIdx (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hRet_r1]; exact hRetQ)
          (fun i => by rw [hDataD]; dsimp [c_j]; rw [hFrN _ (reg_not_mem_of_val (by ki1_reg_val)),
                hFrD2 _ (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)),
                hFrR1_nonKi _ (reg_not_mem_of_val (by ki1_reg_val))]; exact hRegsQ i)
          (fun u hu => by
            rw [hDataD]; dsimp [c_j]; rw [hMemN, hBitsEq, hT2Eq]
            by_cases hIn : c₀.data.regs outR ≤ u ∧ u < c₀.data.regs outR + (packBits w outBits).length
            · have hjLt : u - c₀.data.regs outR < (packBits w outBits).length := by omega
              have hL := writeWords_in c_d2.data.mem (c₀.data.regs outR + stageBank w j) (packBits w outBits) (u - c₀.data.regs outR) hjLt
              have hR := writeWords_in c₀.data.mem (c₀.data.regs outR) (packBits w outBits) (u - c₀.data.regs outR) hjLt
              rw [show c₀.data.regs outR + stageBank w j + (u - c₀.data.regs outR) = stageBank w j + u by omega] at hL
              rw [show c₀.data.regs outR + (u - c₀.data.regs outR) = u by omega] at hR; exact hL.trans hR.symm
            · rw [writeWords_out _ _ _ (stageBank w j + u) (by omega), writeWords_out _ _ _ u (by dsimp only [outBits] at hIn ⊢; omega), hD2_m, hMemR1, hMemQ u hu])
          (by rw [hALD2, hALQ, hBitsEq] at htN; dsimp [c_j] at htD ⊢; omega)
          (fun c_L' htL' hqL' hTcL' hMemL' hFrL' => by
            have hRegPass : ∀ rg : Fin (linkRegs rChain r_A), rg ≠ fR (embStage j hr₀ outLen) →
                rg ∉ ([regOutLen, regTmp1, regTmp2, regTmp3, capReg clsL, regAPtr, regALen, regAOut, regRetIdx, regCur,
                  regKiSigRem, regKiDdhRem] : List _) → c_L'.data.regs rg = c_pre.data.regs rg := fun rg hEmb hL => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hL
              exact (hFrL' rg hL.2.1 hEmb).trans (by
                rw [hDataD]; dsimp [c_j]
                rw [hFrN rg (by simp [hL]), hFrD2 rg hL.2.1 hL.2.2.1,
                  hFrR1 rg (by rcases cq with _ | _ <;> simp [hL]), hFrQ rg (by simp [hL])])
            have hCapL' : ∀ cls : Fin 4, c_L'.data.regs (capReg cls) = Function.update caps clsL (caps clsL - 1) cls := fun cls => by
              rw [hFrL' (capReg cls) (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hDataD]; dsimp [c_j]
              by_cases hEq : cls = clsL
              · subst hEq; rw [hCapN, hFrD2 (capReg clsL) (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hCap_r1 clsL, Function.update_self]
              · have hNeVal : cls.val ≠ clsL.val := Fin.val_ne_of_ne hEq
                rw [hFrN (capReg cls) (reg_not_mem_of_val (by ki1_reg_val)),
                  hFrD2 (capReg cls) (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)),
                  hCap_r1 cls, Function.update_of_ne hEq]
            have hGL' : GlobalStateInv w c_L' :=
              ⟨(hFrL' regZero (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans (by rw [hDataD]; exact hZN),
               (hFrL' regOne (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans (by rw [hDataD]; exact hON),
               (hFrL' regW (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val))).trans (by rw [hDataD]; exact hWN),
               fun a => by rw [hMemL', hDataD]; dsimp [c_j]; rw [hMemN, hBitsEq, hD2_m]; exact writeWords_packBits_lt hGR1.hMemFits _ _ a,
               fun a ha => by
                 rw [hTcL', hTcD] at ha; dsimp [c_j] at ha; have ha' := hTcN ha
                 simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'
                 rcases ha' with ((rfl | haD2) | ⟨_, hLt1⟩) | ⟨_, hLt2⟩
                 · rw [hT1D2]; exact hAPBound
                 · rw [hD2_tc] at haD2; exact hGR1.hTouched a haD2
                 · rw [hT1D2, hALD2] at hLt1; omega
                 · rw [hT2Eq, hBitsEq] at hLt2; omega,
               fun cls => by
                 rw [hCapL' cls]; have hF := hGPre.hCapsFit cls; rw [hCpPre cls] at hF
                 by_cases hEq : cls = clsL; subst hEq; simp only [Function.update_self]; unfold Fits at hF ⊢; omega
                 rw [Function.update_of_ne hEq]; exact hF⟩
            have h0NeCls : (0 : Fin 4) ≠ clsL := by rcases cq with _ | _ <;> (dsimp [clsL]; decide)
            refine ⟨hGL',
              (hRegPass regBank (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hBkPre,
              (hRegPass regKi3 (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hK3Pre,
              (hRegPass regKiWSub1 (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hW1Pre,
              (hRegPass regKiMask (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hMPre,
              (hRegPass regKiSavePh (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hPhPre,
              by rw [(hRegPass regKiPrimRem (reg_ne_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))).trans hPPre,
                   hClsEq, Function.update_of_ne h0NeCls],
              by rw [hFrL' regKiSigRem (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hDataD]; dsimp [c_j]
                 rw [hFrN regKiSigRem (reg_not_mem_of_val (by ki1_reg_val)), hFrD2 regKiSigRem (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hClsEq]
                 rcases cq with _ | _
                 · dsimp [clsL]; rw [hDecRemR1, hSRQ, Function.update_self]
                 · dsimp [clsL]; rw [hFrR1 regKiSigRem (reg_not_mem_of_val (by ki1_reg_val)), hSRQ, Function.update_of_ne (by decide)],
              by rw [hFrL' regKiDdhRem (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hDataD]; dsimp [c_j]
                 rw [hFrN regKiDdhRem (reg_not_mem_of_val (by ki1_reg_val)), hFrD2 regKiDdhRem (reg_ne_of_val (by ki1_reg_val)) (reg_ne_of_val (by ki1_reg_val)), hClsEq]
                 rcases cq with _ | _
                 · dsimp [clsL]; rw [hFrR1 regKiDdhRem (reg_not_mem_of_val (by ki1_reg_val)), hDRQ, Function.update_of_ne (by decide)]
                 · dsimp [clsL]; rw [hDecRemR1, hDRQ, Function.update_self],
              by rw [hClsEq, Function.update_of_ne h0NeCls]; exact hLe0,
              by rw [hClsEq]; rcases cq with _ | _ <;> (dsimp [clsL]; first | (rw [Function.update_self]; omega) | (rw [Function.update_of_ne (by decide)]; exact hLe2)),
              by rw [hClsEq]; rcases cq with _ | _ <;> (dsimp [clsL]; first | (rw [Function.update_self]; omega) | (rw [Function.update_of_ne (by decide)]; exact hLe3)),
              fun cls => by rw [hClsEq]; exact hCapL' cls,
              fun rg hrg => by
                have hNotL := hrg.2.2.2.2.2.2.2; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotL
                exact (hRegPass rg (hrg.2.2.2.2.2.2.1 outLen) (by simp [hNotL, hrg.2.2.2.2.2.1 clsL, hrg.2.2.2.1, hrg.2.2.2.2.1])).trans (hPrPre rg hrg),
              fun a hOutB hOutH => by
                rw [hMemL', hDataD]; dsimp [c_j]; rw [hMemN, hBitsEq, hT2Eq, writeWords_out _ _ _ a (by omega), hD2_m, hMemR1, hMemQ_pre]
                exact hMmPre a hOutB hOutH,
              by rw [hALD2, hALQ, hBitsEq] at htN; dsimp only [outBits] at htN hAT; dsimp [c_j] at htD ⊢; omega⟩) (by rw [hClsEq]; exact hQB_c.2 ans))
    -- `hExit`
    (fun qRem rCaps caps out₀ c₀_end c_pre c_ex hFitsEnd hTEnd hQEnd hPostEnd hPreEx
        hpcEx hZEx hALEx hAPGe hAPEnd hUnpEx hRegsEx hMemEx htEx hqEx hTcEx hMemEqEx hFrEx => by
      obtain ⟨tPre, ⟨hGPre, hBkPre, hK3Pre, hW1Pre, hMPre, hPhPre, hPPre, hSPre, hDPre,
        hLe0, hLe2, hLe3, hCpPre, hPrPre, hMmPre, hTmPre⟩, hTPreLe⟩ := hPreEx
      have hGEx : GlobalStateInv w c_ex :=
        mkGInv_frame_caps hGPre hFrEx (reg_not_mem_of_val (by ki1_reg_val)) (reg_not_mem_of_val (by ki1_reg_val))
          (reg_not_mem_of_val (by ki1_reg_val)) (fun cls => reg_not_mem_of_val (by ki1_reg_val))
          (fun a => by rw [hMemEqEx]; exact hGPre.hMemFits a) (fun a ha => by rw [hTcEx] at ha; exact hGPre.hTouched a ha)
      exact hExit out₀ c₀_end rCaps caps c_ex hPostEnd hTEnd (by omega)
        (hPostMem out₀ ⟨c₀_end.data, c₀_end.touched⟩ hPostEnd) hFitsEnd hGEx hpcEx
        ((hFrEx regBank (reg_not_mem_of_val (by ki1_reg_val))).trans hBkPre)
        ((hFrEx regKi3 (reg_not_mem_of_val (by ki1_reg_val))).trans hK3Pre)
        ((hFrEx regKiWSub1 (reg_not_mem_of_val (by ki1_reg_val))).trans hW1Pre)
        ((hFrEx regKiMask (reg_not_mem_of_val (by ki1_reg_val))).trans hMPre)
        ((hFrEx regKiPrimRem (reg_not_mem_of_val (by ki1_reg_val))).trans hPPre)
        ((hFrEx regKiSigRem (reg_not_mem_of_val (by ki1_reg_val))).trans hSPre)
        ((hFrEx regKiDdhRem (reg_not_mem_of_val (by ki1_reg_val))).trans hDPre)
        ⟨hLe0, hLe2, hLe3⟩ (fun cls => (hFrEx (capReg cls) (reg_not_mem_of_val (by ki1_reg_val))).trans (hCpPre cls))
        hALEx hAPGe (by rw [← hALEx]; exact hAPEnd) (by rw [← hALEx]; exact hUnpEx) hRegsEx hMemEx
        (fun rg hBk hPh hPR hSR hDR hCp hEmb hList =>
          (hFrEx rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hList ⊢; exact ⟨hList.1, hList.2.1⟩)).trans
            (hPrPre rg ⟨hBk, hPh, hPR, hSR, hDR, hCp, hEmb, hList⟩))
        (fun a hOutB hOutH => (congrFun hMemEqEx a).trans (hMmPre a hOutB hOutH)) (by omega))
    (fuel := T₀) (c₀ := c₀Init) (c_L := c_start) (rCaps := rCaps₀) (caps := caps₀)
    (ramDataFits_ramLoad hFitsSnap hLoad₀) hH0 (by dsimp [c₀Init]; rw [hpcStart, callOff2_zero, Nat.add_zero])
    hGStart.hZero hRegsStart hMemStart
    ⟨hGStart, hBankStart, hKi3Start, hKiW1Start, hKiMStart, hPhStart, hPRStart, hSRStart, hDRStart,
      le_refl _, le_refl _, le_refl _, hCapsStart, fun _ _ => rfl, fun _ _ _ => rfl, hTimeStart⟩
  convert hExecEq using 2; funext o r; cases o <;> rfl

end PhaseEngine

/-! ## §3. Full Execution Coupling (`kiClose1_exec`) -/

section FullExec

/-- Per-step uniform 4× potential budget for 1-stage `kiClose1Prog`. -/
@[expose] def ki1PerUnif4 (w n df tStep qk0 qk1 : ℕ) : ℕ :=
  4 * (n + 21 * w + 60) + 39 * tStep + (270 + 8 * df) * max qk0 qk1

/-- Per-kind 4× potential budget for 1-stage `kiClose1Prog`. -/
@[expose] def ki1PerK4 (w n df : ℕ) (R : OracleRAMTransducer) (qKind : Fin 2 → ℕ) (k : Fin 2) : ℕ :=
  4 * (n + 21 * w + 60) + 39 * (R.tStepK.getD k.val 0 + ramKindIO w n) + (270 + 8 * df) * qKind k

/-- Parametric 4× total time requirement for `kiClose1Prog` (`≤ 4 * T_H`). -/
@[expose] def ki1TimeReq4 (w n df qFuel : ℕ) (counts : Fin 2 → ℕ) (R : OracleRAMTransducer)
    (qInit qFin : ℕ) (qKind : Fin 2 → ℕ) (subTimeBudget : ℕ) : ℕ :=
  4 * (11 * wordsFor w ramWireMin + 40) + 39 * R.tInit + (270 + 8 * df) * qInit +
    4 * subTimeBudget +
    min (qFuel * ki1PerUnif4 w n df R.tStep (qKind 0) (qKind 1))
      (counts 0 * ki1PerK4 w n df R qKind 0 + counts 1 * ki1PerK4 w n df R qKind 1) +
    39 * R.tFin + (270 + 8 * df) * qFin + 264

set_option maxHeartbeats 800000 in
/-- **Complete execution coupling for `kiClose1Prog` (`kiClose1_exec`):**
for ANY input `x : In` with `(BitCodec.encode x).length ≤ ramWireMin` and ANY `KiInnerSub`
(depth `j.val < 7`) with `sub.aInLen = 0`, `kiClose1Prog` halts cleanly on EVERY
`supportAnsAt` branch within `T_H` steps and `< 15 * bankSz w` addresses, emits a valid
`Out`-decodable bitstring, and agrees with `mprimEval1Abort` whenever `mprimEval1Abort` returns
`some out`! -/
theorem kiClose1_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {S : Setup} {In Out : Type} [BitCodec In] [BitCodec Out]
    {r_A w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    {n qFuel cExec qInit qFin qPrimR qSigR qDdhR Sp₀ T_H outLen : ℕ}
    {counts qKind : Fin 2 → ℕ} (dOut : Out)
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) In Unit Bool Out)
    (hGame : ws.game = keyIndGame S)
    (hCIn : ∀ x : In, ws.cIn.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b])
    (hCOut : ∀ bs, ws.cOut.decode bs = BitCodec.decode (α := Out) bs)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (hLenK : R.tStepK.length = 2)
    (sub : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hAInLen : sub.aInLen = 0)
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (sub.comp ()))
      (fun q => q matches .inr (.inl _)) cExec)
    (hChain : RAMHandleChainHaltsByKind ws R w RAMMacros.none 2 qFuel counts qInit qKind qFin
      n ramWireMin Sp₀ (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
    (hOutPos : 1 ≤ outLen) (hOutLe : outLen ≤ 2)
    (hAbortDec : ∃ y rem, BitCodec.decode (α := Out) (List.replicate outLen false) = some (y, rem))
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotN : wordsFor w n ≤ slotWords)
    (hSp0 : Sp₀ ≤ bankSz w)
    (hFitN : Fits w n) (hFitQF : Fits w qFuel)
    (hFitC0 : Fits w (counts 0)) (hFitC1 : Fits w (counts 1))
    (hFitP : Fits w qPrimR) (hFitS : Fits w qSigR) (hFitD : Fits w qDdhR)
    (hFitCap0 : Fits w (qPrimR + cExec)) (hFitCap1 : Fits w cExec)
    (hSubCallFit : Fits w sub.numCallers)
    (hTInitBank : R.tInit ≤ bankSz w)
    (hTStepBank : ∀ k : Fin 2, 0 < counts k → min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTFinBank : R.tFin ≤ bankSz w)
    (hWTInit : w * R.tInit + 1 < 2 ^ w)
    (hWTStep : ∀ k : Fin 2, 0 < counts k → w * min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTFin : w * R.tFin + 1 < 2 ^ w)
    (hSitesI : (advQuerySitesAux 0 R.initP).length < 2 ^ w)
    (hSitesH : (advQuerySitesAux 0 R.handleP).length < 2 ^ w)
    (hSitesF : (advQuerySitesAux 0 R.finishP).length < 2 ^ w)
    (hnGe1 : 1 ≤ n)
    {df : ℕ}
    (hDfI : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ df)
    (hDfH : advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ df)
    (hDfF : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ df)
    (hTime : ki1TimeReq4 w n df qFuel counts R qInit qFin qKind sub.timeBudget ≤ 4 * T_H)
    (x : In) (hXLen : (BitCodec.encode x).length ≤ ramWireMin)
    {c₀ : RAMCfg (linkRegs rChain r_A)}
    (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) = some c₀) :
    let p := kiClose1Prog w slotWords j R hr₀ sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode sub.mkRetTargets n qFuel (counts 0) (counts 1) qPrimR qSigR qDdhR cExec outLen
    CoupPure
      (fun o_L o_sem =>
        ∃ (outBits : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (y' : Out) (rem : List Bool),
          o_L = some (outBits, c_end) ∧
          c_end.time ≤ T_H ∧
          (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
          BitCodec.decode (α := Out) outBits = some (y', rem) ∧
          (∀ out, o_sem = some out → y' = out))
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec)
          (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
        (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p T_H c₀))
      (mprimEval1Abort ℓ Pt dOut R w n qFuel counts ![qPrimR, 0, qSigR, qDdhR] (sub.comp ()) x) := by
  intro p
  let L : KiClose1Layout r_A w j R hr₀ sub.codeLen sub.numCallers := {}
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hw2 : 2 ≤ w := by omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  obtain ⟨hBank4Le, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  let Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → Option Out → Prop :=
    fun o_L o_sem => ∃ outBits c_end y' rem, o_L = some (outBits, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧ BitCodec.decode (α := Out) outBits = some (y', rem) ∧
      (∀ out, o_sem = some out → y' = out)
  have hSegs := kiClose1Prog_segments (r_A := r_A) (w := w) (slotWords := slotWords) j R hr₀
    sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode sub.mkRetTargets
    sub.hRetLen sub.hCodeLen n qFuel (counts 0) (counts 1) qPrimR qSigR qDdhR cExec outLen
  dsimp only at hSegs
  obtain ⟨hPBoot, hPSeg0, hPD0, hPHub, hPRouter, hPShl, hPPrep1, hPD1, hPShr, hPRetPh,
    hPChalPrep, hPD2, hPJmpRet, hPAbort, hPKiBoot, hPSub, hPInitU, hPInitEx, hPHFuel, hPHKind,
    hPHLoadGQ, hPHSet, hPHandU, hPHEx, hPDE1, hPDE2, hPDDef, hPLFin1, hPLFin2, hPFinU, hPFinEx⟩ := hSegs
  have hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_ab → c_ab.pc = L.abortPC → c_ab.time + 5 ≤ T_H →
      CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
          (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p T_H c_ab)) (pure none) := fun caps c_ab hGAb hpcAb hTAb => by
    obtain ⟨c_end, hExAb, htEnd, _, hTcEnd, _, _⟩ := kiAbortCode_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) G_geom hOutPos hOutLe hPAbort c_ab hpcAb hGAb hTAb
    rw [hExAb, simulateQ_pure]; obtain ⟨y', rem, hDecAb⟩ := hAbortDec
    exact CoupPureQB4.pure ⟨List.replicate outLen false, c_end, y', rem, rfl, by omega, hTcEnd, hDecAb, fun _ h => by cases h⟩
  have hHubCtx := kiClose_hubCtx_mk (T := T_H) (by decide) G_geom (sub.hRetLen L.subBasePC) hSubCallFit hPD0 hPHub
  let finRes4 := 39 * R.tFin + (270 + 8 * df) * qFin + 160
  let remPot4 : ℕ → (Fin 2 → ℕ) → ℕ := fun fuel kRem =>
    min (fuel * ki1PerUnif4 w n df R.tStep (qKind 0) (qKind 1))
      (kRem 0 * ki1PerK4 w n df R qKind 0 + kRem 1 * ki1PerK4 w n df R qKind 1)
  let parentReserve : Ki1State R.r → ℕ := fun st => (remPot4 st.1 st.2.1 + finRes4 + 3) / 4
  let Ki1ParentInv : Ki1State R.r → RAMCfg (linkRegs rChain r_A) → Prop := fun st c =>
    c.data.regs regKi3 = 3 ∧ c.data.regs regKiWSub1 = w - 1 ∧ c.data.regs regKiMask = 2 ^ (w - 1) - 1 ∧
    c.data.regs regKiFuel = st.1 ∧ c.data.regs regKiRem0 = st.2.1 0 ∧ c.data.regs regKiRem1 = st.2.1 1 ∧
    c.data.regs regKiPrimRem = st.2.2.1 0 ∧ c.data.regs regKiSigRem = st.2.2.1 2 ∧ c.data.regs regKiDdhRem = st.2.2.1 3 ∧
    st.1 ≤ qFuel ∧ st.2.1 0 ≤ counts 0 ∧ st.2.1 1 ≤ counts 1 ∧
    st.2.2.1 0 ≤ qPrimR ∧ st.2.2.1 2 ≤ qSigR ∧ st.2.2.1 3 ≤ qDdhR ∧
    (∀ i : Fin R.r, c.data.regs (fR (embStage j hr₀ i)) = st.2.2.2.data.regs i) ∧
    (∀ u < bankSz w, c.data.mem (stageBank w j + u) = st.2.2.2.data.mem u) ∧
    (∀ a ∈ st.2.2.2.touched, a < bankSz w) ∧ RAMDataFits w st.2.2.2.data ∧
    RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp₀ (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) st.1 st.2.1 st.2.2.2
  have hParentPres : ∀ {st : Ki1State R.r} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Ki1ParentInv st c₁ → (∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) → Ki1ParentInv st c₂ := by
    intro st c₁ c₂ ⟨hK3, hW1, hM, hFl, hR0, hR1, hPR, hSR, hDR, hFlL, hR0L, hR1L, hPRL, hSRL, hDRL, hRegs, hMem, hTc, hFits, hLoop⟩ hRg hMm
    have hKi : ∀ (k : ℕ) (hk1 : 100 ≤ k) (hk2 : k < 112),
        c₂.data.regs (fR (r_A := r_A) ⟨k, by unfold rChain; omega⟩) = c₁.data.regs (fR (r_A := r_A) ⟨k, by unfold rChain; omega⟩) :=
      fun k hk1 hk2 => hRg _ (kiReg_kiSavedAbove (by omega) hk1 hk2)
    exact ⟨(hKi 109 (by decide) (by decide)).trans hK3, (hKi 111 (by decide) (by decide)).trans hW1,
      (hKi 110 (by decide) (by decide)).trans hM, (hKi 100 (by decide) (by decide)).trans hFl,
      (hKi 101 (by decide) (by decide)).trans hR0, (hKi 102 (by decide) (by decide)).trans hR1,
      (hKi 103 (by decide) (by decide)).trans hPR, (hKi 104 (by decide) (by decide)).trans hSR,
      (hKi 105 (by decide) (by decide)).trans hDR, hFlL, hR0L, hR1L, hPRL, hSRL, hDRL,
      fun i => (hRg _ ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨embStage j hr₀ i, Or.inr (by unfold embStage; dsimp; omega), rfl⟩))),
        reg_ne_of_val (by ki1_reg_val)⟩).trans (hRegs i),
      fun u hu => (hMm (stageBank w j + u) (Or.inl ⟨by unfold stageBank; omega, by have := (ki_stageBank_bounds (w := w) j).2; omega⟩)).trans (hMem u hu), hTc, hFits, hLoop⟩
  have hRunLoadFin : ∀ (b : Bool) (st : Ki1State R.r) (caps : Fin 4 → ℕ) (c_lf : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_lf → Ki1ParentInv st c_lf → (∀ cls : Fin 4, c_lf.data.regs (capReg cls) = caps cls) →
      c_lf.pc = L.loadFinPC → c_lf.data.regs (sBit j) = (if b then 1 else 0) →
      4 * c_lf.time + 39 * R.tFin + (270 + 8 * df) * qFin + 124 ≤ 4 * T_H →
      CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
          (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p T_H c_lf)) (ki1AbortFinish ℓ Pt dOut R w b st) := by
    intro b st caps c_lf hGLF ⟨hK3, hW1, hM, _, _, _, hPR, hSR, hDR, _, _, _, hPRL, hSRL, hDRL, hRegs, hMem, hTc, hFits, hLoop⟩
      hCapLF hpcLF hBitLF hTimeLF
    have hFinHalts : RAMPhaseHaltsAt (primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin qFin
        Sp₀ (ansBudgetSum primAnsBudget sigAndDdhAnsBudget)
        (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧ (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
        st.2.2.2 [b] := by
      have hB : (ws.cAOut.encode b).length ≤ n := by rw [hCAOut b]; simp [hnGe1]
      have h0 := match st.1, hLoop with | 0, h => h b hB | _ + 1, h => h.1 b hB
      rwa [hCAOut b] at h0
    obtain ⟨c3, hs3, hG3, hpc3, hBk3, hPh3, hMem1, ht3, hFr3⟩ :=
      kiClose_loadBoolAndSetPh2_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (maxTime := T_H)
        j G_geom hPLFin1 hPLFin2 (by dsimp [L]) st.2.2.2 b c_lf hpcLF hGLF hBitLF hMem (by omega)
    rw [hs3]; unfold ki1AbortFinish
    have hRes := ki1Phase_exec (ℓ := ℓ) (Pt := Pt) (outLen := outLen) (maxTime := T_H) j hj7 G_geom R hr₀ sub.codeLen sub.numCallers
      2 R.finishP L.finPC L.finExitPC R.tFin qFin Sp₀ df 100
      (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧ (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
      Rel_final (pure none) (fun outBits _ _ => pure (some (decodeOrDefault dOut outBits))) (fun _ => pure none) L rfl
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨rfl, rfl, rfl⟩⟩
      hDfF hSitesF hTFinBank hWTFin hSp0 (by omega) hOutPos hOutLe
      hPFinU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh hPChalPrep hPD2 hPJmpRet hPAbort hAbortCoup
      st.2.2.2 [b] st.2.2.1 caps c3 hFits hTc (by simp only [List.length_singleton]; exact ki_fits_of_lt_64 hw64 (by decide))
      (by rw [packBits_length hw0, List.length_singleton]; have : wordsFor w 1 = 1 := by unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel_left]; exact Nat.div_self hw0
          have := G_geom.bank_ge_four; omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0) hFinHalts hG3 hpc3 hBk3
      ((hFr3 regKi3 (reg_not_mem_of_val (by ki1_reg_val))).trans hK3)
      ((hFr3 regKiWSub1 (reg_not_mem_of_val (by ki1_reg_val))).trans hW1)
      ((hFr3 regKiMask (reg_not_mem_of_val (by ki1_reg_val))).trans hM) hPh3
      ((hFr3 regKiPrimRem (reg_not_mem_of_val (by ki1_reg_val))).trans hPR)
      ((hFr3 regKiSigRem (reg_not_mem_of_val (by ki1_reg_val))).trans hSR)
      ((hFr3 regKiDdhRem (reg_not_mem_of_val (by ki1_reg_val))).trans hDR)
      (by unfold Fits at hFitP ⊢; omega) (by unfold Fits at hFitS ⊢; omega) (by unfold Fits at hFitD ⊢; omega)
      (fun cls => (hFr3 (capReg cls) (reg_not_mem_of_val (by ki1_reg_val))).trans (hCapLF cls))
      (fun i => (hFr3 _ (reg_not_mem_of_val (by ki1_reg_val))).trans (hRegs i)) hMem1 (by omega)
      (fun outBits _ _ _ c_ex hPostEx _ _ _ _ hGEx hpcEx _ _ _ _ _ _ _ _ _
          hALEx _ hAPEnd hUnpEx _ _ _ _ hTimeEx => by
        obtain ⟨cEnd, hsH, _, htEnd, hTcEnd⟩ := kiClose_haltRegAPtr_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec)
          (maxTime := T_H) j G_geom (by rw [hpcEx]; simpa using hPFinEx 0 (by simp)) hGEx hALEx hAPEnd hUnpEx (by omega)
        rw [hsH, simulateQ_pure]; obtain ⟨y', rem, hDecOut⟩ := hPostEx.2; rw [hCOut] at hDecOut
        exact CoupPureQB4.pure ⟨outBits, cEnd, y', rem, rfl, htEnd, hTcEnd, hDecOut,
          fun out hEq => by injection hEq with hEq'; rw [← hEq']; unfold decodeOrDefault; rw [hDecOut]⟩)
    convert hRes using 2; funext res _; cases res <;> rfl
  obtain ⟨c_init, hsBoot, hGInit, hpcInit, _, htInit, hK3I, hW1I, hMI, hFlI, hR0I, hR1I,
    hPRI, hSRI, hDRI, hBkI, hPhI, hCapI, hFA0, hFR0, hMemI, hMemOutI⟩ :=
    ki1Boot_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (maxTime := T_H) j G_geom
      hPBoot hPSeg0 hPKiBoot hFitQF hFitC0 hFitC1 hFitP hFitS hFitD hFitCap0 hFitCap1
      hInBank hXLen hLoad (by unfold ki1TimeReq4 at hTime; omega)
  have hInitHalt : RAMPhaseHaltsAt (primSpec + sigAndDdhSpec) w RAMMacros.none R.initP R.tInit qInit
      Sp₀ (ansBudgetSum primAnsBudget sigAndDdhAnsBudget)
      (fun outBits snap₀ => (∀ a ∈ snap₀.touched, a < Sp₀) ∧ (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
        RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp₀ (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) qFuel counts snap₀)
      (RAMSnapshot.empty R.r) (BitCodec.encode x) := by have h0 := hChain x (by rw [hCIn x]; exact hXLen); rwa [hCIn x] at h0
  have hCoupQB4 : CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final ![qPrimR + cExec, cExec, qSigR, qDdhR]
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
        (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p T_H c₀))
      (mprimEval1Abort ℓ Pt dOut R w n qFuel counts ![qPrimR, 0, qSigR, qDdhR] (sub.comp ()) x) := by
    rw [hsBoot]; unfold mprimEval1Abort
    refine ki1Phase_exec (ℓ := ℓ) (Pt := Pt) (outLen := outLen) (maxTime := T_H) j hj7 G_geom R hr₀ sub.codeLen sub.numCallers
      0 R.initP L.initPC L.initExitPC R.tInit qInit Sp₀ df
      (4 * sub.timeBudget + 4 * parentReserve (qFuel, counts, ![qPrimR, 0, qSigR, qDdhR], RAMSnapshot.empty R.r) + 100)
      (fun outBits snap₀ => (∀ a ∈ snap₀.touched, a < Sp₀) ∧ (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
        RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp₀ (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) qFuel counts snap₀)
      Rel_final (pure none)
      (fun _ c_i rCaps₁ => kiFold (kiPrimEnv_sigDdh ℓ Pt).simMPrim (ki1AbortStepGame ℓ Pt dOut R w n) (ki1AbortFinish ℓ Pt dOut R w)
        (sub.comp ()) (qFuel, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩))
      (fun _ => pure none) L rfl
      ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      hDfI hSitesI hTInitBank hWTInit hSp0 (by omega) hOutPos hOutLe
      hPInitU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh hPChalPrep hPD2 hPJmpRet hPAbort hAbortCoup
      (RAMSnapshot.empty R.r) (BitCodec.encode x) ![qPrimR, 0, qSigR, qDdhR] ![qPrimR + cExec, cExec, qSigR, qDdhR] c_init
      (ramDataFits_empty w R.r) (fun _ h => by simp [RAMSnapshot.empty] at h)
      (by have : ramWireMin < 2 ^ 64 := by unfold ramWireMin; decide
          exact ki_fits_of_lt_64 hw64 (by omega))
      (by rw [packBits_length hw0]; have := wordsFor_mono w hXLen; omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0)
      hInitHalt hGInit hpcInit hBkI hK3I hW1I hMI hPhI hPRI hSRI hDRI hFitP hFitS hFitD hCapI
      (fun i => hFR0 (embStage j hr₀ i) (by unfold embStage; dsimp; omega)) hMemI
      (by dsimp [parentReserve, remPot4, finRes4]; unfold ki1TimeReq4 at hTime; omega)
      (fun out0 c_i rCaps₁ caps₁ c_ex0 hPost0 _ _ hTcI0 hFitsI0 hGEx0 hpcEx0 _ hK3_0 hW1_0 hM_0
          hPR_0 hSR_0 hDR_0 hLeR0 hCap0 _ _ _ _ hRegs0 hMem0 hFr0 hMemOut0 hTime0 => by
        let c_sub : RAMCfg (linkRegs rChain r_A) := ⟨L.subBasePC + sub.entryOff, c_ex0.data, c_ex0.time + 1, c_ex0.queries, c_ex0.touched⟩
        have dJmp : DetNonQuery w p T_H c_ex0 c_sub := dnq_jump c_ex0 (by rw [hpcEx0]; simpa using hPInitEx 0 (by simp)) (by omega)
        rw [dJmp.ramExec_eq (spec := MPrimGA ℓ Pt + sigAndDdhSpec)]
        have hSubInitBelow : InitBelow w initP0 j.val c_sub := by
          have hMemLow : ∀ a < stageBank w j, c_sub.data.mem a = 0 := fun a ha =>
            (hMemOut0 a (Or.inl ha) (Or.inl (by unfold hubBuf1Addr; omega))).trans (hMemOutI a (Or.inl ha))
          refine ⟨hInitP0 _ _ (fun a ha => hMemLow a (by omega)) (fun k => (kiClose_saved_of_phase hFr0 hj7 (Or.inl ⟨k, rfl⟩)).trans (hFA0 k)),
            fun a _ h2 => hMemLow a h2, fun i h1 h2 => (kiClose_saved_of_phase hFr0 hj7 (Or.inr ⟨i, Or.inr ⟨h1, h2⟩, rfl⟩)).trans (hFR0 i (by omega))⟩
        have hSubParent0 : Ki1ParentInv (qFuel, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) c_sub :=
          ⟨hK3_0, hW1_0, hM_0,
            (kiClose_fR_of_phase hFr0 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlI,
            (kiClose_fR_of_phase hFr0 101 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR0I,
            (kiClose_fR_of_phase hFr0 102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR1I,
            hPR_0, hSR_0, hDR_0, le_refl _, le_refl _, le_refl _, hLeR0.1, hLeR0.2.1, hLeR0.2.2, hRegs0, hMem0, hTcI0, hFitsI0, hPost0.2.2⟩
        refine sub.execStart (extraRets := []) (p := p) (maxTime := T_H)
          (abortPC := L.abortPC) (dPC := L.dPC₀) (faultPC := L.abortPC)
          (basePC := L.subBasePC) (qUpPC := L.handleEntryPC) (hDonePC := L.doneEntryPC)
          (modeSpec_fourSum2 primSpec (sessPrimSpec ℓ Pt) sigOracleSpec gapDhOracleSpec hw2)
          hHubCtx (by simpa using hSubCallFit) (by dsimp only [kiPrimEnv_sigDdh, L]; exact hPSub)
          Rel_final parentReserve Ki1ParentInv hParentPres (ki1AbortStepGame ℓ Pt dOut R w n) (ki1AbortFinish ℓ Pt dOut R w)
          -- `hStepGame` at `L.handleEntryPC`
          (fun kq cont st caps_u bRem ctx c_up K_after _ hKqFit hGUp hPUp hPausedUp hCapUp hpcUp hOPUp hOLUp hUnpUp hTimeUp hRet => by
            rcases st with ⟨fuel, kRem, rCaps, snap⟩
            obtain ⟨hK3u, hW1u, hMu, hFlu, hR0u, hR1u, hPRu, hSRu, hDRu,
              hFlLu, hR0Lu, hR1Lu, hPRLu, hSRLu, hDRLu, hRegsu, hMemu, hTcu, hFitsu, hLoopu⟩ := hPUp
            cases fuel with
            | zero =>
                dsimp only [ki1AbortStepGame]
                obtain ⟨c_lf, hsLF, hGLF, hpcLF, hBitLF, hMemLF, htLF, hFrLF⟩ :=
                  kiClose_fuel0_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (maxTime := T_H) j hPHFuel hPDDef
                    (by dsimp [L]) c_up hGUp hpcUp hFlu (by dsimp [parentReserve, finRes4] at hTimeUp; omega)
                rw [hsLF]
                exact hRunLoadFin false (0, kRem, rCaps, snap) caps_u c_lf hGLF
                  ⟨(hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hK3u, (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hW1u,
                   (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hMu, (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hFlu,
                   (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hR0u, (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hR1u,
                   (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hPRu, (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hSRu,
                   (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hDRu, hFlLu, hR0Lu, hR1Lu, hPRLu, hSRLu, hDRLu,
                   fun i => (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans (hRegsu i),
                   fun u hu => by rw [hMemLF]; exact hMemu u hu, hTcu, hFitsu, hLoopu⟩
                  (fun cls => (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans (hCapUp cls))
                  hpcLF hBitLF (by dsimp [parentReserve, finRes4] at hTimeUp; omega)
            | succ fuel' =>
                dsimp only [ki1AbortStepGame]
                have hPref := kiClose_handlePrefix_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (maxTime := T_H) (counts := counts)
                  j G_geom hPHFuel hPHKind hPHLoadGQ hPHSet (by dsimp [L]) hSlotN hFitN hFitQF hFitC0 hFitC1
                  hKqFit hFlLu hR0Lu hR1Lu c_up hGUp hpcUp hFlu hR0u hR1u hOPUp hOLUp hUnpUp
                  (by dsimp [parentReserve, finRes4] at hTimeUp; omega)
                  (fun hPos => by
                    have hPD := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tStep)
                      (tK := R.tStepK) (qK := qKind) (cF := 4) (fuel' := fuel') (kRem := kRem) hLenK hKqFit hPos
                    dsimp [parentReserve, remPot4, finRes4, ki1PerUnif4, ki1PerK4] at hTimeUp hPD; omega)
                split_ifs with hKZ
                · simp only [hKZ, ↓reduceIte] at hPref
                  obtain ⟨c_ab, hsAb, hGAb, hpcAb, htAb, _⟩ := hPref
                  rw [hsAb]; exact hAbortCoup caps_u c_ab hGAb hpcAb (by dsimp [parentReserve, finRes4] at hTimeUp; omega)
                · simp only [hKZ, ↓reduceIte] at hPref
                  obtain ⟨c_hStart, hsH, hGHStart, hpcH, htH, hBkH, hPhH, hKiFStart, hKiR0Start, hKiR1Start,
                    hMemH0, hMemOutH0, hFrHStart⟩ := hPref
                  let k := keyIndQueryKind kq; let kRem' := Function.update kRem k (kRem k - 1)
                  have hStepLeU := stepFuel_le_tStep w R.tStep R.tStepK (keyIndGame S) kq
                  have hStepLeK := stepFuel_le_perKind2 R.tStep R.tStepK w n hLenK hKqFit
                  have hCntPos : 0 < counts k := by
                    have hkPos' : 0 < kRem k := Nat.pos_of_ne_zero hKZ
                    rcases hk : k with ⟨_ | ⟨_ | _⟩, hkLt⟩
                    · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl
                      rw [h0] at hk; rw [hk] at hkPos'; change 0 < counts 0; exact lt_of_lt_of_le hkPos' hR0Lu
                    · have h1 : (⟨1, hkLt⟩ : Fin 2) = 1 := rfl
                      rw [h1] at hk; rw [hk] at hkPos'; change 0 < counts 1; exact lt_of_lt_of_le hkPos' hR1Lu
                    · omega
                  have hPotDrop := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tStep)
                    (tK := R.tStepK) (qK := qKind) (cF := 4) (fuel' := fuel') (kRem := kRem) hLenK hKqFit hKZ
                  have hHandHalt : RAMPhaseHaltsAt (primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
                      (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) (qKind k) Sp₀ (ansBudgetSum primAnsBudget sigAndDdhAnsBudget)
                      (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧ outBits = BitCodec.encode ((keyIndGame S).decR kq outBits) ∧
                        RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp₀ (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) fuel' kRem' snap')
                      snap (BitCodec.encode kq) := by
                    have h0 := hLoopu.2 kq k (by rw [hGame]; rfl) (by dsimp only [k]; omega) (by rw [hGame]; exact hKqFit)
                    simpa only [hGame, kRem', k, keyIndGame, nativeGameCodec] using h0
                  rw [hsH]
                  refine ki1Phase_exec (ℓ := ℓ) (Pt := Pt) (outLen := outLen) (maxTime := T_H) j hj7 G_geom R hr₀ sub.codeLen sub.numCallers
                    1 R.handleP L.handlePC L.handleExitPC (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) (qKind k) Sp₀ df
                    (4 * bRem + 4 * parentReserve (fuel', kRem', rCaps, snap) + 100)
                    (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧ outBits = BitCodec.encode ((keyIndGame S).decR kq outBits) ∧
                      RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp₀ (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) fuel' kRem' snap')
                    Rel_final (pure none)
                    (fun outBits c_end rCaps' =>
                      if hLen : outBits.length ≤ n then
                        if hEnc : outBits = BitCodec.encode ((keyIndGame S).decR kq outBits) then
                          K_after ⟨(keyIndGame S).decR kq outBits, shortAnsAt_keyInd_of_enc hLen hEnc⟩
                            (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩)
                        else pure none
                      else pure none)
                    (fun _ => pure none) L rfl
                    ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩
                    hDfH hSitesH
                    (le_trans (le_min hStepLeU hStepLeK) (hTStepBank k hCntPos))
                    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_min hStepLeU hStepLeK)) 1)
                      (hWTStep k hCntPos))
                    hSp0 (by omega) hOutPos hOutLe
                    hPHandU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh hPChalPrep hPD2 hPJmpRet hPAbort hAbortCoup
                    snap (BitCodec.encode kq) rCaps caps_u c_hStart hFitsu hTcu (by unfold Fits at hFitN ⊢; omega)
                    (by rw [packBits_length hw0]; have := wordsFor_mono w hKqFit; have := G_geom.hSlot_fit; have := G_geom.hSlot_lo; omega)
                    (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0) hHandHalt hGHStart hpcH hBkH
                    ((hFrHStart regKi3 (reg_not_mem_of_val (by ki1_reg_val))).trans hK3u)
                    ((hFrHStart regKiWSub1 (reg_not_mem_of_val (by ki1_reg_val))).trans hW1u)
                    ((hFrHStart regKiMask (reg_not_mem_of_val (by ki1_reg_val))).trans hMu) hPhH
                    ((hFrHStart regKiPrimRem (reg_not_mem_of_val (by ki1_reg_val))).trans hPRu)
                    ((hFrHStart regKiSigRem (reg_not_mem_of_val (by ki1_reg_val))).trans hSRu)
                    ((hFrHStart regKiDdhRem (reg_not_mem_of_val (by ki1_reg_val))).trans hDRu)
                    (lt_of_le_of_lt hPRLu hFitP) (lt_of_le_of_lt hSRLu hFitS) (lt_of_le_of_lt hDRLu hFitD)
                    (fun cls => (hFrHStart (capReg cls) (reg_not_mem_of_val (by ki1_reg_val))).trans (hCapUp cls))
                    (fun i => (hFrHStart _ (reg_not_mem_of_val (by ki1_reg_val))).trans (hRegsu i))
                    (kiClose_stageMem_write j _ hMemH0 hMemu)
                    (by dsimp [parentReserve, remPot4, finRes4, ki1PerUnif4, ki1PerK4, kRem', k] at hTimeUp hPotDrop ⊢; omega)
                    (fun outBits c_end rCaps' caps' c_ex hPostH _ _ hTcH hFitsH hGEx hpcEx _ hK3H hW1H hMH
                        hPRH hSRH hDRH hLeRH hCapH hALH hAPGeH hAPEndH hUnpH hRegsH hMemH hFrH hMemOutH hTimeH => by
                      have hCLJ := kiClose_checkLenJump_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (maxTime := T_H)
                        hPHEx hFitN c_ex hGEx hpcEx hALH (by omega)
                      by_cases hLen : outBits.length ≤ n
                      · simp only [hLen, ↓reduceIte] at hCLJ
                        obtain ⟨cRet, hsRet, hGRet, hpcRet, hMemRet, htRet, hFrRet⟩ := hCLJ
                        simp only [hLen, eq_true hPostH.2.1, ↓reduceDIte]; rw [hsRet]
                        have hPRet : Ki1ParentInv (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩) cRet :=
                          ⟨(hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans hK3H,
                           (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans hW1H,
                           (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans hMH,
                           (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans
                             ((kiClose_fR_of_phase hFrH 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hKiFStart),
                           (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans
                             ((kiClose_fR_of_phase hFrH 101 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hKiR0Start),
                           (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans
                             ((kiClose_fR_of_phase hFrH 102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hKiR1Start),
                           (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans hPRH,
                           (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans hSRH,
                           (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans hDRH,
                           by omega, update_sub1_le hR0Lu hR1Lu, update_sub1_le hR0Lu hR1Lu,
                           le_trans hLeRH.1 hPRLu, le_trans hLeRH.2.1 hSRLu, le_trans hLeRH.2.2 hDRLu,
                           fun i => (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans (hRegsH i),
                           fun u hu => by rw [hMemRet]; exact hMemH u hu, hTcH, hFitsH, hPostH.2.2⟩
                        refine hRet ⟨(keyIndGame S).decR kq outBits, shortAnsAt_keyInd_of_enc hLen hPostH.2.1⟩
                          outBits (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩) caps' cRet
                          (by change BitCodec.encode kq ++ BitCodec.encode ((keyIndGame S).decR kq outBits) = _; rw [← hPostH.2.1])
                          hLen hGRet hPRet (fun cls => (hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans (hCapH cls)) hpcRet
                          ((hFrRet _ (reg_ne_of_val (by ki1_reg_val))).trans hALH)
                          (by rw [hMemRet, hFrRet _ (reg_ne_of_val (by ki1_reg_val))]; exact hUnpH)
                          (by rw [hFrRet _ (reg_ne_of_val (by ki1_reg_val))]; exact hAPGeH)
                          (Or.inl (by rw [hFrRet _ (reg_ne_of_val (by ki1_reg_val))]; omega))
                          (fun rg hS => (hFrRet rg (isSavedBelow_ne_sys hS 16 (by decide))).trans
                            ((kiClose_saved_of_phase hFrH hj7 hS).trans (hFrHStart rg (by
                              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                              exact ⟨isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                kiReg_ne_isSavedBelow (k := 100) (by omega) (by decide) (by decide) hS,
                                kiReg_ne_isSavedBelow (k := 101) (by omega) (by decide) (by decide) hS,
                                kiReg_ne_isSavedBelow (k := 102) (by omega) (by decide) (by decide) hS,
                                kiReg_ne_isSavedBelow (k := 107) (by omega) (by decide) (by decide) hS⟩))))
                          (fun addr hSM => by
                            rw [hMemRet]; exact (hMemOutH addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)
                              (isSavedMemBelow_not_hub (by omega) hSM)).trans
                              (hMemOutH0 addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)))
                          (by dsimp [parentReserve] at hTimeH ⊢; omega)
                      · simp only [hLen, ↓reduceIte] at hCLJ
                        obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, htAb, _⟩ := hCLJ
                        simp only [hLen, ↓reduceDIte]; rw [hsAb]; exact hAbortCoup caps' c_ab hGAb hpcAb (by omega)))
          -- `hExit` at `L.doneEntryPC`
          (fun b st caps_d c_done hGDone hPDone hCapDone hpcDone _ hIcoAP hDecB hTimeDone => by
            obtain ⟨c_lf, hsLF, hGLF, hpcLF, hBitLF, hMemLF, htLF, hFrLF⟩ :=
              kiClose_doneExit_exec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (maxTime := T_H) j G_geom hPDE1 hPDE2
                c_done hGDone hpcDone hIcoAP hDecB (by dsimp [parentReserve, finRes4] at hTimeDone; omega)
            obtain ⟨hK3, hW1, hM, hFl, hR0, hR1, hPR, hSR, hDR, hFlL, hR0L, hR1L, hPRL, hSRL, hDRL, hRegs, hMem, hTc, hFits, hLoop⟩ := hPDone
            rw [hsLF]
            exact hRunLoadFin b st caps_d c_lf hGLF
              ⟨(hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hK3, (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hW1,
               (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hM, (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hFl,
               (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hR0, (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hR1,
               (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hPR, (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hSR,
               (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans hDR, hFlL, hR0L, hR1L, hPRL, hSRL, hDRL,
               fun i => (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans (hRegs i),
               fun u hu => by rw [hMemLF]; exact hMem u hu, hTc, hFits, hLoop⟩
              (fun cls => (hFrLF _ (reg_ne_of_val (by ki1_reg_val))).trans (hCapDone cls))
              hpcLF hBitLF (by dsimp [parentReserve, finRes4] at hTimeDone; omega))
          () (qFuel, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) caps₁ c_sub ⟨hGEx0.hZero, hGEx0.hOne, hGEx0.hW, hGEx0.hMemFits, hGEx0.hTouched, hGEx0.hCapsFit⟩ hSubInitBelow hSubParent0 hCap0 rfl
          (by rw [hAInLen, unpackWords_zero]; rfl) (by dsimp [c_sub, parentReserve] at hTime0 ⊢; omega))
  exact hCoupQB4 (isQueryBoundP_mprimEval1Abort ℓ Pt dOut R w n qFuel cExec counts qPrimR qSigR qDdhR (sub.comp ()) x hSubQB)

end FullExec

/-! ## §4. Top-Level Flat Multi-Stage Linking Theorems (`GapSig` & `GapDh`) -/

section TopLevel

private theorem flatLink_ki1_core {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    {r_A w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    {b : QueryBudget} {D_ki n cExec qPrimR qSigR qDdhR T_H outLen : ℕ}
    (dOut : Out)
    {honestIn : In → Prop}
    {chalPreds : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool}
    {chalCaps : Fin 3 → ℕ}
    (hPredMap :
      (∃ i0 : Fin 3, (∀ q, ki1SrcCls q = 0 → chalPreds i0 q = true) ∧ chalCaps i0 ≤ qPrimR) ∧
      (∃ i2 : Fin 3, (∀ q, ki1SrcCls q = 2 → chalPreds i2 q = true) ∧ chalCaps i2 ≤ qSigR) ∧
      (∃ i3 : Fin 3, (∀ q, ki1SrcCls q = 3 → chalPreds i3 q = true) ∧ chalCaps i3 ≤ qDdhR))
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) In Unit Bool Out)
    (hGame : ws.game = keyIndGame S)
    (hCIn : ∀ x : In, ws.cIn.encode x = BitCodec.encode x)
    (hCAOut : ∀ b' : Bool, ws.cAOut.encode b' = [b'])
    (hCAOutDef : ws.cAOut.defaultVal = false)
    (hCOut : ∀ bs, ws.cOut.decode bs = BitCodec.decode (α := Out) bs)
    (hCOutOut : ∀ bs, ws.cOut.decodeOut bs = decodeOrDefault dOut bs)
    (R : OracleRAMTransducer)
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget honestIn SigDdhAnsHonest chalPreds chalCaps ws R (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hFitB : AllQueriesFit n B.1.run)
    {g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    (sub : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hAInLen : sub.aInLen = 0)
    (hEqSub : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (sub.comp ()) g_B)
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (sub.comp ()))
      (fun q => q matches .inr (.inl _)) cExec)
    (hOutPos : 1 ≤ outLen) (hOutLe : outLen ≤ 2)
    (hDOutLen : (BitCodec.encode dOut).length ≤ outLen)
    (hAbortDec : ∃ y rem, BitCodec.decode (α := Out) (List.replicate outLen false) = some (y, rem))
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotN : wordsFor w n ≤ slotWords)
    (hnMin : ramWireMin ≤ n)
    (hFitN : Fits w n) (hFitQF : Fits w b.q_total)
    (hFitC0 : Fits w (keyIndKindCounts b 0)) (hFitC1 : Fits w (keyIndKindCounts b 1))
    (hFitP : Fits w qPrimR) (hFitS : Fits w qSigR) (hFitD : Fits w qDdhR)
    (hFitCap0 : Fits w (qPrimR + cExec)) (hFitCap1 : Fits w cExec)
    (hSubCallFit : Fits w sub.numCallers) (hSubCall64 : sub.numCallers < 2 ^ 64)
    (hTInitBank : R.tInit ≤ bankSz w)
    (hTStepBank : ∀ k : Fin 2, 0 < keyIndKindCounts b k → min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTFinBank : R.tFin ≤ bankSz w)
    (hWTInit : w * R.tInit + 1 < 2 ^ w)
    (hWTStep : ∀ k : Fin 2, 0 < keyIndKindCounts b k → w * min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTFin : w * R.tFin + 1 < 2 ^ w)
    (hSitesI : (advQuerySitesAux 0 R.initP).length < 2 ^ w)
    (hSitesH : (advQuerySitesAux 0 R.handleP).length < 2 ^ w)
    (hSitesF : (advQuerySitesAux 0 R.finishP).length < 2 ^ w)
    (hEndSmall : 8 + queryDispatchLen .fourSum2 + (448 + 2 * sub.numCallers) + 94 +
      queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + sub.codeLen +
      stageUnitLen2 r_A j hRed.res.r_le R.initP + 55 +
      stageUnitLen2 r_A j hRed.res.r_le R.handleP + 16 +
      stageUnitLen2 r_A j hRed.res.r_le R.finishP + 20 < immCapC)
    (hSpBank : ∀ T_u T_s, 2 * T_u + 64 ≤ pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) → min T_u T_s + keyIndNIO n + 2 ≤ bankSz w)
    {df : ℕ}
    (hDfI : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ df)
    (hDfH : advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ df)
    (hDfF : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ df)
    (hTime : ∀ T_u T_s qInit qFin (qKind : Fin 2 → ℕ),
      2 * T_u + 16 * (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin) + 64 ≤ pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 16 * (qInit + keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin) + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) →
      R.tInit + b.q_total * R.tStep + R.tFin ≤ T_u → RAMKindBudget R w n 2 (keyIndKindCounts b) T_s →
      ki1TimeReq4 w n df b.q_total (keyIndKindCounts b) R qInit qFin qKind sub.timeBudget ≤ 4 * T_H) :
    let p := kiClose1Prog w slotWords j R hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff
      sub.numCallers sub.mkCode sub.mkRetTargets n b.q_total (keyIndKindCounts b 0)
      (keyIndKindCounts b 1) qPrimR qSigR qDdhR cExec outLen
    let g_nat : In → OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) Out :=
      fun x => evalOracleRAM (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w RAMMacros.none p dOut T_H x
    (∀ x : In, ∀ cls : Fin 4,
      IsQueryBoundP (g_nat x) (fun t => liftPred (clsPredFourSum2 cls) t = true)
        ((![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls)) ∧
    TargetRAMWithin (MPrimGA ℓ Pt + sigAndDdhSpec) w ramWireMin
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) T_H
      (qPrimR + cExec + cExec + qSigR + qDdhR)
      (natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R +
        1000 * sub.numCallers + 430000) g_nat ∧
    (∀ x : In, honestIn x → (BitCodec.encode x).length ≤ ramWireMin →
      simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (g_nat x) =
        simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
          (mprimEval1 ℓ Pt R w ws g_B x b.q_total)) := by
  intro p g_nat
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hw2 : 2 ≤ w := by omega
  have hw192 := G_geom.hw_hi
  have hPow192 : 2 ^ w ≤ immCapC := by unfold immCapC; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hQBc : ∀ x : In, ∀ cls : Fin 4, IsQueryBoundP (g_nat x) (fun t => liftPred (clsPredFourSum2 cls) t = true)
      ((![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls) := fun x cls =>
    kiClose1Prog_queryBound j R hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode sub.mkRetTargets sub.hRetLen sub.hRetBounds sub.hProgAllowed
      n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) qPrimR qSigR qDdhR cExec outLen T_H hw2 cls dOut x
  obtain ⟨T_u, T_s, qInit, qFin, qKind, hTu, hTs, _, hTUnif, hKindB, hChainRaw⟩ := hRed.res.budgetAndChain
  rw [pqChalAnsBudget_eq_sigAndDdh] at hChainRaw
  have hSpLe : min T_u T_s + keyIndNIO n + 2 ≤ bankSz w := hSpBank T_u T_s (by omega) (by omega)
  have hChain : RAMHandleChainHaltsByKind ws R w RAMMacros.none 2 b.q_total (keyIndKindCounts b)
      qInit qKind qFin n ramWireMin (min T_u T_s + keyIndNIO n + 2) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) :=
    fun x hx => hChainRaw x (le_trans hx (by unfold keyIndNIO; omega))
  have hTimeInst := hTime T_u T_s qInit qFin qKind hTu hTs hTUnif hKindB
  have hMkLoad : ∀ (x : In), (BitCodec.encode x).length ≤ ramWireMin →
      ∃ c₀ : RAMCfg (linkRegs rChain r_A), ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) = some c₀ :=
    fun x hXLen => mkLoad_of_le_ramWireMin G_geom hInBank (RAMSnapshot.empty _) (BitCodec.encode x) hXLen
  have hCoupAll := fun (x : In) (hXLen : (BitCodec.encode x).length ≤ ramWireMin) {c₀ : RAMCfg (linkRegs rChain r_A)}
      (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) = some c₀) =>
    kiClose1_exec j hj7 G_geom hInitP0 dOut ws hGame hCIn hCAOut hCOut R hRed.res.r_le hKindB.1
      sub hAInLen hSubQB hChain hOutPos hOutLe hAbortDec hInBank hSlotN hSpLe
      hFitN hFitQF hFitC0 hFitC1 hFitP hFitS hFitD hFitCap0 hFitCap1 hSubCallFit
      hTInitBank hTStepBank hTFinBank hWTInit hWTStep hWTFin hSitesI hSitesH hSitesF
      (by unfold ramWireMin at hnMin; omega) hDfI hDfH hDfF hTimeInst x hXLen hLoad
  refine ⟨hQBc, ?_, ?_⟩
  · have hDescBnd : ramProgramBits p + (BitCodec.encode dOut).length ≤
        natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R + 1000 * sub.numCallers + 430000 := by
      have h0 := kiClose1Prog_ramProgramBits_le j G_geom R hRed.res.r_le sub.codeLen sub.entryOff
        sub.qRetOff sub.numCallers sub.instrBitsBound sub.mkCode sub.mkRetTargets
        sub.hRetLen sub.hRetBounds sub.hCodeLen sub.hEntryOff sub.hQRetOff sub.hInstrBits
        (lt_of_lt_of_le hFitN hPow192) (lt_of_lt_of_le hFitQF hPow192)
        (lt_of_lt_of_le hFitC0 hPow192) (lt_of_lt_of_le hFitC1 hPow192)
        (lt_of_lt_of_le hFitP hPow192) (lt_of_lt_of_le hFitS hPow192)
        (lt_of_lt_of_le hFitD hPow192) (lt_of_lt_of_le hFitCap1 hPow192)
        (by omega : outLen ≤ 8) hSubCall64 hEndSmall
      change ramProgramBits p + outLen ≤ _ at h0; omega
    refine ⟨15 * bankSz w, linkRegs rChain r_A, p, dOut, hDescBnd, fun x hXLen => ?_⟩
    obtain ⟨c₀, hLoad⟩ := hMkLoad x hXLen
    have hQBTot : IsQueryBoundP (g_nat x) (fun q : (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)).Domain => q.isRight = true)
        (qPrimR + cExec + cExec + qSigR + qDdhR) := by
      have h01 := isQueryBoundP_add_of_or (g_nat x) (fun _ h => h) (hQBc x 0) (hQBc x 1)
      have h012 := isQueryBoundP_add_of_or (g_nat x) (fun _ h => h) h01 (hQBc x 2)
      have h0123 := isQueryBoundP_add_of_or (g_nat x) (fun _ h => h) h012 (hQBc x 3)
      refine isQueryBoundP_mono_pred (g_nat x) (fun q hq => ?_) h0123
      rcases q with _ | ((_ | _) | (_ | _))
      · cases hq
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    obtain ⟨J, hJ1, _, hJR⟩ := hCoupAll x hXLen hLoad
    have hCoupSelf : CoupPure
        (fun o_L y => ∃ out c_end y' rem, o_L = some (out, c_end) ∧ c_end.time ≤ T_H ∧
          (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧ BitCodec.decode (α := Out) out = some (y', rem) ∧ y' = y)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
          (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p T_H c₀))
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (g_nat x)) :=
      ⟨(fun o_L => (o_L, match o_L with | some (out, _) => decodeOrDefault dOut out | none => dOut)) <$>
        simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
          (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p T_H c₀),
       by simp [Functor.map_map],
       by dsimp only [g_nat]; rw [evalOracleRAM_eq_map w p dOut T_H x hLoad, simulateQ_map, Functor.map_map]; congr 1; funext o; cases o <;> rfl,
       fun pr hpr => by
         rw [support_map, Set.mem_image] at hpr; obtain ⟨o_L, hoL, rfl⟩ := hpr
         rw [← hJ1, support_map, Set.mem_image] at hoL; obtain ⟨⟨o_L', o_sem⟩, hMemJ, rfl⟩ := hoL
         obtain ⟨outBits, c_end, y', rem, rfl, ht, hTc, hDec, _⟩ := hJR _ hMemJ
         exact ⟨outBits, c_end, y', rem, rfl, ht, hTc, hDec, by dsimp only; unfold decodeOrDefault; rw [hDec]⟩⟩
    exact halts_and_eqOnAnsAt_of_coup_noQ (MPrimGA ℓ Pt + sigAndDdhSpec)
      (mprimSigDdh_shortAns_nonempty (ℓ := ℓ) (Pt := Pt) hPt MP hP hSpqr) p dOut g_nat x hLoad hQBTot hCoupSelf
  · intro x hHonX hXLen
    obtain ⟨c₀, hLoad⟩ := hMkLoad x hXLen
    have hCoup := hCoupAll x hXLen hLoad
    rw [mprimEval1Abort_congr_eqOnAnsAt ℓ Pt dOut R w n b.q_total (keyIndKindCounts b) ![qPrimR, 0, qSigR, qDdhR] hEqSub x] at hCoup
    have hCoupH := coupPure_simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP) hCoup
    have hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by
      rw [← hSimB]; exact keyIndBoundedAdv_advGameBounded B hFitB
    have hAdvOK : KeyIndAdvOK S b (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by rw [← hSimB]; exact B.2
    have hRQB : ∀ cls : Fin 4, cls ≠ 1 → IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
          (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) x b.q_total))
        (fun t => isKi1SrcCls cls t = true) ((![qPrimR, 0, qSigR, qDdhR] : Fin 4 → ℕ) cls) := by
      have hQCRaw := hRed.res.queryCaps x hHonX (by rw [hCIn x]; exact le_trans hXLen (by unfold keyIndNIO; omega))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) (by rw [hGame]; exact hAdvBnd) hAdvOK
      obtain ⟨⟨i0, hP0, hC0⟩, ⟨i2, hP2, hC2⟩, ⟨i3, hP3, hC3⟩⟩ := hPredMap
      have mkB : ∀ (cls : Fin 4) (idx : Fin 3) (cap : ℕ),
          (∀ q, ki1SrcCls q = cls → chalPreds idx q = true) → chalCaps idx ≤ cap →
          IsQueryBoundP _ (fun t => isKi1SrcCls cls t = true) cap := fun cls idx cap hPm hCm => by
        have h0 := hQCRaw idx; rw [pqChalAnsBudget_eq_sigAndDdh] at h0
        exact isQueryBoundP_mono_nat (isQueryBoundP_mono_pred _ (fun q hq => by
          rcases q with u | q'; simp [isKi1SrcCls] at hq
          simp only [isKi1SrcCls, decide_eq_true_eq] at hq; exact hPm q' hq) h0) hCm
      intro cls hne; match cls with
      | 0 => exact mkB 0 i0 qPrimR hP0 hC0 | 1 => exact absurd rfl hne
      | 2 => exact mkB 2 i2 qSigR hP2 hC2 | 3 => exact mkB 3 i3 qDdhR hP3 hC3
    rw [mprimEval1Abort_honest_eq_some ℓ Pt dOut hP hSpqr R w n b.q_total (by unfold ramWireMin at hnMin; omega)
      (keyIndKindCounts b) qPrimR qSigR qDdhR ws hGame hCIn hCAOut hCAOutDef hCOutOut honestIn hRed.res.honestResp
      g_B hAdvBnd x hHonX hRQB qInit qFin qKind (min T_u T_s + keyIndNIO n + 2) hChainRaw
      (le_trans hXLen (by unfold keyIndNIO; omega))] at hCoupH
    have hSimEq : simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (g_nat x) =
        (fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
          simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget))
              (ramExec (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w p T_H c₀)) := by
      dsimp only [g_nat, restrictAnsToHonestSigDdh]
      rw [simulateQ_restrictAnsToHonest_restrictAnsAt, evalOracleRAM_eq_map w p dOut T_H x hLoad, simulateQ_map]
      congr 1; funext o; rcases o with _ | ⟨_, _⟩ <;> rfl
    rw [hSimEq]; dsimp only [p]
    convert kiClose_honest_eq_of_coup_some (dOut := dOut) (by
      obtain ⟨J, hJ1, hJ2, hJR⟩ := hCoupH
      exact ⟨J, hJ1, hJ2, fun pr hpr => by obtain ⟨outBits, c_end, y', rem, h1, _, _, hDec, hEq⟩ := hJR pr hpr; exact ⟨outBits, c_end, y', rem, h1, hDec, hEq⟩⟩) using 1
    congr 1; funext o; rcases o with _ | ⟨_, _⟩ <;> rfl

/-- **Flat Multi-Stage `GapSigEufCma` Closer (`flatLink_gapSig_mprim`):**
for ANY `KiInnerSub` (depth `j.val < 7`) and 1-stage `R_sig : OracleRAMTransducer`, produces a
`GapSigEufCmaAdv` within `GapSigMPrimRAMWithin` at time `T_H` and additive description size
`natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R_sig + 1000 * sub.numCallers + 430000`
(exponent **1** on `ramLinkFactor`, zero nested `1024×` blowup!). -/
theorem flatLink_gapSig_mprim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {r_A w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    {b : QueryBudget} {D_ki n cAdvK cExec q_sig q_ddh q_prim T_H : ℕ}
    (hcExec : cExec ≤ cAdvK)
    (R_sig : OracleRAMTransducer)
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim]
      (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hFitB : AllQueriesFit n B.1.run)
    {g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    (sub : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hAInLen : sub.aInLen = 0)
    (hEqSub : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (sub.comp ()) g_B)
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (sub.comp ()))
      (fun q => q matches .inr (.inl _)) cExec)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotN : wordsFor w n ≤ slotWords)
    (hnMin : ramWireMin ≤ n)
    (hFitN : Fits w n) (hFitQF : Fits w b.q_total)
    (hFitC0 : Fits w (keyIndKindCounts b 0)) (hFitC1 : Fits w (keyIndKindCounts b 1))
    (hFitP : Fits w q_prim) (hFitS : Fits w q_sig) (hFitD : Fits w q_ddh)
    (hFitCap0 : Fits w (q_prim + cExec)) (hFitCap1 : Fits w cExec)
    (hSubCallFit : Fits w sub.numCallers)
    (hSubCall64 : sub.numCallers < 2 ^ 64)
    (hTInitBank : R_sig.tInit ≤ bankSz w)
    (hTStepBank : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      min R_sig.tStep (R_sig.tStepK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTFinBank : R_sig.tFin ≤ bankSz w)
    (hWTInit : w * R_sig.tInit + 1 < 2 ^ w)
    (hWTStep : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      w * min R_sig.tStep (R_sig.tStepK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTFin : w * R_sig.tFin + 1 < 2 ^ w)
    (hSitesI : (advQuerySitesAux 0 R_sig.initP).length < 2 ^ w)
    (hSitesH : (advQuerySitesAux 0 R_sig.handleP).length < 2 ^ w)
    (hSitesF : (advQuerySitesAux 0 R_sig.finishP).length < 2 ^ w)
    (hEndSmall : 8 + queryDispatchLen .fourSum2 + (448 + 2 * sub.numCallers) + 94 +
      queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + sub.codeLen +
      stageUnitLen2 r_A j hRed.res.r_le R_sig.initP + 55 +
      stageUnitLen2 r_A j hRed.res.r_le R_sig.handleP + 16 +
      stageUnitLen2 r_A j hRed.res.r_le R_sig.finishP + 20 < immCapC)
    (hSpBank : ∀ T_u T_s,
      2 * T_u + 64 ≤ pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) →
      min T_u T_s + keyIndNIO n + 2 ≤ bankSz w)
    {df : ℕ}
    (hDfI : advDispFuel (advQuerySitesAux 0 R_sig.initP).length ≤ df)
    (hDfH : advDispFuel (advQuerySitesAux 0 R_sig.handleP).length ≤ df)
    (hDfF : advDispFuel (advQuerySitesAux 0 R_sig.finishP).length ≤ df)
    (hTime : ∀ T_u T_s qInit qFin (qKind : Fin 2 → ℕ),
      2 * T_u + 16 * (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin) + 64 ≤
        pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 16 * (qInit + keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin) + 64 ≤
        pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) →
      R_sig.tInit + b.q_total * R_sig.tStep + R_sig.tFin ≤ T_u →
      RAMKindBudget R_sig w n 2 (keyIndKindCounts b) T_s →
      ki1TimeReq4 w n df b.q_total (keyIndKindCounts b) R_sig qInit qFin qKind sub.timeBudget ≤ 4 * T_H) :
    ∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ q_sig ∧ sigNat.q_ddh ≤ q_ddh ∧
        sigNat.q_prim ≤ q_prim + cAdvK) ∧
      GapSigMPrimRAMWithin ℓ Pt MP.sP w T_H
        (natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R_sig +
          1000 * sub.numCallers + 430000) cAdvK sigNat ∧
      GapSigEufCma MP.P MP.P.isValidDhTriple
          (sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total q_sig q_ddh q_prim) ≤
        GapSigEufCma MP.P MP.P.isValidDhTriple sigNat := by
  let dOut : Bytes × Bytes := ([], [])
  obtain ⟨hQBc, hTarget, hObs⟩ := flatLink_ki1_core (ℓ := ℓ) (Pt := Pt) hPt hP hSpqr j hj7 G_geom hInitP0
    (b := b) (D_ki := D_ki) (n := n) (cExec := cExec) (qPrimR := q_prim) (qSigR := q_sig) (qDdhR := q_ddh) (T_H := T_H) (outLen := 2) dOut
    (honestIn := SigInHonest) (chalPreds := sigChalPreds) (chalCaps := ![q_sig, q_ddh, q_prim])
    ⟨⟨2, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩,
     ⟨0, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩,
     ⟨1, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩⟩
    (sigWire (keyIndGame S)) rfl (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl)
    R_sig hRed B hFitB hSimB sub hAInLen hEqSub hSubQB (by decide) (by decide) (by decide) ⟨([], []), [], by decide⟩
    hInBank hSlotN hnMin hFitN hFitQF hFitC0 hFitC1 hFitP hFitS hFitD hFitCap0 hFitCap1
    hSubCallFit hSubCall64 hTInitBank hTStepBank hTFinBank hWTInit hWTStep hWTFin
    hSitesI hSitesH hSitesF hEndSmall hSpBank hDfI hDfH hDfF hTime
  let p := kiClose1Prog w slotWords j R_sig hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff
    sub.numCallers sub.mkCode sub.mkRetTargets n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) q_prim q_sig q_ddh cExec 2
  let g_nat : Bytes → OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) (Bytes × Bytes) :=
    fun pk => evalOracleRAM (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w RAMMacros.none p dOut T_H pk
  let sigNat : GapSigEufCmaAdv := { run := fun pk => simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (g_nat pk), q_sig := q_sig, q_ddh := q_ddh, q_prim := q_prim + cExec }
  refine ⟨sigNat,
    ⟨⟨fun pk => isQueryBoundP_routeMPrimToSigDdh_sig_of MP.sP (g_nat pk) (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) (hQBc pk 2)),
      fun pk => isQueryBoundP_routeMPrimToSigDdh_ddh_of MP.sP (g_nat pk) (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) (hQBc pk 3)),
      fun pk => isQueryBoundP_routeMPrimToSigDdh_prim_of MP.sP (g_nat pk) (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) (hQBc pk 0))⟩,
     le_refl _, le_refl _, by dsimp [sigNat]; omega⟩,
    ⟨g_nat, fun pk => isQueryBoundP_mono_nat (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) (hQBc pk 1)) hcExec,
     targetRAMWithin_mono hTarget (le_refl _) (by dsimp [sigNat]; omega) (le_refl _), fun _ _ => rfl⟩,
    gapSig_adv_le_of_mprimEval1 ℓ Pt hPt hP hSpqr B hFitB rfl hSimB hRed (fun _ _ => rfl) hObs⟩

/-- **Flat Multi-Stage `GapDhWithSign` Closer (`flatLink_gapDh_mprim`):**
for ANY `KiInnerSub` (depth `j.val < 7`) and 1-stage `R_gdh : OracleRAMTransducer`, produces a
`GapDhWithSignAdv` within `GapDhMPrimRAMWithin` at time `T_H` and additive description size
`natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R_gdh + 1000 * sub.numCallers + 430000`! -/
theorem flatLink_gapDh_mprim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {r_A w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    {b : QueryBudget} {D_ki n cAdvK cExec q_ddh q_sig q_prim T_H : ℕ}
    (hcExec : cExec ≤ cAdvK)
    (R_gdh : OracleRAMTransducer)
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim]
      (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hFitB : AllQueriesFit n B.1.run)
    {g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    (sub : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hAInLen : sub.aInLen = 0)
    (hEqSub : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (sub.comp ()) g_B)
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (sub.comp ()))
      (fun q => q matches .inr (.inl _)) cExec)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotN : wordsFor w n ≤ slotWords)
    (hnMin : ramWireMin ≤ n)
    (hFitN : Fits w n) (hFitQF : Fits w b.q_total)
    (hFitC0 : Fits w (keyIndKindCounts b 0)) (hFitC1 : Fits w (keyIndKindCounts b 1))
    (hFitP : Fits w q_prim) (hFitS : Fits w q_sig) (hFitD : Fits w q_ddh)
    (hFitCap0 : Fits w (q_prim + cExec)) (hFitCap1 : Fits w cExec)
    (hSubCallFit : Fits w sub.numCallers)
    (hSubCall64 : sub.numCallers < 2 ^ 64)
    (hTInitBank : R_gdh.tInit ≤ bankSz w)
    (hTStepBank : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      min R_gdh.tStep (R_gdh.tStepK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTFinBank : R_gdh.tFin ≤ bankSz w)
    (hWTInit : w * R_gdh.tInit + 1 < 2 ^ w)
    (hWTStep : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      w * min R_gdh.tStep (R_gdh.tStepK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTFin : w * R_gdh.tFin + 1 < 2 ^ w)
    (hSitesI : (advQuerySitesAux 0 R_gdh.initP).length < 2 ^ w)
    (hSitesH : (advQuerySitesAux 0 R_gdh.handleP).length < 2 ^ w)
    (hSitesF : (advQuerySitesAux 0 R_gdh.finishP).length < 2 ^ w)
    (hEndSmall : 8 + queryDispatchLen .fourSum2 + (448 + 2 * sub.numCallers) + 94 +
      queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + sub.codeLen +
      stageUnitLen2 r_A j hRed.res.r_le R_gdh.initP + 55 +
      stageUnitLen2 r_A j hRed.res.r_le R_gdh.handleP + 16 +
      stageUnitLen2 r_A j hRed.res.r_le R_gdh.finishP + 20 < immCapC)
    (hSpBank : ∀ T_u T_s,
      2 * T_u + 64 ≤ pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) →
      min T_u T_s + keyIndNIO n + 2 ≤ bankSz w)
    {df : ℕ}
    (hDfI : advDispFuel (advQuerySitesAux 0 R_gdh.initP).length ≤ df)
    (hDfH : advDispFuel (advQuerySitesAux 0 R_gdh.handleP).length ≤ df)
    (hDfF : advDispFuel (advQuerySitesAux 0 R_gdh.finishP).length ≤ df)
    (hTime : ∀ T_u T_s qInit qFin (qKind : Fin 2 → ℕ),
      2 * T_u + 16 * (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin) + 64 ≤
        pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 16 * (qInit + keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin) + 64 ≤
        pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) →
      R_gdh.tInit + b.q_total * R_gdh.tStep + R_gdh.tFin ≤ T_u →
      RAMKindBudget R_gdh w n 2 (keyIndKindCounts b) T_s →
      ki1TimeReq4 w n df b.q_total (keyIndKindCounts b) R_gdh qInit qFin qKind sub.timeBudget ≤ 4 * T_H) :
    ∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ q_ddh ∧ gdhNat.q_sig ≤ q_sig ∧
        gdhNat.q_prim ≤ q_prim + cAdvK) ∧
      GapDhMPrimRAMWithin ℓ Pt MP.sP w T_H
        (natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R_gdh +
          1000 * sub.numCallers + 430000) cAdvK gdhNat ∧
      GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8
          (gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total q_ddh q_sig q_prim) ≤
        GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 gdhNat := by
  let dOut : Bytes := []
  obtain ⟨hQBc, hTarget, hObs⟩ := flatLink_ki1_core (ℓ := ℓ) (Pt := Pt) hPt hP hSpqr j hj7 G_geom hInitP0
    (b := b) (D_ki := D_ki) (n := n) (cExec := cExec) (qPrimR := q_prim) (qSigR := q_sig) (qDdhR := q_ddh) (T_H := T_H) (outLen := 1) dOut
    (honestIn := GdhInHonest) (chalPreds := gdhChalPreds) (chalCaps := ![q_ddh, q_sig, q_prim])
    ⟨⟨2, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩,
     ⟨1, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩,
     ⟨0, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩⟩
    (gdhWire (keyIndGame S)) rfl (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl)
    R_gdh hRed B hFitB hSimB sub hAInLen hEqSub hSubQB (by decide) (by decide) (by decide) ⟨[], [], by decide⟩
    hInBank hSlotN hnMin hFitN hFitQF hFitC0 hFitC1 hFitP hFitS hFitD hFitCap0 hFitCap1
    hSubCallFit hSubCall64 hTInitBank hTStepBank hTFinBank hWTInit hWTStep hWTFin
    hSitesI hSitesH hSitesF hEndSmall hSpBank hDfI hDfH hDfF hTime
  let p := kiClose1Prog w slotWords j R_gdh hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff
    sub.numCallers sub.mkCode sub.mkRetTargets n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) q_prim q_sig q_ddh cExec 1
  let g_nat : (Bytes × Bytes) → OracleComp (unifSpec + (MPrimGA ℓ Pt + sigAndDdhSpec)) Bytes :=
    fun uv => evalOracleRAM (spec := MPrimGA ℓ Pt + sigAndDdhSpec) w RAMMacros.none p dOut T_H uv
  let gdhNat : GapDhWithSignAdv := { run := fun U V => simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (g_nat (U, V)), q_ddh := q_ddh, q_sig := q_sig, q_prim := q_prim + cExec }
  refine ⟨gdhNat,
    ⟨⟨fun U V => isQueryBoundP_routeMPrimToSigDdh_ddh_of MP.sP (g_nat (U, V)) (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) (hQBc (U, V) 3)),
      fun U V => isQueryBoundP_routeMPrimToSigDdh_sig_of MP.sP (g_nat (U, V)) (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) (hQBc (U, V) 2)),
      fun U V => isQueryBoundP_routeMPrimToSigDdh_prim_of MP.sP (g_nat (U, V)) (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) (hQBc (U, V) 0))⟩,
     le_refl _, le_refl _, by dsimp [gdhNat]; omega⟩,
    ⟨g_nat, fun uv => isQueryBoundP_mono_nat (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) (hQBc uv 1)) hcExec,
     targetRAMWithin_mono hTarget (le_refl _) (by dsimp [gdhNat]; omega) (le_refl _), fun _ _ _ => rfl⟩,
    gapDh_adv_le_of_mprimEval1 ℓ Pt hPt hP hSpqr B hFitB rfl hSimB hRed (fun _ _ _ => rfl) hObs⟩

end TopLevel

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec
