/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink2 -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompExecCodecsRAM
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge

/-!
# Unconditional Machine-Step Soundness for 2-Stage `KemShCr` `MPrim` Linker (`ShcrMPrimExec`, SC5)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Discharges `ShcrMPrimExecSound` unconditionally (`COMP-KITR-shcr`), completing the 2-stage
`KeyIndMPrimTransducerLinksSlack.shcr_link` proof in `KeyIndMPrimLink2.lean`:

1. **§1. Layout Bounds, `GQBlock` Halting Query Caps & Step-Budget Potentials:**
   * `halts_queries_le_1` and `halts_queries_le_2` bound executed queries by `P.q_prim + P.cAdvK`
     on every halting path of `mprimShcrProg1` and `mprimShcrProg2` directly from
     `cfgQueryBudget_of_guardedBlocks`.
   * `ramExec_isQueryBoundP_mprim_of_eqOnAnsAt` transfers `IsQueryBoundP g_B (isMPrim) c_exec`
     along `eqOnAnsAt` onto `ramExec w p_B T_exec c_B0`, keeping the `.shifted` `MPrim` overhead
     within `36 * c_exec + 12 * W_exec ≤ T_ki - T_exec` even for unconstrained `cAdvK ≥ c_exec`.
   * `shcrStage1_entry_budget` and `shcrStage2_entry_budget` establish the `32 ×` scaled step
     potentials from `pqxdhTimeH` and `Res2ForAbstract.budgetAndChain`.
2. **§2. Glue Segment Execution Lemmas** (`shcrAbortCode`, `segBoot1` + `segPreInit1`,
   `prepKeyIndForRCode`, `segQHandler1`, `segQHandler2`, `concatRespToACode` + `binTreeAux`,
   `segPostPre1`, `segHHandler1`, `segBoot2` + `segEntry2`, `segFinPrep2`, `deliverResp2Code`).
3. **§3. Worst-Case `RAMPhaseHaltsStepAt` Chain (`Sp = 2 ^ w`)** for Stage 1 and Stage 2.
4. **§4. Honest-Oracle Coupling (`RelMach`, `hStage1Mach`, `hStage2Mach`)** and unconditional
   instantiation `shcrMPrimExecSound` + `shcr_mprim_link`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.ShcrMPrimExec

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMTransducerMid
  RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer TwoStageWireSpec WireCodec
  ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase linkOverhead natFieldBits
  packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramKindIO ramLoad ramProgramBits
  ramRunHaltsAt ramStep ramStepWithin ramWireMax restrictAnsAt runnerIOK specAnsAt stepFuel
  supportAnsAt unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime ramTime ramTime0 ramTimeK
  ramQueryIOK)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv
  GapSigEufCma GapSigEufCmaAdv KemShCr KemShCrAdv KeyIndAdversary KeyIndQuery KeyIndResponse
  PrimBaseSpec PrimQuery QueryBudget Setup gdhPrimQueryBudget gdhQueryBudget isPrimQuery₀
  keyIndSpec primBaseImpl primImpl primQueryBudget primSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit
  shcrAdvOf shcrWire sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAdviceBudget
  pqxdhAddrBudget pqxdhDescH pqxdhTimeH primAnsBudget ramWireMin)
open _root_.SessionPrim (sessPrimImpl sessPrimSpec)
open CryptoVerification.E2E.Abstract (GapDhMPrimRAMWithin GapSigMPrimRAMWithin KemShCrMPrimRAMWithin
  MPrimGA ModelPrimBundle SessPrimBundle mprimAnsBudget routeMPrimToPrimBase simMPrimAdv)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_singleOracleSigma_iff
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  PrimAnsHonest RAMPhaseHaltsAt RAMRed2ForAbstract RAMStage1ChainHaltsByKind RAMStage1ChainHonestResp
  RAMStage1LoopHaltsByKind RAMStage1LoopHonestResp RAMStage2DoneHaltsByKind
  RAMStage2PausedHaltsByKind RAMStage2PausedHonestResp RAMStage2PostLoopHaltsByKind
  RAMStage2PostLoopHonestResp ShcrIn₁Honest ShcrIn₂Honest isGameKind isQueryBoundP_mono_pred
  keyIndBoundedAdv_advGameBounded keyIndNIO pqPrimAnsBudget restrictHonest specHonest
  supportHonest)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (KeyIndMPrimRAMWithinWords
  KeyIndMPrimTransducerLinksSlack RAMPhaseMPrimWordsAt ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink (AdvMPrimMode AdvModeWire
  AdvPhaseInv AdvPreservedReg AdvStepOutcome GQBlock GQBootOK GQBudget GQCapInv LeavesSliceAt
  RBankInv RModeSpec RPhaseInv RPhaseStepOutcome RPreservedReg RWireMode ShiftConstInv
  WellFormedGQProg advMPrimDispBasePC advMPrimGQBlocks advMPrimGQBlocksAux_range advModeWire_shifted
  advStep_classify cfgQueryBudget_of_guardedBlocks compileAdvMPrim compileHaltStubs_progAt_local
  compileRPhase contigByteTree dropBit1Code dropBit1Code_length exec_dropBit1Code
  exec_mprimConstBootCode exec_prependBit1Code keyIndQuery_roTag_iff keyInd_mprim_gdh_link
  keyInd_mprim_sig_link leavesSliceAt_of_split
  liftRQuery mCapReg mEmbB mEmbR mRegALen mRegAOut mRegAPtr mRegARet mRegAVal mRegAbortPtr
  mRegBank mRegBankSz mRegCarry mRegConst mRegDst mRegEnd mRegHiBit mRegMask mRegOne mRegPaused
  mRegQSaveL mRegRLen mRegROutR mRegRPtr mRegRem0 mRegRem1 mRegSrc mRegStageBI mRegStageBO
  mRegStageRI mRegStageRO mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp mRegW mRegWSub1
  mRegWidth mRegZero mSys mSys_ne mSys_ne_embB mSys_ne_embR mprimConstBootCode
  mprimConstBootCode_length mprimRegs
  pqPrimAnsBudget_eq prependBit1Code prependBit1Code_length rBankInv_preserve_regs
  rModeSpec_primOnly pqxdhTimeH_budget_bound rPhaseDispLeaves rPhaseRemComp rPhase_exec_coup
  rPhase_halts_sim rPhase_step_classify rPrimCoreCode rPrimCoreGQBlock rQuerySubroutineCode
  widthOK_bounds
  fin2_eq_zero_or_one simulateQ_oq isQueryBoundP_oq_bind_iff
  isQueryBoundP_qb_iff evalRAMPhase_eq_ramExec_pure isQueryBoundP_bind_add
  isQueryBoundP_bind_pointwise isQueryBoundP_rPhaseRemComp_of_evalRAMPhase_bind
  nonQuery_stepWithin_pure isQueryBoundP_ramRunWithin_of_haltsAt
  isQueryBoundP_evalRAMPhase_of_haltsAt evalRAMPhase_mem_supportAnsAt
  decodeExecOut evalOracleRAM_eq_map_ramExec eqOnAnsAt_inv_rand eqOnAnsAt_inv_query
  runRAMHandleLoop_liftM_bind_local2)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompExecCodecsRAM (StraightSafe
  StraightSafe1 ramExec_of_straightExec straightExec straightExec_mem_of_noStore straightExec_pc
  straightExec_queries straightExec_reg_of_not_mem straightExec_time straightExec_touched_of_noMem
  straightStep1 writtenReg1 writtenRegs)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink.MPrimLink1Params
  (ramStepWithin_queries_info cfgQueryBudget_halts_queries_le encode_noneResp_eq
   packBits_singleton_bool)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (MPrimAnsHonest
  advGameBounded_step_game advGameBounded_step_inl advGameBounded_step_mprimAnsHonest
  coupPure_restrictHonest_of_ansAt embedPrimOnly eq_restrictHonest_of_ansAt
  mprimAnsHonest_primAnsHonest mprimAnsHonest_shortAnsAt mprimCoinHandleLoop mprimCoinStage1Loop
  mprimProbImpl mprimStage1 mprimStage2 mprim_shortAns_nonempty restrictAnsToHonest
  support_simulateQ_subset)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink2 (BootInv1 BootInv2
  MPrimShcrParams S_cls_all ShcrMPrimExecSound abort1PC abort2PC advBase1PC advBase2PC
  advQuerySitesAux_length_le boot1DonePC boot2DonePC cdPhase1PC compileRPhase_length_indep
  concatRespToACode concatRespToACode_length copyDynWordsCode copyDynWordsCode_length
  deliverResp2Code deliverResp2Code_length finPhase2PC finPrep2PC gqBootOK_segBoot1
  gqBootOK_segBoot2 hHandler1PC hHandler2PC initPhase1PC
  keyIndMPrimTransducerLinksSlack_of_oneStage mRegIn2Len mRegQF mRegSaveIn2Base
  mRegSaveQBase mkMPrimShcrNat mkShcrParams mprimShcrChooseW mprimShcrFindW mprimShcrProg1
  mprimShcrProg1_segments mprimShcrProg2 mprimShcrProg2_segments postCD1PC postFin2PC postInit1PC
  postPhase2PC postPost2PC postPre1PC postRes2PC prePhase1PC prepKeyIndForRCode
  prepKeyIndForRCode_length prog_length_le_bits qHandler1PC qHandler2PC rLeaves1 rLeaves2
  rPhaseCompiledLen rQuerySitesAux_length_le rQuerySub1PC rQuerySub2PC resPhase2PC segBoot1
  segBoot2 segEntry2 segFinPrep2 segHHandler1 segPostPre1 segPreInit1 segQHandler1 segQHandler2
  shcrAbortCode shcrBlocks1 shcrBlocks2 shcr_link_of_exec wellFormedGQProg_prog1
  wellFormedGQProg_prog2 zeroFixedWordsCode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt
  StreamAppendRegs exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false
  exec_branch_lt_true exec_const exec_copy exec_jump exec_load exec_store isQueryBoundP_map_iff
  packBits_getElem packBits_length packBits_mem_lt packBits_nil ramDataFits_empty
  ramDataFits_ramLoad ramDataFits_ramRunWithin streamAppendCode streamAppendCode_exec
  streamAppendCode_length
  supportAnsAt_subset_support unpackWords_congr unpackWords_getElem unpackWords_length
  wordsFor_le_self wordsFor_mono wordsFor_zero writeWords_cons writeWords_in writeWords_nil
  writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt binTreeAux
  binTreeAux_exec isQueryBoundP_mono_nat liftPred ramExec ramExec_det_halt ramExec_det_next
  ramExec_step ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (np_ramRunHaltsAt_iff
  np_ramRunHaltsAt_of_phaseSupport ramPhaseHaltsStepAt_of_ramExec
  ramRunHaltsAt_weaken_memOK unpackWords_writeWords_packBits wordsFor_one_of_le)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispFuel
  advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux advQuerySitesAux clampCapCode
  clampCapCode_exec clampCapCode_length compileHaltStubs copyMemRange copyWordsCode
  copyWordsCode_exec copyWordsCode_length eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left le_two_pow_advDispFuel)

/-! ## §1. Layout Bounds, `GQBlock` Halting Query Caps & Step-Budget Potentials -/

/-- Layout preconditions for `(P, R, p_B)` in `ShcrMPrimExec`. -/
structure ShcrLayoutOK (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) : Prop where
  w_ge       : 64 ≤ P.w
  w_le       : P.w ≤ 192
  n_min      : ramWireMin ≤ P.n
  n_max      : P.n ≤ ramWireMax
  p_B_fit    : p_B.length < 2 ^ P.w
  leaves1_le : (rLeaves1 (r_B := r_B) R).length ≤ 2 ^ 7 * 256 ^ 3
  leaves2_le : (rLeaves2 (r_B := r_B) R).length ≤ 2 ^ 7 * 256 ^ 3

theorem ShcrLayoutOK.bounds {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B : ℕ}
    {p_B : RAMProgram r_B} (h : ShcrLayoutOK P R p_B) :
    1073741824 ≤ P.bankSz ∧
    16 * P.bankSz = 2 ^ P.w ∧
    11 * P.bankSz + 8388608 < 2 ^ P.w ∧
    P.saveLowWords ≤ 1028 ∧
    P.nCap = P.n ∧
    65536 ≤ P.n ∧
    P.n ≤ 1048576 := by
  have h60 : 2 ^ 60 ≤ P.bankSz := by
    dsimp [MPrimShcrParams.bankSz]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 60 ≤ P.w - 4 by have := h.w_ge; omega)
  have h1 : 1073741824 ≤ P.bankSz := le_trans (by decide : 1073741824 ≤ 2 ^ 60) h60
  have h2 : 16 * P.bankSz = 2 ^ P.w := by
    dsimp [MPrimShcrParams.bankSz]
    have hEq : P.w = (P.w - 4) + 4 := by have := h.w_ge; omega
    conv_rhs => rw [hEq, Nat.pow_add]
    ring
  have hMin : ramWireMin = 65536 := rfl
  have hMax : ramWireMax = 1048576 := rfl
  have hSL : P.saveLowWords ≤ 1028 := by
    dsimp [MPrimShcrParams.saveLowWords]
    unfold wordsFor
    simp only [show P.w ≠ 0 by have := h.w_ge; omega, ↓reduceIte, hMin]
    have hDiv : (65536 + P.w - 1) / P.w ≤ 1026 :=
      Nat.div_le_of_le_mul (by have := h.w_ge; omega)
    omega
  have hN16 : 65536 ≤ P.n := by rw [← hMin]; exact h.n_min
  have hN20 : P.n ≤ 1048576 := by rw [← hMax]; exact h.n_max
  have hNCap : P.nCap = P.n := by
    dsimp [MPrimShcrParams.nCap]
    exact Nat.min_eq_left (by omega)
  exact ⟨h1, h2, by omega, hSL, hNCap, hN16, hN20⟩

theorem shcrParams_addrs (P : MPrimShcrParams) :
    P.bankBase = 4 * P.bankSz ∧
    P.stageRIn = 5 * P.bankSz ∧
    P.stageROut = 6 * P.bankSz ∧
    P.saveLowBase = 7 * P.bankSz ∧
    P.saveQBase = 7 * P.bankSz + 4096 ∧
    P.saveIn2Base = 7 * P.bankSz + 1048576 ∧
    P.abortSlot = 7 * P.bankSz + 2097152 ∧
    P.stageBIn = 7 * P.bankSz + 4194304 ∧
    P.stageBOut = 11 * P.bankSz + 8388608 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `LeavesSliceAt` certificates for the three Stage-1 `R` phases inside `rLeaves1`. -/
theorem rLeaves1_slices (R : TwoStageRAMTransducer) {r_B : ℕ} :
    let qi1 := (KeyIndMPrimLink.rQuerySitesAux 0 R.initP).length
    let qi2 := qi1 + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePreP).length
    LeavesSliceAt (rLeaves1 (r_B := r_B) R) 0 initPhase1PC R.initP ∧
    LeavesSliceAt (rLeaves1 (r_B := r_B) R) qi1 (prePhase1PC (r_B := r_B) R) R.handlePreP ∧
    LeavesSliceAt (rLeaves1 (r_B := r_B) R) qi2 (cdPhase1PC (r_B := r_B) R) R.chDoneP := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa [rLeaves1, List.append_assoc] using
      (leavesSliceAt_of_split (r_B := r_B) (pre := [])
        (post := rPhaseDispLeaves (prePhase1PC (r_B := r_B) R) R.handlePreP ++
          rPhaseDispLeaves (cdPhase1PC (r_B := r_B) R) R.chDoneP)
        (phaseBasePC := initPhase1PC) (p_R := R.initP))
  · have h := leavesSliceAt_of_split (r_B := r_B)
      (pre := rPhaseDispLeaves initPhase1PC R.initP)
      (post := rPhaseDispLeaves (cdPhase1PC (r_B := r_B) R) R.chDoneP)
      (phaseBasePC := prePhase1PC (r_B := r_B) R) (p_R := R.handlePreP)
    simpa [rLeaves1, rPhaseDispLeaves, List.append_assoc] using h
  · have h := leavesSliceAt_of_split (r_B := r_B)
      (pre := rPhaseDispLeaves initPhase1PC R.initP ++
        rPhaseDispLeaves (prePhase1PC (r_B := r_B) R) R.handlePreP)
      (post := [])
      (phaseBasePC := cdPhase1PC (r_B := r_B) R) (p_R := R.chDoneP)
    simpa [rLeaves1, rPhaseDispLeaves, List.append_assoc] using h

/-- `LeavesSliceAt` certificates for the three Stage-2 `R` phases inside `rLeaves2`. -/
theorem rLeaves2_slices (R : TwoStageRAMTransducer) {r_B : ℕ} :
    let qi1 := (KeyIndMPrimLink.rQuerySitesAux 0 R.resumeP).length
    let qi2 := qi1 + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePostP).length
    LeavesSliceAt (rLeaves2 (r_B := r_B) R) 0 resPhase2PC R.resumeP ∧
    LeavesSliceAt (rLeaves2 (r_B := r_B) R) qi1 (postPhase2PC (r_B := r_B) R) R.handlePostP ∧
    LeavesSliceAt (rLeaves2 (r_B := r_B) R) qi2 (finPhase2PC (r_B := r_B) R) R.finishP := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa [rLeaves2, List.append_assoc] using
      (leavesSliceAt_of_split (r_B := r_B) (pre := [])
        (post := rPhaseDispLeaves (postPhase2PC (r_B := r_B) R) R.handlePostP ++
          rPhaseDispLeaves (finPhase2PC (r_B := r_B) R) R.finishP)
        (phaseBasePC := resPhase2PC) (p_R := R.resumeP))
  · have h := leavesSliceAt_of_split (r_B := r_B)
      (pre := rPhaseDispLeaves resPhase2PC R.resumeP)
      (post := rPhaseDispLeaves (finPhase2PC (r_B := r_B) R) R.finishP)
      (phaseBasePC := postPhase2PC (r_B := r_B) R) (p_R := R.handlePostP)
    simpa [rLeaves2, rPhaseDispLeaves, List.append_assoc] using h
  · have h := leavesSliceAt_of_split (r_B := r_B)
      (pre := rPhaseDispLeaves resPhase2PC R.resumeP ++
        rPhaseDispLeaves (postPhase2PC (r_B := r_B) R) R.handlePostP)
      (post := [])
      (phaseBasePC := finPhase2PC (r_B := r_B) R) (p_R := R.finishP)
    simpa [rLeaves2, rPhaseDispLeaves, List.append_assoc] using h

private theorem shcrBlocks_cls_all {r_R r_B : ℕ} (subPC advPC : ℕ) (p_B : RAMProgram r_B)
    (b : GQBlock r_R r_B)
    (hb : b ∈ rPrimCoreGQBlock r_R r_B .primOnly subPC ::
      advMPrimGQBlocks (r_R := r_R) .shifted advPC p_B) :
    S_cls_all b.cls = true := by
  rcases List.mem_cons.1 hb with rfl | hbAdv
  · rfl
  · obtain ⟨_, _, hc, _⟩ := advMPrimGQBlocksAux_range .shifted (advPC + p_B.length + 1)
      (advQuerySitesAux 0 p_B) b hbAdv
    rw [hc]; rfl

/-- Unconditional query-count bound `c_end.queries ≤ P.q_prim + P.cAdvK` on every halting execution
of `mprimShcrProg1`! -/
theorem halts_queries_le_1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {ℓ : ℕ} (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ} (p_B : RAMProgram r_B)
    {maxTime : ℕ} {bs : List Bool} {c_L0 c_end : RAMCfg (mprimRegs R.r r_B)} {out : List Bool}
    (hLoad : ramLoad P.w (RAMSnapshot.empty (mprimRegs R.r r_B)) bs = some c_L0)
    (hMem : some (out, c_end) ∈
      support (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) maxTime c_L0)) :
    c_end.queries ≤ P.q_prim + P.cAdvK := by
  obtain ⟨hSegBoot1, _⟩ := mprimShcrProg1_segments P R p_B
  have hBoot := gqBootOK_segBoot1 (spec := MPrimGA ℓ Pt) (maxTime := maxTime)
    P S_cls_all (P.q_prim + P.cAdvK) hSegBoot1 (by simp [S_cls_all])
  have hWF := wellFormedGQProg_prog1 P R p_B
  have hCfg := cfgQueryBudget_of_guardedBlocks (MPrimGA ℓ Pt) S_cls_all (fun _ => true)
    hBoot hWF (fun b hb hF => absurd (shcrBlocks_cls_all _ _ p_B b hb) (by simp [hF]))
  have hc0 : c_L0.pc = 0 ∧ c_L0.queries = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
    cases hLoad; exact ⟨rfl, rfl⟩
  have hInv0 : GQCapInv boot1DonePC (shcrBlocks1 R p_B)
      (BootInv1 P S_cls_all (P.q_prim + P.cAdvK)) c_L0 := by
    unfold GQCapInv BootInv1; rw [hc0.1]; simp [boot1DonePC]
  have hB0 : GQBudget boot1DonePC (P.q_prim + P.cAdvK) S_cls_all (shcrBlocks1 R p_B) c_L0 =
      P.q_prim + P.cAdvK := by
    unfold GQBudget; rw [hc0.1]; simp [boot1DonePC]
  have hRes := cfgQueryBudget_halts_queries_le hCfg hInv0 hMem
  rw [hc0.2, Nat.zero_add, hB0] at hRes
  exact hRes

/-- Unconditional query-count bound `c_end.queries ≤ P.q_prim + P.cAdvK` on every halting execution
of `mprimShcrProg2` from **any** snapshot `σ`! -/
theorem halts_queries_le_2 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {ℓ : ℕ} (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ} (p_B : RAMProgram r_B)
    {maxTime : ℕ} {σ : RAMSnapshot (mprimRegs R.r r_B)} {bs : List Bool}
    {c_L0 c_end : RAMCfg (mprimRegs R.r r_B)} {out : List Bool}
    (hLoad : ramLoad P.w σ bs = some c_L0)
    (hMem : some (out, c_end) ∈
      support (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) maxTime c_L0)) :
    c_end.queries ≤ P.q_prim + P.cAdvK := by
  obtain ⟨hSegBoot2, _⟩ := mprimShcrProg2_segments P R p_B
  have hBoot := gqBootOK_segBoot2 (spec := MPrimGA ℓ Pt) (maxTime := maxTime)
    P S_cls_all (P.q_prim + P.cAdvK) hSegBoot2 (by simp [S_cls_all])
  have hWF := wellFormedGQProg_prog2 P R p_B
  have hCfg := cfgQueryBudget_of_guardedBlocks (MPrimGA ℓ Pt) S_cls_all (fun _ => true)
    hBoot hWF (fun b hb hF => absurd (shcrBlocks_cls_all _ _ p_B b hb) (by simp [hF]))
  have hc0 : c_L0.pc = 0 ∧ c_L0.queries = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
    cases hLoad; exact ⟨rfl, rfl⟩
  have hInv0 : GQCapInv boot2DonePC (shcrBlocks2 R p_B)
      (BootInv2 P S_cls_all (P.q_prim + P.cAdvK)) c_L0 := by
    unfold GQCapInv BootInv2; rw [hc0.1]; simp [boot2DonePC]
  have hB0 : GQBudget boot2DonePC (P.q_prim + P.cAdvK) S_cls_all (shcrBlocks2 R p_B) c_L0 =
      P.q_prim + P.cAdvK := by
    unfold GQBudget; rw [hc0.1]; simp [boot2DonePC]
  have hRes := cfgQueryBudget_halts_queries_le hCfg hInv0 hMem
  rw [hc0.2, Nat.zero_add, hB0] at hRes
  exact hRes

/-- Strengthened `rPhase_halts_sim` for `.primOnly` recording that `mCapReg 1` (`p_B`'s `.shifted`
`MPrim` cap) is preserved untouched across every `R` phase. -/
theorem rPhase_halts_sim_mp1 {ιO : Type} {W_out : OracleSpec ιO}
    [BitCodec W_out.Domain] [BitCodec (Σ q : W_out.Domain, W_out.Range q)]
    {ansOut : W_out.Domain → ℕ}
    (M : RModeSpec .primOnly primSpec W_out primAnsBudget ansOut)
    {r_R r_B : ℕ} {w bankSz maxTime_R Q_R S_R maxTime_L tLim : ℕ}
    {phaseBasePC exitPC rQuerySubPC abortPC qIdxBase : ℕ}
    {rLeaves : List (Fin (mprimRegs r_R r_B) × ℕ)}
    {p_R : RAMProgram r_R} {p_L : RAMProgram (mprimRegs r_R r_B)}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    (hw : 8 ≤ w) (hBanksFit : 7 * bankSz < 2 ^ w)
    (hSR_fit : (S_R + 1) * (w + 1) < bankSz) (htLim : tLim ≤ maxTime_L)
    (hLeavesPow : rLeaves.length ≤ 2 ^ 7 * 256 ^ 3)
    (hSlice : LeavesSliceAt rLeaves qIdxBase phaseBasePC p_R)
    (hProg : ProgAt p_L phaseBasePC
      (compileRPhase phaseBasePC exitPC rQuerySubPC abortPC qIdxBase p_R))
    (hSubProg : ProgAt p_L rQuerySubPC (rQuerySubroutineCode .primOnly abortPC rQuerySubPC rLeaves)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (mprimRegs r_R r_B)},
      ramRunHaltsAt primSpec w p_R maxTime_R Q_R S_R primAnsBudget
        (fun s => ∀ a ∈ s, a < bankSz) post_R fuel c_R →
      RAMDataFits w c_R.data →
      RPhaseInv w bankSz c_R c_L →
      c_L.pc = phaseBasePC + c_R.pc →
      32 * c_L.time + 314 * (maxTime_R - c_R.time) + 2512 * (Q_R - c_R.queries) + 640 ≤
        32 * tLim →
      ∀ o ∈ supportAnsAt (spec := W_out) ansOut (ramExec (spec := W_out) w p_L maxTime_L c_L),
        (∃ out_R c_R_end c_exit,
          o ∈ supportAnsAt (spec := W_out) ansOut
            (ramExec (spec := W_out) w p_L maxTime_L c_exit) ∧
          c_exit.pc = exitPC ∧
          c_R.time ≤ c_R_end.time ∧ c_R.queries ≤ c_R_end.queries ∧
          c_R_end.time ≤ maxTime_R ∧ c_R_end.queries ≤ Q_R ∧
          post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ ∧
          RAMDataFits w c_R_end.data ∧
          RPhaseInv w bankSz c_R_end c_exit ∧
          unpackWords w c_exit.data.mem (c_exit.data.regs mRegROutR)
            (c_exit.data.regs mRegRLen) = out_R ∧
          4 * bankSz ≤ c_exit.data.regs mRegROutR ∧
          c_exit.data.regs mRegROutR + wordsFor w (c_exit.data.regs mRegRLen) ≤ 5 * bankSz ∧
          32 * c_exit.time + 300 * wordsFor w (c_exit.data.regs mRegRLen) ≤
            32 * c_L.time + 314 * (c_R_end.time - c_R.time) +
              2512 * (c_R_end.queries - c_R.queries) ∧
          c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) ∧
          c_exit.touched ⊆ c_L.touched ∪ Finset.Ico (4 * bankSz) (7 * bankSz) ∧
          (∀ x, x < 4 * bankSz ∨ 7 * bankSz ≤ x → c_exit.data.mem x = c_L.data.mem x) ∧
          (∀ rg, RPreservedReg rg → c_exit.data.regs rg = c_L.data.regs rg) ∧
          c_exit.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1)) ∨
        (∃ c_ab,
          o ∈ supportAnsAt (spec := W_out) ansOut
            (ramExec (spec := W_out) w p_L maxTime_L c_ab) ∧
          c_ab.pc = abortPC ∧
          c_ab.time ≤ tLim ∧
          c_ab.queries ≤ c_L.queries + (Q_R - c_R.queries) ∧
          c_ab.touched ⊆ c_L.touched ∪ Finset.Ico (4 * bankSz) (7 * bankSz) ∧
          (∀ x, x < 4 * bankSz ∨ 7 * bankSz ≤ x → c_ab.data.mem x = c_L.data.mem x) ∧
          (∀ rg : Fin (mprimRegs r_R r_B),
            (36 ≤ rg.val ∧ rg.val < 48) ∨ rg = mRegPaused → c_ab.data.regs rg = c_L.data.regs rg))
  | 0, _, _, hH, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, c_R, c_L, hH, hFits, hRel, hpc, hTime, o, ho => by
      have hqR_le : c_R.queries ≤ Q_R := hH.2.1
      rcases rPhase_step_classify M hw hBanksFit hSR_fit htLim hLeavesPow hSlice hProg hSubProg
          hH hFits hRel hpc hTime with
        ⟨c_R', c_L', hH', hFits', _, hExecL, hRel', hpc', ⟨htLt, htLe⟩, htL2,
          ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapEq⟩ |
        ⟨s, nextR, nextL, _, hSimL, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, _, hExecL, ⟨htEnd, hqEnd, hPost⟩,
          hFitsEnd, hRelEnd, hpcEx, hOutEq, ⟨hOB1, hOB2⟩, htLtEx, htEx2,
          ⟨hqREx, hqLEx⟩, hTcEx, hMOutEx, hPrEx, hCapEx⟩ |
        ⟨q_R, _, c_ab, _, _, hExecAb, hpcAb, htAb, hqAb, hTcAb, hMAb, hRAb⟩ |
        ⟨q_R, nextR, nextL, _, _, hSimL, hBr⟩
      · rw [hExecL] at ho
        rcases rPhase_halts_sim_mp1 M hw hBanksFit hSR_fit htLim hLeavesPow hSlice hProg hSubProg
            hH' hFits' hRel' hpc' (by omega) o ho with
          ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, htM, hqM, htEnd, hqEnd, hPost, hFE, hRE, hOEq,
            hOB1, hOB2, htEx2, hQEx, hTcEx, hMEx, hPEx, hC1⟩ |
          ⟨c_ab, hoAb, hpcAb, htAb, hqAb, hTcAb, hMAb, hRAb⟩
        · exact Or.inl ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, by omega, by omega, htEnd, hqEnd,
            hPost, hFE, hRE, hOEq, hOB1, hOB2, by omega, by omega,
            fun x hx => by
              rcases Finset.mem_union.1 (hTcEx hx) with hx1 | hx2
              · exact hTc hx1
              · exact Finset.mem_union_right _ hx2,
            fun a ha => (hMEx a ha).trans (hMOut a ha),
            fun rg hP => (hPEx rg hP).trans (hPr rg hP),
            hC1.trans (hCapEq 1)⟩
        · exact Or.inr ⟨c_ab, hoAb, hpcAb, htAb, by omega,
            fun x hx => by
              rcases Finset.mem_union.1 (hTcAb hx) with hx1 | hx2
              · exact hTc hx1
              · exact Finset.mem_union_right _ hx2,
            fun a ha => (hMAb a ha).trans (hMOut a ha),
            fun rg hrg => (hRAb rg hrg).trans (hPr rg (by
              rcases hrg with h | rfl
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inl (by simp [mRegPaused, mSys]))))⟩
      · simp only [supportAnsAt, hSimL, support_bind, Set.mem_iUnion] at ho
        obtain ⟨v, _, hoV⟩ := ho
        obtain ⟨hH', hFits', hRel', hpc', ⟨htLt, htLe⟩, htL2, ⟨hqR', hqL'⟩,
          hTc, hMOut, hPr, hCapEq⟩ := hBr v
        rcases rPhase_halts_sim_mp1 M hw hBanksFit hSR_fit htLim hLeavesPow hSlice hProg hSubProg
            hH' hFits' hRel' hpc' (by omega) o hoV with
          ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, htM, hqM, htEnd, hqEnd, hPost, hFE, hRE, hOEq,
            hOB1, hOB2, htEx2, hQEx, hTcEx, hMEx, hPEx, hC1⟩ |
          ⟨c_ab, hoAb, hpcAb, htAb, hqAb, hTcAb, hMAb, hRAb⟩
        · exact Or.inl ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, by omega, by omega, htEnd, hqEnd,
            hPost, hFE, hRE, hOEq, hOB1, hOB2, by omega, by omega,
            fun x hx => by
              rcases Finset.mem_union.1 (hTcEx hx) with hx1 | hx2
              · exact hTc hx1
              · exact Finset.mem_union_right _ hx2,
            fun a ha => (hMEx a ha).trans (hMOut a ha),
            fun rg hP => (hPEx rg hP).trans (hPr rg hP),
            hC1.trans (hCapEq 1)⟩
        · exact Or.inr ⟨c_ab, hoAb, hpcAb, htAb, by omega,
            fun x hx => by
              rcases Finset.mem_union.1 (hTcAb hx) with hx1 | hx2
              · exact hTc hx1
              · exact Finset.mem_union_right _ hx2,
            fun a ha => (hMAb a ha).trans (hMOut a ha),
            fun rg hrg => (hRAb rg hrg).trans (hPr rg (by
              rcases hrg with h | rfl
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inl (by simp [mRegPaused, mSys]))))⟩
      · rw [hExecL] at ho
        exact Or.inl ⟨out_R, c_R_end, c_exit, ho, hpcEx, by omega, by omega, htEnd, hqEnd,
          hPost, hFitsEnd, hRelEnd, hOutEq, hOB1, hOB2, by omega, by omega,
          hTcEx, hMOutEx, hPrEx, hCapEx 1⟩
      · rw [hExecAb] at ho
        exact Or.inr ⟨c_ab, ho, hpcAb, htAb, by omega, hTcAb, hMAb, hRAb⟩
      · simp only [supportAnsAt, hSimL, support_bind, Set.mem_iUnion] at ho
        obtain ⟨ans, _, hoA⟩ := ho
        obtain ⟨hH', hFits', hRel', hpc', ⟨htLt, htLe⟩, htL2, ⟨hqR', hqL'⟩,
          hTc, hMOut, hPr, hCapUpd⟩ := hBr ans
        have hqLe' : (nextR ⟨M.castAns q_R ans.1, (M.shortAns_iff q_R ans.1).1 ans.2⟩).queries ≤ Q_R := by
          cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.1
        have h1Ne : (1 : Fin 4) ≠ M.rClsOf q_R := by
          rw [M.cls_zero_of_primOnly rfl q_R]; decide
        have hC1Next : (nextL ans).data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) := by
          rw [hCapUpd 1]; simp [h1Ne]
        rcases rPhase_halts_sim_mp1 M hw hBanksFit hSR_fit htLim hLeavesPow hSlice hProg hSubProg
            hH' hFits' hRel' hpc' (by omega) o hoA with
          ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, htM, hqM, htEnd, hqEnd, hPost, hFE, hRE, hOEq,
            hOB1, hOB2, htEx2, hQEx, hTcEx, hMEx, hPEx, hC1⟩ |
          ⟨c_ab, hoAb, hpcAb, htAb, hqAb, hTcAb, hMAb, hRAb⟩
        · exact Or.inl ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, by omega, by omega, htEnd, hqEnd,
            hPost, hFE, hRE, hOEq, hOB1, hOB2, by omega, by omega,
            fun x hx => by
              rcases Finset.mem_union.1 (hTcEx hx) with hx1 | hx2
              · exact hTc hx1
              · exact Finset.mem_union_right _ hx2,
            fun a ha => (hMEx a ha).trans (hMOut a ha),
            fun rg hP => (hPEx rg hP).trans (hPr rg hP),
            hC1.trans hC1Next⟩
        · exact Or.inr ⟨c_ab, hoAb, hpcAb, htAb, by omega,
            fun x hx => by
              rcases Finset.mem_union.1 (hTcAb hx) with hx1 | hx2
              · exact hTc hx1
              · exact Finset.mem_union_right _ hx2,
            fun a ha => (hMAb a ha).trans (hMOut a ha),
            fun rg hrg => (hRAb rg hrg).trans (hPr rg (by
              rcases hrg with h | rfl
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inl (by simp [mRegPaused, mSys]))))⟩

/-- Transfer `IsQueryBoundP g_B (isMPrim) c_exec` along `eqOnAnsAt` onto
`simulateQ (restrictAnsAt ...) (ramExec w p_B T_exec c_B0)` so `p_B`'s `.shifted` `MPrim` query
budget is bounded by `c_exec` even when `cAdvK > c_exec`. -/
theorem ramExec_isQueryBoundP_mprim_of_eqOnAnsAt {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {S : Setup} {ℓ w n T_exec c_exec r_B : ℕ}
    {p_B : RAMProgram r_B} {dBOut : Bool}
    {g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    {c_B0 : RAMCfg r_B}
    (hLoadB0 : ramLoad w (RAMSnapshot.empty r_B) (BitCodec.encode ()) = some c_B0)
    (hQ_mp : IsQueryBoundP g_B (fun q => q matches .inr (.inl _)) c_exec)
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
      (evalOracleRAM w RAMMacros.none p_B dBOut T_exec ()) g_B) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec c_B0))
      (fun q => q matches .inr (.inl _))
      c_exec := by
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
    ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)
  have hRestG : ∀ {α : Type} (Z : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) (m : ℕ),
      IsQueryBoundP Z (fun q => q matches .inr (.inl _)) m →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB) Z)
        (fun q => q matches .inr (.inl _)) m := by
    intro α Z
    induction Z using OracleComp.inductionOn with
    | pure _ => intros; trivial
    | query_bind t mx ih =>
        intro m hZ
        rw [OracleComp.isQueryBoundP_query_bind_iff] at hZ
        rw [simulateQ_bind, simulateQ_spec_query]
        rcases t with u | (mpq | kq)
        · dsimp only [restrictAnsAt]
          change IsQueryBoundP
            (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) (.inl u)) >>=
              fun v => simulateQ (restrictAnsAt ansB) (mx v)) _ m
          rw [OracleComp.isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by intro h; cases h), fun v => ih v m (by simpa using hZ.2 v)⟩
        · dsimp only [restrictAnsAt]
          rw [bind_map_left]
          change IsQueryBoundP
            (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) (.inr (.inl mpq))) >>=
              fun a => simulateQ (restrictAnsAt ansB) (mx a.1)) _ m
          rw [OracleComp.isQueryBoundP_query_bind_iff]
          have hPos : 0 < m := hZ.1.resolve_left (by intro h; exact h rfl)
          exact ⟨Or.inr hPos, fun a => ih a.1 (m - 1) (by simpa using hZ.2 a.1)⟩
        · dsimp only [restrictAnsAt]
          rw [bind_map_left]
          change IsQueryBoundP
            (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) (.inr (.inr kq))) >>=
              fun a => simulateQ (restrictAnsAt ansB) (mx a.1)) _ m
          rw [OracleComp.isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by intro h; cases h), fun r => ih r.1 m (by simpa using hZ.2 r.1)⟩
  have hcB0_time : c_B0.time = 0 := by
    unfold ramLoad at hLoadB0; dsimp only at hLoadB0; split_ifs at hLoadB0
    cases hLoadB0; rfl
  have hEvalEq : evalOracleRAM (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B dBOut
      T_exec () =
      (fun o : Option (List Bool × RAMCfg r_B) =>
        match o with | some (out, _) => decodeOrDefault dBOut out | none => dBOut) <$>
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec c_B0 := by
    unfold evalOracleRAM MainSecurity.ramRunPhase ramExec
    rw [hLoadB0, hcB0_time, Nat.sub_zero]
    simp only [map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_
    cases o with
    | none => rfl
    | some oc =>
        dsimp only [Function.comp_apply, decodeOrDefault]
        rcases BitCodec.decode (α := Bool) oc.1 with _ | ⟨_, _⟩ <;> rfl
  have hMapQ : IsQueryBoundP (simulateQ (restrictAnsAt ansB)
      (evalOracleRAM w RAMMacros.none p_B dBOut T_exec ()))
      (fun q => q matches .inr (.inl _)) c_exec := by
    unfold eqOnAnsAt at hEqB
    rw [show ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n) = ansB from rfl] at hEqB
    rw [hEqB]
    exact hRestG g_B c_exec hQ_mp
  rw [hEvalEq, simulateQ_map] at hMapQ
  exact (isQueryBoundP_map_iff _ _ _ _).1 hMapQ

/-- `32 ×` scaled Stage-1 `p_B`-loop time potential (`tLim = T_H - 7`). -/
@[expose] def remSteps2 (useUnif : Bool) (tUnif : ℕ) (stepMax : Fin 2 → ℕ)
    (remQF r0 r1 : ℕ) : ℕ :=
  if useUnif then remQF * tUnif else r0 * stepMax 0 + r1 * stepMax 1

@[expose] def remQs2 (useUnif : Bool) (qKind : Fin 2 → ℕ) (remQF r0 r1 : ℕ) : ℕ :=
  if useUnif then remQF * max (qKind 0) (qKind 1) else r0 * qKind 0 + r1 * qKind 1

theorem remSteps2_dec {useUnif : Bool} {tUnif : ℕ} {stepMax : Fin 2 → ℕ}
    {remQF r0 r1 tGq : ℕ} {k : Fin 2}
    (hQF : 1 ≤ remQF) (hRk : 1 ≤ (if k = 1 then r1 else r0))
    (htU : useUnif = true → tGq ≤ tUnif)
    (htS : useUnif = false → tGq ≤ stepMax k) :
    tGq + remSteps2 useUnif tUnif stepMax (remQF - 1)
      (if k = 1 then r0 else r0 - 1) (if k = 1 then r1 - 1 else r1) ≤
      remSteps2 useUnif tUnif stepMax remQF r0 r1 := by
  have hkOr : k = 0 ∨ k = 1 := by
    rcases k with ⟨_ | ⟨_ | _⟩, hk⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  cases useUnif
  · have hLe := htS rfl
    dsimp [remSteps2]
    rcases hkOr with rfl | rfl
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [h01, ↓reduceIte] at hRk ⊢
      have hMul : r0 * stepMax 0 = stepMax 0 + (r0 - 1) * stepMax 0 := by
        obtain ⟨m, rfl⟩ : ∃ m, r0 = m + 1 := ⟨r0 - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.succ_mul]; omega
      omega
    · simp only [↓reduceIte] at hRk ⊢
      have hMul : r1 * stepMax 1 = stepMax 1 + (r1 - 1) * stepMax 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, r1 = m + 1 := ⟨r1 - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.succ_mul]; omega
      omega
  · have hLe := htU rfl
    dsimp [remSteps2]
    have hMul : remQF * tUnif = tUnif + (remQF - 1) * tUnif := by
      obtain ⟨m, rfl⟩ : ∃ m, remQF = m + 1 := ⟨remQF - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.succ_mul]; omega
    omega

theorem remQs2_dec {useUnif : Bool} {qKind : Fin 2 → ℕ}
    {remQF r0 r1 : ℕ} {k : Fin 2}
    (hQF : 1 ≤ remQF) (hRk : 1 ≤ (if k = 1 then r1 else r0)) :
    qKind k + remQs2 useUnif qKind (remQF - 1)
      (if k = 1 then r0 else r0 - 1) (if k = 1 then r1 - 1 else r1) ≤
      remQs2 useUnif qKind remQF r0 r1 := by
  have hkOr : k = 0 ∨ k = 1 := by
    rcases k with ⟨_ | ⟨_ | _⟩, hk⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  cases useUnif
  · dsimp [remQs2]
    rcases hkOr with rfl | rfl
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [h01, ↓reduceIte] at hRk ⊢
      have hMul : r0 * qKind 0 = qKind 0 + (r0 - 1) * qKind 0 := by
        obtain ⟨m, rfl⟩ : ∃ m, r0 = m + 1 := ⟨r0 - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.succ_mul]; omega
      omega
    · simp only [↓reduceIte] at hRk ⊢
      have hMul : r1 * qKind 1 = qKind 1 + (r1 - 1) * qKind 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, r1 = m + 1 := ⟨r1 - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.succ_mul]; omega
      omega
  · dsimp [remQs2]
    have hMax : qKind k ≤ max (qKind 0) (qKind 1) := by
      rcases hkOr with rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    have hMul : remQF * max (qKind 0) (qKind 1) =
        max (qKind 0) (qKind 1) + (remQF - 1) * max (qKind 0) (qKind 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, remQF = m + 1 := ⟨remQF - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.succ_mul]; omega
    omega

theorem stepFuel_bounds_2 {S : Setup} (tStep : ℕ) (tStepK : List ℕ) (w n : ℕ)
    (hLen2 : tStepK.length = 2) (kq : KeyIndQuery S)
    (hKq : (BitCodec.encode kq).length ≤ n) :
    stepFuel w tStep tStepK (keyIndGame S) kq ≤ tStep ∧
    stepFuel w tStep tStepK (keyIndGame S) kq ≤
      tStepK.getD (keyIndQueryKind kq).val 0 + ramKindIO w n := by
  refine ⟨?_, ?_⟩
  · unfold stepFuel
    rcases tStepK with _ | ⟨_, _⟩
    · exact le_rfl
    · exact Nat.min_le_left _ _
  · unfold stepFuel
    rcases hK : tStepK with _ | ⟨hd, tl⟩
    · rw [hK] at hLen2; simp at hLen2
    · refine le_trans (Nat.min_le_right _ _) ?_
      have hKindEq : (keyIndGame S).kind kq = (keyIndQueryKind kq).val := rfl
      have hLtLen : (keyIndQueryKind kq).val < (hd :: tl).length := by
        rw [← hK, hLen2]; exact (keyIndQueryKind kq).isLt
      have hGet? : (hd :: tl)[(keyIndQueryKind kq).val]? =
          some ((hd :: tl)[(keyIndQueryKind kq).val]'hLtLen) :=
        List.getElem?_eq_getElem hLtLen
      have hGetD : (hd :: tl).getD ((keyIndGame S).kind kq) tStep =
          (hd :: tl).getD (keyIndQueryKind kq).val 0 := by
        rw [hKindEq]; simp [List.getD, hGet?]
      have hEncEq : (keyIndGame S).encQ kq = BitCodec.encode kq := rfl
      have hDivLe : ((keyIndGame S).encQ kq).length / w ≤ n / w := by
        rw [hEncEq]; exact Nat.div_le_div_right hKq
      have hMulLe : runnerIOK * (((keyIndGame S).encQ kq).length / w + 1) ≤ ramKindIO w n := by
        unfold ramKindIO; exact Nat.mul_le_mul_left _ (by omega)
      omega

/-- `32 ×` scaled Stage-1 `p_B`-loop time potential (`tLim = T_H - 7`). -/
@[expose] def shcrTimePot1 {r_R r_B : ℕ} (useUnif : Bool) (R : TwoStageRAMTransducer)
    (stepMax : Fin 2 → ℕ) (qPreK : Fin 2 → ℕ) (qCD T_exec c_mp_rem W_rem n : ℕ)
    (c_B : RAMCfg r_B) (c_L : RAMCfg (mprimRegs r_R r_B)) : ℕ :=
  32 * c_L.time +
    32 * (T_exec - c_B.time + 36 * c_mp_rem + 12 * W_rem) +
    32 * (c_L.data.regs mRegQF * (64 * n + 720)) +
    314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax (c_L.data.regs mRegQF)
      (c_L.data.regs mRegRem0) (c_L.data.regs mRegRem1) + R.tCD) +
    2512 * (remQs2 useUnif qPreK (c_L.data.regs mRegQF)
      (c_L.data.regs mRegRem0) (c_L.data.regs mRegRem1) + qCD) +
    32 * (22 * n + 8000) + 640

/-- `32 ×` scaled Stage-2 `p_B`-loop time potential (`tLim = T_H - 7`). -/
@[expose] def shcrTimePot2 {r_R r_B : ℕ} (useUnif : Bool) (R : TwoStageRAMTransducer)
    (stepMax : Fin 2 → ℕ) (qPostK : Fin 2 → ℕ) (qFin T_exec c_mp_rem W_rem n : ℕ)
    (c_B : RAMCfg r_B) (c_L : RAMCfg (mprimRegs r_R r_B)) : ℕ :=
  32 * c_L.time +
    32 * (T_exec - c_B.time + 36 * c_mp_rem + 12 * W_rem) +
    32 * (c_L.data.regs mRegQF * (64 * n + 720)) +
    314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax (c_L.data.regs mRegQF)
      (c_L.data.regs mRegRem0) (c_L.data.regs mRegRem1) + R.tFin) +
    2512 * (remQs2 useUnif qPostK (c_L.data.regs mRegQF)
      (c_L.data.regs mRegRem0) (c_L.data.regs mRegRem1) + qFin) +
    32 * (22 * n + 10000) + 640

/-- Unified Stage-1 & Stage-2 entry step-budget bound from `pqxdhTimeH_budget_bound` +
`Res2ForAbstract.budgetAndChain`. -/
theorem shcr_entry_budget (S : Setup) (b : QueryBudget)
    (q_off T_ki T_exec c_exec W_exec w n : ℕ)
    (R : TwoStageRAMTransducer)
    (T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (_hnMin : ramWireMin ≤ n) (_hnMax : n ≤ ramWireMax)
    (hSlack : T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki)
    (hTu : 2 * T_unif +
      16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      pqxdhRAMTime S b (keyIndNIO n))
    (hTs : 2 * T_split +
      16 * (qInit + (keyIndKindCounts b) 0 * max (qPreK 0) (qPostK 0) +
        (keyIndKindCounts b) 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      pqxdhRAMTimeSplit S b q_off (keyIndNIO n))
    (hTimeU : RAMTwoStageTotalTime R b.q_total T_unif)
    (hKindB : RAMKindBudget2 R w n 2 (keyIndKindCounts b) T_split)
    {tBoot cMp0 qf0 r00 r10 : ℕ}
    (htBoot : tBoot ≤ 20000)
    (hcMp : cMp0 ≤ c_exec)
    (hQF : qf0 ≤ b.q_total)
    (hR0 : r00 ≤ (keyIndKindCounts b) 0)
    (hR1 : r10 ≤ (keyIndKindCounts b) 1) :
    let nIO := keyIndNIO n
    let T_H := pqxdhTimeH S b q_off T_ki nIO
    let useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off)
    let stepMax : Fin 2 → ℕ :=
      if useUnif then fun _ => max R.tPre R.tPost
      else fun k => max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n
    7 ≤ T_H ∧
    (32 * tBoot + 314 * R.tInit + 2512 * qInit + 32 +
      32 * (T_exec + 36 * cMp0 + 12 * W_exec) +
      32 * (qf0 * (64 * n + 720)) +
      314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax qf0 r00 r10 + R.tCD) +
      2512 * (remQs2 useUnif qPreK qf0 r00 r10 + qCD) +
      32 * (22 * n + 8000) + 640 ≤ 32 * (T_H - 7)) ∧
    (32 * tBoot + 314 * R.tRes + 2512 * qRes + 32 * (42 * n + 620) +
      32 * (T_exec + 36 * cMp0 + 12 * W_exec) +
      32 * (qf0 * (64 * n + 720)) +
      314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax qf0 r00 r10 + R.tFin) +
      2512 * (remQs2 useUnif qPostK qf0 r00 r10 + qFin) +
      32 * (22 * n + 10000) + 640 ≤ 32 * (T_H - 7)) := by
  dsimp only
  have hnIO18 : 2 ^ 18 ≤ keyIndNIO n := by
    change 2 ^ 18 ≤ n + 2 ^ 18; omega
  have hTH_ge7_0 : 7 ≤ pqxdhTimeH S b q_off T_ki (keyIndNIO n) := by
    unfold pqxdhTimeH; dsimp only; unfold ramTime ramTime0; omega
  obtain ⟨hTkiLe, hBud⟩ := pqxdhTimeH_budget_bound S b q_off T_ki (keyIndNIO n) hnIO18
  have hnIO_num : n + 262144 = keyIndNIO n := rfl
  clear _hnMin _hnMax hnIO18
  generalize hNIO_def : keyIndNIO n = nIO at hTu hTs hTH_ge7_0 hTkiLe hBud hnIO_num ⊢
  generalize hTH_def : pqxdhTimeH S b q_off T_ki nIO = T_H at hTH_ge7_0 hTkiLe hBud ⊢
  set c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off)
  set rt := ramTime c b.q_total nIO
  set useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off)
  set stepMax : Fin 2 → ℕ :=
    if useUnif then fun _ => max R.tPre R.tPost
    else fun k => max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n
  have h157 :
      (314 * R.tInit + 2512 * qInit +
        314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax qf0 r00 r10 + R.tCD) +
        2512 * (remQs2 useUnif qPreK qf0 r00 r10 + qCD) ≤ 157 * rt) ∧
      (314 * R.tRes + 2512 * qRes +
        314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax qf0 r00 r10 + R.tFin) +
        2512 * (remQs2 useUnif qPostK qf0 r00 r10 + qFin) ≤ 157 * rt) := by
    unfold RAMTwoStageTotalTime at hTimeU
    by_cases hCmp : stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off
    · have hU : useUnif = true := decide_eq_true hCmp
      have hcEq : c = stepCostBudgetRAM S b := Nat.min_eq_left hCmp
      have hRtEq : rt = pqxdhRAMTime S b nIO := by unfold rt pqxdhRAMTime; rw [hcEq]
      rw [hU, hRtEq]; dsimp [remSteps2, remQs2]
      have hM1 : qf0 * max R.tPre R.tPost ≤ b.q_total * max R.tPre R.tPost :=
        Nat.mul_le_mul_right _ hQF
      have hM2 : qf0 * max (qPreK 0) (qPreK 1) ≤ b.q_total * max (qPreK 0) (qPreK 1) :=
        Nat.mul_le_mul_right _ hQF
      have hM3 : qf0 * max (qPostK 0) (qPostK 1) ≤ b.q_total * max (qPostK 0) (qPostK 1) :=
        Nat.mul_le_mul_right _ hQF
      exact ⟨by omega, by omega⟩
    · have hU : useUnif = false := decide_eq_false hCmp
      have hcEq : c = stepCostBudgetSplitRAM S b q_off := Nat.min_eq_right (Nat.le_of_not_le hCmp)
      have hRtEq : rt = pqxdhRAMTimeSplit S b q_off nIO := by
        unfold rt pqxdhRAMTimeSplit; rw [hcEq]
      obtain ⟨_, _, hKindSum⟩ := hKindB
      rw [Fin.sum_univ_two] at hKindSum
      simp only [Fin.val_zero, Fin.val_one] at hKindSum
      rw [hU, hRtEq]; dsimp [remSteps2, remQs2, stepMax]
      simp only [hU, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one]
      have hM0 : r00 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w n) ≤
          (keyIndKindCounts b) 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w n) :=
        Nat.mul_le_mul_right _ hR0
      have hM1 : r10 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w n) ≤
          (keyIndKindCounts b) 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w n) :=
        Nat.mul_le_mul_right _ hR1
      have hP0 : r00 * qPreK 0 ≤ (keyIndKindCounts b) 0 * max (qPreK 0) (qPostK 0) :=
        Nat.mul_le_mul hR0 (Nat.le_max_left _ _)
      have hP1 : r10 * qPreK 1 ≤ (keyIndKindCounts b) 1 * max (qPreK 1) (qPostK 1) :=
        Nat.mul_le_mul hR1 (Nat.le_max_left _ _)
      have hQ0 : r00 * qPostK 0 ≤ (keyIndKindCounts b) 0 * max (qPreK 0) (qPostK 0) :=
        Nat.mul_le_mul hR0 (Nat.le_max_right _ _)
      have hQ1 : r10 * qPostK 1 ≤ (keyIndKindCounts b) 1 * max (qPreK 1) (qPostK 1) :=
        Nat.mul_le_mul hR1 (Nat.le_max_right _ _)
      exact ⟨by omega, by omega⟩
  have hUSplit : (b.q_total + 1) * (nIO + 1) = b.q_total * (nIO + 1) + (nIO + 1) :=
    Nat.succ_mul b.q_total (nIO + 1)
  have hQFIo : 32 * (qf0 * (64 * n + 720)) ≤ 2048 * (b.q_total * (nIO + 1)) := by
    have h1 : qf0 * (64 * n + 720) ≤ b.q_total * (64 * n + 720) := Nat.mul_le_mul_right _ hQF
    have h3 : 32 * (64 * n + 720) ≤ 2048 * (nIO + 1) := by linarith [hnIO_num]
    have h2 : b.q_total * (32 * (64 * n + 720)) ≤ b.q_total * (2048 * (nIO + 1)) :=
      Nat.mul_le_mul_left _ h3
    linarith
  have hConstIo :
      32 * tBoot + 32 * (42 * n + 620) + 32 * (22 * n + 10000) + 640 + 224 ≤
        2048 * (nIO + 1) := by linarith [htBoot, hnIO_num]
  have hBPart : 32 * (T_exec + 36 * cMp0 + 12 * W_exec) ≤ 32 * T_ki := by linarith [hSlack, hcMp]
  have hSubT : 32 * T_ki + 32 * (T_H - T_ki) = 32 * (T_H - 7) + 224 := by
    clear! c rt useUnif stepMax hTu hTs hTimeU hKindB
    omega
  rw [hUSplit] at hBud
  obtain ⟨h157_1, h157_2⟩ := h157
  dsimp only [stepMax] at h157_1 h157_2
  exact ⟨hTH_ge7_0, by linarith, by linarith⟩

/-! ## §2. Glue Segment Execution Lemmas -/

/-- Persistent system-register and memory-bound invariant for `mprimShcrProg1` / `mprimShcrProg2`. -/
structure ShcrSysInv {r_R r_B : ℕ} (P : MPrimShcrParams)
    (d : RAMData (mprimRegs r_R r_B)) : Prop where
  rBank        : RBankInv P.w P.bankSz d
  regStageBI   : d.regs mRegStageBI = P.stageBIn
  regStageBO   : d.regs mRegStageBO = P.stageBOut
  regSaveQBase : d.regs mRegSaveQBase = P.saveQBase
  regSaveIn2   : d.regs mRegSaveIn2Base = P.saveIn2Base
  caps_fit     : ∀ cls : Fin 4, d.regs (mCapReg cls) < 2 ^ P.w

theorem ShcrSysInv.toRPhaseInv {r_R r_B : ℕ} {P : MPrimShcrParams}
    {c_R : RAMCfg r_R} {c_L : RAMCfg (mprimRegs r_R r_B)}
    (hSys : ShcrSysInv P c_L.data)
    (hRegs : ∀ i : Fin r_R, c_L.data.regs (mEmbR i) = c_R.data.regs i)
    (hMem : ∀ j < P.bankSz, c_L.data.mem (4 * P.bankSz + j) = c_R.data.mem j) :
    RPhaseInv P.w P.bankSz c_R c_L :=
  ⟨hSys.rBank, hSys.caps_fit, hRegs, hMem⟩

theorem ShcrSysInv.toAdvPhaseInv {r_R r_B : ℕ} {P : MPrimShcrParams}
    {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs r_R r_B)}
    (hSys : ShcrSysInv P c_L.data)
    (hRegs : ∀ j : Fin r_B, c_L.data.regs (mEmbB j) = c_B.data.regs j)
    (hMem : ∀ a < 4 * P.bankSz, c_L.data.mem a = c_B.data.mem a) :
    AdvPhaseInv .shifted P.w P.bankSz c_B c_L :=
  ⟨hSys.rBank.shiftInv, hSys.rBank.memFit, hSys.regStageBI, hSys.regStageBO,
   hSys.caps_fit 1, hRegs, hMem⟩

@[expose] def IsSysInvReg {r_R r_B : ℕ} (rg : Fin (mprimRegs r_R r_B)) : Prop :=
  rg.val ∈ ([4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 29, 30, 45, 46] : List ℕ) ∨
  (48 ≤ rg.val ∧ rg.val < 304)

theorem shcrSysInv_of_sysRegsEq {r_R r_B : ℕ} {P : MPrimShcrParams}
    {d d' : RAMData (mprimRegs r_R r_B)}
    (h : ShcrSysInv P d)
    (hMemFit : ∀ x, d'.mem x < 2 ^ P.w)
    (hEq : ∀ rg : Fin (mprimRegs r_R r_B), IsSysInvReg rg → d'.regs rg = d.regs rg) :
    ShcrSysInv P d' := by
  have hShift : ShiftConstInv P.w d' := by
    obtain ⟨i0, i1, iM, iW, iH, iWi, iC⟩ := h.rBank.shiftInv
    refine ⟨(hEq mRegZero (Or.inl (by simp [mSys]))).trans i0,
      (hEq mRegOne (Or.inl (by simp [mSys]))).trans i1,
      (hEq mRegMask (Or.inl (by simp [mSys]))).trans iM,
      (hEq mRegWSub1 (Or.inl (by simp [mSys]))).trans iW,
      (hEq mRegHiBit (Or.inl (by simp [mSys]))).trans iH,
      (hEq mRegWidth (Or.inl (by simp [mSys]))).trans iWi,
      fun kv => (hEq (mRegConst kv.val kv.isLt)
        (Or.inr ⟨by simp [mRegConst, mSys], by simp [mRegConst, mSys]; omega⟩)).trans (iC kv)⟩
  have hBank' : RBankInv P.w P.bankSz d' :=
    rBankInv_preserve_regs h.rBank hShift hMemFit fun rg hrg => by
      rcases List.mem_cons.1 hrg with rfl | hrg
      · exact hEq mRegBank (Or.inl (by simp [mSys]))
      · rcases List.mem_cons.1 hrg with rfl | hrg
        · exact hEq mRegBankSz (Or.inl (by simp [mSys]))
        · rcases List.mem_cons.1 hrg with rfl | hrg
          · exact hEq mRegStageRI (Or.inl (by simp [mSys]))
          · rcases List.mem_cons.1 hrg with rfl | hrg
            · exact hEq mRegStageRO (Or.inl (by simp [mSys]))
            · nomatch hrg
  refine ⟨hBank',
    (hEq mRegStageBI (Or.inl (by simp [mSys]))).trans h.regStageBI,
    (hEq mRegStageBO (Or.inl (by simp [mSys]))).trans h.regStageBO,
    (hEq mRegSaveQBase (Or.inl (by simp [mSys]))).trans h.regSaveQBase,
    (hEq mRegSaveIn2Base (Or.inl (by simp [mSys]))).trans h.regSaveIn2,
    fun cls => ?_⟩
  have hClsIn : IsSysInvReg (mCapReg (r_R := r_R) (r_B := r_B) cls) := by
    rcases cls with ⟨_ | ⟨_ | ⟨_ | ⟨_ | _⟩⟩⟩, hlt⟩
    · exact Or.inl (by simp [mCapReg, mSys])
    · exact Or.inl (by simp [mCapReg, mSys])
    · exact Or.inl (by simp [mCapReg, mSys])
    · exact Or.inl (by simp [mCapReg, mSys])
    · omega
  rw [hEq _ hClsIn]
  exact h.caps_fit cls

theorem shcrSysInv_of_rExit {r_R r_B : ℕ} {P : MPrimShcrParams}
    {c_R_end : RAMCfg r_R} {c_L c_exit : RAMCfg (mprimRegs r_R r_B)}
    (hSys : ShcrSysInv P c_L.data)
    (hRelEnd : RPhaseInv P.w P.bankSz c_R_end c_exit)
    (hPr : ∀ rg, RPreservedReg rg → c_exit.data.regs rg = c_L.data.regs rg) :
    ShcrSysInv P c_exit.data where
  rBank        := hRelEnd.bank
  regStageBI   := (hPr mRegStageBI (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩))).trans hSys.regStageBI
  regStageBO   := (hPr mRegStageBO (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩))).trans hSys.regStageBO
  regSaveQBase := (hPr mRegSaveQBase (Or.inr (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩)))).trans hSys.regSaveQBase
  regSaveIn2   := (hPr mRegSaveIn2Base (Or.inr (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩)))).trans hSys.regSaveIn2
  caps_fit     := hRelEnd.caps_fit

theorem shcrSysInv_of_advStep {r_R r_B : ℕ} {P : MPrimShcrParams}
    {c_B' : RAMCfg r_B} {c_L c_L' : RAMCfg (mprimRegs r_R r_B)}
    (hSys : ShcrSysInv P c_L.data)
    (hRel' : AdvPhaseInv .shifted P.w P.bankSz c_B' c_L')
    (hPr : ∀ rg, AdvPreservedReg .shifted rg → c_L'.data.regs rg = c_L.data.regs rg) :
    ShcrSysInv P c_L'.data where
  rBank := rBankInv_preserve_regs hSys.rBank hRel'.shiftInv hRel'.memFit fun rg hrg => by
    rcases List.mem_cons.1 hrg with rfl | hrg
    · exact hPr mRegBank (Or.inl (Or.inl (by simp [mSys])))
    · rcases List.mem_cons.1 hrg with rfl | hrg
      · exact hPr mRegBankSz (Or.inl (Or.inr (Or.inl (by simp [mSys]))))
      · rcases List.mem_cons.1 hrg with rfl | hrg
        · exact hPr mRegStageRI (Or.inl (Or.inr (Or.inr (Or.inl (by simp [mSys])))))
        · rcases List.mem_cons.1 hrg with rfl | hrg
          · exact hPr mRegStageRO (Or.inl (Or.inr (Or.inr (Or.inr (by simp [mSys])))))
          · nomatch hrg
  regStageBI   := hRel'.stageBI_eq
  regStageBO   := hRel'.stageBO_eq
  regSaveQBase := (hPr mRegSaveQBase (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩))).trans hSys.regSaveQBase
  regSaveIn2   := (hPr mRegSaveIn2Base (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩))).trans hSys.regSaveIn2
  caps_fit cls := by
    by_cases h1 : cls = 1
    · subst h1; exact hRel'.capFit
    · rw [hPr (mCapReg cls) (Or.inr (Or.inr (Or.inr ⟨cls, h1, rfl⟩)))]
      exact hSys.caps_fit cls

@[simp] private theorem mSys_mk_eq_iff {r_R r_B k1 k2 : ℕ} {h1 : k1 < 304} {h2 : k2 < 304} :
    mSys (r_R := r_R) (r_B := r_B) k1 h1 = mSys k2 h2 ↔ k1 = k2 := by
  simp [mSys, Fin.ext_iff]

@[simp] private theorem mCapReg_eq_mSys_iff {r_R r_B : ℕ} {cls : Fin 4} {k : ℕ} {hk : k < 304} :
    mCapReg (r_R := r_R) (r_B := r_B) cls = mSys k hk ↔ 16 + cls.val = k := by
  simp [mCapReg, mSys, Fin.ext_iff]

@[simp] private theorem mSys_eq_mCapReg_iff {r_R r_B : ℕ} {cls : Fin 4} {k : ℕ} {hk : k < 304} :
    mSys (r_R := r_R) (r_B := r_B) k hk = mCapReg cls ↔ k = 16 + cls.val := by
  simp [mCapReg, mSys, Fin.ext_iff]

@[simp] private theorem mCapReg_eq_mCapReg_iff {r_R r_B : ℕ} {c1 c2 : Fin 4} :
    mCapReg (r_R := r_R) (r_B := r_B) c1 = mCapReg c2 ↔ c1 = c2 := by
  simp [mCapReg, mSys, Fin.ext_iff]

@[simp] private theorem mEmbR_ne_mCapReg {r_R r_B : ℕ} (i : Fin r_R) (cls : Fin 4) :
    mEmbR (r_B := r_B) i ≠ mCapReg cls := by
  simp [mEmbR, mCapReg, mSys, Fin.ext_iff]; omega

@[simp] private theorem mCapReg_ne_mEmbR {r_R r_B : ℕ} (cls : Fin 4) (i : Fin r_R) :
    mCapReg (r_B := r_B) cls ≠ mEmbR i :=
  (mEmbR_ne_mCapReg i cls).symm

@[simp] private theorem mEmbB_ne_mCapReg {r_R r_B : ℕ} (j : Fin r_B) (cls : Fin 4) :
    mEmbB (r_R := r_R) j ≠ mCapReg cls := by
  simp [mEmbB, mCapReg, mSys, Fin.ext_iff]; omega

@[simp] private theorem mCapReg_ne_mEmbB {r_R r_B : ℕ} (cls : Fin 4) (j : Fin r_B) :
    mCapReg (r_R := r_R) cls ≠ mEmbB j :=
  (mEmbB_ne_mCapReg j cls).symm

@[simp] private theorem mEmbR_ne_mSys {r_R r_B : ℕ} (i : Fin r_R) {k : ℕ} (hk : k < 304) :
    mEmbR (r_B := r_B) i ≠ mSys k hk :=
  (mSys_ne_embR k hk i).symm

@[simp] private theorem mSys_ne_mEmbR {r_R r_B : ℕ} {k : ℕ} (hk : k < 304) (i : Fin r_R) :
    mSys (r_B := r_B) k hk ≠ mEmbR i :=
  mSys_ne_embR k hk i

@[simp] private theorem mEmbB_ne_mSys {r_R r_B : ℕ} (j : Fin r_B) {k : ℕ} (hk : k < 304) :
    mEmbB (r_R := r_R) j ≠ mSys k hk :=
  (mSys_ne_embB k hk j).symm

@[simp] private theorem mSys_ne_mEmbB {r_R r_B : ℕ} {k : ℕ} (hk : k < 304) (j : Fin r_B) :
    mSys (r_R := r_R) k hk ≠ mEmbB j :=
  mSys_ne_embB k hk j

private theorem reg_ne_of_not_mem {r_R r_B : ℕ} {rg a : Fin (mprimRegs r_R r_B)} {s : List ℕ}
    (hNot : rg.val ∉ s) (hIn : a.val ∈ s) : rg ≠ a :=
  fun e => hNot (congrArg Fin.val e ▸ hIn)

private theorem unpackWords_zero_replicate {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (addr k : ℕ)
    (hkw : k ≤ w) (hm : mem addr = 0) :
    unpackWords w mem addr k = List.replicate k false := by
  apply List.ext_getElem
  · rw [unpackWords_length hw, List.length_replicate]
  · intro i h1 _
    have hi : i < k := by rw [unpackWords_length hw] at h1; exact h1
    rw [unpackWords_getElem hw mem addr k i hi, List.getElem_replicate,
        Nat.div_eq_of_lt (by omega), Nat.add_zero, hm, Nat.zero_testBit]

private theorem shcrSysInv_of_straightExec {r_R r_B : ℕ} {P : MPrimShcrParams}
    {code : RAMProgram (mprimRegs r_R r_B)} {c : RAMCfg (mprimRegs r_R r_B)}
    (hSys : ShcrSysInv P c.data) (hSafe : StraightSafe P.w code c)
    (hMem : ∀ x, (straightExec code c).data.mem x < 2 ^ P.w)
    (hNoSys : ∀ rg, IsSysInvReg rg → rg ∉ writtenRegs code) :
    ShcrSysInv P (straightExec code c).data :=
  shcrSysInv_of_sysRegsEq hSys hMem fun rg hrg =>
    straightExec_reg_of_not_mem hSafe (hNoSys rg hrg)

private theorem shortAnsAt_clamp_eff {S : Setup} {n : ℕ} {kq : KeyIndQuery S} {respBits : List Bool}
    (hn2 : 2 ≤ n) (hRespCanon : respBits = BitCodec.encode (decodeOrDefault KeyIndResponse.noneResp respBits)) :
    ShortAnsAt (keyIndSpec S) (fun _ => n) kq
      (if n < respBits.length then KeyIndResponse.noneResp
       else decodeOrDefault KeyIndResponse.noneResp respBits) := by
  unfold ShortAnsAt
  split_ifs with hGt
  · change (BitCodec.encode kq ++ BitCodec.encode KeyIndResponse.noneResp).length ≤
      (BitCodec.encode kq).length + n
    rw [List.length_append, encode_noneResp_eq]; simp; omega
  · change (BitCodec.encode kq ++ BitCodec.encode (decodeOrDefault KeyIndResponse.noneResp respBits)).length ≤
      (BitCodec.encode kq).length + n
    rw [List.length_append, ← hRespCanon]; omega

/-- Execute `shcrAbortCode abortSlot` (`6` instructions, `7` time units) from **any** configuration
at `abortPC`, setting `mRegPaused = 3` and halting with `[false]` (`decode = some ([], [])`). -/
theorem exec_shcrAbortCode {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_B w maxTime abortSlot abortPC : ℕ} {p : RAMProgram (mprimRegs r_R r_B)}
    (hw : 8 ≤ w) (hSlot : abortSlot + 1 < 2 ^ w)
    (hProg : ProgAt p abortPC (shcrAbortCode abortSlot))
    (c : RAMCfg (mprimRegs r_R r_B)) (hpc : c.pc = abortPC) (htime : c.time + 7 ≤ maxTime) :
    ∃ c_end : RAMCfg (mprimRegs r_R r_B),
      ramExec (spec := spec) w p maxTime c = pure (some ([false], c_end)) ∧
      c_end.time = c.time + 7 ∧
      c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a ∈ c.touched ∨ a = abortSlot) ∧
      c_end.data.regs mRegPaused = 3 ∧
      BitCodec.decode (α := Bytes) [false] = some ([], []) := by
  have h256 : 256 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  let pre5 : RAMProgram (mprimRegs r_R r_B) :=
    [ .const mRegPaused 3, .const mRegAbortPtr abortSlot, .const mRegTmp 0,
      .store mRegAbortPtr mRegTmp, .const mRegTmp 1 ]
  have hSplit : ProgAt p abortPC (pre5 ++ [.halt mRegAbortPtr mRegTmp]) := hProg
  obtain ⟨hP5, hPH⟩ := ProgAt.split_append hSplit
  have hSafe : StraightSafe w pre5 c := by simp [pre5, StraightSafe, StraightSafe1, Fits]; omega
  set c5 := straightExec pre5 c
  have hEx5 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpc ▸ hP5) hSafe
    (by simp [pre5]; omega)
  have hpc5 : c5.pc = abortPC + 5 := by rw [straightExec_pc hSafe, hpc]; rfl
  have ht5 : c5.time = c.time + 5 := by rw [straightExec_time hSafe]; rfl
  have hq5 : c5.queries = c.queries := straightExec_queries hSafe
  have hPtr5 : c5.data.regs mRegAbortPtr = abortSlot := by
    simp [c5, pre5, straightExec, straightStep1, RAMData.set]
  have hLen5 : c5.data.regs mRegTmp = 1 := by
    simp [c5, pre5, straightExec, straightStep1, RAMData.set]
  have hMem5 : c5.data.mem abortSlot = 0 := by
    simp [c5, pre5, straightExec, straightStep1, RAMData.set]
  have hnw1 : wordsFor w 1 = 1 := wordsFor_one_of_le (by omega) (by omega) (by omega)
  have hUnp : unpackWords w c5.data.mem abortSlot 1 = [false] :=
    unpackWords_zero_replicate (by omega) c5.data.mem abortSlot 1 (by omega) hMem5
  let c_end : RAMCfg (mprimRegs r_R r_B) :=
    { c5 with time := c5.time + 1 + 1, touched := c5.touched ∪ Finset.Ico abortSlot (abortSlot + 1) }
  have hp5 : p[c5.pc]? = some (.halt mRegAbortPtr mRegTmp) := by
    rw [hpc5]; simpa [pre5] using hPH 0 (by simp)
  have s5 : ramExec (spec := spec) w p maxTime c5 = pure (some ([false], c_end)) := by
    refine ramExec_det_halt (c' := c_end) (out := [false]) (instr := .halt mRegAbortPtr mRegTmp)
      hp5 (by simp [ramInstrPreCost, hLen5, hnw1]; omega) ?_ (by dsimp [c_end]; omega)
    unfold ramStep; rw [hp5]; dsimp only; rw [hPtr5, hLen5, hnw1]
    have hFitEnd : Fits w (abortSlot + 1) := hSlot
    simp only [hFitEnd, ↓reduceIte, hUnp]; rfl
  refine ⟨c_end, hEx5.trans s5, by dsimp [c_end]; omega, hq5, ?_,
    by simp [c_end, c5, pre5, straightExec, straightStep1, RAMData.set], rfl⟩
  intro a ha
  simp only [c_end, c5, pre5, straightExec, straightStep1, RAMData.set, Function.update_self,
    Function.update_of_ne (mSys_ne (by decide) : mRegAbortPtr ≠ mRegTmp),
    Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha
  rcases ha with (rfl | hc) | hIco
  · exact Or.inr rfl
  · exact Or.inl hc
  · exact Or.inr (by omega)

private theorem exec_zeroFixedWordsLoop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_B w maxTime dstBase nWords basePC : ℕ} {p : RAMProgram (mprimRegs r_R r_B)}
    (hFit : dstBase + nWords < 2 ^ w)
    (hProg : ProgAt p basePC (zeroFixedWordsCode dstBase nWords basePC)) :
    ∀ (rem idx : ℕ) (c : RAMCfg (mprimRegs r_R r_B)),
      idx + rem = nWords →
      c.pc = basePC + 2 →
      c.data.regs mRegDst = dstBase + idx →
      c.data.regs mRegEnd = dstBase + nWords →
      c.data.regs mRegZero = 0 →
      c.data.regs mRegOne = 1 →
      c.time + (4 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg (mprimRegs r_R r_B),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 6 ∧
        c'.time ≤ c.time + (4 * rem + 1) ∧
        c'.queries = c.queries ∧
        (∀ a ∈ c'.touched, a ∈ c.touched ∨ (dstBase + idx ≤ a ∧ a < dstBase + nWords)) ∧
        (∀ a, c'.data.mem a = if dstBase + idx ≤ a ∧ a < dstBase + nWords then 0 else c.data.mem a) ∧
        (∀ rg, rg ≠ mRegDst → c'.data.regs rg = c.data.regs rg)
  | 0, idx, c, hSum, hpc, hDst, hEnd, _, _, ht => by
      have hIdxEq : idx = nWords := by omega
      subst hIdxEq
      have hp2 := hProg 2 (by simp)
      have s2 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c
        (hpc ▸ hp2) (by rw [hDst, hEnd]) (by omega)
      refine ⟨⟨basePC + 6, c.data, c.time + 1, c.queries, c.touched⟩,
        by simpa [hpc] using s2, rfl, by dsimp only; omega, rfl, fun a ha => Or.inl ha,
        fun a => by simp [show ¬(dstBase + idx ≤ a ∧ a < dstBase + idx) by omega],
        fun _ _ => rfl⟩
  | rem + 1, idx, c, hSum, hpc, hDst, hEnd, hZ, hO, ht => by
      let body3 : RAMProgram (mprimRegs r_R r_B) :=
        [ .branch (.eq mRegDst mRegEnd) (basePC + 6), .store mRegDst mRegZero,
          .bin .add mRegDst mRegDst mRegOne ]
      have hPB : ProgAt p (basePC + 2) body3 := fun i hi => by
        have h1 := hProg (2 + i) (by simp [body3] at hi; simp; omega)
        rcases i with _ | _ | _ | _ <;>
          first | simpa [body3, zeroFixedWordsCode, Nat.add_assoc] using h1 | (simp [body3] at hi; omega)
      have hSafe : StraightSafe w body3 c := by
        simp [body3, StraightSafe, StraightSafe1, straightStep1, RAMBinOp.eval, hDst, hEnd, hO, Fits]; omega
      set c3 := straightExec body3 c
      have hEx3 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpc ▸ hPB) hSafe
        (by simp [body3]; omega)
      let c4 : RAMCfg (mprimRegs r_R r_B) := ⟨basePC + 2, c3.data, c3.time + 1, c3.queries, c3.touched⟩
      have s5 : ramExec (spec := spec) w p maxTime c3 = ramExec (spec := spec) w p maxTime c4 := by
        simpa [c4, straightExec_pc hSafe, hpc, body3] using exec_jump c3
          (by rw [straightExec_pc hSafe, hpc]; simpa [body3, zeroFixedWordsCode, Nat.add_assoc] using hProg 5 (by simp))
          (by rw [straightExec_time hSafe]; simp [body3]; omega)
      have hReg3 : ∀ rg, rg ≠ mRegDst → c3.data.regs rg = c.data.regs rg := fun rg hne =>
        straightExec_reg_of_not_mem hSafe (by simp [body3, writtenRegs, writtenReg1, hne])
      obtain ⟨c', hEx, hpc', ht', hq', hTc', hM', hR'⟩ :=
        exec_zeroFixedWordsLoop (spec := spec) (w := w) (maxTime := maxTime) hFit hProg rem (idx + 1) c4
          (by omega) rfl
          (by simp [c4, c3, body3, straightExec, straightStep1, RAMData.set, RAMBinOp.eval, hDst, hO]; omega)
          (by dsimp [c4]; rw [hReg3 _ (by simp), hEnd])
          (by dsimp [c4]; rw [hReg3 _ (by simp), hZ])
          (by dsimp [c4]; rw [hReg3 _ (by simp), hO])
          (by dsimp [c4]; rw [straightExec_time hSafe]; simp [body3]; omega)
      have hMem3 : c3.data.mem = Function.update c.data.mem (dstBase + idx) 0 := by
        simp [c3, body3, straightExec, straightStep1, RAMData.set, hDst, hZ]
      refine ⟨c', hEx3.trans (s5.trans hEx), hpc',
        by dsimp [c4] at ht'; rw [straightExec_time hSafe] at ht'; simp [body3] at ht'; omega,
        hq'.trans (straightExec_queries hSafe), ?_, ?_,
        fun rg hne => (hR' rg hne).trans (hReg3 rg hne)⟩
      · intro a ha
        rcases hTc' a ha with ha4 | haI
        · simp only [c4, c3, body3, straightExec, straightStep1, RAMData.set, hDst, Finset.mem_insert] at ha4
          exact ha4.elim (fun h => Or.inr ⟨by omega, by omega⟩) Or.inl
        · exact Or.inr ⟨by omega, haI.2⟩
      · intro a; rw [hM' a]; dsimp [c4]; rw [hMem3]
        by_cases haEq : a = dstBase + idx
        · subst haEq; simp [show ¬(dstBase + (idx + 1) ≤ dstBase + idx) by omega,
            show dstBase + idx < dstBase + nWords by omega]
        · rw [Function.update_of_ne haEq]
          by_cases haIn : dstBase + (idx + 1) ≤ a ∧ a < dstBase + nWords
          · simp [haIn, show dstBase + idx ≤ a ∧ a < dstBase + nWords by omega]
          · simp [haIn, show ¬(dstBase + idx ≤ a ∧ a < dstBase + nWords) by omega]

/-- Execute `zeroFixedWordsCode dstBase nWords basePC` (`6` instructions, `≤ 4 * nWords + 3` steps). -/
theorem exec_zeroFixedWordsCode {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_B w maxTime dstBase nWords basePC : ℕ} {p : RAMProgram (mprimRegs r_R r_B)}
    (hFit : dstBase + nWords < 2 ^ w)
    (hProg : ProgAt p basePC (zeroFixedWordsCode dstBase nWords basePC))
    (c : RAMCfg (mprimRegs r_R r_B)) (hpc : c.pc = basePC)
    (hZ : c.data.regs mRegZero = 0) (hO : c.data.regs mRegOne = 1)
    (htime : c.time + (4 * nWords + 3) ≤ maxTime) :
    ∃ c' : RAMCfg (mprimRegs r_R r_B),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 6 ∧
      c'.time ≤ c.time + (4 * nWords + 3) ∧
      c'.queries = c.queries ∧
      (∀ a ∈ c'.touched, a ∈ c.touched ∨ (dstBase ≤ a ∧ a < dstBase + nWords)) ∧
      (∀ a, c'.data.mem a = if dstBase ≤ a ∧ a < dstBase + nWords then 0 else c.data.mem a) ∧
      (∀ rg, rg ≠ mRegDst → rg ≠ mRegEnd → c'.data.regs rg = c.data.regs rg) := by
  let init2 : RAMProgram (mprimRegs r_R r_B) := [.const mRegDst dstBase, .const mRegEnd (dstBase + nWords)]
  have hP2 : ProgAt p basePC init2 := fun i hi => by
    rcases i with _ | _ | _
    · simpa [init2, zeroFixedWordsCode] using hProg 0 (by simp)
    · simpa [init2, zeroFixedWordsCode] using hProg 1 (by simp)
    · simp [init2] at hi
  have hSafe : StraightSafe w init2 c := by simp [init2, StraightSafe, StraightSafe1, Fits]; omega
  set c2 := straightExec init2 c
  have hEx2 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpc ▸ hP2) hSafe
    (by simp [init2]; omega)
  obtain ⟨c', hEx, hpc', ht', hq', hTc', hM', hR'⟩ :=
    exec_zeroFixedWordsLoop (spec := spec) (w := w) (maxTime := maxTime) hFit hProg nWords 0 c2
      (by omega) (by rw [straightExec_pc hSafe, hpc]; rfl)
      (by simp [c2, init2, straightExec, straightStep1, RAMData.set])
      (by simp [c2, init2, straightExec, straightStep1, RAMData.set])
      ((straightExec_reg_of_not_mem hSafe (by simp [init2, writtenRegs, writtenReg1])).trans hZ)
      ((straightExec_reg_of_not_mem hSafe (by simp [init2, writtenRegs, writtenReg1])).trans hO)
      (by rw [straightExec_time hSafe]; simp [init2]; omega)
  refine ⟨c', hEx2.trans hEx, hpc', by rw [straightExec_time hSafe] at ht'; simp [init2] at ht'; omega,
    hq'.trans (straightExec_queries hSafe),
    fun a ha => by
      rcases hTc' a ha with ha2 | haI
      · rw [straightExec_touched_of_noMem hSafe rfl] at ha2; exact Or.inl ha2
      · exact Or.inr ⟨by omega, haI.2⟩,
    fun a => by rw [hM' a, straightExec_mem_of_noStore hSafe rfl]; simp,
    fun rg hneD hneE => (hR' rg hneD).trans
      (straightExec_reg_of_not_mem hSafe (by simp [init2, writtenRegs, writtenReg1, hneD, hneE]))⟩

/-- Execute `segBoot1` + `segPreInit1` (`0 .. 293`) in `≤ 11000` steps from `ramLoad` on `bs`
(`bs.length ≤ ramWireMin`), reaching `initPhase1PC` with `RPhaseInv` for `c_R0`, `ShcrSysInv`,
zeroed low banks `0 .. 4 * P.bankSz`, and initialized caps/counters. -/
theorem exec_segBoot1_preInit1 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {bs : List Bool} {c_L0 : RAMCfg (mprimRegs R.r r_B)}
    (hLay : ShcrLayoutOK P R p_B)
    (hbs : bs.length ≤ ramWireMin)
    (hLoadL : ramLoad P.w (RAMSnapshot.empty (mprimRegs R.r r_B)) bs = some c_L0)
    (hBoot : ProgAt p 0 (segBoot1 P))
    (hPreI : ProgAt p boot1DonePC (segPreInit1 P))
    (htime : 11000 ≤ maxTime) :
    ∃ (c_R0 : RAMCfg R.r) (c_out : RAMCfg (mprimRegs R.r r_B)),
      ramLoad P.w (RAMSnapshot.empty R.r) bs = some c_R0 ∧
      RAMDataFits P.w c_R0.data ∧
      ramExec (spec := spec) P.w p maxTime c_L0 = ramExec (spec := spec) P.w p maxTime c_out ∧
      c_out.pc = initPhase1PC ∧
      c_out.time ≤ 11000 ∧
      c_out.queries = 0 ∧
      (∀ a ∈ c_out.touched, a < 2 ^ P.w) ∧
      ShcrSysInv P c_out.data ∧
      RPhaseInv P.w P.bankSz c_R0 c_out ∧
      c_out.data.regs (mCapReg 0) = P.cap0 ∧
      c_out.data.regs (mCapReg 1) = P.cap1 ∧
      c_out.data.regs mRegQF = P.qf ∧
      c_out.data.regs mRegRem0 = P.c0 ∧
      c_out.data.regs mRegRem1 = P.c1 ∧
      c_out.data.regs mRegPaused = 0 ∧
      (∀ j : Fin r_B, c_out.data.regs (mEmbB j) = 0) ∧
      (∀ a < 4 * P.bankSz, c_out.data.mem a = 0) := by
  obtain ⟨hB60, hB16, hB11, hSL1028, _, _, _⟩ := hLay.bounds
  obtain ⟨hBB, hSRI, hSRO, _, hSQB, hSI2, _, hSBI, hSBO⟩ := shcrParams_addrs P
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  have hwFit : P.w < 2 ^ P.w := Nat.lt_two_pow_self
  have hPowPos : 0 < 2 ^ P.w := Nat.pow_pos (by decide)
  -- Unpack `ramLoad` on `c_L0` and build `c_R0`
  have hLoadEq := hLoadL
  unfold ramLoad at hLoadEq; dsimp only at hLoadEq
  split_ifs at hLoadEq with hFitsLoad
  have hL0_eq : c_L0 =
      { pc := 0
        data := ⟨(RAMSnapshot.empty (mprimRegs R.r r_B)).data.regs,
          writeWords (RAMSnapshot.empty (mprimRegs R.r r_B)).data.mem 0
            (bs.length :: packBits P.w bs)⟩
        time := 0
        queries := 0
        touched := (RAMSnapshot.empty (mprimRegs R.r r_B)).touched ∪
          Finset.range ((packBits P.w bs).length + 1) } :=
    Option.some.inj hLoadEq.symm
  have hL0_pc : c_L0.pc = 0 := by rw [hL0_eq]
  have hL0_t  : c_L0.time = 0 := by rw [hL0_eq]
  have hL0_q  : c_L0.queries = 0 := by rw [hL0_eq]
  let c_R0 : RAMCfg R.r :=
    { pc := 0
      data := ⟨(RAMSnapshot.empty R.r).data.regs,
        writeWords (RAMSnapshot.empty R.r).data.mem 0 (bs.length :: packBits P.w bs)⟩
      time := 0
      queries := 0
      touched := (RAMSnapshot.empty R.r).touched ∪ Finset.range ((packBits P.w bs).length + 1) }
  have hLoadR : ramLoad P.w (RAMSnapshot.empty R.r) bs = some c_R0 := by
    unfold ramLoad; dsimp only; simp only [hFitsLoad, and_self, ↓reduceIte]; rfl
  have hFitsR0 : RAMDataFits P.w c_R0.data :=
    ramDataFits_ramLoad (ramDataFits_empty P.w R.r) hLoadR
  have hPackLtSL : (packBits P.w bs).length + 1 < P.saveLowWords := by
    rw [packBits_length (by omega)]
    have hwf := wordsFor_mono P.w hbs
    dsimp [MPrimShcrParams.saveLowWords]; omega
  -- Split `segBoot1` = 6 consts ++ `mprimConstBootCode`
  obtain ⟨hB6, hMBC0⟩ := ProgAt.split_append hBoot
  have hMBC : ProgAt p 6
      (mprimConstBootCode P.w P.bankBase P.bankSz P.stageRIn P.stageROut P.stageBIn P.stageBOut) := by
    simpa using hMBC0
  have hCap0Fit : Fits P.w P.cap0 := by unfold Fits MPrimShcrParams.cap0; omega
  have hCap1Fit : Fits P.w P.cap1 := by unfold Fits MPrimShcrParams.cap1; omega
  have hC0Fit   : Fits P.w P.c0   := by unfold Fits MPrimShcrParams.c0; omega
  have hC1Fit   : Fits P.w P.c1   := by unfold Fits MPrimShcrParams.c1; omega
  have hQFFit   : Fits P.w P.qf   := by unfold Fits MPrimShcrParams.qf; omega
  let boot6 : RAMProgram (mprimRegs R.r r_B) :=
    [ .const (mCapReg 0) P.cap0, .const (mCapReg 1) P.cap1, .const (mCapReg 2) 0,
      .const (mCapReg 3) 0, .const mRegRem0 P.c0, .const mRegRem1 P.c1 ]
  have hSafeB6 : StraightSafe P.w boot6 c_L0 :=
    ⟨hCap0Fit, hCap1Fit, hPowPos, hPowPos, hC0Fit, hC1Fit, trivial⟩
  set b6 := straightExec boot6 c_L0
  have hExB6 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (show ProgAt p c_L0.pc boot6 from hL0_pc ▸ hB6) hSafeB6
    (by simp [boot6, hL0_t]; omega)
  have hb6_pc : b6.pc = 6 := by rw [straightExec_pc hSafeB6, hL0_pc]; rfl
  have hb6_t : b6.time = 6 := by rw [straightExec_time hSafeB6, hL0_t]; rfl
  have hb6_q : b6.queries = 0 := (straightExec_queries hSafeB6).trans hL0_q
  have hb6_m : b6.data.mem = c_L0.data.mem := straightExec_mem_of_noStore hSafeB6 rfl
  have hb6_tc : b6.touched = c_L0.touched := straightExec_touched_of_noMem hSafeB6 rfl
  obtain ⟨cB, hExMBC, hpcB, htB, hMemB, hqB, hTcB, hShiftB,
      hrBank, hrBSz, hrSRI, hrSRO, hrSBI, hrSBO, hPrMBC⟩ :=
    exec_mprimConstBootCode (spec := spec) (w := P.w) (maxTime := maxTime) hw8 hwFit
      ⟨by rw [hBB]; omega, by omega, by rw [hSRI]; omega, by rw [hSRO]; omega,
       by rw [hSBI]; omega, by rw [hSBO]; omega⟩
      hMBC b6 hb6_pc (by omega)
  -- Split `segPreInit1` = 4 consts ++ `copyWordsCode` (278..287) ++ `zeroFixedWordsCode` (287..293)
  let pre4 : RAMProgram (mprimRegs R.r r_B) :=
    [ .const mRegQF P.qf, .const mRegSaveQBase P.saveQBase,
      .const mRegSaveIn2Base P.saveIn2Base, .const mRegPaused 0 ]
  have hPreEq : segPreInit1 (r_R := R.r) (r_B := r_B) P =
      (pre4 ++ copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 0 P.bankBase P.saveLowWords 278) ++
      zeroFixedWordsCode 0 P.saveLowWords 287 := rfl
  rw [hPreEq] at hPreI
  obtain ⟨hP12, hZero0⟩ := ProgAt.split_append hPreI
  obtain ⟨hP4, hCopy0⟩ := ProgAt.split_append hP12
  have hCopy : ProgAt p 278
      (copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 0 P.bankBase P.saveLowWords 278) := by
    simpa [pre4, boot1DonePC] using hCopy0
  have hZero : ProgAt p 287 (zeroFixedWordsCode 0 P.saveLowWords 287) := by
    simpa [pre4, boot1DonePC, copyWordsCode_length] using hZero0
  have hpcB' : cB.pc = boot1DonePC := by dsimp [boot1DonePC]; omega
  have hSafeP4 : StraightSafe P.w pre4 cB :=
    ⟨hQFFit, by change Fits P.w P.saveQBase; unfold Fits; rw [hSQB]; omega,
     by change Fits P.w P.saveIn2Base; unfold Fits; rw [hSI2]; omega, hPowPos, trivial⟩
  set d4 := straightExec pre4 cB
  have hExP4 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpcB' ▸ hP4) hSafeP4
    (by simp [pre4]; omega)
  have hd4_pc : d4.pc = 278 := by rw [straightExec_pc hSafeP4, hpcB']; rfl
  have hd4_t : d4.time = cB.time + 4 := by rw [straightExec_time hSafeP4]; rfl
  have hd4_q : d4.queries = 0 := (straightExec_queries hSafeP4).trans (hqB.trans hb6_q)
  have hd4_m : d4.data.mem = c_L0.data.mem := (straightExec_mem_of_noStore hSafeP4 rfl).trans (hMemB.trans hb6_m)
  have hd4_tc : d4.touched = c_L0.touched := (straightExec_touched_of_noMem hSafeP4 rfl).trans (hTcB.trans hb6_tc)
  have hRegD4_cB : ∀ rg : Fin (mprimRegs R.r r_B),
      rg ≠ mRegQF → rg ≠ mRegSaveQBase → rg ≠ mRegSaveIn2Base → rg ≠ mRegPaused →
      d4.data.regs rg = cB.data.regs rg := fun rg h1 h2 h3 h4 =>
    straightExec_reg_of_not_mem hSafeP4 (by simp [pre4, writtenRegs, writtenReg1, h1, h2, h3, h4])
  obtain ⟨cCp, hExCp, hpcCp, hMemCp, hqCp, hTcCp, htCp, hRCp⟩ :=
    copyWordsCode_exec (spec := spec) (w := P.w) (maxTime := maxTime)
      mRegOne mRegSrc mRegDst mRegEnd mRegW
      (by simp [mRegOne, mRegSrc, mRegDst, mRegEnd, mRegW, mSys, Fin.ext_iff])
      0 P.bankBase P.saveLowWords 278
      (by unfold Fits; omega)
      (by unfold Fits; dsimp [MPrimShcrParams.bankBase]; omega)
      (Or.inl (by dsimp [MPrimShcrParams.bankBase]; omega))
      hCopy d4 hd4_pc
      ((hRegD4_cB mRegOne (by simp) (by simp) (by simp) (by simp)).trans hShiftB.2.1)
      (by omega)
  obtain ⟨c_out, hExZ, hpcOut, htOut, hqOut, hTcOut, hMemOut, hROut⟩ :=
    exec_zeroFixedWordsCode (spec := spec) (w := P.w) (maxTime := maxTime) (by omega) hZero cCp hpcCp
      (by rw [hRCp mRegZero (by simp) (by simp) (by simp) (by simp),
            hRegD4_cB mRegZero (by simp) (by simp) (by simp) (by simp)]; exact hShiftB.1)
      (by rw [hRCp mRegOne (by simp) (by simp) (by simp) (by simp),
            hRegD4_cB mRegOne (by simp) (by simp) (by simp) (by simp)]; exact hShiftB.2.1)
      (by omega)
  have hRegD4 : ∀ rg : Fin (mprimRegs R.r r_B),
      rg ≠ mRegSrc → rg ≠ mRegDst → rg ≠ mRegEnd → rg ≠ mRegW →
      c_out.data.regs rg = d4.data.regs rg := fun rg h1 h2 h3 h4 =>
    (hROut rg h2 h3).trans (hRCp rg h1 h2 h3 h4)
  have hRegCB : ∀ rg : Fin (mprimRegs R.r r_B),
      rg.val ∉ ([0, 2, 3, 10, 31, 44, 45, 46] : List ℕ) →
      c_out.data.regs rg = cB.data.regs rg := fun rg hNot =>
    (hRegD4 rg (reg_ne_of_not_mem hNot (by simp [mSys])) (reg_ne_of_not_mem hNot (by simp [mSys]))
      (reg_ne_of_not_mem hNot (by simp [mSys])) (reg_ne_of_not_mem hNot (by simp [mSys]))).trans
      (hRegD4_cB rg (reg_ne_of_not_mem hNot (by simp [mSys])) (reg_ne_of_not_mem hNot (by simp [mSys]))
        (reg_ne_of_not_mem hNot (by simp [mSys])) (reg_ne_of_not_mem hNot (by simp [mSys])))
  have hL0MemFit : ∀ x, c_L0.data.mem x < 2 ^ P.w :=
    (ramDataFits_ramLoad (ramDataFits_empty P.w (mprimRegs R.r r_B)) hLoadL).2
  have hOutMemFit : ∀ x, c_out.data.mem x < 2 ^ P.w := fun x => by
    rw [hMemOut x]; split_ifs
    · exact hPowPos
    · rw [hMemCp]; dsimp [copyMemRange]; split_ifs <;> rw [hd4_m] <;> exact hL0MemFit _
  have hShiftOut : ShiftConstInv P.w c_out.data :=
    hShiftB.of_regs_eq fun rg hrg => hRegCB rg (by intro hIn; simp at hIn; omega)
  have hCapOut : ∀ cls : Fin 4, c_out.data.regs (mCapReg cls) =
      if cls = 0 then P.cap0 else if cls = 1 then P.cap1 else 0 := fun cls => by
    have h1 : c_out.data.regs (mCapReg cls) = b6.data.regs (mCapReg cls) :=
      (hRegCB (mCapReg cls) (by simp [mCapReg, mSys]; omega)).trans
        (hPrMBC (mCapReg cls) (Or.inl ⟨by simp [mCapReg, mSys], by simp [mCapReg, mSys]; omega⟩))
    rw [h1]
    fin_cases cls <;> simp [b6, boot6, straightExec, straightStep1, RAMData.set]
  have hSysOut : ShcrSysInv P c_out.data := by
    refine ⟨⟨hShiftOut,
      by rw [hRegCB mRegBank (by simp [mSys]), hrBank]; rfl,
      (hRegCB mRegBankSz (by simp [mSys])).trans hrBSz,
      by rw [hRegCB mRegStageRI (by simp [mSys]), hrSRI]; rfl,
      by rw [hRegCB mRegStageRO (by simp [mSys]), hrSRO]; rfl,
      hOutMemFit⟩,
      (hRegCB mRegStageBI (by simp [mSys])).trans hrSBI,
      (hRegCB mRegStageBO (by simp [mSys])).trans hrSBO,
      by rw [hRegD4 mRegSaveQBase (by simp) (by simp) (by simp) (by simp)]
         simp [d4, pre4, straightExec, straightStep1, RAMData.set],
      by rw [hRegD4 mRegSaveIn2Base (by simp) (by simp) (by simp) (by simp)]
         simp [d4, pre4, straightExec, straightStep1, RAMData.set],
      fun cls => by rw [hCapOut cls]; split_ifs <;> [exact hCap0Fit; exact hCap1Fit; exact hPowPos]⟩
  have hEmbROut : ∀ i : Fin R.r, c_out.data.regs (mEmbR i) = c_R0.data.regs i := fun i => by
    rw [hRegCB (mEmbR i) (by simp [mEmbR]; omega),
        hPrMBC (mEmbR i) (Or.inr (Or.inr (Or.inr (by simp [mEmbR])))),
        straightExec_reg_of_not_mem hSafeB6 (by simp [boot6, writtenRegs, writtenReg1])]
    simp [hL0_eq, c_R0, RAMSnapshot.empty, RAMData.zero]
  have hEmbBOut : ∀ j : Fin r_B, c_out.data.regs (mEmbB j) = 0 := fun j => by
    rw [hRegCB (mEmbB j) (by simp [mEmbB]; omega),
        hPrMBC (mEmbB j) (Or.inr (Or.inr (Or.inr (by simp [mEmbB]; omega)))),
        straightExec_reg_of_not_mem hSafeB6 (by simp [boot6, writtenRegs, writtenReg1])]
    simp [hL0_eq, RAMSnapshot.empty, RAMData.zero]
  have hMemBank4 : ∀ j < P.bankSz, c_out.data.mem (4 * P.bankSz + j) = c_R0.data.mem j := fun j hj => by
    rw [hMemOut (4 * P.bankSz + j),
        ite_eq_right (show ¬(0 ≤ 4 * P.bankSz + j ∧ 4 * P.bankSz + j < 0 + P.saveLowWords) by omega),
        hMemCp]; dsimp [copyMemRange]; rw [hBB]
    by_cases hjSL : j < P.saveLowWords
    · simp only [show 4 * P.bankSz ≤ 4 * P.bankSz + j by omega,
        show 4 * P.bankSz + j < 4 * P.bankSz + P.saveLowWords by omega, and_self,
        ↓reduceIte, show 0 + (4 * P.bankSz + j - 4 * P.bankSz) = j by omega, hd4_m, hL0_eq]; rfl
    · simp only [show ¬(4 * P.bankSz ≤ 4 * P.bankSz + j ∧ 4 * P.bankSz + j < 4 * P.bankSz + P.saveLowWords) by omega,
        ↓reduceIte, hd4_m, hL0_eq]; dsimp [c_R0, RAMSnapshot.empty, RAMData.zero]
      rw [writeWords_out _ 0 _ (4 * P.bankSz + j) (by simp; omega),
          writeWords_out _ 0 _ j (by simp; omega)]
  have hMemLow0 : ∀ a < 4 * P.bankSz, c_out.data.mem a = 0 := fun a ha => by
    rw [hMemOut a]
    by_cases haSL : a < P.saveLowWords
    · simp only [Nat.zero_le, show a < 0 + P.saveLowWords by omega, and_self, ↓reduceIte]
    · simp only [show ¬(0 ≤ a ∧ a < 0 + P.saveLowWords) by omega, ↓reduceIte, hMemCp]
      dsimp [copyMemRange]; rw [hBB]
      simp only [show ¬(4 * P.bankSz ≤ a ∧ a < 4 * P.bankSz + P.saveLowWords) by omega,
        ↓reduceIte, hd4_m, hL0_eq]
      exact writeWords_out (fun _ => 0) 0 _ a (by simp; omega)
  refine ⟨c_R0, c_out, hLoadR, hFitsR0,
    hExB6.trans (hExMBC.trans (hExP4.trans (hExCp.trans hExZ))),
    by dsimp [initPhase1PC]; omega, by omega, by rw [hqOut, hqCp, hd4_q],
    ?_, hSysOut, hSysOut.toRPhaseInv hEmbROut hMemBank4,
    by simpa using hCapOut 0, by simpa using hCapOut 1,
    by rw [hRegD4 mRegQF (by simp) (by simp) (by simp) (by simp)]
       simp [d4, pre4, straightExec, straightStep1, RAMData.set],
    by rw [hRegCB mRegRem0 (by simp [mSys]),
           hPrMBC mRegRem0 (Or.inr (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩)))]
       simp [b6, boot6, straightExec, straightStep1, RAMData.set],
    by rw [hRegCB mRegRem1 (by simp [mSys]),
           hPrMBC mRegRem1 (Or.inr (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩)))]
       simp [b6, boot6, straightExec, straightStep1, RAMData.set],
    by rw [hRegD4 mRegPaused (by simp) (by simp) (by simp) (by simp)]
       simp [d4, pre4, straightExec, straightStep1, RAMData.set],
    hEmbBOut, hMemLow0⟩
  · intro a ha
    rcases hTcOut a ha with haCp | haZ
    · rw [hTcCp] at haCp
      rcases Finset.mem_union.1 haCp with haCp1 | haB4
      · rcases Finset.mem_union.1 haCp1 with haD4 | haS
        · rw [hd4_tc, hL0_eq] at haD4
          dsimp [RAMSnapshot.empty] at haD4
          simp only [Finset.empty_union, Finset.mem_range] at haD4
          unfold Fits at hFitsLoad; omega
        · rw [Finset.mem_Ico] at haS; omega
      · rw [Finset.mem_Ico] at haB4; rw [hBB] at haB4; omega
    · omega

/-- Execute `prepKeyIndForRCode abortPC nextPhasePC basePC` (`184` instructions, `≤ 22 * P.n + 65`
steps): canonically packs `true :: encode kq` into `P.saveQBase`, strips the 1-bit tag into bank 4,
checks `rem_k`, and either jumps to `abortPC` (`rem_k = 0`) or jumps to `nextPhasePC` (`1 ≤ rem_k`)
with `RPhaseInv P.w P.bankSz c_R0 c_out`. -/
theorem exec_prepKeyIndForRCode {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B maxTime abortPC nextPhasePC basePC : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c : RAMCfg (mprimRegs R.r r_B)} {snapR : RAMSnapshot R.r} {kq : KeyIndQuery S}
    (hLay : ShcrLayoutOK P R p_B)
    (hProg : ProgAt p basePC (prepKeyIndForRCode abortPC nextPhasePC basePC))
    (hpc : c.pc = basePC)
    (hSys : ShcrSysInv P c.data)
    (hSnapFit : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs mRegAPtr) (c.data.regs mRegALen) =
      true :: BitCodec.encode kq)
    (hALenLe : c.data.regs mRegALen ≤ P.n + 1)
    (hAPtrFit : c.data.regs mRegAPtr + wordsFor P.w (c.data.regs mRegALen) ≤ 4 * P.bankSz)
    (hRemFit : c.data.regs mRegRem0 < 2 ^ P.w ∧ c.data.regs mRegRem1 < 2 ^ P.w)
    (htime : c.time + (22 * P.n + 65) ≤ maxTime) :
    let k := keyIndQueryKind kq
    let rem_k := if k = 1 then c.data.regs mRegRem1 else c.data.regs mRegRem0
    (rem_k = 0 ∧
      ∃ c_ab : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_ab ∧
        c_ab.pc = abortPC ∧
        c_ab.time ≤ c.time + (22 * P.n + 65) ∧
        c_ab.queries = c.queries ∧
        (∀ a ∈ c_ab.touched, a ∈ c.touched ∨ a < 2 ^ P.w)) ∨
    (1 ≤ rem_k ∧
      ∃ (c_R0 : RAMCfg R.r) (c_out : RAMCfg (mprimRegs R.r r_B)),
        ramLoad P.w snapR (BitCodec.encode kq) = some c_R0 ∧
        RAMDataFits P.w c_R0.data ∧
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
        c_out.pc = nextPhasePC ∧
        c_out.time ≤ c.time + (22 * P.n + 65) ∧
        c_out.queries = c.queries ∧
        (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
        ShcrSysInv P c_out.data ∧
        RPhaseInv P.w P.bankSz c_R0 c_out ∧
        c_out.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length ∧
        (∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
          c_out.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj) ∧
        c_out.data.regs mRegRem0 =
          (if k = 1 then c.data.regs mRegRem0 else c.data.regs mRegRem0 - 1) ∧
        c_out.data.regs mRegRem1 =
          (if k = 1 then c.data.regs mRegRem1 - 1 else c.data.regs mRegRem1) ∧
        (∀ a, a < 4 * P.bankSz ∨ (7 * P.bankSz ≤ a ∧ a < P.saveQBase) ∨
          P.saveQBase + (packBits P.w (true :: BitCodec.encode kq)).length ≤ a →
          c_out.data.mem a = c.data.mem a) ∧
        (∀ rg : Fin (mprimRegs R.r r_B),
          rg.val ∈ ([16, 17, 20, 21, 22, 23, 31, 44, 47] : List ℕ) ∨ 304 + R.r ≤ rg.val →
          c_out.data.regs rg = c.data.regs rg)) := by
  dsimp only
  obtain ⟨hB60, hB16, hB11, _, _, hN16, hN20⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, _, _, _, _⟩ := shcrParams_addrs P
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hw2 : 2 ≤ P.w := by have := hLay.w_ge; omega
  have hw6 : 6 ≤ P.w := by have := hLay.w_ge; omega
  have hPowPos : 0 < 2 ^ P.w := Nat.pow_pos (by decide)
  have hALenEq : c.data.regs mRegALen = 1 + (BitCodec.encode kq).length := by
    have hL := congrArg List.length hUnp
    rw [unpackWords_length hw0, List.length_cons] at hL
    omega
  have hWordsBound : wordsFor P.w (c.data.regs mRegALen) ≤ P.n / 64 + 4 := by
    unfold wordsFor; simp only [show P.w ≠ 0 by omega, ↓reduceIte]
    have h1 : c.data.regs mRegALen + P.w - 1 ≤ 64 * (P.n / 64 + 4) := by
      have := hLay.w_le; omega
    have h2 : 64 * (P.n / 64 + 4) ≤ P.w * (P.n / 64 + 4) :=
      Nat.mul_le_mul_right _ hLay.w_ge
    exact Nat.div_le_of_le_mul (le_trans h1 h2)
  -- Split `prepKeyIndForRCode` into its 5 segments
  have hPEq : prepKeyIndForRCode (r_R := R.r) (r_B := r_B) abortPC nextPhasePC basePC =
      ((([ .const mRegQSaveL 0 ] ++
         streamAppendCode mRegAPtr mRegALen mRegSaveQBase mRegQSaveL mRegZero mRegOne mRegWidth
           mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp (basePC + 1)) ++
        [ .bin .add mRegRPtr mRegBank mRegOne ]) ++
       dropBit1Code mRegSaveQBase mRegQSaveL mRegRPtr (basePC + 24)) ++
      [ .bin .sub mRegTmp mRegQSaveL mRegOne,
        .store mRegBank mRegTmp,
        .load mRegW mRegRPtr,
        .bin .and mRegTmp mRegW (mRegConst 63),
        .branch (.eq mRegTmp (mRegConst 23)) (basePC + 181),
        .branch (.eq mRegRem0 mRegZero) abortPC,
        .bin .sub mRegRem0 mRegRem0 mRegOne,
        .jump nextPhasePC,
        .branch (.eq mRegRem1 mRegZero) abortPC,
        .bin .sub mRegRem1 mRegRem1 mRegOne,
        .jump nextPhasePC ] := rfl
  rw [hPEq] at hProg
  obtain ⟨hS1234, hTail0⟩ := ProgAt.split_append hProg
  obtain ⟨hS123, hDrop0⟩ := ProgAt.split_append hS1234
  obtain ⟨hS12, hAdd0⟩ := ProgAt.split_append hS123
  obtain ⟨hC0, hSA0⟩ := ProgAt.split_append hS12
  have hSA : ProgAt p (basePC + 1)
      (streamAppendCode mRegAPtr mRegALen mRegSaveQBase mRegQSaveL mRegZero mRegOne mRegWidth
        mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp (basePC + 1)) := by simpa using hSA0
  have hAdd : ProgAt p (basePC + 23) [ .bin .add mRegRPtr mRegBank mRegOne ] := by
    simpa [streamAppendCode_length] using hAdd0
  have hDrop : ProgAt p (basePC + 24)
      (dropBit1Code mRegSaveQBase mRegQSaveL mRegRPtr (basePC + 24)) := by
    simpa [streamAppendCode_length] using hDrop0
  have hTail : ProgAt p (basePC + 173)
      [ .bin .sub mRegTmp mRegQSaveL mRegOne,
        .store mRegBank mRegTmp,
        .load mRegW mRegRPtr,
        .bin .and mRegTmp mRegW (mRegConst 63),
        .branch (.eq mRegTmp (mRegConst 23)) (basePC + 181),
        .branch (.eq mRegRem0 mRegZero) abortPC,
        .bin .sub mRegRem0 mRegRem0 mRegOne,
        .jump nextPhasePC,
        .branch (.eq mRegRem1 mRegZero) abortPC,
        .bin .sub mRegRem1 mRegRem1 mRegOne,
        .jump nextPhasePC ] := by
    simpa [streamAppendCode_length, dropBit1Code_length] using hTail0
  -- Step 1: `.const mRegQSaveL 0` + `streamAppendCode`
  let c0 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨basePC + 1, c.data.set mRegQSaveL 0, c.time + 1, c.queries, c.touched⟩
  have s0 : ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c0 := by
    simpa [hpc, c0] using exec_const c (hpc ▸ (hC0 0 (by simp))) hPowPos (by omega)
  have hSARegs : StreamAppendRegs (r := mprimRegs R.r r_B)
      mRegAPtr mRegALen mRegSaveQBase mRegQSaveL mRegZero mRegOne mRegWidth
      mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp := by
    refine ⟨by simp [mRegQSaveL, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp, mSys, Fin.ext_iff],
      ?_⟩
    intro x hx hy
    simp [mRegAPtr, mRegALen, mRegSaveQBase, mRegZero, mRegOne, mRegWidth,
      mRegQSaveL, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp, mSys, Fin.ext_iff] at hx hy
    omega
  obtain ⟨c1, hExSA, hpc1, hQL1, hMem1, hq1, hTc1, ht1, hRSA⟩ :=
    streamAppendCode_exec (spec := spec) (w := P.w) (maxTime := maxTime) hw0 hSARegs hSA c.data.mem [] c0 rfl
      (by simp [c0, RAMData.set, hSys.rBank.shiftInv.1])
      (by simp [c0, RAMData.set, hSys.rBank.shiftInv.2.1])
      (by simp [c0, RAMData.set, hSys.rBank.shiftInv.2.2.2.2.2.1])
      (by simp [c0, RAMData.set])
      (by dsimp [c0]; rw [packBits_nil, writeWords_nil])
      (Or.inl (by
        have h1 : c0.data.regs mRegAPtr = c.data.regs mRegAPtr := by simp [c0, RAMData.set]
        have h2 : c0.data.regs mRegALen = c.data.regs mRegALen := by simp [c0, RAMData.set]
        have h3 : c0.data.regs mRegSaveQBase = P.saveQBase := by simp [c0, RAMData.set, hSys.regSaveQBase]
        rw [h1, h2, h3, hSQB]; omega))
      (by
        have h2 : c0.data.regs mRegALen = c.data.regs mRegALen := by simp [c0, RAMData.set]
        rw [h2]; unfold Fits; omega)
      (by
        have h1 : c0.data.regs mRegAPtr = c.data.regs mRegAPtr := by simp [c0, RAMData.set]
        have h2 : c0.data.regs mRegALen = c.data.regs mRegALen := by simp [c0, RAMData.set]
        rw [h1, h2]; unfold Fits; omega)
      (by
        have h2 : c0.data.regs mRegALen = c.data.regs mRegALen := by simp [c0, RAMData.set]
        rw [List.length_nil, Nat.zero_add, h2]; unfold Fits; omega)
      (by
        have h2 : c0.data.regs mRegALen = c.data.regs mRegALen := by simp [c0, RAMData.set]
        have h3 : c0.data.regs mRegSaveQBase = P.saveQBase := by simp [c0, RAMData.set, hSys.regSaveQBase]
        rw [List.length_nil, Nat.zero_add, h3, h2, hSQB]; unfold Fits; omega)
      (by
        have h2 : c0.data.regs mRegALen = c.data.regs mRegALen := by simp [c0, RAMData.set]
        dsimp only [c0]; rw [h2]; omega)
  have hc0_ap : c0.data.regs mRegAPtr = c.data.regs mRegAPtr := by simp [c0, RAMData.set]
  have hc0_al : c0.data.regs mRegALen = c.data.regs mRegALen := by simp [c0, RAMData.set]
  have hc0_sq : c0.data.regs mRegSaveQBase = P.saveQBase := by simp [c0, RAMData.set, hSys.regSaveQBase]
  have hc0_mem : c0.data.mem = c.data.mem := rfl
  have hc0_tc : c0.touched = c.touched := rfl
  have hc0_tm : c0.time = c.time + 1 := rfl
  simp only [List.length_nil, Nat.zero_add, List.nil_append,
    hc0_ap, hc0_al, hc0_sq, hc0_mem, hc0_tc, hc0_tm, hUnp] at hQL1 hMem1 hTc1 ht1
  have ht1_bound : c1.time ≤ c.time + 21 * P.n + 24 := by omega
  -- Step 2: `.bin .add mRegRPtr mRegBank mRegOne` (`mRegRPtr := 4 * P.bankSz + 1`)
  have hSys1 : ShcrSysInv P c1.data := by
    refine shcrSysInv_of_sysRegsEq hSys ?_ fun rg hrg => ?_
    · intro x
      rw [hMem1]
      by_cases hxIn : P.saveQBase ≤ x ∧ x < P.saveQBase + (packBits P.w (true :: BitCodec.encode kq)).length
      · have hxEq : P.saveQBase + (x - P.saveQBase) = x := by omega
        rw [← hxEq, writeWords_in _ _ _ (x - P.saveQBase) (by omega)]
        exact packBits_mem_lt _ (List.getElem_mem _)
      · rw [writeWords_out _ _ _ x (by omega)]
        exact hSys.rBank.memFit x
    · rw [hRSA rg (by
        intro hIn
        simp [IsSysInvReg, mRegQSaveL, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp, mSys, Fin.ext_iff] at hIn hrg
        omega)]
      dsimp [c0, RAMData.set]
      apply Function.update_of_ne
      intro e; have hv := congrArg Fin.val e; simp [IsSysInvReg, mRegQSaveL, mSys] at hv hrg; omega
  let c2 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨basePC + 24, c1.data.set mRegRPtr (4 * P.bankSz + 1), c1.time + 1, c1.queries, c1.touched⟩
  have s2 : ramExec (spec := spec) P.w p maxTime c1 = ramExec (spec := spec) P.w p maxTime c2 := by
    simpa [hpc1, c2] using exec_bin c1 (hpc1 ▸ (hAdd 0 (by simp))) (f := .add)
      (v := 4 * P.bankSz + 1)
      (by rw [RAMBinOp.eval, hSys1.rBank.regBank, hSys1.rBank.shiftInv.2.1])
      (by unfold Fits; omega) (by omega)
  have hSys2 : ShcrSysInv P c2.data :=
    shcrSysInv_of_sysRegsEq hSys1 hSys1.rBank.memFit fun rg hrg => by
      dsimp [c2, RAMData.set]
      apply Function.update_of_ne
      intro e; have hv := congrArg Fin.val e; simp [IsSysInvReg, mRegRPtr, mSys] at hv hrg; omega
  -- Step 3: `dropBit1Code mRegSaveQBase mRegQSaveL mRegRPtr (basePC + 24)`
  have hQL2 : c2.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length := by
    simp [c2, RAMData.set, ← hALenEq, hQL1]
  have hSQ2 : c2.data.regs mRegSaveQBase = P.saveQBase := hSys2.regSaveQBase
  have hRP2 : c2.data.regs mRegRPtr = 4 * P.bankSz + 1 := by simp [c2, RAMData.set]
  have hNW2 : wordsFor P.w (1 + (BitCodec.encode kq).length) ≤ P.n / 64 + 4 := by
    rw [← hALenEq]; exact hWordsBound
  obtain ⟨c3, hExDrop, hpc3, ht3, hq3, hTc3, _, hMF3, hUnp3, hWr3, _, hRDrop⟩ :=
    exec_dropBit1Code (spec := spec) (w := P.w) (maxTime := maxTime) hw2
      (mSys_ne (by decide))
      ⟨mSys_ne (by decide), mSys_ne (by decide)⟩
      ⟨mSys_ne (by decide), mSys_ne (by decide), mSys_ne (by decide), mSys_ne (by decide)⟩
      hDrop c2 rfl hSys2.rBank.shiftInv
      (by simp only [hQL2]; omega)
      (by simp only [hQL2, ← hALenEq]; have := hLay.w_le; omega)
      (by simp only [hSQ2, hQL2, hSQB]; omega)
      (by simp only [hRP2, hQL2, Nat.add_sub_cancel_left]; have := wordsFor_mono P.w (Nat.le_add_left (BitCodec.encode kq).length 1); omega)
      (fun i hi j hj => by
        simp only [hSQ2, hRP2, hQL2, Nat.add_sub_cancel_left, hSQB] at hi hj ⊢
        have := wordsFor_mono P.w (Nat.le_add_left (BitCodec.encode kq).length 1)
        omega)
      hSys2.rBank.memFit
      (by simp only [hQL2]; have hc2t : c2.time = c1.time + 1 := rfl; rw [hc2t]; omega)
  simp only [hQL2, hSQ2, hRP2] at ht3 hTc3 hUnp3 hWr3
  have ht3_bound : c3.time ≤ c.time + 22 * P.n + 52 := by
    have hc2t : c2.time = c1.time + 1 := rfl
    rw [hc2t] at ht3
    omega
  have hMem3 : c3.data.mem = writeWords c1.data.mem (4 * P.bankSz + 1)
      (packBits P.w (BitCodec.encode kq)) :=
    hWr3 true (BitCodec.encode kq) rfl fun j hj => by
      dsimp [c2]; rw [hMem1, writeWords_in _ _ _ j hj]
  have hUnp3' : unpackWords P.w c3.data.mem (4 * P.bankSz + 1) (BitCodec.encode kq).length =
      BitCodec.encode kq := by
    have hU := hUnp3
    rw [Nat.add_sub_cancel_left] at hU
    rw [hU]
    dsimp [c2]
    have hLenCons : 1 + (BitCodec.encode kq).length = (true :: BitCodec.encode kq).length := by
      simp [Nat.add_comm]
    rw [hMem1, hLenCons, unpackWords_writeWords_packBits hw0 _ _ (true :: BitCodec.encode kq)]
    rfl
  have hSys3 : ShcrSysInv P c3.data :=
    shcrSysInv_of_sysRegsEq hSys2 hMF3 fun rg hrg =>
      hRDrop rg (by
        intro hIn
        simp [IsSysInvReg, mRegW, mRegTmp, mRegSrc, mRegDst, mRegCarry, mRegEnd, mRegAVal, mSys, Fin.ext_iff] at hIn hrg
        omega)
  -- Step 4: `.sub`, `.store mem[4 * bankSz] := |encode kq|`, `.load`, `.and`, `.branch (.eq 23)`
  have hQL3 : c3.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length := by
    rw [hRDrop mRegQSaveL (by simp [mRegQSaveL, mRegW, mRegTmp, mRegSrc, mRegDst, mRegCarry, mRegEnd, mRegAVal, mSys, Fin.ext_iff])]; exact hQL2
  have hRP3 : c3.data.regs mRegRPtr = 4 * P.bankSz + 1 := by
    rw [hRDrop mRegRPtr (by simp [mRegRPtr, mRegW, mRegTmp, mRegSrc, mRegDst, mRegCarry, mRegEnd, mRegAVal, mSys, Fin.ext_iff])]; exact hRP2
  have hC63_3 : c3.data.regs (mRegConst 63) = 63 := by
    simpa [mRegConst] using hSys3.rBank.shiftInv.2.2.2.2.2.2 ⟨63, by decide⟩
  let mid4 : RAMProgram (mprimRegs R.r r_B) :=
    [ .bin .sub mRegTmp mRegQSaveL mRegOne, .store mRegBank mRegTmp,
      .load mRegW mRegRPtr, .bin .and mRegTmp mRegW (mRegConst 63) ]
  have hPM4 : ProgAt p c3.pc mid4 := fun i hi => by
    have h1 := hTail i (by simp [mid4] at hi; simp; omega)
    rcases i with _ | _ | _ | _ | _ <;>
      first | simpa [mid4, hpc3, Nat.add_assoc] using h1 | (simp [mid4] at hi; omega)
  let w0 := c3.data.mem (4 * P.bankSz + 1)
  have hSubEq : 1 + (BitCodec.encode kq).length - 1 = (BitCodec.encode kq).length := by omega
  have hne4 : (4 * P.bankSz + 1 : ℕ) ≠ 4 * P.bankSz := by omega
  have hneCW : (mRegConst 63 : Fin (mprimRegs R.r r_B)) ≠ mRegW := by
    intro e; have := congrArg Fin.val e; simp [mRegConst, mRegW, mSys] at this
  have hneCT : (mRegConst 63 : Fin (mprimRegs R.r r_B)) ≠ mRegTmp := by
    intro e; have := congrArg Fin.val e; simp [mRegConst, mRegTmp, mSys] at this
  have hSafeM4 : StraightSafe P.w mid4 c3 := by
    simp only [mid4, StraightSafe, StraightSafe1, straightStep1, RAMData.set, RAMBinOp.eval,
      hQL3, hSys3.rBank.shiftInv.2.1, hSys3.rBank.regBank, hRP3, hSubEq,
      Function.update_self, Function.update_of_ne hne4,
      Function.update_of_ne (mSys_ne (by decide) : (mRegBank : Fin (mprimRegs R.r r_B)) ≠ mRegTmp),
      Function.update_of_ne (mSys_ne (by decide) : (mRegRPtr : Fin (mprimRegs R.r r_B)) ≠ mRegTmp),
      Function.update_of_ne hneCW, Function.update_of_ne hneCT, hC63_3]
    refine ⟨by unfold Fits; omega, trivial, trivial, ?_, trivial⟩
    unfold Fits; rw [show (63 : ℕ) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt (c3.data.mem (4 * P.bankSz + 1)) (by decide : 0 < 64); omega
  set c7 := straightExec mid4 c3
  have hExM4 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) hPM4 hSafeM4
    (by simp [mid4]; omega)
  have hc7_pc : c7.pc = basePC + 177 := by rw [straightExec_pc hSafeM4, hpc3]; simp [mid4]
  have hc7_t : c7.time = c3.time + 4 := by rw [straightExec_time hSafeM4]; rfl
  have hc7_q : c7.queries = c.queries := (straightExec_queries hSafeM4).trans (hq3.trans hq1)
  have hc7_mem : c7.data.mem = Function.update c3.data.mem (4 * P.bankSz) (BitCodec.encode kq).length := by
    simp [c7, mid4, straightExec, straightStep1, RAMData.set, RAMBinOp.eval,
      hQL3, hSys3.rBank.shiftInv.2.1, hSys3.rBank.regBank, hSubEq]
  have hc7_tmp : c7.data.regs mRegTmp = w0 &&& 63 := by
    simp only [c7, mid4, straightExec, straightStep1, RAMData.set, RAMBinOp.eval,
      hSys3.rBank.regBank, hRP3, Function.update_self, Function.update_of_ne hne4,
      Function.update_of_ne (mSys_ne (by decide) : (mRegBank : Fin (mprimRegs R.r r_B)) ≠ mRegTmp),
      Function.update_of_ne (mSys_ne (by decide) : (mRegRPtr : Fin (mprimRegs R.r r_B)) ≠ mRegTmp),
      Function.update_of_ne hneCW, Function.update_of_ne hneCT, hC63_3, w0]
  have hUnp7 : unpackWords P.w c7.data.mem (4 * P.bankSz + 1) (BitCodec.encode kq).length =
      BitCodec.encode kq := by
    refine Eq.trans ?_ hUnp3'
    refine unpackWords_congr P.w (4 * P.bankSz + 1) (BitCodec.encode kq).length fun j _ => ?_
    rw [hc7_mem, Function.update_of_ne (by omega)]
  have hRoIff : (w0 &&& 63 = 23) ↔ keyIndQueryKind kq = 1 := by
    have h5 : c7.data.mem (4 * P.bankSz + 1) = w0 := by rw [hc7_mem, Function.update_of_ne (by omega)]
    rw [← h5]; exact keyIndQuery_roTag_iff hw6 hUnp7
  -- Helper: preserve non-scratch registers from `c` to `c7`
  have hRegC7 : ∀ rg : Fin (mprimRegs R.r r_B),
      rg.val ∉ ([0, 1, 2, 3, 5, 10, 24, 25, 38, 39, 40, 41] : List ℕ) →
      c7.data.regs rg = c.data.regs rg := fun rg hNot => by
    rw [straightExec_reg_of_not_mem hSafeM4 (by
          simp [mid4, writtenRegs, writtenReg1,
            reg_ne_of_not_mem hNot (by simp [mSys] : mRegTmp.val ∈ _),
            reg_ne_of_not_mem hNot (by simp [mSys] : mRegW.val ∈ _)]),
        hRDrop rg (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨reg_ne_of_not_mem hNot (by simp [mRegW, mSys]), reg_ne_of_not_mem hNot (by simp [mRegTmp, mSys]),
            reg_ne_of_not_mem hNot (by simp [mRegSrc, mSys]), reg_ne_of_not_mem hNot (by simp [mRegDst, mSys]),
            reg_ne_of_not_mem hNot (by simp [mRegCarry, mSys]), reg_ne_of_not_mem hNot (by simp [mRegEnd, mSys]),
            reg_ne_of_not_mem hNot (by simp [mRegAVal, mSys])⟩)]
    dsimp [c2, RAMData.set]
    rw [Function.update_of_ne (reg_ne_of_not_mem hNot (by simp [mRegRPtr, mSys])),
        hRSA rg (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨reg_ne_of_not_mem hNot (by simp [mRegQSaveL, mSys]), reg_ne_of_not_mem hNot (by simp [mRegStreamIdx, mSys]),
            reg_ne_of_not_mem hNot (by simp [mRegStreamT1, mSys]), reg_ne_of_not_mem hNot (by simp [mRegStreamT2, mSys]),
            reg_ne_of_not_mem hNot (by simp [mRegTmp, mSys])⟩)]
    dsimp [c0, RAMData.set]
    exact Function.update_of_ne (reg_ne_of_not_mem hNot (by simp [mRegQSaveL, mSys])) _ _
  have hQL7 : c7.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length :=
    (straightExec_reg_of_not_mem hSafeM4 (by simp [mid4, writtenRegs, writtenReg1])).trans hQL3
  have hMF7 : ∀ x, c7.data.mem x < 2 ^ P.w := fun x => by
    rw [hc7_mem]; by_cases hx : x = 4 * P.bankSz
    · subst hx; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hx]; exact hMF3 x
  have hSys7 : ShcrSysInv P c7.data :=
    shcrSysInv_of_sysRegsEq hSys hMF7 fun rg hrg =>
      hRegC7 rg (by intro hIn; simp [IsSysInvReg] at hIn hrg; omega)
  have hC23 : c7.data.regs (mRegConst 23) = 23 := by
    simpa [mRegConst] using hSys7.rBank.shiftInv.2.2.2.2.2.2 ⟨23, by decide⟩
  have hTc7 : ∀ a ∈ c7.touched, a ∈ c.touched ∨ a < 2 ^ P.w := fun a ha => by
    simp only [c7, mid4, straightExec, straightStep1, RAMData.set, hSys3.rBank.regBank, hRP3,
      Finset.mem_insert, Function.update_of_ne (mSys_ne (by decide) : mRegBank ≠ mRegTmp),
      Function.update_of_ne (mSys_ne (by decide) : mRegRPtr ≠ mRegTmp)] at ha
    rcases ha with rfl | rfl | ha3
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · rcases Finset.mem_union.1 (hTc3 ha3) with ha31 | ha32
      · rcases Finset.mem_union.1 ha31 with ha2 | haSQ
        · dsimp [c2] at ha2
          rcases Finset.mem_union.1 (hTc1 ha2) with ha11 | haSQ'
          · rcases Finset.mem_union.1 ha11 with ha0 | haAP
            · exact Or.inl ha0
            · rw [Finset.mem_Ico] at haAP; exact Or.inr (by omega)
          · rw [Finset.mem_Ico, hSQB] at haSQ'; exact Or.inr (by omega)
        · rw [Finset.mem_Ico, hSQB] at haSQ; exact Or.inr (by omega)
      · rw [Finset.mem_Ico, Nat.add_sub_cancel_left] at ha32
        have := wordsFor_mono P.w (Nat.le_add_left (BitCodec.encode kq).length 1)
        exact Or.inr (by omega)
  -- Construct `c_R0` (`ramLoad P.w snapR (BitCodec.encode kq) = some c_R0`) and bank-4 equality
  have hLoadR_fits : Fits P.w (BitCodec.encode kq).length ∧
      Fits P.w ((packBits P.w (BitCodec.encode kq)).length + 1) := by
    rw [packBits_length hw0]
    have := wordsFor_mono P.w (show (BitCodec.encode kq).length ≤ c.data.regs mRegALen by omega)
    exact ⟨by unfold Fits; omega, by unfold Fits; omega⟩
  let c_R0 : RAMCfg R.r :=
    { pc := 0, data := ⟨snapR.data.regs,
        writeWords snapR.data.mem 0 ((BitCodec.encode kq).length :: packBits P.w (BitCodec.encode kq))⟩,
      time := 0, queries := 0,
      touched := snapR.touched ∪ Finset.range ((packBits P.w (BitCodec.encode kq)).length + 1) }
  have hLoadR : ramLoad P.w snapR (BitCodec.encode kq) = some c_R0 := by
    unfold ramLoad; dsimp only; simp only [hLoadR_fits, and_self, ↓reduceIte]; rfl
  have hFitsR0 : RAMDataFits P.w c_R0.data := ramDataFits_ramLoad hSnapFit hLoadR
  have hMem7R : ∀ j < P.bankSz, c7.data.mem (4 * P.bankSz + j) = c_R0.data.mem j := fun j hj => by
    rw [hc7_mem]; dsimp [c_R0]
    rcases j with _ | j'
    · rw [Nat.add_zero, Function.update_self, writeWords_cons,
          writeWords_out _ 1 _ 0 (by omega), Function.update_self]
    · rw [Function.update_of_ne (by omega), hMem3, writeWords_cons]
      by_cases hjP : j' < (packBits P.w (BitCodec.encode kq)).length
      · rw [show 4 * P.bankSz + (j' + 1) = (4 * P.bankSz + 1) + j' by omega,
            writeWords_in _ _ _ j' hjP, show j' + 1 = 1 + j' by omega, writeWords_in _ 1 _ j' hjP]
      · rw [writeWords_out _ (4 * P.bankSz + 1) _ (4 * P.bankSz + (j' + 1)) (by omega),
            writeWords_out _ 1 _ (j' + 1) (by omega), Function.update_of_ne (by omega),
            hMem1, writeWords_out _ P.saveQBase _ (4 * P.bankSz + (j' + 1)) (by rw [hSQB]; omega)]
        exact hMemR (j' + 1) hj
  have hMem7Out : ∀ a,
      a < 4 * P.bankSz ∨ (7 * P.bankSz ≤ a ∧ a < P.saveQBase) ∨
        P.saveQBase + (packBits P.w (true :: BitCodec.encode kq)).length ≤ a →
      c7.data.mem a = c.data.mem a := fun a ha => by
    have hLenP : (packBits P.w (BitCodec.encode kq)).length < P.bankSz := by
      rw [packBits_length hw0]
      have := wordsFor_mono P.w (show (BitCodec.encode kq).length ≤ c.data.regs mRegALen by omega); omega
    rw [hc7_mem, Function.update_of_ne (by rw [hSQB] at ha; omega), hMem3,
        writeWords_out _ (4 * P.bankSz + 1) _ a (by rw [hSQB] at ha; omega),
        hMem1, writeWords_out _ P.saveQBase _ a (by omega)]
  have hMem7SQ : ∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
      c7.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj := fun j hj => by
    have hLenP0 : (packBits P.w (BitCodec.encode kq)).length ≤ P.n / 64 + 4 := by
      rw [packBits_length hw0]
      exact le_trans (wordsFor_mono P.w (show (BitCodec.encode kq).length ≤ c.data.regs mRegALen by omega)) hWordsBound
    rw [hc7_mem, Function.update_of_ne (by rw [hSQB]; omega), hMem3,
        writeWords_out _ (4 * P.bankSz + 1) _ (P.saveQBase + j) (by rw [hSQB]; omega),
        hMem1, writeWords_in _ P.saveQBase _ j hj]
  have hEx07 : ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c7 :=
    s0.trans (hExSA.trans (s2.trans (hExDrop.trans hExM4)))
  -- Step 5: Unified dispatch on `k = keyIndQueryKind kq = 1` vs `≠ 1`
  let remReg : Fin (mprimRegs R.r r_B) := if keyIndQueryKind kq = 1 then mRegRem1 else mRegRem0
  let brOff : ℕ := if keyIndQueryKind kq = 1 then 181 else 178
  have hAt8 : ∃ c8 : RAMCfg (mprimRegs R.r r_B),
      ramExec (spec := spec) P.w p maxTime c7 = ramExec (spec := spec) P.w p maxTime c8 ∧
      c8 = ⟨basePC + brOff, c7.data, c7.time + 1, c7.queries, c7.touched⟩ ∧
      p[basePC + brOff]? = some (.branch (.eq remReg mRegZero) abortPC) ∧
      p[basePC + brOff + 1]? = some (.bin .sub remReg remReg mRegOne) ∧
      p[basePC + brOff + 2]? = some (.jump nextPhasePC) := by
    by_cases hk1 : keyIndQueryKind kq = 1
    · refine ⟨⟨basePC + 181, c7.data, c7.time + 1, c7.queries, c7.touched⟩,
        exec_branch_eq_true c7 (by rw [hc7_pc]; simpa [Nat.add_assoc] using hTail 4 (by simp))
          (by rw [hc7_tmp, hC23]; exact hRoIff.2 hk1) (by omega),
        by simp [brOff, hk1], by simp only [brOff, remReg, hk1, ↓reduceIte]; simpa [Nat.add_assoc] using hTail 8 (by simp),
        by simp only [brOff, remReg, hk1, ↓reduceIte]; simpa [Nat.add_assoc] using hTail 9 (by simp),
        by simp only [brOff, hk1, ↓reduceIte]; simpa [Nat.add_assoc] using hTail 10 (by simp)⟩
    · refine ⟨⟨basePC + 178, c7.data, c7.time + 1, c7.queries, c7.touched⟩,
        by simpa [hc7_pc, Nat.add_assoc] using exec_branch_eq_false c7
            (by rw [hc7_pc]; simpa [Nat.add_assoc] using hTail 4 (by simp))
            (by rw [hc7_tmp, hC23]; exact fun h => hk1 (hRoIff.1 h)) (by omega),
        by simp [brOff, hk1], by simp only [brOff, remReg, hk1, ↓reduceIte]; simpa [Nat.add_assoc] using hTail 5 (by simp),
        by simp only [brOff, remReg, hk1, ↓reduceIte]; simpa [Nat.add_assoc] using hTail 6 (by simp),
        by simp only [brOff, hk1, ↓reduceIte]; simpa [Nat.add_assoc] using hTail 7 (by simp)⟩
  obtain ⟨c8, s8, hc8_eq, hpBr, hpSub, hpJmp⟩ := hAt8
  have hRemVal : c.data.regs remReg = if keyIndQueryKind kq = 1 then c.data.regs mRegRem1 else c.data.regs mRegRem0 := by
    by_cases hk1 : keyIndQueryKind kq = 1 <;> simp [remReg, hk1]
  have hRem8 : c8.data.regs remReg = c.data.regs remReg := by
    rw [hc8_eq]; exact hRegC7 remReg (by by_cases hk1 : keyIndQueryKind kq = 1 <;> simp [remReg, hk1, mSys])
  have hZero8 : c8.data.regs mRegZero = 0 := by rw [hc8_eq]; exact hSys7.rBank.shiftInv.1
  by_cases hRz : c.data.regs remReg = 0
  · left
    refine ⟨hRemVal ▸ hRz, ⟨abortPC, c8.data, c8.time + 1, c8.queries, c8.touched⟩,
      hEx07.trans (s8.trans (exec_branch_eq_true c8 (by rw [hc8_eq]; exact hpBr)
        (by rw [hRem8, hRz, hZero8]) (by rw [hc8_eq]; dsimp only; rw [hc7_t]; omega))),
      rfl, by rw [hc8_eq]; dsimp only; rw [hc7_t]; omega, by rw [hc8_eq]; exact hc7_q, by rw [hc8_eq]; exact hTc7⟩
  · right
    let c9 : RAMCfg (mprimRegs R.r r_B) := ⟨basePC + brOff + 1, c8.data, c8.time + 1, c8.queries, c8.touched⟩
    let c10 : RAMCfg (mprimRegs R.r r_B) :=
      ⟨basePC + brOff + 2, c9.data.set remReg (c.data.regs remReg - 1), c8.time + 2, c8.queries, c8.touched⟩
    let c_out : RAMCfg (mprimRegs R.r r_B) := ⟨nextPhasePC, c10.data, c8.time + 3, c8.queries, c8.touched⟩
    have s9 : ramExec (spec := spec) P.w p maxTime c8 = ramExec (spec := spec) P.w p maxTime c9 := by
      simpa [c9, hc8_eq] using exec_branch_eq_false c8 (by rw [hc8_eq]; exact hpBr)
        (by rw [hRem8, hZero8]; exact hRz) (by rw [hc8_eq]; dsimp only; rw [hc7_t]; omega)
    have s10 : ramExec (spec := spec) P.w p maxTime c9 = ramExec (spec := spec) P.w p maxTime c10 :=
      exec_bin c9 hpSub (f := .sub) (v := c.data.regs remReg - 1)
        (by dsimp [c9, RAMBinOp.eval]; rw [hRem8, hc8_eq]; exact congrArg _ hSys7.rBank.shiftInv.2.1)
        (by unfold Fits; by_cases hk1 : keyIndQueryKind kq = 1 <;> simp [remReg, hk1] at hRemFit ⊢ <;> omega)
        (by dsimp [c9]; rw [hc8_eq]; dsimp only; rw [hc7_t]; omega)
    have s11 : ramExec (spec := spec) P.w p maxTime c10 = ramExec (spec := spec) P.w p maxTime c_out :=
      exec_jump c10 hpJmp (by dsimp [c10]; rw [hc8_eq]; dsimp only; rw [hc7_t]; omega)
    have hRemNeSys : ∀ rg : Fin (mprimRegs R.r r_B), rg.val ≠ 36 → rg.val ≠ 37 → rg ≠ remReg := fun rg h36 h37 e => by
      have hv := congrArg Fin.val e; by_cases hk1 : keyIndQueryKind kq = 1 <;> simp [remReg, hk1, mSys] at hv <;> omega
    have hSysOut : ShcrSysInv P c_out.data :=
      shcrSysInv_of_sysRegsEq hSys7 (by dsimp [c_out, c10, c9, RAMData.set]; rw [hc8_eq]; exact hMF7) fun rg hrg => by
        dsimp [c_out, c10, c9, RAMData.set]; rw [hc8_eq]
        exact Function.update_of_ne (hRemNeSys rg (by simp [IsSysInvReg] at hrg; omega) (by simp [IsSysInvReg] at hrg; omega)) _ _
    have hRegsROut : ∀ i : Fin R.r, c_out.data.regs (mEmbR i) = c_R0.data.regs i := fun i => by
      dsimp [c_out, c10, c9, RAMData.set]; rw [hc8_eq]
      rw [Function.update_of_ne (hRemNeSys _ (by simp [mEmbR]; omega) (by simp [mEmbR]; omega)),
          hRegC7 (mEmbR i) (by simp [mEmbR]; omega)]
      exact hRegsR i
    refine ⟨by rw [← hRemVal]; omega, c_R0, c_out, hLoadR, hFitsR0,
      hEx07.trans (s8.trans (s9.trans (s10.trans s11))),
      rfl, by dsimp [c_out]; rw [hc8_eq]; dsimp only; rw [hc7_t]; omega, by dsimp [c_out]; rw [hc8_eq]; exact hc7_q,
      by dsimp [c_out]; rw [hc8_eq]; exact hTc7, hSysOut,
      hSysOut.toRPhaseInv hRegsROut (by dsimp [c_out, c10, c9]; rw [hc8_eq]; exact hMem7R),
      by dsimp [c_out, c10, c9, RAMData.set]; rw [hc8_eq, Function.update_of_ne (hRemNeSys _ (by simp [mSys]) (by simp [mSys]))]; exact hQL7,
      by dsimp [c_out, c10, c9]; rw [hc8_eq]; exact hMem7SQ,
      by dsimp [c_out, c10, c9, RAMData.set]; rw [hc8_eq]
         by_cases hk1 : keyIndQueryKind kq = 1
         · simp only [hk1, remReg, ↓reduceIte, Function.update_of_ne (mSys_ne (by decide) : mRegRem0 ≠ mRegRem1)]
           exact hRegC7 mRegRem0 (by simp [mSys])
         · simp [hk1, remReg],
      by dsimp [c_out, c10, c9, RAMData.set]; rw [hc8_eq]
         by_cases hk1 : keyIndQueryKind kq = 1
         · simp [hk1, remReg]
         · simp only [hk1, remReg, ↓reduceIte, Function.update_of_ne (mSys_ne (by decide) : mRegRem1 ≠ mRegRem0)]
           exact hRegC7 mRegRem1 (by simp [mSys]),
      by dsimp [c_out, c10, c9]; rw [hc8_eq]; exact hMem7Out,
      fun rg hrg => by
        dsimp [c_out, c10, c9, RAMData.set]; rw [hc8_eq]
        rw [Function.update_of_ne (hRemNeSys rg (by simp at hrg; omega) (by simp at hrg; omega))]
        exact hRegC7 rg (by intro hIn; simp at hIn hrg; omega)⟩

private theorem packBits_bool_singleton {w : ℕ} (hw : 1 ≤ w) (b : Bool) :
    packBits w [b] = [if b then 1 else 0] := by
  have hnw : wordsFor w 1 = 1 := wordsFor_one_of_le (by omega) (by omega) hw
  unfold packBits
  rw [List.length_singleton, hnw]
  dsimp [MainSecurity.packBitsAux, MainSecurity.bitsToNat]
  have hTake : ([b] : List Bool).take w = [b] := List.take_of_length_le (by simp; omega)
  rw [hTake]
  simp [MainSecurity.bitsToNat]

private theorem exec_qHandler_decQF {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B maxTime base jumpOff abortPC nextPC : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c : RAMCfg (mprimRegs R.r r_B)} {snapR : RAMSnapshot R.r} {kq : KeyIndQuery S}
    (hLay : ShcrLayoutOK P R p_B)
    (hpBr : p[base]? = some (.branch (.eq mRegQF mRegZero) (base + 3)))
    (hpSub : p[base + 1]? = some (.bin .sub mRegQF mRegQF mRegOne))
    (hpJmp : p[base + 2]? = some (.jump (base + jumpOff)))
    (hPrep : ProgAt p (base + jumpOff) (prepKeyIndForRCode abortPC nextPC (base + jumpOff)))
    (hpc : c.pc = base) (hQFPos : c.data.regs mRegQF ≠ 0)
    (hSys : ShcrSysInv P c.data) (hSnapFit : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs mRegAPtr) (c.data.regs mRegALen) =
      true :: BitCodec.encode kq)
    (hALenLe : c.data.regs mRegALen ≤ P.n + 1)
    (hAPtrFit : c.data.regs mRegAPtr + wordsFor P.w (c.data.regs mRegALen) ≤ 4 * P.bankSz)
    (hQFFit : c.data.regs mRegQF < 2 ^ P.w)
    (hRemFit : c.data.regs mRegRem0 < 2 ^ P.w ∧ c.data.regs mRegRem1 < 2 ^ P.w)
    (htime : c.time + (22 * P.n + 68) ≤ maxTime) :
    let k := keyIndQueryKind kq
    let rem_k := if k = 1 then c.data.regs mRegRem1 else c.data.regs mRegRem0
    (1 ≤ c.data.regs mRegQF ∧ rem_k = 0 ∧
      ∃ c_ab : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_ab ∧
        c_ab.pc = abortPC ∧ c_ab.time ≤ c.time + (22 * P.n + 68) ∧
        c_ab.queries = c.queries ∧ (∀ a ∈ c_ab.touched, a ∈ c.touched ∨ a < 2 ^ P.w)) ∨
    (1 ≤ c.data.regs mRegQF ∧ 1 ≤ rem_k ∧
      ∃ (c_R0 : RAMCfg R.r) (c_out : RAMCfg (mprimRegs R.r r_B)),
        ramLoad P.w snapR (BitCodec.encode kq) = some c_R0 ∧ RAMDataFits P.w c_R0.data ∧
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
        c_out.pc = nextPC ∧ c_out.time ≤ c.time + (22 * P.n + 68) ∧
        c_out.queries = c.queries ∧ (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
        ShcrSysInv P c_out.data ∧ RPhaseInv P.w P.bankSz c_R0 c_out ∧
        c_out.data.regs mRegQF = c.data.regs mRegQF - 1 ∧
        c_out.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length ∧
        (∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
          c_out.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj) ∧
        c_out.data.regs mRegRem0 =
          (if k = 1 then c.data.regs mRegRem0 else c.data.regs mRegRem0 - 1) ∧
        c_out.data.regs mRegRem1 =
          (if k = 1 then c.data.regs mRegRem1 - 1 else c.data.regs mRegRem1) ∧
        (∀ a, a < 4 * P.bankSz ∨ (7 * P.bankSz ≤ a ∧ a < P.saveQBase) ∨
          P.saveQBase + (packBits P.w (true :: BitCodec.encode kq)).length ≤ a →
          c_out.data.mem a = c.data.mem a) ∧
        (∀ rg : Fin (mprimRegs R.r r_B),
          rg.val ∈ ([16, 17, 20, 21, 22, 23, 31, 47] : List ℕ) ∨ 304 + R.r ≤ rg.val →
          c_out.data.regs rg = c.data.regs rg)) := by
  dsimp only
  let c1 : RAMCfg (mprimRegs R.r r_B) := ⟨base + 1, c.data, c.time + 1, c.queries, c.touched⟩
  let c2 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨base + 2, c1.data.set mRegQF (c.data.regs mRegQF - 1), c.time + 2, c.queries, c.touched⟩
  let c3 : RAMCfg (mprimRegs R.r r_B) := ⟨base + jumpOff, c2.data, c.time + 3, c.queries, c.touched⟩
  have s0 : ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c1 := by
    simpa [hpc, c1] using exec_branch_eq_false c (hpc ▸ hpBr)
      (by rw [hSys.rBank.shiftInv.1]; exact hQFPos) (by omega)
  have s1 : ramExec (spec := spec) P.w p maxTime c1 = ramExec (spec := spec) P.w p maxTime c2 :=
    exec_bin c1 hpSub (f := .sub) (v := c.data.regs mRegQF - 1)
      (by dsimp [c1, RAMBinOp.eval]; rw [hSys.rBank.shiftInv.2.1])
      (by unfold Fits; omega) (by dsimp [c1]; omega)
  have s2 : ramExec (spec := spec) P.w p maxTime c2 = ramExec (spec := spec) P.w p maxTime c3 :=
    exec_jump c2 hpJmp (by dsimp [c2]; omega)
  have hSys3 : ShcrSysInv P c3.data :=
    shcrSysInv_of_sysRegsEq hSys hSys.rBank.memFit fun rg hrg => by
      dsimp [c3, c2, c1, RAMData.set]
      exact Function.update_of_ne (fun e => by have hv := congrArg Fin.val e; simp [IsSysInvReg, mRegQF, mSys] at hv hrg; omega) _ _
  have hAPtr3 : c3.data.regs mRegAPtr = c.data.regs mRegAPtr := by simp [c3, c2, c1, RAMData.set]
  have hALen3 : c3.data.regs mRegALen = c.data.regs mRegALen := by simp [c3, c2, c1, RAMData.set]
  have hRem0_3 : c3.data.regs mRegRem0 = c.data.regs mRegRem0 := by simp [c3, c2, c1, RAMData.set]
  have hRem1_3 : c3.data.regs mRegRem1 = c.data.regs mRegRem1 := by simp [c3, c2, c1, RAMData.set]
  rcases exec_prepKeyIndForRCode (spec := spec) (maxTime := maxTime) hLay hPrep rfl hSys3 hSnapFit
      (fun i => by simp [c3, c2, c1, RAMData.set]; exact hRegsR i) hMemR
      (by rw [hAPtr3, hALen3]; exact hUnp) (by rw [hALen3]; exact hALenLe)
      (by rw [hAPtr3, hALen3]; exact hAPtrFit) (by rw [hRem0_3, hRem1_3]; exact hRemFit)
      (by dsimp [c3]; omega) with
    ⟨hRemZ, c_ab, hExAb, hpcAb, htAb, hqAb, hTcAb⟩ |
    ⟨hRemPos, c_R0, c_out, hLoadR, hFitsR0, hExOut, hpcOut, htOut, hqOut, hTcOut,
      hSysOut, hRelOut, hQLOut, hSQOut, hR0Out, hR1Out, hMemOut, hRegsOut⟩
  · left; simp only [hRem0_3, hRem1_3] at hRemZ
    exact ⟨by omega, hRemZ, c_ab, s0.trans (s1.trans (s2.trans hExAb)),
      hpcAb, by dsimp [c3] at htAb; omega, hqAb, hTcAb⟩
  · right; simp only [hRem0_3, hRem1_3] at hRemPos hR0Out hR1Out
    refine ⟨by omega, hRemPos, c_R0, c_out, hLoadR, hFitsR0,
      s0.trans (s1.trans (s2.trans hExOut)), hpcOut, by dsimp [c3] at htOut; omega, hqOut, hTcOut,
      hSysOut, hRelOut,
      by rw [hRegsOut mRegQF (Or.inl (by simp [mSys]))]; simp [c3, c2, c1, RAMData.set],
      hQLOut, hSQOut, hR0Out, hR1Out, hMemOut,
      fun rg hrg => by
        rw [hRegsOut rg (hrg.imp (fun h1 => by simp at h1 ⊢; omega) id)]
        dsimp [c3, c2, c1, RAMData.set]
        exact Function.update_of_ne (fun e => by
          have hv := congrArg Fin.val e; simp [mRegQF, mSys] at hv; rw [hv] at hrg; simp at hrg; omega) _ _⟩

/-- Execute `segQHandler1` (`192` instructions at `qHandler1PC`, `≤ 22 * P.n + 68` steps). -/
theorem exec_segQHandler1 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c : RAMCfg (mprimRegs R.r r_B)} {snapR : RAMSnapshot R.r} {kq : KeyIndQuery S}
    (hLay : ShcrLayoutOK P R p_B)
    (hProg : ProgAt p (qHandler1PC (r_B := r_B) R) (segQHandler1 R))
    (hpc : c.pc = qHandler1PC (r_B := r_B) R)
    (hSys : ShcrSysInv P c.data)
    (hSnapFit : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs mRegAPtr) (c.data.regs mRegALen) =
      true :: BitCodec.encode kq)
    (hALenLe : c.data.regs mRegALen ≤ P.n + 1)
    (hAPtrFit : c.data.regs mRegAPtr + wordsFor P.w (c.data.regs mRegALen) ≤ 4 * P.bankSz)
    (hQFFit : c.data.regs mRegQF < 2 ^ P.w)
    (hRemFit : c.data.regs mRegRem0 < 2 ^ P.w ∧ c.data.regs mRegRem1 < 2 ^ P.w)
    (htime : c.time + (22 * P.n + 68) ≤ maxTime) :
    let k := keyIndQueryKind kq
    let rem_k := if k = 1 then c.data.regs mRegRem1 else c.data.regs mRegRem0
    (c.data.regs mRegQF = 0 ∧
      ∃ (c_R0 : RAMCfg R.r) (c_cd : RAMCfg (mprimRegs R.r r_B)),
        ramLoad P.w snapR (BitCodec.encode false) = some c_R0 ∧
        RAMDataFits P.w c_R0.data ∧
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_cd ∧
        c_cd.pc = cdPhase1PC (r_B := r_B) R ∧
        c_cd.time = c.time + 6 ∧
        c_cd.queries = c.queries ∧
        (∀ a ∈ c_cd.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
        ShcrSysInv P c_cd.data ∧
        RPhaseInv P.w P.bankSz c_R0 c_cd ∧
        c_cd.data.regs mRegPaused = 0 ∧
        c_cd.data.regs (mCapReg 0) = c.data.regs (mCapReg 0) ∧
        c_cd.data.regs (mCapReg 1) = c.data.regs (mCapReg 1)) ∨
    (1 ≤ c.data.regs mRegQF ∧ rem_k = 0 ∧
      ∃ c_ab : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_ab ∧
        c_ab.pc = abort1PC (r_B := r_B) R ∧
        c_ab.time ≤ c.time + (22 * P.n + 68) ∧
        c_ab.queries = c.queries ∧
        (∀ a ∈ c_ab.touched, a ∈ c.touched ∨ a < 2 ^ P.w)) ∨
    (1 ≤ c.data.regs mRegQF ∧ 1 ≤ rem_k ∧
      ∃ (c_R0 : RAMCfg R.r) (c_out : RAMCfg (mprimRegs R.r r_B)),
        ramLoad P.w snapR (BitCodec.encode kq) = some c_R0 ∧
        RAMDataFits P.w c_R0.data ∧
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
        c_out.pc = prePhase1PC (r_B := r_B) R ∧
        c_out.time ≤ c.time + (22 * P.n + 68) ∧
        c_out.queries = c.queries ∧
        (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
        ShcrSysInv P c_out.data ∧
        RPhaseInv P.w P.bankSz c_R0 c_out ∧
        c_out.data.regs mRegQF = c.data.regs mRegQF - 1 ∧
        c_out.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length ∧
        (∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
          c_out.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj) ∧
        c_out.data.regs mRegRem0 =
          (if k = 1 then c.data.regs mRegRem0 else c.data.regs mRegRem0 - 1) ∧
        c_out.data.regs mRegRem1 =
          (if k = 1 then c.data.regs mRegRem1 - 1 else c.data.regs mRegRem1) ∧
        (∀ a, a < 4 * P.bankSz ∨ (7 * P.bankSz ≤ a ∧ a < P.saveQBase) ∨
          P.saveQBase + (packBits P.w (true :: BitCodec.encode kq)).length ≤ a →
          c_out.data.mem a = c.data.mem a) ∧
        (∀ rg : Fin (mprimRegs R.r r_B),
          rg.val ∈ ([16, 17, 20, 21, 22, 23, 31, 47] : List ℕ) ∨ 304 + R.r ≤ rg.val →
          c_out.data.regs rg = c.data.regs rg)) := by
  dsimp only
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  have hw1 : 1 ≤ P.w := by have := hLay.w_ge; omega
  have hPowPos : 0 < 2 ^ P.w := Nat.pow_pos (by decide)
  let base := qHandler1PC (r_B := r_B) R
  obtain ⟨hH8, hPrep0⟩ := ProgAt.split_append hProg
  have hPrep : ProgAt p (base + 8)
      (prepKeyIndForRCode (abort1PC (r_B := r_B) R) (prePhase1PC (r_B := r_B) R) (base + 8)) := by
    simpa [base] using hPrep0
  by_cases hQF0 : c.data.regs mRegQF = 0
  · left
    let c1 : RAMCfg (mprimRegs R.r r_B) := ⟨base + 3, c.data, c.time + 1, c.queries, c.touched⟩
    have s0 : ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c1 := by
      simpa [hpc, c1, base] using exec_branch_eq_true c (by rw [hpc]; exact hH8 0 (by simp))
        (by rw [hQF0, hSys.rBank.shiftInv.1]) (by omega)
    let cd4 : RAMProgram (mprimRegs R.r r_B) :=
      [ .const mRegPaused 0, .store mRegBank mRegOne, .bin .add mRegTmp mRegBank mRegOne,
        .store mRegTmp mRegZero ]
    have hPCD4 : ProgAt p c1.pc cd4 := fun i hi => by
      have h1 := hH8 (3 + i) (by simp [cd4] at hi; simp; omega)
      rcases i with _ | _ | _ | _ | _ <;>
        first | simpa [c1, cd4, base, Nat.add_assoc] using h1 | (simp [cd4] at hi; omega)
    have hSafe4 : StraightSafe P.w cd4 c1 := by
      simp [cd4, c1, StraightSafe, StraightSafe1, straightStep1, RAMData.set, RAMBinOp.eval,
        hSys.rBank.regBank, hSys.rBank.shiftInv.2.1, Fits]; omega
    set c5 := straightExec cd4 c1
    have hEx4 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) hPCD4 hSafe4
      (by simp [cd4, c1]; omega)
    let c_cd : RAMCfg (mprimRegs R.r r_B) := ⟨cdPhase1PC (r_B := r_B) R, c5.data, c.time + 6, c.queries, c5.touched⟩
    have s5 : ramExec (spec := spec) P.w p maxTime c5 = ramExec (spec := spec) P.w p maxTime c_cd := by
      have hpc5 : c5.pc = base + 7 := by rw [straightExec_pc hSafe4]; rfl
      have ht5 : c5.time = c.time + 5 := by rw [straightExec_time hSafe4]; rfl
      have hq5 : c5.queries = c.queries := straightExec_queries hSafe4
      simpa [c_cd, ht5, hq5] using exec_jump c5 (by rw [hpc5]; simpa [base, Nat.add_assoc] using hH8 7 (by simp)) (by omega)
    have hMem5 : c5.data.mem = Function.update (Function.update c.data.mem (4 * P.bankSz) 1) (4 * P.bankSz + 1) 0 := by
      simp [c5, cd4, c1, straightExec, straightStep1, RAMData.set, RAMBinOp.eval,
        hSys.rBank.regBank, hSys.rBank.shiftInv.1, hSys.rBank.shiftInv.2.1]
    have hReg5 : ∀ rg : Fin (mprimRegs R.r r_B), rg ≠ mRegPaused → rg ≠ mRegTmp → c5.data.regs rg = c.data.regs rg :=
      fun rg h1 h2 => straightExec_reg_of_not_mem hSafe4 (by simp [cd4, writtenRegs, writtenReg1, h1, h2])
    have hPackF : packBits P.w (BitCodec.encode false) = [0] := packBits_bool_singleton hw1 false
    have hFitsF : Fits P.w (BitCodec.encode false).length ∧
        Fits P.w ((packBits P.w (BitCodec.encode false)).length + 1) := by
      rw [hPackF]; exact ⟨show 1 < 2 ^ P.w by omega, show 2 < 2 ^ P.w by omega⟩
    let c_R0 : RAMCfg R.r :=
      { pc := 0, data := ⟨snapR.data.regs,
          writeWords snapR.data.mem 0 ((BitCodec.encode false).length :: packBits P.w (BitCodec.encode false))⟩,
        time := 0, queries := 0,
        touched := snapR.touched ∪ Finset.range ((packBits P.w (BitCodec.encode false)).length + 1) }
    have hLoadR : ramLoad P.w snapR (BitCodec.encode false) = some c_R0 := by
      unfold ramLoad; dsimp only; simp only [hFitsF, and_self, ↓reduceIte]; rfl
    have hSysCD : ShcrSysInv P c_cd.data :=
      shcrSysInv_of_sysRegsEq hSys
        (fun x => by
          dsimp [c_cd]; rw [hMem5]
          by_cases hx1 : x = 4 * P.bankSz + 1
          · subst hx1; rw [Function.update_self]; exact hPowPos
          · rw [Function.update_of_ne hx1]
            by_cases hx0 : x = 4 * P.bankSz
            · subst hx0; rw [Function.update_self]; omega
            · rw [Function.update_of_ne hx0]; exact hSys.rBank.memFit x)
        (fun rg hrg => hReg5 rg
          (fun e => by have hv := congrArg Fin.val e; simp [IsSysInvReg, mRegPaused, mSys] at hv hrg; omega)
          (fun e => by have hv := congrArg Fin.val e; simp [IsSysInvReg, mRegTmp, mSys] at hv hrg; omega))
    have hMemCD : ∀ j < P.bankSz, c_cd.data.mem (4 * P.bankSz + j) = c_R0.data.mem j := fun j hj => by
      dsimp [c_cd, c_R0]; rw [hMem5, hPackF]
      rcases j with _ | _ | j''
      · simp only [Nat.add_zero]
        rw [Function.update_of_ne (by omega), Function.update_self,
            writeWords_cons, writeWords_out _ 1 _ 0 (by omega), Function.update_self]
      · rw [Function.update_self, writeWords_cons, writeWords_cons,
            writeWords_out _ 2 _ 1 (by omega), Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            writeWords_cons, writeWords_cons, writeWords_nil,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hMemR (j'' + 2) hj
    refine ⟨hQF0, c_R0, c_cd, hLoadR, ramDataFits_ramLoad hSnapFit hLoadR,
      s0.trans (hEx4.trans s5), rfl, rfl, rfl, ?_, hSysCD,
      hSysCD.toRPhaseInv (fun i => (hReg5 (mEmbR i) (by simp) (by simp)).trans (hRegsR i)) hMemCD,
      by simp [c_cd, c5, cd4, c1, straightExec, straightStep1, RAMData.set],
      hReg5 (mCapReg 0) (by simp) (by simp), hReg5 (mCapReg 1) (by simp) (by simp)⟩
    intro a ha
    simp only [c_cd, c5, cd4, c1, straightExec, straightStep1, RAMData.set, RAMBinOp.eval,
      hSys.rBank.regBank, hSys.rBank.shiftInv.2.1, Function.update_self,
      Function.update_of_ne (mSys_ne (by decide) : mRegBank ≠ mRegPaused),
      Function.update_of_ne (mSys_ne (by decide) : mRegOne ≠ mRegPaused), Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha0
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl ha0
  · right
    exact exec_qHandler_decQF hLay (by simpa [base] using hH8 0 (by simp))
      (by simpa [base] using hH8 1 (by simp)) (by simpa [base] using hH8 2 (by simp))
      hPrep hpc hQF0 hSys hSnapFit hRegsR hMemR hUnp hALenLe hAPtrFit hQFFit hRemFit htime

/-- Execute `segQHandler2` (`189` instructions at `qHandler2PC`, `≤ 22 * P.n + 68` steps). -/
theorem exec_segQHandler2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c : RAMCfg (mprimRegs R.r r_B)} {snapR : RAMSnapshot R.r} {kq : KeyIndQuery S}
    (hLay : ShcrLayoutOK P R p_B)
    (hProg : ProgAt p (qHandler2PC (r_B := r_B) R) (segQHandler2 R))
    (hpc : c.pc = qHandler2PC (r_B := r_B) R)
    (hSys : ShcrSysInv P c.data)
    (hSnapFit : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs mRegAPtr) (c.data.regs mRegALen) =
      true :: BitCodec.encode kq)
    (hALenLe : c.data.regs mRegALen ≤ P.n + 1)
    (hAPtrFit : c.data.regs mRegAPtr + wordsFor P.w (c.data.regs mRegALen) ≤ 4 * P.bankSz)
    (hQFFit : c.data.regs mRegQF < 2 ^ P.w)
    (hRemFit : c.data.regs mRegRem0 < 2 ^ P.w ∧ c.data.regs mRegRem1 < 2 ^ P.w)
    (htime : c.time + (22 * P.n + 68) ≤ maxTime) :
    let k := keyIndQueryKind kq
    let rem_k := if k = 1 then c.data.regs mRegRem1 else c.data.regs mRegRem0
    (c.data.regs mRegQF = 0 ∧
      ∃ c_fp : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_fp ∧
        c_fp.pc = finPrep2PC (r_B := r_B) R ∧
        c_fp.time = c.time + 3 ∧
        c_fp.queries = c.queries ∧
        c_fp.touched = c.touched ∧
        ShcrSysInv P c_fp.data ∧
        c_fp.data.mem = c.data.mem ∧
        c_fp.data.regs mRegPaused = 0 ∧
        (∀ rg : Fin (mprimRegs R.r r_B), rg ≠ mRegPaused → c_fp.data.regs rg = c.data.regs rg)) ∨
    (1 ≤ c.data.regs mRegQF ∧ rem_k = 0 ∧
      ∃ c_ab : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_ab ∧
        c_ab.pc = abort2PC (r_B := r_B) R ∧
        c_ab.time ≤ c.time + (22 * P.n + 68) ∧
        c_ab.queries = c.queries ∧
        (∀ a ∈ c_ab.touched, a ∈ c.touched ∨ a < 2 ^ P.w)) ∨
    (1 ≤ c.data.regs mRegQF ∧ 1 ≤ rem_k ∧
      ∃ (c_R0 : RAMCfg R.r) (c_out : RAMCfg (mprimRegs R.r r_B)),
        ramLoad P.w snapR (BitCodec.encode kq) = some c_R0 ∧
        RAMDataFits P.w c_R0.data ∧
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
        c_out.pc = postPhase2PC (r_B := r_B) R ∧
        c_out.time ≤ c.time + (22 * P.n + 68) ∧
        c_out.queries = c.queries ∧
        (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
        ShcrSysInv P c_out.data ∧
        RPhaseInv P.w P.bankSz c_R0 c_out ∧
        c_out.data.regs mRegQF = c.data.regs mRegQF - 1 ∧
        c_out.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length ∧
        (∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
          c_out.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj) ∧
        c_out.data.regs mRegRem0 =
          (if k = 1 then c.data.regs mRegRem0 else c.data.regs mRegRem0 - 1) ∧
        c_out.data.regs mRegRem1 =
          (if k = 1 then c.data.regs mRegRem1 - 1 else c.data.regs mRegRem1) ∧
        (∀ a, a < 4 * P.bankSz ∨ (7 * P.bankSz ≤ a ∧ a < P.saveQBase) ∨
          P.saveQBase + (packBits P.w (true :: BitCodec.encode kq)).length ≤ a →
          c_out.data.mem a = c.data.mem a) ∧
        (∀ rg : Fin (mprimRegs R.r r_B),
          rg.val ∈ ([16, 17, 20, 21, 22, 23, 31, 47] : List ℕ) ∨ 304 + R.r ≤ rg.val →
          c_out.data.regs rg = c.data.regs rg)) := by
  dsimp only
  have hPowPos : 0 < 2 ^ P.w := Nat.pow_pos (by decide)
  let base := qHandler2PC (r_B := r_B) R
  obtain ⟨hH5, hPrep0⟩ := ProgAt.split_append hProg
  have hPrep : ProgAt p (base + 5)
      (prepKeyIndForRCode (abort2PC (r_B := r_B) R) (postPhase2PC (r_B := r_B) R) (base + 5)) := by
    simpa [base] using hPrep0
  by_cases hQF0 : c.data.regs mRegQF = 0
  · left
    let c1 : RAMCfg (mprimRegs R.r r_B) := ⟨base + 3, c.data, c.time + 1, c.queries, c.touched⟩
    let c2 : RAMCfg (mprimRegs R.r r_B) := ⟨base + 4, c1.data.set mRegPaused 0, c.time + 2, c.queries, c.touched⟩
    let c_fp : RAMCfg (mprimRegs R.r r_B) := ⟨finPrep2PC (r_B := r_B) R, c2.data, c.time + 3, c.queries, c.touched⟩
    have s0 : ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c1 := by
      simpa [hpc, c1, base] using exec_branch_eq_true c (by rw [hpc]; exact hH5 0 (by simp))
        (by rw [hQF0, hSys.rBank.shiftInv.1]) (by omega)
    have s1 : ramExec (spec := spec) P.w p maxTime c1 = ramExec (spec := spec) P.w p maxTime c2 :=
      exec_const c1 (by simpa [base, Nat.add_assoc] using hH5 3 (by simp)) hPowPos (by dsimp [c1]; omega)
    have s2 : ramExec (spec := spec) P.w p maxTime c2 = ramExec (spec := spec) P.w p maxTime c_fp :=
      exec_jump c2 (by simpa [base, Nat.add_assoc] using hH5 4 (by simp)) (by dsimp [c2]; omega)
    refine ⟨hQF0, c_fp, s0.trans (s1.trans s2), rfl, rfl, rfl, rfl,
      shcrSysInv_of_sysRegsEq hSys hSys.rBank.memFit (fun rg hrg => by
        dsimp [c_fp, c2, c1, RAMData.set]
        exact Function.update_of_ne (fun e => by have hv := congrArg Fin.val e; simp [IsSysInvReg, mRegPaused, mSys] at hv hrg; omega) _ _),
      rfl, by simp [c_fp, c2, c1, RAMData.set],
      fun rg hne => by simp [c_fp, c2, c1, RAMData.set, Function.update_of_ne hne]⟩
  · right
    exact exec_qHandler_decQF hLay (by simpa [base] using hH5 0 (by simp))
      (by simpa [base] using hH5 1 (by simp)) (by simpa [base] using hH5 2 (by simp))
      hPrep hpc hQF0 hSys hSnapFit hRegsR hMemR hUnp hALenLe hAPtrFit hQFFit hRemFit htime


/-! ### §2B. Response Packing, `segPostPre1`, `segHHandler1`, Stage-2 Boot/Entry, `segFinPrep2`, `deliverResp2Code` -/

private theorem and_one_eq_of_testBit_zero {n : ℕ} {b : Bool} (h : n.testBit 0 = b) :
    n &&& 1 = if b then 1 else 0 := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod] at h
  rw [Nat.and_one_is_mod]
  rcases hm : n % 2 with _ | k
  · rw [hm] at h; simp at h; subst h; rfl
  · have hk : k = 0 := by omega
    subst hk; rw [hm] at h; simp at h; subst h; rfl

private theorem progAt_advDispTree {r_R r_B : ℕ}
    {advBasePC qHandlerPC hHandlerPC abortPC : ℕ} {p_B : RAMProgram r_B}
    {p : RAMProgram (mprimRegs r_R r_B)}
    (hAdv : ProgAt p advBasePC
      (compileAdvMPrim .shifted advBasePC qHandlerPC hHandlerPC abortPC p_B)) :
    let qSites := advQuerySitesAux 0 p_B
    let dispPC := advMPrimDispBasePC .shifted advBasePC p_B
    ProgAt p dispPC
      (binTreeAux mRegARet mRegTmp mRegAVal (advDispFuel qSites.length) 0 dispPC
        (advDispLeaves (mEmbB (r_R := r_R)) advBasePC qSites)) := by
  let qSites := advQuerySitesAux 0 p_B
  let hSites := advHaltSitesAux 0 p_B
  let qStubsBase := advBasePC + p_B.length + 1
  let hStubsBase := qStubsBase + AdvMPrimMode.shifted.siteLen * qSites.length
  let dispBase := hStubsBase + 3 * hSites.length
  let leaves := advDispLeaves (mEmbB (r_R := r_R)) advBasePC qSites
  have hSplit : ProgAt p advBasePC
      (((KeyIndMPrimLink.compileAdvMPrimBodyAux AdvMPrimMode.shifted.siteLen advBasePC qStubsBase hStubsBase abortPC p_B.length 0 0 p_B ++
         KeyIndMPrimLink.compileAdvMPrimStubsAux .shifted advBasePC qHandlerPC abortPC p_B.length qStubsBase 0 qSites) ++
        compileHaltStubs (mEmbB (r_R := r_R)) mRegAPtr mRegALen hHandlerPC hSites) ++
       binTreeAux mRegARet mRegTmp mRegAVal (advDispFuel qSites.length) 0 dispBase leaves) := by
    simpa [compileAdvMPrim, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves,
      List.append_assoc] using hAdv
  obtain ⟨_, hTree0⟩ := ProgAt.split_append hSplit
  have hLenEq : advBasePC +
      (((KeyIndMPrimLink.compileAdvMPrimBodyAux (r_R := r_R) AdvMPrimMode.shifted.siteLen advBasePC qStubsBase hStubsBase abortPC p_B.length 0 0 p_B ++
         KeyIndMPrimLink.compileAdvMPrimStubsAux (r_R := r_R) .shifted advBasePC qHandlerPC abortPC p_B.length qStubsBase 0 qSites) ++
        compileHaltStubs (mEmbB (r_R := r_R)) mRegAPtr mRegALen hHandlerPC hSites)).length =
      dispBase := by
    simp only [List.length_append, KeyIndMPrimLink.compileAdvMPrimBodyAux_length,
      KeyIndMPrimLink.compileAdvMPrimStubsAux_length,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStubs_length]
    dsimp only [dispBase, hStubsBase, qStubsBase]
    omega
  rw [hLenEq] at hTree0
  exact hTree0

/-- Execute `concatRespToACode rRespPtr basePC ++ [ .jump dispPC ]` + `binTreeAux` at `dispPC`
in `≤ 42 * P.n + 604` steps, writing `packBits P.w ((true :: encode kq) ++ encode r_eff)` to
`c_B.data.regs outR` and `((true :: encode kq) ++ encode r_eff).length` to `mEmbB outLen`, and
jumping to `advBasePC + c_B.pc + 1` while leaving all memory `≥ 4 * P.bankSz` intact! -/
theorem exec_concatRespToA_disp {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B maxTime basePC advBasePC qHandlerPC hHandlerPC abortPC : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {rRespPtr : Fin (mprimRegs R.r r_B)}
    {c_B : RAMCfg r_B} {c : RAMCfg (mprimRegs R.r r_B)}
    {ptr len outR outLen : Fin r_B} {kSite : ℕ}
    {kq : KeyIndQuery S} {r_eff : KeyIndResponse}
    (hLay : ShcrLayoutOK P R p_B)
    (hRPtr : rRespPtr = mRegStageRO ∨ rRespPtr = mRegRPtr)
    (hProg : ProgAt p basePC
      (concatRespToACode rRespPtr basePC ++
        [ .jump (advMPrimDispBasePC .shifted advBasePC p_B) ]))
    (hAdv : ProgAt p advBasePC
      (compileAdvMPrim .shifted advBasePC qHandlerPC hHandlerPC abortPC p_B))
    (hpc : c.pc = basePC)
    (hSys : ShcrSysInv P c.data)
    (hQSaveL : c.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length)
    (hQSaveLe : 1 + (BitCodec.encode kq).length ≤ P.n + 1)
    (hSQMem : ∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
      c.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj)
    (hRespRange : 4 * P.bankSz ≤ c.data.regs rRespPtr ∧
      c.data.regs rRespPtr + wordsFor P.w (c.data.regs mRegRLen) ≤ 7 * P.bankSz)
    (hRLenLe : c.data.regs mRegRLen ≤ P.n)
    (hRespUnp : unpackWords P.w c.data.mem (c.data.regs rRespPtr) (c.data.regs mRegRLen) =
      BitCodec.encode r_eff)
    (hAOut : c.data.regs mRegAOut = c_B.data.regs outR)
    (hARet : c.data.regs mRegARet = kSite)
    (hkSite : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite] = (c_B.pc, ptr, len, outR, outLen))
    (hOutFit : c_B.data.regs outR +
      (packBits P.w ((true :: BitCodec.encode kq) ++ BitCodec.encode r_eff)).length ≤ 4 * P.bankSz)
    (hRegsB : ∀ j : Fin r_B, c.data.regs (mEmbB j) = c_B.data.regs j)
    (hMemLow : ∀ a < 4 * P.bankSz, c.data.mem a = c_B.data.mem a)
    (htime : c.time + (42 * P.n + 604) ≤ maxTime) :
    let bits := (true :: BitCodec.encode kq) ++ BitCodec.encode r_eff
    let ws := packBits P.w bits
    ∃ c_out : RAMCfg (mprimRegs R.r r_B),
      ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
      c_out.pc = advBasePC + (c_B.pc + 1) ∧
      c_out.time ≤ c.time + (42 * P.n + 604) ∧
      c_out.queries = c.queries ∧
      (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
      ShcrSysInv P c_out.data ∧
      (∀ j : Fin r_B,
        c_out.data.regs (mEmbB j) = Function.update c_B.data.regs outLen bits.length j) ∧
      (∀ a < 4 * P.bankSz,
        c_out.data.mem a = writeWords c_B.data.mem (c_B.data.regs outR) ws a) ∧
      (∀ a, 4 * P.bankSz ≤ a → c_out.data.mem a = c.data.mem a) ∧
      (∀ rg : Fin (mprimRegs R.r r_B),
        rg.val ∉ ([1, 24, 39, 40, 41] : List ℕ) → rg ≠ mEmbB outLen →
        c_out.data.regs rg = c.data.regs rg) := by
  dsimp only
  obtain ⟨hB60, hB16, hB11, _, _, hN16, hN20⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, _, _, _, _⟩ := shcrParams_addrs P
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hw1 : 1 ≤ P.w := by have := hLay.w_ge; omega
  have hPowPos : 0 < 2 ^ P.w := Nat.pow_pos (by decide)
  obtain ⟨hCR, hJmp0⟩ := ProgAt.split_append hProg
  have hJmp : ProgAt p (basePC + 45) [ .jump (advMPrimDispBasePC .shifted advBasePC p_B) ] := by
    simpa [concatRespToACode_length] using hJmp0
  have hCREq : concatRespToACode rRespPtr basePC =
      ([ .const mRegAVal 0 ] ++
       streamAppendCode mRegSaveQBase mRegQSaveL mRegAOut mRegAVal mRegZero mRegOne mRegWidth
         mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp (basePC + 1)) ++
      streamAppendCode rRespPtr mRegRLen mRegAOut mRegAVal mRegZero mRegOne mRegWidth
        mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp (basePC + 23) := rfl
  rw [hCREq] at hCR
  obtain ⟨hCR12, hSA2_0⟩ := ProgAt.split_append hCR
  obtain ⟨hC0, hSA1_0⟩ := ProgAt.split_append hCR12
  have hSA1 : ProgAt p (basePC + 1)
      (streamAppendCode mRegSaveQBase mRegQSaveL mRegAOut mRegAVal mRegZero mRegOne mRegWidth
        mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp (basePC + 1)) := by simpa using hSA1_0
  have hSA2 : ProgAt p (basePC + 23)
      (streamAppendCode rRespPtr mRegRLen mRegAOut mRegAVal mRegZero mRegOne mRegWidth
        mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp (basePC + 23)) := by
    simpa [streamAppendCode_length] using hSA2_0
  have hUnpSQ : unpackWords P.w c.data.mem P.saveQBase (1 + (BitCodec.encode kq).length) =
      true :: BitCodec.encode kq := by
    have hLenCons : 1 + (BitCodec.encode kq).length = (true :: BitCodec.encode kq).length := by
      simp [Nat.add_comm]
    rw [hLenCons]
    refine Eq.trans ?_
      (unpackWords_writeWords_packBits hw0 c.data.mem P.saveQBase (true :: BitCodec.encode kq))
    refine unpackWords_congr P.w P.saveQBase _ fun j hj => ?_
    have hjP : j < (packBits P.w (true :: BitCodec.encode kq)).length := by
      rwa [packBits_length hw0]
    rw [hSQMem j hjP, writeWords_in _ _ _ j hjP]
  have hWordsSQ : wordsFor P.w (1 + (BitCodec.encode kq).length) ≤ P.n / 64 + 4 := by
    unfold wordsFor; simp only [show P.w ≠ 0 by omega, ↓reduceIte]
    have h1 : 1 + (BitCodec.encode kq).length + P.w - 1 ≤ 64 * (P.n / 64 + 4) := by
      have := hLay.w_le; omega
    exact Nat.div_le_of_le_mul (le_trans h1 (Nat.mul_le_mul_right _ hLay.w_ge))
  have hWordsTot : (packBits P.w ((true :: BitCodec.encode kq) ++ BitCodec.encode r_eff)).length =
      wordsFor P.w ((1 + (BitCodec.encode kq).length) + c.data.regs mRegRLen) := by
    have hRLenEq : (BitCodec.encode r_eff).length = c.data.regs mRegRLen := by
      have hL := congrArg List.length hRespUnp
      rwa [unpackWords_length hw0, eq_comm] at hL
    rw [packBits_length hw0, List.length_append, List.length_cons, hRLenEq]
    congr 1; omega
  -- Step 1: `.const mRegAVal 0` + first `streamAppendCode` (from `P.saveQBase`)
  let c0 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨basePC + 1, c.data.set mRegAVal 0, c.time + 1, c.queries, c.touched⟩
  have s0 : ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c0 := by
    simpa [hpc, c0] using exec_const c (hpc ▸ (hC0 0 (by simp))) hPowPos (by omega)
  have hc0_sqb : c0.data.regs mRegSaveQBase = P.saveQBase := by
    simp [c0, RAMData.set, hSys.regSaveQBase]
  have hc0_qsl : c0.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length := by
    simp [c0, RAMData.set, hQSaveL]
  have hc0_aout : c0.data.regs mRegAOut = c_B.data.regs outR := by
    simp [c0, RAMData.set, hAOut]
  have hSARegs1 : StreamAppendRegs (r := mprimRegs R.r r_B)
      mRegSaveQBase mRegQSaveL mRegAOut mRegAVal mRegZero mRegOne mRegWidth
      mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp := by
    refine ⟨by simp [mRegAVal, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp, mSys, Fin.ext_iff],
      ?_⟩
    intro x hx hy
    simp [mRegSaveQBase, mRegQSaveL, mRegAOut, mRegZero, mRegOne, mRegWidth,
      mRegAVal, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp, mSys, Fin.ext_iff] at hx hy
    omega
  obtain ⟨c1, hExSA1, hpc1, hAV1, hMem1, hq1, hTc1, ht1, hRSA1⟩ :=
    streamAppendCode_exec (spec := spec) (w := P.w) (maxTime := maxTime) hw0 hSARegs1 hSA1
      c.data.mem [] c0 rfl
      (by simp [c0, RAMData.set, hSys.rBank.shiftInv.1])
      (by simp [c0, RAMData.set, hSys.rBank.shiftInv.2.1])
      (by simp [c0, RAMData.set, hSys.rBank.shiftInv.2.2.2.2.2.1])
      (by simp [c0, RAMData.set])
      (by dsimp [c0]; rw [packBits_nil, writeWords_nil])
      (Or.inr (by
        rw [hc0_aout, hc0_sqb, hc0_qsl, List.length_nil, Nat.zero_add, hSQB]
        have := wordsFor_mono P.w (Nat.le_add_right (1 + (BitCodec.encode kq).length) (c.data.regs mRegRLen))
        omega))
      (by rw [hc0_qsl]; unfold Fits; omega)
      (by rw [hc0_sqb, hc0_qsl, hSQB]; unfold Fits; omega)
      (by rw [hc0_qsl, List.length_nil, Nat.zero_add]; unfold Fits; omega)
      (by
        rw [hc0_aout, hc0_qsl, List.length_nil, Nat.zero_add]
        have := wordsFor_mono P.w (Nat.le_add_right (1 + (BitCodec.encode kq).length) (c.data.regs mRegRLen))
        unfold Fits; omega)
      (by dsimp only [c0]; rw [hc0_qsl]; omega)
  have hc0_mem : c0.data.mem = c.data.mem := rfl
  have hc0_time : c0.time = c.time + 1 := rfl
  have hc0_tc : c0.touched = c.touched := rfl
  rw [hc0_qsl, List.length_nil, Nat.zero_add] at hAV1
  rw [hc0_aout, hc0_sqb, hc0_qsl, hc0_mem, hUnpSQ, List.nil_append] at hMem1
  rw [hc0_sqb, hc0_qsl, hc0_aout, hc0_tc, List.length_nil, Nat.zero_add] at hTc1
  rw [hc0_qsl, hc0_time] at ht1
  -- Step 2: second `streamAppendCode` (from `rRespPtr`)
  have hSARegs2 : StreamAppendRegs (r := mprimRegs R.r r_B)
      rRespPtr mRegRLen mRegAOut mRegAVal mRegZero mRegOne mRegWidth
      mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp := by
    refine ⟨by simp [mRegAVal, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp, mSys, Fin.ext_iff],
      ?_⟩
    intro x hx hy
    rcases hRPtr with rfl | rfl <;>
      (simp [mRegStageRO, mRegRPtr, mRegRLen, mRegAOut, mRegZero, mRegOne, mRegWidth,
        mRegAVal, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp, mSys, Fin.ext_iff] at hx hy
       omega)
  have hc1_ro : ∀ rg : Fin (mprimRegs R.r r_B),
      rg.val ∉ ([1, 24, 39, 40, 41] : List ℕ) → c1.data.regs rg = c.data.regs rg := by
    intro rg hNot
    have hne : ∀ (u : ℕ) (hu : u < 304), u ∈ ([1, 24, 39, 40, 41] : List ℕ) → rg ≠ mSys u hu := by
      intro u _ huIn e; have hv := congrArg Fin.val e; simp [mSys] at hv; rw [hv] at hNot; exact hNot huIn
    rw [hRSA1 rg (by
      simp [mRegAVal, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp]
      exact ⟨hne 24 _ (by decide), hne 39 _ (by decide), hne 40 _ (by decide),
        hne 41 _ (by decide), hne 1 _ (by decide)⟩)]
    dsimp [c0, RAMData.set]
    apply Function.update_of_ne
    exact reg_ne_of_not_mem hNot (by simp [mRegAVal, mSys])
  have hc1_rptr : c1.data.regs rRespPtr = c.data.regs rRespPtr := by
    rcases hRPtr with rfl | rfl <;> exact hc1_ro _ (by simp [mSys])
  have hc1_rlen : c1.data.regs mRegRLen = c.data.regs mRegRLen := hc1_ro _ (by simp [mSys])
  have hc1_aout : c1.data.regs mRegAOut = c_B.data.regs outR :=
    (hc1_ro _ (by simp [mSys])).trans hAOut
  obtain ⟨c2, hExSA2, hpc2, hAV2, hMem2, hq2, hTc2, ht2, hRSA2⟩ :=
    streamAppendCode_exec (spec := spec) (w := P.w) (maxTime := maxTime) hw0 hSARegs2 hSA2
      c.data.mem (true :: BitCodec.encode kq) c1 hpc1
      (by rw [hc1_ro mRegZero (by simp [mSys])]; exact hSys.rBank.shiftInv.1)
      (by rw [hc1_ro mRegOne (by simp [mSys])]; exact hSys.rBank.shiftInv.2.1)
      (by rw [hc1_ro mRegWidth (by simp [mSys])]; exact hSys.rBank.shiftInv.2.2.2.2.2.1)
      (by rw [hAV1]; simp [Nat.add_comm])
      (by rw [hc1_aout]; exact hMem1)
      (Or.inr (by
        rw [hc1_aout, hc1_rptr, hc1_rlen,
          show (true :: BitCodec.encode kq).length = 1 + (BitCodec.encode kq).length by simp [Nat.add_comm],
          ← hWordsTot]
        omega))
      (by rw [hc1_rlen]; unfold Fits; omega)
      (by rw [hc1_rptr, hc1_rlen]; unfold Fits; omega)
      (by rw [hc1_rlen]; simp only [List.length_cons]; unfold Fits; omega)
      (by
        rw [hc1_aout, hc1_rlen,
          show (true :: BitCodec.encode kq).length = 1 + (BitCodec.encode kq).length by simp [Nat.add_comm],
          ← hWordsTot]
        unfold Fits; omega)
      (by rw [hc1_rlen]; omega)
  have hUnpResp1 : unpackWords P.w c1.data.mem (c1.data.regs rRespPtr) (c1.data.regs mRegRLen) =
      BitCodec.encode r_eff := by
    rw [hc1_rptr, hc1_rlen, ← hRespUnp]
    refine unpackWords_congr P.w (c.data.regs rRespPtr) (c.data.regs mRegRLen) fun j _ => ?_
    rw [hMem1, writeWords_out _ (c_B.data.regs outR) _ _ (by
      rw [packBits_length hw0,
        show (true :: BitCodec.encode kq).length = 1 + (BitCodec.encode kq).length by simp [Nat.add_comm]]
      have := wordsFor_mono P.w (Nat.le_add_right (1 + (BitCodec.encode kq).length) (c.data.regs mRegRLen))
      omega)]
  rw [hc1_rlen] at hAV2
  rw [hUnpResp1, hc1_aout] at hMem2
  rw [hc1_aout, hc1_rlen] at hTc2
  rw [hc1_rlen] at ht2
  -- Step 3: `.jump dispPC` + `binTreeAux_exec`
  let dispPC := advMPrimDispBasePC .shifted advBasePC p_B
  let qSites := advQuerySitesAux 0 p_B
  let leaves := advDispLeaves (mEmbB (r_R := R.r)) advBasePC qSites
  let c3 : RAMCfg (mprimRegs R.r r_B) := ⟨dispPC, c2.data, c2.time + 1, c2.queries, c2.touched⟩
  have s3 : ramExec (spec := spec) P.w p maxTime c2 = ramExec (spec := spec) P.w p maxTime c3 := by
    have hpJ : p[c2.pc]? = some (.jump dispPC) := by
      rw [hpc2]; simpa [Nat.add_assoc, dispPC] using hJmp 0 (by simp)
    simpa [c3] using exec_jump c2 hpJ (by omega)
  have hLeavesLen : leaves.length = qSites.length := by simp [leaves, advDispLeaves]
  have hkLeaves : kSite < leaves.length := by rw [hLeavesLen]; exact hkSite
  have hQSitesLe : qSites.length ≤ p_B.length := advQuerySitesAux_length_le 0 p_B
  have hFuelLeW : advDispFuel qSites.length ≤ P.w :=
    advDispFuel_le_of_lt_pow hw1 (lt_of_le_of_lt hQSitesLe hLay.p_B_fit)
  have hARet3 : c3.data.regs mRegARet = 0 + kSite := by
    dsimp [c3]
    rw [hRSA2 mRegARet (by simp [mRegARet, mRegAVal, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp, mSys, Fin.ext_iff]),
        hc1_ro mRegARet (by simp [mSys]), hARet, Nat.zero_add]
  obtain ⟨c_out, hExTree, hpcOut, hMemOut, hqOut, hTcOut, htOut, hOutLenSet, hRTree⟩ :=
    binTreeAux_exec (spec := spec) (w := P.w) (maxTime := maxTime)
      mRegARet mRegTmp mRegAVal (mSys_ne (by decide)) (mSys_ne (by decide))
      (advDispFuel qSites.length) 0 dispPC leaves kSite hkLeaves
      (by rw [hLeavesLen]; exact le_two_pow_advDispFuel qSites.length)
      (by rw [Nat.zero_add, hLeavesLen]; unfold Fits; exact lt_of_le_of_lt hQSitesLe hLay.p_B_fit)
      (progAt_advDispTree hAdv)
      c3 rfl hARet3 (by dsimp [c3]; have := hLay.w_le; omega)
  have hLeafEq : leaves[kSite] = (mEmbB outLen, advBasePC + c_B.pc + 1) := by
    simp only [leaves, advDispLeaves, List.getElem_map, qSites, hSiteEq]
  have hLeaf1 : (leaves[kSite]).1 = mEmbB outLen := congrArg Prod.fst hLeafEq
  have hLeaf2 : (leaves[kSite]).2 = advBasePC + (c_B.pc + 1) := by
    rw [congrArg Prod.snd hLeafEq]; omega
  have hRegNonScratch : ∀ rg : Fin (mprimRegs R.r r_B),
      rg.val ∉ ([1, 24, 39, 40, 41] : List ℕ) → rg ≠ mEmbB outLen →
      c_out.data.regs rg = c.data.regs rg := by
    intro rg hNot hNeOut
    have hne1 : rg ≠ mRegTmp := by
      intro e; have hv := congrArg Fin.val e; simp [mSys] at hv; rw [hv] at hNot; exact hNot (by decide)
    rw [hRTree rg hne1 (by rwa [hLeaf1])]
    dsimp [c3]
    have hne : ∀ (u : ℕ) (hu : u < 304), u ∈ ([1, 24, 39, 40, 41] : List ℕ) → rg ≠ mSys u hu := by
      intro u _ huIn e; have hv := congrArg Fin.val e; simp [mSys] at hv; rw [hv] at hNot; exact hNot huIn
    rw [hRSA2 rg (by
      simp [mRegAVal, mRegStreamIdx, mRegStreamT1, mRegStreamT2, mRegTmp]
      exact ⟨hne 24 _ (by decide), hne 39 _ (by decide), hne 40 _ (by decide),
        hne 41 _ (by decide), hne 1 _ (by decide)⟩)]
    exact hc1_ro rg hNot
  have hMFOut : ∀ x, c_out.data.mem x < 2 ^ P.w := by
    intro x
    rw [hMemOut]; dsimp [c3]; rw [hMem2]
    by_cases hxIn : c_B.data.regs outR ≤ x ∧
        x < c_B.data.regs outR + (packBits P.w ((true :: BitCodec.encode kq) ++ BitCodec.encode r_eff)).length
    · have hxEq : c_B.data.regs outR + (x - c_B.data.regs outR) = x := by omega
      rw [← hxEq, writeWords_in _ _ _ (x - c_B.data.regs outR) (by omega)]
      exact packBits_mem_lt _ (List.getElem_mem _)
    · rw [writeWords_out _ _ _ x (by omega)]
      exact hSys.rBank.memFit x
  have hSysOut : ShcrSysInv P c_out.data :=
    shcrSysInv_of_sysRegsEq hSys hMFOut fun rg hrg =>
      hRegNonScratch rg
        (by intro hIn; simp [IsSysInvReg] at hIn hrg; omega)
        (by intro e; have hv := congrArg Fin.val e; simp [IsSysInvReg, mEmbB] at hv hrg; omega)
  refine ⟨c_out, s0.trans (hExSA1.trans (hExSA2.trans (s3.trans hExTree))),
    hpcOut.trans hLeaf2,
    by dsimp only [c3] at htOut; have := hLay.w_le; omega,
    by rw [hqOut]; dsimp [c3]; rw [hq2, hq1],
    ?_, hSysOut, ?_, ?_, ?_, hRegNonScratch⟩
  · intro a ha
    rw [hTcOut] at ha; dsimp [c3] at ha
    rcases Finset.mem_union.1 (hTc2 ha) with ha21 | haOutR
    · rcases Finset.mem_union.1 ha21 with ha1 | haRP
      · rcases Finset.mem_union.1 (hTc1 ha1) with ha11 | haOutR1
        · rcases Finset.mem_union.1 ha11 with ha0 | haSQ
          · exact Or.inl ha0
          · rw [Finset.mem_Ico, hSQB] at haSQ; exact Or.inr (by omega)
        · rw [Finset.mem_Ico] at haOutR1
          have := wordsFor_mono P.w (Nat.le_add_right (1 + (BitCodec.encode kq).length) (c.data.regs mRegRLen))
          exact Or.inr (by omega)
      · rw [Finset.mem_Ico, hc1_rptr] at haRP; exact Or.inr (by omega)
    · rw [Finset.mem_Ico] at haOutR
      rw [show (true :: BitCodec.encode kq).length = 1 + (BitCodec.encode kq).length by simp [Nat.add_comm],
        ← hWordsTot] at haOutR
      exact Or.inr (by omega)
  · intro j
    by_cases hj : j = outLen
    · subst hj
      rw [← hLeaf1, hOutLenSet]
      dsimp [c3]
      have hRLenEq : (BitCodec.encode r_eff).length = c.data.regs mRegRLen := by
        have hL := congrArg List.length hRespUnp
        rwa [unpackWords_length hw0, eq_comm] at hL
      rw [hAV2, Function.update_self, List.length_append, hRLenEq]
      simp [Nat.add_assoc, Nat.add_comm]
    · rw [Function.update_of_ne hj,
          hRegNonScratch (mEmbB j) (by simp [mEmbB]; omega)
            (fun e => hj (KeyIndMPrimLink.mEmbB_injective e)),
          hRegsB j]
  · intro a ha
    rw [hMemOut]; dsimp [c3]
    simp only [List.cons_append] at hMem2 ⊢
    rw [hMem2]
    by_cases haIn : c_B.data.regs outR ≤ a ∧
        a < c_B.data.regs outR + (packBits P.w (true :: (BitCodec.encode kq ++ BitCodec.encode r_eff))).length
    · have haEq : c_B.data.regs outR + (a - c_B.data.regs outR) = a := by omega
      rw [← haEq, writeWords_in _ _ _ (a - c_B.data.regs outR) (by omega),
          writeWords_in _ _ _ (a - c_B.data.regs outR) (by omega)]
    · rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega)]
      exact hMemLow a ha
  · intro a ha
    rw [hMemOut]; dsimp [c3]; rw [hMem2, writeWords_out _ _ _ a (by omega)]

/-- `5`-instruction response-length clamp at `mRegStageRO` (`> P.nCap` -> `[false, false] = encode noneResp`). -/
private theorem exec_clampRespCode {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B maxTime clPC : ℕ} {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c : RAMCfg (mprimRegs R.r r_B)}
    {kq : KeyIndQuery S} {respBits : List Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hProg : ProgAt p clPC
      [ .const mRegTmp P.nCap,
        .branch (.lt mRegTmp mRegRLen) (clPC + 3),
        .jump (clPC + 5),
        .store mRegStageRO mRegZero,
        .const mRegRLen 2 ])
    (hpc : c.pc = clPC)
    (hSys : ShcrSysInv P c.data)
    (hWordsLe : wordsFor P.w (c.data.regs mRegRLen) ≤ P.bankSz)
    (hRespUnp : unpackWords P.w c.data.mem (6 * P.bankSz) (c.data.regs mRegRLen) = respBits)
    (hRespCanon : respBits = BitCodec.encode (decodeOrDefault KeyIndResponse.noneResp respBits))
    (htime : c.time + 5 ≤ maxTime) :
    let r_eff : KeyIndResponse :=
      if P.n < respBits.length then KeyIndResponse.noneResp
      else decodeOrDefault KeyIndResponse.noneResp respBits
    ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r_eff ∧
    ∃ c' : RAMCfg (mprimRegs R.r r_B),
      ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c' ∧
      c'.pc = clPC + 5 ∧
      c'.time ≤ c.time + 5 ∧
      c'.queries = c.queries ∧
      (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
      ShcrSysInv P c'.data ∧
      c'.data.regs mRegRLen ≤ P.n ∧
      wordsFor P.w (c'.data.regs mRegRLen) ≤ P.bankSz ∧
      unpackWords P.w c'.data.mem (6 * P.bankSz) (c'.data.regs mRegRLen) =
        BitCodec.encode r_eff ∧
      (∀ a, a < 6 * P.bankSz ∨ 7 * P.bankSz ≤ a → c'.data.mem a = c.data.mem a) ∧
      (∀ rg : Fin (mprimRegs R.r r_B),
        rg ≠ mRegTmp → rg ≠ mRegRLen → c'.data.regs rg = c.data.regs rg) := by
  dsimp only
  obtain ⟨hB60, hB16, _, _, hNCap, hN16, hN20⟩ := hLay.bounds
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hPowPos : 0 < 2 ^ P.w := Nat.pow_pos (by decide)
  have hRLenEq : c.data.regs mRegRLen = respBits.length := by
    have hL := congrArg List.length hRespUnp; rwa [unpackWords_length hw0] at hL
  have hShort := shortAnsAt_clamp_eff (S := S) (n := P.n) (kq := kq) (by omega) hRespCanon
  let c1 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨clPC + 1, c.data.set mRegTmp P.nCap, c.time + 1, c.queries, c.touched⟩
  have s0 : ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c1 := by
    simpa [hpc, c1] using exec_const c (hpc ▸ (hProg 0 (by simp))) (by unfold Fits; rw [hNCap]; omega) (by omega)
  have hTmp1 : c1.data.regs mRegTmp = P.n := by simp [c1, RAMData.set, hNCap]
  have hRL1 : c1.data.regs mRegRLen = respBits.length := by simp [c1, RAMData.set, hRLenEq]
  by_cases hGt : P.n < respBits.length
  · let c2 : RAMCfg (mprimRegs R.r r_B) := ⟨clPC + 3, c1.data, c.time + 2, c.queries, c.touched⟩
    have s1 := exec_branch_lt_true (spec := spec) (w := P.w) (maxTime := maxTime) c1
      (by simpa [Nat.add_assoc] using hProg 1 (by simp)) (by rw [hTmp1, hRL1]; exact hGt) (by dsimp [c1]; omega)
    let tail2 : RAMProgram (mprimRegs R.r r_B) := [.store mRegStageRO mRegZero, .const mRegRLen 2]
    have hPTail : ProgAt p (clPC + 3) tail2 := fun j hj => by
      have : j = 0 ∨ j = 1 := by simp [tail2] at hj; omega
      rcases this with rfl | rfl
      · simpa [tail2, Nat.add_assoc] using hProg 3 (by simp)
      · simpa [tail2, Nat.add_assoc] using hProg 4 (by simp)
    have hSafe2 : StraightSafe P.w tail2 c2 := by
      simp [tail2, StraightSafe, StraightSafe1, Fits]; omega
    set c4 := straightExec tail2 c2
    have hEx2 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) hPTail hSafe2 (by simp [tail2, c2]; omega)
    have hnw2 : wordsFor P.w 2 = 1 := wordsFor_one_of_le hw0 (by omega) (by have := hLay.w_ge; omega)
    have hRL4 : c4.data.regs mRegRLen = 2 := by simp [c4, tail2, straightExec, straightStep1, RAMData.set]
    have hUnp2 : unpackWords P.w c4.data.mem (6 * P.bankSz) 2 = [false, false] :=
      unpackWords_zero_replicate hw0 c4.data.mem (6 * P.bankSz) 2 (by have := hLay.w_ge; omega)
        (by simp [c4, tail2, c2, c1, straightExec, straightStep1, RAMData.set, hSys.rBank.regStageRO, hSys.rBank.shiftInv.1])
    have hneSRO : (mRegStageRO : Fin (mprimRegs R.r r_B)) ≠ mRegTmp := mSys_ne (by decide)
    have hneZ : (mRegZero : Fin (mprimRegs R.r r_B)) ≠ mRegTmp := mSys_ne (by decide)
    refine ⟨hShort, c4, s0.trans (s1.trans hEx2), by rw [straightExec_pc hSafe2]; rfl,
      by rw [straightExec_time hSafe2]; dsimp [tail2, c2]; omega, straightExec_queries hSafe2,
      fun a ha => by
        simp only [c4, tail2, c2, c1, straightExec, straightStep1, RAMData.set,
          Function.update_of_ne hneSRO, hSys.rBank.regStageRO, Finset.mem_insert] at ha
        rcases ha with rfl | hc; exact Or.inr (by omega); exact Or.inl hc,
      shcrSysInv_of_sysRegsEq hSys
        (fun x => by
          simp only [c4, tail2, c2, c1, straightExec, straightStep1, RAMData.set,
            Function.update_of_ne hneSRO, Function.update_of_ne hneZ, hSys.rBank.regStageRO, hSys.rBank.shiftInv.1]
          by_cases hx : x = 6 * P.bankSz
          · subst hx; simp [hPowPos]
          · rw [Function.update_of_ne hx]; exact hSys.rBank.memFit x)
        (fun rg hrg => by
          have hne1 : rg ≠ mRegTmp := fun e => by have := congrArg Fin.val e; simp [IsSysInvReg, mRegTmp, mSys] at this hrg; omega
          have hne2 : rg ≠ mRegRLen := fun e => by have := congrArg Fin.val e; simp [IsSysInvReg, mRegRLen, mSys] at this hrg; omega
          simp [c4, tail2, c2, c1, straightExec, straightStep1, RAMData.set, Function.update_of_ne hne2, Function.update_of_ne hne1]),
      by rw [hRL4]; omega, by rw [hRL4, hnw2]; omega,
      by simp only [hGt, ↓reduceIte]; rw [hRL4, hUnp2, encode_noneResp_eq],
      fun a ha => by
        simp only [c4, tail2, c2, c1, straightExec, straightStep1, RAMData.set,
          Function.update_of_ne hneSRO, hSys.rBank.regStageRO]
        exact Function.update_of_ne (by omega) _ _,
      fun rg hne1 hne2 => by
        simp [c4, tail2, c2, c1, straightExec, straightStep1, RAMData.set, Function.update_of_ne hne2, Function.update_of_ne hne1]⟩
  · have hLeN : respBits.length ≤ P.n := Nat.le_of_not_lt hGt
    let c2 : RAMCfg (mprimRegs R.r r_B) := ⟨clPC + 2, c1.data, c.time + 2, c.queries, c.touched⟩
    let c3 : RAMCfg (mprimRegs R.r r_B) := ⟨clPC + 5, c1.data, c.time + 3, c.queries, c.touched⟩
    have s1 := exec_branch_lt_false (spec := spec) (w := P.w) (maxTime := maxTime) c1
      (by simpa [Nat.add_assoc] using hProg 1 (by simp)) (by rw [hTmp1, hRL1]; exact hGt) (by dsimp [c1]; omega)
    have s2 := exec_jump (spec := spec) (w := P.w) (maxTime := maxTime) c2
      (by simpa [Nat.add_assoc] using hProg 2 (by simp)) (by dsimp [c2]; omega)
    refine ⟨hShort, c3, s0.trans (s1.trans s2), rfl, by dsimp [c3]; omega, rfl, fun _ ha => Or.inl ha,
      shcrSysInv_of_sysRegsEq hSys hSys.rBank.memFit (fun rg hrg => by
        dsimp [c3, c1, RAMData.set]
        exact Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp [IsSysInvReg, mRegTmp, mSys] at this hrg; omega) _ _),
      by simp [c3, c1, RAMData.set, hRLenEq, hLeN], by simpa [c3, c1, RAMData.set] using hWordsLe,
      by simp only [hGt, ↓reduceIte, c3, c1, RAMData.set, Function.update_of_ne (mSys_ne (by decide) : mRegRLen ≠ mRegTmp)]
         rw [hRespUnp, ← hRespCanon],
      fun _ _ => rfl, fun rg hne1 _ => by simp [c3, c1, RAMData.set, Function.update_of_ne hne1]⟩

/-- Execute `deliverResp2Code P.nCap disp basePC` (`53` instructions, `≤ 42 * P.n + 610` steps):
clamps `respBits` to `KeyIndResponse.noneResp` when `P.n < respBits.length` via `mRegRPtr := mRegStageRO`
(leaving bank 4 `4 * P.bankSz .. 5 * P.bankSz` completely untouched!), packs `(true :: encode kq) ++
encode r_eff` into `c_B.data.regs outR`, and jumps to `advBasePC + (c_B.pc + 1)`. -/
theorem exec_deliverResp2Code {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B maxTime basePC advBasePC qHandlerPC hHandlerPC abortPC : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c_B : RAMCfg r_B} {c : RAMCfg (mprimRegs R.r r_B)}
    {ptr len outR outLen : Fin r_B} {kSite : ℕ}
    {kq : KeyIndQuery S} {respBits : List Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hProg : ProgAt p basePC
      (deliverResp2Code P.nCap (advMPrimDispBasePC .shifted advBasePC p_B) basePC))
    (hAdv : ProgAt p advBasePC
      (compileAdvMPrim .shifted advBasePC qHandlerPC hHandlerPC abortPC p_B))
    (hpc : c.pc = basePC)
    (hSys : ShcrSysInv P c.data)
    (hQSaveL : c.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length)
    (hQSaveLe : 1 + (BitCodec.encode kq).length ≤ P.n + 1)
    (hSQMem : ∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
      c.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj)
    (hROutRange : 4 * P.bankSz ≤ c.data.regs mRegROutR ∧
      c.data.regs mRegROutR + wordsFor P.w (c.data.regs mRegRLen) ≤ 5 * P.bankSz)
    (hRespUnp : unpackWords P.w c.data.mem (c.data.regs mRegROutR) (c.data.regs mRegRLen) = respBits)
    (hRespCanon : respBits = BitCodec.encode (decodeOrDefault KeyIndResponse.noneResp respBits))
    (hAOut : c.data.regs mRegAOut = c_B.data.regs outR)
    (hARet : c.data.regs mRegARet = kSite)
    (hkSite : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite] = (c_B.pc, ptr, len, outR, outLen))
    (hOutFitAll : ∀ r : KeyIndResponse, ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r →
      c_B.data.regs outR +
        (packBits P.w ((true :: BitCodec.encode kq) ++ BitCodec.encode r)).length ≤ 4 * P.bankSz)
    (hRegsB : ∀ j : Fin r_B, c.data.regs (mEmbB j) = c_B.data.regs j)
    (hMemLow : ∀ a < 4 * P.bankSz, c.data.mem a = c_B.data.mem a)
    (htime : c.time + (42 * P.n + 610) ≤ maxTime) :
    let r_eff : KeyIndResponse :=
      if P.n < respBits.length then KeyIndResponse.noneResp
      else decodeOrDefault KeyIndResponse.noneResp respBits
    let bits := (true :: BitCodec.encode kq) ++ BitCodec.encode r_eff
    let ws := packBits P.w bits
    ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r_eff ∧
    ∃ c_out : RAMCfg (mprimRegs R.r r_B),
      ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
      c_out.pc = advBasePC + (c_B.pc + 1) ∧
      c_out.time ≤ c.time + (42 * P.n + 610) ∧
      c_out.queries = c.queries ∧
      (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
      ShcrSysInv P c_out.data ∧
      (∀ j : Fin r_B,
        c_out.data.regs (mEmbB j) = Function.update c_B.data.regs outLen bits.length j) ∧
      (∀ a < 4 * P.bankSz,
        c_out.data.mem a = writeWords c_B.data.mem (c_B.data.regs outR) ws a) ∧
      (∀ a, (4 * P.bankSz ≤ a ∧ a < 6 * P.bankSz) ∨ 7 * P.bankSz ≤ a →
        c_out.data.mem a = c.data.mem a) ∧
      (∀ rg : Fin (mprimRegs R.r r_B),
        rg.val ∉ ([1, 24, 25, 26, 39, 40, 41] : List ℕ) → rg ≠ mEmbB outLen →
        c_out.data.regs rg = c.data.regs rg) := by
  dsimp only
  obtain ⟨hB60, hB16, hB11, _, hNCap, hN16, hN20⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, _, _, _, _⟩ := shcrParams_addrs P
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hPowPos : 0 < 2 ^ P.w := Nat.pow_pos (by decide)
  have hRLenEq : c.data.regs mRegRLen = respBits.length := by
    have hL := congrArg List.length hRespUnp
    rwa [unpackWords_length hw0] at hL
  let disp := advMPrimDispBasePC .shifted advBasePC p_B
  have hDelEq : deliverResp2Code (r_R := R.r) (r_B := r_B) P.nCap disp basePC =
      [ .copy mRegRPtr mRegROutR,
        .const mRegTmp P.nCap,
        .branch (.lt mRegTmp mRegRLen) (basePC + 4),
        .jump (basePC + 7),
        .copy mRegRPtr mRegStageRO,
        .store mRegStageRO mRegZero,
        .const mRegRLen 2 ] ++
      (concatRespToACode mRegRPtr (basePC + 7) ++ [ .jump disp ]) := by
    dsimp only [deliverResp2Code]; simp only [List.append_assoc]
  rw [hDelEq] at hProg
  obtain ⟨hHead, hTail0⟩ := ProgAt.split_append hProg
  have hTail : ProgAt p (basePC + 7)
      (concatRespToACode mRegRPtr (basePC + 7) ++ [ .jump disp ]) := by
    simpa using hTail0
  have hShort := shortAnsAt_clamp_eff (S := S) (n := P.n) (kq := kq) (by omega) hRespCanon
  let pre2 : RAMProgram (mprimRegs R.r r_B) := [.copy mRegRPtr mRegROutR, .const mRegTmp P.nCap]
  have hPPre2 : ProgAt p basePC pre2 := fun j hj => by
    have : j = 0 ∨ j = 1 := by simp [pre2] at hj; omega
    rcases this with rfl | rfl
    · simpa [pre2] using hHead 0 (by simp)
    · simpa [pre2] using hHead 1 (by simp)
  have hSafePre2 : StraightSafe P.w pre2 c := by
    simp [pre2, StraightSafe, StraightSafe1, Fits, hNCap]; omega
  set c2 := straightExec pre2 c
  have hExPre2 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpc ▸ hPPre2) hSafePre2 (by simp [pre2]; omega)
  have hpc2 : c2.pc = basePC + 2 := by rw [straightExec_pc hSafePre2, hpc]; rfl
  have hTmp2 : c2.data.regs mRegTmp = P.n := by simp [c2, pre2, straightExec, straightStep1, RAMData.set, hNCap]
  have hRL2 : c2.data.regs mRegRLen = respBits.length := by simp [c2, pre2, straightExec, straightStep1, RAMData.set, hRLenEq]
  let r_eff : KeyIndResponse :=
    if P.n < respBits.length then KeyIndResponse.noneResp
    else decodeOrDefault KeyIndResponse.noneResp respBits
  have hMid : ∃ cm : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c2 = ramExec (spec := spec) P.w p maxTime cm ∧
        cm.pc = basePC + 7 ∧ cm.time ≤ c.time + 6 ∧ cm.queries = c.queries ∧
        (∀ a ∈ cm.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧ ShcrSysInv P cm.data ∧
        4 * P.bankSz ≤ cm.data.regs mRegRPtr ∧
        cm.data.regs mRegRPtr + wordsFor P.w (cm.data.regs mRegRLen) ≤ 7 * P.bankSz ∧
        cm.data.regs mRegRLen ≤ P.n ∧
        unpackWords P.w cm.data.mem (cm.data.regs mRegRPtr) (cm.data.regs mRegRLen) = BitCodec.encode r_eff ∧
        (∀ a, a < 6 * P.bankSz ∨ 7 * P.bankSz ≤ a → cm.data.mem a = c.data.mem a) ∧
        (∀ rg : Fin (mprimRegs R.r r_B), rg.val ∉ ([1, 25, 26] : List ℕ) → cm.data.regs rg = c.data.regs rg) := by
    by_cases hGt : P.n < respBits.length
    · let c3 : RAMCfg (mprimRegs R.r r_B) := ⟨basePC + 4, c2.data, c2.time + 1, c2.queries, c2.touched⟩
      have s2 : ramExec (spec := spec) P.w p maxTime c2 = ramExec (spec := spec) P.w p maxTime c3 := by
        simpa [hpc2, c3] using exec_branch_lt_true (spec := spec) (w := P.w) (maxTime := maxTime) c2
          (hpc2 ▸ hHead 2 (by simp)) (by rw [hTmp2, hRL2]; exact hGt)
          (by rw [straightExec_time hSafePre2]; simp [pre2]; omega)
      let tail3 : RAMProgram (mprimRegs R.r r_B) :=
        [.copy mRegRPtr mRegStageRO, .store mRegStageRO mRegZero, .const mRegRLen 2]
      have hPTail3 : ProgAt p (basePC + 4) tail3 := fun j hj => by
        have : j = 0 ∨ j = 1 ∨ j = 2 := by simp [tail3] at hj; omega
        rcases this with rfl | rfl | rfl
        · simpa [tail3, Nat.add_assoc] using hHead 4 (by simp)
        · simpa [tail3, Nat.add_assoc] using hHead 5 (by simp)
        · simpa [tail3, Nat.add_assoc] using hHead 6 (by simp)
      have hSafe3 : StraightSafe P.w tail3 c3 := by
        simp [tail3, StraightSafe, StraightSafe1, Fits]; omega
      set c6 := straightExec tail3 c3
      have hEx3 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) hPTail3 hSafe3
        (by dsimp [c3, tail3]; rw [straightExec_time hSafePre2]; dsimp [pre2]; omega)
      have hnw2 : wordsFor P.w 2 = 1 := wordsFor_one_of_le hw0 (by omega) (by have := hLay.w_ge; omega)
      have hRP6 : c6.data.regs mRegRPtr = 6 * P.bankSz := by
        simp [c6, tail3, c3, c2, pre2, straightExec, straightStep1, RAMData.set, hSys.rBank.regStageRO]
      have hRL6 : c6.data.regs mRegRLen = 2 := by simp [c6, tail3, straightExec, straightStep1, RAMData.set]
      have hUnp6 : unpackWords P.w c6.data.mem (6 * P.bankSz) 2 = [false, false] :=
        unpackWords_zero_replicate hw0 c6.data.mem (6 * P.bankSz) 2 (by have := hLay.w_ge; omega)
          (by simp [c6, tail3, c3, c2, pre2, straightExec, straightStep1, RAMData.set, hSys.rBank.regStageRO, hSys.rBank.shiftInv.1])
      have hReg6 : ∀ rg : Fin (mprimRegs R.r r_B), rg.val ∉ ([1, 25, 26] : List ℕ) → c6.data.regs rg = c.data.regs rg := fun rg hNot =>
        (straightExec_reg_of_not_mem hSafe3 (by
          simp only [tail3, writtenRegs, writtenReg1, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨reg_ne_of_not_mem hNot (by simp [mRegRPtr, mSys]), reg_ne_of_not_mem hNot (by simp [mRegRLen, mSys])⟩)).trans
          (straightExec_reg_of_not_mem hSafePre2 (by
            simp only [pre2, writtenRegs, writtenReg1, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨reg_ne_of_not_mem hNot (by simp [mRegRPtr, mSys]), reg_ne_of_not_mem hNot (by simp [mRegTmp, mSys])⟩))
      refine ⟨c6, s2.trans hEx3, by rw [straightExec_pc hSafe3]; rfl,
        by rw [straightExec_time hSafe3]; dsimp [c3, tail3]; rw [straightExec_time hSafePre2]; dsimp [pre2]; omega,
        (straightExec_queries hSafe3).trans (straightExec_queries hSafePre2),
        fun a ha => by
          simp only [c6, tail3, c3, c2, pre2, straightExec, straightStep1, RAMData.set, Finset.mem_insert] at ha
          rw [Function.update_of_ne (mSys_ne (by decide)), Function.update_of_ne (mSys_ne (by decide)),
            Function.update_of_ne (mSys_ne (by decide)), hSys.rBank.regStageRO] at ha
          rcases ha with rfl | hc; exact Or.inr (by omega); exact Or.inl hc,
        shcrSysInv_of_sysRegsEq hSys
          (fun x => by
            simp only [c6, tail3, c3, c2, pre2, straightExec, straightStep1, RAMData.set,
              Function.update_of_ne (mSys_ne (by decide) : mRegStageRO ≠ mRegRPtr),
              Function.update_of_ne (mSys_ne (by decide) : mRegStageRO ≠ mRegTmp),
              Function.update_of_ne (mSys_ne (by decide) : mRegZero ≠ mRegRPtr),
              Function.update_of_ne (mSys_ne (by decide) : mRegZero ≠ mRegTmp),
              hSys.rBank.regStageRO, hSys.rBank.shiftInv.1]
            by_cases hx : x = 6 * P.bankSz
            · subst hx; simp [hPowPos]
            · rw [Function.update_of_ne hx]; exact hSys.rBank.memFit x)
          (fun rg hrg => hReg6 rg (fun hIn => by simp [IsSysInvReg] at hIn hrg; omega)),
        by rw [hRP6]; omega, by rw [hRP6, hRL6, hnw2]; omega, by rw [hRL6]; omega,
        by dsimp [r_eff]; simp only [hGt, ↓reduceIte]; rw [hRP6, hRL6, hUnp6, encode_noneResp_eq],
        fun a ha => by
          simp only [c6, tail3, c3, c2, pre2, straightExec, straightStep1, RAMData.set,
            Function.update_of_ne (mSys_ne (by decide) : mRegStageRO ≠ mRegRPtr),
            Function.update_of_ne (mSys_ne (by decide) : mRegStageRO ≠ mRegTmp), hSys.rBank.regStageRO]
          exact Function.update_of_ne (by omega) _ _,
        hReg6⟩
    · have hLeN : respBits.length ≤ P.n := Nat.le_of_not_lt hGt
      let c3 : RAMCfg (mprimRegs R.r r_B) := ⟨basePC + 3, c2.data, c2.time + 1, c2.queries, c2.touched⟩
      let c4 : RAMCfg (mprimRegs R.r r_B) := ⟨basePC + 7, c2.data, c2.time + 2, c2.queries, c2.touched⟩
      have s2 : ramExec (spec := spec) P.w p maxTime c2 = ramExec (spec := spec) P.w p maxTime c3 := by
        simpa [hpc2, c3] using exec_branch_lt_false (spec := spec) (w := P.w) (maxTime := maxTime) c2
          (hpc2 ▸ hHead 2 (by simp)) (by rw [hTmp2, hRL2]; exact hGt)
          (by rw [straightExec_time hSafePre2]; simp [pre2]; omega)
      have s3 : ramExec (spec := spec) P.w p maxTime c3 = ramExec (spec := spec) P.w p maxTime c4 :=
        exec_jump c3 (by simpa [Nat.add_assoc] using hHead 3 (by simp))
          (by dsimp [c3]; rw [straightExec_time hSafePre2]; simp [pre2]; omega)
      have hReg4 : ∀ rg : Fin (mprimRegs R.r r_B), rg.val ∉ ([1, 25, 26] : List ℕ) → c4.data.regs rg = c.data.regs rg := fun rg hNot =>
        straightExec_reg_of_not_mem hSafePre2 (by
          simp only [pre2, writtenRegs, writtenReg1, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨reg_ne_of_not_mem hNot (by simp [mRegRPtr, mSys]), reg_ne_of_not_mem hNot (by simp [mRegTmp, mSys])⟩)
      have hRP4 : c4.data.regs mRegRPtr = c.data.regs mRegROutR := by
        simp [c4, c2, pre2, straightExec, straightStep1, RAMData.set]
      have hRL4 : c4.data.regs mRegRLen = c.data.regs mRegRLen := by
        simp [c4, c2, pre2, straightExec, straightStep1, RAMData.set]
      refine ⟨c4, s2.trans s3, rfl, by dsimp [c4]; rw [straightExec_time hSafePre2]; dsimp [pre2]; omega,
        straightExec_queries hSafePre2, fun _ ha => by rw [straightExec_touched_of_noMem hSafePre2 rfl] at ha; exact Or.inl ha,
        shcrSysInv_of_sysRegsEq hSys (by rw [straightExec_mem_of_noStore hSafePre2 rfl]; exact hSys.rBank.memFit)
          (fun rg hrg => hReg4 rg (fun hIn => by simp [IsSysInvReg] at hIn hrg; omega)),
        by rw [hRP4]; exact hROutRange.1, by rw [hRP4, hRL4]; omega, by rw [hRL4, hRLenEq]; exact hLeN,
        by dsimp [r_eff]; simp only [hGt, ↓reduceIte]; rw [hRP4, hRL4]; dsimp [c4]; rw [straightExec_mem_of_noStore hSafePre2 rfl, hRespUnp, ← hRespCanon],
        fun _ _ => by dsimp [c4]; rw [straightExec_mem_of_noStore hSafePre2 rfl],
        hReg4⟩
  obtain ⟨cm, hExM, hpcm, htm, hqm, hTcm, hSysm, hRPm1, hRPm2, hRLm, hUnpm, hMemm, hRegm⟩ := hMid
  obtain ⟨c_out, hExOut, hpcOut, htOut, hqOut, hTcOut, hSysOut, hRegsBOut, hMemLowOut, hMemHiOut, hRegOut⟩ :=
    exec_concatRespToA_disp (spec := spec) (maxTime := maxTime) hLay (Or.inr rfl) hTail hAdv hpcm hSysm
      (by rw [hRegm mRegQSaveL (by simp [mSys])]; exact hQSaveL) hQSaveLe
      (fun j hj => by rw [hMemm (P.saveQBase + j) (Or.inr (by rw [hSQB]; omega))]; exact hSQMem j hj)
      ⟨hRPm1, hRPm2⟩ hRLm hUnpm
      (by rw [hRegm mRegAOut (by simp [mSys])]; exact hAOut)
      (by rw [hRegm mRegARet (by simp [mSys])]; exact hARet)
      hkSite hSiteEq (hOutFitAll r_eff hShort)
      (fun j => by rw [hRegm (mEmbB j) (by simp [mEmbB]; omega)]; exact hRegsB j)
      (fun a ha => by rw [hMemm a (Or.inl (by omega))]; exact hMemLow a ha)
      (by linarith [htm, htime])
  refine ⟨hShort, c_out, hExPre2.trans (hExM.trans hExOut), hpcOut,
    by linarith [htOut, htm], hqOut.trans hqm,
    fun a ha => by rcases hTcOut a ha with ham | hlt; exact hTcm a ham; exact Or.inr hlt,
    hSysOut, hRegsBOut, hMemLowOut,
    fun a ha => by rw [hMemHiOut a (by omega)]; exact hMemm a (by omega),
    fun rg hNot hNeOut => by
      rw [hRegOut rg (by intro hIn; simp at hIn hNot; omega) hNeOut]
      exact hRegm rg (by intro hIn; simp at hIn hNot; omega)⟩

/-- Shared `dropBit1Code` + `.bin .sub mRegRLen mRegRLen mRegOne` helper for `exec_segPostPre1`. -/
private theorem exec_postPre1_dropSub {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime dPC : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {cIn : RAMCfg (mprimRegs R.r r_B)} {rOut0 : ℕ} {b₀ : Bool} {restBits : List Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hDrop : ProgAt p dPC (dropBit1Code mRegROutR mRegRLen mRegStageRO dPC))
    (hSub : p[dPC + 149]? = some (.bin .sub mRegRLen mRegRLen mRegOne))
    (hpc : cIn.pc = dPC) (hSys : ShcrSysInv P cIn.data)
    (hRO : cIn.data.regs mRegROutR = rOut0)
    (hRL : cIn.data.regs mRegRLen = 1 + restBits.length)
    (hROutRange : 4 * P.bankSz ≤ rOut0 ∧ rOut0 + wordsFor P.w (1 + restBits.length) ≤ 5 * P.bankSz)
    (hRLenFitW : 1 + restBits.length + P.w < 2 ^ P.w)
    (hUnpIn : unpackWords P.w cIn.data.mem rOut0 (1 + restBits.length) = b₀ :: restBits)
    (htime : 32 * cIn.time + 32 * 17 + 268 * wordsFor P.w (1 + restBits.length) ≤ 32 * maxTime) :
    ∃ cSub : RAMCfg (mprimRegs R.r r_B),
      ramExec (spec := spec) P.w p maxTime cIn = ramExec (spec := spec) P.w p maxTime cSub ∧
      cSub.pc = dPC + 150 ∧
      32 * cSub.time ≤ 32 * cIn.time + 32 * 17 + 268 * wordsFor P.w (1 + restBits.length) ∧
      cSub.queries = cIn.queries ∧
      (∀ a ∈ cSub.touched, a ∈ cIn.touched ∨ a < 2 ^ P.w) ∧
      ShcrSysInv P cSub.data ∧
      cSub.data.regs mRegRLen = restBits.length ∧
      wordsFor P.w (cSub.data.regs mRegRLen) ≤ P.bankSz ∧
      unpackWords P.w cSub.data.mem (6 * P.bankSz) (cSub.data.regs mRegRLen) = restBits ∧
      (∀ a, a < 6 * P.bankSz ∨ 7 * P.bankSz ≤ a → cSub.data.mem a = cIn.data.mem a) ∧
      (∀ rg : Fin (mprimRegs R.r r_B),
        rg.val ∉ ([0, 1, 2, 3, 5, 10, 24, 26] : List ℕ) → cSub.data.regs rg = cIn.data.regs rg) := by
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  have hw2 : 2 ≤ P.w := by have := hLay.w_ge; omega
  have hDrop32 : ∀ nw : ℕ, 32 * (67 * ((nw - 1) / 8) + 8 * ((nw - 1) % 8)) ≤ 268 * nw := fun nw => by omega
  have hNWRestLe : wordsFor P.w restBits.length ≤ wordsFor P.w (1 + restBits.length) :=
    wordsFor_mono P.w (by omega)
  have hSRO := hSys.rBank.regStageRO
  obtain ⟨cD, hExD, hpcD, htD, hqD, hTcD, _, hMFD, hUnpD, _, hMemOutD, hRDrop⟩ :=
    exec_dropBit1Code (spec := spec) (w := P.w) (maxTime := maxTime) hw2
      (mSys_ne (by decide)) ⟨mSys_ne (by decide), mSys_ne (by decide)⟩
      ⟨mSys_ne (by decide), mSys_ne (by decide), mSys_ne (by decide), mSys_ne (by decide)⟩
      hDrop cIn hpc hSys.rBank.shiftInv
      (by rw [hRL]; omega) (by rw [hRL]; exact hRLenFitW) (by rw [hRO, hRL]; omega)
      (by rw [hSRO, hRL, Nat.add_sub_cancel_left]; omega)
      (fun i hi j hj => by rw [hRO, hSRO, hRL] at *; omega)
      hSys.rBank.memFit (by rw [hRL]; have := hDrop32 (wordsFor P.w (1 + restBits.length)); linarith)
  simp only [hRO, hRL, hSRO, Nat.add_sub_cancel_left] at htD hTcD hUnpD hMemOutD
  have hRegD : ∀ rg : Fin (mprimRegs R.r r_B),
      rg.val ∉ ([0, 1, 2, 3, 5, 10, 24] : List ℕ) → cD.data.regs rg = cIn.data.regs rg := fun rg hNot =>
    hRDrop rg (fun hIn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
      rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hNot (by simp [mSys]))
  have hSysD : ShcrSysInv P cD.data :=
    shcrSysInv_of_sysRegsEq hSys hMFD fun rg hrg => hRegD rg (fun hIn => by simp [IsSysInvReg] at hIn hrg; omega)
  let cSub : RAMCfg (mprimRegs R.r r_B) :=
    ⟨dPC + 150, cD.data.set mRegRLen restBits.length, cD.time + 1, cD.queries, cD.touched⟩
  have htSub : 32 * cSub.time ≤ 32 * cIn.time + 32 * 17 + 268 * wordsFor P.w (1 + restBits.length) := by
    have hcT : cSub.time = cD.time + 1 := rfl
    have := hDrop32 (wordsFor P.w (1 + restBits.length)); linarith
  have sSub : ramExec (spec := spec) P.w p maxTime cD = ramExec (spec := spec) P.w p maxTime cSub := by
    simpa [hpcD, cSub, Nat.add_assoc] using exec_bin (spec := spec) (w := P.w) (maxTime := maxTime)
      cD (hpcD ▸ hSub) (f := .sub) (v := restBits.length)
      (by dsimp [RAMBinOp.eval]; rw [hRegD mRegRLen (by simp [mSys]), hRL, hSysD.rBank.shiftInv.2.1]; omega)
      (by unfold Fits; omega) (by have hcT : cSub.time = cD.time + 1 := rfl; linarith)
  have hRLSub : cSub.data.regs mRegRLen = restBits.length := by simp [cSub, RAMData.set]
  refine ⟨cSub, hExD.trans sSub, rfl, htSub, hqD,
    fun a ha => by
      rcases Finset.mem_union.1 (hTcD ha) with h1 | hSRO
      · rcases Finset.mem_union.1 h1 with hIn | hRO'
        · exact Or.inl hIn
        · rw [Finset.mem_Ico] at hRO'; exact Or.inr (by omega)
      · rw [Finset.mem_Ico] at hSRO; exact Or.inr (by omega),
    shcrSysInv_of_sysRegsEq hSysD hMFD (fun rg hrg => by
      dsimp [cSub, RAMData.set]
      exact Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp [IsSysInvReg, mRegRLen, mSys] at this hrg; omega) _ _),
    hRLSub, by rw [hRLSub]; omega, by rw [hRLSub]; dsimp [cSub]; rw [hUnpD, hUnpIn]; rfl,
    fun a ha => hMemOutD a (by omega),
    fun rg hNot => by
      dsimp [cSub, RAMData.set]
      rw [Function.update_of_ne (reg_ne_of_not_mem hNot (by simp [mRegRLen, mSys]))]
      exact hRegD rg (fun hIn => hNot (by simp at hIn ⊢; omega))⟩

/-- Execute `segPostPre1 P R p_B` (`366` instructions at `postPre1PC R`):
- `out_R = []`: jumps to `abort1PC R` in `1` step;
- `out_R = true :: chBits`: saves `0 .. P.saveLowWords` to `P.saveLowBase`, sets `mRegPaused = 2`,
  strips the `true` bit into `mRegStageRO`, and halts with `chBits` while leaving bank 4 intact;
- `out_R = false :: respBits`: strips `false` into `mRegStageRO`, clamps `respBits` to `noneResp`
  if `P.n < respBits.length`, packs `(true :: encode kq) ++ encode r_eff` into `c_B.data.regs outR`,
  and jumps to `advBase1PC R + (c_B.pc + 1)` while leaving bank 4 intact! -/
theorem exec_segPostPre1 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B maxTime : ℕ} {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c_B : RAMCfg r_B} {c : RAMCfg (mprimRegs R.r r_B)}
    {ptr len outR outLen : Fin r_B} {kSite : ℕ}
    {kq : KeyIndQuery S} {out_R : List Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hProg : ProgAt p (postPre1PC (r_B := r_B) R) (segPostPre1 P R p_B))
    (hAdv : ProgAt p (advBase1PC (r_B := r_B) R)
      (compileAdvMPrim .shifted (advBase1PC (r_B := r_B) R) (qHandler1PC (r_B := r_B) R)
        (hHandler1PC (r_B := r_B) R) (abort1PC (r_B := r_B) R) p_B))
    (hpc : c.pc = postPre1PC (r_B := r_B) R)
    (hSys : ShcrSysInv P c.data)
    (hQSaveL : c.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length)
    (hQSaveLe : 1 + (BitCodec.encode kq).length ≤ P.n + 1)
    (hSQMem : ∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
      c.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj)
    (hROutRange : 4 * P.bankSz ≤ c.data.regs mRegROutR ∧
      c.data.regs mRegROutR + wordsFor P.w (c.data.regs mRegRLen) ≤ 5 * P.bankSz)
    (hRLenFitW : c.data.regs mRegRLen + P.w < 2 ^ P.w)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs mRegROutR) (c.data.regs mRegRLen) = out_R)
    (hRespCanon : ∀ respBits, out_R = false :: respBits →
      respBits = BitCodec.encode (decodeOrDefault KeyIndResponse.noneResp respBits))
    (hAOut : c.data.regs mRegAOut = c_B.data.regs outR)
    (hARet : c.data.regs mRegARet = kSite)
    (hkSite : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite] = (c_B.pc, ptr, len, outR, outLen))
    (hOutFitAll : ∀ r : KeyIndResponse, ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r →
      c_B.data.regs outR +
        (packBits P.w ((true :: BitCodec.encode kq) ++ BitCodec.encode r)).length ≤ 4 * P.bankSz)
    (hRegsB : ∀ j : Fin r_B, c.data.regs (mEmbB j) = c_B.data.regs j)
    (hMemLow : ∀ a < 4 * P.bankSz, c.data.mem a = c_B.data.mem a)
    (htime : 32 * c.time + 32 * (42 * P.n + 7000) + 300 * wordsFor P.w (c.data.regs mRegRLen) ≤
      32 * maxTime) :
    (out_R = [] ∧
      ∃ c_ab : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_ab ∧
        c_ab.pc = abort1PC (r_B := r_B) R ∧
        c_ab.time = c.time + 1 ∧
        c_ab.queries = c.queries ∧
        c_ab.touched = c.touched) ∨
    (∃ chBits : List Bool, out_R = true :: chBits ∧
      ∃ c_end : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c = pure (some (chBits, c_end)) ∧
        32 * c_end.time ≤ 32 * c.time + 32 * 7000 + 300 * wordsFor P.w (c.data.regs mRegRLen) ∧
        c_end.queries = c.queries ∧
        (∀ a ∈ c_end.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
        c_end.data.regs mRegPaused = 2 ∧
        (∀ a < P.saveLowWords, c_end.data.mem (P.saveLowBase + a) = c_B.data.mem a) ∧
        (∀ a, P.saveLowWords ≤ a ∧ a < 4 * P.bankSz → c_end.data.mem a = c_B.data.mem a) ∧
        (∀ a, 4 * P.bankSz ≤ a ∧ a < 6 * P.bankSz → c_end.data.mem a = c.data.mem a) ∧
        (∀ a, P.saveQBase ≤ a ∧ a < P.saveIn2Base → c_end.data.mem a = c.data.mem a) ∧
        (∀ rg : Fin (mprimRegs R.r r_B),
          rg.val ∉ ([0, 1, 2, 3, 5, 10, 24, 26, 31] : List ℕ) → c_end.data.regs rg = c.data.regs rg)) ∨
    (∃ respBits : List Bool, out_R = false :: respBits ∧
      let r_eff : KeyIndResponse :=
        if P.n < respBits.length then KeyIndResponse.noneResp
        else decodeOrDefault KeyIndResponse.noneResp respBits
      let bits := (true :: BitCodec.encode kq) ++ BitCodec.encode r_eff
      let ws := packBits P.w bits
      ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r_eff ∧
      ∃ c_out : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
        c_out.pc = advBase1PC (r_B := r_B) R + (c_B.pc + 1) ∧
        32 * c_out.time ≤ 32 * c.time + 32 * (42 * P.n + 630) +
          268 * wordsFor P.w (c.data.regs mRegRLen) ∧
        c_out.queries = c.queries ∧
        (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
        ShcrSysInv P c_out.data ∧
        (∀ j : Fin r_B,
          c_out.data.regs (mEmbB j) = Function.update c_B.data.regs outLen bits.length j) ∧
        (∀ a < 4 * P.bankSz,
          c_out.data.mem a = writeWords c_B.data.mem (c_B.data.regs outR) ws a) ∧
        (∀ a, (4 * P.bankSz ≤ a ∧ a < 6 * P.bankSz) ∨ 7 * P.bankSz ≤ a →
          c_out.data.mem a = c.data.mem a) ∧
        (∀ rg : Fin (mprimRegs R.r r_B),
          rg.val ∈ ([16, 17, 31, 36, 37, 44, 47] : List ℕ) ∨ (304 ≤ rg.val ∧ rg.val < 304 + R.r) →
          c_out.data.regs rg = c.data.regs rg)) := by
  obtain ⟨hB60, hB16, hB11, hSL1028, hNCap, hN16, hN20⟩ := hLay.bounds
  obtain ⟨_, _, _, hSLB, hSQB, hSI2, _, _, _⟩ := shcrParams_addrs P
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hRLenEq : c.data.regs mRegRLen = out_R.length := by
    have hL := congrArg List.length hOutUnp; rwa [unpackWords_length hw0] at hL
  let base := postPre1PC (r_B := r_B) R
  let ab := abort1PC (r_B := r_B) R
  let disp := advMPrimDispBasePC .shifted (advBase1PC (r_B := r_B) R) p_B
  let head3 : RAMProgram (mprimRegs R.r r_B) :=
    [.branch (.eq mRegRLen mRegZero) ab, .load mRegW mRegROutR, .bin .and mRegTmp mRegW mRegOne]
  let br2 : RAMProgram (mprimRegs R.r r_B) :=
    [.branch (.eq mRegTmp mRegZero) (base + 165), .const mRegPaused 2]
  have hSegEq : segPostPre1 P R p_B =
      ((((((head3 ++ br2) ++
          copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 0 P.saveLowBase P.saveLowWords (base + 5)) ++
         dropBit1Code mRegROutR mRegRLen mRegStageRO (base + 14)) ++
        [.bin .sub mRegRLen mRegRLen mRegOne, .halt mRegStageRO mRegRLen]) ++
       dropBit1Code mRegROutR mRegRLen mRegStageRO (base + 165)) ++
      (([.bin .sub mRegRLen mRegRLen mRegOne] ++
        [.const mRegTmp P.nCap, .branch (.lt mRegTmp mRegRLen) (base + 318),
         .jump (base + 320), .store mRegStageRO mRegZero, .const mRegRLen 2]) ++
       (concatRespToACode mRegStageRO (base + 320) ++ [.jump disp]))) := by
    dsimp only [segPostPre1, base, ab, disp, head3, br2]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hSegEq] at hProg
  obtain ⟨hP_A, hP_B0⟩ := ProgAt.split_append hProg
  obtain ⟨hP_A1, hDropF0⟩ := ProgAt.split_append hP_A
  obtain ⟨hP_A2, hHaltT0⟩ := ProgAt.split_append hP_A1
  obtain ⟨hP_A3, hDropT0⟩ := ProgAt.split_append hP_A2
  obtain ⟨hHead5, hCopyT0⟩ := ProgAt.split_append hP_A3
  obtain ⟨hHead3, hBr2_0⟩ := ProgAt.split_append hHead5
  obtain ⟨hClampSub0, hCRDisp0⟩ := ProgAt.split_append hP_B0
  obtain ⟨hSubF0, hClampF0⟩ := ProgAt.split_append hClampSub0
  have hBr2 : ProgAt p (base + 3) br2 := by simpa [head3] using hBr2_0
  have hCopyT : ProgAt p (base + 5) (copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 0 P.saveLowBase P.saveLowWords (base + 5)) := by
    simpa [base, head3, br2] using hCopyT0
  have hDropT : ProgAt p (base + 14) (dropBit1Code mRegROutR mRegRLen mRegStageRO (base + 14)) := by
    simpa [base, head3, br2, copyWordsCode_length] using hDropT0
  have hHaltT : ProgAt p (base + 163) [.bin .sub mRegRLen mRegRLen mRegOne, .halt mRegStageRO mRegRLen] := by
    simpa [base, head3, br2, copyWordsCode_length, dropBit1Code_length] using hHaltT0
  have hDropF : ProgAt p (base + 165) (dropBit1Code mRegROutR mRegRLen mRegStageRO (base + 165)) := by
    simpa [base, head3, br2, copyWordsCode_length, dropBit1Code_length] using hDropF0
  have hSubF : ProgAt p (base + 314) [.bin .sub mRegRLen mRegRLen mRegOne] := by
    simpa [base, head3, br2, copyWordsCode_length, dropBit1Code_length] using hSubF0
  have hClampF : ProgAt p (base + 315)
      [.const mRegTmp P.nCap, .branch (.lt mRegTmp mRegRLen) (base + 318),
       .jump (base + 320), .store mRegStageRO mRegZero, .const mRegRLen 2] := by
    simpa [base, head3, br2, copyWordsCode_length, dropBit1Code_length, Nat.add_assoc] using hClampF0
  have hCRDisp : ProgAt p (base + 320) (concatRespToACode mRegStageRO (base + 320) ++ [.jump disp]) := by
    simpa [base, head3, br2, copyWordsCode_length, dropBit1Code_length, Nat.add_assoc] using hCRDisp0
  rcases out_R with _ | ⟨b₀, restBits⟩
  · left
    refine ⟨rfl, ⟨ab, c.data, c.time + 1, c.queries, c.touched⟩, ?_, rfl, rfl, rfl, rfl⟩
    simpa [hpc, base] using exec_branch_eq_true (spec := spec) (w := P.w) (maxTime := maxTime) c
      (by rw [hpc]; exact hHead3 0 (by simp [head3]))
      (by rw [hRLenEq, List.length_nil, hSys.rBank.shiftInv.1]) (by linarith [htime])
  · have h1RestEq : 1 + restBits.length = c.data.regs mRegRLen := by rw [hRLenEq, List.length_cons]; omega
    have hBit0 : (c.data.mem (c.data.regs mRegROutR)).testBit 0 = b₀ := by
      have h0 := unpackWords_getElem hw0 c.data.mem (c.data.regs mRegROutR) (c.data.regs mRegRLen) 0 (by omega)
      simp only [hOutUnp, List.getElem_cons_zero, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
      exact h0.symm
    have hAndBit : c.data.mem (c.data.regs mRegROutR) &&& 1 = if b₀ then 1 else 0 :=
      and_one_eq_of_testBit_zero hBit0
    have hSafe3 : StraightSafe P.w head3 c := by
      simp [head3, StraightSafe, StraightSafe1, straightStep1, RAMData.set, RAMBinOp.eval,
        hSys.rBank.shiftInv.1, hSys.rBank.shiftInv.2.1, hAndBit, Fits]
      exact ⟨by omega, by split_ifs <;> omega⟩
    set c3 := straightExec head3 c
    have hEx3 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpc ▸ hHead3) hSafe3 (by simp [head3]; linarith [htime])
    have hpc3 : c3.pc = base + 3 := by rw [straightExec_pc hSafe3, hpc]; rfl
    have ht3 : c3.time = c.time + 3 := by rw [straightExec_time hSafe3]; rfl
    have hq3 : c3.queries = c.queries := straightExec_queries hSafe3
    have hMem3 : c3.data.mem = c.data.mem := straightExec_mem_of_noStore hSafe3 rfl
    have hTc3 : c3.touched = insert (c.data.regs mRegROutR) c.touched := by
      simp [c3, head3, straightExec, straightStep1]
    have hTmp3 : c3.data.regs mRegTmp = if b₀ then 1 else 0 := by
      simp [c3, head3, straightExec, straightStep1, RAMData.set, RAMBinOp.eval, hSys.rBank.shiftInv.2.1, hAndBit]
    have hSys3 : ShcrSysInv P c3.data := shcrSysInv_of_straightExec hSys hSafe3 (by rw [hMem3]; exact hSys.rBank.memFit)
      (fun rg hrg hIn => by simp [head3, writtenRegs, writtenReg1] at hIn; rcases hIn with rfl | rfl <;> simp [IsSysInvReg, mSys] at hrg)
    have hReg3 : ∀ rg : Fin (mprimRegs R.r r_B), rg.val ∉ ([0, 1] : List ℕ) → c3.data.regs rg = c.data.regs rg := fun rg hNot =>
      straightExec_reg_of_not_mem hSafe3 (by
        simp only [head3, writtenRegs, writtenReg1, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨reg_ne_of_not_mem hNot (by simp [mRegW, mSys]), reg_ne_of_not_mem hNot (by simp [mRegTmp, mSys])⟩)
    cases b₀ with
    | false =>
      right; right; refine ⟨restBits, rfl, ?_⟩; dsimp only
      let c4 : RAMCfg (mprimRegs R.r r_B) := ⟨base + 165, c3.data, c.time + 4, c.queries, c3.touched⟩
      have s3 : ramExec (spec := spec) P.w p maxTime c3 = ramExec (spec := spec) P.w p maxTime c4 := by
        simpa [hpc3, ht3, hq3, c4] using exec_branch_eq_true (spec := spec) (w := P.w) (maxTime := maxTime)
          c3 (hpc3 ▸ hBr2 0 (by simp [br2])) (by rw [hTmp3, hSys3.rBank.shiftInv.1]; rfl) (by linarith [ht3, htime])
      obtain ⟨c6, hExDS, hpc6, ht6, hq6, hTc6, hSys6, hRL6, hWords6, hUnp6, hMemOut6, hReg6⟩ :=
        exec_postPre1_dropSub (spec := spec) (maxTime := maxTime) (cIn := c4) hLay hDropF
          (by simpa [Nat.add_assoc, show base + 165 + 149 = base + 314 by omega] using hSubF 0 (by simp)) rfl hSys3
          (hReg3 mRegROutR (by simp [mSys])) ((hReg3 mRegRLen (by simp [mSys])).trans h1RestEq.symm)
          (by rw [h1RestEq]; exact hROutRange) (by rw [h1RestEq]; exact hRLenFitW)
          (by rw [hMem3, h1RestEq]; exact hOutUnp) (by dsimp [c4]; rw [h1RestEq]; linarith [htime])
      obtain ⟨hShort, c7, hExCl, hpc7, ht7, hq7, hTc7, hSys7, hRL7, hWords7, hUnp7, hMemOut7, hRCl7⟩ :=
        exec_clampRespCode (spec := spec) (maxTime := maxTime) hLay hClampF (by omega) hSys6 hWords6 hUnp6
          (hRespCanon restBits rfl) (by dsimp [c4] at ht6; rw [h1RestEq] at ht6; linarith [ht6, htime])
      have hRegC7 : ∀ rg : Fin (mprimRegs R.r r_B), rg.val ∉ ([0, 1, 2, 3, 5, 10, 24, 26] : List ℕ) → c7.data.regs rg = c.data.regs rg := fun rg hNot =>
        (hRCl7 rg (reg_ne_of_not_mem hNot (by simp [mRegTmp, mSys])) (reg_ne_of_not_mem hNot (by simp [mRegRLen, mSys]))).trans
          ((hReg6 rg hNot).trans (hReg3 rg (fun hIn => hNot (by simp at hIn ⊢; omega))))
      have hMemC7 : ∀ a, a < 6 * P.bankSz ∨ 7 * P.bankSz ≤ a → c7.data.mem a = c.data.mem a := fun a ha =>
        (hMemOut7 a ha).trans ((hMemOut6 a ha).trans (by dsimp [c4]; rw [hMem3]))
      obtain ⟨c_out, hExCR, hpcOut, htOut, hqOut, hTcOut, hSysOut, hRegsBOut, hMemLowOut, hMemHiOut, hRegOut⟩ :=
        exec_concatRespToA_disp (spec := spec) (maxTime := maxTime) hLay (Or.inl rfl) hCRDisp hAdv
          (by omega) hSys7 (by rw [hRegC7 mRegQSaveL (by simp [mSys])]; exact hQSaveL) hQSaveLe
          (fun j hj => by rw [hMemC7 (P.saveQBase + j) (Or.inr (by rw [hSQB]; omega))]; exact hSQMem j hj)
          ⟨by rw [hSys7.rBank.regStageRO]; omega, by rw [hSys7.rBank.regStageRO]; omega⟩
          hRL7 (by rw [hSys7.rBank.regStageRO]; exact hUnp7)
          (by rw [hRegC7 mRegAOut (by simp [mSys])]; exact hAOut)
          (by rw [hRegC7 mRegARet (by simp [mSys])]; exact hARet)
          hkSite hSiteEq (hOutFitAll _ hShort)
          (fun j => by rw [hRegC7 (mEmbB j) (by simp [mEmbB]; omega)]; exact hRegsB j)
          (fun a ha => by rw [hMemC7 a (Or.inl (by omega))]; exact hMemLow a ha)
          (by dsimp [c4] at ht6; rw [h1RestEq] at ht6; linarith [ht6, ht7, htime])
      refine ⟨hShort, c_out, hEx3.trans (s3.trans (hExDS.trans (hExCl.trans hExCR))), hpcOut,
        by dsimp [c4] at ht6; rw [h1RestEq] at ht6; linarith [htOut, ht7, ht6],
        by rw [hqOut, hq7, hq6],
        fun a ha => by
          rcases hTcOut a ha with h7 | h
          · rcases hTc7 a h7 with h6 | h
            · rcases hTc6 a h6 with h4 | h
              · dsimp [c4] at h4; rw [hTc3] at h4
                rcases Finset.mem_insert.1 h4 with rfl | hc
                · exact Or.inr (by omega)
                · exact Or.inl hc
              · exact Or.inr h
            · exact Or.inr h
          · exact Or.inr h,
        hSysOut, hRegsBOut, hMemLowOut,
        fun a ha => (hMemHiOut a (by omega)).trans (hMemC7 a (by omega)),
        fun rg hrg => by
          rw [hRegOut rg (fun hIn => by rcases hrg with h | h <;> simp at hIn h <;> omega)
            (fun e => by have := congrArg Fin.val e; simp [mEmbB] at this; rcases hrg with h1 | h2; { simp [this] at h1; omega }; { omega })]
          exact hRegC7 rg (fun hIn => by rcases hrg with h | h <;> simp at hIn h <;> omega)⟩
    | true =>
      right; left; refine ⟨restBits, rfl, ?_⟩
      have hSafeBr2 : StraightSafe P.w br2 c3 := by
        simp [br2, StraightSafe, StraightSafe1, hTmp3, hSys3.rBank.shiftInv.1, Fits]; omega
      set c5 := straightExec br2 c3
      have hExBr2 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpc3 ▸ hBr2) hSafeBr2 (by simp [br2, ht3]; linarith [htime])
      have hpc5 : c5.pc = base + 5 := by rw [straightExec_pc hSafeBr2, hpc3]; rfl
      have ht5 : c5.time = c.time + 5 := by rw [straightExec_time hSafeBr2, ht3]; rfl
      have hq5 : c5.queries = c.queries := (straightExec_queries hSafeBr2).trans hq3
      have hMem5 : c5.data.mem = c.data.mem := (straightExec_mem_of_noStore hSafeBr2 rfl).trans hMem3
      have hTc5 : c5.touched = c3.touched := straightExec_touched_of_noMem hSafeBr2 rfl
      obtain ⟨c6, hExCp, hpc6, hMem6, hq6, hTc6, ht6, hRCp6⟩ :=
        copyWordsCode_exec (spec := spec) (w := P.w) (maxTime := maxTime)
          mRegOne mRegSrc mRegDst mRegEnd mRegW
          (by simp [mRegOne, mRegSrc, mRegDst, mRegEnd, mRegW, mSys, Fin.ext_iff])
          0 P.saveLowBase P.saveLowWords (base + 5)
          (by unfold Fits; omega) (by unfold Fits; rw [hSLB]; omega) (Or.inl (by rw [hSLB]; omega))
          hCopyT c5 hpc5 (by simp [c5, br2, straightExec, straightStep1, RAMData.set, hSys3.rBank.shiftInv.2.1])
          (by linarith [ht5, hSL1028, htime])
      have hReg6 : ∀ rg : Fin (mprimRegs R.r r_B), rg.val ∉ ([0, 1, 2, 3, 10, 31] : List ℕ) → c6.data.regs rg = c.data.regs rg := fun rg hNot =>
        (hRCp6 rg (reg_ne_of_not_mem hNot (by simp [mRegSrc, mSys])) (reg_ne_of_not_mem hNot (by simp [mRegDst, mSys]))
          (reg_ne_of_not_mem hNot (by simp [mRegEnd, mSys])) (reg_ne_of_not_mem hNot (by simp [mRegW, mSys]))).trans
          ((straightExec_reg_of_not_mem hSafeBr2 (by
              simp only [br2, writtenRegs, writtenReg1, List.mem_cons, List.not_mem_nil, or_false]
              exact reg_ne_of_not_mem hNot (by simp [mRegPaused, mSys]))).trans
            (hReg3 rg (fun hIn => hNot (by simp at hIn ⊢; omega))))
      have hSys6 : ShcrSysInv P c6.data := shcrSysInv_of_sysRegsEq hSys
        (fun x => by rw [hMem6]; dsimp [copyMemRange]; split_ifs <;> rw [hMem5] <;> exact hSys.rBank.memFit _)
        (fun rg hrg => hReg6 rg (fun hIn => by simp [IsSysInvReg] at hIn hrg; omega))
      have hUnp6 : unpackWords P.w c6.data.mem (c.data.regs mRegROutR) (1 + restBits.length) = true :: restBits := by
        rw [h1RestEq, ← hOutUnp]
        refine unpackWords_congr P.w (c.data.regs mRegROutR) (c.data.regs mRegRLen) fun j hj => ?_
        rw [hMem6]; dsimp [copyMemRange]; rw [hSLB, ite_eq_right (by omega), hMem5]
      obtain ⟨c8, hExDS, hpc8, ht8, hq8, hTc8, hSys8, hRL8, _, hUnp8, hMemOut8, hReg8⟩ :=
        exec_postPre1_dropSub (spec := spec) (maxTime := maxTime) hLay hDropT
          (by simpa [Nat.add_assoc] using hHaltT 0 (by simp)) hpc6 hSys6
          (hReg6 mRegROutR (by simp [mSys])) ((hReg6 mRegRLen (by simp [mSys])).trans h1RestEq.symm)
          (by rw [h1RestEq]; exact hROutRange) (by rw [h1RestEq]; exact hRLenFitW) hUnp6
          (by rw [h1RestEq]; linarith [ht6, ht5, hSL1028, htime])
      let nwCh := wordsFor P.w restBits.length
      have hNWRestLe : nwCh ≤ wordsFor P.w (c.data.regs mRegRLen) := by
        rw [← h1RestEq]; exact wordsFor_mono P.w (by omega)
      let c_end : RAMCfg (mprimRegs R.r r_B) :=
        ⟨c8.pc, c8.data, c8.time + 1 + nwCh, c8.queries,
         c8.touched ∪ Finset.Ico (6 * P.bankSz) (6 * P.bankSz + nwCh)⟩
      have htEnd_le : 32 * c_end.time ≤ 32 * c.time + 32 * 7000 + 300 * wordsFor P.w (c.data.regs mRegRLen) := by
        have hcT : c_end.time = c8.time + 1 + nwCh := rfl
        rw [h1RestEq] at ht8; linarith [ht8, ht6, ht5, hcT, hSL1028, hNWRestLe]
      have sHalt : ramExec (spec := spec) P.w p maxTime c8 = pure (some (restBits, c_end)) := by
        have hpH : p[c8.pc]? = some (.halt mRegStageRO mRegRLen) := by
          rw [hpc8]; simpa [Nat.add_assoc] using hHaltT 1 (by simp)
        refine ramExec_det_halt (c' := c_end) (out := restBits) (instr := .halt mRegStageRO mRegRLen) hpH
          (by simp only [ramInstrPreCost, hRL8]; have hcT : c_end.time = c8.time + 1 + nwCh := rfl; change c8.time + (1 + nwCh) ≤ maxTime; linarith [htEnd_le, hcT, htime])
          ?_ (by linarith [htEnd_le, htime])
        unfold ramStep; rw [hpH]; dsimp only; rw [hSys8.rBank.regStageRO, hRL8]
        have hFitEnd : Fits P.w (6 * P.bankSz + wordsFor P.w restBits.length) := by unfold Fits; omega
        have hUnp8' : unpackWords P.w c8.data.mem (6 * P.bankSz) restBits.length = restBits := by
          rw [← hRL8]; exact hUnp8
        simp only [hFitEnd, ↓reduceIte, hUnp8']; rfl
      refine ⟨c_end, hEx3.trans (hExBr2.trans (hExCp.trans (hExDS.trans sHalt))), htEnd_le,
        by dsimp [c_end]; rw [hq8, hq6, hq5],
        fun a ha => by
          rcases Finset.mem_union.1 ha with h8 | hH
          · rcases hTc8 a h8 with h6 | hlt
            · rw [hTc6] at h6
              rcases Finset.mem_union.1 h6 with h61 | hSL
              · rcases Finset.mem_union.1 h61 with h5 | h0
                · rw [hTc5, hTc3] at h5; rcases Finset.mem_insert.1 h5 with rfl | hc; exact Or.inr (by omega); exact Or.inl hc
                · rw [Finset.mem_Ico] at h0; exact Or.inr (by omega)
              · rw [Finset.mem_Ico, hSLB] at hSL; exact Or.inr (by omega)
            · exact Or.inr hlt
          · rw [Finset.mem_Ico] at hH; dsimp [nwCh] at hH; exact Or.inr (by omega),
        by dsimp [c_end]; rw [hReg8 mRegPaused (by simp [mSys]), hRCp6 mRegPaused (by simp) (by simp) (by simp) (by simp)]; simp [c5, br2, straightExec, straightStep1, RAMData.set],
        fun a ha => by dsimp [c_end]; rw [hMemOut8 _ (Or.inr (by rw [hSLB]; omega)), hMem6]; dsimp [copyMemRange]; rw [ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.zero_add, Nat.add_sub_cancel_left, hMem5]; exact hMemLow a (by omega),
        fun a ha => by dsimp [c_end]; rw [hMemOut8 _ (Or.inl (by omega)), hMem6]; dsimp [copyMemRange]; rw [hSLB, ite_eq_right (by omega), hMem5]; exact hMemLow a ha.2,
        fun a ha => by dsimp [c_end]; rw [hMemOut8 _ (Or.inl ha.2), hMem6]; dsimp [copyMemRange]; rw [hSLB, ite_eq_right (by omega), hMem5],
        fun a ha => by dsimp [c_end]; rw [hMemOut8 _ (Or.inr (by rw [hSQB] at ha; omega)), hMem6]; dsimp [copyMemRange]; rw [hSLB, ite_eq_right (by rw [hSQB] at ha; omega), hMem5],
        fun rg hNot => (hReg8 rg (fun hIn => hNot (by simp at hIn ⊢; omega))).trans
          (hReg6 rg (fun hIn => hNot (by simp at hIn ⊢; omega)))⟩

/-- Execute `segHHandler1` (`5` instructions at `hHandler1PC R` -> `cdPhase1PC R` in `5` steps),
setting `mRegPaused = if bOut then 1 else 0` and writing `ramLoad P.w snapR (BitCodec.encode bOut)`
into bank 4! -/
theorem exec_segHHandler1 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c : RAMCfg (mprimRegs R.r r_B)} {snapR : RAMSnapshot R.r}
    {bOut : Bool} {remOut : List Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hProg : ProgAt p (hHandler1PC (r_B := r_B) R) segHHandler1)
    (hpc : c.pc = hHandler1PC (r_B := r_B) R)
    (hSys : ShcrSysInv P c.data)
    (hSnapFit : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hPtrLt : c.data.regs mRegAPtr < 4 * P.bankSz)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs mRegAPtr) (c.data.regs mRegALen) =
      bOut :: remOut)
    (htime : c.time + 5 ≤ maxTime) :
    ∃ (c_R0 : RAMCfg R.r) (c_out : RAMCfg (mprimRegs R.r r_B)),
      ramLoad P.w snapR (BitCodec.encode bOut) = some c_R0 ∧
      RAMDataFits P.w c_R0.data ∧
      ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
      c_out.pc = cdPhase1PC (r_B := r_B) R ∧
      c_out.time = c.time + 5 ∧
      c_out.queries = c.queries ∧
      (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
      ShcrSysInv P c_out.data ∧
      RPhaseInv P.w P.bankSz c_R0 c_out ∧
      c_out.data.regs mRegPaused = (if bOut then 1 else 0) ∧
      (∀ rg : Fin (mprimRegs R.r r_B),
        rg.val ∉ ([0, 1, 31] : List ℕ) → c_out.data.regs rg = c.data.regs rg) := by
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hw1 : 1 ≤ P.w := by have := hLay.w_ge; omega
  let base := hHandler1PC (r_B := r_B) R
  let w0 := c.data.mem (c.data.regs mRegAPtr)
  let bVal : ℕ := if bOut then 1 else 0
  have hBit0 : w0.testBit 0 = bOut := by
    have hALPos : 0 < c.data.regs mRegALen := by
      have hL := congrArg List.length hUnp
      rw [unpackWords_length hw0, List.length_cons] at hL; omega
    have h0 := unpackWords_getElem hw0 c.data.mem (c.data.regs mRegAPtr) (c.data.regs mRegALen) 0 hALPos
    simp only [hUnp, List.getElem_cons_zero, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
    exact h0.symm
  have hAndEq : w0 &&& 1 = bVal := and_one_eq_of_testBit_zero hBit0
  have hModEq : c.data.mem (c.data.regs mRegAPtr) % 2 = bVal := by
    rw [← Nat.and_one_is_mod]; exact hAndEq
  have hSafe : StraightSafe P.w segHHandler1 c := by
    simp [segHHandler1, StraightSafe, StraightSafe1, straightStep1, RAMData.set, RAMBinOp.eval,
      hSys.rBank.shiftInv.2.1, hSys.rBank.regBank, hModEq, Fits]
    exact ⟨by dsimp [bVal]; split_ifs <;> omega, by omega⟩
  set c_out := straightExec segHHandler1 c
  have hEx := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpc ▸ hProg) hSafe
    (by simp [segHHandler1]; omega)
  have hMemOut : c_out.data.mem =
      Function.update (Function.update c.data.mem (4 * P.bankSz) 1) (4 * P.bankSz + 1) bVal := by
    simp [c_out, segHHandler1, straightExec, straightStep1, RAMData.set, RAMBinOp.eval,
      hSys.rBank.shiftInv.2.1, hSys.rBank.regBank, hModEq]
  have hEncB : BitCodec.encode bOut = [bOut] := rfl
  let c_R0 : RAMCfg R.r :=
    { pc := 0, data := ⟨snapR.data.regs, writeWords snapR.data.mem 0 (1 :: [bVal])⟩,
      time := 0, queries := 0, touched := snapR.touched ∪ Finset.range 2 }
  have hLoadR : ramLoad P.w snapR (BitCodec.encode bOut) = some c_R0 := by
    unfold ramLoad; dsimp only
    rw [hEncB, List.length_singleton, packBits_singleton_bool hw1 bOut]
    simp only [show Fits P.w 1 by unfold Fits; omega, List.length_singleton,
      show Fits P.w 2 by unfold Fits; omega, and_self, ↓reduceIte]; rfl
  have hFitsR0 : RAMDataFits P.w c_R0.data := ramDataFits_ramLoad hSnapFit hLoadR
  have hMFOut : ∀ x, c_out.data.mem x < 2 ^ P.w := fun x => by
    rw [hMemOut]; dsimp [bVal]
    by_cases h1 : x = 4 * P.bankSz + 1
    · subst h1; rw [Function.update_self]; split_ifs <;> omega
    · rw [Function.update_of_ne h1]
      by_cases h0 : x = 4 * P.bankSz
      · subst h0; rw [Function.update_self]; omega
      · rw [Function.update_of_ne h0]; exact hSys.rBank.memFit x
  have hRegOut : ∀ rg : Fin (mprimRegs R.r r_B),
      rg.val ∉ ([0, 1, 31] : List ℕ) → c_out.data.regs rg = c.data.regs rg := fun rg hNot =>
    straightExec_reg_of_not_mem hSafe (by
      simp only [segHHandler1, writtenRegs, writtenReg1, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨reg_ne_of_not_mem hNot (by simp [mRegW, mSys]),
        reg_ne_of_not_mem hNot (by simp [mRegPaused, mSys]),
        reg_ne_of_not_mem hNot (by simp [mRegTmp, mSys])⟩)
  have hSysOut : ShcrSysInv P c_out.data :=
    shcrSysInv_of_sysRegsEq hSys hMFOut fun rg hrg =>
      hRegOut rg (by intro hIn; simp [IsSysInvReg] at hIn hrg; omega)
  have hMemBank4 : ∀ j < P.bankSz, c_out.data.mem (4 * P.bankSz + j) = c_R0.data.mem j := fun j hj => by
    rw [hMemOut]; dsimp [c_R0]
    rcases j with _ | ⟨_ | j2⟩
    · simp only [Nat.add_zero]
      rw [Function.update_of_ne (by omega), Function.update_self]
      simpa using (writeWords_in snapR.data.mem 0 [1, bVal] 0 (by simp)).symm
    · rw [Function.update_self]
      simpa using (writeWords_in snapR.data.mem 0 [1, bVal] 1 (by simp)).symm
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hMemR (j2 + 2) hj,
          writeWords_out snapR.data.mem 0 [1, bVal] (j2 + 2) (by simp)]
  refine ⟨c_R0, c_out, hLoadR, hFitsR0, hEx,
    by rw [straightExec_pc hSafe, hpc]; dsimp [cdPhase1PC, segHHandler1],
    by rw [straightExec_time hSafe]; rfl, straightExec_queries hSafe,
    fun a ha => by
      simp only [c_out, segHHandler1, straightExec, straightStep1, RAMData.set, RAMBinOp.eval,
        hSys.rBank.shiftInv.2.1, hSys.rBank.regBank, Finset.mem_insert, Function.update_self,
        Function.update_of_ne (mSys_ne (by decide) : mRegBank ≠ mRegPaused),
        Function.update_of_ne (mSys_ne (by decide) : mRegBank ≠ mRegW),
        Function.update_of_ne (mSys_ne (by decide) : mRegOne ≠ mRegPaused),
        Function.update_of_ne (mSys_ne (by decide) : mRegOne ≠ mRegW)] at ha
      rcases ha with rfl | rfl | rfl | hc <;> [exact Or.inr (by omega); exact Or.inr (by omega);
        exact Or.inr (by omega); exact Or.inl hc],
    hSysOut,
    hSysOut.toRPhaseInv (fun i => (hRegOut (mEmbR i) (by simp [mEmbR]; omega)).trans (hRegsR i)) hMemBank4,
    by simp [c_out, segHHandler1, straightExec, straightStep1, RAMData.set, RAMBinOp.eval,
        hSys.rBank.shiftInv.2.1, hModEq, bVal],
    hRegOut⟩

/-- Loop helper for `copyDynWordsCode`. -/
private theorem exec_copyDynWordsLoop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_B w maxTime src0 dst0 nw basePC : ℕ} {p : RAMProgram (mprimRegs r_R r_B)}
    (hSrcFit : src0 + nw < 2 ^ w)
    (hDstFit : dst0 + nw < 2 ^ w)
    (hDisj : src0 + nw ≤ dst0)
    (hProg : ProgAt p basePC (copyDynWordsCode mRegOne mRegIn2Len mRegRPtr basePC)) :
    ∀ (rem idx : ℕ) (c : RAMCfg (mprimRegs r_R r_B)),
      idx + rem = nw →
      c.pc = basePC + 5 →
      c.data.regs mRegSrc = src0 + idx →
      c.data.regs mRegDst = dst0 + idx →
      c.data.regs mRegEnd = src0 + nw →
      c.data.regs mRegOne = 1 →
      c.time + (6 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg (mprimRegs r_R r_B),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 11 ∧
        c'.time ≤ c.time + (6 * rem + 1) ∧
        c'.queries = c.queries ∧
        (∀ a ∈ c'.touched, a ∈ c.touched ∨
          (src0 + idx ≤ a ∧ a < src0 + nw) ∨ (dst0 + idx ≤ a ∧ a < dst0 + nw)) ∧
        (∀ a, c'.data.mem a =
          if dst0 + idx ≤ a ∧ a < dst0 + nw then c.data.mem (src0 + idx + (a - (dst0 + idx)))
          else c.data.mem a) ∧
        (∀ rg, rg ≠ mRegSrc → rg ≠ mRegDst → rg ≠ mRegW → c'.data.regs rg = c.data.regs rg)
  | 0, idx, c, hSum, hpc, hSrc, hDst, hEnd, _, ht => by
      have hIdxEq : idx = nw := by omega
      subst hIdxEq
      have s5 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c
        (hpc ▸ (hProg 5 (by simp))) (by rw [hSrc, hEnd]) (by omega)
      refine ⟨⟨basePC + 11, c.data, c.time + 1, c.queries, c.touched⟩,
        by simpa [hpc] using s5, rfl, by dsimp only; omega, rfl, fun a ha => Or.inl ha,
        fun a => by simp [show ¬(dst0 + idx ≤ a ∧ a < dst0 + idx) by omega],
        fun _ _ _ _ => rfl⟩
  | rem + 1, idx, c, hSum, hpc, hSrc, hDst, hEnd, hOne, ht => by
      let v := c.data.mem (src0 + idx)
      let c1 : RAMCfg (mprimRegs r_R r_B) := ⟨basePC + 6, c.data, c.time + 1, c.queries, c.touched⟩
      have s5 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c1 := by
        simpa [hpc, c1] using exec_branch_eq_false c (hpc ▸ (hProg 5 (by simp)))
          (by rw [hSrc, hEnd]; omega) (by omega)
      let body4 : RAMProgram (mprimRegs r_R r_B) :=
        [ .load mRegW mRegSrc, .store mRegDst mRegW, .bin .add mRegSrc mRegSrc mRegOne,
          .bin .add mRegDst mRegDst mRegOne ]
      have hBody : ProgAt p (basePC + 6) body4 := fun i hi => by
        rcases i with _ | _ | _ | _ | _
        · simpa [body4, copyDynWordsCode, Nat.add_assoc] using hProg 6 (by simp)
        · simpa [body4, copyDynWordsCode, Nat.add_assoc] using hProg 7 (by simp)
        · simpa [body4, copyDynWordsCode, Nat.add_assoc] using hProg 8 (by simp)
        · simpa [body4, copyDynWordsCode, Nat.add_assoc] using hProg 9 (by simp)
        · simp [body4] at hi; omega
      have hSafe4 : StraightSafe w body4 c1 := by
        simp [body4, c1, StraightSafe, StraightSafe1, straightStep1, RAMData.set, RAMBinOp.eval,
          hSrc, hDst, hOne, Fits]; omega
      set c5 := straightExec body4 c1
      have hEx4 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) hBody hSafe4 (by simp [body4, c1]; omega)
      let c6 : RAMCfg (mprimRegs r_R r_B) := ⟨basePC + 5, c5.data, c5.time + 1, c5.queries, c5.touched⟩
      have s10 : ramExec (spec := spec) w p maxTime c5 = ramExec (spec := spec) w p maxTime c6 :=
        exec_jump c5 (by rw [straightExec_pc hSafe4]; simpa [c1, body4, copyDynWordsCode, Nat.add_assoc] using hProg 10 (by simp))
          (by rw [straightExec_time hSafe4]; dsimp [c1, body4]; omega)
      have hR5 : ∀ rg, rg ≠ mRegSrc → rg ≠ mRegDst → rg ≠ mRegW → c5.data.regs rg = c.data.regs rg :=
        fun rg h1 h2 h3 => straightExec_reg_of_not_mem hSafe4 (by simp [body4, writtenRegs, writtenReg1, h1, h2, h3])
      obtain ⟨c', hEx, hpc', ht', hq', hTc', hM', hR'⟩ :=
        exec_copyDynWordsLoop (spec := spec) (w := w) (maxTime := maxTime) hSrcFit hDstFit hDisj hProg
          rem (idx + 1) c6 (by omega) rfl
          (by simp [c6, c5, body4, c1, straightExec, straightStep1, RAMData.set, RAMBinOp.eval, hSrc, hOne]; omega)
          (by simp [c6, c5, body4, c1, straightExec, straightStep1, RAMData.set, RAMBinOp.eval, hDst, hOne]; omega)
          (by dsimp [c6]; rw [hR5 _ (by simp) (by simp) (by simp), hEnd])
          (by dsimp [c6]; rw [hR5 _ (by simp) (by simp) (by simp), hOne])
          (by dsimp [c6]; rw [straightExec_time hSafe4]; dsimp [c1, body4]; omega)
      refine ⟨c', s5.trans (hEx4.trans (s10.trans hEx)),
        hpc', by dsimp [c6] at ht'; rw [straightExec_time hSafe4] at ht'; dsimp [c1, body4] at ht'; omega,
        hq'.trans (straightExec_queries hSafe4), ?_, ?_, fun rg h1 h2 h3 => (hR' rg h1 h2 h3).trans (hR5 rg h1 h2 h3)⟩
      · intro a ha
        rcases hTc' a ha with ha6 | haS | haD
        · simp only [c6, c5, body4, c1, straightExec, straightStep1, RAMData.set, hSrc, hDst,
            Function.update_of_ne (mSys_ne (by decide) : mRegDst ≠ mRegW), Finset.mem_insert] at ha6
          rcases ha6 with rfl | rfl | hc
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inl hc
        · exact Or.inr (Or.inl ⟨by omega, haS.2⟩)
        · exact Or.inr (Or.inr ⟨by omega, haD.2⟩)
      · intro a; rw [hM' a]
        have hMem5 : c5.data.mem = Function.update c.data.mem (dst0 + idx) v := by
          simp [c5, body4, c1, straightExec, straightStep1, RAMData.set, hSrc, hDst, v]
        dsimp only [c6]; rw [hMem5]
        by_cases haEq : a = dst0 + idx
        · subst haEq; rw [ite_eq_right (by omega), ite_eq_left (by omega), Function.update_self, Nat.sub_self, Nat.add_zero]
        · by_cases haIn : dst0 + (idx + 1) ≤ a ∧ a < dst0 + nw
          · rw [ite_eq_left haIn, ite_eq_left ⟨by omega, haIn.2⟩, Function.update_of_ne (by omega)]; congr 1; omega
          · rw [ite_eq_right haIn, ite_eq_right (by omega)]; exact Function.update_of_ne haEq _ _

/-- Execute `copyDynWordsCode mRegOne mRegIn2Len mRegRPtr basePC` (`11` instructions,
`≤ 6 * wordsFor w len + 6` steps), copying `wordsFor w len` words from `1` to `dst0`. -/
private theorem exec_copyDynWordsCode {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_B w maxTime len dst0 basePC : ℕ} {p : RAMProgram (mprimRegs r_R r_B)}
    (hw1 : 1 ≤ w)
    (hLenFit : len + w < 2 ^ w)
    (hSrcFit : 1 + wordsFor w len < 2 ^ w)
    (hDstFit : dst0 + wordsFor w len < 2 ^ w)
    (hDisj : 1 + wordsFor w len ≤ dst0)
    (hProg : ProgAt p basePC (copyDynWordsCode mRegOne mRegIn2Len mRegRPtr basePC))
    (c : RAMCfg (mprimRegs r_R r_B)) (hpc : c.pc = basePC)
    (hShift : ShiftConstInv w c.data)
    (hLen : c.data.regs mRegIn2Len = len)
    (hDst : c.data.regs mRegRPtr = dst0)
    (htime : c.time + (6 * wordsFor w len + 6) ≤ maxTime) :
    let nw := wordsFor w len
    ∃ c' : RAMCfg (mprimRegs r_R r_B),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 11 ∧
      c'.time ≤ c.time + (6 * nw + 6) ∧
      c'.queries = c.queries ∧
      (∀ a ∈ c'.touched, a ∈ c.touched ∨ (1 ≤ a ∧ a < 1 + nw) ∨ (dst0 ≤ a ∧ a < dst0 + nw)) ∧
      (∀ a, c'.data.mem a = if dst0 ≤ a ∧ a < dst0 + nw then c.data.mem (1 + (a - dst0)) else c.data.mem a) ∧
      (∀ rg, rg ≠ mRegSrc → rg ≠ mRegDst → rg ≠ mRegEnd → rg ≠ mRegW → c'.data.regs rg = c.data.regs rg) := by
  dsimp only
  let nw := wordsFor w len
  have hnwEq : (len + (w - 1)) / w = nw := by
    dsimp [nw]; unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; congr 1; omega
  let pre5 : RAMProgram (mprimRegs r_R r_B) :=
    [ .copy mRegSrc mRegOne, .copy mRegDst mRegRPtr, .bin .add mRegEnd mRegIn2Len mRegWSub1,
      .bin .div mRegEnd mRegEnd mRegWidth, .bin .add mRegEnd mRegSrc mRegEnd ]
  have hPre5 : ProgAt p basePC pre5 := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _
    · simpa [pre5, copyDynWordsCode] using hProg 0 (by simp)
    · simpa [pre5, copyDynWordsCode] using hProg 1 (by simp)
    · simpa [pre5, copyDynWordsCode] using hProg 2 (by simp)
    · simpa [pre5, copyDynWordsCode] using hProg 3 (by simp)
    · simpa [pre5, copyDynWordsCode] using hProg 4 (by simp)
    · simp [pre5] at hi; omega
  have hSafe5 : StraightSafe w pre5 c := by
    simp [pre5, StraightSafe, StraightSafe1, straightStep1, RAMData.set, RAMBinOp.eval,
      hShift.2.1, hShift.2.2.2.1, hShift.2.2.2.2.2.1, hLen, hDst, hnwEq, Fits]
    dsimp [nw]; omega
  set c5 := straightExec pre5 c
  have hEx5 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpc ▸ hPre5) hSafe5 (by simp [pre5]; omega)
  have hR5 : ∀ rg, rg ≠ mRegSrc → rg ≠ mRegDst → rg ≠ mRegEnd → c5.data.regs rg = c.data.regs rg :=
    fun rg h1 h2 h3 => straightExec_reg_of_not_mem hSafe5 (by simp [pre5, writtenRegs, writtenReg1, h1, h2, h3])
  obtain ⟨c', hExL, hpc', ht', hq', hTc', hM', hR'⟩ :=
    exec_copyDynWordsLoop (spec := spec) (w := w) (maxTime := maxTime) hSrcFit hDstFit hDisj hProg
      nw 0 c5 (by omega) (by rw [straightExec_pc hSafe5, hpc]; rfl)
      (by simp [c5, pre5, straightExec, straightStep1, RAMData.set, hShift.2.1])
      (by simp [c5, pre5, straightExec, straightStep1, RAMData.set, hDst])
      (by simp [c5, pre5, straightExec, straightStep1, RAMData.set, RAMBinOp.eval,
            hShift.2.1, hShift.2.2.2.1, hShift.2.2.2.2.2.1, hLen, hnwEq, nw])
      (by rw [hR5 _ (by simp) (by simp) (by simp), hShift.2.1])
      (by rw [straightExec_time hSafe5]; dsimp [pre5]; omega)
  refine ⟨c', hEx5.trans hExL, hpc', by rw [straightExec_time hSafe5] at ht'; dsimp [pre5] at ht'; omega,
    hq'.trans (straightExec_queries hSafe5),
    fun a ha => by
      rcases hTc' a ha with ha5 | haS | haD
      · rw [straightExec_touched_of_noMem hSafe5 rfl] at ha5; exact Or.inl ha5
      · exact Or.inr (Or.inl ⟨by omega, haS.2⟩)
      · exact Or.inr (Or.inr ⟨by omega, haD.2⟩),
    fun a => by rw [hM' a, straightExec_mem_of_noStore hSafe5 rfl]; simp,
    fun rg h1 h2 h3 h4 => (hR' rg h1 h2 h4).trans (hR5 rg h1 h2 h3)⟩

private theorem isSysInvReg_not_mem25 {r_R r_B : ℕ} {rg : Fin (mprimRegs r_R r_B)}
    (hrg : IsSysInvReg rg) :
    rg.val ∉ ([0, 2, 3, 10, 25] : List ℕ) := by
  intro hIn
  rcases hrg with h1 | h2
  · revert hIn h1; generalize rg.val = v; decide +revert
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with h | h | h | h | h <;> omega

/-- Resume-branch helper (`σ.data.regs mRegPaused = 2`) for `exec_segBoot2_entry2`:
executes `290..315` (`≤ 12400` steps) from `cIn2` to `resPhase2PC`. -/
private theorem exec_segEntry2_resume {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {σ : RAMSnapshot (mprimRegs R.r r_B)} {bs : List Bool}
    {c_L0 cIn2 : RAMCfg (mprimRegs R.r r_B)}
    (hLay : ShcrLayoutOK P R p_B)
    (hbs : bs.length ≤ ramWireMin)
    (hFitsLoad : Fits P.w bs.length ∧ Fits P.w ((packBits P.w bs).length + 1))
    (hPackLtSL : (packBits P.w bs).length + 1 ≤ P.saveLowWords)
    (hBr4 : ProgAt p 290
      [ .branch (.eq mRegPaused (mRegConst 2)) 292,
        .jump (finPrep2PC (r_B := r_B) R),
        .store mRegBank mRegIn2Len,
        .bin .add mRegRPtr mRegBank mRegOne ])
    (hCpBank : ProgAt p 294 (copyDynWordsCode mRegOne mRegIn2Len mRegRPtr 294))
    (hCpLow : ProgAt p 305
      (copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW P.saveLowBase 0 P.saveLowWords 305))
    (hJRes : ProgAt p 314 [ .jump resPhase2PC ])
    (hpcIn2 : cIn2.pc = 290)
    (htIn2_le : cIn2.time ≤ 6700)
    (hqIn2 : cIn2.queries = 0)
    (hTcIn2_sub : ∀ a ∈ cIn2.touched, a ∈ c_L0.touched ∨ a < 2 ^ P.w)
    (hSysIn2 : ShcrSysInv P cIn2.data)
    (hCap0In2 : cIn2.data.regs (mCapReg 0) = min (σ.data.regs (mCapReg 0)) P.cap0)
    (hCap1In2 : cIn2.data.regs (mCapReg 1) = min (σ.data.regs (mCapReg 1)) P.cap1)
    (hQFIn2 : cIn2.data.regs mRegQF = P.qf)
    (hRem0In2 : cIn2.data.regs mRegRem0 = σ.data.regs mRegRem0)
    (hRem1In2 : cIn2.data.regs mRegRem1 = σ.data.regs mRegRem1)
    (hIn2LenIn2 : cIn2.data.regs mRegIn2Len = bs.length)
    (hQSaveLIn2 : cIn2.data.regs mRegQSaveL = σ.data.regs mRegQSaveL)
    (hAOutIn2 : cIn2.data.regs mRegAOut = σ.data.regs mRegAOut)
    (hARetIn2 : cIn2.data.regs mRegARet = σ.data.regs mRegARet)
    (hPaused2 : cIn2.data.regs mRegPaused = 2)
    (hEmbBIn2 : ∀ j : Fin r_B, cIn2.data.regs (mEmbB j) = σ.data.regs (mEmbB j))
    (hEmbRIn2 : ∀ i : Fin R.r, cIn2.data.regs (mEmbR i) = σ.data.regs (mEmbR i))
    (hSaveIn2Mem : ∀ j (hj : j < (packBits P.w bs).length),
      cIn2.data.mem (P.saveIn2Base + j) = (packBits P.w bs)[j]'hj)
    (hMemIn2_low : ∀ a < P.saveIn2Base,
      cIn2.data.mem a = writeWords σ.data.mem 0 (bs.length :: packBits P.w bs) a)
    (htime : 20000 ≤ maxTime) :
    ∃ c_res : RAMCfg (mprimRegs R.r r_B),
      ramExec (spec := spec) P.w p maxTime cIn2 = ramExec (spec := spec) P.w p maxTime c_res ∧
      c_res.pc = resPhase2PC ∧
      c_res.time ≤ 20000 ∧
      c_res.queries = 0 ∧
      (∀ a ∈ c_res.touched, a ∈ c_L0.touched ∨ a < 2 ^ P.w) ∧
      ShcrSysInv P c_res.data ∧
      c_res.data.regs (mCapReg 0) = min (σ.data.regs (mCapReg 0)) P.cap0 ∧
      c_res.data.regs (mCapReg 1) = min (σ.data.regs (mCapReg 1)) P.cap1 ∧
      c_res.data.regs mRegQF = P.qf ∧
      c_res.data.regs mRegRem0 = σ.data.regs mRegRem0 ∧
      c_res.data.regs mRegRem1 = σ.data.regs mRegRem1 ∧
      c_res.data.regs mRegIn2Len = bs.length ∧
      c_res.data.regs mRegQSaveL = σ.data.regs mRegQSaveL ∧
      c_res.data.regs mRegAOut = σ.data.regs mRegAOut ∧
      c_res.data.regs mRegARet = σ.data.regs mRegARet ∧
      (∀ j : Fin r_B, c_res.data.regs (mEmbB j) = σ.data.regs (mEmbB j)) ∧
      (∀ i : Fin R.r, c_res.data.regs (mEmbR i) = σ.data.regs (mEmbR i)) ∧
      (∀ j (hj : j < (packBits P.w bs).length),
        c_res.data.mem (P.saveIn2Base + j) = (packBits P.w bs)[j]'hj) ∧
      (∀ a < P.saveLowWords, c_res.data.mem a = σ.data.mem (P.saveLowBase + a)) ∧
      (∀ a, P.saveLowWords ≤ a ∧ a < 4 * P.bankSz → c_res.data.mem a = σ.data.mem a) ∧
      (∀ a, P.saveQBase ≤ a ∧ a < P.saveIn2Base → c_res.data.mem a = σ.data.mem a) ∧
      (∀ snapR : RAMSnapshot R.r,
        RAMDataFits P.w snapR.data →
        (∀ i : Fin R.r, σ.data.regs (mEmbR i) = snapR.data.regs i) →
        (∀ j < P.bankSz, σ.data.mem (4 * P.bankSz + j) = snapR.data.mem j) →
        ∃ c_R0 : RAMCfg R.r,
          ramLoad P.w snapR bs = some c_R0 ∧
          RAMDataFits P.w c_R0.data ∧
          RPhaseInv P.w P.bankSz c_R0 c_res) := by
  obtain ⟨hB60, hB16, hB11, hSL1028, _, _, _⟩ := hLay.bounds
  obtain ⟨_, _, _, hSLB, hSQB, hSI2, _, _, _⟩ := shcrParams_addrs P
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hSI2_gt7 : 7 * P.bankSz + P.saveLowWords < P.saveIn2Base := by linarith [hSI2, hSL1028]
  have hSI2_lt11 : P.saveIn2Base + P.saveLowWords < 11 * P.bankSz := by linarith [hSI2, hSL1028, hB60]
  have hConst2In2 : cIn2.data.regs (mRegConst 2) = 2 := by
    simpa [mRegConst] using hSysIn2.rBank.shiftInv.2.2.2.2.2.2 ⟨2, by decide⟩
  let nwBs := wordsFor P.w bs.length
  have hnwBs_eq : nwBs = (packBits P.w bs).length := (packBits_length hw0 bs).symm
  have hnwBs_le : nwBs ≤ 1028 := by omega
  let f1 : RAMCfg (mprimRegs R.r r_B) := ⟨292, cIn2.data, cIn2.time + 1, cIn2.queries, cIn2.touched⟩
  let f2 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨293, ⟨f1.data.regs, Function.update cIn2.data.mem (4 * P.bankSz) bs.length⟩,
     cIn2.time + 2, cIn2.queries, insert (4 * P.bankSz) cIn2.touched⟩
  let f3 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨294, f2.data.set mRegRPtr (4 * P.bankSz + 1), cIn2.time + 3, cIn2.queries, f2.touched⟩
  have sf0 : ramExec (spec := spec) P.w p maxTime cIn2 = ramExec (spec := spec) P.w p maxTime f1 := by
    have hpBr : p[cIn2.pc]? = some (.branch (.eq mRegPaused (mRegConst 2)) 292) := by
      rw [hpcIn2]; simpa using hBr4 0 (by simp)
    simpa [f1] using exec_branch_eq_true (maxTime := maxTime) cIn2 hpBr
      (by rw [hPaused2, hConst2In2]) (by linarith [htIn2_le, htime])
  have sf1 : ramExec (spec := spec) P.w p maxTime f1 = ramExec (spec := spec) P.w p maxTime f2 :=
    exec_store (maxTime := maxTime) f1 (by simpa using hBr4 2 (by simp))
      (by dsimp [f1]; exact hSysIn2.rBank.regBank)
      (by dsimp [f1]; exact hIn2LenIn2)
      (by dsimp [f1]; linarith [htIn2_le, htime])
  have sf2 : ramExec (spec := spec) P.w p maxTime f2 = ramExec (spec := spec) P.w p maxTime f3 :=
    exec_bin (maxTime := maxTime) f2 (by simpa using hBr4 3 (by simp)) (f := .add) (v := 4 * P.bankSz + 1)
      (by dsimp [f2, f1, RAMBinOp.eval]; rw [hSysIn2.rBank.regBank, hSysIn2.rBank.shiftInv.2.1])
      (by unfold Fits; omega)
      (by dsimp [f2]; linarith [htIn2_le, htime])
  have hShiftF3 : ShiftConstInv P.w f3.data := hSysIn2.rBank.shiftInv.of_set (by simp [mRegRPtr, mSys])
  have hbsMin : bs.length ≤ 65536 := by change bs.length ≤ 65536 at hbs; exact hbs
  obtain ⟨f4, hExCpB, hpcf4, htf4, hqf4, hTcf4, hMemf4, hRf4⟩ :=
    exec_copyDynWordsCode (spec := spec) (w := P.w) (maxTime := maxTime)
      (len := bs.length) (dst0 := 4 * P.bankSz + 1)
      (by omega)
      (by linarith [hbsMin, hLay.w_le, hB60, hB16])
      (by dsimp [nwBs] at hnwBs_le; linarith [hnwBs_le, hB60, hB16])
      (by dsimp [nwBs] at hnwBs_le; linarith [hnwBs_le, hB60, hB16])
      (by dsimp [nwBs] at hnwBs_le; linarith [hnwBs_le, hB60])
      hCpBank f3 rfl hShiftF3
      (by simp [f3, f2, f1, RAMData.set, mRegRPtr, mRegIn2Len, hIn2LenIn2])
      (by simp [f3, RAMData.set])
      (by have hf3t : f3.time = cIn2.time + 3 := rfl; dsimp [nwBs] at hnwBs_le; linarith [hf3t, htIn2_le, hnwBs_le, htime])
  obtain ⟨f5, hExCpL, hpcf5, hMemf5, hqf5, hTcf5, htf5, hRf5⟩ :=
    copyWordsCode_exec (spec := spec) (w := P.w) (maxTime := maxTime)
      mRegOne mRegSrc mRegDst mRegEnd mRegW
      (by simp [mRegOne, mRegSrc, mRegDst, mRegEnd, mRegW, mSys, Fin.ext_iff])
      P.saveLowBase 0 P.saveLowWords 305
      (by unfold Fits; rw [hSLB]; omega)
      (by unfold Fits; omega)
      (Or.inr (by rw [hSLB]; omega))
      hCpLow f4 hpcf4
      (by rw [hRf4 mRegOne (by simp) (by simp) (by simp) (by simp)]; exact hShiftF3.2.1)
      (by have hf3t : f3.time = cIn2.time + 3 := rfl; dsimp [nwBs] at hnwBs_le; linarith [htf4, hf3t, htIn2_le, hSL1028, hnwBs_le, htime])
  let c_res : RAMCfg (mprimRegs R.r r_B) := ⟨resPhase2PC, f5.data, f5.time + 1, f5.queries, f5.touched⟩
  have sfJ : ramExec (spec := spec) P.w p maxTime f5 = ramExec (spec := spec) P.w p maxTime c_res := by
    have hpJ : p[f5.pc]? = some (.jump resPhase2PC) := by
      rw [hpcf5]; simpa using hJRes 0 (by simp)
    simpa [c_res] using exec_jump (maxTime := maxTime) f5 hpJ
      (by have hf3t : f3.time = cIn2.time + 3 := rfl; dsimp [nwBs] at hnwBs_le; linarith [htf5, htf4, hf3t, htIn2_le, hSL1028, hnwBs_le, htime])
  have hRegRes : ∀ rg : Fin (mprimRegs R.r r_B),
      rg ≠ mRegSrc → rg ≠ mRegDst → rg ≠ mRegEnd → rg ≠ mRegW → rg ≠ mRegRPtr →
      c_res.data.regs rg = cIn2.data.regs rg := fun rg h1 h2 h3 h4 h5 => by
    dsimp [c_res]
    rw [hRf5 rg h1 h2 h3 h4, hRf4 rg h1 h2 h3 h4]
    simp [f3, f2, f1, RAMData.set, Function.update_of_ne h5]
  have hMFf3 : ∀ x, f3.data.mem x < 2 ^ P.w := by
    intro x; dsimp [f3, f2, RAMData.set]
    by_cases hx : x = 4 * P.bankSz
    · subst hx; rw [Function.update_self]; exact hFitsLoad.1
    · rw [Function.update_of_ne hx]; exact hSysIn2.rBank.memFit x
  have hMFf4 : ∀ x, f4.data.mem x < 2 ^ P.w := by
    intro x; rw [hMemf4]; split_ifs <;> exact hMFf3 _
  have hMFRes : ∀ x, c_res.data.mem x < 2 ^ P.w := by
    intro x; dsimp [c_res]; rw [hMemf5]; dsimp [copyMemRange]
    split_ifs <;> exact hMFf4 _
  have hSysRes : ShcrSysInv P c_res.data :=
    shcrSysInv_of_sysRegsEq hSysIn2 hMFRes fun rg hrg => by
      have hNot := isSysInvReg_not_mem25 hrg
      exact hRegRes rg
        (reg_ne_of_not_mem hNot (by simp [mRegSrc, mSys]))
        (reg_ne_of_not_mem hNot (by simp [mRegDst, mSys]))
        (reg_ne_of_not_mem hNot (by simp [mRegEnd, mSys]))
        (reg_ne_of_not_mem hNot (by simp [mRegW, mSys]))
        (reg_ne_of_not_mem hNot (by simp [mRegRPtr, mSys]))
  have hEmbRRes : ∀ i : Fin R.r, c_res.data.regs (mEmbR i) = σ.data.regs (mEmbR i) := fun i =>
    (hRegRes (mEmbR i) (by simp) (by simp) (by simp) (by simp) (by simp [mRegRPtr])).trans (hEmbRIn2 i)
  have hEmbBRes : ∀ j : Fin r_B, c_res.data.regs (mEmbB j) = σ.data.regs (mEmbB j) := fun j =>
    (hRegRes (mEmbB j) (by simp) (by simp) (by simp) (by simp) (by simp [mRegRPtr])).trans (hEmbBIn2 j)
  have hTcRes : ∀ a ∈ c_res.touched, a ∈ c_L0.touched ∨ a < 2 ^ P.w := by
    intro a ha
    dsimp [c_res] at ha; rw [hTcf5] at ha
    rcases Finset.mem_union.1 ha with ha51 | ha0
    · rcases Finset.mem_union.1 ha51 with ha4 | haSL
      · rcases hTcf4 a ha4 with ha3 | haS1 | haD4
        · dsimp [f3, f2] at ha3
          rcases Finset.mem_insert.1 ha3 with rfl | haIn2
          · exact Or.inr (by omega)
          · exact hTcIn2_sub a haIn2
        · dsimp [nwBs] at hnwBs_le; exact Or.inr (by omega)
        · dsimp [nwBs] at hnwBs_le; exact Or.inr (by omega)
      · rw [Finset.mem_Ico, hSLB] at haSL; exact Or.inr (by omega)
    · rw [Finset.mem_Ico] at ha0; exact Or.inr (by omega)
  have hSnapLoad : ∀ snapR : RAMSnapshot R.r,
      RAMDataFits P.w snapR.data →
      (∀ i : Fin R.r, σ.data.regs (mEmbR i) = snapR.data.regs i) →
      (∀ j < P.bankSz, σ.data.mem (4 * P.bankSz + j) = snapR.data.mem j) →
      ∃ c_R0 : RAMCfg R.r,
        ramLoad P.w snapR bs = some c_R0 ∧
        RAMDataFits P.w c_R0.data ∧
        RPhaseInv P.w P.bankSz c_R0 c_res := by
    intro snapR hSnapFit hRegsR hMemR
    let c_R0 : RAMCfg R.r :=
      { pc := 0
        data := ⟨snapR.data.regs, writeWords snapR.data.mem 0 (bs.length :: packBits P.w bs)⟩
        time := 0
        queries := 0
        touched := snapR.touched ∪ Finset.range ((packBits P.w bs).length + 1) }
    have hLoadR : ramLoad P.w snapR bs = some c_R0 := by
      unfold ramLoad; dsimp only; simp only [hFitsLoad, and_self, ↓reduceIte]; rfl
    refine ⟨c_R0, hLoadR, ramDataFits_ramLoad hSnapFit hLoadR,
      hSysRes.toRPhaseInv (fun i => (hEmbRRes i).trans (hRegsR i)) fun j hj => ?_⟩
    dsimp [c_res]; rw [hMemf5]; dsimp [copyMemRange]
    have hNot0j : ¬(0 ≤ 4 * P.bankSz + j ∧ 4 * P.bankSz + j < 0 + P.saveLowWords) := by omega
    rw [ite_eq_right hNot0j, hMemf4]
    rcases j with _ | j1
    · have hNot40 : ¬(4 * P.bankSz + 1 ≤ 4 * P.bankSz + 0 ∧
          4 * P.bankSz + 0 < 4 * P.bankSz + 1 + wordsFor P.w bs.length) := by omega
      rw [ite_eq_right hNot40, Nat.add_zero]
      dsimp [f3, f2, c_R0, RAMData.set]
      rw [Function.update_self]
      rw [writeWords_in snapR.data.mem 0 (bs.length :: packBits P.w bs) 0 (by simp)]; rfl
    · by_cases hj1 : j1 < wordsFor P.w bs.length
      · have hInB : 4 * P.bankSz + 1 ≤ 4 * P.bankSz + (j1 + 1) ∧
            4 * P.bankSz + (j1 + 1) < 4 * P.bankSz + 1 + wordsFor P.w bs.length := ⟨by omega, by omega⟩
        rw [ite_eq_left hInB, show 1 + (4 * P.bankSz + (j1 + 1) - (4 * P.bankSz + 1)) = 1 + j1 by omega]
        dsimp [f3, f2, RAMData.set]
        have h1j1 : 1 + j1 < P.saveLowWords := by dsimp [nwBs] at hnwBs_le; omega
        have hne4 : 1 + j1 ≠ 4 * P.bankSz := by omega
        rw [Function.update_of_ne hne4, hMemIn2_low (1 + j1) (by omega)]
        dsimp only [c_R0]
        have hj1P : j1 + 1 < (bs.length :: packBits P.w bs).length := by
          simp [packBits_length hw0]; omega
        have hWW1 : writeWords σ.data.mem 0 (bs.length :: packBits P.w bs) (1 + j1) =
            (bs.length :: packBits P.w bs)[j1 + 1]'hj1P := by
          simpa [Nat.add_comm] using writeWords_in σ.data.mem 0 (bs.length :: packBits P.w bs) (j1 + 1) hj1P
        have hWW2 : writeWords snapR.data.mem 0 (bs.length :: packBits P.w bs) (j1 + 1) =
            (bs.length :: packBits P.w bs)[j1 + 1]'hj1P := by
          simpa using writeWords_in snapR.data.mem 0 (bs.length :: packBits P.w bs) (j1 + 1) hj1P
        rw [hWW1, hWW2]
      · have hOutB : ¬(4 * P.bankSz + 1 ≤ 4 * P.bankSz + (j1 + 1) ∧
            4 * P.bankSz + (j1 + 1) < 4 * P.bankSz + 1 + wordsFor P.w bs.length) := by omega
        rw [ite_eq_right hOutB]
        dsimp [f3, f2, RAMData.set]
        have hne4 : 4 * P.bankSz + (j1 + 1) ≠ 4 * P.bankSz := by omega
        rw [Function.update_of_ne hne4, hMemIn2_low (4 * P.bankSz + (j1 + 1)) (by omega)]
        dsimp only [c_R0]
        rw [writeWords_out σ.data.mem 0 _ (4 * P.bankSz + (j1 + 1)) (by simp [packBits_length hw0]; omega),
            writeWords_out snapR.data.mem 0 _ (j1 + 1) (by simp [packBits_length hw0]; omega)]
        exact hMemR (j1 + 1) hj
  refine ⟨c_res, sf0.trans (sf1.trans (sf2.trans (hExCpB.trans (hExCpL.trans sfJ)))), rfl,
    by have hcRest : c_res.time = f5.time + 1 := rfl; have hf3t : f3.time = cIn2.time + 3 := rfl; dsimp [nwBs] at hnwBs_le; linarith [hcRest, htf5, htf4, hf3t, htIn2_le, hSL1028, hnwBs_le],
    by dsimp [c_res]; rw [hqf5, hqf4]; dsimp [f3, f2, f1]; rw [hqIn2],
    hTcRes, hSysRes,
    (hRegRes (mCapReg 0) (by simp) (by simp) (by simp) (by simp) (by simp [mRegRPtr])).trans hCap0In2,
    (hRegRes (mCapReg 1) (by simp) (by simp) (by simp) (by simp) (by simp [mRegRPtr])).trans hCap1In2,
    (hRegRes mRegQF (by simp) (by simp) (by simp) (by simp) (by simp [mRegRPtr])).trans hQFIn2,
    (hRegRes mRegRem0 (by simp) (by simp) (by simp) (by simp) (by simp [mRegRPtr])).trans hRem0In2,
    (hRegRes mRegRem1 (by simp) (by simp) (by simp) (by simp) (by simp [mRegRPtr])).trans hRem1In2,
    (hRegRes mRegIn2Len (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide))).trans hIn2LenIn2,
    (hRegRes mRegQSaveL (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide))).trans hQSaveLIn2,
    (hRegRes mRegAOut (by simp) (by simp) (by simp) (by simp) (by simp [mRegRPtr])).trans hAOutIn2,
    (hRegRes mRegARet (by simp) (by simp) (by simp) (by simp) (by simp [mRegRPtr])).trans hARetIn2,
    hEmbBRes, hEmbRRes,
    fun j hj => by
      dsimp [c_res]; rw [hMemf5]; dsimp [copyMemRange]
      have hjSL : j < P.saveLowWords := by omega
      have hNot0 : ¬(0 ≤ P.saveIn2Base + j ∧ P.saveIn2Base + j < 0 + P.saveLowWords) := by omega
      have hNot4 : ¬(4 * P.bankSz + 1 ≤ P.saveIn2Base + j ∧
          P.saveIn2Base + j < 4 * P.bankSz + 1 + wordsFor P.w bs.length) := by
        dsimp [nwBs] at hnwBs_le; omega
      rw [ite_eq_right hNot0, hMemf4, ite_eq_right hNot4]
      dsimp [f3, f2, RAMData.set]
      have hne4 : P.saveIn2Base + j ≠ 4 * P.bankSz := by omega
      rw [Function.update_of_ne hne4]
      exact hSaveIn2Mem j hj,
    fun a ha => by
      dsimp [c_res]; rw [hMemf5]; dsimp [copyMemRange]
      have hIn0 : 0 ≤ a ∧ a < 0 + P.saveLowWords := ⟨Nat.zero_le a, by omega⟩
      rw [ite_eq_left hIn0, hMemf4, hSLB]
      have hNot4 : ¬(4 * P.bankSz + 1 ≤ 7 * P.bankSz + a ∧
          7 * P.bankSz + a < 4 * P.bankSz + 1 + wordsFor P.w bs.length) := by
        dsimp [nwBs] at hnwBs_le; omega
      rw [ite_eq_right hNot4]
      dsimp [f3, f2, RAMData.set]
      have hne4 : 7 * P.bankSz + a ≠ 4 * P.bankSz := by omega
      rw [Function.update_of_ne hne4, hMemIn2_low (7 * P.bankSz + a) (by omega),
          writeWords_out σ.data.mem 0 _ (7 * P.bankSz + a) (by simp; omega), ← hSLB],
    fun a ha => by
      dsimp [c_res]; rw [hMemf5]; dsimp [copyMemRange]
      have hNot0 : ¬(0 ≤ a ∧ a < 0 + P.saveLowWords) := by omega
      have hNot4 : ¬(4 * P.bankSz + 1 ≤ a ∧ a < 4 * P.bankSz + 1 + wordsFor P.w bs.length) := by omega
      rw [ite_eq_right hNot0, hMemf4, ite_eq_right hNot4]
      dsimp [f3, f2, RAMData.set]
      have hne4 : a ≠ 4 * P.bankSz := by omega
      rw [Function.update_of_ne hne4, hMemIn2_low a (by omega),
          writeWords_out σ.data.mem 0 _ a (by simp; omega)],
    fun a ha => by
      dsimp [c_res]; rw [hMemf5]; dsimp [copyMemRange]
      have haGe : 7 * P.bankSz + 4096 ≤ a := by linarith [ha.1, hSQB]
      have hNot0 : ¬(0 ≤ a ∧ a < 0 + P.saveLowWords) := by omega
      have hNot4 : ¬(4 * P.bankSz + 1 ≤ a ∧ a < 4 * P.bankSz + 1 + wordsFor P.w bs.length) := by
        dsimp [nwBs] at hnwBs_le; omega
      rw [ite_eq_right hNot0, hMemf4, ite_eq_right hNot4]
      dsimp [f3, f2, RAMData.set]
      have hne4 : a ≠ 4 * P.bankSz := by omega
      rw [Function.update_of_ne hne4, hMemIn2_low a ha.2,
          writeWords_out σ.data.mem 0 _ a (by simp; omega)],
    hSnapLoad⟩

/-- Execute `segBoot2 P` (`0 .. boot2DonePC`, `≤ 510` steps) from `c_L0.pc = 0 ∧ c_L0.time = 0 ∧ c_L0.queries = 0`. -/
private theorem exec_segBoot2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {σ : RAMSnapshot (mprimRegs R.r r_B)} {c_L0 : RAMCfg (mprimRegs R.r r_B)}
    (hLay : ShcrLayoutOK P R p_B)
    (hBoot : ProgAt p 0 (segBoot2 P))
    (hpc0 : c_L0.pc = 0)
    (ht0 : c_L0.time = 0)
    (hq0 : c_L0.queries = 0)
    (hRegs0 : c_L0.data.regs = σ.data.regs)
    (htime : 510 ≤ maxTime) :
    ∃ cB : RAMCfg (mprimRegs R.r r_B),
      ramExec (spec := spec) P.w p maxTime c_L0 = ramExec (spec := spec) P.w p maxTime cB ∧
      cB.pc = boot2DonePC ∧
      cB.time ≤ 510 ∧
      cB.queries = 0 ∧
      cB.touched = c_L0.touched ∧
      cB.data.mem = c_L0.data.mem ∧
      ShiftConstInv P.w cB.data ∧
      cB.data.regs mRegBank = P.bankBase ∧
      cB.data.regs mRegBankSz = P.bankSz ∧
      cB.data.regs mRegStageRI = P.stageRIn ∧
      cB.data.regs mRegStageRO = P.stageROut ∧
      cB.data.regs mRegStageBI = P.stageBIn ∧
      cB.data.regs mRegStageBO = P.stageBOut ∧
      cB.data.regs (mCapReg 0) = min (σ.data.regs (mCapReg 0)) P.cap0 ∧
      cB.data.regs (mCapReg 1) = min (σ.data.regs (mCapReg 1)) P.cap1 ∧
      cB.data.regs (mCapReg 2) = 0 ∧
      cB.data.regs (mCapReg 3) = 0 ∧
      (∀ rg : Fin (mprimRegs R.r r_B),
        (20 ≤ rg.val ∧ rg.val < 29) ∨ rg.val = 31 ∨ (36 ≤ rg.val ∧ rg.val < 48) ∨ 304 ≤ rg.val →
        cB.data.regs rg = σ.data.regs rg) := by
  obtain ⟨hB60, hB16, hB11, _, _, _, _⟩ := hLay.bounds
  obtain ⟨hBB, hSRI, hSRO, _, _, _, _, hSBI, hSBO⟩ := shcrParams_addrs P
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  have hwFit : P.w < 2 ^ P.w := Nat.lt_two_pow_self
  have hPowPos : 0 < 2 ^ P.w := Nat.pow_pos (by decide)
  have hBootEq : segBoot2 (r_R := R.r) (r_B := r_B) P =
      ((clampCapCode (mCapReg 0) mRegTmp P.cap0 0 ++
        clampCapCode (mCapReg 1) mRegTmp P.cap1 3) ++
       [ .const (mCapReg 2) 0, .const (mCapReg 3) 0 ]) ++
      mprimConstBootCode P.w P.bankBase P.bankSz P.stageRIn P.stageROut P.stageBIn P.stageBOut := by
    simp [segBoot2, List.append_assoc]
  rw [hBootEq] at hBoot
  obtain ⟨hB123, hMBC0⟩ := ProgAt.split_append hBoot
  obtain ⟨hB12, hB2C0⟩ := ProgAt.split_append hB123
  obtain ⟨hCl0, hCl1_0⟩ := ProgAt.split_append hB12
  have hCl1 : ProgAt p 3 (clampCapCode (mCapReg 1) mRegTmp P.cap1 3) := by
    simpa [clampCapCode_length] using hCl1_0
  have hB2C : ProgAt p 6 [ .const (mCapReg 2) 0, .const (mCapReg 3) 0 ] := by
    simpa [clampCapCode_length] using hB2C0
  have hMBC : ProgAt p 8
      (mprimConstBootCode P.w P.bankBase P.bankSz P.stageRIn P.stageROut P.stageBIn P.stageBOut) := by
    simpa [clampCapCode_length] using hMBC0
  have hCap0Fit : Fits P.w P.cap0 := by unfold Fits MPrimShcrParams.cap0; omega
  have hCap1Fit : Fits P.w P.cap1 := by unfold Fits MPrimShcrParams.cap1; omega
  obtain ⟨b1, hExCl0, hpcb1, hMemb1, hqb1, hTcb1, htb1, hCap0b1, hRb1⟩ :=
    clampCapCode_exec (spec := spec) (w := P.w) (maxTime := maxTime)
      (mCapReg 0) mRegTmp P.cap0 0 (by simp) hCap0Fit hCl0
      c_L0 hpc0 (by linarith [ht0, htime])
  obtain ⟨b2, hExCl1, hpcb2, hMemb2, hqb2, hTcb2, htb2, hCap1b2, hRb2⟩ :=
    clampCapCode_exec (spec := spec) (w := P.w) (maxTime := maxTime)
      (mCapReg 1) mRegTmp P.cap1 3 (by simp) hCap1Fit hCl1
      b1 hpcb1 (by linarith [htb1, ht0, htime])
  let b3 : RAMCfg (mprimRegs R.r r_B) := ⟨7, b2.data.set (mCapReg 2) 0, b2.time + 1, b2.queries, b2.touched⟩
  let b4 : RAMCfg (mprimRegs R.r r_B) := ⟨8, b3.data.set (mCapReg 3) 0, b2.time + 2, b2.queries, b2.touched⟩
  have sb2 : ramExec (spec := spec) P.w p maxTime b2 = ramExec (spec := spec) P.w p maxTime b3 := by
    simpa [hpcb2, b3] using exec_const (maxTime := maxTime) b2 (hpcb2 ▸ (hB2C 0 (by simp))) hPowPos
      (by linarith [htb2, htb1, ht0, htime])
  have sb3 : ramExec (spec := spec) P.w p maxTime b3 = ramExec (spec := spec) P.w p maxTime b4 :=
    exec_const (maxTime := maxTime) b3 (by simpa using hB2C 1 (by simp)) hPowPos
      (by dsimp [b3]; linarith [htb2, htb1, ht0, htime])
  obtain ⟨cB, hExMBC, hpcB, htB, hMemB, hqB, hTcB, hShiftB,
      hrBank, hrBSz, hrSRI, hrSRO, hrSBI, hrSBO, hPrMBC⟩ :=
    exec_mprimConstBootCode (spec := spec) (w := P.w) (maxTime := maxTime) hw8 hwFit
      ⟨by rw [hBB]; omega, by omega, by rw [hSRI]; omega, by rw [hSRO]; omega,
       by rw [hSBI]; omega, by rw [hSBO]; omega⟩
      hMBC b4 rfl (by dsimp [b4]; linarith [htb2, htb1, ht0, htime])
  refine ⟨cB, hExCl0.trans (hExCl1.trans (sb2.trans (sb3.trans hExMBC))),
    by dsimp [boot2DonePC]; omega,
    by dsimp [b4] at htB; linarith [htB, htb2, htb1, ht0],
    by rw [hqB]; dsimp [b4]; rw [hqb2, hqb1, hq0],
    by rw [hTcB]; dsimp [b4]; rw [hTcb2, hTcb1],
    by rw [hMemB]; dsimp [b4, b3]; rw [hMemb2, hMemb1],
    hShiftB, hrBank, hrBSz, hrSRI, hrSRO, hrSBI, hrSBO,
    by
      rw [hPrMBC (mCapReg 0) (Or.inl ⟨by simp [mCapReg, mSys], by simp [mCapReg, mSys]⟩)]
      dsimp [b4, b3, RAMData.set]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
          hRb2 (mCapReg 0) (by simp) (by simp), hCap0b1, hRegs0],
    by
      rw [hPrMBC (mCapReg 1) (Or.inl ⟨by simp [mCapReg, mSys], by simp [mCapReg, mSys]⟩)]
      dsimp [b4, b3, RAMData.set]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
          hCap1b2, hRb1 (mCapReg 1) (by simp) (by simp), hRegs0],
    by
      rw [hPrMBC (mCapReg 2) (Or.inl ⟨by simp [mCapReg, mSys], by simp [mCapReg, mSys]⟩)]
      simp [b4, b3, RAMData.set],
    by
      rw [hPrMBC (mCapReg 3) (Or.inl ⟨by simp [mCapReg, mSys], by simp [mCapReg, mSys]⟩)]
      simp [b4, RAMData.set],
    fun rg hrg => by
      have hPrArg : (16 ≤ rg.val ∧ rg.val < 29) ∨ rg.val = 31 ∨
          (36 ≤ rg.val ∧ rg.val < 48) ∨ 304 ≤ rg.val := by omega
      have hne : rg ≠ mCapReg 0 ∧ rg ≠ mCapReg 1 ∧ rg ≠ mCapReg 2 ∧ rg ≠ mCapReg 3 ∧ rg ≠ mRegTmp := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro e; have hv := congrArg Fin.val e; simp [mCapReg, mSys] at hv; omega
        · intro e; have hv := congrArg Fin.val e; simp [mCapReg, mSys] at hv; omega
        · intro e; have hv := congrArg Fin.val e; simp [mCapReg, mSys] at hv; omega
        · intro e; have hv := congrArg Fin.val e; simp [mCapReg, mSys] at hv; omega
        · intro e; have hv := congrArg Fin.val e; simp [mRegTmp, mSys] at hv; omega
      rw [hPrMBC rg hPrArg]
      dsimp [b4, b3, RAMData.set]
      rw [Function.update_of_ne hne.2.2.2.1, Function.update_of_ne hne.2.2.1,
          hRb2 rg hne.2.1 hne.2.2.2.2, hRb1 rg hne.1 hne.2.2.2.2, hRegs0]⟩

/-- Execute `segBoot2 P` + `segEntry2 P R` (`0 .. 315`, `≤ 20000` steps) from `ramLoad P.w σ bs = some c_L0`
(`bs.length ≤ ramWireMin`, `RAMDataFits P.w σ.data`):
- `σ.data.regs mRegPaused = 3`: jumps to `abort2PC R`;
- `σ.data.regs mRegPaused ≠ 2 ∧ ≠ 3`: copies `packBits P.w bs` to `P.saveIn2Base`, sets
  `mRegIn2Len = bs.length`, and jumps to `finPrep2PC R` with bank 4 equal to `σ.data.mem`;
- `σ.data.regs mRegPaused = 2`: copies `packBits P.w bs` to `P.saveIn2Base`, loads `bs` into bank 4
  via `copyDynWordsCode` (`ramLoad P.w snapR bs = some c_R0` without overwriting `snapR` above
  `1 + wordsFor P.w bs.length`), restores low words `0 .. P.saveLowWords` from `P.saveLowBase`,
  and jumps to `resPhase2PC`! -/
theorem exec_segBoot2_entry2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {σ : RAMSnapshot (mprimRegs R.r r_B)} {bs : List Bool} {c_L0 : RAMCfg (mprimRegs R.r r_B)}
    (hLay : ShcrLayoutOK P R p_B)
    (hFitsσ : RAMDataFits P.w σ.data)
    (hbs : bs.length ≤ ramWireMin)
    (hLoadL : ramLoad P.w σ bs = some c_L0)
    (hBoot : ProgAt p 0 (segBoot2 P))
    (hEnt : ProgAt p boot2DonePC (segEntry2 P R))
    (htime : 20000 ≤ maxTime) :
    (σ.data.regs mRegPaused = 3 ∧
      ∃ c_ab : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c_L0 = ramExec (spec := spec) P.w p maxTime c_ab ∧
        c_ab.pc = abort2PC (r_B := r_B) R ∧
        c_ab.time ≤ 600 ∧
        c_ab.queries = 0 ∧
        (∀ a ∈ c_ab.touched, a ∈ c_L0.touched)) ∨
    (σ.data.regs mRegPaused ≠ 2 ∧ σ.data.regs mRegPaused ≠ 3 ∧
      ∃ c_fp : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c_L0 = ramExec (spec := spec) P.w p maxTime c_fp ∧
        c_fp.pc = finPrep2PC (r_B := r_B) R ∧
        c_fp.time ≤ 8000 ∧
        c_fp.queries = 0 ∧
        (∀ a ∈ c_fp.touched, a ∈ c_L0.touched ∨ a < 2 ^ P.w) ∧
        ShcrSysInv P c_fp.data ∧
        c_fp.data.regs (mCapReg 0) = min (σ.data.regs (mCapReg 0)) P.cap0 ∧
        c_fp.data.regs (mCapReg 1) = min (σ.data.regs (mCapReg 1)) P.cap1 ∧
        c_fp.data.regs mRegPaused = σ.data.regs mRegPaused ∧
        c_fp.data.regs mRegIn2Len = bs.length ∧
        (∀ j (hj : j < (packBits P.w bs).length),
          c_fp.data.mem (P.saveIn2Base + j) = (packBits P.w bs)[j]'hj) ∧
        (∀ j < P.bankSz, c_fp.data.mem (4 * P.bankSz + j) = σ.data.mem (4 * P.bankSz + j)) ∧
        (∀ i : Fin R.r, c_fp.data.regs (mEmbR i) = σ.data.regs (mEmbR i))) ∨
    (σ.data.regs mRegPaused = 2 ∧
      ∃ c_res : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime c_L0 = ramExec (spec := spec) P.w p maxTime c_res ∧
        c_res.pc = resPhase2PC ∧
        c_res.time ≤ 20000 ∧
        c_res.queries = 0 ∧
        (∀ a ∈ c_res.touched, a ∈ c_L0.touched ∨ a < 2 ^ P.w) ∧
        ShcrSysInv P c_res.data ∧
        c_res.data.regs (mCapReg 0) = min (σ.data.regs (mCapReg 0)) P.cap0 ∧
        c_res.data.regs (mCapReg 1) = min (σ.data.regs (mCapReg 1)) P.cap1 ∧
        c_res.data.regs mRegQF = P.qf ∧
        c_res.data.regs mRegRem0 = σ.data.regs mRegRem0 ∧
        c_res.data.regs mRegRem1 = σ.data.regs mRegRem1 ∧
        c_res.data.regs mRegIn2Len = bs.length ∧
        c_res.data.regs mRegQSaveL = σ.data.regs mRegQSaveL ∧
        c_res.data.regs mRegAOut = σ.data.regs mRegAOut ∧
        c_res.data.regs mRegARet = σ.data.regs mRegARet ∧
        (∀ j : Fin r_B, c_res.data.regs (mEmbB j) = σ.data.regs (mEmbB j)) ∧
        (∀ i : Fin R.r, c_res.data.regs (mEmbR i) = σ.data.regs (mEmbR i)) ∧
        (∀ j (hj : j < (packBits P.w bs).length),
          c_res.data.mem (P.saveIn2Base + j) = (packBits P.w bs)[j]'hj) ∧
        (∀ a < P.saveLowWords, c_res.data.mem a = σ.data.mem (P.saveLowBase + a)) ∧
        (∀ a, P.saveLowWords ≤ a ∧ a < 4 * P.bankSz → c_res.data.mem a = σ.data.mem a) ∧
        (∀ a, P.saveQBase ≤ a ∧ a < P.saveIn2Base → c_res.data.mem a = σ.data.mem a) ∧
        (∀ snapR : RAMSnapshot R.r,
          RAMDataFits P.w snapR.data →
          (∀ i : Fin R.r, σ.data.regs (mEmbR i) = snapR.data.regs i) →
          (∀ j < P.bankSz, σ.data.mem (4 * P.bankSz + j) = snapR.data.mem j) →
          ∃ c_R0 : RAMCfg R.r,
            ramLoad P.w snapR bs = some c_R0 ∧
            RAMDataFits P.w c_R0.data ∧
            RPhaseInv P.w P.bankSz c_R0 c_res)) := by
  obtain ⟨hB60, hB16, hB11, hSL1028, _, _, _⟩ := hLay.bounds
  obtain ⟨hBB, hSRI, hSRO, hSLB, hSQB, hSI2, _, hSBI, hSBO⟩ := shcrParams_addrs P
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hPowPos : 0 < 2 ^ P.w := Nat.pow_pos (by decide)
  have hLoadEq := hLoadL
  unfold ramLoad at hLoadEq; dsimp only at hLoadEq
  split_ifs at hLoadEq with hFitsLoad
  have hL0_eq : c_L0 =
      { pc := 0
        data := ⟨σ.data.regs, writeWords σ.data.mem 0 (bs.length :: packBits P.w bs)⟩
        time := 0
        queries := 0
        touched := σ.touched ∪ Finset.range ((packBits P.w bs).length + 1) } :=
    Option.some.inj hLoadEq.symm
  have hL0MemFit : ∀ x, c_L0.data.mem x < 2 ^ P.w :=
    (ramDataFits_ramLoad hFitsσ hLoadL).2
  have hPackLtSL : (packBits P.w bs).length + 1 ≤ P.saveLowWords := by
    rw [packBits_length hw0]
    have hwf := wordsFor_mono P.w hbs
    dsimp [MPrimShcrParams.saveLowWords]; omega
  have hCap0Fit : Fits P.w P.cap0 := by unfold Fits MPrimShcrParams.cap0; omega
  have hCap1Fit : Fits P.w P.cap1 := by unfold Fits MPrimShcrParams.cap1; omega
  have hQFFit   : Fits P.w P.qf   := by unfold Fits MPrimShcrParams.qf; omega
  obtain ⟨cB, hExBoot, hpcB_eq, htB_le, hqB_eq, hTcB_eq, hMemB_eq, hShiftB,
      hrBank, hrBSz, hrSRI, hrSRO, hrSBI, hrSBO, hCap0B, hCap1B, hCap2B, hCap3B, hRegB_other⟩ :=
    exec_segBoot2 (spec := spec) (maxTime := maxTime) (σ := σ) (c_L0 := c_L0) hLay hBoot
      (by rw [hL0_eq]) (by rw [hL0_eq]) (by rw [hL0_eq]) (by rw [hL0_eq]) (by linarith [htime])
  -- Split `segEntry2 P R`
  have hEntEq : segEntry2 (r_B := r_B) P R =
      (((([ .branch (.eq mRegPaused (mRegConst 3)) (abort2PC (r_B := r_B) R),
            .load mRegIn2Len mRegZero,
            .const mRegSaveIn2Base P.saveIn2Base,
            .const mRegSaveQBase P.saveQBase,
            .const mRegQF P.qf ] ++
          copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 1 P.saveIn2Base P.saveLowWords 281) ++
         [ .branch (.eq mRegPaused (mRegConst 2)) 292,
           .jump (finPrep2PC (r_B := r_B) R),
           .store mRegBank mRegIn2Len,
           .bin .add mRegRPtr mRegBank mRegOne ]) ++
        copyDynWordsCode mRegOne mRegIn2Len mRegRPtr 294) ++
       copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW P.saveLowBase 0 P.saveLowWords 305) ++
      [ .jump resPhase2PC ] := by
    simp [segEntry2, List.append_assoc]
  rw [hEntEq] at hEnt
  obtain ⟨hE1234, hJRes0⟩ := ProgAt.split_append hEnt
  obtain ⟨hE123, hCpLow0⟩ := ProgAt.split_append hE1234
  obtain ⟨hE12, hCpBank0⟩ := ProgAt.split_append hE123
  obtain ⟨hE1, hBr4_0⟩ := ProgAt.split_append hE12
  obtain ⟨hEHead5, hCpIn2_0⟩ := ProgAt.split_append hE1
  have hCpIn2 : ProgAt p 281
      (copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 1 P.saveIn2Base P.saveLowWords 281) := by
    simpa [boot2DonePC] using hCpIn2_0
  have hBr4 : ProgAt p 290
      [ .branch (.eq mRegPaused (mRegConst 2)) 292,
        .jump (finPrep2PC (r_B := r_B) R),
        .store mRegBank mRegIn2Len,
        .bin .add mRegRPtr mRegBank mRegOne ] := by
    simpa [boot2DonePC, copyWordsCode_length] using hBr4_0
  have hCpBank : ProgAt p 294 (copyDynWordsCode mRegOne mRegIn2Len mRegRPtr 294) := by
    simpa [boot2DonePC, copyWordsCode_length] using hCpBank0
  have hCpLow : ProgAt p 305
      (copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW P.saveLowBase 0 P.saveLowWords 305) := by
    simpa [boot2DonePC, copyWordsCode_length, copyDynWordsCode_length] using hCpLow0
  have hJRes : ProgAt p 314 [ .jump resPhase2PC ] := by
    simpa [boot2DonePC, copyWordsCode_length, copyDynWordsCode_length] using hJRes0
  have hPausedB : cB.data.regs mRegPaused = σ.data.regs mRegPaused :=
    hRegB_other mRegPaused (Or.inr (Or.inl (by simp [mSys])))
  have hConst3B : cB.data.regs (mRegConst 3) = 3 := by
    simpa [mRegConst] using hShiftB.2.2.2.2.2.2 ⟨3, by decide⟩
  by_cases hP3 : σ.data.regs mRegPaused = 3
  · -- Case `σ.data.regs mRegPaused = 3`: jumps to `abort2PC R`!
    left
    refine ⟨hP3, ⟨abort2PC (r_B := r_B) R, cB.data, cB.time + 1, cB.queries, cB.touched⟩, ?_,
      rfl, by dsimp only; linarith [htB_le], hqB_eq, fun a ha => by rw [hTcB_eq] at ha; exact ha⟩
    refine hExBoot.trans ?_
    simpa [hpcB_eq, boot2DonePC] using exec_branch_eq_true (spec := spec) (w := P.w) (maxTime := maxTime)
      cB (by rw [hpcB_eq]; exact hEHead5 0 (by simp))
      (by rw [hPausedB, hP3, hConst3B]) (by linarith [htB_le, htime])
  · right
    -- Execute instructions `276..281` + `copyWordsCode` (`281..290`)
    have hMem0_bs : cB.data.mem 0 = bs.length := by
      rw [hMemB_eq, hL0_eq]; dsimp only
      rw [writeWords_in σ.data.mem 0 (bs.length :: packBits P.w bs) 0 (by simp)]; rfl
    let eHead5 : RAMProgram (mprimRegs R.r r_B) :=
      [ .branch (.eq mRegPaused (mRegConst 3)) (abort2PC (r_B := r_B) R),
        .load mRegIn2Len mRegZero, .const mRegSaveIn2Base P.saveIn2Base,
        .const mRegSaveQBase P.saveQBase, .const mRegQF P.qf ]
    have hSafeE5 : StraightSafe P.w eHead5 cB := by
      simp [eHead5, StraightSafe, StraightSafe1, hPausedB, hConst3B, hQFFit]
      exact ⟨hP3, by unfold Fits; rw [hSI2]; omega, by unfold Fits; rw [hSQB]; omega⟩
    set e5 := straightExec eHead5 cB
    have hExE5 := ramExec_of_straightExec (spec := spec) (maxTime := maxTime) (hpcB_eq ▸ hEHead5) hSafeE5
      (by simp [eHead5]; linarith [htB_le, htime])
    have he5_pc : e5.pc = 281 := by rw [straightExec_pc hSafeE5, hpcB_eq]; rfl
    have he5_t : e5.time = cB.time + 5 := by rw [straightExec_time hSafeE5]; rfl
    have he5_mem : e5.data.mem = cB.data.mem := straightExec_mem_of_noStore hSafeE5 rfl
    obtain ⟨cIn2, hExCpIn2, hpcIn2, hMemIn2, hqIn2, hTcIn2, htIn2, hRIn2⟩ :=
      copyWordsCode_exec (spec := spec) (w := P.w) (maxTime := maxTime)
        mRegOne mRegSrc mRegDst mRegEnd mRegW
        (by simp [mRegOne, mRegSrc, mRegDst, mRegEnd, mRegW, mSys, Fin.ext_iff])
        1 P.saveIn2Base P.saveLowWords 281
        (by unfold Fits; omega) (by unfold Fits; rw [hSI2]; omega) (Or.inl (by rw [hSI2]; omega))
        hCpIn2 e5 he5_pc
        (by rw [straightExec_reg_of_not_mem hSafeE5 (by simp [eHead5, writtenRegs, writtenReg1, mRegIn2Len, mRegSaveIn2Base, mRegSaveQBase])]; exact hShiftB.2.1)
        (by linarith [he5_t, htB_le, hSL1028, htime])
    have hExToIn2 : ramExec (spec := spec) P.w p maxTime c_L0 = ramExec (spec := spec) P.w p maxTime cIn2 :=
      hExBoot.trans (hExE5.trans hExCpIn2)
    have hRegIn2_cB : ∀ rg : Fin (mprimRegs R.r r_B),
        rg.val ∉ ([0, 2, 3, 10, 44, 45, 46, 47] : List ℕ) → cIn2.data.regs rg = cB.data.regs rg := fun rg hNot =>
      (hRIn2 rg (reg_ne_of_not_mem hNot (by simp [mRegSrc, mSys])) (reg_ne_of_not_mem hNot (by simp [mRegDst, mSys]))
        (reg_ne_of_not_mem hNot (by simp [mRegEnd, mSys])) (reg_ne_of_not_mem hNot (by simp [mRegW, mSys]))).trans
        (straightExec_reg_of_not_mem hSafeE5 (by
          simp only [eHead5, writtenRegs, writtenReg1, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨reg_ne_of_not_mem hNot (by simp [mRegIn2Len, mSys]), reg_ne_of_not_mem hNot (by simp [mRegSaveIn2Base, mSys]),
            reg_ne_of_not_mem hNot (by simp [mRegSaveQBase, mSys]), reg_ne_of_not_mem hNot (by simp [mRegQF, mSys])⟩))
    have hMFIn2 : ∀ x, cIn2.data.mem x < 2 ^ P.w := fun x => by
      rw [hMemIn2]; dsimp [copyMemRange]; split_ifs <;> rw [he5_mem, hMemB_eq] <;> exact hL0MemFit _
    have hShiftIn2 : ShiftConstInv P.w cIn2.data := hShiftB.of_regs_eq (fun rg hrg =>
      hRegIn2_cB rg (fun hIn => by rcases hrg with h1 | h2; { simp at h1 hIn; omega }; { simp at hIn; omega }))
    have hCap0In2 : cIn2.data.regs (mCapReg 0) = min (σ.data.regs (mCapReg 0)) P.cap0 :=
      (hRegIn2_cB (mCapReg 0) (by simp [mCapReg, mSys])).trans hCap0B
    have hCap1In2 : cIn2.data.regs (mCapReg 1) = min (σ.data.regs (mCapReg 1)) P.cap1 :=
      (hRegIn2_cB (mCapReg 1) (by simp [mCapReg, mSys])).trans hCap1B
    have hSysIn2 : ShcrSysInv P cIn2.data := by
      refine ⟨⟨hShiftIn2, (hRegIn2_cB mRegBank (by simp [mSys])).trans hrBank,
        (hRegIn2_cB mRegBankSz (by simp [mSys])).trans hrBSz,
        (hRegIn2_cB mRegStageRI (by simp [mSys])).trans hrSRI,
        (hRegIn2_cB mRegStageRO (by simp [mSys])).trans hrSRO, hMFIn2⟩,
        (hRegIn2_cB mRegStageBI (by simp [mSys])).trans hrSBI,
        (hRegIn2_cB mRegStageBO (by simp [mSys])).trans hrSBO,
        by rw [hRIn2 mRegSaveQBase (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide))]; simp [e5, eHead5, straightExec, straightStep1, RAMData.set, mRegSaveQBase],
        by rw [hRIn2 mRegSaveIn2Base (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide))]; simp [e5, eHead5, straightExec, straightStep1, RAMData.set, mRegSaveQBase, mRegSaveIn2Base],
        fun cls => ?_⟩
      rcases cls with ⟨_ | ⟨_ | ⟨_ | ⟨_ | _⟩⟩⟩, hlt⟩
      · change cIn2.data.regs (mCapReg 0) < 2 ^ P.w; rw [hCap0In2]; exact lt_of_le_of_lt (Nat.min_le_right _ _) hCap0Fit
      · change cIn2.data.regs (mCapReg 1) < 2 ^ P.w; rw [hCap1In2]; exact lt_of_le_of_lt (Nat.min_le_right _ _) hCap1Fit
      · change cIn2.data.regs (mCapReg 2) < 2 ^ P.w; rw [hRegIn2_cB (mCapReg 2) (by simp [mCapReg, mSys]), hCap2B]; exact hPowPos
      · change cIn2.data.regs (mCapReg 3) < 2 ^ P.w; rw [hRegIn2_cB (mCapReg 3) (by simp [mCapReg, mSys]), hCap3B]; exact hPowPos
      · omega
    have hSaveIn2Mem : ∀ j (hj : j < (packBits P.w bs).length),
        cIn2.data.mem (P.saveIn2Base + j) = (packBits P.w bs)[j]'hj := fun j hj => by
      rw [hMemIn2]; dsimp [copyMemRange]
      have hjSL : j < P.saveLowWords := by omega
      simp only [Nat.le_add_right, Nat.add_lt_add_left hjSL, and_self, ↓reduceIte,
        Nat.add_sub_cancel_left, he5_mem, hMemB_eq, hL0_eq]
      rw [show 1 + j = 0 + (j + 1) by omega, writeWords_in σ.data.mem 0 (bs.length :: packBits P.w bs) (j + 1) (by simp; omega)]; simp
    have hPausedIn2 : cIn2.data.regs mRegPaused = σ.data.regs mRegPaused :=
      (hRegIn2_cB mRegPaused (by simp [mSys])).trans hPausedB
    have hConst2In2 : cIn2.data.regs (mRegConst 2) = 2 := by
      simpa [mRegConst] using hShiftIn2.2.2.2.2.2.2 ⟨2, by decide⟩
    have hIn2LenIn2 : cIn2.data.regs mRegIn2Len = bs.length := by
      rw [hRIn2 mRegIn2Len (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide)) (mSys_ne (by decide))]
      simp [e5, eHead5, straightExec, straightStep1, RAMData.set, mRegSaveQBase, mRegSaveIn2Base, mRegIn2Len, hShiftB.1, hMem0_bs]
    have hTcIn2_sub : ∀ a ∈ cIn2.touched, a ∈ c_L0.touched ∨ a < 2 ^ P.w := fun a ha => by
      rw [hTcIn2] at ha
      rcases Finset.mem_union.1 ha with ha1 | haD
      · rcases Finset.mem_union.1 ha1 with haE5 | haS
        · simp only [e5, eHead5, straightExec, straightStep1, hShiftB.1, hTcB_eq, Finset.mem_insert] at haE5
          rcases haE5 with rfl | hc; exact Or.inr hPowPos; exact Or.inl hc
        · rw [Finset.mem_Ico] at haS; exact Or.inr (by omega)
      · rw [Finset.mem_Ico, hSI2] at haD; exact Or.inr (by omega)
    have htIn2_le : cIn2.time ≤ 6700 := by linarith [htIn2, he5_t, htB_le, hSL1028]
    have hMemIn2_low : ∀ a < P.saveIn2Base,
        cIn2.data.mem a = writeWords σ.data.mem 0 (bs.length :: packBits P.w bs) a := fun a ha => by
      rw [hMemIn2]; dsimp [copyMemRange]; rw [ite_eq_right (by omega), he5_mem, hMemB_eq, hL0_eq]
    have hEmbRIn2 : ∀ i : Fin R.r, cIn2.data.regs (mEmbR i) = σ.data.regs (mEmbR i) := fun i =>
      (hRegIn2_cB (mEmbR i) (by simp [mEmbR]; omega)).trans (hRegB_other (mEmbR i) (Or.inr (Or.inr (Or.inr (by simp [mEmbR])))))
    by_cases hP2 : σ.data.regs mRegPaused = 2
    · right
      obtain ⟨c_res, hExRes, hRestRes⟩ :=
        exec_segEntry2_resume (spec := spec) (maxTime := maxTime) (σ := σ) (bs := bs)
          (c_L0 := c_L0) (cIn2 := cIn2) hLay hbs hFitsLoad hPackLtSL
          hBr4 hCpBank hCpLow hJRes hpcIn2 htIn2_le (hqIn2.trans ((straightExec_queries hSafeE5).trans hqB_eq)) hTcIn2_sub hSysIn2
          hCap0In2 hCap1In2
          (by rw [hRIn2 mRegQF (by simp) (by simp) (by simp) (by simp)]; simp [e5, eHead5, straightExec, straightStep1, RAMData.set])
          ((hRegIn2_cB mRegRem0 (by simp [mSys])).trans (hRegB_other mRegRem0 (Or.inr (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩)))))
          ((hRegIn2_cB mRegRem1 (by simp [mSys])).trans (hRegB_other mRegRem1 (Or.inr (Or.inr (Or.inl ⟨by simp [mSys], by simp [mSys]⟩)))))
          hIn2LenIn2
          ((hRegIn2_cB mRegQSaveL (by simp [mRegQSaveL, mSys])).trans (hRegB_other mRegQSaveL (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQSaveL, mSys], by simp [mRegQSaveL, mSys]⟩)))))
          ((hRegIn2_cB mRegAOut (by simp [mSys])).trans (hRegB_other mRegAOut (Or.inl ⟨by simp [mSys], by simp [mSys]⟩)))
          ((hRegIn2_cB mRegARet (by simp [mSys])).trans (hRegB_other mRegARet (Or.inl ⟨by simp [mSys], by simp [mSys]⟩)))
          (hPausedIn2.trans hP2)
          (fun j => (hRegIn2_cB (mEmbB j) (by simp [mEmbB]; omega)).trans (hRegB_other (mEmbB j) (Or.inr (Or.inr (Or.inr (by simp [mEmbB]; omega))))))
          hEmbRIn2 hSaveIn2Mem hMemIn2_low htime
      exact ⟨hP2, c_res, hExToIn2.trans hExRes, hRestRes⟩
    · left; refine ⟨hP2, hP3, ?_⟩
      let g1 : RAMCfg (mprimRegs R.r r_B) := ⟨291, cIn2.data, cIn2.time + 1, cIn2.queries, cIn2.touched⟩
      let c_fp : RAMCfg (mprimRegs R.r r_B) := ⟨finPrep2PC (r_B := r_B) R, cIn2.data, cIn2.time + 2, cIn2.queries, cIn2.touched⟩
      have sg0 : ramExec (spec := spec) P.w p maxTime cIn2 = ramExec (spec := spec) P.w p maxTime g1 := by
        simpa [g1, hpcIn2] using exec_branch_eq_false (spec := spec) (w := P.w) (maxTime := maxTime) cIn2
          (hpcIn2 ▸ hBr4 0 (by simp)) (by rw [hPausedIn2, hConst2In2]; exact hP2) (by linarith [htIn2_le, htime])
      have sg1 := exec_jump (spec := spec) (w := P.w) (maxTime := maxTime) g1
        (by simpa using hBr4 1 (by simp)) (by dsimp [g1]; linarith [htIn2_le, htime])
      have hSI2_gt5 : 5 * P.bankSz < P.saveIn2Base := by linarith [hSI2, hB60]
      refine ⟨c_fp, hExToIn2.trans (sg0.trans sg1), rfl, by dsimp [c_fp]; linarith [htIn2_le],
        hqIn2.trans ((straightExec_queries hSafeE5).trans hqB_eq), hTcIn2_sub, hSysIn2, hCap0In2, hCap1In2,
        hPausedIn2, hIn2LenIn2, hSaveIn2Mem,
        fun j hj => by dsimp [c_fp]; rw [hMemIn2_low (4 * P.bankSz + j) (by omega)]; exact writeWords_out σ.data.mem 0 _ (4 * P.bankSz + j) (by simp; omega),
        hEmbRIn2⟩

/-- Execute `segFinPrep2 R` (`300` instructions at `finPrep2PC R` -> `finPhase2PC R` in `≤ 9000`
steps), loading `bOut :: bs` (`bOut = decide (c.data.regs mRegPaused ≠ 0)`) into bank 4! -/
theorem exec_segFinPrep2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c : RAMCfg (mprimRegs R.r r_B)} {snapR : RAMSnapshot R.r} {bs : List Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hProg : ProgAt p (finPrep2PC (r_B := r_B) R) (segFinPrep2 R))
    (hpc : c.pc = finPrep2PC (r_B := r_B) R)
    (hSys : ShcrSysInv P c.data)
    (hSnapFit : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hbs : bs.length ≤ ramWireMin)
    (hIn2Len : c.data.regs mRegIn2Len = bs.length)
    (hIn2Mem : ∀ j (hj : j < (packBits P.w bs).length),
      c.data.mem (P.saveIn2Base + j) = (packBits P.w bs)[j]'hj)
    (htime : c.time + 9000 ≤ maxTime) :
    let bOut := decide (c.data.regs mRegPaused ≠ 0)
    ∃ (c_R0 : RAMCfg R.r) (c_out : RAMCfg (mprimRegs R.r r_B)),
      ramLoad P.w snapR (bOut :: bs) = some c_R0 ∧
      RAMDataFits P.w c_R0.data ∧
      ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
      c_out.pc = finPhase2PC (r_B := r_B) R ∧
      c_out.time ≤ c.time + 9000 ∧
      c_out.queries = c.queries ∧
      (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
      ShcrSysInv P c_out.data ∧
      RPhaseInv P.w P.bankSz c_R0 c_out ∧
      c_out.data.regs (mCapReg 0) = c.data.regs (mCapReg 0) ∧
      c_out.data.regs (mCapReg 1) = c.data.regs (mCapReg 1) := by
  dsimp only
  obtain ⟨hB60, hB16, hB11, hSL1028, _, _, _⟩ := hLay.bounds
  obtain ⟨hBB, _, _, _, _, hSI2, _, _, _⟩ := shcrParams_addrs P
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hw2 : 2 ≤ P.w := by have := hLay.w_ge; omega
  have hbs65 : bs.length ≤ 65536 := by change bs.length ≤ 65536 at hbs; exact hbs
  have hnwBs_le : wordsFor P.w bs.length ≤ 1026 := by
    have := wordsFor_mono P.w hbs
    dsimp [MPrimShcrParams.saveLowWords] at hSL1028; omega
  have hnwCons_le : wordsFor P.w (1 + bs.length) ≤ 1028 := by
    have h1 : wordsFor P.w (1 + bs.length) ≤ wordsFor P.w bs.length + 1 := by
      unfold wordsFor; simp only [show P.w ≠ 0 by omega, ↓reduceIte]
      exact Nat.div_le_of_le_mul (by
        have hmul := Nat.div_add_mod (bs.length + P.w - 1) P.w
        have hmod := Nat.mod_lt (bs.length + P.w - 1) hw0
        rw [Nat.mul_add, Nat.mul_one]
        omega)
    omega
  let base := finPrep2PC (r_B := r_B) R
  have hSegEq : segFinPrep2 (r_B := r_B) R =
      (([ .bin .add mRegTmp mRegIn2Len mRegOne,
          .store mRegBank mRegTmp,
          .bin .add mRegRPtr mRegBank mRegOne,
          .branch (.eq mRegPaused mRegZero) (base + 153),
          .jump (base + 5) ] ++
        prependBit1Code mRegSaveIn2Base mRegIn2Len mRegRPtr true (base + 5)) ++
       [ .jump (base + 300) ]) ++
      prependBit1Code mRegSaveIn2Base mRegIn2Len mRegRPtr false (base + 153) := by
    simp only [segFinPrep2, base, List.append_assoc]
  rw [hSegEq] at hProg
  obtain ⟨hP123, hPrepF0⟩ := ProgAt.split_append hProg
  obtain ⟨hP12, hJEnd0⟩ := ProgAt.split_append hP123
  obtain ⟨hHead5, hPrepT0⟩ := ProgAt.split_append hP12
  have hPrepT : ProgAt p (base + 5)
      (prependBit1Code mRegSaveIn2Base mRegIn2Len mRegRPtr true (base + 5)) := by
    simpa [base] using hPrepT0
  have hJEnd : ProgAt p (base + 152) [ .jump (base + 300) ] := by
    simpa [base, prependBit1Code_length] using hJEnd0
  have hPrepF : ProgAt p (base + 153)
      (prependBit1Code mRegSaveIn2Base mRegIn2Len mRegRPtr false (base + 153)) := by
    simpa [base, prependBit1Code_length] using hPrepF0
  -- Execute instructions `0..2`: `mRegTmp := bs.length + 1`, `mem[4 * bankSz] := bs.length + 1`, `mRegRPtr := 4 * bankSz + 1`
  let c1 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨base + 1, c.data.set mRegTmp (bs.length + 1), c.time + 1, c.queries, c.touched⟩
  let c2 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨base + 2, ⟨c1.data.regs, Function.update c.data.mem (4 * P.bankSz) (bs.length + 1)⟩,
     c.time + 2, c.queries, insert (4 * P.bankSz) c.touched⟩
  let c3 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨base + 3, c2.data.set mRegRPtr (4 * P.bankSz + 1), c.time + 3, c.queries, c2.touched⟩
  have s0 : ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c1 := by
    simpa [hpc, c1, base] using exec_bin c (by rw [hpc]; exact hHead5 0 (by simp)) (f := .add)
      (v := bs.length + 1)
      (by dsimp [RAMBinOp.eval]; rw [hIn2Len, hSys.rBank.shiftInv.2.1])
      (by unfold Fits; omega) (by linarith [htime])
  have s1 : ramExec (spec := spec) P.w p maxTime c1 = ramExec (spec := spec) P.w p maxTime c2 :=
    exec_store c1 (by simpa [base] using hHead5 1 (by simp))
      (by simp [c1, RAMData.set, hSys.rBank.regBank])
      (by simp [c1, RAMData.set])
      (by change c.time + 1 + 1 ≤ maxTime; linarith [htime])
  have s2 : ramExec (spec := spec) P.w p maxTime c2 = ramExec (spec := spec) P.w p maxTime c3 :=
    exec_bin c2 (by simpa [base] using hHead5 2 (by simp)) (f := .add) (v := 4 * P.bankSz + 1)
      (by simp [c2, c1, RAMBinOp.eval, RAMData.set, hSys.rBank.regBank, hSys.rBank.shiftInv.2.1])
      (by unfold Fits; omega) (by change c.time + 2 + 1 ≤ maxTime; linarith [htime])
  have hSys3 : ShcrSysInv P c3.data :=
    shcrSysInv_of_sysRegsEq hSys
      (fun x => by
        dsimp [c3, c2, RAMData.set]
        by_cases hx : x = 4 * P.bankSz
        · subst hx; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hx]; exact hSys.rBank.memFit x)
      (fun rg hrg => by
        dsimp [c3, c2, c1, RAMData.set]
        have hne25 : rg ≠ mRegRPtr := by
          intro e; have hv := congrArg Fin.val e; simp [IsSysInvReg, mRegRPtr, mSys] at hv hrg; omega
        have hne1 : rg ≠ mRegTmp := by
          intro e; have hv := congrArg Fin.val e; simp [IsSysInvReg, mRegTmp, mSys] at hv hrg; omega
        rw [Function.update_of_ne hne25, Function.update_of_ne hne1])
  have hPaused3 : c3.data.regs mRegPaused = c.data.regs mRegPaused := by
    simp [c3, c2, c1, RAMData.set, mRegRPtr]
  let bOut := decide (c.data.regs mRegPaused ≠ 0)
  let c_R0 : RAMCfg R.r :=
    { pc := 0
      data := ⟨snapR.data.regs, writeWords snapR.data.mem 0 ((bOut :: bs).length :: packBits P.w (bOut :: bs))⟩
      time := 0
      queries := 0
      touched := snapR.touched ∪ Finset.range ((packBits P.w (bOut :: bs)).length + 1) }
  have hLoadR : ramLoad P.w snapR (bOut :: bs) = some c_R0 := by
    unfold ramLoad; dsimp only
    have hF1 : Fits P.w (bOut :: bs).length := by unfold Fits; simp; omega
    have hF2 : Fits P.w ((packBits P.w (bOut :: bs)).length + 1) := by
      unfold Fits; rw [packBits_length hw0, List.length_cons, Nat.add_comm bs.length 1]; omega
    simp only [hF1, hF2, and_self, ↓reduceIte]; rfl
  have hFitsR0 : RAMDataFits P.w c_R0.data := ramDataFits_ramLoad hSnapFit hLoadR
  -- Both branches (`bOut = false` at `base + 153`, `bOut = true` at `base + 5` + `.jump`) run `exec_prependBit1Code`!
  have hExecPrepend : ∀ (bPC : ℕ) (cStart : RAMCfg (mprimRegs R.r r_B)),
      ProgAt p bPC (prependBit1Code mRegSaveIn2Base mRegIn2Len mRegRPtr bOut bPC) →
      cStart = ⟨bPC, c3.data, cStart.time, c.queries, c2.touched⟩ →
      cStart.time ≤ c.time + 5 →
      ∃ c_p : RAMCfg (mprimRegs R.r r_B),
        ramExec (spec := spec) P.w p maxTime cStart = ramExec (spec := spec) P.w p maxTime c_p ∧
        c_p.pc = bPC + 147 ∧ c_p.time ≤ c.time + 8999 ∧ c_p.queries = c.queries ∧
        (∀ a ∈ c_p.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
        ShcrSysInv P c_p.data ∧ RPhaseInv P.w P.bankSz c_R0 c_p ∧
        c_p.data.regs (mCapReg 0) = c.data.regs (mCapReg 0) ∧
        c_p.data.regs (mCapReg 1) = c.data.regs (mCapReg 1) := by
    intro bPC cStart hPrepB hcSt hStT
    have hSI : cStart.data.regs mRegSaveIn2Base = P.saveIn2Base := by rw [hcSt]; exact hSys3.regSaveIn2
    have hIL : cStart.data.regs mRegIn2Len = bs.length := by
      rw [hcSt]; simp [c3, c2, c1, RAMData.set, mRegRPtr, mRegIn2Len, hIn2Len]
    have hRP : cStart.data.regs mRegRPtr = 4 * P.bankSz + 1 := by rw [hcSt]; simp [c3, RAMData.set]
    have hDiv8 : wordsFor P.w bs.length / 8 ≤ 129 := by omega
    have hMod8 : wordsFor P.w bs.length % 8 ≤ 7 := by omega
    obtain ⟨c_p, hExP, hpcP, htP, hqP, hTcP, _, hMFP, _, hWrP, _, hRP'⟩ :=
      exec_prependBit1Code (spec := spec) (w := P.w) (maxTime := maxTime) hw2
        ⟨mSys_ne (by decide), mSys_ne (by decide), mSys_ne (by decide), mSys_ne (by decide)⟩
        (mSys_ne (by decide))
        hPrepB cStart (by rw [hcSt]) (by rw [hcSt]; exact hSys3.rBank.shiftInv)
        (by simp only [hIL]; have := hLay.w_le; omega)
        (by simp only [hSI, hIL, hSI2]; omega)
        (by simp only [hRP, hIL]; omega)
        (fun i hi j hj => by simp only [hSI, hRP, hIL, hSI2] at hi hj ⊢; omega)
        (by rw [hcSt]; exact hSys3.rBank.memFit)
        (by simp only [hIL]; linarith [hStT, hDiv8, hMod8, htime])
    simp only [hSI, hIL, hRP] at htP hTcP hWrP
    have hMemEq : c_p.data.mem = writeWords c3.data.mem (4 * P.bankSz + 1) (packBits P.w (bOut :: bs)) := by
      rw [hcSt] at hWrP
      exact hWrP bs rfl fun j hj => by
        dsimp [c3, c2, RAMData.set]
        rw [Function.update_of_ne (by rw [hSI2]; omega)]; exact hIn2Mem j hj
    have hSysP : ShcrSysInv P c_p.data :=
      shcrSysInv_of_sysRegsEq hSys3 hMFP fun rg hrg =>
        (hRP' rg (by
          intro hIn
          simp [IsSysInvReg, mRegW, mRegTmp, mRegSrc, mRegDst, mRegCarry, mRegEnd, mRegAVal, mSys, Fin.ext_iff] at hIn hrg
          omega)).trans (by rw [hcSt])
    have hBank4 : ∀ j < P.bankSz, c_p.data.mem (4 * P.bankSz + j) = c_R0.data.mem j := fun j hj => by
      rw [hMemEq]; dsimp [c_R0]
      rcases j with _ | j1
      · simp only [Nat.add_zero]
        rw [writeWords_out _ (4 * P.bankSz + 1) _ (4 * P.bankSz) (by omega)]
        dsimp [c3, c2, RAMData.set]; rw [Function.update_self, writeWords_in snapR.data.mem 0 _ 0 (by simp)]; rfl
      · by_cases hj1 : j1 < (packBits P.w (bOut :: bs)).length
        · rw [show 4 * P.bankSz + (j1 + 1) = (4 * P.bankSz + 1) + j1 by omega,
              writeWords_in _ (4 * P.bankSz + 1) _ j1 hj1,
              show j1 + 1 = 0 + (j1 + 1) by omega,
              writeWords_in snapR.data.mem 0 _ (j1 + 1) (by simp; omega)]; simp
        · rw [writeWords_out _ (4 * P.bankSz + 1) _ (4 * P.bankSz + (j1 + 1)) (by omega),
              writeWords_out snapR.data.mem 0 _ (j1 + 1) (by simp; omega)]
          dsimp [c3, c2, RAMData.set]; rw [Function.update_of_ne (by omega)]; exact hMemR (j1 + 1) hj
    refine ⟨c_p, hExP, hpcP, by linarith [htP, hStT, hDiv8, hMod8], by rw [hqP, hcSt],
      fun a ha => by
        rcases Finset.mem_union.1 (hTcP ha) with ha1 | haD
        · rcases Finset.mem_union.1 ha1 with ha4 | haS
          · rw [hcSt] at ha4; dsimp [c2] at ha4
            rcases Finset.mem_insert.1 ha4 with rfl | hc
            · exact Or.inr (by omega)
            · exact Or.inl hc
          · rw [Finset.mem_Ico, hSI2] at haS; exact Or.inr (by omega)
        · rw [Finset.mem_Ico] at haD; exact Or.inr (by omega),
      hSysP,
      hSysP.toRPhaseInv (fun i => by rw [hRP' (mEmbR i) (by simp), hcSt]; simp [c3, c2, c1, c_R0, RAMData.set, mRegRPtr, hRegsR i]) hBank4,
      by rw [hRP' (mCapReg 0) (by simp), hcSt]; simp [c3, c2, c1, RAMData.set, mRegRPtr],
      by rw [hRP' (mCapReg 1) (by simp), hcSt]; simp [c3, c2, c1, RAMData.set, mRegRPtr]⟩
  by_cases hPZ : c.data.regs mRegPaused = 0
  · have hbF : bOut = false := decide_eq_false (by simp [hPZ])
    let c4 : RAMCfg (mprimRegs R.r r_B) := ⟨base + 153, c3.data, c.time + 4, c.queries, c2.touched⟩
    have s3 : ramExec (spec := spec) P.w p maxTime c3 = ramExec (spec := spec) P.w p maxTime c4 :=
      exec_branch_eq_true c3 (by simpa [base] using hHead5 3 (by simp))
        (by rw [hPaused3, hPZ, hSys3.rBank.shiftInv.1]) (by change c.time + 3 + 1 ≤ maxTime; linarith [htime])
    obtain ⟨c_out, hExP, hpcOut, htOut, hqOut, hTcOut, hSysOut, hRelOut, hC0, hC1⟩ :=
      hExecPrepend (base + 153) c4 (hbF.symm ▸ hPrepF) rfl (by dsimp [c4]; omega)
    exact ⟨c_R0, c_out, hLoadR, hFitsR0, s0.trans (s1.trans (s2.trans (s3.trans hExP))),
      by rw [hpcOut]; dsimp [base, finPhase2PC], by omega, hqOut, hTcOut, hSysOut, hRelOut, hC0, hC1⟩
  · have hbT : bOut = true := decide_eq_true hPZ
    let c4 : RAMCfg (mprimRegs R.r r_B) := ⟨base + 4, c3.data, c.time + 4, c.queries, c2.touched⟩
    let c5 : RAMCfg (mprimRegs R.r r_B) := ⟨base + 5, c3.data, c.time + 5, c.queries, c2.touched⟩
    have s3 : ramExec (spec := spec) P.w p maxTime c3 = ramExec (spec := spec) P.w p maxTime c4 :=
      exec_branch_eq_false c3 (by simpa [base] using hHead5 3 (by simp))
        (by rw [hPaused3, hSys3.rBank.shiftInv.1]; exact hPZ) (by change c.time + 3 + 1 ≤ maxTime; linarith [htime])
    have s4 : ramExec (spec := spec) P.w p maxTime c4 = ramExec (spec := spec) P.w p maxTime c5 :=
      exec_jump c4 (by simpa [base] using hHead5 4 (by simp)) (by change c.time + 4 + 1 ≤ maxTime; linarith [htime])
    obtain ⟨c6, hExP, hpc6, ht6, hq6, hTc6, hSys6, hRel6, hC0, hC1⟩ :=
      hExecPrepend (base + 5) c5 (hbT.symm ▸ hPrepT) rfl (by dsimp [c5]; omega)
    let c_out : RAMCfg (mprimRegs R.r r_B) := ⟨base + 300, c6.data, c6.time + 1, c6.queries, c6.touched⟩
    have sJ : ramExec (spec := spec) P.w p maxTime c6 = ramExec (spec := spec) P.w p maxTime c_out := by
      have hpJ : p[c6.pc]? = some (.jump (base + 300)) := by
        rw [hpc6]; simpa [base, Nat.add_assoc] using hJEnd 0 (by simp)
      simpa [c_out] using exec_jump (maxTime := maxTime) c6 hpJ (by omega)
    exact ⟨c_R0, c_out, hLoadR, hFitsR0, s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (hExP.trans sJ))))),
      by dsimp [c_out, base, finPhase2PC], by dsimp [c_out]; omega, hq6, hTc6, hSys6,
      ⟨hRel6.bank, hRel6.caps_fit, hRel6.regs_eq, hRel6.mem_eq⟩, hC0, hC1⟩

/-- Execute `hHandler2` (`2` instructions at `hHandler2PC R`) + `segFinPrep2 R` (`300` instructions
at `finPrep2PC R` -> `finPhase2PC R` in `≤ 9002` steps) when `p_B` halts with `bOut :: remOut`! -/
theorem exec_hHandler2_finPrep2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B maxTime : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)}
    {c : RAMCfg (mprimRegs R.r r_B)} {snapR : RAMSnapshot R.r}
    {bOut : Bool} {remOut bs : List Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hHH : ProgAt p (hHandler2PC (r_B := r_B) R) [ .load mRegW mRegAPtr, .bin .and mRegPaused mRegW mRegOne ])
    (hFP : ProgAt p (finPrep2PC (r_B := r_B) R) (segFinPrep2 R))
    (hpc : c.pc = hHandler2PC (r_B := r_B) R)
    (hSys : ShcrSysInv P c.data)
    (hSnapFit : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hPtrLt : c.data.regs mRegAPtr < 4 * P.bankSz)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs mRegAPtr) (c.data.regs mRegALen) =
      bOut :: remOut)
    (hbs : bs.length ≤ ramWireMin)
    (hIn2Len : c.data.regs mRegIn2Len = bs.length)
    (hIn2Mem : ∀ j (hj : j < (packBits P.w bs).length),
      c.data.mem (P.saveIn2Base + j) = (packBits P.w bs)[j]'hj)
    (htime : c.time + 9002 ≤ maxTime) :
    ∃ (c_R0 : RAMCfg R.r) (c_out : RAMCfg (mprimRegs R.r r_B)),
      ramLoad P.w snapR (bOut :: bs) = some c_R0 ∧
      RAMDataFits P.w c_R0.data ∧
      ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c_out ∧
      c_out.pc = finPhase2PC (r_B := r_B) R ∧
      c_out.time ≤ c.time + 9002 ∧
      c_out.queries = c.queries ∧
      (∀ a ∈ c_out.touched, a ∈ c.touched ∨ a < 2 ^ P.w) ∧
      ShcrSysInv P c_out.data ∧
      RPhaseInv P.w P.bankSz c_R0 c_out ∧
      c_out.data.regs (mCapReg 0) = c.data.regs (mCapReg 0) ∧
      c_out.data.regs (mCapReg 1) = c.data.regs (mCapReg 1) := by
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  let base := hHandler2PC (r_B := r_B) R
  let w0 := c.data.mem (c.data.regs mRegAPtr)
  let bVal : ℕ := if bOut then 1 else 0
  have hBit0 : w0.testBit 0 = bOut := by
    have hALPos : 0 < c.data.regs mRegALen := by
      have hL := congrArg List.length hUnp
      rw [unpackWords_length hw0, List.length_cons] at hL; omega
    have h0 := unpackWords_getElem hw0 c.data.mem (c.data.regs mRegAPtr) (c.data.regs mRegALen) 0 hALPos
    simp only [hUnp, List.getElem_cons_zero, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
    exact h0.symm
  have hAndEq : w0 &&& 1 = bVal := and_one_eq_of_testBit_zero hBit0
  let c1 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨base + 1, c.data.set mRegW w0, c.time + 1, c.queries, insert (c.data.regs mRegAPtr) c.touched⟩
  let c2 : RAMCfg (mprimRegs R.r r_B) :=
    ⟨finPrep2PC (r_B := r_B) R, c1.data.set mRegPaused bVal, c.time + 2, c.queries, c1.touched⟩
  have s0 : ramExec (spec := spec) P.w p maxTime c = ramExec (spec := spec) P.w p maxTime c1 := by
    simpa [hpc, c1, base] using exec_load (maxTime := maxTime) c (by rw [hpc]; exact hHH 0 (by simp)) rfl rfl (by linarith [htime])
  have s1 : ramExec (spec := spec) P.w p maxTime c1 = ramExec (spec := spec) P.w p maxTime c2 := by
    simpa [c2, base, finPrep2PC] using exec_bin (maxTime := maxTime) c1 (by dsimp [c1]; simpa [base] using hHH 1 (by simp)) (f := .and) (v := bVal)
      (by dsimp [c1, RAMBinOp.eval, RAMData.set]; rw [Function.update_self, Function.update_of_ne (mSys_ne (by decide)), hSys.rBank.shiftInv.2.1, hAndEq])
      (by unfold Fits; dsimp [bVal]; split_ifs <;> omega) (by change c.time + 1 + 1 ≤ maxTime; linarith [htime])
  have hSys2 : ShcrSysInv P c2.data :=
    shcrSysInv_of_sysRegsEq hSys hSys.rBank.memFit fun rg hrg => by
      dsimp [c2, c1, RAMData.set]
      rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp [IsSysInvReg, mRegPaused, mSys] at this hrg; omega),
          Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp [IsSysInvReg, mRegW, mSys] at this hrg; omega)]
  have hDecEq : decide (c2.data.regs mRegPaused ≠ 0) = bOut := by
    have : c2.data.regs mRegPaused = bVal := by simp [c2, c1, RAMData.set]
    rw [this]; cases bOut <;> rfl
  obtain ⟨c_R0, c_out, hLoadR, hFitsR0, hExFP, hpcOut, htOut, hqOut, hTcOut, hSysOut, hRelOut, hCap0, hCap1⟩ :=
    exec_segFinPrep2 (spec := spec) (maxTime := maxTime) hLay hFP rfl hSys2 hSnapFit
      (fun i => by simp [c2, c1, RAMData.set, hRegsR i]) hMemR hbs
      (by simp [c2, c1, RAMData.set, mRegIn2Len, hIn2Len]) (by dsimp [c2, c1, RAMData.set]; exact hIn2Mem)
      (by change (c.time + 2) + 9000 ≤ maxTime; rw [Nat.add_assoc]; exact htime)
  rw [hDecEq] at hLoadR
  refine ⟨c_R0, c_out, hLoadR, hFitsR0, s0.trans (s1.trans hExFP), hpcOut,
    by have hc2t : c2.time = c.time + 2 := rfl; rw [hc2t, Nat.add_assoc] at htOut; exact htOut, hqOut,
    fun a ha => by
      rcases hTcOut a ha with ha2 | hlt
      · dsimp [c2, c1] at ha2; rcases Finset.mem_insert.1 ha2 with rfl | hc; exact Or.inr (by omega); exact Or.inl hc
      · exact Or.inr hlt,
    hSysOut, hRelOut, by rw [hCap0]; simp [c2, c1, RAMData.set], by rw [hCap1]; simp [c2, c1, RAMData.set]⟩

/-! ## §3. Worst-Case `RAMPhaseHaltsStepAt` Chain (`Sp = 2 ^ P.w`) for Stage 1 and Stage 2 -/

private theorem rPhaseHaltsAt_to_ramRunHaltsAt_prim {r w T Q S_R bankSz : ℕ}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hSR_lt : S_R < bankSz)
    (hLoad : ramLoad w snap bs = some c₀)
    (hPost : ∀ out σ, post out σ → ∀ a ∈ σ.touched, a < S_R)
    (hPhase : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S_R pqPrimAnsBudget post snap bs) :
    ramRunHaltsAt primSpec w p T Q S_R primAnsBudget (fun s => ∀ a ∈ s, a < bankSz) post T c₀ := by
  rw [pqPrimAnsBudget_eq] at hPhase
  have hNE : ShortAnsNonemptyAt primSpec primAnsBudget :=
    (rModeSpec_primOnly 0 Bool).shortAns_nonempty
  have hNP := np_ramRunHaltsAt_of_phaseSupport hNE hLoad hPost fun o ho => by
    obtain ⟨out, c, rfl, ht, hq, _, hp⟩ := hPhase o ho
    exact ⟨out, c, rfl, ht, hq, hp⟩
  exact ramRunHaltsAt_weaken_memOK
    (fun s hs a ha => lt_trans (hs a ha) hSR_lt)
    (np_ramRunHaltsAt_iff.2 hNP)

private theorem rlen_add_w_lt_of_time {w bankSz T_H m : ℕ}
    (hw : 64 ≤ w) (hwLe : w ≤ 192) (hB16 : 16 * bankSz = 2 ^ w)
    (hBGe : 1024 ≤ bankSz)
    (hTH_fit : T_H * (w + 1) < bankSz)
    (hTime : 300 * wordsFor w m ≤ 32 * T_H) :
    m + w < 2 ^ w := by
  have hw1 : 1 ≤ w := by omega
  have hWF_le : wordsFor w m ≤ T_H := by omega
  have hmLe : m ≤ w * T_H := by
    by_contra hGt
    have hGe : w * (T_H + 1) ≤ m + w - 1 := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hDiv : T_H + 1 ≤ (m + w - 1) / w :=
      (Nat.le_div_iff_mul_le hw1).2 (by rw [Nat.mul_comm]; exact hGe)
    unfold wordsFor at hWF_le
    split_ifs at hWF_le with hw0 <;> omega
  have hmLt : m < bankSz := by
    have h1 : w * T_H ≤ T_H * (w + 1) := by nlinarith
    omega
  omega

private theorem exec_postExit_halt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_B w bankSz maxTime tLim exitPC : ℕ}
    {p : RAMProgram (mprimRegs r_R r_B)} {c_exit : RAMCfg (mprimRegs r_R r_B)}
    {out_R : List Bool}
    (hBPos : 1 ≤ bankSz)
    (hB16 : 16 * bankSz = 2 ^ w)
    (hProg : ProgAt p exitPC [ .halt mRegROutR mRegRLen ])
    (hpc : c_exit.pc = exitPC)
    (hOB2 : c_exit.data.regs mRegROutR + wordsFor w (c_exit.data.regs mRegRLen) ≤ 5 * bankSz)
    (hUnp : unpackWords w c_exit.data.mem (c_exit.data.regs mRegROutR)
      (c_exit.data.regs mRegRLen) = out_R)
    (htEx : 32 * c_exit.time + 300 * wordsFor w (c_exit.data.regs mRegRLen) ≤ 32 * tLim)
    (htLim : tLim + 7 ≤ maxTime) :
    ∃ c_end : RAMCfg (mprimRegs r_R r_B),
      ramExec (spec := spec) w p maxTime c_exit = pure (some (out_R, c_end)) ∧
      c_end.time ≤ maxTime ∧
      c_end.data = c_exit.data ∧
      (∀ a ∈ c_end.touched, a ∈ c_exit.touched ∨ a < 2 ^ w) := by
  let ptr := c_exit.data.regs mRegROutR
  let nw := wordsFor w (c_exit.data.regs mRegRLen)
  have hp0 : p[c_exit.pc]? = some (.halt mRegROutR mRegRLen) := by
    rw [hpc]; exact hProg 0 (by simp)
  have htBound : c_exit.time + 1 + nw ≤ maxTime := by omega
  let c_end : RAMCfg (mprimRegs r_R r_B) :=
    { c_exit with
      time := c_exit.time + 1 + nw
      touched := c_exit.touched ∪ Finset.Ico ptr (ptr + nw) }
  have hEx : ramExec (spec := spec) w p maxTime c_exit = pure (some (out_R, c_end)) := by
    refine ramExec_det_halt (c' := c_end) (out := out_R) (instr := .halt mRegROutR mRegRLen)
      hp0 (by simp [ramInstrPreCost]; omega) ?_ htBound
    unfold ramStep
    rw [hp0]; dsimp only
    have hFit : Fits w (ptr + nw) := by unfold Fits; dsimp [ptr, nw]; omega
    simp only [ptr, nw, hFit, ↓reduceIte, hUnp]
    rfl
  refine ⟨c_end, hEx, htBound, rfl, fun a ha => ?_⟩
  dsimp [c_end] at ha
  rcases Finset.mem_union.1 ha with h1 | h2
  · exact Or.inl h1
  · rw [Finset.mem_Ico] at h2
    exact Or.inr (by dsimp [ptr, nw] at h2; omega)

/-! ### Pure scalar step-potential lemmas -/

private theorem pot1_adv_time {r_R r_B : ℕ} {useUnif : Bool} {R : TwoStageRAMTransducer}
    {stepMax qPreK : Fin 2 → ℕ} {qCD T_exec c_mp_rem W_rem n T_H : ℕ}
    {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs r_R r_B)}
    (hPot : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem n c_B c_L ≤
      32 * (T_H - 7)) :
    c_L.time + (T_exec - c_B.time) + 36 + 12 * W_rem ≤ T_H ∧
    c_L.time + (T_exec - c_B.time) + 18 + 12 * W_rem ≤ T_H - 7 ∧
    c_L.time + 22 * n + 80 ≤ T_H - 7 := by
  unfold shcrTimePot1 at hPot
  have hSub : T_H - 7 ≤ T_H := Nat.sub_le T_H 7
  have h0qf : 0 ≤ c_L.data.regs mRegQF * (64 * n + 720) := Nat.zero_le _
  refine ⟨?_, ?_, ?_⟩
  · have h32 : 32 * (c_L.time + (T_exec - c_B.time) + 36 + 12 * W_rem) ≤ 32 * (T_H - 7) := by
      linarith
    exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) hSub
  · have h32 : 32 * (c_L.time + (T_exec - c_B.time) + 18 + 12 * W_rem) ≤ 32 * (T_H - 7) := by
      linarith
    exact Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)
  · have h32 : 32 * (c_L.time + 22 * n + 80) ≤ 32 * (T_H - 7) := by linarith
    exact Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)

private theorem pot2_adv_time {r_R r_B : ℕ} {useUnif : Bool} {R : TwoStageRAMTransducer}
    {stepMax qPostK : Fin 2 → ℕ} {qFin T_exec c_mp_rem W_rem n T_H : ℕ}
    {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs r_R r_B)}
    (hPot : shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem n c_B c_L ≤
      32 * (T_H - 7)) :
    c_L.time + (T_exec - c_B.time) + 36 + 12 * W_rem ≤ T_H ∧
    c_L.time + (T_exec - c_B.time) + 18 + 12 * W_rem ≤ T_H - 7 ∧
    c_L.time + 22 * n + 9100 ≤ T_H - 7 := by
  unfold shcrTimePot2 at hPot
  have hSub : T_H - 7 ≤ T_H := Nat.sub_le T_H 7
  have h0qf : 0 ≤ c_L.data.regs mRegQF * (64 * n + 720) := Nat.zero_le _
  refine ⟨?_, ?_, ?_⟩
  · have h32 : 32 * (c_L.time + (T_exec - c_B.time) + 36 + 12 * W_rem) ≤ 32 * (T_H - 7) := by
      linarith
    exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) hSub
  · have h32 : 32 * (c_L.time + (T_exec - c_B.time) + 18 + 12 * W_rem) ≤ 32 * (T_H - 7) := by
      linarith
    exact Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)
  · have h32 : 32 * (c_L.time + 22 * n + 9100) ≤ 32 * (T_H - 7) := by linarith
    exact Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)

private theorem pot1_det {r_R r_B : ℕ} {useUnif : Bool} {R : TwoStageRAMTransducer}
    {stepMax qPreK : Fin 2 → ℕ} {qCD T_exec c_mp_rem W_rem n Bnd : ℕ}
    {c_B c_B' : RAMCfg r_B} {c_L c_L' : RAMCfg (mprimRegs r_R r_B)}
    (hPot : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem n c_B c_L ≤ Bnd)
    (htBLe : c_B'.time ≤ T_exec) (htBLt : c_B.time ≤ c_B'.time)
    (htL : c_L'.time ≤ c_L.time + (c_B'.time - c_B.time))
    (hQF : c_L'.data.regs mRegQF = c_L.data.regs mRegQF)
    (hR0 : c_L'.data.regs mRegRem0 = c_L.data.regs mRegRem0)
    (hR1 : c_L'.data.regs mRegRem1 = c_L.data.regs mRegRem1) :
    shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem n c_B' c_L' ≤ Bnd := by
  unfold shcrTimePot1 at hPot ⊢
  rw [hQF, hR0, hR1]
  have hSub : c_L'.time + (T_exec - c_B'.time) ≤ c_L.time + (T_exec - c_B.time) := by omega
  linarith

private theorem pot2_det {r_R r_B : ℕ} {useUnif : Bool} {R : TwoStageRAMTransducer}
    {stepMax qPostK : Fin 2 → ℕ} {qFin T_exec c_mp_rem W_rem n Bnd : ℕ}
    {c_B c_B' : RAMCfg r_B} {c_L c_L' : RAMCfg (mprimRegs r_R r_B)}
    (hPot : shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem n c_B c_L ≤ Bnd)
    (htBLe : c_B'.time ≤ T_exec) (htBLt : c_B.time ≤ c_B'.time)
    (htL : c_L'.time ≤ c_L.time + (c_B'.time - c_B.time))
    (hQF : c_L'.data.regs mRegQF = c_L.data.regs mRegQF)
    (hR0 : c_L'.data.regs mRegRem0 = c_L.data.regs mRegRem0)
    (hR1 : c_L'.data.regs mRegRem1 = c_L.data.regs mRegRem1) :
    shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem n c_B' c_L' ≤ Bnd := by
  unfold shcrTimePot2 at hPot ⊢
  rw [hQF, hR0, hR1]
  have hSub : c_L'.time + (T_exec - c_B'.time) ≤ c_L.time + (T_exec - c_B.time) := by omega
  linarith

private theorem pot1_mp {r_R r_B : ℕ} {useUnif : Bool} {R : TwoStageRAMTransducer}
    {stepMax qPreK : Fin 2 → ℕ} {qCD T_exec c_mp_rem W_rem W_step n Bnd : ℕ}
    {c_B c_B' : RAMCfg r_B} {c_L c_L' : RAMCfg (mprimRegs r_R r_B)}
    (hPot : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem n c_B c_L ≤ Bnd)
    (hMpPos : 1 ≤ c_mp_rem) (hWLe : W_step ≤ W_rem)
    (htBLe : c_B'.time ≤ T_exec) (htBLt : c_B.time ≤ c_B'.time)
    (htL : c_L'.time ≤ c_L.time + (c_B'.time - c_B.time) + 36 + 12 * W_step)
    (hQF : c_L'.data.regs mRegQF = c_L.data.regs mRegQF)
    (hR0 : c_L'.data.regs mRegRem0 = c_L.data.regs mRegRem0)
    (hR1 : c_L'.data.regs mRegRem1 = c_L.data.regs mRegRem1) :
    shcrTimePot1 useUnif R stepMax qPreK qCD T_exec (c_mp_rem - 1) (W_rem - W_step) n c_B' c_L' ≤
      Bnd := by
  unfold shcrTimePot1 at hPot ⊢
  rw [hQF, hR0, hR1]
  have hSub : c_L'.time + (T_exec - c_B'.time + 36 * (c_mp_rem - 1) + 12 * (W_rem - W_step)) ≤
      c_L.time + (T_exec - c_B.time + 36 * c_mp_rem + 12 * W_rem) := by
    have h1 : 36 * (c_mp_rem - 1) + 36 = 36 * c_mp_rem := by
      obtain ⟨m, rfl⟩ : ∃ m, c_mp_rem = m + 1 := ⟨c_mp_rem - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    have h2 : 12 * (W_rem - W_step) + 12 * W_step = 12 * W_rem := by
      have : (W_rem - W_step) + W_step = W_rem := Nat.sub_add_cancel hWLe
      linarith
    omega
  linarith

private theorem pot2_mp {r_R r_B : ℕ} {useUnif : Bool} {R : TwoStageRAMTransducer}
    {stepMax qPostK : Fin 2 → ℕ} {qFin T_exec c_mp_rem W_rem W_step n Bnd : ℕ}
    {c_B c_B' : RAMCfg r_B} {c_L c_L' : RAMCfg (mprimRegs r_R r_B)}
    (hPot : shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem n c_B c_L ≤ Bnd)
    (hMpPos : 1 ≤ c_mp_rem) (hWLe : W_step ≤ W_rem)
    (htBLe : c_B'.time ≤ T_exec) (htBLt : c_B.time ≤ c_B'.time)
    (htL : c_L'.time ≤ c_L.time + (c_B'.time - c_B.time) + 36 + 12 * W_step)
    (hQF : c_L'.data.regs mRegQF = c_L.data.regs mRegQF)
    (hR0 : c_L'.data.regs mRegRem0 = c_L.data.regs mRegRem0)
    (hR1 : c_L'.data.regs mRegRem1 = c_L.data.regs mRegRem1) :
    shcrTimePot2 useUnif R stepMax qPostK qFin T_exec (c_mp_rem - 1) (W_rem - W_step) n c_B' c_L' ≤
      Bnd := by
  unfold shcrTimePot2 at hPot ⊢
  rw [hQF, hR0, hR1]
  have hSub : c_L'.time + (T_exec - c_B'.time + 36 * (c_mp_rem - 1) + 12 * (W_rem - W_step)) ≤
      c_L.time + (T_exec - c_B.time + 36 * c_mp_rem + 12 * W_rem) := by
    have h1 : 36 * (c_mp_rem - 1) + 36 = 36 * c_mp_rem := by
      obtain ⟨m, rfl⟩ : ∃ m, c_mp_rem = m + 1 := ⟨c_mp_rem - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    have h2 : 12 * (W_rem - W_step) + 12 * W_step = 12 * W_rem := by
      have : (W_rem - W_step) + W_step = W_rem := Nat.sub_add_cancel hWLe
      linarith
    omega
  linarith

/-! ### `IsQueryBoundP` step preservation on `simulateQ (restrictAnsAt ansB) (ramExec ...)` -/

private theorem isQueryBoundP_mprim_rand {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {ℓ w n T_exec r_B c_mp_rem : ℕ}
    {p_B : RAMProgram r_B} {c_B : RAMCfg r_B} {s : Fin r_B}
    {nextB : Fin (c_B.data.regs s + 1) → RAMCfg r_B}
    (hSimB : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec c_B) =
      (OracleSpec.query
        (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (.inl (c_B.data.regs s)) :
        OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
          (Fin (c_B.data.regs s + 1))) >>= fun v =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec (nextB v)))
    (hQ : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec c_B))
      (fun q => q matches .inr (.inl _)) c_mp_rem)
    (v : Fin (c_B.data.regs s + 1)) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec (nextB v)))
      (fun q => q matches .inr (.inl _)) c_mp_rem := by
  rw [hSimB] at hQ
  change IsQueryBoundP (liftM (OracleSpec.query
    (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
    (.inl (c_B.data.regs s))) >>= _) _ c_mp_rem at hQ
  rw [OracleComp.isQueryBoundP_query_bind_iff] at hQ
  simpa using hQ.2 v

private theorem isQueryBoundP_mprim_mp {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {ℓ w n T_exec r_B c_mp_rem : ℕ}
    {p_B : RAMProgram r_B} {c_B : RAMCfg r_B} {mpq : (MPrimGA ℓ Pt).Domain}
    {nextB : { a : (MPrimGA ℓ Pt).Range mpq //
        ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } → RAMCfg r_B}
    (hSimB : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec c_B) =
      (OracleSpec.query
        (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (.inr (.inl mpq)) :
        OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
          { a : (MPrimGA ℓ Pt).Range mpq //
            ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (.inl mpq) a }) >>= fun a =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec
              (nextB ⟨a.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inl_iff
                (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq a.1).1 a.2⟩)))
    (hQ : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec c_B))
      (fun q => q matches .inr (.inl _)) c_mp_rem) :
    1 ≤ c_mp_rem ∧
    ∀ ansB : { a : (MPrimGA ℓ Pt).Range mpq //
        ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a },
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec (nextB ansB)))
        (fun q => q matches .inr (.inl _)) (c_mp_rem - 1) := by
  rw [hSimB] at hQ
  change IsQueryBoundP (liftM (OracleSpec.query
    (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
    (.inr (.inl mpq))) >>= _) _ c_mp_rem at hQ
  rw [OracleComp.isQueryBoundP_query_bind_iff] at hQ
  have hPos : 0 < c_mp_rem := hQ.1.resolve_left (by intro h; exact h rfl)
  refine ⟨hPos, fun ansB => ?_⟩
  let aSum : { a : (MPrimGA ℓ Pt).Range mpq //
      ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (.inl mpq) a } :=
    ⟨ansB.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inl_iff
      (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq ansB.1).2 ansB.2⟩
  simpa [aSum] using hQ.2 aSum

private theorem isQueryBoundP_mprim_ki {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {ℓ w n T_exec r_B c_mp_rem : ℕ}
    {p_B : RAMProgram r_B} {c_B : RAMCfg r_B} {kq : KeyIndQuery S}
    {nextB : { r : KeyIndResponse //
        ShortAnsAt (keyIndSpec S) (fun _ => n) kq r } → RAMCfg r_B}
    (hSimB : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec c_B) =
      (OracleSpec.query
        (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (.inr (.inr kq)) :
        OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
          { r : KeyIndResponse //
            ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (.inr kq) r }) >>= fun r =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec
              (nextB ⟨r.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
                (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq r.1).1 r.2⟩)))
    (hQ : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec c_B))
      (fun q => q matches .inr (.inl _)) c_mp_rem)
    (r : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => n) kq r }) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec (nextB r)))
      (fun q => q matches .inr (.inl _)) c_mp_rem := by
  rw [hSimB] at hQ
  change IsQueryBoundP (liftM (OracleSpec.query
    (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)))
    (.inr (.inr kq))) >>= _) _ c_mp_rem at hQ
  rw [OracleComp.isQueryBoundP_query_bind_iff] at hQ
  let rSum : { r : KeyIndResponse //
      ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (.inr kq) r } :=
    ⟨r.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
      (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq r.1).2 r.2⟩
  simpa [rSum] using hQ.2 rSum

private theorem ramPhaseHaltsStepAt_true_of_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    {c₀ : RAMCfg r}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hLoad : ramLoad w snap bs = some c₀)
    (hExec : ∀ o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p T c₀),
      ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T ∧ c_end.queries ≤ Q ∧
        (∀ a ∈ c_end.touched, a < S) ∧ post out ⟨c_end.data, c_end.touched⟩) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget (fun _ => True) post snap bs := by
  obtain ⟨c₀', hLoad', hRun⟩ := ramPhaseHaltsStepAt_of_ramExec hNE hLoad hExec
  exact ⟨c₀', hLoad', ramRunHaltsAt_weaken_memOK (fun _ _ => trivial) hRun⟩

private theorem ramLoad_some_of_le_wireMin {r : ℕ} {P : MPrimShcrParams}
    {R : TwoStageRAMTransducer} {r_B : ℕ} {p_B : RAMProgram r_B}
    (hLay : ShcrLayoutOK P R p_B) (snap : RAMSnapshot r) {bs : List Bool}
    (hbs : bs.length ≤ ramWireMin) :
    ∃ c₀ : RAMCfg r,
      ramLoad P.w snap bs = some c₀ ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      (∀ a ∈ c₀.touched, a ∈ snap.touched ∨ a < 2 ^ P.w) := by
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hMin : ramWireMin = 65536 := rfl
  have hLenLt : bs.length < 2 ^ P.w := by omega
  have hPkLt : (packBits P.w bs).length + 1 < 2 ^ P.w := by
    rw [packBits_length hw0]
    have := wordsFor_le_self P.w bs.length
    omega
  have hFit : Fits P.w bs.length ∧ Fits P.w ((packBits P.w bs).length + 1) := ⟨hLenLt, hPkLt⟩
  let c₀ : RAMCfg r :=
    { pc := 0
      data := ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits P.w bs)⟩
      time := 0
      queries := 0
      touched := snap.touched ∪ Finset.range ((packBits P.w bs).length + 1) }
  refine ⟨c₀, ?_, rfl, rfl, rfl, fun a ha => ?_⟩
  · unfold ramLoad; dsimp only; simp [hFit, c₀]
  · dsimp [c₀] at ha
    rcases Finset.mem_union.1 ha with h1 | h2
    · exact Or.inl h1
    · rw [Finset.mem_range] at h2; exact Or.inr (by omega)

private theorem ramLoad_zero_fields {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    {c₀ : RAMCfg r} (hLoad : ramLoad w snap bs = some c₀) :
    c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 := by
  unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
  cases hLoad; exact ⟨rfl, rfl, rfl⟩

private theorem keyIndQuery_unp_and_len {S : Setup} {r_R r_B w bankSz n : ℕ}
    {c_B : RAMCfg r_B} {c_q : RAMCfg (mprimRegs r_R r_B)} {ptr len : Fin r_B} {kq : KeyIndQuery S}
    (hw0 : 0 < w)
    (hRelQ : AdvPhaseInv .shifted w bankSz c_B c_q)
    (hAPtr : c_q.data.regs mRegAPtr = c_B.data.regs ptr)
    (hALen : c_q.data.regs mRegALen = c_B.data.regs len)
    (hUnp : unpackWords w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
      true :: BitCodec.encode kq)
    (hLenLe : c_B.data.regs len ≤ n + 1)
    (hPtrFit : c_B.data.regs ptr + wordsFor w (c_B.data.regs len) ≤ 4 * bankSz) :
    unpackWords w c_q.data.mem (c_q.data.regs mRegAPtr) (c_q.data.regs mRegALen) =
      true :: BitCodec.encode kq ∧
    c_q.data.regs mRegALen ≤ n + 1 ∧
    c_q.data.regs mRegAPtr + wordsFor w (c_q.data.regs mRegALen) ≤ 4 * bankSz ∧
    (BitCodec.encode kq).length ≤ n := by
  have hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs mRegAPtr) (c_q.data.regs mRegALen) =
      true :: BitCodec.encode kq := by
    rw [hAPtr, hALen]
    exact (unpackWords_congr w (c_B.data.regs ptr) (c_B.data.regs len)
      fun j hj => hRelQ.mem_low _ (by omega)).trans hUnp
  have hKqLen : (BitCodec.encode kq).length ≤ n := by
    have hL := congrArg List.length hUnp
    rw [unpackWords_length hw0, List.length_cons] at hL
    omega
  exact ⟨hUnpQ, by rw [hALen]; exact hLenLe, by rw [hAPtr, hALen]; exact hPtrFit, hKqLen⟩

private theorem packBits_kq_le {S : Setup} {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B : ℕ} {p_B : RAMProgram r_B} {kq : KeyIndQuery S}
    (hLay : ShcrLayoutOK P R p_B)
    (hLen : 1 + (BitCodec.encode kq).length ≤ P.n + 1) :
    (packBits P.w (true :: BitCodec.encode kq)).length ≤ 16386 := by
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hNMax : P.n ≤ 1048576 := hLay.bounds.2.2.2.2.2.2
  rw [packBits_length hw0]
  have hLe : (true :: BitCodec.encode kq).length ≤ 1048577 := by
    rw [List.length_cons]; omega
  refine le_trans (wordsFor_mono P.w hLe) ?_
  unfold wordsFor
  simp only [show P.w ≠ 0 by omega, ↓reduceIte]
  have hDiv : (1048577 + P.w - 1) / P.w ≤ 16385 :=
    Nat.div_le_of_le_mul (by have := hLay.w_ge; omega)
  omega

private theorem ramStage2PostLoopHaltsByKind_mono {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    {ws : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out}
    {R : TwoStageRAMTransducer} {wd : ℕ} {M : RAMMacros} {K : ℕ}
    {qPostK : Fin K → ℕ} {qFin n S : ℕ}
    {ansW₂ : W_chal₂.Domain → ℕ} {x₂ : In₂} :
    ∀ {f₁ f₂ : ℕ} {rm₁ rm₂ : Fin K → ℕ} {sn : RAMSnapshot R.r},
      f₁ ≤ f₂ → (∀ k, rm₁ k ≤ rm₂ k) →
      RAMStage2PostLoopHaltsByKind ws R wd M K qPostK qFin n S ansW₂ x₂ f₂ rm₂ sn →
      RAMStage2PostLoopHaltsByKind ws R wd M K qPostK qFin n S ansW₂ x₂ f₁ rm₁ sn
  | 0, f₂, _, _, _, _, _, hL => by
      intro bOut hb
      cases f₂ with
      | zero => exact hL bOut hb
      | succ _ => exact hL.1 bOut hb
  | f₁ + 1, f₂, rm₁, rm₂, sn, hf, hrm, hL => by
      obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
      refine ⟨hL.1, fun t k hk hpos hlen o' ho' => ?_⟩
      have hpos₂ : 0 < rm₂ k := lt_of_lt_of_le hpos (hrm k)
      obtain ⟨out, c, rfl, ht, hq, hcard, htc, hcan, hNext⟩ := hL.2 t k hk hpos₂ hlen o' ho'
      refine ⟨out, c, rfl, ht, hq, hcard, htc, hcan,
        ramStage2PostLoopHaltsByKind_mono (by omega) (fun k' => ?_) hNext⟩
      by_cases hkk : k' = k
      · subst hkk; simp only [Function.update_self]; have := hrm k'; omega
      · simp only [Function.update_of_ne hkk]; exact hrm k'

private theorem ramStage1LoopHaltsByKind_mono {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    {ws : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out}
    {R : TwoStageRAMTransducer} {wd : ℕ} {M : RAMMacros} {K qFuel₂ qCD qRes qFin : ℕ}
    {qPreK qPostK : Fin K → ℕ} {n nIO S : ℕ}
    {ansW₁ : W_chal₁.Domain → ℕ} {ansW₂ : W_chal₂.Domain → ℕ} {chOK : Ch → Prop} :
    ∀ {f₁ f₂ : ℕ} {rm₁ rm₂ : Fin K → ℕ} {sn : RAMSnapshot R.r},
      f₁ ≤ f₂ → (∀ k, rm₁ k ≤ rm₂ k) →
      RAMStage1LoopHaltsByKind ws R wd M K qFuel₂ qCD qRes qFin qPreK qPostK n nIO S ansW₁ ansW₂ chOK f₂ rm₂ sn →
      RAMStage1LoopHaltsByKind ws R wd M K qFuel₂ qCD qRes qFin qPreK qPostK n nIO S ansW₁ ansW₂ chOK f₁ rm₁ sn
  | 0, f₂, _, _, _, _, _, hL => by
      intro bOut hb
      cases f₂ with
      | zero => exact hL bOut hb
      | succ _ => exact hL.1 bOut hb
  | f₁ + 1, f₂, rm₁, rm₂, sn, hf, hrm, hL => by
      obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
      have hUpdLe : ∀ k k', Function.update rm₁ k (rm₁ k - 1) k' ≤
          Function.update rm₂ k (rm₂ k - 1) k' := by
        intro k k'
        by_cases hkk : k' = k
        · subst hkk; simp only [Function.update_self]; have := hrm k'; omega
        · simp only [Function.update_of_ne hkk]; exact hrm k'
      refine ⟨hL.1, fun t k hk hpos hlen o' ho' => ?_⟩
      have hpos₂ : 0 < rm₂ k := lt_of_lt_of_le hpos (hrm k)
      obtain ⟨out, c, rfl, ht, hq, hcard, htc, hPost⟩ := hL.2 t k hk hpos₂ hlen o' ho'
      refine ⟨out, c, rfl, ht, hq, hcard, htc, ?_⟩
      rcases out with _ | ⟨hd, tl⟩
      · exact hPost
      · cases hd
        · exact ⟨hPost.1, ramStage1LoopHaltsByKind_mono (by omega) (hUpdLe k) hPost.2⟩
        · refine ⟨hPost.1, fun x₂ hx₂ o₂ ho₂ => ?_⟩
          obtain ⟨out₂, c₂, rfl, ht₂, hq₂, hc₂, htc₂, hcan₂, hPL⟩ := hPost.2 x₂ hx₂ o₂ ho₂
          exact ⟨out₂, c₂, rfl, ht₂, hq₂, hc₂, htc₂, hcan₂,
            ramStage2PostLoopHaltsByKind_mono le_rfl (hUpdLe k) hPL⟩

/-- Snapshot invariant emitted by Stage 1 (`mprimShcrProg1`) and consumed by Stage 2
(`mprimShcrProg2`) on every `supportAnsAt` path. -/
private def Stage1PreExitInv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (S : Setup) (b : QueryBudget) (ℓ : ℕ)
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ} (p_B : RAMProgram r_B)
    (T_exec c_exec W_exec Sp_B S_R qRes qFin : ℕ) (qPostK : Fin 2 → ℕ)
    (σ : RAMSnapshot (mprimRegs R.r r_B)) : Prop :=
  σ.data.regs mRegPaused = 3 ∨
  (∃ (bOut : Bool) (snapR : RAMSnapshot R.r),
    σ.data.regs mRegPaused = (if bOut then 1 else 0) ∧
    RAMDataFits P.w snapR.data ∧
    (∀ i : Fin R.r, σ.data.regs (mEmbR i) = snapR.data.regs i) ∧
    (∀ j < P.bankSz, σ.data.mem (4 * P.bankSz + j) = snapR.data.mem j) ∧
    RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none qFin
      (keyIndNIO P.n) S_R pqPrimAnsBudget bOut snapR) ∨
  (∃ (fuel_B c_mp_rem W_rem : ℕ) (c_B : RAMCfg r_B)
     (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S)
     (nextB : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } →
       RAMCfg r_B)
     (rem : Fin 2 → ℕ) (snapR : RAMSnapshot R.r)
     (hkSite : kSite < (advQuerySitesAux 0 p_B).length),
    σ.data.regs mRegPaused = 2 ∧
    c_mp_rem ≤ c_exec ∧
    W_rem ≤ W_exec ∧
    rem 0 ≤ keyIndKindCounts b 0 ∧
    rem 1 ≤ keyIndKindCounts b 1 ∧
    σ.data.regs mRegRem0 = rem 0 ∧
    σ.data.regs mRegRem1 = rem 1 ∧
    σ.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length ∧
    1 + (BitCodec.encode kq).length ≤ P.n + 1 ∧
    (∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
      σ.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj) ∧
    σ.data.regs mRegAOut = c_B.data.regs outR ∧
    σ.data.regs mRegARet = kSite ∧
    (advQuerySitesAux 0 p_B)[kSite]'hkSite = (c_B.pc, ptr, len, outR, outLen) ∧
    (∀ j : Fin r_B, σ.data.regs (mEmbB j) = c_B.data.regs j) ∧
    (∀ a < P.saveLowWords, σ.data.mem (P.saveLowBase + a) = c_B.data.mem a) ∧
    (∀ a, P.saveLowWords ≤ a ∧ a < 4 * P.bankSz → σ.data.mem a = c_B.data.mem a) ∧
    RAMDataFits P.w snapR.data ∧
    (∀ i : Fin R.r, σ.data.regs (mEmbR i) = snapR.data.regs i) ∧
    (∀ j < P.bankSz, σ.data.mem (4 * P.bankSz + j) = snapR.data.mem j) ∧
    RAMStage2PausedHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
      rem qRes qPostK qFin P.n (keyIndNIO P.n) S_R pqPrimAnsBudget kq snapR ∧
    (∀ r : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r },
      let bits := (true :: BitCodec.encode kq) ++ BitCodec.encode r.1
      let ws := packBits P.w bits
      c_B.data.regs outR + ws.length ≤ 4 * P.bankSz ∧
      nextB r =
        { pc := c_B.pc + 1
          data := ⟨Function.update c_B.data.regs outLen bits.length,
            writeWords c_B.data.mem (c_B.data.regs outR) ws⟩
          time := c_B.time + 1 + wordsFor P.w (c_B.data.regs len) + ws.length
          queries := c_B.queries + 1
          touched := c_B.touched ∪
            Finset.Ico (c_B.data.regs ptr)
              (c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len)) ∪
            Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + ws.length) } ∧
      (nextB r).time ≤ T_exec ∧
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec (b.q_total + c_exec) Sp_B
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
        (fun touched => ∀ a ∈ touched, a < 4 * P.bankSz)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        fuel_B (nextB r) ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
        (fun rawLen bs => match bs with
          | false :: _ => True
          | _ => rawLen ≤ P.n + 1 ∧ ∃ kq' : KeyIndQuery S, bs = true :: BitCodec.encode kq')
        p_B T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B (nextB r) ∧
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B W_rem (nextB r) ∧
      RAMDataFits P.w (nextB r).data ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec (nextB r)))
        (fun q => q matches .inr (.inl _)) c_mp_rem))

private theorem shcr_abort_halts_close {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {ℓ : ℕ} {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B T_H abPC : ℕ}
    {p_B : RAMProgram r_B} {p : RAMProgram (mprimRegs R.r r_B)} {c_ab : RAMCfg (mprimRegs R.r r_B)}
    {o : Option (List Bool × RAMCfg (mprimRegs R.r r_B))}
    (hLay : ShcrLayoutOK P R p_B) (hAb : ProgAt p abPC (shcrAbortCode P.abortSlot))
    (hpcAb : c_ab.pc = abPC) (htAb : c_ab.time + 7 ≤ T_H)
    (hTcAb : ∀ a ∈ c_ab.touched, a < 2 ^ P.w)
    (ho : o ∈ supportAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
      (ramExec (spec := MPrimGA ℓ Pt) P.w p T_H c_ab)) :
    ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 2 ^ P.w) ∧
      (∃ y rem, BitCodec.decode (α := Bytes) out = some (y, rem)) ∧
      c_end.data.regs mRegPaused = 3 := by
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, _, _, hAbS, _, _⟩ := shcrParams_addrs P
  obtain ⟨c_end, hExEnd, htEnd, _, hTcEnd, hPaused3, hDecAb⟩ :=
    exec_shcrAbortCode (spec := MPrimGA ℓ Pt) (w := P.w) (maxTime := T_H) (by have := hLay.w_ge; omega)
      (by rw [hAbS]; omega) hAb c_ab hpcAb htAb
  rw [hExEnd] at ho
  simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho
  refine ⟨[false], c_end, ho, by omega, fun a ha => ?_, ⟨[], [], hDecAb⟩, hPaused3⟩
  rcases hTcEnd a ha with ha1 | rfl; exact hTcAb a ha1; rw [hAbS]; omega

private theorem stage2_finish_halts {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {ℓ : ℕ}
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer} {r_B T_H S_R qFin : ℕ}
    {p_B : RAMProgram r_B}
    {bOut : Bool} {x₂ : Bytes × Bytes} {snapR : RAMSnapshot R.r}
    {c_R0 : RAMCfg R.r} {c_fin : RAMCfg (mprimRegs R.r r_B)}
    {o : Option (List Bool × RAMCfg (mprimRegs R.r r_B))}
    (hLay : ShcrLayoutOK P R p_B)
    (h7TH : 7 ≤ T_H)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLoadR : ramLoad P.w snapR (bOut :: BitCodec.encode x₂) = some c_R0)
    (hFitsR : RAMDataFits P.w c_R0.data)
    (hRelR : RPhaseInv P.w P.bankSz c_R0 c_fin)
    (hpc : c_fin.pc = finPhase2PC (r_B := r_B) R)
    (hTc : ∀ a ∈ c_fin.touched, a < 2 ^ P.w)
    (hTime : 32 * c_fin.time + 314 * R.tFin + 2512 * qFin + 640 ≤ 32 * (T_H - 7))
    (hPhaseFin : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.finishP R.tFin qFin S_R
      pqPrimAnsBudget
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < S_R) ∧
        (∃ out tail, (shcrWire (keyIndGame S)).cOut.decode outBits = some (out, tail)))
      snapR ((shcrWire (keyIndGame S)).cAOut.encode bOut ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂))
    (ho : o ∈ supportAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
      (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) T_H c_fin)) :
    ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 2 ^ P.w) ∧
      (∃ y rem, BitCodec.decode (α := Bytes) out = some (y, rem)) := by
  obtain ⟨hB60, hB16, hB11, _, _, _, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, sFin, sPostFin, sSub2, sAb2, _, _⟩ :=
    mprimShcrProg2_segments P R p_B
  obtain ⟨_, _, slFin⟩ := rLeaves2_slices (r_B := r_B) R
  have hEncEq : (shcrWire (keyIndGame S)).cAOut.encode bOut ++
      (shcrWire (keyIndGame S)).cIn₂.encode x₂ = bOut :: BitCodec.encode x₂ := by
    cases bOut <;> rfl
  rw [hEncEq] at hPhaseFin
  have hRunFin := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR
    (fun _ _ hp => hp.1) hPhaseFin
  obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
  rcases rPhase_halts_sim_mp1 (rModeSpec_primOnly ℓ Pt) hw8 hBanks7 hSR_fit
      (Nat.sub_le T_H 7) hLay.leaves2_le slFin sFin sSub2 hRunFin hFitsR hRelR
      (by rw [hpc, hpcR0, Nat.add_zero])
      (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTime) o ho with
    ⟨out_R, _, c_exit, hoEx, hpcEx, _, _, htREnd, hqREnd, ⟨_, y, rem, hDecOut⟩, _, _, hOutEq,
      _, hOB2, htEx2, _, hTcEx, _, _, _⟩ |
    ⟨c_ab, hoAb, hpcAb, htAb, _, hTcAb, _, _⟩
  · obtain ⟨c_end, hExHalt, htEnd, _, hTcEnd⟩ :=
      exec_postExit_halt (spec := MPrimGA ℓ Pt) (maxTime := T_H) (by omega) hB16 sPostFin hpcEx hOB2 hOutEq
        (tLim := T_H - 7) (by rw [htR0, hqR0] at htEx2; omega) (by omega)
    rw [hExHalt] at hoEx
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hoEx
    refine ⟨out_R, c_end, hoEx, htEnd, fun a ha => ?_, y, rem, hDecOut⟩
    rcases hTcEnd a ha with ha1 | ha2
    · rcases Finset.mem_union.1 (hTcEx ha1) with hL | hIco
      · exact hTc a hL
      · rw [Finset.mem_Ico] at hIco; omega
    · exact ha2
  · obtain ⟨out, c_end, ho', ht', hTc', hDec', _⟩ :=
      shcr_abort_halts_close hLay sAb2 hpcAb (by omega)
        (fun a ha => by rcases Finset.mem_union.1 (hTcAb ha) with hL | hIco; exact hTc a hL; rw [Finset.mem_Ico] at hIco; omega)
        hoAb
    exact ⟨out, c_end, ho', ht', hTc', hDec'⟩

private theorem update_dec_fin2_zero (rem : Fin 2 → ℕ) (k : Fin 2) :
    Function.update rem k (rem k - 1) 0 = if k = 1 then rem 0 else rem 0 - 1 := by
  rcases fin2_eq_zero_or_one k with rfl | rfl <;>
    simp [Function.update, show (0 : Fin 2) ≠ 1 by decide]

private theorem update_dec_fin2_one (rem : Fin 2 → ℕ) (k : Fin 2) :
    Function.update rem k (rem k - 1) 1 = if k = 1 then rem 1 - 1 else rem 1 := by
  rcases fin2_eq_zero_or_one k with rfl | rfl <;>
    simp [Function.update, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]

private abbrev ShcrAdvHalts (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (S : Setup) (b : QueryBudget) (ℓ : ℕ) (P : MPrimShcrParams) {r_B : ℕ}
    (p_B : RAMProgram r_B) (T_exec c_exec Sp_B fuel_B : ℕ) (c_B : RAMCfg r_B) : Prop :=
  ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec (b.q_total + c_exec) Sp_B
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
    (fun touched => ∀ a ∈ touched, a < 4 * P.bankSz)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_B c_B

private abbrev ShcrAdvCanon (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : MPrimShcrParams) {r_B : ℕ}
    (p_B : RAMProgram r_B) (T_exec fuel_B : ℕ) (c_B : RAMCfg r_B) : Prop :=
  ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
    (fun rawLen bs => match bs with
      | false :: _ => True
      | _ => rawLen ≤ P.n + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
    p_B T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B c_B

private abbrev ShcrAdvQSimB (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : MPrimShcrParams) {r_B : ℕ}
    (p_B : RAMProgram r_B) (T_exec : ℕ) (c_B : RAMCfg r_B) (kq : KeyIndQuery S)
    (nextB : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } → RAMCfg r_B) : Prop :=
  simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
      (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B) =
    (OracleSpec.query
      (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
      (.inr (.inr kq)) :
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
        { r : KeyIndResponse //
          ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) (.inr kq) r }) >>= fun r =>
        simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
            (nextB ⟨r.1, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq r.1).1 r.2⟩))

private abbrev ShcrAdvPostResp (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (S : Setup) (b : QueryBudget) (ℓ : ℕ) (P : MPrimShcrParams) {r_B : ℕ}
    (p_B : RAMProgram r_B) (T_exec c_exec Sp_B fuel_B W_rem : ℕ) (c_B : RAMCfg r_B)
    (ptr len outR outLen : Fin r_B) (kq : KeyIndQuery S)
    (nextB : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } → RAMCfg r_B) : Prop :=
  ∀ r : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r },
    let bits := (true :: BitCodec.encode kq) ++ BitCodec.encode r.1
    let ws := packBits P.w bits
    c_B.data.regs outR + ws.length ≤ 4 * P.bankSz ∧
    nextB r =
      { pc := c_B.pc + 1
        data := ⟨Function.update c_B.data.regs outLen bits.length,
          writeWords c_B.data.mem (c_B.data.regs outR) ws⟩
        time := c_B.time + 1 + wordsFor P.w (c_B.data.regs len) + ws.length
        queries := c_B.queries + 1
        touched := c_B.touched ∪
          Finset.Ico (c_B.data.regs ptr) (c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len)) ∪
          Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + ws.length) } ∧
    c_B.time < (nextB r).time ∧ (nextB r).time ≤ T_exec ∧
    ShcrAdvHalts Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B (nextB r) ∧
    ShcrAdvCanon Pt S ℓ P p_B T_exec fuel_B (nextB r) ∧
    ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B W_rem (nextB r) ∧
    RAMDataFits P.w (nextB r).data

private theorem advPr_mRegQF {r_R r_B : ℕ} : AdvPreservedReg (r_R := r_R) (r_B := r_B) .shifted mRegQF :=
  Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩)
private theorem advPr_mRegRem0 {r_R r_B : ℕ} : AdvPreservedReg (r_R := r_R) (r_B := r_B) .shifted mRegRem0 :=
  Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩)
private theorem advPr_mRegRem1 {r_R r_B : ℕ} : AdvPreservedReg (r_R := r_R) (r_B := r_B) .shifted mRegRem1 :=
  Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩)
private theorem advPr_mRegIn2Len {r_R r_B : ℕ} : AdvPreservedReg (r_R := r_R) (r_B := r_B) .shifted mRegIn2Len :=
  Or.inr (Or.inl ⟨by simp [mRegIn2Len, mSys], by simp [mRegIn2Len, mSys]⟩)
private theorem advPr_mCap0 {r_R r_B : ℕ} : AdvPreservedReg (r_R := r_R) (r_B := r_B) .shifted (mCapReg 0) :=
  Or.inr (Or.inr (Or.inr ⟨0, by decide, rfl⟩))
private theorem advPr_mEmbR {r_R r_B : ℕ} (i : Fin r_R) : AdvPreservedReg (r_B := r_B) .shifted (mEmbR i) :=
  Or.inr (Or.inr (Or.inl ⟨by simp [mEmbR], by simp [mEmbR]⟩))

private theorem shcr_fin2_rem_pos {rem : Fin 2 → ℕ} {r0 r1 : ℕ} {k : Fin 2}
    (h0 : r0 = rem 0) (h1 : r1 = rem 1) (hPos : 1 ≤ if k = 1 then r1 else r0) : 0 < rem k := by
  rcases fin2_eq_zero_or_one k with rfl | rfl
  · simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, h0] at hPos; omega
  · simp only [↓reduceIte, h1] at hPos; omega

private theorem shcr_fin2_rem_zero_absurd {rem : Fin 2 → ℕ} {r0 r1 : ℕ} {k : Fin 2}
    (h0 : r0 = rem 0) (h1 : r1 = rem 1) (hPos : 0 < rem k) (hZ : (if k = 1 then r1 else r0) = 0) : False := by
  rcases fin2_eq_zero_or_one k with rfl | rfl
  · simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, h0] at hZ; omega
  · simp only [↓reduceIte, h1] at hZ; omega

private theorem stage2_advLoop_halts {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec Sp_B S_R qFin : ℕ}
    {useUnif : Bool} {stepMax qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B} {x₂ : Bytes × Bytes}
    (hLay : ShcrLayoutOK P R p_B)
    (hNE_MP : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hP_n : P.n ≥ 2)
    (h7TH : 7 ≤ T_H)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLen2 : R.tPostK.length = 2)
    (hStepS : useUnif = false →
      ∀ k : Fin 2, stepMax k = max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n)
    (hx₂ : (BitCodec.encode x₂).length ≤ ramWireMin) :
    ∀ (fuel_B : ℕ) {c_mp_rem W_rem fuel_R : ℕ} {rem : Fin 2 → ℕ}
      {snapR : RAMSnapshot R.r} {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs R.r r_B)}
      {o : Option (List Bool × RAMCfg (mprimRegs R.r r_B))},
      ShcrAdvHalts Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B c_B →
      ShcrAdvCanon Pt S ℓ P p_B T_exec fuel_B c_B →
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B W_rem c_B →
      RAMDataFits P.w c_B.data →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B))
        (fun q => q matches .inr (.inl _)) c_mp_rem →
      ShcrSysInv P c_L.data →
      AdvPhaseInv .shifted P.w P.bankSz c_B c_L →
      c_L.pc = advBase2PC (r_B := r_B) R + c_B.pc →
      (∀ a ∈ c_L.touched, a < 2 ^ P.w) →
      c_L.data.regs mRegQF = fuel_R ∧ fuel_R < 2 ^ P.w →
      c_L.data.regs mRegRem0 = rem 0 ∧ rem 0 < 2 ^ P.w →
      c_L.data.regs mRegRem1 = rem 1 ∧ rem 1 < 2 ^ P.w →
      c_L.data.regs mRegIn2Len = (BitCodec.encode x₂).length →
      (∀ j (hj : j < (packBits P.w (BitCodec.encode x₂)).length),
        c_L.data.mem (P.saveIn2Base + j) = (packBits P.w (BitCodec.encode x₂))[j]'hj) →
      RAMDataFits P.w snapR.data →
      (∀ i : Fin R.r, c_L.data.regs (mEmbR i) = snapR.data.regs i) →
      (∀ j < P.bankSz, c_L.data.mem (4 * P.bankSz + j) = snapR.data.mem j) →
      RAMStage2PostLoopHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2
        qPostK qFin P.n S_R pqPrimAnsBudget x₂ fuel_R rem snapR →
      shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem P.n c_B c_L ≤
        32 * (T_H - 7) →
      o ∈ supportAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
        (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) T_H c_L) →
      ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_H ∧
        (∀ a ∈ c_end.touched, a < 2 ^ P.w) ∧
        (∃ y rem, BitCodec.decode (α := Bytes) out = some (y, rem)) := by
  intro fuel_B
  induction fuel_B with
  | zero =>
      intro _ _ _ _ _ _ _ _ hHaltsB
      exact False.elim hHaltsB
  | succ fuel_B ih =>
      intro c_mp_rem W_rem fuel_R rem snapR c_B c_L o
        hHaltsB hCanonB hWordsB hFitsB hQ_mp hSys hRelB hpcL hTcL
        ⟨hQF, hQFFit⟩ ⟨hR0, hR0Fit⟩ ⟨hR1, hR1Fit⟩ hIn2Len hIn2Mem
        hFitsSnap hRegsR hMemR hLoop2 hPot ho
      obtain ⟨hB60, hB16, hB11, _, _, hN16, _⟩ := hLay.bounds
      obtain ⟨_, _, _, _, _, hSI2, hAbS, _, _⟩ := shcrParams_addrs P
      obtain ⟨_, _, _, _, sQH2, sPost2, sDelPost2, sHH2, sFP2, _, _, sSub2, sAb2, sAdv2, _⟩ :=
        mprimShcrProg2_segments P R p_B
      obtain ⟨_, slPost2, _⟩ := rLeaves2_slices (r_B := r_B) R
      obtain ⟨hTimeAdv, hTimeAb, hTime9100⟩ := pot2_adv_time hPot
      have hw0 : 0 < P.w := by have := hLay.w_ge; omega
      have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
      have hMin : ramWireMin = 65536 := rfl
      have hPkIn2Le : (packBits P.w (BitCodec.encode x₂)).length ≤ 65536 := by
        rw [packBits_length hw0]; exact le_trans (wordsFor_le_self P.w _) (by omega)
      rcases advStep_classify (advModeWire_shifted ℓ Pt) hLay.w_ge hB16
          (by omega) hP_n hLay.p_B_fit hNE_MP sAdv2 hHaltsB hCanonB hWordsB hFitsB hRelB hpcL
          (by simpa using hTimeAdv) with
        ⟨c_B', c_L', hHB', hCB', hWB', hFB', hExB, hExL, hRel', hpc', ⟨htBLt, htBLe⟩, htL,
          _, hTc', hMOut, hPr, _⟩ |
        ⟨s, nextB, nextL, hSimB, hSimL, hBr⟩ |
        ⟨_, _, c_ab, _, _, hExAb, hpcAb, htAb, _, hTcAb, _, _⟩ |
        ⟨mpq, nextB, nextL, _, hSimB, hSimL, hBr⟩ |
        ⟨ptr, len, outR, outLen, kSite, kq, nextB, c_q, hkSite, hSiteEq, _, hSimB, hExQ, hpcQ,
          htQ, _, hRelQ, hAPtr, hALen, hAOut, hARet, hUnp, hLenLe, hPtrFit, hTcQ, hMemQ,
          hPrQ, _, hPostResp⟩ |
        ⟨bOut, remOut, _, c_h, _, hExH, hpcH, ⟨htH, _, _⟩, _, hRelH, hPtrLt, hUnpH, hTcH, hMemH,
          hPrH, _⟩
      · rw [hExL] at ho
        have hQ' : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B'))
            (fun q => q matches .inr (.inl _)) c_mp_rem := by rwa [← hExB]
        exact ih hHB' hCB' hWB' hFB' hQ'
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          (fun a ha => by rcases hTc' a ha with h1 | h2; exact hTcL a h1; omega)
          ⟨(hPr _ advPr_mRegQF).trans hQF, hQFFit⟩
          ⟨(hPr _ advPr_mRegRem0).trans hR0, hR0Fit⟩
          ⟨(hPr _ advPr_mRegRem1).trans hR1, hR1Fit⟩
          ((hPr _ advPr_mRegIn2Len).trans hIn2Len)
          (fun j hj => (hMOut _ (by rw [hSI2]; omega)).trans (hIn2Mem j hj))
          hFitsSnap
          (fun i => (hPr _ (advPr_mEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _ (by omega)).trans (hMemR j hj))
          hLoop2
          (pot2_det hPot htBLe (Nat.le_of_lt htBLt) (le_of_eq htL)
            (hPr _ advPr_mRegQF) (hPr _ advPr_mRegRem0) (hPr _ advPr_mRegRem1))
          ho
      · simp only [supportAnsAt, hSimL, support_bind, Set.mem_iUnion] at ho
        obtain ⟨v, _, hoV⟩ := ho
        obtain ⟨hHB', hCB', hWB', hFB', hRel', hpc', ⟨htBLt, htBLe⟩, htL, _,
          hTc', hMOut, hPr, _⟩ := hBr v
        exact ih hHB' hCB' hWB' hFB' (isQueryBoundP_mprim_rand hSimB hQ_mp v)
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          (by rw [hTc']; exact hTcL)
          ⟨(hPr _ advPr_mRegQF).trans hQF, hQFFit⟩
          ⟨(hPr _ advPr_mRegRem0).trans hR0, hR0Fit⟩
          ⟨(hPr _ advPr_mRegRem1).trans hR1, hR1Fit⟩
          ((hPr _ advPr_mRegIn2Len).trans hIn2Len)
          (fun j hj => (hMOut _).trans (hIn2Mem j hj))
          hFitsSnap
          (fun i => (hPr _ (advPr_mEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _).trans (hMemR j hj))
          hLoop2
          (pot2_det hPot htBLe (Nat.le_of_lt htBLt) (le_of_eq htL)
            (hPr _ advPr_mRegQF) (hPr _ advPr_mRegRem0) (hPr _ advPr_mRegRem1))
          hoV
      · rw [hExAb] at ho
        obtain ⟨out, c_end, h1, h2, h3, h4, _⟩ := shcr_abort_halts_close hLay sAb2 hpcAb (by omega)
          (fun a ha => by rcases hTcAb a ha with h1 | h2; exact hTcL a h1; exact h2) ho
        exact ⟨out, c_end, h1, h2, h3, h4⟩
      · simp only [supportAnsAt, hSimL, support_bind, Set.mem_iUnion] at ho
        obtain ⟨ans, _, hoA⟩ := ho
        obtain ⟨hMpPos, hQNext⟩ := isQueryBoundP_mprim_mp hSimB hQ_mp
        obtain ⟨hWLe, hHB', hCB', hWB', hFB', hRel', hpc', ⟨htBLt, htBLe⟩, htL, _,
          hTc', hMOut, hPr, _⟩ := hBr ans
        exact ih hHB' hCB' hWB' hFB' (hQNext ⟨ans.1, ans.2⟩)
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          (fun a ha => by rcases hTc' a ha with h1 | h2; exact hTcL a h1; exact h2)
          ⟨(hPr _ advPr_mRegQF).trans hQF, hQFFit⟩
          ⟨(hPr _ advPr_mRegRem0).trans hR0, hR0Fit⟩
          ⟨(hPr _ advPr_mRegRem1).trans hR1, hR1Fit⟩
          ((hPr _ advPr_mRegIn2Len).trans hIn2Len)
          (fun j hj => (hMOut _ ⟨by rw [hSI2]; omega, by rw [hSI2]; omega⟩).trans (hIn2Mem j hj))
          hFitsSnap
          (fun i => (hPr _ (advPr_mEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _ ⟨by omega, by omega⟩).trans (hMemR j hj))
          hLoop2
          (pot2_mp hPot hMpPos hWLe htBLe (Nat.le_of_lt htBLt) (by simpa using htL)
            (hPr _ advPr_mRegQF) (hPr _ advPr_mRegRem0) (hPr _ advPr_mRegRem1))
          hoA
      · rw [hExQ] at ho
        have hSysQ : ShcrSysInv P c_q.data := shcrSysInv_of_advStep hSys hRelQ hPrQ
        obtain ⟨hUnpQ, hALenQ, hAPtrFitQ, hKqLen⟩ :=
          keyIndQuery_unp_and_len hw0 hRelQ hAPtr hALen hUnp hLenLe hPtrFit
        have hQFQ : c_q.data.regs mRegQF = fuel_R := (hPrQ _ advPr_mRegQF).trans hQF
        have hR0Q : c_q.data.regs mRegRem0 = rem 0 := (hPrQ _ advPr_mRegRem0).trans hR0
        have hR1Q : c_q.data.regs mRegRem1 = rem 1 := (hPrQ _ advPr_mRegRem1).trans hR1
        have hTcQ2 : ∀ a ∈ c_q.touched, a < 2 ^ P.w := fun a ha => by
          rcases hTcQ a ha with h1 | h2; exact hTcL a h1; omega
        rcases exec_segQHandler2 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sQH2 hpcQ hSysQ hFitsSnap
            (fun i => (hPrQ _ (advPr_mEmbR i)).trans (hRegsR i))
            (fun j hj => (hMemQ _).trans (hMemR j hj))
            hUnpQ hALenQ hAPtrFitQ (by rw [hQFQ]; exact hQFFit)
            ⟨by rw [hR0Q]; exact hR0Fit, by rw [hR1Q]; exact hR1Fit⟩
            (by omega) with
          ⟨_, c_fp, hExFP, hpcFP, htFP, _, hTcFP, hSysFP, hMemFP, hPausedFP, hRegsFP⟩ |
          ⟨_, _, c_ab, hExAb, hpcAb, htAb, _, hTcAb⟩ |
          ⟨hQFPos, hRemPos, c_R0, c_post, hLoadR0, hFitsR0, hExPost, hpcPost, htPost, _,
            hTcPost, hSysPost, hRelPost, hQFPost, hQSavePost, hSQMemPost, hR0Post, hR1Post,
            hMemPost, hRegsPost⟩
        · rw [hExFP] at ho
          obtain ⟨c_R0, c_fin, hLoadFin, hFitsFin, hExFin, hpcFin, htFin, _, hTcFin,
            _, hRelFin, _, _⟩ :=
            exec_segFinPrep2 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sFP2 hpcFP hSysFP hFitsSnap
              (fun i => (hRegsFP _ (by simp [mEmbR, mRegPaused, mSys]; omega)).trans
                ((hPrQ _ (advPr_mEmbR i)).trans (hRegsR i)))
              (fun j hj => by rw [hMemFP, hMemQ]; exact hMemR j hj)
              hx₂
              ((hRegsFP _ (by simp [mRegIn2Len, mRegPaused, mSys])).trans ((hPrQ _ advPr_mRegIn2Len).trans hIn2Len))
              (fun j hj => by rw [hMemFP, hMemQ]; exact hIn2Mem j hj)
              (by omega)
          rw [hExFin] at ho
          have hDecFalse : decide (c_fp.data.regs mRegPaused ≠ 0) = false := by
            rw [hPausedFP]; decide
          rw [hDecFalse] at hLoadFin
          have hFinCert : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.finishP R.tFin qFin S_R
              pqPrimAnsBudget
              (fun outBits snap' =>
                (∀ a ∈ snap'.touched, a < S_R) ∧
                (∃ out tail, (shcrWire (keyIndGame S)).cOut.decode outBits = some (out, tail)))
              snapR
              ((shcrWire (keyIndGame S)).cAOut.encode false ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
            cases fuel_R with
            | zero => exact hLoop2 false (by change 1 ≤ P.n; omega)
            | succ _ => exact hLoop2.1 false (by change 1 ≤ P.n; omega)
          have hTimeFin : 32 * c_fin.time + 314 * R.tFin + 2512 * qFin + 640 ≤ 32 * (T_H - 7) := by
            unfold shcrTimePot2 at hPot
            have := Nat.zero_le (c_L.data.regs mRegQF * (64 * P.n + 720))
            linarith
          exact stage2_finish_halts hLay h7TH hSR_lt hSR_fit hLoadFin hFitsFin hRelFin hpcFin
            (fun a ha => by rcases hTcFin a ha with h1 | h2; { rw [hTcFP] at h1; exact hTcQ2 a h1 }; exact h2)
            hTimeFin hFinCert ho
        · rw [hExAb] at ho
          obtain ⟨out, c_end, h1, h2, h3, h4, _⟩ := shcr_abort_halts_close hLay sAb2 hpcAb (by omega)
            (fun a ha => by rcases hTcAb a ha with h1 | h2; exact hTcQ2 a h1; exact h2) ho
          exact ⟨out, c_end, h1, h2, h3, h4⟩
        · rw [hExPost] at ho
          let k := keyIndQueryKind kq
          obtain ⟨f_R', rfl⟩ : ∃ f_R', fuel_R = f_R' + 1 := ⟨fuel_R - 1, by rw [← hQFQ]; omega⟩
          have hkPos : 0 < rem k := shcr_fin2_rem_pos hR0Q hR1Q hRemPos
          have hPhasePost := hLoop2.2 kq k rfl hkPos hKqLen
          have hRunPost := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR0
            (fun _ _ hp => hp.1) hPhasePost
          obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR0
          let tGq := stepFuel P.w R.tPost R.tPostK (keyIndGame S) kq
          obtain ⟨htGqU0, htGqS0⟩ := stepFuel_bounds_2 R.tPost R.tPostK P.w P.n hLen2 kq hKqLen
          have hRemPosQ : 1 ≤ (if k = 1 then c_L.data.regs mRegRem1 else c_L.data.regs mRegRem0) := by
            rw [← hPrQ _ advPr_mRegRem0, ← hPrQ _ advPr_mRegRem1]; exact hRemPos
          have hDecStep := remSteps2_dec (useUnif := useUnif) (tUnif := max R.tPre R.tPost)
            (stepMax := stepMax) (remQF := c_L.data.regs mRegQF)
            (r0 := c_L.data.regs mRegRem0) (r1 := c_L.data.regs mRegRem1)
            (tGq := tGq) (k := k) (by rw [← hPrQ _ advPr_mRegQF]; exact hQFPos) hRemPosQ
            (fun _ => le_trans htGqU0 (Nat.le_max_right _ _))
            (fun hF => by
              rw [hStepS hF k]
              exact le_trans htGqS0 (Nat.add_le_add_right (Nat.le_max_right _ _) _))
          have hDecQs := remQs2_dec (useUnif := useUnif) (qKind := qPostK)
            (remQF := c_L.data.regs mRegQF) (r0 := c_L.data.regs mRegRem0)
            (r1 := c_L.data.regs mRegRem1) (k := k)
            (by rw [← hPrQ _ advPr_mRegQF]; exact hQFPos) hRemPosQ
          have hQFMul : c_L.data.regs mRegQF * (64 * P.n + 720) =
              (64 * P.n + 720) + f_R' * (64 * P.n + 720) := by
            rw [hQF, Nat.succ_mul]; ring
          have hTimePost : 32 * c_post.time + 314 * tGq + 2512 * qPostK k + 640 ≤ 32 * (T_H - 7) := by
            unfold shcrTimePot2 at hPot
            have := Nat.zero_le (f_R' * (64 * P.n + 720))
            linarith
          have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
          rcases rPhase_halts_sim_mp1 (rModeSpec_primOnly ℓ Pt) hw8 hBanks7 hSR_fit
              (Nat.sub_le T_H 7) hLay.leaves2_le slPost2 sPost2 sSub2 hRunPost hFitsR0 hRelPost
              (by rw [hpcPost, hpcR0, Nat.add_zero])
              (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTimePost) o ho with
            ⟨respBits, c_R_end, c_exit, hoEx, hpcEx, _, _, htREnd, hqREnd,
              ⟨_, hRespCanon, hNextLoop2⟩, hFitsREnd, hRelREnd, hOutEq, hOB1, hOB2, htEx2, _,
              hTcEx, hMemEx, hPrEx, _⟩ |
            ⟨c_ab, hoAb, hpcAb, htAb, _, hTcAb, _, _⟩
          · rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero] at htEx2
            change c_R_end.time ≤ tGq at htREnd
            have hSysEx : ShcrSysInv P c_exit.data := shcrSysInv_of_rExit hSysPost hRelREnd hPrEx
            have hTimeDel : c_exit.time + (42 * P.n + 610) ≤ T_H := by
              unfold shcrTimePot2 at hPot
              have := Nat.zero_le (f_R' * (64 * P.n + 720))
              have h32 : 32 * (c_exit.time + (42 * P.n + 610)) ≤ 32 * (T_H - 7) := by linarith
              exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
            obtain ⟨_, _, _, _, hSQB, _, _, _, _⟩ := shcrParams_addrs P
            have hPkKqLe := packBits_kq_le hLay (by omega : 1 + (BitCodec.encode kq).length ≤ P.n + 1)
            obtain ⟨hShortEff, c_out, hExOut, hpcOut, htOut, _, hTcOut, hSysOut,
              hRegsBOut, hMemLowOut, hMemMidOut, hRegsOut⟩ :=
              exec_deliverResp2Code (spec := MPrimGA ℓ Pt) hLay sDelPost2 sAdv2 hpcEx hSysEx
                ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQSaveL, mSys], by simp [mRegQSaveL, mSys]⟩)))).trans hQSavePost)
                (by omega)
                (fun j hj => (hMemEx _ (Or.inr (by rw [hSQB]; omega))).trans (hSQMemPost j hj))
                ⟨hOB1, hOB2⟩ hOutEq hRespCanon
                ((hPrEx _ (Or.inl ⟨by simp [mRegAOut, mSys], by simp [mRegAOut, mSys]⟩)).trans
                  ((hRegsPost _ (Or.inl (by simp [mRegAOut, mSys]))).trans hAOut))
                ((hPrEx _ (Or.inl ⟨by simp [mRegARet, mSys], by simp [mRegARet, mSys]⟩)).trans
                  ((hRegsPost _ (Or.inl (by simp [mRegARet, mSys]))).trans hARet))
                hkSite hSiteEq
                (fun r hr => (hPostResp ⟨r, hr⟩).1)
                (fun j => (hPrEx _ (Or.inr (Or.inr (Or.inr (by simp [mEmbB]))))).trans
                  ((hRegsPost _ (Or.inr (by simp [mEmbB]))).trans (hRelQ.regs_eq j)))
                (fun a ha => (hMemEx _ (Or.inl ha)).trans
                  ((hMemPost _ (Or.inl ha)).trans (hRelQ.mem_low a ha)))
                hTimeDel
            rw [hExOut] at hoEx
            let rSub : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } :=
              ⟨if P.n < respBits.length then KeyIndResponse.noneResp
               else decodeOrDefault KeyIndResponse.noneResp respBits, hShortEff⟩
            obtain ⟨_, hNextBEq, htBLtR, htBLeR, hHBR, hCBR, hWBR, hFBR⟩ := hPostResp rSub
            have hRelOut : AdvPhaseInv .shifted P.w P.bankSz (nextB rSub) c_out :=
              hSysOut.toAdvPhaseInv
                (fun j => by rw [hNextBEq]; exact hRegsBOut j)
                (fun a ha => by rw [hNextBEq]; exact hMemLowOut a ha)
            let rem' : Fin 2 → ℕ := Function.update rem k (rem k - 1)
            have hQFOut : c_out.data.regs mRegQF = f_R' := by
              rw [hRegsOut _ (by simp [mRegQF, mSys]) (by simp [mRegQF, mSys, mEmbB]; omega),
                  hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩))),
                  hQFPost, hQFQ, Nat.add_sub_cancel]
            have hR0Out : c_out.data.regs mRegRem0 = rem' 0 := by
              rw [hRegsOut _ (by simp [mRegRem0, mSys]) (by simp [mRegRem0, mSys, mEmbB]; omega),
                  hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩))),
                  hR0Post, hR0Q]
              exact (update_dec_fin2_zero rem k).symm
            have hR1Out : c_out.data.regs mRegRem1 = rem' 1 := by
              rw [hRegsOut _ (by simp [mRegRem1, mSys]) (by simp [mRegRem1, mSys, mEmbB]; omega),
                  hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩))),
                  hR1Post, hR1Q]
              exact (update_dec_fin2_one rem k).symm
            have hPotOut : shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem P.n
                (nextB rSub) c_out ≤ 32 * (T_H - 7) := by
              unfold shcrTimePot2 at hPot ⊢
              rw [hQFOut, hR0Out, hR1Out]
              have hSubT : T_exec - (nextB rSub).time ≤ T_exec - c_B.time :=
                Nat.sub_le_sub_left (Nat.le_of_lt htBLtR) T_exec
              have hR0EqIf : rem' 0 = (if k = 1 then c_L.data.regs mRegRem0 else c_L.data.regs mRegRem0 - 1) := by
                rw [hR0]; exact update_dec_fin2_zero rem k
              have hR1EqIf : rem' 1 = (if k = 1 then c_L.data.regs mRegRem1 - 1 else c_L.data.regs mRegRem1) := by
                rw [hR1]; exact update_dec_fin2_one rem k
              have hF_eq : c_L.data.regs mRegQF - 1 = f_R' := by rw [hQF, Nat.add_sub_cancel]
              rw [hF_eq] at hDecStep hDecQs
              rw [hR0EqIf, hR1EqIf]
              have := Nat.zero_le (f_R' * (64 * P.n + 720))
              linarith
            exact ih hHBR hCBR hWBR hFBR (isQueryBoundP_mprim_ki hSimB hQ_mp rSub)
              hSysOut hRelOut (by rw [hNextBEq]; exact hpcOut)
              (fun a ha => by
                rcases hTcOut a ha with h1 | h2
                · rcases Finset.mem_union.1 (hTcEx h1) with h1a | h1b
                  · rcases hTcPost a h1a with h1c | h1d; exact hTcQ2 a h1c; exact h1d
                  · rw [Finset.mem_Ico] at h1b; omega
                · exact h2)
              ⟨hQFOut, by omega⟩
              ⟨hR0Out, by dsimp only [rem']; rw [update_dec_fin2_zero]; split_ifs <;> omega⟩
              ⟨hR1Out, by dsimp only [rem']; rw [update_dec_fin2_one]; split_ifs <;> omega⟩
              ((hRegsOut _ (by simp [mRegIn2Len, mSys]) (by simp [mRegIn2Len, mSys, mEmbB]; omega)).trans
                ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegIn2Len, mSys], by simp [mRegIn2Len, mSys]⟩)))).trans
                  ((hRegsPost _ (Or.inl (by simp [mRegIn2Len, mSys]))).trans
                    ((hPrQ _ advPr_mRegIn2Len).trans hIn2Len))))
              (fun j hj => by
                have hge7 : 7 * P.bankSz ≤ P.saveIn2Base + j := by rw [hSI2]; omega
                have hgeSQ : P.saveQBase + (packBits P.w (true :: BitCodec.encode kq)).length ≤
                    P.saveIn2Base + j := by rw [hSQB, hSI2]; omega
                rw [hMemMidOut _ (Or.inr hge7), hMemEx _ (Or.inr hge7),
                    hMemPost _ (Or.inr (Or.inr hgeSQ)), hMemQ]
                exact hIn2Mem j hj)
              hFitsREnd
              (fun i => (hRegsOut _ (by simp [mEmbR]; omega)
                (by intro e; have := congrArg Fin.val e; simp [mEmbR, mEmbB] at this; omega)).trans
                (hRelREnd.regs_eq i))
              (fun j hj => (hMemMidOut _ (Or.inl ⟨by omega, by omega⟩)).trans (hRelREnd.mem_eq j hj))
              hNextLoop2 hPotOut hoEx
          · obtain ⟨out, c_end, h1, h2, h3, h4, _⟩ := shcr_abort_halts_close hLay sAb2 hpcAb (by omega)
              (fun a ha => by
                rcases Finset.mem_union.1 (hTcAb ha) with h1 | h2
                · rcases hTcPost a h1 with h1a | h1b; exact hTcQ2 a h1a; exact h1b
                · rw [Finset.mem_Ico] at h2; omega) hoAb
            exact ⟨out, c_end, h1, h2, h3, h4⟩
      · rw [hExH] at ho
        have hSysH : ShcrSysInv P c_h.data := shcrSysInv_of_advStep hSys hRelH hPrH
        obtain ⟨c_R0, c_fin, hLoadFin, hFitsFin, hExFin, hpcFin, htFin, _, hTcFin,
          _, hRelFin, _, _⟩ :=
          exec_hHandler2_finPrep2 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sHH2 sFP2 hpcH hSysH hFitsSnap
            (fun i => (hPrH _ (advPr_mEmbR i)).trans (hRegsR i))
            (fun j hj => (hMemH _).trans (hMemR j hj))
            hPtrLt hUnpH hx₂
            ((hPrH _ advPr_mRegIn2Len).trans hIn2Len)
            (fun j hj => (hMemH _).trans (hIn2Mem j hj))
            (by omega)
        rw [hExFin] at ho
        have hFinCert : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.finishP R.tFin qFin S_R
            pqPrimAnsBudget
            (fun outBits snap' =>
              (∀ a ∈ snap'.touched, a < S_R) ∧
              (∃ out tail, (shcrWire (keyIndGame S)).cOut.decode outBits = some (out, tail)))
            snapR
            ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
              (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
          cases fuel_R with
          | zero => exact hLoop2 bOut (by cases bOut <;> (change 1 ≤ P.n; omega))
          | succ _ => exact hLoop2.1 bOut (by cases bOut <;> (change 1 ≤ P.n; omega))
        have hTimeFin : 32 * c_fin.time + 314 * R.tFin + 2512 * qFin + 640 ≤ 32 * (T_H - 7) := by
          unfold shcrTimePot2 at hPot
          have := Nat.zero_le (c_L.data.regs mRegQF * (64 * P.n + 720))
          linarith
        exact stage2_finish_halts hLay h7TH hSR_lt hSR_fit hLoadFin hFitsFin hRelFin hpcFin
          (fun a ha => by rcases hTcFin a ha with h1 | h2; { rw [hTcH] at h1; exact hTcL a h1 }; exact h2)
          hTimeFin hFinCert ho

private theorem stage2_halts_of_exitInv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_ki T_exec c_exec W_exec Sp_B T_unif T_split qInit qCD qRes qFin : ℕ}
    {qPreK qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B}
    {σ : RAMSnapshot (mprimRegs R.r r_B)}
    (hP_def : P = mkShcrParams S b P.w P.n (primQueryBudget S b) P.cAdvK)
    (hLay : ShcrLayoutOK P R p_B)
    (hNE_MP : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hSlack : T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki)
    (hTu : 2 * T_unif +
      16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      pqxdhRAMTime S b (keyIndNIO P.n))
    (hTs : 2 * T_split +
      16 * (qInit + keyIndKindCounts b 0 * max (qPreK 0) (qPostK 0) +
        keyIndKindCounts b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO P.n))
    (hTimeU : RAMTwoStageTotalTime R b.q_total T_unif)
    (hKindB : RAMKindBudget2 R P.w P.n 2 (keyIndKindCounts b) T_split)
    (hSR_lt : min T_unif T_split + keyIndNIO P.n + 2 < P.bankSz)
    (hSR_fit : (min T_unif T_split + keyIndNIO P.n + 2 + 1) * (P.w + 1) < P.bankSz)
    (hFitsσ : RAMDataFits P.w σ.data)
    (hTcσ : ∀ a ∈ σ.touched, a < 2 ^ P.w)
    (hInv : Stage1PreExitInv (Pt := Pt) S b ℓ P R p_B T_exec c_exec W_exec Sp_B
      (min T_unif T_split + keyIndNIO P.n + 2) qRes qFin qPostK σ) :
    ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
      RAMPhaseHaltsStepAt (MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B)
        (pqxdhTimeH S b b.q_ro T_ki (keyIndNIO P.n))
        (primQueryBudget S b + P.cAdvK + P.cAdvK) (2 ^ P.w) (mprimAnsBudget ℓ)
        (fun _ => True)
        (fun out' _ => ∃ y rem, BitCodec.decode (α := Bytes) out' = some (y, rem))
        σ (BitCodec.encode x₂) := by
  intro x₂ hx₂
  set nIO := keyIndNIO P.n
  set T_H := pqxdhTimeH S b b.q_ro T_ki nIO
  set S_R := min T_unif T_split + nIO + 2
  obtain ⟨hB60, hB16, hB11, _, _, hN16, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, hSI2, hAbS, _, _⟩ := shcrParams_addrs P
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  obtain ⟨c_L0, hLoadL0, _, _, _, hTcL0⟩ :=
    ramLoad_some_of_le_wireMin hLay σ hx₂
  have hTcL0_lt : ∀ a ∈ c_L0.touched, a < 2 ^ P.w := fun a ha => by
    rcases hTcL0 a ha with h1 | h2; exact hTcσ a h1; exact h2
  refine ramPhaseHaltsStepAt_true_of_ramExec hNE_MP hLoadL0 fun o ho₀ => ?_
  suffices hCore : ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 2 ^ P.w) ∧
      (∃ y rem, BitCodec.decode (α := Bytes) out = some (y, rem)) by
    obtain ⟨out, c_end, rfl, htE, hTcE, hDecE⟩ := hCore
    have hSup := supportAnsAt_subset_support (mprimAnsBudget ℓ) _ ho₀
    have hQ := halts_queries_le_2 P R p_B hLoadL0 hSup
    have hQP_eq : P.q_prim = primQueryBudget S b := by rw [hP_def]; rfl
    exact ⟨out, c_end, rfl, htE, by omega, hTcE, hDecE⟩
  have hBudBase := shcr_entry_budget S b b.q_ro T_ki T_exec c_exec W_exec P.w P.n
    R T_unif T_split qInit qCD qRes qFin qPreK qPostK hLay.n_min hLay.n_max
    hSlack hTu hTs hTimeU hKindB (tBoot := 20000) (cMp0 := 0) (qf0 := 0) (r00 := 0) (r10 := 0)
    le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have h7TH : 7 ≤ T_H := hBudBase.1
  have h20000_TH : 20000 ≤ T_H := by
    have h2 := hBudBase.2.2
    have h32 : 32 * 20000 ≤ 32 * (T_H - 7) := by linarith
    exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
  obtain ⟨sBoot2, sEnt2, sRes2, sDelRes2, _, _, _, _, sFP2, _, _, sSub2, sAb2, sAdv2, _⟩ :=
    mprimShcrProg2_segments P R p_B
  obtain ⟨slRes2, _, _⟩ := rLeaves2_slices (r_B := r_B) R
  rcases exec_segBoot2_entry2 (spec := MPrimGA ℓ Pt) (maxTime := T_H)
      hLay hFitsσ hx₂ hLoadL0 sBoot2 sEnt2 h20000_TH with
    ⟨_, c_ab, hExAb, hpcAb, htAb, _, hTcAb⟩ |
    ⟨hNe2, hNe3, c_fp, hExFP, hpcFP, htFP, _, hTcFP, hSysFP, _, _, hPausedFP, hIn2LenFP,
      hIn2MemFP, hMemBankFP, hEmbRFP⟩ |
    ⟨hEq2, c_res, hExRes, hpcRes, htRes, _, hTcRes, hSysRes, _, _, hQFRes, hR0Res, hR1Res,
      hIn2LenRes, hQSaveRes, hAOutRes, hARetRes, hEmbBRes, hEmbRRes, hIn2MemRes,
      hMemLow1Res, hMemLow2Res, hMemSQRes, hLoadSnapRes⟩
  · rw [hExAb] at ho₀
    obtain ⟨c_end, hExEnd, htEnd, _, hTcEnd, _, hDecAb⟩ :=
      exec_shcrAbortCode (spec := MPrimGA ℓ Pt) (maxTime := T_H) hw8 (by rw [hAbS]; omega) sAb2
        c_ab hpcAb (by omega)
    rw [hExEnd] at ho₀
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho₀
    refine ⟨[false], c_end, ho₀, by omega, fun a ha => ?_, [], [], hDecAb⟩
    rcases hTcEnd a ha with ha1 | rfl
    · exact hTcL0_lt a (hTcAb a ha1)
    · rw [hAbS]; omega
  · rcases hInv with hP3 | ⟨bOut, snapR, hP01, hFitsSnap, hRegsRσ, hMemRσ, hDoneCert⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hP2, _⟩
    · exact absurd hP3 hNe3
    · rw [hExFP] at ho₀
      have hBudFP := hBudBase.2.2
      have hFPTime : c_fp.time + 9000 ≤ T_H := by
        have h32 : 32 * (c_fp.time + 9000) ≤ 32 * (T_H - 7) := by linarith
        exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
      obtain ⟨c_R0, c_fin, hLoadFin, hFitsFin, hExFin, hpcFin, htFin, _, hTcFin,
        _, hRelFin, _, _⟩ :=
        exec_segFinPrep2 (spec := MPrimGA ℓ Pt) hLay sFP2 hpcFP hSysFP hFitsSnap
          (fun i => (hEmbRFP i).trans (hRegsRσ i))
          (fun j hj => (hMemBankFP j hj).trans (hMemRσ j hj))
          hx₂ hIn2LenFP hIn2MemFP hFPTime
      rw [hExFin] at ho₀
      have hDecEq : decide (c_fp.data.regs mRegPaused ≠ 0) = bOut := by
        rw [hPausedFP, hP01]; cases bOut <;> decide
      rw [hDecEq] at hLoadFin
      have hx₂_nIO : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO := by
        change (BitCodec.encode x₂).length ≤ P.n + 2 ^ 18
        have : ramWireMin = 65536 := rfl; omega
      have hFinCert := hDoneCert x₂ hx₂_nIO
      have hTimeFin : 32 * c_fin.time + 314 * R.tFin + 2512 * qFin + 640 ≤ 32 * (T_H - 7) := by
        linarith
      exact stage2_finish_halts hLay h7TH hSR_lt hSR_fit hLoadFin hFitsFin hRelFin hpcFin
        (fun a ha => by
          rcases hTcFin a ha with h1 | h2
          · rcases hTcFP a h1 with h1a | h1b
            · exact hTcL0_lt a h1a
            · exact h1b
          · exact h2)
        hTimeFin hFinCert ho₀
    · exact absurd hP2 hNe2
  · rcases hInv with hP3 | ⟨bOut, _, hP01, _⟩ |
      ⟨fuel_B, c_mp_rem, W_rem, c_B, ptr, len, outR, outLen, kSite, kq, nextB, rem, snapR, hkSite,
        _, hcMpLe, hWRemLe, hRem0Le, hRem1Le, hR0σ, hR1σ, hQSaveLσ, hQSaveLe, hSQMemσ,
        hAOutσ, hARetσ, hSiteEq, hRegsBσ, hSaveLowσ, hLowHighσ, hFitsSnap, hRegsRσ, hMemRσ,
        hPausedCert, hPostResp⟩
    · omega
    · rw [hP01] at hEq2; cases bOut <;> simp at hEq2
    · rw [hExRes] at ho₀
      obtain ⟨c_R0, hLoadR0, hFitsR0, hRelR0⟩ :=
        hLoadSnapRes snapR hFitsSnap hRegsRσ hMemRσ
      have hQF_le_qtot : P.qf ≤ b.q_total := by
        rw [hP_def]; dsimp [MPrimShcrParams.qf, mkShcrParams]; exact Nat.min_le_left _ _
      have hBud2 := (shcr_entry_budget S b b.q_ro T_ki T_exec c_exec W_exec P.w P.n
        R T_unif T_split qInit qCD qRes qFin qPreK qPostK hLay.n_min hLay.n_max
        hSlack hTu hTs hTimeU hKindB
        (tBoot := c_res.time) (cMp0 := c_mp_rem) (qf0 := P.qf) (r00 := rem 0) (r10 := rem 1)
        htRes hcMpLe hQF_le_qtot hRem0Le hRem1Le).2.2
      set useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro)
      set stepMax : Fin 2 → ℕ :=
        if useUnif then fun _ => max R.tPre R.tPost
        else fun k => max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n
      change 32 * c_res.time + 314 * R.tRes + 2512 * qRes + 32 * (42 * P.n + 620) +
        32 * (T_exec + 36 * c_mp_rem + 12 * W_exec) +
        32 * (P.qf * (64 * P.n + 720)) +
        314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax P.qf (rem 0) (rem 1) + R.tFin) +
        2512 * (remQs2 useUnif qPostK P.qf (rem 0) (rem 1) + qFin) +
        32 * (22 * P.n + 10000) + 640 ≤ 32 * (T_H - 7) at hBud2
      have hx₂_nIO : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO := by
        change (BitCodec.encode x₂).length ≤ P.n + 2 ^ 18
        have : ramWireMin = 65536 := rfl; omega
      have hPhaseRes := hPausedCert x₂ hx₂_nIO
      have hRunRes := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR0
        (fun _ _ hp => hp.1) hPhaseRes
      obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR0
      have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
      have h0qf2 : 0 ≤ P.qf * (64 * P.n + 720) := Nat.zero_le _
      have hTimeRes : 32 * c_res.time + 314 * R.tRes + 2512 * qRes + 640 ≤ 32 * (T_H - 7) := by
        linarith
      rcases rPhase_halts_sim_mp1 (rModeSpec_primOnly ℓ Pt) hw8 hBanks7 hSR_fit
          (Nat.sub_le T_H 7) hLay.leaves2_le slRes2 sRes2 sSub2 hRunRes hFitsR0 hRelR0
          (by rw [hpcRes, hpcR0, Nat.add_zero])
          (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTimeRes) o ho₀ with
        ⟨respBits, c_R_end, c_exit, hoEx, hpcEx, _, _, htREnd, hqREnd,
          ⟨_, hRespCanon, hPostLoop0⟩, hFitsREnd, hRelREnd, hOutEq, hOB1, hOB2, htEx2, _,
          hTcEx, hMemEx, hPrEx, _⟩ |
        ⟨c_ab, hoAb, hpcAb, htAb, _, hTcAb, _, _⟩
      · rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero] at htEx2
        have hSysEx : ShcrSysInv P c_exit.data := shcrSysInv_of_rExit hSysRes hRelREnd hPrEx
        have hTimeDel : c_exit.time + (42 * P.n + 610) ≤ T_H := by
          have h32 : 32 * (c_exit.time + (42 * P.n + 610)) ≤ 32 * (T_H - 7) := by linarith
          exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
        have hPkKqLe := packBits_kq_le hLay hQSaveLe
        obtain ⟨hShortEff, c_out, hExOut, hpcOut, htOut, _, hTcOut, hSysOut,
          hRegsBOut, hMemLowOut, hMemMidOut, hRegsOut⟩ :=
          exec_deliverResp2Code (spec := MPrimGA ℓ Pt) hLay sDelRes2 sAdv2 hpcEx hSysEx
            ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQSaveL, mSys], by simp [mRegQSaveL, mSys]⟩)))).trans
              (hQSaveRes.trans hQSaveLσ))
            hQSaveLe
            (fun j hj => by
              have hge7 : 7 * P.bankSz ≤ P.saveQBase + j := by rw [hSQB]; omega
              have hltSI2 : P.saveQBase + j < P.saveIn2Base := by rw [hSQB, hSI2]; omega
              rw [hMemEx _ (Or.inr hge7), hMemSQRes _ ⟨by omega, hltSI2⟩]
              exact hSQMemσ j hj)
            ⟨hOB1, hOB2⟩ hOutEq hRespCanon
            ((hPrEx _ (Or.inl ⟨by simp [mRegAOut, mSys], by simp [mRegAOut, mSys]⟩)).trans
              (hAOutRes.trans hAOutσ))
            ((hPrEx _ (Or.inl ⟨by simp [mRegARet, mSys], by simp [mRegARet, mSys]⟩)).trans
              (hARetRes.trans hARetσ))
            hkSite hSiteEq
            (fun r hr => (hPostResp ⟨r, hr⟩).1)
            (fun j => (hPrEx _ (Or.inr (Or.inr (Or.inr (by simp [mEmbB]))))).trans
              ((hEmbBRes j).trans (hRegsBσ j)))
            (fun a ha => by
              rw [hMemEx _ (Or.inl ha)]
              by_cases hSL : a < P.saveLowWords
              · rw [hMemLow1Res a hSL]; exact hSaveLowσ a hSL
              · rw [hMemLow2Res a ⟨Nat.le_of_not_lt hSL, ha⟩]
                exact hLowHighσ a ⟨Nat.le_of_not_lt hSL, ha⟩)
            hTimeDel
        rw [hExOut] at hoEx
        let rSub : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } :=
          ⟨if P.n < respBits.length then KeyIndResponse.noneResp
           else decodeOrDefault KeyIndResponse.noneResp respBits, hShortEff⟩
        obtain ⟨_, hNextBEq, htBLeR, hHBR, hCBR, hWBR, hFBR, hQMpR⟩ := hPostResp rSub
        have hRelOut : AdvPhaseInv .shifted P.w P.bankSz (nextB rSub) c_out :=
          hSysOut.toAdvPhaseInv
            (fun j => by rw [hNextBEq]; exact hRegsBOut j)
            (fun a ha => by rw [hNextBEq]; exact hMemLowOut a ha)
        have hQFOut : c_out.data.regs mRegQF = P.qf := by
          rw [hRegsOut _ (by simp [mRegQF, mSys]) (by simp [mRegQF, mSys, mEmbB]; omega),
              hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩))),
              hQFRes]
        have hR0Out : c_out.data.regs mRegRem0 = rem 0 := by
          rw [hRegsOut _ (by simp [mRegRem0, mSys]) (by simp [mRegRem0, mSys, mEmbB]; omega),
              hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩))),
              hR0Res, hR0σ]
        have hR1Out : c_out.data.regs mRegRem1 = rem 1 := by
          rw [hRegsOut _ (by simp [mRegRem1, mSys]) (by simp [mRegRem1, mSys, mEmbB]; omega),
              hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩))),
              hR1Res, hR1σ]
        have hPotOut : shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem P.n
            (nextB rSub) c_out ≤ 32 * (T_H - 7) := by
          unfold shcrTimePot2
          rw [hQFOut, hR0Out, hR1Out]
          have hSubT : T_exec - (nextB rSub).time ≤ T_exec := Nat.sub_le _ _
          have hSubW : W_rem ≤ W_exec := hWRemLe
          linarith
        have hPostLoop := ramStage2PostLoopHaltsByKind_mono hQF_le_qtot (fun _ => le_rfl) hPostLoop0
        exact stage2_advLoop_halts hLay hNE_MP (by omega) h7TH hSR_lt hSR_fit hKindB.2.1
          (fun hF k => by dsimp [stepMax]; rw [hF]; rfl) hx₂
          fuel_B hHBR hCBR hWBR hFBR hQMpR
          hSysOut hRelOut (by rw [hNextBEq]; exact hpcOut)
          (fun a ha => by
            rcases hTcOut a ha with h1 | h2
            · rcases Finset.mem_union.1 (hTcEx h1) with h1a | h1b
              · rcases hTcRes a h1a with h1c | h1d
                · exact hTcL0_lt a h1c
                · exact h1d
              · rw [Finset.mem_Ico] at h1b; omega
            · exact h2)
          ⟨hQFOut, by dsimp [MPrimShcrParams.qf]; omega⟩
          ⟨hR0Out, by rw [← hR0σ]; exact hFitsσ.1 mRegRem0⟩
          ⟨hR1Out, by rw [← hR1σ]; exact hFitsσ.1 mRegRem1⟩
          ((hRegsOut _ (by simp [mRegIn2Len, mSys]) (by simp [mRegIn2Len, mSys, mEmbB]; omega)).trans
            ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegIn2Len, mSys], by simp [mRegIn2Len, mSys]⟩)))).trans
              hIn2LenRes))
          (fun j hj => by
            have hge7 : 7 * P.bankSz ≤ P.saveIn2Base + j := by rw [hSI2]; omega
            rw [hMemMidOut _ (Or.inr hge7), hMemEx _ (Or.inr hge7)]
            exact hIn2MemRes j hj)
          hFitsREnd
          (fun i => (hRegsOut _ (by simp [mEmbR]; omega)
            (by intro e; have := congrArg Fin.val e; simp [mEmbR, mEmbB] at this; omega)).trans
            (hRelREnd.regs_eq i))
          (fun j hj => (hMemMidOut _ (Or.inl ⟨by omega, by omega⟩)).trans (hRelREnd.mem_eq j hj))
          hPostLoop hPotOut hoEx
      · obtain ⟨out, c_end, h1, h2, h3, h4, _⟩ := shcr_abort_halts_close hLay sAb2 hpcAb (by omega)
          (fun a ha => by
            rcases Finset.mem_union.1 (hTcAb ha) with h1 | h2
            · rcases hTcRes a h1 with h1a | h1b; exact hTcL0_lt a h1a; exact h1b
            · rw [Finset.mem_Ico] at h2; omega) hoAb
        exact ⟨out, c_end, h1, h2, h3, h4⟩

private theorem stage1_cd_halts {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ}
    {qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B}
    {bOut : Bool} {snapR : RAMSnapshot R.r}
    {c_R0 : RAMCfg R.r} {c_cd : RAMCfg (mprimRegs R.r r_B)}
    {o : Option (List Bool × RAMCfg (mprimRegs R.r r_B))}
    (hLay : ShcrLayoutOK P R p_B)
    (h7TH : 7 ≤ T_H)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLoadR : ramLoad P.w snapR (BitCodec.encode bOut) = some c_R0)
    (hFitsR : RAMDataFits P.w c_R0.data)
    (hRelR : RPhaseInv P.w P.bankSz c_R0 c_cd)
    (hpc : c_cd.pc = cdPhase1PC (r_B := r_B) R)
    (hPaused : c_cd.data.regs mRegPaused = (if bOut then 1 else 0))
    (hTc : ∀ a ∈ c_cd.touched, a < 2 ^ P.w)
    (hTime : 32 * c_cd.time + 314 * R.tCD + 2512 * qCD + 640 ≤ 32 * (T_H - 7))
    (hPhaseCD : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.chDoneP R.tCD qCD S_R
      pqPrimAnsBudget
      (fun chBits snap' =>
        (∀ a ∈ snap'.touched, a < S_R) ∧
        (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
        RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none qFin
          (keyIndNIO P.n) S_R pqPrimAnsBudget bOut snap')
      snapR ((shcrWire (keyIndGame S)).cAOut.encode bOut))
    (ho : o ∈ supportAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
      (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_cd)) :
    ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 2 ^ P.w) ∧
      (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
      Stage1PreExitInv (Pt := Pt) S b ℓ P R p_B T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
        ⟨c_end.data, c_end.touched⟩ := by
  obtain ⟨hB60, hB16, hB11, _, _, _, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, _, _, hAbS, _, _⟩ := shcrParams_addrs P
  obtain ⟨_, _, _, _, _, _, _, _, sCD, sPostCD, sSub1, sAb1, _, _⟩ :=
    mprimShcrProg1_segments P R p_B
  obtain ⟨_, _, slCD⟩ := rLeaves1_slices (r_B := r_B) R
  have hRunCD := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR
    (fun _ _ hp => hp.1) hPhaseCD
  obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
  rcases rPhase_halts_sim_mp1 (rModeSpec_primOnly ℓ Pt) hw8 hBanks7 hSR_fit
      (Nat.sub_le T_H 7) hLay.leaves1_le slCD sCD sSub1 hRunCD hFitsR hRelR
      (by rw [hpc, hpcR0, Nat.add_zero])
      (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTime) o ho with
    ⟨chBits, c_R_end, c_exit, hoEx, hpcEx, _, _, htREnd, hqREnd,
      ⟨_, ⟨ch, tail, hDecCh, _⟩, hDone2⟩, hFitsREnd, hRelREnd, hOutEq, _, hOB2, htEx2, _,
      hTcEx, _, hPrEx, _⟩ |
    ⟨c_ab, hoAb, hpcAb, htAb, _, hTcAb, _, _⟩
  · obtain ⟨c_end, hExHalt, htEnd, hDataEq, hTcEnd⟩ :=
      exec_postExit_halt (spec := MPrimGA ℓ Pt) (maxTime := T_H) (by omega) hB16 sPostCD hpcEx hOB2 hOutEq
        (tLim := T_H - 7) (by rw [htR0, hqR0] at htEx2; omega) (by omega)
    rw [hExHalt] at hoEx
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hoEx
    refine ⟨chBits, c_end, hoEx, htEnd, fun a ha => ?_, ⟨ch, tail, hDecCh⟩, ?_⟩
    · rcases hTcEnd a ha with ha1 | ha2
      · rcases Finset.mem_union.1 (hTcEx ha1) with hL | hIco
        · exact hTc a hL
        · rw [Finset.mem_Ico] at hIco; omega
      · exact ha2
    · right; left
      refine ⟨bOut, ⟨c_R_end.data, c_R_end.touched⟩, ?_, hFitsREnd,
        fun i => ?_, fun j hj => ?_, hDone2⟩
      · rw [hDataEq]
        exact (hPrEx mRegPaused (Or.inr (Or.inl ⟨by simp [mRegPaused, mSys], by simp [mRegPaused, mSys]⟩))).trans hPaused
      · rw [hDataEq]; exact hRelREnd.regs_eq i
      · rw [hDataEq]; exact hRelREnd.mem_eq j hj
  · obtain ⟨out, c_end, ho', ht', hTc', hDec', hP3⟩ :=
      shcr_abort_halts_close hLay sAb1 hpcAb (by omega)
        (fun a ha => by rcases Finset.mem_union.1 (hTcAb ha) with hL | hIco; exact hTc a hL; rw [Finset.mem_Ico] at hIco; omega)
        hoAb
    exact ⟨out, c_end, ho', ht', hTc', hDec', Or.inl hP3⟩

private abbrev Stage1HaltsGoal {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (S : Setup) (b : QueryBudget) (ℓ : ℕ)
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer)
    {r_B : ℕ} (T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ)
    (useUnif : Bool) (stepMax qPreK qPostK : Fin 2 → ℕ)
    (p_B : RAMProgram r_B) (fuel_B : ℕ) : Prop :=
  ∀ {c_mp_rem W_rem fuel_R : ℕ} {rem : Fin 2 → ℕ}
    {snapR : RAMSnapshot R.r} {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs R.r r_B)}
    {o : Option (List Bool × RAMCfg (mprimRegs R.r r_B))},
    c_mp_rem ≤ c_exec →
    W_rem ≤ W_exec →
    rem 0 ≤ keyIndKindCounts b 0 →
    rem 1 ≤ keyIndKindCounts b 1 →
    ShcrAdvHalts Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B c_B →
    ShcrAdvCanon Pt S ℓ P p_B T_exec fuel_B c_B →
    ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B W_rem c_B →
    RAMDataFits P.w c_B.data →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B))
      (fun q => q matches .inr (.inl _)) c_mp_rem →
    ShcrSysInv P c_L.data →
    AdvPhaseInv .shifted P.w P.bankSz c_B c_L →
    c_L.pc = advBase1PC (r_B := r_B) R + c_B.pc →
    (∀ a ∈ c_L.touched, a < 2 ^ P.w) →
    c_L.data.regs mRegQF = fuel_R ∧ fuel_R < 2 ^ P.w →
    c_L.data.regs mRegRem0 = rem 0 ∧ rem 0 < 2 ^ P.w →
    c_L.data.regs mRegRem1 = rem 1 ∧ rem 1 < 2 ^ P.w →
    RAMDataFits P.w snapR.data →
    (∀ i : Fin R.r, c_L.data.regs (mEmbR i) = snapR.data.regs i) →
    (∀ j < P.bankSz, c_L.data.mem (4 * P.bankSz + j) = snapR.data.mem j) →
    RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
      qCD qRes qFin qPreK qPostK P.n (keyIndNIO P.n) S_R pqPrimAnsBudget pqPrimAnsBudget
      (fun _ => True) fuel_R rem snapR →
    shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem P.n c_B c_L ≤
      32 * (T_H - 7) →
    o ∈ supportAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
      (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L) →
    ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 2 ^ P.w) ∧
      (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
      Stage1PreExitInv (Pt := Pt) S b ℓ P R p_B T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
        ⟨c_end.data, c_end.touched⟩

private theorem stage1_advLoop_halts_postPre {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ}
    {useUnif : Bool} {stepMax qPreK qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B}
    (hLay : ShcrLayoutOK P R p_B)
    (hTH_fit : T_H * (P.w + 1) < P.bankSz)
    {fuel_B c_mp_rem W_rem f_R' : ℕ} {rem : Fin 2 → ℕ}
    {c_B : RAMCfg r_B} {c_L c_pre c_exit : RAMCfg (mprimRegs R.r r_B)}
    {c_R_end : RAMCfg R.r} {out_R : List Bool}
    {o : Option (List Bool × RAMCfg (mprimRegs R.r r_B))}
    (ih : Stage1HaltsGoal (Pt := Pt) S b ℓ P R T_H T_exec c_exec W_exec Sp_B S_R
      qCD qRes qFin useUnif stepMax qPreK qPostK p_B fuel_B)
    (hcMpLe : c_mp_rem ≤ c_exec) (hWRemLe : W_rem ≤ W_exec)
    (hRem0Le : rem 0 ≤ keyIndKindCounts b 0) (hRem1Le : rem 1 ≤ keyIndKindCounts b 1)
    (hQ_mp : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B))
      (fun q => q matches .inr (.inl _)) c_mp_rem)
    (hQF : c_L.data.regs mRegQF = f_R' + 1) (hQFFit : f_R' + 1 < 2 ^ P.w)
    (hR0 : c_L.data.regs mRegRem0 = rem 0) (hR0Fit : rem 0 < 2 ^ P.w)
    (hR1 : c_L.data.regs mRegRem1 = rem 1) (hR1Fit : rem 1 < 2 ^ P.w)
    (hPot : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem P.n c_B c_L ≤
      32 * (T_H - 7))
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S)
    (nextB : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } → RAMCfg r_B)
    (hkSite : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite] = (c_B.pc, ptr, len, outR, outLen))
    (hSimB : ShcrAdvQSimB Pt S ℓ P p_B T_exec c_B kq nextB)
    (htQ : ℕ) (htQ_le : htQ ≤ c_L.time + 10)
    (hKqLen : (BitCodec.encode kq).length ≤ P.n)
    (hTcQ2 : ∀ a, a ∈ c_pre.touched → a < 2 ^ P.w)
    (hAOutPre : c_pre.data.regs mRegAOut = c_B.data.regs outR)
    (hARetPre : c_pre.data.regs mRegARet = kSite)
    (hRegsBPre : ∀ j : Fin r_B, c_pre.data.regs (mEmbB j) = c_B.data.regs j)
    (hMemLowPre : ∀ a < 4 * P.bankSz, c_pre.data.mem a = c_B.data.mem a)
    (htPre : c_pre.time ≤ htQ + (22 * P.n + 68))
    (hSysPre : ShcrSysInv P c_pre.data)
    (hQFPre : c_pre.data.regs mRegQF = f_R')
    (hQSavePre : c_pre.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length)
    (hSQMemPre : ∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
      c_pre.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj)
    (hR0Pre : c_pre.data.regs mRegRem0 =
      (if keyIndQueryKind kq = 1 then rem 0 else rem 0 - 1))
    (hR1Pre : c_pre.data.regs mRegRem1 =
      (if keyIndQueryKind kq = 1 then rem 1 - 1 else rem 1))
    (hDecStep : stepFuel P.w R.tPre R.tPreK (keyIndGame S) kq +
        remSteps2 useUnif (max R.tPre R.tPost) stepMax (c_L.data.regs mRegQF - 1)
          (if keyIndQueryKind kq = 1 then c_L.data.regs mRegRem0 else c_L.data.regs mRegRem0 - 1)
          (if keyIndQueryKind kq = 1 then c_L.data.regs mRegRem1 - 1 else c_L.data.regs mRegRem1) ≤
      remSteps2 useUnif (max R.tPre R.tPost) stepMax (c_L.data.regs mRegQF)
        (c_L.data.regs mRegRem0) (c_L.data.regs mRegRem1))
    (hDecQs : qPreK (keyIndQueryKind kq) +
        remQs2 useUnif qPreK (c_L.data.regs mRegQF - 1)
          (if keyIndQueryKind kq = 1 then c_L.data.regs mRegRem0 else c_L.data.regs mRegRem0 - 1)
          (if keyIndQueryKind kq = 1 then c_L.data.regs mRegRem1 - 1 else c_L.data.regs mRegRem1) ≤
      remQs2 useUnif qPreK (c_L.data.regs mRegQF)
        (c_L.data.regs mRegRem0) (c_L.data.regs mRegRem1))
    (hPostResp : ShcrAdvPostResp Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B W_rem c_B ptr len outR outLen kq nextB)
    (hoEx : o ∈ supportAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
      (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_exit))
    (hpcEx : c_exit.pc = postPre1PC (r_B := r_B) R)
    (htREnd : c_R_end.time ≤ stepFuel P.w R.tPre R.tPreK (keyIndGame S) kq)
    (hqREnd : c_R_end.queries ≤ qPreK (keyIndQueryKind kq))
    (hPostNil : out_R = [] → False)
    (hPostTrue : ∀ chBits, out_R = true :: chBits →
      (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
      RAMStage2PausedHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
        qRes qPostK qFin P.n (keyIndNIO P.n) S_R pqPrimAnsBudget kq
        ⟨c_R_end.data, c_R_end.touched⟩)
    (hPostFalse : ∀ respBits, out_R = false :: respBits →
      respBits = BitCodec.encode ((shcrWire (keyIndGame S)).game.decR kq respBits) ∧
      RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
        qCD qRes qFin qPreK qPostK P.n (keyIndNIO P.n) S_R pqPrimAnsBudget pqPrimAnsBudget
        (fun _ => True) f_R'
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
        ⟨c_R_end.data, c_R_end.touched⟩)
    (hFitsREnd : RAMDataFits P.w c_R_end.data)
    (hRelREnd : RPhaseInv P.w P.bankSz c_R_end c_exit)
    (hOutEq : unpackWords P.w c_exit.data.mem (c_exit.data.regs mRegROutR)
      (c_exit.data.regs mRegRLen) = out_R)
    (hOB1 : 4 * P.bankSz ≤ c_exit.data.regs mRegROutR)
    (hOB2 : c_exit.data.regs mRegROutR + wordsFor P.w (c_exit.data.regs mRegRLen) ≤ 5 * P.bankSz)
    (htEx2 : 32 * c_exit.time + 300 * wordsFor P.w (c_exit.data.regs mRegRLen) ≤
      32 * c_pre.time + 314 * c_R_end.time + 2512 * c_R_end.queries)
    (hTcEx : c_exit.touched ⊆ c_pre.touched ∪ Finset.Ico (4 * P.bankSz) (7 * P.bankSz))
    (hMemEx : ∀ x, x < 4 * P.bankSz ∨ 7 * P.bankSz ≤ x → c_exit.data.mem x = c_pre.data.mem x)
    (hPrEx : ∀ rg, RPreservedReg rg → c_exit.data.regs rg = c_pre.data.regs rg) :
    ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 2 ^ P.w) ∧
      (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
      Stage1PreExitInv (Pt := Pt) S b ℓ P R p_B T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
        ⟨c_end.data, c_end.touched⟩ := by
  cases And.intro htQ_le (And.intro hKqLen (And.intro htPre (And.intro htREnd
    (And.intro hqREnd (And.intro hQFFit (And.intro hR0Fit (And.intro hR1Fit
      (And.intro hRem0Le hRem1Le))))))))
  obtain ⟨_, hB16, _, _, _, hN16, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, hSI2, _, _, _⟩ := shcrParams_addrs P
  obtain ⟨_, _, _, _, _, _, sPostPre1, _, _, _, _, _, sAdv1, _⟩ :=
    mprimShcrProg1_segments P R p_B
  let k := keyIndQueryKind kq
  have hQFMul : c_L.data.regs mRegQF * (64 * P.n + 720) =
      (64 * P.n + 720) + f_R' * (64 * P.n + 720) := by
    rw [hQF, Nat.succ_mul]; ring
  have hSysEx : ShcrSysInv P c_exit.data := shcrSysInv_of_rExit hSysPre hRelREnd hPrEx
  have h0fR : 0 ≤ f_R' * (64 * P.n + 720) := Nat.zero_le _
  have hTimePP : 32 * c_exit.time + 32 * (42 * P.n + 7000) +
      300 * wordsFor P.w (c_exit.data.regs mRegRLen) ≤ 32 * T_H := by
    unfold shcrTimePot1 at hPot
    have h32 : 32 * c_exit.time + 32 * (42 * P.n + 7000) +
        300 * wordsFor P.w (c_exit.data.regs mRegRLen) ≤ 32 * (T_H - 7) := by linarith
    exact le_trans h32 (Nat.mul_le_mul_left 32 (Nat.sub_le T_H 7))
  have hRLenFitW : c_exit.data.regs mRegRLen + P.w < 2 ^ P.w :=
    rlen_add_w_lt_of_time hLay.w_ge hLay.w_le hB16 (by omega) hTH_fit (by omega)
  have hPkKqLe := packBits_kq_le hLay (by omega : 1 + (BitCodec.encode kq).length ≤ P.n + 1)
  have hQSaveEx : c_exit.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length :=
    (hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQSaveL, mSys], by simp [mRegQSaveL, mSys]⟩)))).trans hQSavePre
  have hSQMemEx : ∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
      c_exit.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj :=
    fun j hj => (hMemEx _ (Or.inr (by rw [hSQB]; omega))).trans (hSQMemPre j hj)
  have hAOutEx : c_exit.data.regs mRegAOut = c_B.data.regs outR :=
    (hPrEx _ (Or.inl ⟨by simp [mRegAOut, mSys], by simp [mRegAOut, mSys]⟩)).trans hAOutPre
  have hARetEx : c_exit.data.regs mRegARet = kSite :=
    (hPrEx _ (Or.inl ⟨by simp [mRegARet, mSys], by simp [mRegARet, mSys]⟩)).trans hARetPre
  have hRegsBEx : ∀ j : Fin r_B, c_exit.data.regs (mEmbB j) = c_B.data.regs j :=
    fun j => (hPrEx _ (Or.inr (Or.inr (Or.inr (by simp [mEmbB]))))).trans (hRegsBPre j)
  have hMemLowEx : ∀ a < 4 * P.bankSz, c_exit.data.mem a = c_B.data.mem a :=
    fun a ha => (hMemEx _ (Or.inl ha)).trans (hMemLowPre a ha)
  rcases exec_segPostPre1 (spec := MPrimGA ℓ Pt) hLay sPostPre1 sAdv1 hpcEx hSysEx
      hQSaveEx (by omega) hSQMemEx ⟨hOB1, hOB2⟩ hRLenFitW hOutEq
      (fun respBits hFalse => (hPostFalse respBits hFalse).1)
      hAOutEx hARetEx hkSite hSiteEq
      (fun r hr => (hPostResp ⟨r, hr⟩).1)
      hRegsBEx hMemLowEx hTimePP with
    ⟨hNil, _⟩ |
    ⟨chBits, hTrue, c_end, hExEnd, htEnd, _, hTcEnd, hPaused2, hSaveLowE, hLowHighE,
      hMemBankE, hMemSQE, hRegsE⟩ |
    ⟨respBits, hFalse, hShortEff, c_out, hExOut, hpcOut, htOut, _, hTcOut, hSysOut,
      hRegsBOut, hMemLowOut, hMemMidOut, hRegsOut⟩
  · exact False.elim (hPostNil hNil)
  · obtain ⟨⟨ch, tail, hDecCh, _⟩, hPausedCert⟩ := hPostTrue chBits hTrue
    rw [hExEnd] at hoEx
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hoEx
    let rem' : Fin 2 → ℕ := Function.update rem k (rem k - 1)
    have hEnd32 : 32 * c_end.time ≤ 32 * T_H := by
      unfold shcrTimePot1 at hPot
      have : 32 * c_end.time ≤ 32 * (T_H - 7) := by linarith
      exact le_trans this (Nat.mul_le_mul_left 32 (Nat.sub_le T_H 7))
    refine ⟨chBits, c_end, hoEx,
      Nat.le_of_mul_le_mul_left hEnd32 (by decide : 0 < 32),
      fun a ha => ?_, ⟨ch, tail, hDecCh⟩, ?_⟩
    · rcases hTcEnd a ha with h1 | h2
      · rcases Finset.mem_union.1 (hTcEx h1) with h1a | h1b
        · exact hTcQ2 a h1a
        · rw [Finset.mem_Ico] at h1b; omega
      · exact h2
    · right; right
      refine ⟨fuel_B, c_mp_rem, W_rem, c_B, ptr, len, outR, outLen, kSite, kq,
        nextB, rem', ⟨c_R_end.data, c_R_end.touched⟩, hkSite, hPaused2, hcMpLe, hWRemLe,
        ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, hSiteEq, ?_,
        hSaveLowE, hLowHighE, hFitsREnd, ?_, ?_, hPausedCert, ?_⟩
      · dsimp only [rem']; rw [update_dec_fin2_zero]; split_ifs <;> omega
      · dsimp only [rem']; rw [update_dec_fin2_one]; split_ifs <;> omega
      · rw [hRegsE _ (by simp [mRegRem0, mSys]),
            hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩))),
            hR0Pre]
        exact (update_dec_fin2_zero rem k).symm
      · rw [hRegsE _ (by simp [mRegRem1, mSys]),
            hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩))),
            hR1Pre]
        exact (update_dec_fin2_one rem k).symm
      · exact (hRegsE _ (by simp [mRegQSaveL, mSys])).trans hQSaveEx
      · intro j hj
        exact (hMemSQE _ ⟨by omega, by rw [hSQB, hSI2]; omega⟩).trans (hSQMemEx j hj)
      · exact (hRegsE _ (by simp [mRegAOut, mSys])).trans hAOutEx
      · exact (hRegsE _ (by simp [mRegARet, mSys])).trans hARetEx
      · intro j
        exact (hRegsE _ (by simp [mEmbB]; omega)).trans (hRegsBEx j)
      · intro i
        exact (hRegsE _ (by simp [mEmbR]; omega)).trans (hRelREnd.regs_eq i)
      · intro j hj
        exact (hMemBankE _ ⟨by omega, by omega⟩).trans (hRelREnd.mem_eq j hj)
      · intro r
        obtain ⟨h1, h2, _, h4, h5, h6, h7, h8⟩ := hPostResp r
        exact ⟨h1, h2, h4, h5, h6, h7, h8, isQueryBoundP_mprim_ki hSimB hQ_mp r⟩
  · obtain ⟨_, hNextLoop1⟩ := hPostFalse respBits hFalse
    rw [hExOut] at hoEx
    let rSub : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } :=
      ⟨if P.n < respBits.length then KeyIndResponse.noneResp
       else decodeOrDefault KeyIndResponse.noneResp respBits, hShortEff⟩
    obtain ⟨_, hNextBEq, htBLtR, htBLeR, hHBR, hCBR, hWBR, hFBR⟩ := hPostResp rSub
    have hRelOut : AdvPhaseInv .shifted P.w P.bankSz (nextB rSub) c_out :=
      hSysOut.toAdvPhaseInv
        (fun j => by rw [hNextBEq]; exact hRegsBOut j)
        (fun a ha => by rw [hNextBEq]; exact hMemLowOut a ha)
    let rem' : Fin 2 → ℕ := Function.update rem k (rem k - 1)
    have hQFOut : c_out.data.regs mRegQF = f_R' := by
      rw [hRegsOut _ (Or.inl (by simp [mRegQF, mSys])),
          hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩))),
          hQFPre]
    have hR0Out : c_out.data.regs mRegRem0 = rem' 0 := by
      rw [hRegsOut _ (Or.inl (by simp [mRegRem0, mSys])),
          hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩))),
          hR0Pre]
      exact (update_dec_fin2_zero rem k).symm
    have hR1Out : c_out.data.regs mRegRem1 = rem' 1 := by
      rw [hRegsOut _ (Or.inl (by simp [mRegRem1, mSys])),
          hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩))),
          hR1Pre]
      exact (update_dec_fin2_one rem k).symm
    have hPotOut : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem P.n
        (nextB rSub) c_out ≤ 32 * (T_H - 7) := by
      unfold shcrTimePot1 at hPot ⊢
      rw [hQFOut, hR0Out, hR1Out]
      have hSubT : T_exec - (nextB rSub).time ≤ T_exec - c_B.time :=
        Nat.sub_le_sub_left (Nat.le_of_lt htBLtR) T_exec
      have hR0EqIf : rem' 0 = (if k = 1 then c_L.data.regs mRegRem0 else c_L.data.regs mRegRem0 - 1) := by
        rw [hR0]; exact update_dec_fin2_zero rem k
      have hR1EqIf : rem' 1 = (if k = 1 then c_L.data.regs mRegRem1 - 1 else c_L.data.regs mRegRem1) := by
        rw [hR1]; exact update_dec_fin2_one rem k
      have hF_eq : c_L.data.regs mRegQF - 1 = f_R' := by rw [hQF, Nat.add_sub_cancel]
      rw [hF_eq] at hDecStep hDecQs
      rw [hR0EqIf, hR1EqIf]
      linarith
    exact ih hcMpLe hWRemLe
      (by dsimp only [rem']; rw [update_dec_fin2_zero]; split_ifs <;> omega)
      (by dsimp only [rem']; rw [update_dec_fin2_one]; split_ifs <;> omega)
      hHBR hCBR hWBR hFBR (isQueryBoundP_mprim_ki hSimB hQ_mp rSub)
      hSysOut hRelOut (by rw [hNextBEq]; exact hpcOut)
      (fun a ha => by
        rcases hTcOut a ha with h1 | h2
        · rcases Finset.mem_union.1 (hTcEx h1) with h1a | h1b
          · exact hTcQ2 a h1a
          · rw [Finset.mem_Ico] at h1b; omega
        · exact h2)
      ⟨hQFOut, by omega⟩
      ⟨hR0Out, by dsimp only [rem']; rw [update_dec_fin2_zero]; split_ifs <;> omega⟩
      ⟨hR1Out, by dsimp only [rem']; rw [update_dec_fin2_one]; split_ifs <;> omega⟩
      hFitsREnd
      (fun i => (hRegsOut _ (Or.inr ⟨by simp [mEmbR], by simp [mEmbR]⟩)).trans
        (hRelREnd.regs_eq i))
      (fun j hj => (hMemMidOut _ (Or.inl ⟨by omega, by omega⟩)).trans
        (hRelREnd.mem_eq j hj))
      hNextLoop1 hPotOut hoEx

private theorem stage1_advLoop_halts_keyInd {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ}
    {useUnif : Bool} {stepMax qPreK qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B}
    (hLay : ShcrLayoutOK P R p_B)
    (h7TH : 7 ≤ T_H)
    (hTH_fit : T_H * (P.w + 1) < P.bankSz)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLen2 : R.tPreK.length = 2)
    (hStepS : useUnif = false →
      ∀ k : Fin 2, stepMax k = max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n)
    {fuel_B c_mp_rem W_rem fuel_R : ℕ} {rem : Fin 2 → ℕ}
    {snapR : RAMSnapshot R.r} {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs R.r r_B)}
    {o : Option (List Bool × RAMCfg (mprimRegs R.r r_B))}
    (ih : Stage1HaltsGoal (Pt := Pt) S b ℓ P R T_H T_exec c_exec W_exec Sp_B S_R
      qCD qRes qFin useUnif stepMax qPreK qPostK p_B fuel_B)
    (hcMpLe : c_mp_rem ≤ c_exec) (hWRemLe : W_rem ≤ W_exec)
    (hRem0Le : rem 0 ≤ keyIndKindCounts b 0) (hRem1Le : rem 1 ≤ keyIndKindCounts b 1)
    (hQ_mp : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B))
      (fun q => q matches .inr (.inl _)) c_mp_rem)
    (hSys : ShcrSysInv P c_L.data)
    (hTcL : ∀ a ∈ c_L.touched, a < 2 ^ P.w)
    (hQF : c_L.data.regs mRegQF = fuel_R) (hQFFit : fuel_R < 2 ^ P.w)
    (hR0 : c_L.data.regs mRegRem0 = rem 0) (hR0Fit : rem 0 < 2 ^ P.w)
    (hR1 : c_L.data.regs mRegRem1 = rem 1) (hR1Fit : rem 1 < 2 ^ P.w)
    (hFitsSnap : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c_L.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c_L.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hLoop1 : RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
      qCD qRes qFin qPreK qPostK P.n (keyIndNIO P.n) S_R pqPrimAnsBudget pqPrimAnsBudget
      (fun _ => True) fuel_R rem snapR)
    (hPot : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem P.n c_B c_L ≤
      32 * (T_H - 7))
    (ho : o ∈ supportAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
      (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L))
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S)
    (nextB : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } → RAMCfg r_B)
    (c_q : RAMCfg (mprimRegs R.r r_B))
    (hkSite : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite] = (c_B.pc, ptr, len, outR, outLen))
    (hSimB : ShcrAdvQSimB Pt S ℓ P p_B T_exec c_B kq nextB)
    (hExQ : ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L =
      ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_q)
    (hpcQ : c_q.pc = qHandler1PC (r_B := r_B) R)
    (htQ : c_q.time ≤ c_L.time + 10)
    (hRelQ : AdvPhaseInv .shifted P.w P.bankSz c_B c_q)
    (hAPtr : c_q.data.regs mRegAPtr = c_B.data.regs ptr)
    (hALen : c_q.data.regs mRegALen = c_B.data.regs len)
    (hAOut : c_q.data.regs mRegAOut = c_B.data.regs outR)
    (hARet : c_q.data.regs mRegARet = kSite)
    (hUnp : unpackWords P.w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
      true :: BitCodec.encode kq)
    (hLenLe : c_B.data.regs len ≤ P.n + 1)
    (hPtrFit : c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len) ≤ 4 * P.bankSz)
    (hTcQ : ∀ a ∈ c_q.touched, a ∈ c_L.touched ∨ a < 4 * P.bankSz)
    (hMemQ : ∀ x, c_q.data.mem x = c_L.data.mem x)
    (hPrQ : ∀ rg, AdvPreservedReg .shifted rg → c_q.data.regs rg = c_L.data.regs rg)
    (hPostResp : ShcrAdvPostResp Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B W_rem c_B ptr len outR outLen kq nextB) :
    ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 2 ^ P.w) ∧
      (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
      Stage1PreExitInv (Pt := Pt) S b ℓ P R p_B T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
        ⟨c_end.data, c_end.touched⟩ := by
  obtain ⟨hB60, hB16, hB11, _, _, hN16, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, hSI2, hAbS, _, _⟩ := shcrParams_addrs P
  obtain ⟨_, _, _, _, sQH1, sPre1, sPostPre1, _, _, _, sSub1, sAb1, sAdv1, _⟩ :=
    mprimShcrProg1_segments P R p_B
  obtain ⟨_, slPre1, _⟩ := rLeaves1_slices (r_B := r_B) R
  obtain ⟨_, hTimeAb, hTime80⟩ := pot1_adv_time hPot
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  rw [hExQ] at ho
  have hSysQ : ShcrSysInv P c_q.data := shcrSysInv_of_advStep hSys hRelQ hPrQ
  obtain ⟨hUnpQ, hALenQ, hAPtrFitQ, hKqLen⟩ :=
    keyIndQuery_unp_and_len hw0 hRelQ hAPtr hALen hUnp hLenLe hPtrFit
  have hQFQ : c_q.data.regs mRegQF = fuel_R := (hPrQ _ advPr_mRegQF).trans hQF
  have hR0Q : c_q.data.regs mRegRem0 = rem 0 := (hPrQ _ advPr_mRegRem0).trans hR0
  have hR1Q : c_q.data.regs mRegRem1 = rem 1 := (hPrQ _ advPr_mRegRem1).trans hR1
  have hTcQ2 : ∀ a ∈ c_q.touched, a < 2 ^ P.w := fun a ha => by
    rcases hTcQ a ha with h1 | h2; exact hTcL a h1; omega
  rcases exec_segQHandler1 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sQH1 hpcQ hSysQ hFitsSnap
      (fun i => (hPrQ _ (advPr_mEmbR i)).trans (hRegsR i))
      (fun j hj => (hMemQ _).trans (hMemR j hj))
      hUnpQ hALenQ hAPtrFitQ (by rw [hQFQ]; exact hQFFit)
      ⟨by rw [hR0Q]; exact hR0Fit, by rw [hR1Q]; exact hR1Fit⟩
      (by omega) with
    ⟨_, c_R0, c_cd, hLoadCD, hFitsCD, hExCD, hpcCD, htCD, _, hTcCD, _, hRelCD,
      hPausedCD, _, _⟩ |
    ⟨_, _, c_ab, hExAb, hpcAb, htAb, _, hTcAb⟩ |
    ⟨hQFPos, hRemPos, c_R0, c_pre, hLoadR0, hFitsR0, hExPre, hpcPre, htPre, _,
      hTcPre, hSysPre, hRelPre, hQFPre, hQSavePre, hSQMemPre, hR0Pre, hR1Pre,
      hMemPre, hRegsPre⟩
  · rw [hExCD] at ho
    have hCDCert : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.chDoneP R.tCD qCD S_R
        pqPrimAnsBudget
        (fun chBits snap' =>
          (∀ a ∈ snap'.touched, a < S_R) ∧
          (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
          RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none qFin
            (keyIndNIO P.n) S_R pqPrimAnsBudget false snap')
        snapR ((shcrWire (keyIndGame S)).cAOut.encode false) := by
      cases fuel_R with
      | zero => exact hLoop1 false (by change 1 ≤ P.n; omega)
      | succ _ => exact hLoop1.1 false (by change 1 ≤ P.n; omega)
    have hTimeCD : 32 * c_cd.time + 314 * R.tCD + 2512 * qCD + 640 ≤ 32 * (T_H - 7) := by
      unfold shcrTimePot1 at hPot
      have := Nat.zero_le (c_L.data.regs mRegQF * (64 * P.n + 720))
      linarith
    exact stage1_cd_halts hLay h7TH hSR_lt hSR_fit hLoadCD hFitsCD hRelCD hpcCD
      hPausedCD
      (fun a ha => by rcases hTcCD a ha with h1 | h2; exact hTcQ2 a h1; exact h2)
      hTimeCD hCDCert ho
  · rw [hExAb] at ho
    obtain ⟨out, c_end, h1, h2, h3, h4, h5⟩ := shcr_abort_halts_close hLay sAb1 hpcAb (by omega)
      (fun a ha => by rcases hTcAb a ha with h1 | h2; exact hTcQ2 a h1; exact h2) ho
    exact ⟨out, c_end, h1, h2, h3, h4, Or.inl h5⟩
  · rw [hExPre] at ho
    let k := keyIndQueryKind kq
    obtain ⟨f_R', rfl⟩ : ∃ f_R', fuel_R = f_R' + 1 := ⟨fuel_R - 1, by rw [← hQFQ]; omega⟩
    have hkPos : 0 < rem k := shcr_fin2_rem_pos hR0Q hR1Q hRemPos
    have hPhasePre := hLoop1.2 kq k rfl hkPos hKqLen
    have hRunPre := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR0
      (fun _ _ hp => hp.1) hPhasePre
    obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR0
    let tGq := stepFuel P.w R.tPre R.tPreK (keyIndGame S) kq
    obtain ⟨htGqU0, htGqS0⟩ := stepFuel_bounds_2 R.tPre R.tPreK P.w P.n hLen2 kq hKqLen
    have hRemPosQ : 1 ≤ (if k = 1 then c_L.data.regs mRegRem1 else c_L.data.regs mRegRem0) := by
      rw [← hPrQ _ advPr_mRegRem0, ← hPrQ _ advPr_mRegRem1]; exact hRemPos
    have hDecStep := remSteps2_dec (useUnif := useUnif) (tUnif := max R.tPre R.tPost)
      (stepMax := stepMax) (remQF := c_L.data.regs mRegQF)
      (r0 := c_L.data.regs mRegRem0) (r1 := c_L.data.regs mRegRem1)
      (tGq := tGq) (k := k) (by rw [← hPrQ _ advPr_mRegQF]; exact hQFPos) hRemPosQ
      (fun _ => le_trans htGqU0 (Nat.le_max_left _ _))
      (fun hF => by
        rw [hStepS hF k]
        exact le_trans htGqS0 (Nat.add_le_add_right (Nat.le_max_left _ _) _))
    have hDecQs := remQs2_dec (useUnif := useUnif) (qKind := qPreK)
      (remQF := c_L.data.regs mRegQF) (r0 := c_L.data.regs mRegRem0)
      (r1 := c_L.data.regs mRegRem1) (k := k)
      (by rw [← hPrQ _ advPr_mRegQF]; exact hQFPos) hRemPosQ
    have hQFMul : c_L.data.regs mRegQF * (64 * P.n + 720) =
        (64 * P.n + 720) + f_R' * (64 * P.n + 720) := by
      rw [hQF, Nat.succ_mul]; ring
    have hTimePre : 32 * c_pre.time + 314 * tGq + 2512 * qPreK k + 640 ≤ 32 * (T_H - 7) := by
      unfold shcrTimePot1 at hPot
      have := Nat.zero_le (f_R' * (64 * P.n + 720))
      linarith
    have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
    rcases rPhase_halts_sim_mp1 (rModeSpec_primOnly ℓ Pt) hw8 hBanks7 hSR_fit
        (Nat.sub_le T_H 7) hLay.leaves1_le slPre1 sPre1 sSub1 hRunPre hFitsR0 hRelPre
        (by rw [hpcPre, hpcR0, Nat.add_zero])
        (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTimePre) o ho with
      ⟨out_R, c_R_end, c_exit, hoEx, hpcEx, _, _, htREnd, hqREnd,
        ⟨_, hPostOut⟩, hFitsREnd, hRelREnd, hOutEq, hOB1, hOB2, htEx2, _,
        hTcEx, hMemEx, hPrEx, _⟩ |
      ⟨c_ab, hoAb, hpcAb, htAb, _, hTcAb, _, _⟩
    · rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero] at htEx2
      change c_R_end.time ≤ tGq at htREnd
      exact stage1_advLoop_halts_postPre hLay hTH_fit ih hcMpLe hWRemLe hRem0Le hRem1Le
        hQ_mp hQF hQFFit hR0 hR0Fit hR1 hR1Fit hPot
        ptr len outR outLen kSite kq nextB hkSite hSiteEq hSimB
        c_q.time htQ hKqLen
        (fun a ha => by rcases hTcPre a ha with h1 | h2; exact hTcQ2 a h1; exact h2)
        ((hRegsPre _ (Or.inl (by simp [mRegAOut, mSys]))).trans hAOut)
        ((hRegsPre _ (Or.inl (by simp [mRegARet, mSys]))).trans hARet)
        (fun j => (hRegsPre _ (Or.inr (by simp [mEmbB]))).trans (hRelQ.regs_eq j))
        (fun a ha => (hMemPre _ (Or.inl ha)).trans (hRelQ.mem_low a ha))
        htPre hSysPre
        (by rw [hQFPre, hQFQ, Nat.add_sub_cancel])
        hQSavePre hSQMemPre
        (by rw [hR0Pre, hR0Q])
        (by rw [hR1Pre, hR1Q])
        hDecStep hDecQs hPostResp
        hoEx hpcEx htREnd hqREnd
        (fun hNil => by rw [hNil] at hPostOut; exact hPostOut)
        (fun chBits hTrue => by rw [hTrue] at hPostOut; exact hPostOut)
        (fun respBits hFalse => by rw [hFalse] at hPostOut; exact hPostOut)
        hFitsREnd hRelREnd hOutEq hOB1 hOB2 htEx2
        hTcEx hMemEx hPrEx
    · obtain ⟨out, c_end, h1, h2, h3, h4, h5⟩ := shcr_abort_halts_close hLay sAb1 hpcAb (by omega)
        (fun a ha => by
          rcases Finset.mem_union.1 (hTcAb ha) with h1 | h2
          · rcases hTcPre a h1 with h1a | h1b; exact hTcQ2 a h1a; exact h1b
          · rw [Finset.mem_Ico] at h2; omega) hoAb
      exact ⟨out, c_end, h1, h2, h3, h4, Or.inl h5⟩

private theorem stage1_advLoop_halts {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ}
    {useUnif : Bool} {stepMax qPreK qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B}
    (hLay : ShcrLayoutOK P R p_B)
    (hNE_MP : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hP_n : P.n ≥ 2)
    (h7TH : 7 ≤ T_H)
    (hTH_fit : T_H * (P.w + 1) < P.bankSz)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLen2 : R.tPreK.length = 2)
    (hStepS : useUnif = false →
      ∀ k : Fin 2, stepMax k = max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n) :
    ∀ fuel_B, Stage1HaltsGoal (Pt := Pt) S b ℓ P R T_H T_exec c_exec W_exec Sp_B S_R
      qCD qRes qFin useUnif stepMax qPreK qPostK p_B fuel_B := by
  intro fuel_B
  induction fuel_B with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ hHaltsB
      exact False.elim hHaltsB
  | succ fuel_B ih =>
      intro c_mp_rem W_rem fuel_R rem snapR c_B c_L o
        hcMpLe hWRemLe hRem0Le hRem1Le
        hHaltsB hCanonB hWordsB hFitsB hQ_mp hSys hRelB hpcL hTcL
        ⟨hQF, hQFFit⟩ ⟨hR0, hR0Fit⟩ ⟨hR1, hR1Fit⟩
        hFitsSnap hRegsR hMemR hLoop1 hPot ho
      obtain ⟨hB60, hB16, hB11, _, _, hN16, _⟩ := hLay.bounds
      obtain ⟨_, _, _, _, _, _, hAbS, _, _⟩ := shcrParams_addrs P
      obtain ⟨_, _, _, _, _, _, _, sHH1, _, _, _, sAb1, sAdv1, _⟩ :=
        mprimShcrProg1_segments P R p_B
      obtain ⟨hTimeAdv, hTimeAb, hTime80⟩ := pot1_adv_time hPot
      rcases advStep_classify (advModeWire_shifted ℓ Pt) hLay.w_ge hB16
          (by omega) hP_n hLay.p_B_fit hNE_MP sAdv1 hHaltsB hCanonB hWordsB hFitsB hRelB hpcL
          (by simpa using hTimeAdv) with
        ⟨c_B', c_L', hHB', hCB', hWB', hFB', hExB, hExL, hRel', hpc', ⟨htBLt, htBLe⟩, htL,
          _, hTc', hMOut, hPr, _⟩ |
        ⟨s, nextB, nextL, hSimB, hSimL, hBr⟩ |
        ⟨_, _, c_ab, _, _, hExAb, hpcAb, htAb, _, hTcAb, _, _⟩ |
        ⟨mpq, nextB, nextL, _, hSimB, hSimL, hBr⟩ |
        ⟨ptr, len, outR, outLen, kSite, kq, nextB, c_q, hkSite, hSiteEq, _, hSimB, hExQ, hpcQ,
          htQ, _, hRelQ, hAPtr, hALen, hAOut, hARet, hUnp, hLenLe, hPtrFit, hTcQ, hMemQ,
          hPrQ, _, hPostResp⟩ |
        ⟨bOut, remOut, _, c_h, _, hExH, hpcH, ⟨htH, _, _⟩, _, hRelH, hPtrLt, hUnpH, hTcH, hMemH,
          hPrH, _⟩
      · rw [hExL] at ho
        have hQ' : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)))
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B'))
            (fun q => q matches .inr (.inl _)) c_mp_rem := by rwa [← hExB]
        exact ih hcMpLe hWRemLe hRem0Le hRem1Le hHB' hCB' hWB' hFB' hQ'
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          (fun a ha => by rcases hTc' a ha with h1 | h2; exact hTcL a h1; omega)
          ⟨(hPr _ advPr_mRegQF).trans hQF, hQFFit⟩
          ⟨(hPr _ advPr_mRegRem0).trans hR0, hR0Fit⟩
          ⟨(hPr _ advPr_mRegRem1).trans hR1, hR1Fit⟩
          hFitsSnap
          (fun i => (hPr _ (advPr_mEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _ (by omega)).trans (hMemR j hj))
          hLoop1
          (pot1_det hPot htBLe (Nat.le_of_lt htBLt) (le_of_eq htL)
            (hPr _ advPr_mRegQF) (hPr _ advPr_mRegRem0) (hPr _ advPr_mRegRem1))
          ho
      · simp only [supportAnsAt, hSimL, support_bind, Set.mem_iUnion] at ho
        obtain ⟨v, _, hoV⟩ := ho
        obtain ⟨hHB', hCB', hWB', hFB', hRel', hpc', ⟨htBLt, htBLe⟩, htL, _,
          hTc', hMOut, hPr, _⟩ := hBr v
        exact ih hcMpLe hWRemLe hRem0Le hRem1Le
          hHB' hCB' hWB' hFB' (isQueryBoundP_mprim_rand hSimB hQ_mp v)
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          (by rw [hTc']; exact hTcL)
          ⟨(hPr _ advPr_mRegQF).trans hQF, hQFFit⟩
          ⟨(hPr _ advPr_mRegRem0).trans hR0, hR0Fit⟩
          ⟨(hPr _ advPr_mRegRem1).trans hR1, hR1Fit⟩
          hFitsSnap
          (fun i => (hPr _ (advPr_mEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _).trans (hMemR j hj))
          hLoop1
          (pot1_det hPot htBLe (Nat.le_of_lt htBLt) (le_of_eq htL)
            (hPr _ advPr_mRegQF) (hPr _ advPr_mRegRem0) (hPr _ advPr_mRegRem1))
          hoV
      · rw [hExAb] at ho
        obtain ⟨out, c_end, h1, h2, h3, h4, h5⟩ := shcr_abort_halts_close hLay sAb1 hpcAb (by omega)
          (fun a ha => by rcases hTcAb a ha with h1 | h2; exact hTcL a h1; exact h2) ho
        exact ⟨out, c_end, h1, h2, h3, h4, Or.inl h5⟩
      · simp only [supportAnsAt, hSimL, support_bind, Set.mem_iUnion] at ho
        obtain ⟨ans, _, hoA⟩ := ho
        obtain ⟨hMpPos, hQNext⟩ := isQueryBoundP_mprim_mp hSimB hQ_mp
        obtain ⟨hWLe, hHB', hCB', hWB', hFB', hRel', hpc', ⟨htBLt, htBLe⟩, htL, _,
          hTc', hMOut, hPr, _⟩ := hBr ans
        exact ih (by omega) (by omega) hRem0Le hRem1Le
          hHB' hCB' hWB' hFB' (hQNext ⟨ans.1, ans.2⟩)
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          (fun a ha => by rcases hTc' a ha with h1 | h2; exact hTcL a h1; exact h2)
          ⟨(hPr _ advPr_mRegQF).trans hQF, hQFFit⟩
          ⟨(hPr _ advPr_mRegRem0).trans hR0, hR0Fit⟩
          ⟨(hPr _ advPr_mRegRem1).trans hR1, hR1Fit⟩
          hFitsSnap
          (fun i => (hPr _ (advPr_mEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _ ⟨by omega, by omega⟩).trans (hMemR j hj))
          hLoop1
          (pot1_mp hPot hMpPos hWLe htBLe (Nat.le_of_lt htBLt) (by simpa using htL)
            (hPr _ advPr_mRegQF) (hPr _ advPr_mRegRem0) (hPr _ advPr_mRegRem1))
          hoA
      · exact stage1_advLoop_halts_keyInd hLay h7TH hTH_fit hSR_lt hSR_fit hLen2 hStepS
          ih hcMpLe hWRemLe hRem0Le hRem1Le hQ_mp hSys hTcL
          hQF hQFFit hR0 hR0Fit hR1 hR1Fit hFitsSnap hRegsR hMemR hLoop1 hPot ho
          ptr len outR outLen kSite kq nextB c_q hkSite hSiteEq hSimB hExQ hpcQ htQ
          hRelQ hAPtr hALen hAOut hARet hUnp hLenLe hPtrFit hTcQ hMemQ hPrQ hPostResp
      · rw [hExH] at ho
        have hSysH : ShcrSysInv P c_h.data := shcrSysInv_of_advStep hSys hRelH hPrH
        obtain ⟨c_R0, c_cd, hLoadCD, hFitsCD, hExCD, hpcCD, htCD, _, hTcCD,
          _, hRelCD, hPausedCD, _⟩ :=
          exec_segHHandler1 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sHH1 hpcH hSysH hFitsSnap
            (fun i => (hPrH _ (advPr_mEmbR i)).trans (hRegsR i))
            (fun j hj => (hMemH _).trans (hMemR j hj))
            hPtrLt hUnpH (by omega)
        rw [hExCD] at ho
        have hCDCert : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.chDoneP R.tCD qCD S_R
            pqPrimAnsBudget
            (fun chBits snap' =>
              (∀ a ∈ snap'.touched, a < S_R) ∧
              (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
              RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none qFin
                (keyIndNIO P.n) S_R pqPrimAnsBudget bOut snap')
            snapR ((shcrWire (keyIndGame S)).cAOut.encode bOut) := by
          cases fuel_R with
          | zero => exact hLoop1 bOut (by cases bOut <;> (change 1 ≤ P.n; omega))
          | succ _ => exact hLoop1.1 bOut (by cases bOut <;> (change 1 ≤ P.n; omega))
        have hTimeCD : 32 * c_cd.time + 314 * R.tCD + 2512 * qCD + 640 ≤ 32 * (T_H - 7) := by
          unfold shcrTimePot1 at hPot
          have := Nat.zero_le (c_L.data.regs mRegQF * (64 * P.n + 720))
          linarith
        exact stage1_cd_halts hLay h7TH hSR_lt hSR_fit hLoadCD hFitsCD hRelCD hpcCD
          hPausedCD
          (fun a ha => by rcases hTcCD a ha with h1 | h2; { rw [hTcH] at h1; exact hTcL a h1 }; exact h2)
          hTimeCD hCDCert ho

/-- **Complete §3 worst-case `RAMPhaseHaltsStepAt` chain (`Sp = 2 ^ w`)** for Stage 1 and Stage 2! -/
theorem stage12_halts {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {ℓ : ℕ}
    (hPt512 : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (w n T_ki T_exec cAdvK c_exec W_exec : ℕ)
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hW : RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki (keyIndNIO n)) (keyIndNIO n))
    (hSlack : T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki)
    (g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    {r_B : ℕ} (p_B : RAMProgram r_B) (dBOut : Bool) (Sp_B : ℕ)
    (hpBLt : p_B.length < 2 ^ w)
    (hQ_mp : IsQueryBoundP g_B (fun q => q matches .inr (.inl _)) c_exec)
    (hHaltB : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec (b.q_total + c_exec) Sp_B
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_B) (BitCodec.encode ()))
    (hCanonB : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
      (RAMSnapshot.empty r_B) (BitCodec.encode ()))
    (hWordsB : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec W_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
      (RAMSnapshot.empty r_B) (BitCodec.encode ()))
    (hEqB : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
      (evalOracleRAM w RAMMacros.none p_B dBOut T_exec ()) g_B)
    {D_ki : ℕ} (R : TwoStageRAMTransducer) (hDki : D_ki ≤ 2 ^ 38)
    (hRed : RAMRed2ForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S)) R
      (fun _ => True) (KeyIndAdvOK S b)) :
    let T_H := pqxdhTimeH S b b.q_ro T_ki (keyIndNIO n)
    let P := mkShcrParams S b w n (primQueryBudget S b) cAdvK
    ∃ Sp : ℕ, ∀ x₁ : Bytes × Bytes, (BitCodec.encode x₁).length ≤ ramWireMin →
      RAMPhaseHaltsStepAt (MPrimGA ℓ Pt) w (mprimShcrProg1 P R p_B) T_H
        (primQueryBudget S b + cAdvK + cAdvK) Sp (mprimAnsBudget ℓ) (fun _ => True)
        (fun out σ =>
          (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
          ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
            RAMPhaseHaltsStepAt (MPrimGA ℓ Pt) w (mprimShcrProg2 P R p_B) T_H
              (primQueryBudget S b + cAdvK + cAdvK) Sp (mprimAnsBudget ℓ) (fun _ => True)
              (fun out' _ => ∃ y rem, BitCodec.decode (α := Bytes) out' = some (y, rem))
              σ (BitCodec.encode x₂))
        (RAMSnapshot.empty _) (BitCodec.encode x₁) := by
  dsimp only
  set nIO := keyIndNIO n
  set T_H := pqxdhTimeH S b b.q_ro T_ki nIO
  set P := mkShcrParams S b w n (primQueryBudget S b) cAdvK
  have hPW : P.w = w := rfl
  have hPN : P.n = n := rfl
  obtain ⟨kPt, hkPtLe, hkPtEq⟩ := hPt512
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkPtEq p).le.trans hkPtLe
  have hNE_MP := mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr
  obtain ⟨_, _, hAddrW1⟩ := widthOK_bounds hw hW
  obtain ⟨T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
    hTu, hTs, _, _, hTimeU, hKindB, hChainH⟩ := hRed.res.budgetAndChain
  let S_R := min T_unif T_split + nIO + 2
  have hSR1_le_addr : S_R + 1 ≤ pqxdhAddrBudget S b T_ki nIO :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.minT_add_nIO_le_pqxdhAddrBudget S b (Nat.le_add_right _ _) hTu hTs
  have hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (w + 1) hSR1_le_addr) hAddrW1
  have hSR_lt : S_R < P.bankSz := by
    have : S_R < (S_R + 1) * (P.w + 1) :=
      calc S_R < S_R + 1 := Nat.lt_succ_self _
        _ ≤ (S_R + 1) * (P.w + 1) := Nat.le_mul_of_pos_right _ (by have := hw.1; omega)
    exact lt_trans this hSR_fit
  have hTH_fit : T_H * (P.w + 1) < P.bankSz :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (w + 1) (Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhTimeH_le_addrBudget S b (Nat.le_add_right _ _) T_ki nIO))
      hAddrW1
  have hDesc := hRed.res.desc
  have hDescUnf : R.descBits = ramProgramBits R.initP + ramProgramBits R.handlePreP +
      ramProgramBits R.chDoneP + ramProgramBits R.resumeP + ramProgramBits R.handlePostP +
      ramProgramBits R.finishP := rfl
  have hRLen_le : ∀ p_R : RAMProgram R.r, p_R.length ≤ ramProgramBits p_R := fun p_R => by
    have := prog_length_le_bits p_R; unfold ramProgramBits; omega
  have hLay : ShcrLayoutOK P R p_B :=
    { w_ge := hw.1
      w_le := hw.2
      n_min := hnMin
      n_max := hnMax
      p_B_fit := hpBLt
      leaves1_le := by
        dsimp [rLeaves1, rPhaseDispLeaves]
        simp only [List.length_append, List.length_map]
        have := rQuerySitesAux_length_le 0 R.initP
        have := rQuerySitesAux_length_le 0 R.handlePreP
        have := rQuerySitesAux_length_le 0 R.chDoneP
        have := hRLen_le R.initP
        have := hRLen_le R.handlePreP
        have := hRLen_le R.chDoneP
        omega
      leaves2_le := by
        dsimp [rLeaves2, rPhaseDispLeaves]
        simp only [List.length_append, List.length_map]
        have := rQuerySitesAux_length_le 0 R.resumeP
        have := rQuerySitesAux_length_le 0 R.handlePostP
        have := rQuerySitesAux_length_le 0 R.finishP
        have := hRLen_le R.resumeP
        have := hRLen_le R.handlePostP
        have := hRLen_le R.finishP
        omega }
  obtain ⟨hB60, hB16, _, _, _, hN16, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, _, _, hAbS, _, _⟩ := shcrParams_addrs P
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  obtain ⟨c_B0, hLoadB0, hRunB0⟩ := hHaltB
  have hCanonB0 := hCanonB c_B0 hLoadB0
  have hWordsB0 := hWordsB c_B0 hLoadB0
  have hFitsB0 := ramDataFits_ramLoad (ramDataFits_empty w r_B) hLoadB0
  have hQ_mp0 := ramExec_isQueryBoundP_mprim_of_eqOnAnsAt hLoadB0 hQ_mp hEqB
  obtain ⟨hpcB0, htB0, _⟩ := ramLoad_zero_fields hLoadB0
  have hcB0_mem : ∀ a, c_B0.data.mem a = 0 := by
    intro a
    unfold ramLoad at hLoadB0; dsimp only [RAMSnapshot.empty, RAMData.zero] at hLoadB0
    split_ifs at hLoadB0
    cases hLoadB0
    have hUnit : BitCodec.encode (() : Unit) = [] := rfl
    dsimp only
    rw [hUnit, packBits_nil]
    by_cases ha0 : a = 0
    · subst ha0; simp [writeWords_cons, writeWords_nil]
    · exact writeWords_out _ 0 [0] a (Or.inr (by simp; omega))
  have hcB0_regs : ∀ j : Fin r_B, c_B0.data.regs j = 0 := by
    intro j
    unfold ramLoad at hLoadB0; dsimp only [RAMSnapshot.empty, RAMData.zero] at hLoadB0
    split_ifs at hLoadB0; cases hLoadB0; rfl
  refine ⟨2 ^ w, fun x₁ hx₁ => ?_⟩
  obtain ⟨c_L0, hLoadL0, _, _, _, hTcL0⟩ :=
    ramLoad_some_of_le_wireMin hLay (RAMSnapshot.empty (mprimRegs R.r r_B)) hx₁
  have hFitsL0 := ramDataFits_ramLoad (ramDataFits_empty w (mprimRegs R.r r_B)) hLoadL0
  refine ramPhaseHaltsStepAt_true_of_ramExec hNE_MP hLoadL0 fun o ho₀ => ?_
  have hSupMem := supportAnsAt_subset_support (mprimAnsBudget ℓ) _ ho₀
  suffices hCore : ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 2 ^ P.w) ∧
      (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
      Stage1PreExitInv (Pt := Pt) S b ℓ P R p_B T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
        ⟨c_end.data, c_end.touched⟩ by
    obtain ⟨out, c_end, rfl, htE, hTcE, hDecE, hInvE⟩ := hCore
    have hQE := halts_queries_le_1 P R p_B hLoadL0 hSupMem
    have hFitsEnd := ramDataFits_ramRunWithin hFitsL0 hSupMem
    exact ⟨out, c_end, rfl, htE, by dsimp [P, mkShcrParams] at hQE; omega, hTcE,
      hDecE, stage2_halts_of_exitInv rfl hLay hNE_MP hSlack hTu hTs hTimeU hKindB
        hSR_lt hSR_fit hFitsEnd hTcE hInvE⟩
  obtain ⟨sBoot1, sPreI1, sInit1, sPostInit1, _, _, _, _, _, _, sSub1, sAb1, _, _⟩ :=
    mprimShcrProg1_segments P R p_B
  obtain ⟨slInit1, _, _⟩ := rLeaves1_slices (r_B := r_B) R
  have hQF_le_qtot : P.qf ≤ b.q_total := Nat.min_le_left _ _
  have hC0_le : P.c0 ≤ keyIndKindCounts b 0 := Nat.min_le_left _ _
  have hC1_le : P.c1 ≤ keyIndKindCounts b 1 := Nat.min_le_left _ _
  have hBud0 := shcr_entry_budget S b b.q_ro T_ki T_exec c_exec W_exec P.w P.n
    R T_unif T_split qInit qCD qRes qFin qPreK qPostK hnMin hnMax
    hSlack hTu hTs hTimeU hKindB
    (tBoot := 11000) (cMp0 := c_exec) (qf0 := P.qf) (r00 := P.c0) (r10 := P.c1)
    (by decide) le_rfl hQF_le_qtot hC0_le hC1_le
  have h7TH : 7 ≤ T_H := hBud0.1
  have hBud1 := hBud0.2.1
  set useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro)
  set stepMax : Fin 2 → ℕ :=
    if useUnif then fun _ => max R.tPre R.tPost
    else fun k => max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n
  change 32 * 11000 + 314 * R.tInit + 2512 * qInit + 32 +
    32 * (T_exec + 36 * c_exec + 12 * W_exec) +
    32 * (P.qf * (64 * P.n + 720)) +
    314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax P.qf P.c0 P.c1 + R.tCD) +
    2512 * (remQs2 useUnif qPreK P.qf P.c0 P.c1 + qCD) +
    32 * (22 * P.n + 8000) + 640 ≤ 32 * (T_H - 7) at hBud1
  have h0qf1 : 0 ≤ P.qf * (64 * P.n + 720) := Nat.zero_le _
  have h11000_TH : 11000 ≤ T_H := by
    have h32 : 32 * 11000 ≤ 32 * (T_H - 7) := by linarith
    exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
  obtain ⟨c_R0, c_init, hLoadR0, hFitsR0, hExBoot, hpcInit, htInit, _, hTcInit,
    hSysInit, hRelInit, _, _, hQFInit, hR0Init, hR1Init, _, hEmbBInit, hMemLowInit⟩ :=
    exec_segBoot1_preInit1 (spec := MPrimGA ℓ Pt) hLay hx₁ hLoadL0 sBoot1 sPreI1 h11000_TH
  rw [hPW] at hExBoot
  rw [hExBoot] at ho₀
  have hx₁_nIO : ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ nIO := by
    change (BitCodec.encode x₁).length ≤ n + 2 ^ 18
    have : ramWireMin = 65536 := rfl; omega
  have hPhaseInit := hChainH x₁ hx₁_nIO
  have hRunInit := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR0
    (fun _ _ hp => hp.1) hPhaseInit
  obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR0
  have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
  have hTimeInit : 32 * c_init.time + 314 * R.tInit + 2512 * qInit + 640 ≤ 32 * (T_H - 7) := by
    linarith
  rcases rPhase_halts_sim_mp1 (rModeSpec_primOnly ℓ Pt) hw8 hBanks7 hSR_fit
      (Nat.sub_le T_H 7) hLay.leaves1_le slInit1 sInit1 sSub1 hRunInit hFitsR0 hRelInit
      (by rw [hpcInit, hpcR0, Nat.add_zero])
      (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTimeInit) o ho₀ with
    ⟨_, c_R_initEnd, c_ex0, hoEx0, hpcEx0, _, _, htREnd0, hqREnd0,
      ⟨_, _, hLoop0⟩, hFitsREnd0, hRelREnd0, _, _, _, htEx20, _,
      hTcEx0, hMemEx0, hPrEx0, _⟩ |
    ⟨c_ab, hoAb, hpcAb, htAb, _, hTcAb, _, _⟩
  · rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero] at htEx20
    let c_adv0 : RAMCfg (mprimRegs R.r r_B) :=
      ⟨advBase1PC (r_B := r_B) R, c_ex0.data, c_ex0.time + 1, c_ex0.queries, c_ex0.touched⟩
    have hpJmp : (mprimShcrProg1 P R p_B)[c_ex0.pc]? = some (.jump (advBase1PC (r_B := r_B) R)) := by
      rw [hpcEx0]; exact sPostInit1 0 (by simp)
    have htJmp : c_ex0.time + 1 ≤ T_H := by
      have h32 : 32 * (c_ex0.time + 1) ≤ 32 * (T_H - 7) := by linarith
      exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
    have hsJmp : ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_ex0 =
        ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_adv0 :=
      exec_jump c_ex0 hpJmp htJmp
    rw [hsJmp] at hoEx0
    have hSysEx0 : ShcrSysInv P c_ex0.data := shcrSysInv_of_rExit hSysInit hRelREnd0 hPrEx0
    have hSysAdv0 : ShcrSysInv P c_adv0.data := hSysEx0
    have hRelAdv0 : AdvPhaseInv .shifted P.w P.bankSz c_B0 c_adv0 :=
      hSysAdv0.toAdvPhaseInv
        (fun j => ((hPrEx0 _ (Or.inr (Or.inr (Or.inr (by simp [mEmbB]))))).trans
          (hEmbBInit j)).trans (hcB0_regs j).symm)
        (fun a ha => ((hMemEx0 _ (Or.inl ha)).trans (hMemLowInit a ha)).trans (hcB0_mem a).symm)
    let rem0 : Fin 2 → ℕ := fun k => if k = 1 then P.c1 else P.c0
    have hQFAdv0 : c_adv0.data.regs mRegQF = P.qf :=
      (hPrEx0 _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩)))).trans hQFInit
    have hR0Adv0 : c_adv0.data.regs mRegRem0 = rem0 0 :=
      (hPrEx0 _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩)))).trans hR0Init
    have hR1Adv0 : c_adv0.data.regs mRegRem1 = rem0 1 :=
      (hPrEx0 _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩)))).trans hR1Init
    have hPot0 : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_exec W_exec P.n c_B0 c_adv0 ≤
        32 * (T_H - 7) := by
      unfold shcrTimePot1
      rw [hQFAdv0, hR0Adv0, hR1Adv0, htB0, Nat.sub_zero]
      dsimp only [c_adv0, rem0]
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
      linarith
    have hLoopAdv0 := ramStage1LoopHaltsByKind_mono (f₁ := P.qf) (rm₁ := rem0) hQF_le_qtot
      (fun k => by
        rcases fin2_eq_zero_or_one k with rfl | rfl
        · exact hC0_le
        · exact hC1_le)
      hLoop0
    exact stage1_advLoop_halts hLay hNE_MP (by omega) h7TH hTH_fit hSR_lt hSR_fit hKindB.1
      (fun hF k => by dsimp [stepMax]; rw [hF]; rfl)
      T_exec le_rfl le_rfl hC0_le hC1_le
      hRunB0 hCanonB0 hWordsB0 hFitsB0 hQ_mp0
      hSysAdv0 hRelAdv0 (by rw [hpcB0, Nat.add_zero])
      (fun a ha => by
        rcases Finset.mem_union.1 (hTcEx0 ha) with h1 | h2
        · exact hTcInit a h1
        · rw [Finset.mem_Ico] at h2; omega)
      ⟨hQFAdv0, by dsimp [MPrimShcrParams.qf]; omega⟩
      ⟨hR0Adv0, by dsimp [rem0, MPrimShcrParams.c0]; simp⟩
      ⟨hR1Adv0, by dsimp [rem0, MPrimShcrParams.c1]; omega⟩
      hFitsREnd0
      (fun i => hRelREnd0.regs_eq i)
      (fun j hj => hRelREnd0.mem_eq j hj)
      hLoopAdv0 hPot0 hoEx0
  · obtain ⟨out, c_end, h1, h2, h3, h4, h5⟩ := shcr_abort_halts_close hLay sAb1 hpcAb (by omega)
      (fun a ha => by
        rcases Finset.mem_union.1 (hTcAb ha) with h1 | h2
        · exact hTcInit a h1
        · rw [Finset.mem_Ico] at h2; omega) hoAb
    exact ⟨out, c_end, h1, h2, h3, h4, Or.inl h5⟩

/-! ## §4. Honest-Oracle Coupling (`ShcrRelMach`, `hStage1Mach`, `hStage2Mach`) & `shcrMPrimExecSound` -/

/-! ### §4A. `IsQueryBoundP` Continuation / `min` Helpers & `.primOnly` Honest Phase Simulation -/

private theorem mkShcrParams_exact {S : Setup} {b : QueryBudget}
    {w n T_ki cAdvK c_exec : ℕ}
    (hw : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki (keyIndNIO n)) (keyIndNIO n))
    (hcExecLeT : c_exec ≤ T_ki)
    (hcLe : c_exec ≤ cAdvK) :
    let P := mkShcrParams S b w n (primQueryBudget S b) cAdvK
    pqxdhAddrBudget S b T_ki (keyIndNIO n) < 2 ^ w - 1 ∧
    P.qf = b.q_total ∧
    P.c0 = keyIndKindCounts b 0 ∧
    P.c1 = keyIndKindCounts b 1 ∧
    c_exec ≤ P.cap1 := by
  dsimp only
  have hw64 := hw.1
  obtain ⟨hPow16, _, hAddrW1⟩ := widthOK_bounds hw hW
  set nIO := keyIndNIO n
  have hOvPos : 1 ≤ (b.q_total + 1) * (nIO + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hQtotLeOv : b.q_total ≤ (b.q_total + 1) * (nIO + 1) := by
    calc b.q_total ≤ b.q_total + 1 := Nat.le_succ _
      _ ≤ (b.q_total + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hOvLeAddr : (b.q_total + 1) * (nIO + 1) ≤ pqxdhAddrBudget S b T_ki nIO := by
    unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only; omega
  have hTkiLeAddr : T_ki ≤ pqxdhAddrBudget S b T_ki nIO := by
    unfold pqxdhAddrBudget pqxdhTimeH; dsimp only; omega
  have hAddrPos : 0 < pqxdhAddrBudget S b T_ki nIO := by omega
  have hAddrLtBank : pqxdhAddrBudget S b T_ki nIO < 2 ^ (w - 4) := by
    have : pqxdhAddrBudget S b T_ki nIO < pqxdhAddrBudget S b T_ki nIO * (w + 1) :=
      (Nat.lt_mul_iff_one_lt_right hAddrPos).2 (by omega)
    omega
  have hAddrLtW1 : pqxdhAddrBudget S b T_ki nIO < 2 ^ w - 1 := by omega
  have hQtotLt : b.q_total < 2 ^ w - 1 := by omega
  have hC0Le : keyIndKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have hC1Le : keyIndKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  refine ⟨hAddrLtW1, ?_, ?_, ?_, ?_⟩
  · dsimp [MPrimShcrParams.qf, mkShcrParams]; omega
  · dsimp [MPrimShcrParams.c0, mkShcrParams]; omega
  · dsimp [MPrimShcrParams.c1, mkShcrParams]; omega
  · dsimp [MPrimShcrParams.cap1, mkShcrParams]; omega

private theorem isQueryBoundP_min_local {ι : Type} {spec : OracleSpec ι} {α : Type}
    (X : OracleComp spec α) {Pred : ι → Prop} [DecidablePred Pred] {m₁ m₂ : ℕ}
    (h₁ : IsQueryBoundP X Pred m₁) (h₂ : IsQueryBoundP X Pred m₂) :
    IsQueryBoundP X Pred (min m₁ m₂) := by
  induction X using OracleComp.inductionOn generalizing m₁ m₂ with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
      by_cases hq : Pred q
      · simp only [hq, ↓reduceIte, not_true_eq_false, false_or] at h₁ h₂ ⊢
        refine ⟨by omega, fun u => ?_⟩
        have hSub : min m₁ m₂ - 1 = min (m₁ - 1) (m₂ - 1) := by omega
        rw [hSub]
        exact ih u (h₁.2 u) (h₂.2 u)
      · simp only [hq, ↓reduceIte, not_false_eq_true, true_or, true_and] at h₁ h₂ ⊢
        exact fun u => ih u (h₁ u) (h₂ u)

/-- Continuation `IsQueryBoundP` along any halting path in `supportAnsAt`: if `ramRunWithin` binds
into `K` with `≤ m` oracle queries, then after halting at `some (out, c_end)`, `K (some (out, c_end))`
makes at most `m - (c_end.queries - c.queries)` oracle queries! -/
private theorem isQueryBoundP_cont_of_ramRunWithin_mem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {γ : Type} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {K : Option (List Bool × RAMCfg r) → OracleComp (unifSpec + specAnsAt spec ansW) γ} :
    ∀ (fuel : ℕ) (c : RAMCfg r) {c_end : RAMCfg r} {out : List Bool} {m : ℕ},
      some (out, c_end) ∈ support (simulateQ (restrictAnsAt (spec := spec) ansW)
        (MainSecurity.ramRunWithin (spec := spec) w RAMMacros.none p T fuel c)) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := spec) ansW)
          (MainSecurity.ramRunWithin (spec := spec) w RAMMacros.none p T fuel c) >>= K)
        (fun q => q.isRight = true) m →
      c.queries ≤ c_end.queries ∧
      IsQueryBoundP (K (some (out, c_end))) (fun q => q.isRight = true)
        (m - (c_end.queries - c.queries)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ _ _ hMem _
      simp [MainSecurity.ramRunWithin] at hMem
  | succ fuel ih =>
      intro c c_end out m hMem hBnd
      dsimp only [MainSecurity.ramRunWithin] at hMem hBnd
      rw [simulateQ_bind] at hMem hBnd
      rw [bind_assoc] at hBnd
      rcases hp : p[c.pc]? with _ | instr
      · have hF : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure .fault := by
          simp [ramStepWithin, hp]
        rw [hF] at hMem; simp at hMem
      · cases instr with
        | rand d s =>
            unfold ramStepWithin at hMem hBnd
            rw [hp] at hMem hBnd; dsimp only at hMem hBnd
            split_ifs at hMem hBnd with hPre
            · unfold ramStep at hMem hBnd; rw [hp] at hMem hBnd; dsimp only at hMem hBnd
              rw [bind_assoc, simulateQ_bind, simulateQ_oq] at hMem hBnd
              dsimp only [restrictAnsAt] at hMem hBnd
              rw [bind_assoc] at hMem hBnd
              rw [isQueryBoundP_oq_bind_iff] at hBnd
              simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
                true_and] at hBnd
              rw [mem_support_bind_iff] at hMem
              obtain ⟨v, _, hMemV⟩ := hMem
              have hBndV := hBnd v
              split_ifs at hMemV hBndV with h1
              · simp only [pure_bind] at hMemV hBndV
                split_ifs at hMemV hBndV with h2
                · simp only [simulateQ_pure, pure_bind] at hMemV hBndV
                  have hRec := ih _ hMemV hBndV
                  exact hRec
                · simp at hMemV
              · simp at hMemV
            · simp at hMem
        | query ptr len outR outLen =>
            unfold ramStepWithin at hMem hBnd
            rw [hp] at hMem hBnd; dsimp only at hMem hBnd
            split_ifs at hMem hBnd with hPre
            · unfold ramStep at hMem hBnd; rw [hp] at hMem hBnd; dsimp only at hMem hBnd
              split_ifs at hMem hBnd with hFitIn
              · rcases hDec : BitCodec.decode (α := spec.Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rem⟩
                · rw [hDec] at hMem; simp at hMem
                · rw [hDec] at hMem hBnd; dsimp only at hMem hBnd
                  rw [bind_assoc, simulateQ_bind, simulateQ_oq] at hMem hBnd
                  dsimp only [restrictAnsAt] at hMem hBnd
                  rw [map_eq_bind_pure_comp, bind_assoc, bind_assoc] at hMem hBnd
                  simp only [Function.comp_apply, pure_bind] at hMem hBnd
                  rw [isQueryBoundP_oq_bind_iff] at hBnd
                  simp only [Sum.isRight_inr, ↓reduceIte, not_true_eq_false, false_or] at hBnd
                  rw [mem_support_bind_iff] at hMem
                  obtain ⟨ans, _, hMemA⟩ := hMem
                  have hBndA := hBnd.2 ans
                  split_ifs at hMemA hBndA with h1
                  · simp only [pure_bind] at hMemA hBndA
                    split_ifs at hMemA hBndA with h2
                    · simp only [simulateQ_pure, pure_bind] at hMemA hBndA
                      obtain ⟨hqLe, hSub⟩ := ih _ hMemA hBndA
                      dsimp only at hqLe hSub
                      have hEqSub : m - 1 - (c_end.queries - (c.queries + 1)) =
                          m - (c_end.queries - c.queries) := by omega
                      rw [hEqSub] at hSub
                      exact ⟨by omega, hSub⟩
                    · simp at hMemA
                  · simp at hMemA
              · simp at hMem
            · simp at hMem
        | const _ _ | bin _ _ _ _ | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _
        | «macro» _ _ _ _ _ | halt _ _ =>
            obtain ⟨st, hPure, hQNext, hQHalt⟩ :=
              nonQuery_stepWithin_pure (spec := spec) (w := w) (T := T) hp (by simp) (by simp)
            rw [hPure, simulateQ_pure, pure_bind] at hMem hBnd
            cases st with
            | fault => simp at hMem
            | halt out' c' =>
                have hqEq := hQHalt out' c' rfl
                simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq,
                  Prod.mk.injEq] at hMem
                rcases hMem with ⟨rfl, rfl⟩
                simp only [simulateQ_pure, pure_bind] at hBnd
                rw [hqEq, Nat.sub_self, Nat.sub_zero]
                exact ⟨le_rfl, hBnd⟩
            | next c' =>
                rw [← hQNext c' rfl]
                exact ih _ hMem hBnd

private theorem isQueryBoundP_cont_of_evalRAMPhase_mem {r w T m : ℕ} {γ : Type}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ c_end : RAMCfg r}
    {out : List Bool}
    {K : List Bool × RAMSnapshot r → OracleComp (unifSpec + primSpec) γ}
    (hLoad : ramLoad w snap bs = some c₀)
    (hMem : some (out, c_end) ∈
      supportAnsAt (spec := primSpec) primAnsBudget (ramExec (spec := primSpec) w p T c₀))
    (hBnd : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs >>= K))
      (fun q => q.isRight = true) m) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
        (K (out, ⟨c_end.data, c_end.touched⟩)))
      (fun q => q.isRight = true) (m - c_end.queries) := by
  have hq0 : c₀.queries = 0 := (ramLoad_zero_fields hLoad).2.2
  dsimp only [supportAnsAt] at hMem
  rw [evalRAMPhase_eq_ramExec_pure hLoad, bind_assoc] at hBnd
  simp only [pure_bind, simulateQ_bind] at hBnd
  have hSub := (isQueryBoundP_cont_of_ramRunWithin_mem (T - c₀.time) c₀ hMem hBnd).2
  simpa only [hq0, Nat.sub_zero] using hSub

private theorem isQueryBoundP_evalRAMPhase_prim_of_haltsAt
    {r w T Q S_R : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hPost : ∀ out σ, post out σ → ∀ a ∈ σ.touched, a < S_R)
    (hPhase : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S_R pqPrimAnsBudget post snap bs) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs))
      (fun q => q.isRight = true) Q := by
  rw [← pqPrimAnsBudget_eq]
  exact isQueryBoundP_evalRAMPhase_of_haltsAt
    (by rw [pqPrimAnsBudget_eq]; exact (rModeSpec_primOnly 0 Bool).shortAns_nonempty) hPost hPhase

private theorem evalRAMPhase_mem_supportAnsAt_prim
    {r w T Q S_R : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hPhase : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S_R pqPrimAnsBudget post snap bs)
    {res : List Bool × RAMSnapshot r}
    (hMem : res ∈ support
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
        (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs))) :
    post res.1 res.2 := by
  rw [← pqPrimAnsBudget_eq] at hMem
  exact evalRAMPhase_mem_supportAnsAt hPhase hMem

private theorem stage2PostLoop_execQ_le {S : Setup} (R : TwoStageRAMTransducer)
    {w n S_R qFin : ℕ} {qPostK : Fin 2 → ℕ}
    (hn1 : 1 ≤ n) (x₂ : Bytes × Bytes) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      MainSecurity.AllGameQueriesFit n oa →
      RAMStage2PostLoopHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none 2
        qPostK qFin n S_R pqPrimAnsBudget x₂ fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (do
            let (bOut, snap₂) ← MainSecurity.runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none
              R.handlePostP (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut oa fuel snap
            let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
              snap₂ ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂)
            pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
        (fun t => t.isRight = true) (fuel * max (qPostK 0) (qPostK 1) + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((shcrWire (keyIndGame S)).cAOut.encode bOut).length ≤ n := fun bOut => by
    cases bOut <;> (change [ _ ].length ≤ n; omega)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel _ snap _ _ hLoop
      have hFin : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin S_R
          pqPrimAnsBudget
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S_R) ∧
            (∃ out tail, (shcrWire (keyIndGame S)).cOut.decode outBits = some (out, tail)))
          snap ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
            (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
        cases fuel with
        | zero => exact hLoop bOut (hcAOut bOut)
        | succ _ => exact hLoop.1 bOut (hcAOut bOut)
      dsimp only [MainSecurity.runRAMHandleLoop]
      simp only [OracleComp.construct_pure, pure_bind]
      have hMapEq :
          (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
              ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
            pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
          (fun p : List Bool × RAMSnapshot R.r =>
            (shcrWire (keyIndGame S)).cOut.decodeOut p.1) <$>
          evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
            ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
              (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [hMapEq, simulateQ_map]
      exact isQueryBoundP_mono_nat
        ((isQueryBoundP_map_iff _ _ _ _).2
          (isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hFin))
        (Nat.le_add_left qFin _)
  | query_bind q k_oa ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · have hStep :
            MainSecurity.runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= k_oa)
              fuel snap =
            (OracleSpec.query (spec := unifSpec + primSpec) (.inl u) :
                OracleComp (unifSpec + primSpec) (unifSpec.Range u)) >>= fun v =>
              MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                (k_oa v) fuel snap := rfl
        rw [hStep, bind_assoc, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictAnsAt]
        rw [isQueryBoundP_oq_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and]
        intro v
        exact ih v fuel rem snap
          (fun k => by
            have hk := hRem k
            rw [isQueryBoundP_query_bind_iff] at hk
            simpa [isGameKind] using hk.2 v)
          (hFit v) hLoop
      · cases fuel with
        | zero =>
            have hFin := hLoop false (hcAOut false)
            have hStep0 :
                MainSecurity.runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                  (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  0 snap =
                pure (false, snap) := rfl
            rw [hStep0, pure_bind]
            dsimp only
            have hMapEq :
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
                    ((shcrWire (keyIndGame S)).cAOut.encode false ++
                      (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
                  pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
                (fun p : List Bool × RAMSnapshot R.r =>
                  (shcrWire (keyIndGame S)).cOut.decodeOut p.1) <$>
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
                  ((shcrWire (keyIndGame S)).cAOut.encode false ++
                    (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
              rw [map_eq_bind_pure_comp]; rfl
            rw [hMapEq, simulateQ_map]
            exact isQueryBoundP_mono_nat
              ((isQueryBoundP_map_iff _ _ _ _).2
                (isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hFin))
              (by omega)
        | succ fuel' =>
            let k := keyIndQueryKind kq
            have hkRem := hRem k
            rw [isQueryBoundP_query_bind_iff] at hkRem
            have hIsK : isGameKind (keyIndGame S) k.val (.inr kq) = true := by
              simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, k]
            simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
            change (BitCodec.encode kq).length ≤ n ∧ ∀ r, MainSecurity.AllGameQueriesFit n (k_oa r) at hFit
            have hStepH := hLoop.2 kq k rfl hkRem.1 hFit.1
            have hStepQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hStepH
            have hStepLoop :
                MainSecurity.runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                  (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  (fuel' + 1) snap =
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game kq) snap
                  ((shcrWire (keyIndGame S)).game.encQ kq) >>= fun p =>
                  MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
                    (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                    (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                    (k_oa ((shcrWire (keyIndGame S)).game.decR kq p.1)) fuel' p.2 := rfl
            rw [hStepLoop, bind_assoc, simulateQ_bind]
            have hkMax : qPostK k ≤ max (qPostK 0) (qPostK 1) := by
              rcases fin2_eq_zero_or_one k with hk0 | hk1
              · rw [hk0]; exact Nat.le_max_left _ _
              · rw [hk1]; exact Nat.le_max_right _ _
            have hMaxLe : qPostK k + (fuel' * max (qPostK 0) (qPostK 1) + qFin) ≤
                (fuel' + 1) * max (qPostK 0) (qPostK 1) + qFin := by
              rw [Nat.succ_mul]; omega
            refine isQueryBoundP_mono_nat
              (isQueryBoundP_bind_add
                (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
                _ _ hStepQ fun p hp => ?_)
              hMaxLe
            have hpPost := evalRAMPhase_mem_supportAnsAt_prim hStepH hp
            exact ih ((shcrWire (keyIndGame S)).game.decR kq p.1) fuel'
              (Function.update rem k (rem k - 1)) p.2
              (fun k' => by
                by_cases hkk : k' = k
                · subst hkk; simpa using hkRem.2 _
                · rw [Function.update_of_ne hkk]
                  have hk' := hRem k'
                  rw [isQueryBoundP_query_bind_iff] at hk'
                  have hNotK : isGameKind (keyIndGame S) k'.val (.inr kq) = false := by
                    simp only [isGameKind, decide_eq_false_iff_not]
                    intro heq; exact hkk (Fin.ext heq.symm)
                  simpa only [hNotK, Bool.false_eq_true, ↓reduceIte] using hk'.2 _)
              (hFit.2 _) hpPost.2.2

private theorem stage1Loop_eval2_execQ_le {S : Setup} (R : TwoStageRAMTransducer)
    {w n nIO S_R qFuel₂ qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (hn1 : 1 ≤ n)
    {x₂ : Bytes × Bytes} (hx₂ : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      MainSecurity.AllGameQueriesFit n oa →
      RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none 2 qFuel₂
        qCD qRes qFin qPreK qPostK n nIO S_R pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)
        fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (do
            let (_, mid) ← MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none
              R.handlePreP (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut oa fuel snap
            R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ qFuel₂))
        (fun t => t.isRight = true)
        (fuel * max (qPreK 0) (qPreK 1) + qCD + qRes +
          qFuel₂ * max (qPostK 0) (qPostK 1) + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((shcrWire (keyIndGame S)).cAOut.encode bOut).length ≤ n := fun bOut => by
    cases bOut <;> (change [ _ ].length ≤ n; omega)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel _ snap _ _ hLoop
      have hCD : RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD S_R
          pqPrimAnsBudget
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S_R) ∧
            (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
            RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none qFin nIO S_R
              pqPrimAnsBudget bOut snap')
          snap ((shcrWire (keyIndGame S)).cAOut.encode bOut) := by
        cases fuel with
        | zero => exact hLoop bOut (hcAOut bOut)
        | succ _ => exact hLoop.1 bOut (hcAOut bOut)
      have hCDQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hCD
      dsimp only [MainSecurity.runRAMStage1Loop]
      simp only [OracleComp.construct_pure]
      rw [bind_assoc, simulateQ_bind]
      refine isQueryBoundP_mono_nat
        (isQueryBoundP_bind_add
          (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
          _ _ hCDQ fun p hp => ?_)
        (show qCD + qFin ≤ _ by omega)
      simp only [pure_bind]
      have hDone := (evalRAMPhase_mem_supportAnsAt_prim hCD hp).2.2 x₂ hx₂
      unfold TwoStageRAMTransducer.eval2Kernel
      dsimp only
      have hMapEq :
          (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
              ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
            pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
          (fun q : List Bool × RAMSnapshot R.r =>
            (shcrWire (keyIndGame S)).cOut.decodeOut q.1) <$>
          evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
            ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
              (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [hMapEq, simulateQ_map]
      exact (isQueryBoundP_map_iff _ _ _ _).2
        (isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ h => h.1) hDone)
  | query_bind q k_oa ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · have hStep :
            MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= k_oa)
              fuel snap =
            (OracleSpec.query (spec := unifSpec + primSpec) (.inl u) :
                OracleComp (unifSpec + primSpec) (unifSpec.Range u)) >>= fun v =>
              MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                (shcrWire (keyIndGame S)).cAOut (k_oa v) fuel snap := rfl
        rw [hStep, bind_assoc, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictAnsAt]
        rw [isQueryBoundP_oq_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and]
        intro v
        exact ih v fuel rem snap
          (fun k => by
            have hk := hRem k
            rw [isQueryBoundP_query_bind_iff] at hk
            simpa [isGameKind] using hk.2 v)
          (hFit v) hLoop
      · cases fuel with
        | zero =>
            have hCD := hLoop false (hcAOut false)
            have hCDQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hCD
            have hStep0 :
                MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                  (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  0 snap =
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
                  ((shcrWire (keyIndGame S)).cAOut.encode false) >>= fun p =>
                  pure ((shcrWire (keyIndGame S)).cCh.decodeOut p.1,
                    RAMTransducerMid.done false p.2)) := rfl
            rw [hStep0, bind_assoc, simulateQ_bind]
            refine isQueryBoundP_mono_nat
              (isQueryBoundP_bind_add
                (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
                _ _ hCDQ fun p hp => ?_)
              (show qCD + qFin ≤ _ by omega)
            simp only [pure_bind]
            have hDone := (evalRAMPhase_mem_supportAnsAt_prim hCD hp).2.2 x₂ hx₂
            unfold TwoStageRAMTransducer.eval2Kernel
            dsimp only
            have hMapEq :
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
                    ((shcrWire (keyIndGame S)).cAOut.encode false ++
                      (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
                  pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
                (fun q : List Bool × RAMSnapshot R.r =>
                  (shcrWire (keyIndGame S)).cOut.decodeOut q.1) <$>
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
                  ((shcrWire (keyIndGame S)).cAOut.encode false ++
                    (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
              rw [map_eq_bind_pure_comp]; rfl
            rw [hMapEq, simulateQ_map]
            exact (isQueryBoundP_map_iff _ _ _ _).2
              (isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ h => h.1) hDone)
        | succ fuel' =>
            let k := keyIndQueryKind kq
            have hkRem := hRem k
            rw [isQueryBoundP_query_bind_iff] at hkRem
            have hIsK : isGameKind (keyIndGame S) k.val (.inr kq) = true := by
              simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, k]
            simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
            change (BitCodec.encode kq).length ≤ n ∧ ∀ r, MainSecurity.AllGameQueriesFit n (k_oa r) at hFit
            have hPre := hLoop.2 kq k rfl hkRem.1 hFit.1
            have hPreQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hPre
            have hRemUpd : ∀ r, ∀ k' : Fin 2,
                IsQueryBoundP (k_oa r) (fun q => isGameKind (keyIndGame S) k'.val q = true)
                  (Function.update rem k (rem k - 1) k') := fun r k' => by
              by_cases hkk : k' = k
              · subst hkk; simpa using hkRem.2 r
              · rw [Function.update_of_ne hkk]
                have hk' := hRem k'
                rw [isQueryBoundP_query_bind_iff] at hk'
                have hNotK : isGameKind (keyIndGame S) k'.val (.inr kq) = false := by
                  simp only [isGameKind, decide_eq_false_iff_not]
                  intro heq; exact hkk (Fin.ext heq.symm)
                simpa only [hNotK, Bool.false_eq_true, ↓reduceIte] using hk'.2 r
            have hStepPre :
                MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                  (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  (fuel' + 1) snap =
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game kq) snap
                  ((shcrWire (keyIndGame S)).game.encQ kq) >>= fun p =>
                  match p.1 with
                  | true :: chBits =>
                      pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
                        RAMTransducerMid.paused kq p.2 k_oa)
                  | false :: respBits =>
                      MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                        (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                        R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                        (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                        (k_oa ((shcrWire (keyIndGame S)).game.decR kq respBits)) fuel' p.2
                  | [] =>
                      MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                        (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                        R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                        (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                        (k_oa ((shcrWire (keyIndGame S)).game.decR kq [])) fuel' p.2 := rfl
            rw [hStepPre, bind_assoc, simulateQ_bind]
            have hkMax : qPreK k ≤ max (qPreK 0) (qPreK 1) := by
              rcases fin2_eq_zero_or_one k with hk0 | hk1
              · rw [hk0]; exact Nat.le_max_left _ _
              · rw [hk1]; exact Nat.le_max_right _ _
            have hMaxLe : qPreK k + (fuel' * max (qPreK 0) (qPreK 1) + qCD + qRes +
                  qFuel₂ * max (qPostK 0) (qPostK 1) + qFin) ≤
                (fuel' + 1) * max (qPreK 0) (qPreK 1) + qCD + qRes +
                  qFuel₂ * max (qPostK 0) (qPostK 1) + qFin := by
              rw [Nat.succ_mul]; omega
            refine isQueryBoundP_mono_nat
              (isQueryBoundP_bind_add
                (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
                _ _ hPreQ fun p hp => ?_)
              hMaxLe
            have hpPost := evalRAMPhase_mem_supportAnsAt_prim hPre hp
            rcases hOut : p.1 with _ | ⟨hd, tl⟩
            · rw [hOut] at hpPost; exact False.elim hpPost.2
            · cases hd
              · rw [hOut] at hpPost
                dsimp only
                exact ih ((shcrWire (keyIndGame S)).game.decR kq tl) fuel'
                  (Function.update rem k (rem k - 1)) p.2
                  (hRemUpd _) (hFit.2 _) hpPost.2.2
              · rw [hOut] at hpPost
                simp only [pure_bind]
                have hRes := hpPost.2.2 x₂ hx₂
                have hResQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ h => h.1) hRes
                unfold TwoStageRAMTransducer.eval2Kernel
                dsimp only
                rw [simulateQ_bind]
                refine isQueryBoundP_mono_nat
                  (isQueryBoundP_bind_add
                    (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
                    _ _ hResQ fun pr hpr => ?_)
                  (show qRes + (qFuel₂ * max (qPostK 0) (qPostK 1) + qFin) ≤ _ by omega)
                have hprPost := evalRAMPhase_mem_supportAnsAt_prim hRes hpr
                exact stage2PostLoop_execQ_le R hn1 x₂
                  (k_oa ((shcrWire (keyIndGame S)).game.decR kq pr.1))
                  qFuel₂ (Function.update rem k (rem k - 1)) pr.2
                  (hRemUpd _) (hFit.2 _) hprPost.2.2

private theorem stage2PostLoop_execQ_le_split {S : Setup} (R : TwoStageRAMTransducer)
    {w n S_R qFin : ℕ} {qPostK : Fin 2 → ℕ}
    (hn1 : 1 ≤ n) (x₂ : Bytes × Bytes) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      MainSecurity.AllGameQueriesFit n oa →
      RAMStage2PostLoopHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none 2
        qPostK qFin n S_R pqPrimAnsBudget x₂ fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (do
            let (bOut, snap₂) ← MainSecurity.runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none
              R.handlePostP (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut oa fuel snap
            let (outBits, _) ← evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
              snap₂ ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂)
            pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
        (fun t => t.isRight = true) (rem 0 * qPostK 0 + rem 1 * qPostK 1 + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((shcrWire (keyIndGame S)).cAOut.encode bOut).length ≤ n := fun bOut => by
    cases bOut <;> (change [ _ ].length ≤ n; omega)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel _ snap _ _ hLoop
      have hFin : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin S_R
          pqPrimAnsBudget
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S_R) ∧
            (∃ out tail, (shcrWire (keyIndGame S)).cOut.decode outBits = some (out, tail)))
          snap ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
            (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
        cases fuel with
        | zero => exact hLoop bOut (hcAOut bOut)
        | succ _ => exact hLoop.1 bOut (hcAOut bOut)
      dsimp only [MainSecurity.runRAMHandleLoop]
      simp only [OracleComp.construct_pure, pure_bind]
      have hMapEq :
          (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
              ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
            pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
          (fun p : List Bool × RAMSnapshot R.r =>
            (shcrWire (keyIndGame S)).cOut.decodeOut p.1) <$>
          evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
            ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
              (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [hMapEq, simulateQ_map]
      exact isQueryBoundP_mono_nat
        ((isQueryBoundP_map_iff _ _ _ _).2
          (isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hFin))
        (Nat.le_add_left qFin _)
  | query_bind q k_oa ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · have hStep :
            MainSecurity.runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= k_oa)
              fuel snap =
            (OracleSpec.query (spec := unifSpec + primSpec) (.inl u) :
                OracleComp (unifSpec + primSpec) (unifSpec.Range u)) >>= fun v =>
              MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                (k_oa v) fuel snap := rfl
        rw [hStep, bind_assoc, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictAnsAt]
        rw [isQueryBoundP_oq_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and]
        intro v
        exact ih v fuel rem snap
          (fun k => by
            have hk := hRem k
            rw [isQueryBoundP_query_bind_iff] at hk
            simpa [isGameKind] using hk.2 v)
          (hFit v) hLoop
      · cases fuel with
        | zero =>
            have hFin := hLoop false (hcAOut false)
            have hStep0 :
                MainSecurity.runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                  (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  0 snap =
                pure (false, snap) := rfl
            rw [hStep0, pure_bind]
            dsimp only
            have hMapEq :
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
                    ((shcrWire (keyIndGame S)).cAOut.encode false ++
                      (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
                  pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
                (fun p : List Bool × RAMSnapshot R.r =>
                  (shcrWire (keyIndGame S)).cOut.decodeOut p.1) <$>
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
                  ((shcrWire (keyIndGame S)).cAOut.encode false ++
                    (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
              rw [map_eq_bind_pure_comp]; rfl
            rw [hMapEq, simulateQ_map]
            exact isQueryBoundP_mono_nat
              ((isQueryBoundP_map_iff _ _ _ _).2
                (isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hFin))
              (by omega)
        | succ fuel' =>
            let k := keyIndQueryKind kq
            have hkRem := hRem k
            rw [isQueryBoundP_query_bind_iff] at hkRem
            have hIsK : isGameKind (keyIndGame S) k.val (.inr kq) = true := by
              simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, k]
            simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
            change (BitCodec.encode kq).length ≤ n ∧ ∀ r, MainSecurity.AllGameQueriesFit n (k_oa r) at hFit
            have hStepH := hLoop.2 kq k rfl hkRem.1 hFit.1
            have hStepQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hStepH
            have hStepLoop :
                MainSecurity.runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                  (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  (fuel' + 1) snap =
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game kq) snap
                  ((shcrWire (keyIndGame S)).game.encQ kq) >>= fun p =>
                  MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
                    (stepFuel w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                    (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                    (k_oa ((shcrWire (keyIndGame S)).game.decR kq p.1)) fuel' p.2 := rfl
            rw [hStepLoop, bind_assoc, simulateQ_bind]
            have hRemEq :
                qPostK k + (Function.update rem k (rem k - 1) 0 * qPostK 0 +
                  Function.update rem k (rem k - 1) 1 * qPostK 1 + qFin) =
                rem 0 * qPostK 0 + rem 1 * qPostK 1 + qFin := by
              have hPos := hkRem.1
              rcases fin2_eq_zero_or_one k with hk0 | hk1
              · rw [hk0] at hPos ⊢
                simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
                cases h0 : rem 0 with
                | zero => omega
                | succ r0 => simp [Nat.succ_mul]; omega
              · rw [hk1] at hPos ⊢
                simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
                cases h1 : rem 1 with
                | zero => omega
                | succ r1 => simp [Nat.succ_mul]; omega
            refine isQueryBoundP_mono_nat
              (isQueryBoundP_bind_add
                (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
                _ _ hStepQ fun p hp => ?_)
              hRemEq.le
            have hpPost := evalRAMPhase_mem_supportAnsAt_prim hStepH hp
            exact ih ((shcrWire (keyIndGame S)).game.decR kq p.1) fuel'
              (Function.update rem k (rem k - 1)) p.2
              (fun k' => by
                by_cases hkk : k' = k
                · subst hkk; simpa using hkRem.2 _
                · rw [Function.update_of_ne hkk]
                  have hk' := hRem k'
                  rw [isQueryBoundP_query_bind_iff] at hk'
                  have hNotK : isGameKind (keyIndGame S) k'.val (.inr kq) = false := by
                    simp only [isGameKind, decide_eq_false_iff_not]
                    intro heq; exact hkk (Fin.ext heq.symm)
                  simpa only [hNotK, Bool.false_eq_true, ↓reduceIte] using hk'.2 _)
              (hFit.2 _) hpPost.2.2

private theorem stage1Loop_eval2_execQ_le_split {S : Setup} (R : TwoStageRAMTransducer)
    {w n nIO S_R qFuel₂ qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (hn1 : 1 ≤ n)
    {x₂ : Bytes × Bytes} (hx₂ : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      MainSecurity.AllGameQueriesFit n oa →
      RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none 2 qFuel₂
        qCD qRes qFin qPreK qPostK n nIO S_R pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)
        fuel rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (do
            let (_, mid) ← MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none
              R.handlePreP (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut oa fuel snap
            R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ qFuel₂))
        (fun t => t.isRight = true)
        (rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1) +
          qCD + qRes + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((shcrWire (keyIndGame S)).cAOut.encode bOut).length ≤ n := fun bOut => by
    cases bOut <;> (change [ _ ].length ≤ n; omega)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel _ snap _ _ hLoop
      have hCD : RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD S_R
          pqPrimAnsBudget
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S_R) ∧
            (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
            RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none qFin nIO S_R
              pqPrimAnsBudget bOut snap')
          snap ((shcrWire (keyIndGame S)).cAOut.encode bOut) := by
        cases fuel with
        | zero => exact hLoop bOut (hcAOut bOut)
        | succ _ => exact hLoop.1 bOut (hcAOut bOut)
      have hCDQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hCD
      dsimp only [MainSecurity.runRAMStage1Loop]
      simp only [OracleComp.construct_pure]
      rw [bind_assoc, simulateQ_bind]
      refine isQueryBoundP_mono_nat
        (isQueryBoundP_bind_add
          (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
          _ _ hCDQ fun p hp => ?_)
        (show qCD + qFin ≤ _ by omega)
      simp only [pure_bind]
      have hDone := (evalRAMPhase_mem_supportAnsAt_prim hCD hp).2.2 x₂ hx₂
      unfold TwoStageRAMTransducer.eval2Kernel
      dsimp only
      have hMapEq :
          (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
              ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
            pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
          (fun q : List Bool × RAMSnapshot R.r =>
            (shcrWire (keyIndGame S)).cOut.decodeOut q.1) <$>
          evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
            ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
              (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [hMapEq, simulateQ_map]
      exact (isQueryBoundP_map_iff _ _ _ _).2
        (isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ h => h.1) hDone)
  | query_bind q k_oa ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · have hStep :
            MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= k_oa)
              fuel snap =
            (OracleSpec.query (spec := unifSpec + primSpec) (.inl u) :
                OracleComp (unifSpec + primSpec) (unifSpec.Range u)) >>= fun v =>
              MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                (shcrWire (keyIndGame S)).cAOut (k_oa v) fuel snap := rfl
        rw [hStep, bind_assoc, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictAnsAt]
        rw [isQueryBoundP_oq_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and]
        intro v
        exact ih v fuel rem snap
          (fun k => by
            have hk := hRem k
            rw [isQueryBoundP_query_bind_iff] at hk
            simpa [isGameKind] using hk.2 v)
          (hFit v) hLoop
      · cases fuel with
        | zero =>
            have hCD := hLoop false (hcAOut false)
            have hCDQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hCD
            have hStep0 :
                MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                  (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  0 snap =
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
                  ((shcrWire (keyIndGame S)).cAOut.encode false) >>= fun p =>
                  pure ((shcrWire (keyIndGame S)).cCh.decodeOut p.1,
                    RAMTransducerMid.done false p.2)) := rfl
            rw [hStep0, bind_assoc, simulateQ_bind]
            refine isQueryBoundP_mono_nat
              (isQueryBoundP_bind_add
                (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
                _ _ hCDQ fun p hp => ?_)
              (show qCD + qFin ≤ _ by omega)
            simp only [pure_bind]
            have hDone := (evalRAMPhase_mem_supportAnsAt_prim hCD hp).2.2 x₂ hx₂
            unfold TwoStageRAMTransducer.eval2Kernel
            dsimp only
            have hMapEq :
                (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
                    ((shcrWire (keyIndGame S)).cAOut.encode false ++
                      (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>= fun (outBits, _) =>
                  pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
                (fun q : List Bool × RAMSnapshot R.r =>
                  (shcrWire (keyIndGame S)).cOut.decodeOut q.1) <$>
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin p.2
                  ((shcrWire (keyIndGame S)).cAOut.encode false ++
                    (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
              rw [map_eq_bind_pure_comp]; rfl
            rw [hMapEq, simulateQ_map]
            exact (isQueryBoundP_map_iff _ _ _ _).2
              (isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ h => h.1) hDone)
        | succ fuel' =>
            let k := keyIndQueryKind kq
            have hkRem := hRem k
            rw [isQueryBoundP_query_bind_iff] at hkRem
            have hIsK : isGameKind (keyIndGame S) k.val (.inr kq) = true := by
              simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, k]
            simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
            change (BitCodec.encode kq).length ≤ n ∧ ∀ r, MainSecurity.AllGameQueriesFit n (k_oa r) at hFit
            have hPre := hLoop.2 kq k rfl hkRem.1 hFit.1
            have hPreQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hPre
            have hRemUpd : ∀ r, ∀ k' : Fin 2,
                IsQueryBoundP (k_oa r) (fun q => isGameKind (keyIndGame S) k'.val q = true)
                  (Function.update rem k (rem k - 1) k') := fun r k' => by
              by_cases hkk : k' = k
              · subst hkk; simpa using hkRem.2 r
              · rw [Function.update_of_ne hkk]
                have hk' := hRem k'
                rw [isQueryBoundP_query_bind_iff] at hk'
                have hNotK : isGameKind (keyIndGame S) k'.val (.inr kq) = false := by
                  simp only [isGameKind, decide_eq_false_iff_not]
                  intro heq; exact hkk (Fin.ext heq.symm)
                simpa only [hNotK, Bool.false_eq_true, ↓reduceIte] using hk'.2 r
            have hStepPre :
                MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                  (shcrWire (keyIndGame S)).cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
                  (fuel' + 1) snap =
                evalRAMPhase (spec := primSpec) w RAMMacros.none R.handlePreP
                  (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game kq) snap
                  ((shcrWire (keyIndGame S)).game.encQ kq) >>= fun p =>
                  match p.1 with
                  | true :: chBits =>
                      pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
                        RAMTransducerMid.paused kq p.2 k_oa)
                  | false :: respBits =>
                      MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                        (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                        R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                        (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                        (k_oa ((shcrWire (keyIndGame S)).game.decR kq respBits)) fuel' p.2
                  | [] =>
                      MainSecurity.runRAMStage1Loop w RAMMacros.none R.handlePreP
                        (stepFuel w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                        R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                        (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                        (k_oa ((shcrWire (keyIndGame S)).game.decR kq [])) fuel' p.2 := rfl
            rw [hStepPre, bind_assoc, simulateQ_bind]
            have hRemLe :
                qPreK k + (Function.update rem k (rem k - 1) 0 * max (qPreK 0) (qPostK 0) +
                  Function.update rem k (rem k - 1) 1 * max (qPreK 1) (qPostK 1) +
                  qCD + qRes + qFin) ≤
                rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1) +
                  qCD + qRes + qFin := by
              have hPos := hkRem.1
              rcases fin2_eq_zero_or_one k with hk0 | hk1
              · rw [hk0] at hPos ⊢
                simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
                have hle : qPreK 0 ≤ max (qPreK 0) (qPostK 0) := Nat.le_max_left _ _
                cases h0 : rem 0 with
                | zero => omega
                | succ r0 => simp [Nat.succ_mul]; omega
              · rw [hk1] at hPos ⊢
                simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
                have hle : qPreK 1 ≤ max (qPreK 1) (qPostK 1) := Nat.le_max_left _ _
                cases h1 : rem 1 with
                | zero => omega
                | succ r1 => simp [Nat.succ_mul]; omega
            refine isQueryBoundP_mono_nat
              (isQueryBoundP_bind_add
                (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
                _ _ hPreQ fun p hp => ?_)
              hRemLe
            have hpPost := evalRAMPhase_mem_supportAnsAt_prim hPre hp
            rcases hOut : p.1 with _ | ⟨hd, tl⟩
            · rw [hOut] at hpPost; exact False.elim hpPost.2
            · cases hd
              · rw [hOut] at hpPost
                dsimp only
                exact ih ((shcrWire (keyIndGame S)).game.decR kq tl) fuel'
                  (Function.update rem k (rem k - 1)) p.2
                  (hRemUpd _) (hFit.2 _) hpPost.2.2
              · rw [hOut] at hpPost
                simp only [pure_bind]
                have hRes := hpPost.2.2 x₂ hx₂
                have hResQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ h => h.1) hRes
                unfold TwoStageRAMTransducer.eval2Kernel
                dsimp only
                rw [simulateQ_bind]
                have hPost0 : Function.update rem k (rem k - 1) 0 * qPostK 0 ≤
                    Function.update rem k (rem k - 1) 0 * max (qPreK 0) (qPostK 0) :=
                  Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
                have hPost1 : Function.update rem k (rem k - 1) 1 * qPostK 1 ≤
                    Function.update rem k (rem k - 1) 1 * max (qPreK 1) (qPostK 1) :=
                  Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
                have hBoundLe :
                    qRes + (Function.update rem k (rem k - 1) 0 * qPostK 0 +
                      Function.update rem k (rem k - 1) 1 * qPostK 1 + qFin) ≤
                    Function.update rem k (rem k - 1) 0 * max (qPreK 0) (qPostK 0) +
                      Function.update rem k (rem k - 1) 1 * max (qPreK 1) (qPostK 1) +
                      qCD + qRes + qFin := by omega
                refine isQueryBoundP_mono_nat
                  (isQueryBoundP_bind_add
                    (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
                    _ _ hResQ fun pr hpr => ?_)
                  hBoundLe
                have hprPost := evalRAMPhase_mem_supportAnsAt_prim hRes hpr
                exact stage2PostLoop_execQ_le_split R hn1 x₂
                  (k_oa ((shcrWire (keyIndGame S)).game.decR kq pr.1))
                  qFuel₂ (Function.update rem k (rem k - 1)) pr.2
                  (hRemUpd _) (hFit.2 _) hprPost.2.2

private theorem eval12_isQueryBoundP_cap0 {S : Setup} {b : QueryBudget}
    {w n T_ki cAdvK D_ki : ℕ} (R : TwoStageRAMTransducer)
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n)
    (hW : RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki (keyIndNIO n)) (keyIndNIO n))
    {advOK : OracleComp (unifSpec + keyIndSpec S) Bool → Prop}
    (hRed : RAMRed2ForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S)) R
      (fun _ => True) advOK)
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
    (hAdvBnd : AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa)
    (hAdvOK : advOK oa)
    {x₁ x₂ : Bytes × Bytes}
    (hx₁ : ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ keyIndNIO n)
    (hx₂ : ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n) :
    let P := mkShcrParams S b w n (primQueryBudget S b) cAdvK
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S))
          (fun _ => oa) x₁ b.q_total
        R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
      (fun q => q.isRight = true) P.cap0 := by
  dsimp only
  obtain ⟨hAddrLtW1, _, _, _, _⟩ := mkShcrParams_exact hw hW (Nat.zero_le T_ki) (Nat.zero_le cAdvK)
  obtain ⟨T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
    hTu, hTs, _, _, _, _, hChainH⟩ := hRed.res.budgetAndChain
  let Q_unif := qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
    qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin
  let Q_split := qInit + keyIndKindCounts b 0 * max (qPreK 0) (qPostK 0) +
    keyIndKindCounts b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin
  let Q_exec := min Q_unif Q_split
  have hQExecLtW1 : Q_exec < 2 ^ w - 1 :=
    lt_of_le_of_lt (Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.minQ_le_pqxdhAddrBudget S b (Nat.le_add_right _ _) hTu hTs) hAddrLtW1
  have hCapSpec := hRed.res.queryCaps x₁ x₂ hx₁ hx₂ oa hAdvBnd hAdvOK
  rw [pqPrimAnsBudget_eq] at hCapSpec
  have hn1 : 1 ≤ n := by have : ramWireMin = 65536 := rfl; omega
  have hInit := hChainH x₁ hx₁
  have hInitQ := isQueryBoundP_evalRAMPhase_prim_of_haltsAt (fun _ _ hp => hp.1) hInit
  have hExecBnd : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S))
          (fun _ => oa) x₁ b.q_total
        R.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
      (fun q => q.isRight = true) (2 ^ w - 1) := by
    unfold TwoStageRAMTransducer.eval1Kernel
    rw [bind_assoc, simulateQ_bind]
    have hAddU := isQueryBoundP_bind_add
      (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
      _ _ hInitQ fun p₀ hp₀ =>
        stage1Loop_eval2_execQ_le R hn1 hx₂ oa b.q_total (keyIndKindCounts b) p₀.2
          hAdvBnd.2.1 hAdvBnd.2.2 (evalRAMPhase_mem_supportAnsAt_prim hInit hp₀).2.2
    have hAddS := isQueryBoundP_bind_add
      (fun q : (unifSpec + specAnsAt primSpec primAnsBudget).Domain => q.isRight)
      _ _ hInitQ fun p₀ hp₀ =>
        stage1Loop_eval2_execQ_le_split R hn1 hx₂ oa b.q_total (keyIndKindCounts b) p₀.2
          hAdvBnd.2.1 hAdvBnd.2.2 (evalRAMPhase_mem_supportAnsAt_prim hInit hp₀).2.2
    have hU := isQueryBoundP_mono_nat hAddU
      (show qInit + (b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) ≤ Q_unif by
        dsimp only [Q_unif]; omega)
    have hS := isQueryBoundP_mono_nat hAddS
      (show qInit + (keyIndKindCounts b 0 * max (qPreK 0) (qPostK 0) +
        keyIndKindCounts b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) ≤ Q_split by
        dsimp only [Q_split]; omega)
    have hMin := isQueryBoundP_min_local _ hU hS
    exact isQueryBoundP_mono_nat hMin hQExecLtW1.le
  exact isQueryBoundP_min_local _ hCapSpec hExecBnd

private theorem simulateQ_restrictAnsToHonest_restrictAnsAt_local {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hHonShort : ∀ q a, honestW q a → ShortAnsAt W ansW q a)
    {α : Type} (Z : OracleComp (unifSpec + W) α) :
    simulateQ (restrictAnsToHonest hHonShort) (simulateQ (restrictAnsAt (spec := W) ansW) Z) =
      simulateQ (restrictHonest honestW) Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t mx ih =>
      rcases t with u | q
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        rw [simulateQ_bind, simulateQ_oq]; dsimp only [restrictAnsToHonest]
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
        exact bind_congr fun v => ih v
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        rw [bind_map_left, simulateQ_bind, simulateQ_oq]; dsimp only [restrictAnsToHonest]
        rw [bind_map_left]
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
        rw [bind_map_left]
        exact bind_congr fun s => ih s.1

private theorem shcr_ramExec_honest_rand {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ℓ r w T_H s : ℕ} {α : Type}
    (MP : ModelPrimBundle ℓ Pt) {p : RAMProgram r} {c_L : RAMCfg r}
    {nextL : Fin (s + 1) → RAMCfg r} (dec : Option (List Bool × RAMCfg r) → α)
    (hSimL : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (ramExec (spec := MPrimGA ℓ Pt) w p T_H c_L) =
      (query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (.inl s)) >>= fun v =>
        simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p T_H (nextL v))) :
    dec <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (ramExec (spec := MPrimGA ℓ Pt) w p T_H c_L) =
      (query (spec := unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP)) (.inl s)) >>= fun v =>
        dec <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) w p T_H (nextL v)) := by
  rw [← simulateQ_restrictAnsToHonest_restrictAnsAt_local
        (mprimAnsHonest_shortAnsAt (ℓ := ℓ) (Pt := Pt) (MP := MP)),
      hSimL, simulateQ_bind, simulateQ_oq]
  dsimp only [restrictAnsToHonest]; rw [map_bind]
  exact bind_congr fun v => congrArg (dec <$> ·)
    (simulateQ_restrictAnsToHonest_restrictAnsAt_local
      (mprimAnsHonest_shortAnsAt (ℓ := ℓ) (Pt := Pt) (MP := MP)) _)

private theorem shcr_ramExec_honest_mprim {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ℓ r w T_H : ℕ} {α : Type}
    (MP : ModelPrimBundle ℓ Pt) {p : RAMProgram r} {c_L : RAMCfg r} {mpq : (MPrimGA ℓ Pt).Domain}
    {nextL : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } → RAMCfg r}
    (dec : Option (List Bool × RAMCfg r) → α)
    (hSimL : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (ramExec (spec := MPrimGA ℓ Pt) w p T_H c_L) =
      (query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (.inr mpq)) >>= fun a =>
        simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p T_H (nextL a))) :
    dec <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (ramExec (spec := MPrimGA ℓ Pt) w p T_H c_L) =
      (query (spec := unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP)) (.inr mpq)) >>= fun s =>
        dec <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) w p T_H (nextL ⟨s.1, mprimAnsHonest_shortAnsAt mpq s.1 s.2⟩)) := by
  rw [← simulateQ_restrictAnsToHonest_restrictAnsAt_local
        (mprimAnsHonest_shortAnsAt (ℓ := ℓ) (Pt := Pt) (MP := MP)),
      hSimL, simulateQ_bind, simulateQ_oq]
  dsimp only [restrictAnsToHonest]
  rw [map_bind, map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
  exact bind_congr fun s => congrArg (dec <$> ·)
    (simulateQ_restrictAnsToHonest_restrictAnsAt_local
      (mprimAnsHonest_shortAnsAt (ℓ := ℓ) (Pt := Pt) (MP := MP)) _)

private theorem advGameBounded_mono_fuel {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {game : GameWireCodec G} {q₁ q₂ : ℕ} {counts : Fin 2 → ℕ} {n : ℕ}
    {oa : OracleComp (unifSpec + G) Bool}
    (hq : q₁ ≤ q₂) (h : AdvGameBounded game q₁ counts n oa) :
    AdvGameBounded game q₂ counts n oa :=
  ⟨isQueryBoundP_mono_nat h.1 hq, h.2⟩

private theorem simulateQ_restrictAnsToHonest_liftRQuery_primOnly {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (Z : OracleComp (unifSpec + primSpec) α) :
    simulateQ (restrictAnsToHonest (mprimAnsHonest_shortAnsAt (ℓ := ℓ) (Pt := Pt) (MP := MP)))
        (simulateQ (liftRQuery (rModeSpec_primOnly ℓ Pt))
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) Z)) =
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (simulateQ (embedPrimOnly ℓ Pt) Z) := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t mx ih =>
      rcases t with u | pq
      · conv_lhs =>
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictAnsAt]
          rw [simulateQ_bind, simulateQ_oq]
          dsimp only [liftRQuery]
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictAnsToHonest]
        conv_rhs =>
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [embedPrimOnly]
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictHonest]
        exact bind_congr fun v => ih v
      · conv_lhs =>
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictAnsAt]
          rw [bind_map_left, simulateQ_bind, simulateQ_oq]
          dsimp only [liftRQuery]
          rw [bind_map_left, simulateQ_bind, simulateQ_spec_query]
          dsimp only [rModeSpec_primOnly, restrictAnsToHonest]
          rw [bind_map_left]
        conv_rhs =>
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [embedPrimOnly]
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictHonest]
          rw [bind_map_left]
        exact bind_congr fun s => ih s.1

private theorem support_embedPrimOnly_restrictHonest_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) {α : Type}
    (Z : OracleComp (unifSpec + primSpec) α) {x : α}
    (hx : x ∈ support
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (simulateQ (embedPrimOnly ℓ Pt) Z))) :
    x ∈ supportHonest PrimAnsHonest Z := by
  induction Z using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx
      simp [supportHonest]
  | query_bind t mx ih =>
      rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind] at hx
      rcases t with u | pq
      · dsimp only [embedPrimOnly] at hx
        rw [simulateQ_spec_query] at hx
        dsimp only [restrictHonest] at hx
        rw [mem_support_bind_iff] at hx
        obtain ⟨v, _, hxv⟩ := hx
        dsimp only [supportHonest]
        rw [simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictHonest]
        rw [mem_support_bind_iff]
        exact ⟨v, by simp, ih v hxv⟩
      · dsimp only [embedPrimOnly] at hx
        rw [simulateQ_spec_query] at hx
        dsimp only [restrictHonest] at hx
        rw [map_eq_bind_pure_comp, bind_assoc] at hx
        simp only [Function.comp_apply, pure_bind, mem_support_bind_iff] at hx
        obtain ⟨⟨a, ha⟩, _, hxa⟩ := hx
        have hPA : PrimAnsHonest pq a := mprimAnsHonest_primAnsHonest hP hSpqr ha
        dsimp only [supportHonest]
        rw [simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictHonest]
        rw [map_eq_bind_pure_comp, bind_assoc]
        simp only [Function.comp_apply, pure_bind, mem_support_bind_iff]
        exact ⟨⟨a, hPA⟩, by simp, ih a hxa⟩

private theorem support_embedPrimOnly_subset_supportAnsAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] {MP : ModelPrimBundle ℓ Pt} {α : Type}
    (Z : OracleComp (unifSpec + primSpec) α) {x : α}
    (hx : x ∈ support
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (simulateQ (embedPrimOnly ℓ Pt) Z))) :
    x ∈ supportAnsAt (spec := primSpec) primAnsBudget Z := by
  rw [← simulateQ_restrictAnsToHonest_liftRQuery_primOnly MP] at hx
  exact support_simulateQ_subset (liftRQuery (rModeSpec_primOnly ℓ Pt)) _
    (support_simulateQ_subset
      (restrictAnsToHonest (mprimAnsHonest_shortAnsAt (ℓ := ℓ) (Pt := Pt) (MP := MP))) _ hx)

/-- `CoupPure` variant of `rPhase_exec_honest_prim` for Stage 1 (where the RHS continuation depends
on the concrete machine exit configuration `c_exit`, not just `(out_R, c_R_end)`). -/
private theorem rPhase_exec_coup_honest_prim {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {r_R r_B : ℕ} {w bankSz maxTime_R Q_R S_R maxTime_L tLim : ℕ}
    {phaseBasePC exitPC rQuerySubPC abortPC qIdxBase : ℕ}
    {rLeaves : List (Fin (mprimRegs r_R r_B) × ℕ)}
    {p_R : RAMProgram r_R} {p_L : RAMProgram (mprimRegs r_R r_B)}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {α β γ : Type} {Rel : α → β → Prop}
    {K_out : Option (List Bool × RAMCfg (mprimRegs r_R r_B)) → β}
    {F_R : Option (List Bool × RAMCfg r_R) →
      OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP)) α}
    {W_exit : List Bool → RAMCfg r_R →
      OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) γ}
    {S₀ : Set (Option (List Bool × RAMCfg r_R))}
    (hw : 8 ≤ w) (hBanksFit : 7 * bankSz < 2 ^ w)
    (hSR_fit : (S_R + 1) * (w + 1) < bankSz) (htLim : tLim ≤ maxTime_L)
    (hLeavesPow : rLeaves.length ≤ 2 ^ 7 * 256 ^ 3)
    (hSlice : LeavesSliceAt rLeaves qIdxBase phaseBasePC p_R)
    (hProg : ProgAt p_L phaseBasePC
      (compileRPhase phaseBasePC exitPC rQuerySubPC abortPC qIdxBase p_R))
    (hSubProg : ProgAt p_L rQuerySubPC (rQuerySubroutineCode .primOnly abortPC rQuerySubPC rLeaves)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (mprimRegs r_R r_B)},
      ramRunHaltsAt primSpec w p_R maxTime_R Q_R S_R primAnsBudget
        (fun s => ∀ a ∈ s, a < bankSz) post_R fuel c_R →
      RAMDataFits w c_R.data →
      RPhaseInv w bankSz c_R c_L →
      c_L.pc = phaseBasePC + c_R.pc →
      32 * c_L.time + 314 * (maxTime_R - c_R.time) + 2512 * (Q_R - c_R.queries) + 640 ≤
        32 * tLim →
      (∀ z ∈ support
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (ramExec (spec := primSpec) w p_R maxTime_R c_R))), z ∈ S₀) →
      IsQueryBoundP
        (rPhaseRemComp w p_R maxTime_R primAnsBudget W_exit c_R)
        (fun t => t.isRight = true)
        (c_L.data.regs (mCapReg 0)) →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg r_R) (c_exit : RAMCfg (mprimRegs r_R r_B)),
        some (out_R, c_R_end) ∈ S₀ →
        c_exit.pc = exitPC →
        c_R.time ≤ c_R_end.time →
        c_R.queries ≤ c_R_end.queries →
        c_R_end.time ≤ maxTime_R →
        c_R_end.queries ≤ Q_R →
        post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits w c_R_end.data →
        RPhaseInv w bankSz c_R_end c_exit →
        unpackWords w c_exit.data.mem (c_exit.data.regs mRegROutR)
          (c_exit.data.regs mRegRLen) = out_R →
        4 * bankSz ≤ c_exit.data.regs mRegROutR →
        c_exit.data.regs mRegROutR + wordsFor w (c_exit.data.regs mRegRLen) ≤ 5 * bankSz →
        32 * c_exit.time + 300 * wordsFor w (c_exit.data.regs mRegRLen) ≤
          32 * c_L.time + 314 * (c_R_end.time - c_R.time) +
            2512 * (c_R_end.queries - c_R.queries) →
        c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) →
        c_exit.touched ⊆ c_L.touched ∪ Finset.Ico (4 * bankSz) (7 * bankSz) →
        (∀ x, x < 4 * bankSz ∨ 7 * bankSz ≤ x → c_exit.data.mem x = c_L.data.mem x) →
        (∀ rg, RPreservedReg rg → c_exit.data.regs rg = c_L.data.regs rg) →
        c_exit.data.regs (mCapReg 0) = c_L.data.regs (mCapReg 0) - (c_R_end.queries - c_R.queries) →
        c_exit.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) →
        CoupPure Rel
          (F_R (some (out_R, c_R_end)))
          (K_out <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (ramExec (spec := MPrimGA ℓ Pt) w p_L maxTime_L c_exit))) →
      CoupPure Rel
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (ramExec (spec := primSpec) w p_R maxTime_R c_R)) >>= F_R)
        (K_out <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) w p_L maxTime_L c_L))
  | 0, _, _, hH, _, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, c_R, c_L, hH, hFits, hRel, hpc, hTime, hSubS₀, hCap, hExit => by
      have hqR_le : c_R.queries ≤ Q_R := hH.2.1
      have liftExit : ∀ {c_R' : RAMCfg r_R} {c_L' : RAMCfg (mprimRegs r_R r_B)} {dq : ℕ},
          c_R.time < c_R'.time → c_R'.queries = c_R.queries + dq →
          32 * c_L'.time ≤ 32 * c_L.time + 314 * (c_R'.time - c_R.time) + 2512 * dq →
          c_L'.queries = c_L.queries + dq →
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (4 * bankSz) (7 * bankSz) →
          (∀ x, x < 4 * bankSz ∨ 7 * bankSz ≤ x → c_L'.data.mem x = c_L.data.mem x) →
          (∀ rg, RPreservedReg rg → c_L'.data.regs rg = c_L.data.regs rg) →
          c_L'.data.regs (mCapReg 0) = c_L.data.regs (mCapReg 0) - dq →
          c_L'.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) →
          ∀ out_R c_R_end c_ex, some (out_R, c_R_end) ∈ S₀ → c_ex.pc = exitPC →
            c_R'.time ≤ c_R_end.time → c_R'.queries ≤ c_R_end.queries →
            c_R_end.time ≤ maxTime_R → c_R_end.queries ≤ Q_R →
            post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ → RAMDataFits w c_R_end.data →
            RPhaseInv w bankSz c_R_end c_ex →
            unpackWords w c_ex.data.mem (c_ex.data.regs mRegROutR) (c_ex.data.regs mRegRLen) = out_R →
            4 * bankSz ≤ c_ex.data.regs mRegROutR →
            c_ex.data.regs mRegROutR + wordsFor w (c_ex.data.regs mRegRLen) ≤ 5 * bankSz →
            32 * c_ex.time + 300 * wordsFor w (c_ex.data.regs mRegRLen) ≤
              32 * c_L'.time + 314 * (c_R_end.time - c_R'.time) + 2512 * (c_R_end.queries - c_R'.queries) →
            c_ex.queries = c_L'.queries + (c_R_end.queries - c_R'.queries) →
            c_ex.touched ⊆ c_L'.touched ∪ Finset.Ico (4 * bankSz) (7 * bankSz) →
            (∀ x, x < 4 * bankSz ∨ 7 * bankSz ≤ x → c_ex.data.mem x = c_L'.data.mem x) →
            (∀ rg, RPreservedReg rg → c_ex.data.regs rg = c_L'.data.regs rg) →
            c_ex.data.regs (mCapReg 0) = c_L'.data.regs (mCapReg 0) - (c_R_end.queries - c_R'.queries) →
            c_ex.data.regs (mCapReg 1) = c_L'.data.regs (mCapReg 1) →
            CoupPure Rel (F_R (some (out_R, c_R_end)))
              (K_out <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                (ramExec (spec := MPrimGA ℓ Pt) w p_L maxTime_L c_ex)) :=
        fun htLt hqR' htL2 hqL' hTc hMOut hPr hC0N hC1N out_R c_R_end c_ex hs0 h1 htM hqM h2 h3 h4 h5 h6 h7 h8 h9 htE2 h11 h12 h13 h14 hC0 hC1 =>
          hExit out_R c_R_end c_ex hs0 h1 (by omega) (by omega) h2 h3 h4 h5 h6 h7 h8 h9
            (by omega) (by omega)
            (fun x hx => by rcases Finset.mem_union.1 (h12 hx) with hx1 | hx2; exact hTc hx1; exact Finset.mem_union_right _ hx2)
            (fun a ha => (h13 a ha).trans (hMOut a ha))
            (fun rg hP => (h14 rg hP).trans (hPr rg hP))
            (by rw [hC0, hC0N]; omega) (hC1.trans hC1N)
      rcases rPhase_step_classify (rModeSpec_primOnly ℓ Pt) hw hBanksFit hSR_fit htLim hLeavesPow
          hSlice hProg hSubProg hH hFits hRel hpc hTime with
        ⟨c_R', c_L', hH', hFits', hExecR, hExecL, hRel', hpc', ⟨htLt, htLe⟩, htL2,
          ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapEq⟩ |
        ⟨s, nextR, nextL, hSimR, hSimL, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, hExecR, hExecL, ⟨htEnd, hqEnd, hPost⟩,
          hFitsEnd, hRelEnd, hpcEx, hOutEq, ⟨hOB1, hOB2⟩, htLtEx, htEx2,
          ⟨hqREx, hqLEx⟩, hTcEx, hMOutEx, hPrEx, hCapEx⟩ |
        ⟨q_R, _, _, hSimR, hCapZero, _, _, _, _, _, _, _⟩ |
        ⟨q_R, nextR, nextL, _, hSimR, hSimL, hBr⟩
      · rw [hExecR, hExecL]
        exact rPhase_exec_coup_honest_prim MP hw hBanksFit hSR_fit htLim hLeavesPow hSlice hProg hSubProg
          hH' hFits' hRel' hpc' (by clear hpc hpc'; omega)
          (fun z hz => hSubS₀ z (by rwa [hExecR]))
          (by rw [hCapEq 0]; unfold rPhaseRemComp; rw [← hExecR]; exact hCap)
          (liftExit (dq := 0) htLt (by omega) (by omega) (by omega) hTc hMOut hPr (by rw [hCapEq 0]; omega) (hCapEq 1))
      · have hStepR_hon :
            simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
              (simulateQ (embedPrimOnly ℓ Pt)
                (ramExec (spec := primSpec) w p_R maxTime_R c_R)) =
            (OracleSpec.query
              (spec := unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP))
              (.inl (c_R.data.regs s)) :
              OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP)) _) >>= fun v =>
              simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                (simulateQ (embedPrimOnly ℓ Pt)
                  (ramExec (spec := primSpec) w p_R maxTime_R (nextR v))) := by
          rw [← simulateQ_restrictAnsToHonest_liftRQuery_primOnly MP, hSimR,
              simulateQ_bind, simulateQ_spec_query]
          dsimp only [liftRQuery]
          simp only [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictAnsToHonest]
          exact bind_congr fun v => simulateQ_restrictAnsToHonest_liftRQuery_primOnly MP _
        have hStepL_hon := shcr_ramExec_honest_rand MP K_out hSimL
        rw [hStepR_hon, hStepL_hon, bind_assoc]
        refine CoupPure.bind (CoupPure.refl _) fun v _ hv => ?_
        subst hv
        obtain ⟨hH', hFits', hRel', hpc', ⟨htLt, htLe⟩, htL2, ⟨hqR', hqL'⟩,
          hTc, hMOut, hPr, hCapEq⟩ := hBr v
        have hCapV : IsQueryBoundP (rPhaseRemComp w p_R maxTime_R primAnsBudget W_exit (nextR v))
            (fun t => t.isRight = true) ((nextL v).data.regs (mCapReg 0)) := by
          have hCj := hCap; unfold rPhaseRemComp at hCj
          rw [hSimR, bind_assoc, isQueryBoundP_query_bind_iff] at hCj
          have hSubV := hCj.2 v; simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hSubV
          rwa [hCapEq 0]
        exact rPhase_exec_coup_honest_prim MP hw hBanksFit hSR_fit htLim hLeavesPow hSlice hProg hSubProg
          hH' hFits' hRel' hpc' (by clear hpc hpc'; omega)
          (fun z hz => hSubS₀ z (by rw [hStepR_hon, mem_support_bind_iff]; exact ⟨v, by simp, hz⟩))
          hCapV
          (liftExit (dq := 0) htLt (by omega) (by omega) (by omega) hTc hMOut hPr (by rw [hCapEq 0]; omega) (hCapEq 1))
      · have hMemS₀ : some (out_R, c_R_end) ∈ S₀ :=
          hSubS₀ _ (by rw [hExecR]; simp)
        rw [hExecR, hExecL, simulateQ_pure, simulateQ_pure, pure_bind]
        exact hExit out_R c_R_end c_exit hMemS₀ hpcEx
          (by clear hpc hpcEx; omega) (by clear hpc hpcEx; omega) htEnd hqEnd hPost
          hFitsEnd hRelEnd hOutEq hOB1 hOB2
          (by clear hpc hpcEx; omega) (by clear hpc hpcEx; omega) hTcEx hMOutEx hPrEx
          (by rw [hCapEx 0, hqREx, Nat.sub_self, Nat.sub_zero])
          (hCapEx 1)
      · exfalso
        have hCj := hCap
        unfold rPhaseRemComp at hCj
        dsimp only [rModeSpec_primOnly] at hCapZero
        rw [hSimR, bind_assoc, hCapZero, isQueryBoundP_query_bind_iff] at hCj
        simp at hCj
      · let ansOf : { a : (MPrimGA ℓ Pt).Range (.inl q_R) //
            MPrimAnsHonest ℓ Pt MP (.inl q_R) a } →
            { a : (MPrimGA ℓ Pt).Range (.inl q_R) //
              ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (.inl q_R) a } :=
          fun s => ⟨s.1, mprimAnsHonest_shortAnsAt (.inl q_R) s.1 s.2⟩
        have hStepR_hon :
            simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
              (simulateQ (embedPrimOnly ℓ Pt)
                (ramExec (spec := primSpec) w p_R maxTime_R c_R)) =
            (OracleSpec.query
              (spec := unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP))
              (.inr (.inl q_R)) :
              OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP)) _) >>= fun s =>
              simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                (simulateQ (embedPrimOnly ℓ Pt)
                  (ramExec (spec := primSpec) w p_R maxTime_R
                    (nextR ⟨(rModeSpec_primOnly ℓ Pt).castAns q_R (ansOf s).1,
                      ((rModeSpec_primOnly ℓ Pt).shortAns_iff q_R (ansOf s).1).1 (ansOf s).2⟩))) := by
          rw [← simulateQ_restrictAnsToHonest_liftRQuery_primOnly MP, hSimR,
              simulateQ_bind, simulateQ_spec_query]
          dsimp only [liftRQuery]
          rw [bind_map_left]
          simp only [simulateQ_bind, simulateQ_spec_query]
          dsimp only [rModeSpec_primOnly, restrictAnsToHonest]
          rw [map_eq_bind_pure_comp, bind_assoc]
          simp only [Function.comp_apply, pure_bind]
          exact bind_congr fun s => simulateQ_restrictAnsToHonest_liftRQuery_primOnly MP _
        have hStepL_hon :
            K_out <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
              (ramExec (spec := MPrimGA ℓ Pt) w p_L maxTime_L c_L) =
            (query (spec := unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP)) (.inr (.inl q_R))) >>= fun s =>
              K_out <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                (ramExec (spec := MPrimGA ℓ Pt) w p_L maxTime_L (nextL (ansOf s))) :=
          shcr_ramExec_honest_mprim MP K_out hSimL
        rw [hStepR_hon, hStepL_hon, bind_assoc]
        refine CoupPure.bind (CoupPure.refl _) fun s _ hs => ?_
        subst hs
        obtain ⟨hH', hFits', hRel', hpc', ⟨htLt, htLe⟩, htL2, ⟨hqR', hqL'⟩,
          hTc, hMOut, hPr, hCapUpd⟩ := hBr (ansOf s)
        have hqLe' : (nextR ⟨(rModeSpec_primOnly ℓ Pt).castAns q_R (ansOf s).1,
            ((rModeSpec_primOnly ℓ Pt).shortAns_iff q_R (ansOf s).1).1 (ansOf s).2⟩).queries ≤ Q_R := by
          cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.1
        have h1Ne : (1 : Fin 4) ≠ (rModeSpec_primOnly ℓ Pt).rClsOf q_R := by
          dsimp [rModeSpec_primOnly]; decide
        have hC1Next : (nextL (ansOf s)).data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) := by
          rw [hCapUpd 1]; simp [h1Ne]
        have hC0Next : (nextL (ansOf s)).data.regs (mCapReg 0) = c_L.data.regs (mCapReg 0) - 1 := by
          rw [hCapUpd 0]; rfl
        have hCapS : IsQueryBoundP
            (rPhaseRemComp w p_R maxTime_R primAnsBudget W_exit
              (nextR ⟨(rModeSpec_primOnly ℓ Pt).castAns q_R (ansOf s).1,
                ((rModeSpec_primOnly ℓ Pt).shortAns_iff q_R (ansOf s).1).1 (ansOf s).2⟩))
            (fun t => t.isRight = true) ((nextL (ansOf s)).data.regs (mCapReg 0)) := by
          have hCj := hCap; unfold rPhaseRemComp at hCj
          rw [hSimR, bind_assoc, isQueryBoundP_query_bind_iff] at hCj
          have hSubA := hCj.2 ⟨(rModeSpec_primOnly ℓ Pt).castAns q_R (ansOf s).1,
            ((rModeSpec_primOnly ℓ Pt).shortAns_iff q_R (ansOf s).1).1 (ansOf s).2⟩
          simp only [Sum.isRight_inr, ↓reduceIte] at hSubA; rwa [hC0Next]
        exact rPhase_exec_coup_honest_prim MP hw hBanksFit hSR_fit htLim hLeavesPow hSlice hProg hSubProg
          hH' hFits' hRel' hpc' (by clear hpc hpc'; omega)
          (fun z hz => hSubS₀ z (by rw [hStepR_hon, mem_support_bind_iff]; exact ⟨s, by simp, hz⟩))
          hCapS
          (liftExit (dq := 1) htLt hqR' (by omega) hqL' hTc hMOut hPr hC0Next hC1Next)

/-- **Exact `restrictHonest (MPrimAnsHonest ℓ Pt MP)` simulation for `compileRPhase`**
(`rModeSpec_primOnly ℓ Pt`), ruling out `queryCapAbort` along any `IsQueryBoundP` witness `W_exit`
and tracking `mCapReg 0` decrement `= c_R_end.queries - c_R.queries` plus `mCapReg 1` preservation! -/
private theorem rPhase_exec_honest_prim {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {r_R r_B : ℕ} {w bankSz maxTime_R Q_R S_R maxTime_L tLim : ℕ}
    {phaseBasePC exitPC rQuerySubPC abortPC qIdxBase : ℕ}
    {rLeaves : List (Fin (mprimRegs r_R r_B) × ℕ)}
    {p_R : RAMProgram r_R} {p_L : RAMProgram (mprimRegs r_R r_B)}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {β γ : Type}
    {K_out : Option (List Bool × RAMCfg (mprimRegs r_R r_B)) → β}
    {F_R : Option (List Bool × RAMCfg r_R) →
      OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP)) β}
    {W_exit : List Bool → RAMCfg r_R →
      OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) γ}
    {S₀ : Set (Option (List Bool × RAMCfg r_R))}
    (hw : 8 ≤ w) (hBanksFit : 7 * bankSz < 2 ^ w)
    (hSR_fit : (S_R + 1) * (w + 1) < bankSz) (htLim : tLim ≤ maxTime_L)
    (hLeavesPow : rLeaves.length ≤ 2 ^ 7 * 256 ^ 3)
    (hSlice : LeavesSliceAt rLeaves qIdxBase phaseBasePC p_R)
    (hProg : ProgAt p_L phaseBasePC
      (compileRPhase phaseBasePC exitPC rQuerySubPC abortPC qIdxBase p_R))
    (hSubProg : ProgAt p_L rQuerySubPC (rQuerySubroutineCode .primOnly abortPC rQuerySubPC rLeaves)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (mprimRegs r_R r_B)},
      ramRunHaltsAt primSpec w p_R maxTime_R Q_R S_R primAnsBudget
        (fun s => ∀ a ∈ s, a < bankSz) post_R fuel c_R →
      RAMDataFits w c_R.data →
      RPhaseInv w bankSz c_R c_L →
      c_L.pc = phaseBasePC + c_R.pc →
      32 * c_L.time + 314 * (maxTime_R - c_R.time) + 2512 * (Q_R - c_R.queries) + 640 ≤
        32 * tLim →
      (∀ z ∈ support
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (ramExec (spec := primSpec) w p_R maxTime_R c_R))), z ∈ S₀) →
      IsQueryBoundP
        (rPhaseRemComp w p_R maxTime_R primAnsBudget W_exit c_R)
        (fun t => t.isRight = true)
        (c_L.data.regs (mCapReg 0)) →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg r_R) (c_exit : RAMCfg (mprimRegs r_R r_B)),
        some (out_R, c_R_end) ∈ S₀ →
        c_exit.pc = exitPC →
        c_R.time ≤ c_R_end.time →
        c_R.queries ≤ c_R_end.queries →
        c_R_end.time ≤ maxTime_R →
        c_R_end.queries ≤ Q_R →
        post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits w c_R_end.data →
        RPhaseInv w bankSz c_R_end c_exit →
        unpackWords w c_exit.data.mem (c_exit.data.regs mRegROutR)
          (c_exit.data.regs mRegRLen) = out_R →
        4 * bankSz ≤ c_exit.data.regs mRegROutR →
        c_exit.data.regs mRegROutR + wordsFor w (c_exit.data.regs mRegRLen) ≤ 5 * bankSz →
        32 * c_exit.time + 300 * wordsFor w (c_exit.data.regs mRegRLen) ≤
          32 * c_L.time + 314 * (c_R_end.time - c_R.time) +
            2512 * (c_R_end.queries - c_R.queries) →
        c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries) →
        c_exit.touched ⊆ c_L.touched ∪ Finset.Ico (4 * bankSz) (7 * bankSz) →
        (∀ x, x < 4 * bankSz ∨ 7 * bankSz ≤ x → c_exit.data.mem x = c_L.data.mem x) →
        (∀ rg, RPreservedReg rg → c_exit.data.regs rg = c_L.data.regs rg) →
        c_exit.data.regs (mCapReg 0) = c_L.data.regs (mCapReg 0) - (c_R_end.queries - c_R.queries) →
        c_exit.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) →
        K_out <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (ramExec (spec := MPrimGA ℓ Pt) w p_L maxTime_L c_exit) =
          F_R (some (out_R, c_R_end))) →
      K_out <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) w p_L maxTime_L c_L) =
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (ramExec (spec := primSpec) w p_R maxTime_R c_R)) >>= F_R := by
  intro fuel c_R c_L hH hFits hRel hpc hTime hSubS₀ hCap hExit
  exact (CoupPure.eq <| rPhase_exec_coup_honest_prim (Rel := Eq) MP hw hBanksFit hSR_fit htLim
    hLeavesPow hSlice hProg hSubProg hH hFits hRel hpc hTime hSubS₀ hCap
    fun out_R c_R_end c_exit h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
      CoupPure.of_eq (hExit out_R c_R_end c_exit h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19).symm).symm

@[expose] def decodeChooseOut {r : ℕ} :
    Option (List Bool × RAMCfg r) → Bytes × RAMSnapshot r
  | some (out, c) => (decodeOrDefault ([] : Bytes) out, ⟨c.data, c.touched⟩)
  | none => ([], RAMSnapshot.empty r)

private theorem mprimShcrChooseW_eq_map_ramExec {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) (T_H : ℕ) (ps : Bytes × Bytes)
    {c_L0 : RAMCfg (mprimRegs R.r r_B)}
    (hLoad : ramLoad P.w (RAMSnapshot.empty (mprimRegs R.r r_B)) (BitCodec.encode ps) = some c_L0) :
    mprimShcrChooseW ℓ Pt P R p_B T_H ps =
      decodeChooseOut <$>
        ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L0 := by
  unfold mprimShcrChooseW
  rw [evalRAMPhase_eq_ramExec_pure hLoad, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
  refine congrArg (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L0 >>= ·)
    (funext fun o => ?_)
  rcases o with _ | ⟨out, c⟩
  · rfl
  · rfl

private theorem mprimShcrFindW_eq_map_ramExec {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) (T_H : ℕ) (st : RAMSnapshot (mprimRegs R.r r_B)) (sc : Bytes × Bytes)
    {c_L0 : RAMCfg (mprimRegs R.r r_B)}
    (hLoad : ramLoad P.w st (BitCodec.encode sc) = some c_L0) :
    mprimShcrFindW ℓ Pt P R p_B T_H st sc =
      decodeExecOut ([] : Bytes) <$>
        ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) T_H c_L0 := by
  unfold mprimShcrFindW
  rw [evalRAMPhase_eq_ramExec_pure hLoad, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
  refine congrArg (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) T_H c_L0 >>= ·)
    (funext fun o => ?_)
  rcases o with _ | ⟨out, c⟩
  · rfl
  · simp only [Function.comp_apply, pure_bind, decodeOrDefault, decodeExecOut]
    rcases BitCodec.decode (α := Bytes) out with _ | ⟨_, _⟩ <;> rfl

private theorem runRAMStage1Loop_liftM_bind_local2 {ιG ιW₁ : Type} {G : OracleSpec ιG}
    {W_chal₁ : OracleSpec ιW₁} {α Ch aOut : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    MainSecurity.runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh
        cAOut ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W_chal₁) α) >>= fun a =>
        MainSecurity.runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game
          cCh cAOut (k a) fuel snap := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change MainSecurity.runRAMStage1Loop w M handlePreP tPre chDoneP tCD game cCh cAOut
          ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
              OracleComp (unifSpec + G) (unifSpec.Range u)) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + G) α) >>= k) fuel snap =
        ((OracleSpec.query (spec := unifSpec + W_chal₁) (.inl u) :
            OracleComp (unifSpec + W_chal₁) (unifSpec.Range u)) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + W_chal₁) α) >>= fun a =>
            MainSecurity.runRAMStage1Loop w M handlePreP tPre chDoneP tCD game cCh cAOut (k a)
              fuel snap)
      dsimp only [MainSecurity.runRAMStage1Loop]
      simp only [OracleComp.construct_query_bind]
      exact bind_congr fun v => ih v

private theorem isQueryBoundP_restrictAnsAt_liftM_bind {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α β : Type}
    {m : ProbComp α} {K : α → OracleComp (unifSpec + W) β}
    {c : ℕ} {a : α}
    (ha : a ∈ support m)
    (h : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW)
        ((liftM m : OracleComp (unifSpec + W) α) >>= K))
      (fun t => t.isRight = true) c) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW) (K a))
      (fun t => t.isRight = true) c :=
  isQueryBoundP_mono_pred _
    (fun t ht => by cases t <;> simp [liftPred] at ht ⊢)
    (KeyIndMPrimLink.isQueryBoundP_restrictAnsAt_liftM_bind (p := fun _ => true) ha
      (isQueryBoundP_mono_pred _
        (fun t ht => by cases t <;> simp [liftPred] at ht ⊢) h))

/-! ### §4B. `ShcrRelMach` & Stage-2 Honest Simulation (`stage2_honest_eq`) -/

/-- Core Stage-1 -> Stage-2 coupling relation (before attaching `RAMDataFits P.w σ.data` from
top-level `ramDataFits_ramRunWithin` at `stage1_honest_coup`). -/
private def ShcrRelMachCore {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (b : QueryBudget) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) (dBOut : Bool)
    (T_exec c_exec W_exec Sp_B S_R qRes qFin : ℕ) (qPostK : Fin 2 → ℕ)
    (mid : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r)
    (σ : RAMSnapshot (mprimRegs R.r r_B)) : Prop :=
  σ.data.regs (mCapReg 0) ≤ P.cap0 ∧
  σ.data.regs (mCapReg 1) ≤ P.cap1 ∧
  match mid with
  | .done bOut snapR =>
      σ.data.regs mRegPaused = (if bOut then 1 else 0) ∧
      RAMDataFits P.w snapR.data ∧
      (∀ i : Fin R.r, σ.data.regs (mEmbR i) = snapR.data.regs i) ∧
      (∀ j < P.bankSz, σ.data.mem (4 * P.bankSz + j) = snapR.data.mem j) ∧
      RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none qFin
        (keyIndNIO P.n) S_R pqPrimAnsBudget bOut snapR ∧
      (∀ x₂ : Bytes × Bytes,
        ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) (.done bOut snapR)
              x₂ b.q_total))
          (fun q => q.isRight = true) (σ.data.regs (mCapReg 0)))
  | .paused (.inr kq) snapR k_X =>
      ∃ (fuel_B c_mp_rem W_rem : ℕ) (c_B : RAMCfg r_B)
        (ptr len outR outLen : Fin r_B) (kSite : ℕ)
        (nextB : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } →
          RAMCfg r_B)
        (k_oa : KeyIndResponse → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
        (rem : Fin 2 → ℕ)
        (hkSite : kSite < (advQuerySitesAux 0 p_B).length),
        σ.data.regs mRegPaused = 2 ∧
        c_mp_rem ≤ c_exec ∧
        c_mp_rem ≤ σ.data.regs (mCapReg 1) ∧
        W_rem ≤ W_exec ∧
        rem 0 ≤ keyIndKindCounts b 0 ∧
        rem 1 ≤ keyIndKindCounts b 1 ∧
        σ.data.regs mRegRem0 = rem 0 ∧
        σ.data.regs mRegRem1 = rem 1 ∧
        σ.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length ∧
        1 + (BitCodec.encode kq).length ≤ P.n + 1 ∧
        (∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
          σ.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj) ∧
        σ.data.regs mRegAOut = c_B.data.regs outR ∧
        σ.data.regs mRegARet = kSite ∧
        (advQuerySitesAux 0 p_B)[kSite]'hkSite = (c_B.pc, ptr, len, outR, outLen) ∧
        (∀ j : Fin r_B, σ.data.regs (mEmbB j) = c_B.data.regs j) ∧
        (∀ a < P.saveLowWords, σ.data.mem (P.saveLowBase + a) = c_B.data.mem a) ∧
        (∀ a, P.saveLowWords ≤ a ∧ a < 4 * P.bankSz → σ.data.mem a = c_B.data.mem a) ∧
        RAMDataFits P.w snapR.data ∧
        (∀ i : Fin R.r, σ.data.regs (mEmbR i) = snapR.data.regs i) ∧
        (∀ j < P.bankSz, σ.data.mem (4 * P.bankSz + j) = snapR.data.mem j) ∧
        RAMStage2PausedHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
          rem qRes qPostK qFin P.n (keyIndNIO P.n) S_R pqPrimAnsBudget kq snapR ∧
        RAMStage2PausedHonestResp (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
          rem P.n ShcrIn₂Honest PrimAnsHonest ([] : Bytes) kq snapR ∧
        (∀ r : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r },
          let bits := (true :: BitCodec.encode kq) ++ BitCodec.encode r.1
          let ws := packBits P.w bits
          c_B.data.regs outR + ws.length ≤ 4 * P.bankSz ∧
          nextB r =
            { pc := c_B.pc + 1
              data := ⟨Function.update c_B.data.regs outLen bits.length,
                writeWords c_B.data.mem (c_B.data.regs outR) ws⟩
              time := c_B.time + 1 + wordsFor P.w (c_B.data.regs len) + ws.length
              queries := c_B.queries + 1
              touched := c_B.touched ∪
                Finset.Ico (c_B.data.regs ptr)
                  (c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len)) ∪
                Finset.Ico (c_B.data.regs outR) (c_B.data.regs outR + ws.length) } ∧
          (nextB r).time ≤ T_exec ∧
          ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec (b.q_total + c_exec) Sp_B
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
            (fun touched => ∀ a ∈ touched, a < 4 * P.bankSz)
            (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
            fuel_B (nextB r) ∧
          ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
            (fun rawLen bs => match bs with
              | false :: _ => True
              | _ => rawLen ≤ P.n + 1 ∧ ∃ kq' : KeyIndQuery S, bs = true :: BitCodec.encode kq')
            p_B T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B (nextB r) ∧
          ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B W_rem (nextB r) ∧
          RAMDataFits P.w (nextB r).data ∧
          eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
            (decodeExecOut dBOut <$>
              ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec (nextB r))
            (k_X r.1) ∧
          eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
            (decodeExecOut dBOut <$>
              ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec (nextB r))
            (k_oa r.1) ∧
          IsQueryBoundP (k_oa r.1) (fun t => t matches .inr (.inl _)) c_mp_rem ∧
          AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total rem P.n
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa r.1))) ∧
        (∀ x₂ : Bytes × Bytes,
          ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
              (R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S))
                (.paused kq snapR
                  (fun r => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa r)))
                x₂ b.q_total))
            (fun q => q.isRight = true) (σ.data.regs (mCapReg 0)))
  | .paused (.inl _) _ _ => False

/-- Exact machine-state coupling relation between `mprimStage1`'s `RAMTransducerMid` and
`mprimShcrChooseW`'s `RAMSnapshot` along honest `MPrimAnsHonest` executions. -/
private def ShcrRelMach {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (b : QueryBudget) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) (dBOut : Bool)
    (T_exec c_exec W_exec Sp_B S_R qRes qFin : ℕ) (qPostK : Fin 2 → ℕ)
    (mid : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r)
    (σ : RAMSnapshot (mprimRegs R.r r_B)) : Prop :=
  RAMDataFits P.w σ.data ∧
  ShcrRelMachCore S b ℓ MP P R p_B dBOut T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK mid σ

private theorem stage2_finish_honest {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H qFin S_R : ℕ} {p_B : RAMProgram r_B}
    {snapR : RAMSnapshot R.r} {bOut : Bool} {x₂ : Bytes × Bytes}
    {c_R0 : RAMCfg R.r} {c_fin : RAMCfg (mprimRegs R.r r_B)}
    (hLay : ShcrLayoutOK P R p_B)
    (h7TH : 7 ≤ T_H)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLoadR : ramLoad P.w snapR (bOut :: BitCodec.encode x₂) = some c_R0)
    (hFitsR : RAMDataFits P.w c_R0.data)
    (hRelR : RPhaseInv P.w P.bankSz c_R0 c_fin)
    (hpc : c_fin.pc = finPhase2PC (r_B := r_B) R)
    (hTime : 32 * c_fin.time + 314 * R.tFin + 2512 * qFin + 640 ≤ 32 * (T_H - 7))
    (hPhaseFin : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.finishP R.tFin qFin S_R
      pqPrimAnsBudget
      (fun outBits snap' =>
        (∀ a ∈ snap'.touched, a < S_R) ∧
        (∃ out tail, (shcrWire (keyIndGame S)).cOut.decode outBits = some (out, tail)))
      snapR ((shcrWire (keyIndGame S)).cAOut.encode bOut ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂))
    (hCapFin : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
        (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snapR
          ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
            (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>=
          fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
      (fun q => q.isRight = true) (c_fin.data.regs (mCapReg 0))) :
    decodeExecOut ([] : Bytes) <$>
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) T_H c_fin) =
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (simulateQ (embedPrimOnly ℓ Pt)
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snapR
            ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
              (shcrWire (keyIndGame S)).cIn₂.encode x₂)) >>=
          fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) := by
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, sFin, sPostFin, sSub2, _, _, _⟩ :=
    mprimShcrProg2_segments P R p_B
  obtain ⟨_, _, slFin⟩ := rLeaves2_slices (r_B := r_B) R
  have hEncEq : (shcrWire (keyIndGame S)).cAOut.encode bOut ++
      (shcrWire (keyIndGame S)).cIn₂.encode x₂ = bOut :: BitCodec.encode x₂ := by
    cases bOut <;> rfl
  rw [hEncEq] at hPhaseFin hCapFin ⊢
  have hRunFin := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR
    (fun _ _ hp => hp.1) hPhaseFin
  obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
  have hRHS_eq :
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (simulateQ (embedPrimOnly ℓ Pt)
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snapR
            (bOut :: BitCodec.encode x₂)) >>=
          fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (simulateQ (embedPrimOnly ℓ Pt)
          (ramExec (spec := primSpec) P.w R.finishP R.tFin c_R0)) >>=
        fun o =>
          let outBits := match o with | some (out, _) => out | none => []
          pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits) := by
    rw [evalRAMPhase_eq_ramExec_pure hLoadR]
    simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
    refine bind_congr fun o => ?_
    rcases o with _ | ⟨out, c⟩ <;> rfl
  rw [hRHS_eq]
  have hRemCap := isQueryBoundP_rPhaseRemComp_of_evalRAMPhase_bind hLoadR
    (fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) hCapFin
  refine rPhase_exec_honest_prim MP (S₀ := Set.univ) hw8 hBanks7 hSR_fit (Nat.sub_le T_H 7)
    hLay.leaves2_le slFin sFin sSub2 hRunFin hFitsR hRelR
    (by rw [hpc, hpcR0, Nat.add_zero])
    (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTime)
    (fun _ _ => Set.mem_univ _)
    hRemCap
    (fun out_R _ c_exit _ hpcEx _ _ _ _ _ _ _ hOutEq _ hOB2 htEx2 _ _ _ _ _ _ => ?_)
  obtain ⟨c_end, hExHalt, _, _, _⟩ :=
    exec_postExit_halt (spec := MPrimGA ℓ Pt) (maxTime := T_H) (by omega) hB16 sPostFin hpcEx hOB2
      hOutEq (tLim := T_H - 7) (by rw [htR0, hqR0] at htEx2; omega) (by omega)
  rw [hExHalt, simulateQ_pure, map_pure]
  dsimp only [decodeExecOut, shcrWire, MainSecurity.nativeWire, WireCodec.decodeOut, decodeOrDefault]
  rcases BitCodec.decode (α := Bytes) out_R with _ | ⟨_, _⟩ <;> rfl

private abbrev Stage2HonestGoal {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (b : QueryBudget) (ℓ : ℕ)
    (MP : ModelPrimBundle ℓ Pt)
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer)
    {r_B : ℕ} (T_H T_exec c_exec Sp_B S_R qFin : ℕ)
    (useUnif : Bool) (stepMax qPostK : Fin 2 → ℕ)
    (p_B : RAMProgram r_B) (dBOut : Bool) (x₂ : Bytes × Bytes)
    (fuel_B : ℕ) : Prop :=
  ∀ {c_mp_rem W_rem fuel_R : ℕ} {rem : Fin 2 → ℕ}
    {snapR : RAMSnapshot R.r} {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs R.r r_B)}
    {X_rem oa_spec : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool},
    ShcrAdvHalts Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B c_B →
    ShcrAdvCanon Pt S ℓ P p_B T_exec fuel_B c_B →
    ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B W_rem c_B →
    RAMDataFits P.w c_B.data →
    ShcrSysInv P c_L.data →
    AdvPhaseInv .shifted P.w P.bankSz c_B c_L →
    c_L.pc = advBase2PC (r_B := r_B) R + c_B.pc →
    c_L.data.regs mRegQF = fuel_R ∧ fuel_R < 2 ^ P.w →
    c_L.data.regs mRegRem0 = rem 0 ∧ rem 0 < 2 ^ P.w →
    c_L.data.regs mRegRem1 = rem 1 ∧ rem 1 < 2 ^ P.w →
    c_L.data.regs mRegIn2Len = (BitCodec.encode x₂).length →
    (∀ j (hj : j < (packBits P.w (BitCodec.encode x₂)).length),
      c_L.data.mem (P.saveIn2Base + j) = (packBits P.w (BitCodec.encode x₂))[j]'hj) →
    RAMDataFits P.w snapR.data →
    (∀ i : Fin R.r, c_L.data.regs (mEmbR i) = snapR.data.regs i) →
    (∀ j < P.bankSz, c_L.data.mem (4 * P.bankSz + j) = snapR.data.mem j) →
    RAMStage2PostLoopHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2
      qPostK qFin P.n S_R pqPrimAnsBudget x₂ fuel_R rem snapR →
    RAMStage2PostLoopHonestResp (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 P.n
      PrimAnsHonest fuel_R rem snapR →
    shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem P.n c_B c_L ≤
      32 * (T_H - 7) →
    eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
      (decodeExecOut dBOut <$>
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B) X_rem →
    eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
      (decodeExecOut dBOut <$>
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B) oa_spec →
    IsQueryBoundP oa_spec (fun t => t matches .inr (.inl _)) c_mp_rem →
    c_mp_rem ≤ c_L.data.regs (mCapReg 1) →
    AdvGameBounded (shcrWire (keyIndGame S)).game fuel_R rem P.n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa_spec) →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
        (MainSecurity.runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
          (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
          (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa_spec) fuel_R snapR >>=
          fun (bOut, snap₂) =>
            evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
              ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>=
              fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
      (fun q => q.isRight = true) (c_L.data.regs (mCapReg 0)) →
    decodeExecOut ([] : Bytes) <$>
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) T_H c_L) =
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
          (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
          (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
          X_rem fuel_R snapR >>=
          fun (bOut, snap₂) =>
            simulateQ (embedPrimOnly ℓ Pt)
              (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
                ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                  (shcrWire (keyIndGame S)).cIn₂.encode x₂)) >>=
              fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits))

private theorem stage2_advLoop_honest_keyInd {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec Sp_B S_R qFin : ℕ}
    {useUnif : Bool} {stepMax qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B} {dBOut : Bool} {x₂ : Bytes × Bytes}
    (hLay : ShcrLayoutOK P R p_B)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLen2 : R.tPostK.length = 2)
    (hStepS : useUnif = false →
      ∀ k : Fin 2, stepMax k = max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n)
    (hx₂ : (BitCodec.encode x₂).length ≤ ramWireMin)
    {fuel_B c_mp_rem W_rem fuel_R : ℕ} {rem : Fin 2 → ℕ}
    {snapR : RAMSnapshot R.r} {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs R.r r_B)}
    {X_rem oa_spec : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (ih : Stage2HonestGoal S b ℓ MP P R T_H T_exec c_exec Sp_B S_R qFin
      useUnif stepMax qPostK p_B dBOut x₂ fuel_B)
    (hSys : ShcrSysInv P c_L.data)
    (hQF : c_L.data.regs mRegQF = fuel_R) (hQFFit : fuel_R < 2 ^ P.w)
    (hR0 : c_L.data.regs mRegRem0 = rem 0) (hR0Fit : rem 0 < 2 ^ P.w)
    (hR1 : c_L.data.regs mRegRem1 = rem 1) (hR1Fit : rem 1 < 2 ^ P.w)
    (hIn2Len : c_L.data.regs mRegIn2Len = (BitCodec.encode x₂).length)
    (hIn2Mem : ∀ j (hj : j < (packBits P.w (BitCodec.encode x₂)).length),
      c_L.data.mem (P.saveIn2Base + j) = (packBits P.w (BitCodec.encode x₂))[j]'hj)
    (hFitsSnap : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c_L.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c_L.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hLoop2 : RAMStage2PostLoopHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2
      qPostK qFin P.n S_R pqPrimAnsBudget x₂ fuel_R rem snapR)
    (hHon2 : RAMStage2PostLoopHonestResp (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 P.n
      PrimAnsHonest fuel_R rem snapR)
    (hPot : shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem P.n c_B c_L ≤
      32 * (T_H - 7))
    (hEqX : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
      (decodeExecOut dBOut <$>
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B) X_rem)
    (hEqOA : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
      (decodeExecOut dBOut <$>
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B) oa_spec)
    (hCapMP : IsQueryBoundP oa_spec (fun t => t matches .inr (.inl _)) c_mp_rem)
    (hcMpCap1 : c_mp_rem ≤ c_L.data.regs (mCapReg 1))
    (hAdvBnd : AdvGameBounded (shcrWire (keyIndGame S)).game fuel_R rem P.n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa_spec))
    (hCapR : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
        (MainSecurity.runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
          (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
          (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa_spec) fuel_R snapR >>=
          fun (bOut, snap₂) =>
            evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
              ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>=
              fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
      (fun q => q.isRight = true) (c_L.data.regs (mCapReg 0)))
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S)
    (nextB : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } → RAMCfg r_B)
    (c_q : RAMCfg (mprimRegs R.r r_B))
    (hkSite : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite] = (c_B.pc, ptr, len, outR, outLen))
    (hSimB : ShcrAdvQSimB Pt S ℓ P p_B T_exec c_B kq nextB)
    (hExQ : ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) T_H c_L =
      ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) T_H c_q)
    (hpcQ : c_q.pc = qHandler2PC (r_B := r_B) R)
    (htQ : c_q.time ≤ c_L.time + 10)
    (hRelQ : AdvPhaseInv .shifted P.w P.bankSz c_B c_q)
    (hAPtr : c_q.data.regs mRegAPtr = c_B.data.regs ptr)
    (hALen : c_q.data.regs mRegALen = c_B.data.regs len)
    (hAOut : c_q.data.regs mRegAOut = c_B.data.regs outR)
    (hARet : c_q.data.regs mRegARet = kSite)
    (hUnp : unpackWords P.w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
      true :: BitCodec.encode kq)
    (hLenLe : c_B.data.regs len ≤ P.n + 1)
    (hPtrFit : c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len) ≤ 4 * P.bankSz)
    (hMemQ : ∀ x, c_q.data.mem x = c_L.data.mem x)
    (hPrQ : ∀ rg, AdvPreservedReg .shifted rg → c_q.data.regs rg = c_L.data.regs rg)
    (hMpCapQ : c_q.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1))
    (hPostResp : ShcrAdvPostResp Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B W_rem c_B ptr len outR outLen kq nextB) :
    decodeExecOut ([] : Bytes) <$>
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg2 P R p_B) T_H c_L) =
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
          (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
          (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
          X_rem fuel_R snapR >>=
          fun (bOut, snap₂) =>
            simulateQ (embedPrimOnly ℓ Pt)
              (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
                ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                  (shcrWire (keyIndGame S)).cIn₂.encode x₂)) >>=
              fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) := by
  have hKindLt : ∀ t : KeyIndQuery S, (shcrWire (keyIndGame S)).game.kind t < 2 :=
    fun t => (keyIndQueryKind t).isLt
  have hPrQF : AdvPreservedReg (r_R := R.r) (r_B := r_B) .shifted mRegQF :=
    Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩)
  have hPrR0 : AdvPreservedReg (r_R := R.r) (r_B := r_B) .shifted mRegRem0 :=
    Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩)
  have hPrR1 : AdvPreservedReg (r_R := R.r) (r_B := r_B) .shifted mRegRem1 :=
    Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩)
  have hPrI2L : AdvPreservedReg (r_R := R.r) (r_B := r_B) .shifted mRegIn2Len :=
    Or.inr (Or.inl ⟨by simp [mRegIn2Len, mSys], by simp [mRegIn2Len, mSys]⟩)
  have hPrCap0 : AdvPreservedReg (r_R := R.r) (r_B := r_B) .shifted (mCapReg 0) :=
    Or.inr (Or.inr (Or.inr ⟨0, by decide, rfl⟩))
  have hPrEmbR : ∀ i : Fin R.r, AdvPreservedReg (r_B := r_B) .shifted (mEmbR i) :=
    fun i => Or.inr (Or.inr (Or.inl ⟨by simp [mEmbR], by simp [mEmbR]⟩))
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, hSI2, _, _, _⟩ := shcrParams_addrs P
  obtain ⟨_, _, _, _, sQH2, sPost2, sDelPost2, _, _, _, _, sSub2, _, sAdv2, _⟩ :=
    mprimShcrProg2_segments P R p_B
  obtain ⟨_, slPost2, _⟩ := rLeaves2_slices (r_B := r_B) R
  obtain ⟨_, _, hTime9100⟩ := pot2_adv_time hPot
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  have hMin : ramWireMin = 65536 := rfl
  have hPkIn2Le : (packBits P.w (BitCodec.encode x₂)).length ≤ 65536 := by
    rw [packBits_length hw0]
    exact le_trans (wordsFor_le_self P.w _) (by omega)
  obtain ⟨k_X, rfl, hkEqX⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqX
  obtain ⟨k_oa, rfl, hkEqOA⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqOA
  obtain ⟨hRTPos_spec, hkRemPos_spec, _, hAdvBndNext⟩ :=
    advGameBounded_step_game hKindLt hAdvBnd
  let k := keyIndQueryKind kq
  have hkEqSpec : (⟨(shcrWire (keyIndGame S)).game.kind kq, hKindLt kq⟩ : Fin 2) = k :=
    Fin.ext rfl
  rw [hkEqSpec] at hkRemPos_spec hAdvBndNext
  rw [hExQ]
  have hSysQ : ShcrSysInv P c_q.data := shcrSysInv_of_advStep hSys hRelQ hPrQ
  obtain ⟨hUnpQ, hALenQ, hAPtrFitQ, hKqLen⟩ :=
    keyIndQuery_unp_and_len hw0 hRelQ hAPtr hALen hUnp hLenLe hPtrFit
  have hQFQ : c_q.data.regs mRegQF = fuel_R := (hPrQ _ hPrQF).trans hQF
  have hR0Q : c_q.data.regs mRegRem0 = rem 0 := (hPrQ _ hPrR0).trans hR0
  have hR1Q : c_q.data.regs mRegRem1 = rem 1 := (hPrQ _ hPrR1).trans hR1
  rcases exec_segQHandler2 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sQH2 hpcQ hSysQ
      hFitsSnap
      (fun i => (hPrQ _ (hPrEmbR i)).trans (hRegsR i))
      (fun j hj => (hMemQ _).trans (hMemR j hj))
      hUnpQ hALenQ hAPtrFitQ (by rw [hQFQ]; exact hQFFit)
      ⟨by rw [hR0Q]; exact hR0Fit, by rw [hR1Q]; exact hR1Fit⟩
      (by omega) with
    ⟨hQFZero, _⟩ | ⟨_, hRemZero, _⟩ |
    ⟨hQFPos, hRemPos, c_R0, c_post, hLoadR0, hFitsR0, hExPost, hpcPost, htPost, _,
      _, hSysPost, hRelPost, hQFPost, hQSavePost, hSQMemPost, hR0Post, hR1Post,
      hMemPost, hRegsPost⟩
  · exfalso; rw [hQFQ] at hQFZero; omega
  · exfalso
    change (if k = 1 then c_q.data.regs mRegRem1 else c_q.data.regs mRegRem0) = 0 at hRemZero
    rcases fin2_eq_zero_or_one k with hk0 | hk1
    · rw [hk0] at hRemZero hkRemPos_spec
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hR0Q] at hRemZero; omega
    · rw [hk1] at hRemZero hkRemPos_spec
      simp only [↓reduceIte, hR1Q] at hRemZero; omega
  · rw [hExPost]
    obtain ⟨f_R', rfl⟩ : ∃ f_R', fuel_R = f_R' + 1 := ⟨fuel_R - 1, by omega⟩
    have hkPos : 0 < rem k := hkRemPos_spec
    have hPhasePost := hLoop2.2 kq k rfl hkPos hKqLen
    have hRunPost := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR0
      (fun _ _ hp => hp.1) hPhasePost
    obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR0
    let tGq := stepFuel P.w R.tPost R.tPostK (keyIndGame S) kq
    obtain ⟨htGqU0, htGqS0⟩ := stepFuel_bounds_2 R.tPost R.tPostK P.w P.n hLen2 kq hKqLen
    have hRemPosQ : 1 ≤ (if k = 1 then c_L.data.regs mRegRem1 else c_L.data.regs mRegRem0) := by
      rw [← hPrQ _ hPrR0, ← hPrQ _ hPrR1]; exact hRemPos
    have hDecStep := remSteps2_dec (useUnif := useUnif) (tUnif := max R.tPre R.tPost)
      (stepMax := stepMax) (remQF := c_L.data.regs mRegQF)
      (r0 := c_L.data.regs mRegRem0) (r1 := c_L.data.regs mRegRem1)
      (tGq := tGq) (k := k) (by rw [← hPrQ _ hPrQF]; exact hQFPos) hRemPosQ
      (fun _ => le_trans htGqU0 (Nat.le_max_right _ _))
      (fun hF => by
        rw [hStepS hF k]
        exact le_trans htGqS0 (Nat.add_le_add_right (Nat.le_max_right _ _) _))
    have hDecQs := remQs2_dec (useUnif := useUnif) (qKind := qPostK)
      (remQF := c_L.data.regs mRegQF) (r0 := c_L.data.regs mRegRem0)
      (r1 := c_L.data.regs mRegRem1) (k := k)
      (by rw [← hPrQ _ hPrQF]; exact hQFPos) hRemPosQ
    have hQFMul : c_L.data.regs mRegQF * (64 * P.n + 720) =
        (64 * P.n + 720) + f_R' * (64 * P.n + 720) := by
      rw [hQF, Nat.succ_mul]; ring
    have h0fR : 0 ≤ f_R' * (64 * P.n + 720) := Nat.zero_le _
    have hTimePost : 32 * c_post.time + 314 * tGq + 2512 * qPostK k + 640 ≤ 32 * (T_H - 7) := by
      unfold shcrTimePot2 at hPot; linarith
    have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
    have hRHS_eq :
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
            (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
            (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
            (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
              (.inr (.inr kq)) k_X) (f_R' + 1) snapR >>=
            fun (bOut, snap₂) =>
              simulateQ (embedPrimOnly ℓ Pt)
                (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
                  ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                    (shcrWire (keyIndGame S)).cIn₂.encode x₂)) >>=
                fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (ramExec (spec := primSpec) P.w R.handlePostP tGq c_R0)) >>=
          fun o =>
            let res : List Bool × RAMSnapshot R.r :=
              match o with
              | some (out, c) => (out, ⟨c.data, c.touched⟩)
              | none => ([], RAMSnapshot.empty R.r)
            simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
              (mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
                (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                (k_X ((shcrWire (keyIndGame S)).game.decR kq res.1)) f_R' res.2 >>=
                fun (bOut, snap₂) =>
                  simulateQ (embedPrimOnly ℓ Pt)
                    (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
                      ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                        (shcrWire (keyIndGame S)).cIn₂.encode x₂)) >>=
                    fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) := by
      have hUnf :
          mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
            (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
            (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
            (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
              (.inr (.inr kq)) k_X) (f_R' + 1) snapR =
          simulateQ (embedPrimOnly ℓ Pt)
            (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePostP tGq snapR
              (BitCodec.encode kq)) >>=
            fun (respBits, snap') =>
              mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
                (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                (k_X ((shcrWire (keyIndGame S)).game.decR kq respBits)) f_R' snap' := rfl
      rw [hUnf, bind_assoc, simulateQ_bind, evalRAMPhase_eq_ramExec_pure hLoadR0]
      simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
      refine bind_congr fun o => ?_
      rcases o with _ | ⟨out, c⟩ <;> rfl
    rw [hRHS_eq]
    let K_cont : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) Bytes :=
      fun (respBits, snap') =>
        MainSecurity.runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
          (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
          (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (k_oa ((shcrWire (keyIndGame S)).game.decR kq respBits))) f_R' snap' >>=
          fun (bOut, snap₂) =>
            evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
              ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>=
              fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)
    have hCap0Post : c_post.data.regs (mCapReg 0) = c_L.data.regs (mCapReg 0) :=
      (hRegsPost _ (Or.inl (by simp [mCapReg, mSys]))).trans (hPrQ _ hPrCap0)
    have hCap1Post : c_post.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) :=
      (hRegsPost _ (Or.inl (by simp [mCapReg, mSys]))).trans hMpCapQ
    have hCapEvalPost :
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePostP tGq snapR
              (BitCodec.encode kq) >>= K_cont))
          (fun q => q.isRight = true) (c_post.data.regs (mCapReg 0)) := by
      rw [hCap0Post]
      have hC0 := hCapR
      have hSimKq :
          simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
              (.inr (.inr kq)) k_oa) =
          query (spec := unifSpec + keyIndSpec S) (.inr kq) >>= fun r =>
            simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa r) := rfl
      rw [hSimKq] at hC0
      have hLoopKq :
          MainSecurity.runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
            (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
            (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
            (query (spec := unifSpec + keyIndSpec S) (.inr kq) >>= fun r =>
              simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa r)) (f_R' + 1) snapR =
          evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePostP tGq snapR
            (BitCodec.encode kq) >>= fun (respBits, snap') =>
            MainSecurity.runRAMHandleLoop P.w RAMMacros.none R.handlePostP
              (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                (k_oa ((shcrWire (keyIndGame S)).game.decR kq respBits))) f_R' snap' := rfl
      rw [hLoopKq, bind_assoc] at hC0
      exact hC0
    refine rPhase_exec_honest_prim MP
      (S₀ := support
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (ramExec (spec := primSpec) P.w R.handlePostP tGq c_R0))))
      hw8 hBanks7 hSR_fit (Nat.sub_le T_H 7) hLay.leaves2_le slPost2 sPost2 sSub2
      hRunPost hFitsR0 hRelPost
      (by rw [hpcPost, hpcR0, Nat.add_zero])
      (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTimePost)
      (fun _ hz => hz)
      (isQueryBoundP_rPhaseRemComp_of_evalRAMPhase_bind hLoadR0 K_cont hCapEvalPost)
      (fun respBits c_R_end c_exit hMemS₀ hpcEx _ _ htREnd hqREnd
        ⟨_, hRespCanon, hNextLoop2⟩ hFitsREnd hRelREnd hOutEq hOB1 hOB2 htEx2 _
        _ hMemEx hPrEx hCap0Ex hCap1Ex => ?_)
    simp only [htR0, hqR0, Nat.sub_zero] at htEx2 hCap0Ex
    have hHonExec := support_embedPrimOnly_restrictHonest_local hP hSpqr _ hMemS₀
    have hHonEval : (respBits, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot R.r)) ∈
        supportHonest PrimAnsHonest
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePostP tGq snapR
            ((shcrWire (keyIndGame S)).game.encQ kq)) := by
      dsimp only [supportHonest] at hHonExec ⊢
      change _ ∈ support (simulateQ (restrictHonest PrimAnsHonest)
        (evalRAMPhase P.w RAMMacros.none R.handlePostP tGq snapR (BitCodec.encode kq)))
      rw [evalRAMPhase_eq_ramExec_pure hLoadR0, simulateQ_bind, mem_support_bind_iff]
      exact ⟨some (respBits, c_R_end), hHonExec, by simp⟩
    obtain ⟨_, hRespLenLe, hHonNext2⟩ := hHon2 kq k rfl hkPos hKqLen _ hHonEval
    have hAnsMem := support_embedPrimOnly_subset_supportAnsAt _ hMemS₀
    have hCapCont := isQueryBoundP_cont_of_evalRAMPhase_mem hLoadR0 hAnsMem hCapEvalPost
    dsimp only [K_cont] at hCapCont
    clear K_cont hCapEvalPost hRHS_eq
    have hSysEx : ShcrSysInv P c_exit.data := shcrSysInv_of_rExit hSysPost hRelREnd hPrEx
    have hTimeDel : c_exit.time + (42 * P.n + 610) ≤ T_H := by
      unfold shcrTimePot2 at hPot
      have h32 : 32 * (c_exit.time + (42 * P.n + 610)) ≤ 32 * (T_H - 7) := by linarith
      exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
    have hPkKqLe := packBits_kq_le hLay (by omega : 1 + (BitCodec.encode kq).length ≤ P.n + 1)
    obtain ⟨hShortEff, c_out, hExOut, hpcOut, htOut, _, _, hSysOut,
      hRegsBOut, hMemLowOut, hMemMidOut, hRegsOut⟩ :=
      exec_deliverResp2Code (spec := MPrimGA ℓ Pt) hLay sDelPost2 sAdv2 hpcEx hSysEx
        ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQSaveL, mSys], by simp [mRegQSaveL, mSys]⟩)))).trans hQSavePost)
        (by omega)
        (fun j hj => (hMemEx _ (Or.inr (by rw [hSQB]; omega))).trans (hSQMemPost j hj))
        ⟨hOB1, hOB2⟩ hOutEq hRespCanon
        ((hPrEx _ (Or.inl ⟨by simp [mRegAOut, mSys], by simp [mRegAOut, mSys]⟩)).trans
          ((hRegsPost _ (Or.inl (by simp [mRegAOut, mSys]))).trans hAOut))
        ((hPrEx _ (Or.inl ⟨by simp [mRegARet, mSys], by simp [mRegARet, mSys]⟩)).trans
          ((hRegsPost _ (Or.inl (by simp [mRegARet, mSys]))).trans hARet))
        hkSite hSiteEq
        (fun r hr => (hPostResp ⟨r, hr⟩).1)
        (fun j => (hPrEx _ (Or.inr (Or.inr (Or.inr (by simp [mEmbB]))))).trans
          ((hRegsPost _ (Or.inr (by simp [mEmbB]))).trans (hRelQ.regs_eq j)))
        (fun a ha => (hMemEx _ (Or.inl ha)).trans
          ((hMemPost _ (Or.inl ha)).trans (hRelQ.mem_low a ha)))
        hTimeDel
    rw [hExOut]
    obtain ⟨rSub, hrSub_def⟩ :
        ∃ rSub : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r },
          rSub = ⟨if P.n < respBits.length then KeyIndResponse.noneResp
            else decodeOrDefault KeyIndResponse.noneResp respBits, hShortEff⟩ := ⟨_, rfl⟩
    have hrSubEq : rSub.1 = (shcrWire (keyIndGame S)).game.decR kq respBits := by
      rw [hrSub_def]; dsimp only
      rw [ite_eq_right_iff.2 fun hlt => False.elim ((Nat.not_lt.2 hRespLenLe) hlt)]
      rfl
    have hShortSumK : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) (.inr kq) rSub.1 :=
      (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq rSub.1).2 rSub.2
    obtain ⟨_, hNextBEq, htBLtR, htBLeR, hHBR, hCBR, hWBR, hFBR⟩ := hPostResp rSub
    have hRelOut : AdvPhaseInv .shifted P.w P.bankSz (nextB rSub) c_out :=
      hSysOut.toAdvPhaseInv
        (fun j => by rw [hNextBEq, hrSub_def]; exact hRegsBOut j)
        (fun a ha => by rw [hNextBEq, hrSub_def]; exact hMemLowOut a ha)
    clear hrSub_def
    let rem' : Fin 2 → ℕ := Function.update rem k (rem k - 1)
    have hQFOut : c_out.data.regs mRegQF = f_R' := by
      rw [hRegsOut _ (by simp [mRegQF, mSys]) (by simp [mRegQF, mSys, mEmbB]; omega),
          hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩))),
          hQFPost, hQFQ, Nat.add_sub_cancel]
    have hR0Out : c_out.data.regs mRegRem0 = rem' 0 := by
      rw [hRegsOut _ (by simp [mRegRem0, mSys]) (by simp [mRegRem0, mSys, mEmbB]; omega),
          hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩))),
          hR0Post, hR0Q]
      exact (update_dec_fin2_zero rem k).symm
    have hR1Out : c_out.data.regs mRegRem1 = rem' 1 := by
      rw [hRegsOut _ (by simp [mRegRem1, mSys]) (by simp [mRegRem1, mSys, mEmbB]; omega),
          hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩))),
          hR1Post, hR1Q]
      exact (update_dec_fin2_one rem k).symm
    have hCap0Out : c_out.data.regs (mCapReg 0) = c_post.data.regs (mCapReg 0) - c_R_end.queries := by
      rw [hRegsOut _ (by simp [mCapReg, mSys]) (by simp [mCapReg, mSys, mEmbB]; omega)]
      exact hCap0Ex
    have hCap1Out : c_out.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) := by
      rw [hRegsOut _ (by simp [mCapReg, mSys]) (by simp [mCapReg, mSys, mEmbB]; omega),
          hCap1Ex]
      exact hCap1Post
    have hPotOut : shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem P.n
        (nextB rSub) c_out ≤ 32 * (T_H - 7) := by
      unfold shcrTimePot2 at hPot ⊢
      rw [hQFOut, hR0Out, hR1Out]
      have hSubT : T_exec - (nextB rSub).time ≤ T_exec - c_B.time :=
        Nat.sub_le_sub_left (Nat.le_of_lt htBLtR) T_exec
      have hR0EqIf : rem' 0 = (if k = 1 then c_L.data.regs mRegRem0 else c_L.data.regs mRegRem0 - 1) := by
        rw [hR0]; exact update_dec_fin2_zero rem k
      have hR1EqIf : rem' 1 = (if k = 1 then c_L.data.regs mRegRem1 - 1 else c_L.data.regs mRegRem1) := by
        rw [hR1]; exact update_dec_fin2_one rem k
      have hF_eq : c_L.data.regs mRegQF - 1 = f_R' := by rw [hQF, Nat.add_sub_cancel]
      rw [hF_eq] at hDecStep hDecQs
      rw [hR0EqIf, hR1EqIf]
      linarith
    dsimp only
    rw [← hrSubEq]
    rw [isQueryBoundP_qb_iff] at hCapMP
    exact ih hHBR hCBR hWBR hFBR
      hSysOut hRelOut (by rw [hNextBEq]; exact hpcOut)
      ⟨hQFOut, by omega⟩
      ⟨hR0Out, by dsimp only [rem']; rw [update_dec_fin2_zero]; split_ifs <;> omega⟩
      ⟨hR1Out, by dsimp only [rem']; rw [update_dec_fin2_one]; split_ifs <;> omega⟩
      ((hRegsOut _ (by simp [mRegIn2Len, mSys]) (by simp [mRegIn2Len, mSys, mEmbB]; omega)).trans
        ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegIn2Len, mSys], by simp [mRegIn2Len, mSys]⟩)))).trans
          ((hRegsPost _ (Or.inl (by simp [mRegIn2Len, mSys]))).trans
            ((hPrQ _ hPrI2L).trans hIn2Len))))
      (fun j hj => by
        have hge7 : 7 * P.bankSz ≤ P.saveIn2Base + j := by rw [hSI2]; omega
        have hgeSQ : P.saveQBase + (packBits P.w (true :: BitCodec.encode kq)).length ≤
            P.saveIn2Base + j := by rw [hSQB, hSI2]; omega
        rw [hMemMidOut _ (Or.inr hge7), hMemEx _ (Or.inr hge7),
            hMemPost _ (Or.inr (Or.inr hgeSQ)), hMemQ]
        exact hIn2Mem j hj)
      hFitsREnd
      (fun i => (hRegsOut _ (by simp [mEmbR]; omega)
        (by intro e; have := congrArg Fin.val e; simp [mEmbR, mEmbB] at this; omega)).trans
        (hRelREnd.regs_eq i))
      (fun j hj => (hMemMidOut _ (Or.inl ⟨by omega, by omega⟩)).trans (hRelREnd.mem_eq j hj))
      hNextLoop2 hHonNext2 hPotOut
      (hkEqX rSub.1 hShortSumK) (hkEqOA rSub.1 hShortSumK)
      (by simpa using hCapMP.2 rSub.1)
      (by rw [hCap1Out]; exact hcMpCap1)
      (hAdvBndNext rSub.1)
      (by rw [hCap0Out, hrSubEq]; exact hCapCont)

private theorem stage2_advLoop_honest {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec Sp_B S_R qFin : ℕ}
    {useUnif : Bool} {stepMax qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B} {dBOut : Bool} {x₂ : Bytes × Bytes}
    (hLay : ShcrLayoutOK P R p_B)
    (hNE_MP : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hP_n : P.n ≥ 2)
    (h7TH : 7 ≤ T_H)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLen2 : R.tPostK.length = 2)
    (hStepS : useUnif = false →
      ∀ k : Fin 2, stepMax k = max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n)
    (hx₂ : (BitCodec.encode x₂).length ≤ ramWireMin) :
    ∀ fuel_B, Stage2HonestGoal S b ℓ MP P R T_H T_exec c_exec Sp_B S_R qFin
      useUnif stepMax qPostK p_B dBOut x₂ fuel_B := by
  have hPrQF := advPr_mRegQF (r_R := R.r) (r_B := r_B)
  have hPrR0 := advPr_mRegRem0 (r_R := R.r) (r_B := r_B)
  have hPrR1 := advPr_mRegRem1 (r_R := R.r) (r_B := r_B)
  have hPrI2L := advPr_mRegIn2Len (r_R := R.r) (r_B := r_B)
  have hPrCap0 := advPr_mCap0 (r_R := R.r) (r_B := r_B)
  have hPrEmbR := advPr_mEmbR (r_R := R.r) (r_B := r_B)
  intro fuel_B
  induction fuel_B with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ hHaltsB
      exact False.elim hHaltsB
  | succ fuel_B ih =>
      intro c_mp_rem W_rem fuel_R rem snapR c_B c_L X_rem oa_spec
        hHaltsB hCanonB hWordsB hFitsB hSys hRelB hpcL
        ⟨hQF, hQFFit⟩ ⟨hR0, hR0Fit⟩ ⟨hR1, hR1Fit⟩ hIn2Len hIn2Mem
        hFitsSnap hRegsR hMemR hLoop2 hHon2 hPot
        hEqX hEqOA hCapMP hcMpCap1 hAdvBnd hCapR
      obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
      obtain ⟨_, _, _, _, _, hSI2, _, _, _⟩ := shcrParams_addrs P
      obtain ⟨_, _, _, _, _, _, _, sHH2, sFP2, _, _, _, _, sAdv2, _⟩ :=
        mprimShcrProg2_segments P R p_B
      obtain ⟨hTimeAdv, _, hTime9100⟩ := pot2_adv_time hPot
      have hw0 : 0 < P.w := by have := hLay.w_ge; omega
      have hMin : ramWireMin = 65536 := rfl
      have hPkIn2Le : (packBits P.w (BitCodec.encode x₂)).length ≤ 65536 := by
        rw [packBits_length hw0]
        exact le_trans (wordsFor_le_self P.w _) (by omega)
      rcases advStep_classify (advModeWire_shifted ℓ Pt) hLay.w_ge hB16
          (by omega) hP_n hLay.p_B_fit hNE_MP sAdv2 hHaltsB hCanonB hWordsB hFitsB hRelB hpcL
          (by simpa using hTimeAdv) with
        ⟨c_B', c_L', hHB', hCB', hWB', hFB', hExB, hExL, hRel', hpc', ⟨htBLt, htBLe⟩, htL,
          _, _, hMOut, hPr, hMpCap⟩ |
        ⟨s, nextB, nextL, hSimB, hSimL, hBr⟩ |
        ⟨mpq, _, _, hCapZero, hSimB, _, _, _, _, _, _, _⟩ |
        ⟨mpq, nextB, nextL, hCapPos, hSimB, hSimL, hBr⟩ |
        ⟨ptr, len, outR, outLen, kSite, kq, nextB, c_q, hkSite, hSiteEq, _, hSimB, hExQ, hpcQ,
          htQ, _, hRelQ, hAPtr, hALen, hAOut, hARet, hUnp, hLenLe, hPtrFit, _, hMemQ,
          hPrQ, hMpCapQ, hPostResp⟩ |
        ⟨bOut, remOut, c_B_end, c_h, hExB, hExH, hpcH, ⟨htH, _, _⟩, hDecB, hRelH, hPtrLt, hUnpH,
          _, hMemH, hPrH, _⟩
      · -- 1. `detNext`
        rw [hExL]
        rw [hExB] at hEqX hEqOA
        dsimp only [AdvMPrimMode.mpCls] at hMpCap
        exact ih hHB' hCB' hWB' hFB'
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          ⟨(hPr _ hPrQF).trans hQF, hQFFit⟩
          ⟨(hPr _ hPrR0).trans hR0, hR0Fit⟩
          ⟨(hPr _ hPrR1).trans hR1, hR1Fit⟩
          ((hPr _ hPrI2L).trans hIn2Len)
          (fun j hj => (hMOut _ (by rw [hSI2]; omega)).trans (hIn2Mem j hj))
          hFitsSnap
          (fun i => (hPr _ (hPrEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _ (by omega)).trans (hMemR j hj))
          hLoop2 hHon2
          (pot2_det hPot htBLe (Nat.le_of_lt htBLt) (le_of_eq htL)
            (hPr _ hPrQF) (hPr _ hPrR0) (hPr _ hPrR1))
          hEqX hEqOA hCapMP (by rw [hMpCap]; exact hcMpCap1) hAdvBnd
          (by rw [hPr _ hPrCap0]; exact hCapR)
      · -- 2. `randStep`
        obtain ⟨k_X, rfl, hkEqX⟩ := eqOnAnsAt_inv_rand hSimB hEqX
        obtain ⟨k_oa, rfl, hkEqOA⟩ := eqOnAnsAt_inv_rand hSimB hEqOA
        have hLHS := shcr_ramExec_honest_rand MP (decodeExecOut ([] : Bytes)) hSimL
        have hUnfX :
            mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
              (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
              (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                (.inl (c_B.data.regs s)) k_X) fuel_R snapR =
            (query (spec := unifSpec + MPrimGA ℓ Pt) (.inl (c_B.data.regs s))) >>= fun v =>
              mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
                (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                (k_X v) fuel_R snapR := rfl
        rw [hLHS, hUnfX, bind_assoc, simulateQ_bind, simulateQ_oq]
        dsimp only [restrictHonest]
        refine bind_congr fun v => ?_
        obtain ⟨hHB', hCB', hWB', hFB', hRel', hpc', ⟨htBLt, htBLe⟩, htL, _, _,
          hMOut, hPr, hMpCap⟩ := hBr v
        dsimp only [AdvMPrimMode.mpCls] at hMpCap
        rw [isQueryBoundP_qb_iff] at hCapMP
        exact ih hHB' hCB' hWB' hFB'
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          ⟨(hPr _ hPrQF).trans hQF, hQFFit⟩
          ⟨(hPr _ hPrR0).trans hR0, hR0Fit⟩
          ⟨(hPr _ hPrR1).trans hR1, hR1Fit⟩
          ((hPr _ hPrI2L).trans hIn2Len)
          (fun j hj => (hMOut _).trans (hIn2Mem j hj))
          hFitsSnap
          (fun i => (hPr _ (hPrEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _).trans (hMemR j hj))
          hLoop2 hHon2
          (pot2_det hPot htBLe (Nat.le_of_lt htBLt) (le_of_eq htL)
            (hPr _ hPrQF) (hPr _ hPrR0) (hPr _ hPrR1))
          (hkEqX v) (hkEqOA v)
          (by simpa using hCapMP.2 v)
          (by rw [hMpCap]; exact hcMpCap1)
          (advGameBounded_step_inl hAdvBnd v)
          (by
            rw [hPr _ hPrCap0]
            have hC0 := hCapR
            have hSimInl :
                simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                  (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                    (.inl (c_B.data.regs s)) k_oa) =
                query (spec := unifSpec + keyIndSpec S) (.inl (c_B.data.regs s)) >>=
                  fun v' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa v') := rfl
            rw [hSimInl] at hC0
            have hLoopInl :
                MainSecurity.runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
                  (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                  (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                  (query (spec := unifSpec + keyIndSpec S) (.inl (c_B.data.regs s)) >>=
                    fun v' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa v'))
                  fuel_R snapR =
                query (spec := unifSpec + primSpec) (.inl (c_B.data.regs s)) >>=
                  fun v' => MainSecurity.runRAMHandleLoop P.w RAMMacros.none R.handlePostP
                    (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                    (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                    (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa v'))
                    fuel_R snapR := rfl
            rw [hLoopInl, bind_assoc, simulateQ_bind, simulateQ_oq] at hC0
            dsimp only [restrictAnsAt] at hC0
            rw [isQueryBoundP_oq_bind_iff] at hC0
            simpa using hC0.2 v)
      · -- 3. `mprimAbort` (impossible!)
        exfalso
        obtain ⟨k_oa, rfl, _⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqOA
        dsimp only [AdvMPrimMode.mpCls] at hCapZero
        have hcMp0 : c_mp_rem = 0 := by omega
        rw [hcMp0, isQueryBoundP_qb_iff] at hCapMP
        simp at hCapMP
      · -- 4. `mprimStep`
        obtain ⟨k_X, rfl, hkEqX⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqX
        obtain ⟨k_oa, rfl, hkEqOA⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqOA
        dsimp only [advModeWire_shifted, AdvMPrimMode.mpCls, id_eq] at nextL hCapPos hSimL hBr
        let ansOf : { a : (MPrimGA ℓ Pt).Range mpq // MPrimAnsHonest ℓ Pt MP mpq a } →
            { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } :=
          fun s => ⟨s.1, mprimAnsHonest_shortAnsAt mpq s.1 s.2⟩
        have hLHS := shcr_ramExec_honest_mprim MP (decodeExecOut ([] : Bytes)) hSimL
        have hUnfX :
            mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
              (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
              (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
              (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                (.inr (.inl mpq)) k_X) fuel_R snapR =
            (query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq)) >>= fun a =>
              mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
                (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                (k_X a) fuel_R snapR := rfl
        rw [hLHS, hUnfX, bind_assoc, simulateQ_bind, simulateQ_oq]
        dsimp only [restrictHonest]
        rw [map_eq_bind_pure_comp, bind_assoc]
        simp only [Function.comp_apply, pure_bind]
        refine bind_congr fun s => ?_
        let ans := ansOf s
        obtain ⟨hWStep, hHB', hCB', hWB', hFB', hRel', hpc', ⟨htBLt, htBLe⟩, htL, _, _,
          hMOut, hPr, hMpCap⟩ := hBr ans
        dsimp only [Equiv.refl_apply, ans, ansOf] at hWStep hHB' hCB' hWB' hFB' htBLt htBLe htL
        rw [isQueryBoundP_qb_iff] at hCapMP
        have hMpPos : 0 < c_mp_rem := by simp at hCapMP; exact hCapMP.1
        have hShortSum : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) (.inl mpq) s.1 :=
          (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq s.1).2 ans.2
        exact ih hHB' hCB' hWB' hFB'
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          ⟨(hPr _ hPrQF).trans hQF, hQFFit⟩
          ⟨(hPr _ hPrR0).trans hR0, hR0Fit⟩
          ⟨(hPr _ hPrR1).trans hR1, hR1Fit⟩
          ((hPr _ hPrI2L).trans hIn2Len)
          (fun j hj => (hMOut _ ⟨by rw [hSI2]; omega, by rw [hSI2]; omega⟩).trans (hIn2Mem j hj))
          hFitsSnap
          (fun i => (hPr _ (hPrEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _ ⟨by omega, by omega⟩).trans (hMemR j hj))
          hLoop2 hHon2
          (pot2_mp hPot hMpPos hWStep htBLe (Nat.le_of_lt htBLt) (by simpa using htL)
            (hPr _ hPrQF) (hPr _ hPrR0) (hPr _ hPrR1))
          (hkEqX s.1 hShortSum) (hkEqOA s.1 hShortSum)
          (by simpa using hCapMP.2 s.1)
          (by rw [hMpCap]; omega)
          (advGameBounded_step_mprimAnsHonest hAdvBnd s.2)
          (by
            rw [hPr _ hPrCap0]
            have hC0 := hCapR
            let K_loop := fun a =>
              MainSecurity.runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
                (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa a)) fuel_R snapR >>=
                fun (bOut, snap₂) =>
                  evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
                    ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                      (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>=
                    fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)
            rcases mpq with pq | spq
            · have hSimP :
                  simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                      (.inr (.inl (.inl pq))) k_oa) =
                  (liftM (primImpl MP.P pq) : OracleComp (unifSpec + keyIndSpec S) _) >>=
                    fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa a) := rfl
              rw [hSimP, runRAMHandleLoop_liftM_bind_local2, bind_assoc] at hC0
              exact isQueryBoundP_restrictAnsAt_liftM_bind (K := K_loop) s.2.1 hC0
            · have hSimS :
                  simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                      (.inr (.inl (.inr spq))) k_oa) =
                  (liftM (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh
                    MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq) :
                    OracleComp (unifSpec + keyIndSpec S) _) >>=
                    fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa a) := rfl
              rw [hSimS, runRAMHandleLoop_liftM_bind_local2, bind_assoc] at hC0
              exact isQueryBoundP_restrictAnsAt_liftM_bind (K := K_loop) s.2.1 hC0)
      · -- 5. `keyIndQuery`
        exact stage2_advLoop_honest_keyInd MP hP hSpqr hLay hSR_lt hSR_fit hLen2 hStepS hx₂
          ih hSys hQF hQFFit hR0 hR0Fit hR1 hR1Fit hIn2Len hIn2Mem
          hFitsSnap hRegsR hMemR hLoop2 hHon2 hPot hEqX hEqOA hCapMP hcMpCap1 hAdvBnd hCapR
          ptr len outR outLen kSite kq nextB c_q hkSite hSiteEq hSimB hExQ hpcQ htQ
          hRelQ hAPtr hALen hAOut hARet hUnp hLenLe hPtrFit hMemQ hPrQ hMpCapQ hPostResp
      · -- 6. `haltStep`
        rw [hExB] at hEqX hEqOA
        have hDecOutB : decodeExecOut dBOut (some (bOut :: remOut, c_B_end)) = bOut := by
          cases bOut <;> rfl
        simp only [map_pure, hDecOutB] at hEqX hEqOA
        have rflX := eqOnAnsAt_pure_left hEqX
        have rflOA := eqOnAnsAt_pure_left hEqOA
        subst rflX; subst rflOA
        rw [hExH]
        have hSysH : ShcrSysInv P c_h.data := shcrSysInv_of_advStep hSys hRelH hPrH
        obtain ⟨c_R0, c_fin, hLoadFin, hFitsFin, hExFin, hpcFin, htFin, _, _,
          _, hRelFin, hCap0Fin, _⟩ :=
          exec_hHandler2_finPrep2 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sHH2 sFP2 hpcH
            hSysH hFitsSnap
            (fun i => (hPrH _ (hPrEmbR i)).trans (hRegsR i))
            (fun j hj => (hMemH _).trans (hMemR j hj))
            hPtrLt hUnpH hx₂
            ((hPrH _ hPrI2L).trans hIn2Len)
            (fun j hj => (hMemH _).trans (hIn2Mem j hj))
            (by omega)
        rw [hExFin]
        have hFinCert : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.finishP R.tFin qFin S_R
            pqPrimAnsBudget
            (fun outBits snap' =>
              (∀ a ∈ snap'.touched, a < S_R) ∧
              (∃ out tail, (shcrWire (keyIndGame S)).cOut.decode outBits = some (out, tail)))
            snapR
            ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
              (shcrWire (keyIndGame S)).cIn₂.encode x₂) := by
          cases fuel_R with
          | zero => exact hLoop2 bOut (by cases bOut <;> (change 1 ≤ P.n; omega))
          | succ _ => exact hLoop2.1 bOut (by cases bOut <;> (change 1 ≤ P.n; omega))
        have hTimeFin : 32 * c_fin.time + 314 * R.tFin + 2512 * qFin + 640 ≤ 32 * (T_H - 7) := by
          unfold shcrTimePot2 at hPot
          have := Nat.zero_le (c_L.data.regs mRegQF * (64 * P.n + 720))
          linarith
        have hCapFin : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
              (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snapR
                ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                  (shcrWire (keyIndGame S)).cIn₂.encode x₂) >>=
                fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)))
            (fun q => q.isRight = true) (c_fin.data.regs (mCapReg 0)) := by
          rw [hCap0Fin, hPrH _ hPrCap0]
          simpa [MainSecurity.runRAMHandleLoop, simMPrimAdv] using hCapR
        dsimp only [mprimCoinHandleLoop]
        simp only [OracleComp.construct_pure, pure_bind]
        exact stage2_finish_honest MP hLay h7TH hSR_lt hSR_fit hLoadFin hFitsFin hRelFin hpcFin
          hTimeFin hFinCert hCapFin

private theorem stage2_honest_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_ki T_exec c_exec W_exec Sp_B T_unif T_split qInit qCD qRes qFin : ℕ}
    {qPreK qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B} {dBOut : Bool}
    (hQFEq : P.qf = b.q_total)
    (hLay : ShcrLayoutOK P R p_B)
    (hNE_MP : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hSlack : T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki)
    (hTu : 2 * T_unif +
      16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      pqxdhRAMTime S b (keyIndNIO P.n))
    (hTs : 2 * T_split +
      16 * (qInit + keyIndKindCounts b 0 * max (qPreK 0) (qPostK 0) +
        keyIndKindCounts b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO P.n))
    (hTimeU : RAMTwoStageTotalTime R b.q_total T_unif)
    (hKindB : RAMKindBudget2 R P.w P.n 2 (keyIndKindCounts b) T_split)
    (hSR_lt : min T_unif T_split + keyIndNIO P.n + 2 < P.bankSz)
    (hSR_fit : (min T_unif T_split + keyIndNIO P.n + 2 + 1) * (P.w + 1) < P.bankSz)
    {mid : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r}
    {σ : RAMSnapshot (mprimRegs R.r r_B)} {pk' : Bytes} {sc : Bytes × Bytes}
    (hHonSC : ShcrIn₂Honest pk' sc)
    (hx₂ : (BitCodec.encode sc).length ≤ ramWireMin)
    (hRelM : ShcrRelMach S b ℓ MP P R p_B dBOut T_exec c_exec W_exec Sp_B
      (min T_unif T_split + keyIndNIO P.n + 2) qRes qFin qPostK mid σ) :
    simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimStage2 ℓ Pt R P.w (shcrWire (keyIndGame S)) mid sc b.q_total) =
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimShcrFindW ℓ Pt P R p_B (pqxdhTimeH S b b.q_ro T_ki (keyIndNIO P.n)) σ sc) := by
  set nIO := keyIndNIO P.n
  set T_H := pqxdhTimeH S b b.q_ro T_ki nIO
  set S_R := min T_unif T_split + nIO + 2
  obtain ⟨hB60, hB16, _, _, _, hN16, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, hSI2, _, _, _⟩ := shcrParams_addrs P
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  obtain ⟨c_L0, hLoadL0, _, _, _, _⟩ := ramLoad_some_of_le_wireMin hLay σ hx₂
  rw [mprimShcrFindW_eq_map_ramExec P R p_B T_H σ sc hLoadL0, simulateQ_map]
  apply Eq.symm
  obtain ⟨hFitsσ, hCap0Leσ, hCap1Leσ, hMidBody⟩ := hRelM
  have hBudBase := shcr_entry_budget S b b.q_ro T_ki T_exec c_exec W_exec P.w P.n
    R T_unif T_split qInit qCD qRes qFin qPreK qPostK hLay.n_min hLay.n_max
    hSlack hTu hTs hTimeU hKindB (tBoot := 20000) (cMp0 := 0) (qf0 := 0) (r00 := 0) (r10 := 0)
    le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have h7TH : 7 ≤ T_H := hBudBase.1
  have h20000_TH : 20000 ≤ T_H := by
    have h2 := hBudBase.2.2
    have h32 : 32 * 20000 ≤ 32 * (T_H - 7) := by linarith
    exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
  obtain ⟨sBoot2, sEnt2, sRes2, sDelRes2, _, _, _, _, sFP2, _, _, sSub2, _, sAdv2, _⟩ :=
    mprimShcrProg2_segments P R p_B
  obtain ⟨slRes2, _, _⟩ := rLeaves2_slices (r_B := r_B) R
  have hsc_nIO : ((shcrWire (keyIndGame S)).cIn₂.encode sc).length ≤ nIO := by
    change (BitCodec.encode sc).length ≤ P.n + 2 ^ 18
    have : ramWireMin = 65536 := rfl; omega
  rcases mid with ⟨bOut, snapR⟩ | ⟨mpq | kq, snapR, k_X⟩
  · -- Case 1: `.done bOut snapR`
    obtain ⟨hP01, hFitsSnap, hRegsRσ, hMemRσ, hDoneCert, hCap2⟩ := hMidBody
    rcases exec_segBoot2_entry2 (spec := MPrimGA ℓ Pt) (maxTime := T_H)
        hLay hFitsσ hx₂ hLoadL0 sBoot2 sEnt2 h20000_TH with
      ⟨hEq3, _⟩ |
      ⟨_, _, c_fp, hExFP, hpcFP, htFP, _, _, hSysFP, hCap0FP, _, hPausedFP, hIn2LenFP,
        hIn2MemFP, hMemBankFP, hEmbRFP⟩ |
      ⟨hEq2, _⟩
    · rw [hP01] at hEq3; cases bOut <;> simp at hEq3
    · rw [hExFP]
      have hBudFP := hBudBase.2.2
      have hFPTime : c_fp.time + 9000 ≤ T_H := by
        have h32 : 32 * (c_fp.time + 9000) ≤ 32 * (T_H - 7) := by linarith
        exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
      obtain ⟨c_R0, c_fin, hLoadFin, hFitsFin, hExFin, hpcFin, htFin, _, _,
        _, hRelFin, hCap0Fin, _⟩ :=
        exec_segFinPrep2 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sFP2 hpcFP hSysFP hFitsSnap
          (fun i => (hEmbRFP i).trans (hRegsRσ i))
          (fun j hj => (hMemBankFP j hj).trans (hMemRσ j hj))
          hx₂ hIn2LenFP hIn2MemFP hFPTime
      rw [hExFin]
      have hDecEq : decide (c_fp.data.regs mRegPaused ≠ 0) = bOut := by
        rw [hPausedFP, hP01]; cases bOut <;> decide
      rw [hDecEq] at hLoadFin
      have hTimeFin : 32 * c_fin.time + 314 * R.tFin + 2512 * qFin + 640 ≤ 32 * (T_H - 7) := by
        linarith
      have hCapFinEq : c_fin.data.regs (mCapReg 0) = σ.data.regs (mCapReg 0) := by
        rw [hCap0Fin, hCap0FP, Nat.min_eq_left hCap0Leσ]
      dsimp only [mprimStage2]
      exact stage2_finish_honest MP hLay h7TH hSR_lt hSR_fit hLoadFin hFitsFin hRelFin hpcFin
        hTimeFin (hDoneCert sc hsc_nIO)
        (by rw [hCapFinEq]; exact hCap2 sc hsc_nIO)
    · rw [hP01] at hEq2; cases bOut <;> simp at hEq2
  · exact False.elim hMidBody
  · -- Case 2: `.paused (.inr kq) snapR k_X`
    obtain ⟨fuel_B, c_mp_rem, W_rem, c_B, ptr, len, outR, outLen, kSite, nextB, k_oa, rem, hkSite,
      hP2, hcMpLe, hcMpCap1, hWRemLe, hRem0Le, hRem1Le, hR0σ, hR1σ, hQSaveLσ, hQSaveLe, hSQMemσ,
      hAOutσ, hARetσ, hSiteEq, hRegsBσ, hSaveLowσ, hLowHighσ, hFitsSnap, hRegsRσ, hMemRσ,
      hPausedCert, hPausedHR, hPostResp, hCap2⟩ := hMidBody
    rcases exec_segBoot2_entry2 (spec := MPrimGA ℓ Pt) (maxTime := T_H)
        hLay hFitsσ hx₂ hLoadL0 sBoot2 sEnt2 h20000_TH with
      ⟨hEq3, _⟩ | ⟨hNe2, _⟩ |
      ⟨_, c_res, hExRes, hpcRes, htRes, _, _, hSysRes, hCap0Res, hCap1Res, hQFRes, hR0Res, hR1Res,
        hIn2LenRes, hQSaveRes, hAOutRes, hARetRes, hEmbBRes, hEmbRRes, hIn2MemRes,
        hMemLow1Res, hMemLow2Res, hMemSQRes, hLoadSnapRes⟩
    · omega
    · exact absurd hP2 hNe2
    · rw [hExRes]
      obtain ⟨c_R0, hLoadR0, hFitsR0, hRelR0⟩ := hLoadSnapRes snapR hFitsSnap hRegsRσ hMemRσ
      have hQF_le_qtot : P.qf ≤ b.q_total := le_of_eq hQFEq
      have hBud2 := (shcr_entry_budget S b b.q_ro T_ki T_exec c_exec W_exec P.w P.n
        R T_unif T_split qInit qCD qRes qFin qPreK qPostK hLay.n_min hLay.n_max
        hSlack hTu hTs hTimeU hKindB
        (tBoot := c_res.time) (cMp0 := c_mp_rem) (qf0 := P.qf) (r00 := rem 0) (r10 := rem 1)
        htRes hcMpLe hQF_le_qtot hRem0Le hRem1Le).2.2
      set useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro)
      set stepMax : Fin 2 → ℕ :=
        if useUnif then fun _ => max R.tPre R.tPost
        else fun k => max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n
      change 32 * c_res.time + 314 * R.tRes + 2512 * qRes + 32 * (42 * P.n + 620) +
        32 * (T_exec + 36 * c_mp_rem + 12 * W_exec) +
        32 * (P.qf * (64 * P.n + 720)) +
        314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax P.qf (rem 0) (rem 1) + R.tFin) +
        2512 * (remQs2 useUnif qPostK P.qf (rem 0) (rem 1) + qFin) +
        32 * (22 * P.n + 10000) + 640 ≤ 32 * (T_H - 7) at hBud2
      have hPhaseRes := hPausedCert sc hsc_nIO
      have hRunRes := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR0
        (fun _ _ hp => hp.1) hPhaseRes
      obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR0
      have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
      have h0qf2 : 0 ≤ P.qf * (64 * P.n + 720) := Nat.zero_le _
      have hTimeRes : 32 * c_res.time + 314 * R.tRes + 2512 * qRes + 640 ≤ 32 * (T_H - 7) := by
        linarith
      dsimp only [mprimStage2]
      have hRHS_eq :
          simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (simulateQ (embedPrimOnly ℓ Pt)
              (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.resumeP R.tRes snapR
                ((shcrWire (keyIndGame S)).cIn₂.encode sc)) >>=
              fun (respBits, snap₁) =>
                mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
                  (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                  (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                  (k_X ((shcrWire (keyIndGame S)).game.decR kq respBits)) b.q_total snap₁ >>=
                  fun (bOut, snap₂) =>
                    simulateQ (embedPrimOnly ℓ Pt)
                      (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
                        ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                          (shcrWire (keyIndGame S)).cIn₂.encode sc)) >>=
                      fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) =
          simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (simulateQ (embedPrimOnly ℓ Pt)
              (ramExec (spec := primSpec) P.w R.resumeP R.tRes c_R0)) >>=
            fun o =>
              let res : List Bool × RAMSnapshot R.r :=
                match o with
                | some (out, c) => (out, ⟨c.data, c.touched⟩)
                | none => ([], RAMSnapshot.empty R.r)
              simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                (mprimCoinHandleLoop ℓ Pt P.w R.handlePostP
                  (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
                  (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
                  (k_X ((shcrWire (keyIndGame S)).game.decR kq res.1)) b.q_total res.2 >>=
                  fun (bOut, snap₂) =>
                    simulateQ (embedPrimOnly ℓ Pt)
                      (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
                        ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                          (shcrWire (keyIndGame S)).cIn₂.encode sc)) >>=
                      fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)) := by
        change simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.resumeP R.tRes snapR
              (BitCodec.encode sc)) >>= _) = _
        rw [simulateQ_bind, evalRAMPhase_eq_ramExec_pure hLoadR0]
        simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
        refine bind_congr fun o => ?_
        rcases o with _ | ⟨out, c⟩ <;> rfl
      rw [hRHS_eq]
      let K_res : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) Bytes :=
        fun (respBits, snap₁) =>
          MainSecurity.runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
            (stepFuel P.w R.tPost R.tPostK (shcrWire (keyIndGame S)).game)
            (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (k_oa ((shcrWire (keyIndGame S)).game.decR kq respBits))) b.q_total snap₁ >>=
            fun (bOut, snap₂) =>
              evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.finishP R.tFin snap₂
                ((shcrWire (keyIndGame S)).cAOut.encode bOut ++
                  (shcrWire (keyIndGame S)).cIn₂.encode sc) >>=
                fun (outBits, _) => pure ((shcrWire (keyIndGame S)).cOut.decodeOut outBits)
      have hCap0ResEq : c_res.data.regs (mCapReg 0) = σ.data.regs (mCapReg 0) :=
        hCap0Res.trans (Nat.min_eq_left hCap0Leσ)
      have hCap1ResEq : c_res.data.regs (mCapReg 1) = σ.data.regs (mCapReg 1) :=
        hCap1Res.trans (Nat.min_eq_left hCap1Leσ)
      have hCapEvalRes :
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
              (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.resumeP R.tRes snapR
                (BitCodec.encode sc) >>= K_res))
            (fun q => q.isRight = true) (c_res.data.regs (mCapReg 0)) := by
        rw [hCap0ResEq]
        exact hCap2 sc hsc_nIO
      refine rPhase_exec_honest_prim MP
        (S₀ := support
          (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (simulateQ (embedPrimOnly ℓ Pt)
              (ramExec (spec := primSpec) P.w R.resumeP R.tRes c_R0))))
        hw8 hBanks7 hSR_fit (Nat.sub_le T_H 7) hLay.leaves2_le slRes2 sRes2 sSub2
        hRunRes hFitsR0 hRelR0
        (by rw [hpcRes, hpcR0, Nat.add_zero])
        (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTimeRes)
        (fun _ hz => hz)
        (isQueryBoundP_rPhaseRemComp_of_evalRAMPhase_bind hLoadR0 K_res hCapEvalRes)
        (fun respBits c_R_end c_exit hMemS₀ hpcEx _ _ htREnd hqREnd
          ⟨_, hRespCanon, hPostLoop0⟩ hFitsREnd hRelREnd hOutEq hOB1 hOB2 htEx2 _
          _ hMemEx hPrEx hCap0Ex hCap1Ex => ?_)
      simp only [htR0, hqR0, Nat.sub_zero] at htEx2 hCap0Ex
      have hHonExec := support_embedPrimOnly_restrictHonest_local hP hSpqr _ hMemS₀
      have hHonEval : (respBits, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot R.r)) ∈
          supportHonest PrimAnsHonest
            (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.resumeP R.tRes snapR
              ((shcrWire (keyIndGame S)).cIn₂.encode sc)) := by
        dsimp only [supportHonest] at hHonExec ⊢
        change _ ∈ support (simulateQ (restrictHonest PrimAnsHonest)
          (evalRAMPhase P.w RAMMacros.none R.resumeP R.tRes snapR (BitCodec.encode sc)))
        rw [evalRAMPhase_eq_ramExec_pure hLoadR0, simulateQ_bind, mem_support_bind_iff]
        exact ⟨some (respBits, c_R_end), hHonExec, by simp⟩
      obtain ⟨_, hRespLenLe, hHonPost0⟩ := hPausedHR sc hHonSC _ hHonEval
      have hAnsMem := support_embedPrimOnly_subset_supportAnsAt _ hMemS₀
      have hCapCont := isQueryBoundP_cont_of_evalRAMPhase_mem hLoadR0 hAnsMem hCapEvalRes
      have hSysEx : ShcrSysInv P c_exit.data := shcrSysInv_of_rExit hSysRes hRelREnd hPrEx
      have hTimeDel : c_exit.time + (42 * P.n + 610) ≤ T_H := by
        have h32 : 32 * (c_exit.time + (42 * P.n + 610)) ≤ 32 * (T_H - 7) := by linarith
        exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
      have hPkKqLe := packBits_kq_le hLay hQSaveLe
      obtain ⟨hShortEff, c_out, hExOut, hpcOut, htOut, _, _, hSysOut,
        hRegsBOut, hMemLowOut, hMemMidOut, hRegsOut⟩ :=
        exec_deliverResp2Code (spec := MPrimGA ℓ Pt) hLay sDelRes2 sAdv2 hpcEx hSysEx
          ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQSaveL, mSys], by simp [mRegQSaveL, mSys]⟩)))).trans
            (hQSaveRes.trans hQSaveLσ))
          hQSaveLe
          (fun j hj => by
            have hge7 : 7 * P.bankSz ≤ P.saveQBase + j := by rw [hSQB]; omega
            have hltSI2 : P.saveQBase + j < P.saveIn2Base := by rw [hSQB, hSI2]; omega
            rw [hMemEx _ (Or.inr hge7), hMemSQRes _ ⟨by omega, hltSI2⟩]
            exact hSQMemσ j hj)
          ⟨hOB1, hOB2⟩ hOutEq hRespCanon
          ((hPrEx _ (Or.inl ⟨by simp [mRegAOut, mSys], by simp [mRegAOut, mSys]⟩)).trans
            (hAOutRes.trans hAOutσ))
          ((hPrEx _ (Or.inl ⟨by simp [mRegARet, mSys], by simp [mRegARet, mSys]⟩)).trans
            (hARetRes.trans hARetσ))
          hkSite hSiteEq
          (fun r hr => (hPostResp ⟨r, hr⟩).1)
          (fun j => (hPrEx _ (Or.inr (Or.inr (Or.inr (by simp [mEmbB]))))).trans
            ((hEmbBRes j).trans (hRegsBσ j)))
          (fun a ha => by
            rw [hMemEx _ (Or.inl ha)]
            by_cases hltSL : a < P.saveLowWords
            · exact (hMemLow1Res a hltSL).trans (hSaveLowσ a hltSL)
            · exact (hMemLow2Res a ⟨by omega, ha⟩).trans (hLowHighσ a ⟨by omega, ha⟩))
          hTimeDel
      rw [hExOut]
      let rSub : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } :=
        ⟨if P.n < respBits.length then KeyIndResponse.noneResp
         else decodeOrDefault KeyIndResponse.noneResp respBits, hShortEff⟩
      have hrSubEq : rSub.1 = (shcrWire (keyIndGame S)).game.decR kq respBits := by
        dsimp only [rSub]
        rw [ite_eq_right_iff.2 fun hlt => False.elim ((Nat.not_lt.2 hRespLenLe) hlt)]
        rfl
      obtain ⟨_, hNextBEq, htBLeR, hHBR, hCBR, hWBR, hFBR, hEqXR, hEqOAR, hQMpR, hAdvBndR⟩ :=
        hPostResp rSub
      have hRelOut : AdvPhaseInv .shifted P.w P.bankSz (nextB rSub) c_out :=
        hSysOut.toAdvPhaseInv
          (fun j => by rw [hNextBEq]; exact hRegsBOut j)
          (fun a ha => by rw [hNextBEq]; exact hMemLowOut a ha)
      have hQFOut : c_out.data.regs mRegQF = b.q_total :=
        (hRegsOut _ (by simp [mRegQF, mSys]) (by simp [mRegQF, mSys, mEmbB]; omega)).trans
          ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩)))).trans
            (hQFRes.trans hQFEq))
      have hR0Out : c_out.data.regs mRegRem0 = rem 0 :=
        (hRegsOut _ (by simp [mRegRem0, mSys]) (by simp [mRegRem0, mSys, mEmbB]; omega)).trans
          ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩)))).trans
            (hR0Res.trans hR0σ))
      have hR1Out : c_out.data.regs mRegRem1 = rem 1 :=
        (hRegsOut _ (by simp [mRegRem1, mSys]) (by simp [mRegRem1, mSys, mEmbB]; omega)).trans
          ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩)))).trans
            (hR1Res.trans hR1σ))
      have hCap0Out : c_out.data.regs (mCapReg 0) = c_res.data.regs (mCapReg 0) - c_R_end.queries := by
        rw [hRegsOut _ (by simp [mCapReg, mSys]) (by simp [mCapReg, mSys, mEmbB]; omega)]
        exact hCap0Ex
      have hCap1Out : c_out.data.regs (mCapReg 1) = σ.data.regs (mCapReg 1) := by
        rw [hRegsOut _ (by simp [mCapReg, mSys]) (by simp [mCapReg, mSys, mEmbB]; omega),
            hCap1Ex]
        exact hCap1ResEq
      have hPotOut : shcrTimePot2 useUnif R stepMax qPostK qFin T_exec c_mp_rem W_rem P.n
          (nextB rSub) c_out ≤ 32 * (T_H - 7) := by
        unfold shcrTimePot2
        rw [hQFOut, hR0Out, hR1Out]
        rw [hQFEq] at hBud2
        have hSubLe : T_exec - (nextB rSub).time ≤ T_exec := Nat.sub_le _ _
        have := Nat.zero_le (b.q_total * (64 * P.n + 720))
        linarith
      dsimp only
      rw [← hrSubEq]
      exact stage2_advLoop_honest MP hP hSpqr hLay hNE_MP (by omega) h7TH hSR_lt hSR_fit
        hKindB.2.1 (fun hF k => by dsimp [stepMax]; rw [hF]; rfl) hx₂
        fuel_B hHBR hCBR hWBR hFBR
        hSysOut hRelOut (by rw [hNextBEq]; exact hpcOut)
        ⟨hQFOut, by rw [← hQFEq]; dsimp [MPrimShcrParams.qf]; omega⟩
        ⟨hR0Out, by
          have : keyIndKindCounts b 0 ≤ P.qf := by rw [hQFEq]; exact Nat.min_le_right _ _
          have : P.qf < 2 ^ P.w := by dsimp [MPrimShcrParams.qf]; omega
          omega⟩
        ⟨hR1Out, by
          have : keyIndKindCounts b 1 ≤ P.qf := by rw [hQFEq]; exact Nat.min_le_right _ _
          have : P.qf < 2 ^ P.w := by dsimp [MPrimShcrParams.qf]; omega
          omega⟩
        ((hRegsOut _ (by simp [mRegIn2Len, mSys]) (by simp [mRegIn2Len, mSys, mEmbB]; omega)).trans
          ((hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegIn2Len, mSys], by simp [mRegIn2Len, mSys]⟩)))).trans
            hIn2LenRes))
        (fun j hj => by
          have hge7 : 7 * P.bankSz ≤ P.saveIn2Base + j := by rw [hSI2]; omega
          rw [hMemMidOut _ (Or.inr hge7), hMemEx _ (Or.inr hge7)]
          exact hIn2MemRes j hj)
        hFitsREnd
        (fun i => (hRegsOut _ (by simp [mEmbR]; omega)
          (by intro e; have := congrArg Fin.val e; simp [mEmbR, mEmbB] at this; omega)).trans
          (hRelREnd.regs_eq i))
        (fun j hj => (hMemMidOut _ (Or.inl ⟨by omega, by omega⟩)).trans (hRelREnd.mem_eq j hj))
        hPostLoop0 hHonPost0 hPotOut
        hEqXR hEqOAR hQMpR (by rw [hCap1Out]; exact hcMpCap1) hAdvBndR
        (by rw [hCap0Out, hrSubEq]; exact hCapCont)

/-! ### §4C. Stage-1 Honest Coupling (`stage1_honest_coup`) & Unconditional `shcrMPrimExecSound` -/

private theorem coupPure_and_right_support {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} {Rel : α → β → Prop} {Q : β → Prop}
    {X : OracleComp spec α} {Y : OracleComp spec β}
    (h : CoupPure Rel X Y) (hQ : ∀ y ∈ support Y, Q y) :
    CoupPure (fun a b => Q b ∧ Rel a b) X Y := by
  obtain ⟨J, hX, hY, hJR⟩ := h
  refine ⟨J, hX, hY, fun p hp => ⟨hQ p.2 ?_, hJR p hp⟩⟩
  rw [← hY, support_map]
  exact Set.mem_image_of_mem Prod.snd hp

private theorem stage1_cd_honest {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt)
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ}
    {qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B} {dBOut bOut : Bool}
    {snapR : RAMSnapshot R.r} {c_R0 : RAMCfg R.r} {c_cd : RAMCfg (mprimRegs R.r r_B)}
    (hLay : ShcrLayoutOK P R p_B)
    (h7TH : 7 ≤ T_H)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLoadR : ramLoad P.w snapR (BitCodec.encode bOut) = some c_R0)
    (hFitsR : RAMDataFits P.w c_R0.data)
    (hRelR : RPhaseInv P.w P.bankSz c_R0 c_cd)
    (hpc : c_cd.pc = cdPhase1PC (r_B := r_B) R)
    (hPaused : c_cd.data.regs mRegPaused = (if bOut then 1 else 0))
    (hCap0Le : c_cd.data.regs (mCapReg 0) ≤ P.cap0)
    (hCap1Le : c_cd.data.regs (mCapReg 1) ≤ P.cap1)
    (hTime : 32 * c_cd.time + 314 * R.tCD + 2512 * qCD + 640 ≤ 32 * (T_H - 7))
    (hPhaseCD : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.chDoneP R.tCD qCD S_R
      pqPrimAnsBudget
      (fun chBits snap' =>
        (∀ a ∈ snap'.touched, a < S_R) ∧
        (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
        RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none qFin
          (keyIndNIO P.n) S_R pqPrimAnsBudget bOut snap')
      snapR ((shcrWire (keyIndGame S)).cAOut.encode bOut))
    (hCapAll : ∀ x₂ : Bytes × Bytes,
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          ((evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.chDoneP R.tCD snapR
              ((shcrWire (keyIndGame S)).cAOut.encode bOut) >>= fun p =>
              pure ((shcrWire (keyIndGame S)).cCh.decodeOut p.1,
                RAMTransducerMid.done bOut p.2)) >>= fun cm =>
            R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) cm.2 x₂ b.q_total))
        (fun q => q.isRight = true) (c_cd.data.regs (mCapReg 0))) :
    CoupPure
      (fun (x : Bytes × _) (y : Bytes × _) => x.1 = y.1 ∧
        ShcrRelMachCore S b ℓ MP P R p_B dBOut T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
          x.2 y.2)
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (simulateQ (embedPrimOnly ℓ Pt)
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.chDoneP R.tCD snapR
            ((shcrWire (keyIndGame S)).cAOut.encode bOut)) >>=
          fun (chBits, snap') =>
            pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits, .done bOut snap')))
      (decodeChooseOut <$>
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_cd)) := by
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, _, _, _, _, sCD, sPostCD, sSub1, _, _, _⟩ :=
    mprimShcrProg1_segments P R p_B
  obtain ⟨_, _, slCD⟩ := rLeaves1_slices (r_B := r_B) R
  have hRunCD := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR
    (fun _ _ hp => hp.1) hPhaseCD
  obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
  have hDummy2 : ((shcrWire (keyIndGame S)).cIn₂.encode (([] : Bytes), ([] : Bytes))).length ≤
      keyIndNIO P.n := by
    have hE : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length = 2 := by decide
    change (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ P.n + 2 ^ 18
    rw [hE]; omega
  let K_cd (x₂ : Bytes × Bytes) : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) Bytes :=
    fun p => R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) (.done bOut p.2) x₂ b.q_total
  have hCapEvalCD : ∀ x₂, ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.chDoneP R.tCD snapR
            (BitCodec.encode bOut) >>= K_cd x₂))
        (fun q => q.isRight = true) (c_cd.data.regs (mCapReg 0)) := fun x₂ hx₂ => by
    have h0 := hCapAll x₂ hx₂
    rw [bind_assoc] at h0
    simp only [pure_bind] at h0
    exact h0
  have hLHS_eq :
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (simulateQ (embedPrimOnly ℓ Pt)
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.chDoneP R.tCD snapR
            ((shcrWire (keyIndGame S)).cAOut.encode bOut)) >>=
          fun (chBits, snap') =>
            pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
              (RAMTransducerMid.done bOut snap' :
                RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r))) =
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (simulateQ (embedPrimOnly ℓ Pt)
          (ramExec (spec := primSpec) P.w R.chDoneP R.tCD c_R0)) >>=
        fun o =>
          let res : List Bool × RAMSnapshot R.r :=
            match o with
            | some (out, c) => (out, ⟨c.data, c.touched⟩)
            | none => ([], RAMSnapshot.empty R.r)
          pure ((shcrWire (keyIndGame S)).cCh.decodeOut res.1,
            RAMTransducerMid.done bOut res.2) := by
    change simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
      (simulateQ (embedPrimOnly ℓ Pt)
        (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.chDoneP R.tCD snapR
          (BitCodec.encode bOut)) >>= _) = _
    rw [simulateQ_bind, evalRAMPhase_eq_ramExec_pure hLoadR]
    simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
    refine bind_congr fun o => ?_
    rcases o with _ | ⟨out, c⟩ <;> rfl
  rw [hLHS_eq]
  refine rPhase_exec_coup_honest_prim MP
    (S₀ := support
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (simulateQ (embedPrimOnly ℓ Pt)
          (ramExec (spec := primSpec) P.w R.chDoneP R.tCD c_R0))))
    hw8 hBanks7 hSR_fit (Nat.sub_le T_H 7) hLay.leaves1_le slCD sCD sSub1
    hRunCD hFitsR hRelR
    (by rw [hpc, hpcR0, Nat.add_zero])
    (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTime)
    (fun _ hz => hz)
    (isQueryBoundP_rPhaseRemComp_of_evalRAMPhase_bind hLoadR (K_cd ([], []))
      (hCapEvalCD ([], []) hDummy2))
    (fun chBits c_R_end c_exit hMemS₀ hpcEx _ _ _ _
      ⟨_, _, hDone2⟩ hFitsREnd hRelREnd hOutEq _ hOB2 htEx2 _
      _ _ hPrEx hCap0Ex hCap1Ex => ?_)
  simp only [htR0, hqR0, Nat.sub_zero] at htEx2 hCap0Ex
  have hAnsMem := support_embedPrimOnly_subset_supportAnsAt _ hMemS₀
  obtain ⟨c_end, hExHalt, _, hDataEq, _⟩ :=
    exec_postExit_halt (spec := MPrimGA ℓ Pt) (maxTime := T_H) (by omega) hB16 sPostCD hpcEx hOB2
      hOutEq (tLim := T_H - 7) (by omega) (by omega)
  rw [hExHalt, simulateQ_pure, map_pure]
  refine CoupPure.pure ⟨rfl, ?_, ?_, ?_, hFitsREnd, ?_, ?_, hDone2, ?_⟩
  · dsimp only [decodeChooseOut]; rw [hDataEq, hCap0Ex]; omega
  · dsimp only [decodeChooseOut]; rw [hDataEq, hCap1Ex]; exact hCap1Le
  · dsimp only [decodeChooseOut]; rw [hDataEq]
    exact (hPrEx mRegPaused
      (Or.inr (Or.inl ⟨by simp [mRegPaused, mSys], by simp [mRegPaused, mSys]⟩))).trans hPaused
  · intro i; dsimp only [decodeChooseOut]; rw [hDataEq]; exact hRelREnd.regs_eq i
  · intro j hj; dsimp only [decodeChooseOut]; rw [hDataEq]; exact hRelREnd.mem_eq j hj
  · intro x₂ hx₂
    dsimp only [decodeChooseOut]
    rw [hDataEq, hCap0Ex]
    exact isQueryBoundP_cont_of_evalRAMPhase_mem hLoadR hAnsMem (hCapEvalCD x₂ hx₂)

private abbrev Stage1HonestGoal {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (b : QueryBudget) (ℓ : ℕ)
    (MP : ModelPrimBundle ℓ Pt)
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer)
    {r_B : ℕ} (T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ)
    (useUnif : Bool) (stepMax qPreK qPostK : Fin 2 → ℕ)
    (p_B : RAMProgram r_B) (dBOut : Bool)
    (fuel_B : ℕ) : Prop :=
  ∀ {c_mp_rem W_rem fuel_R : ℕ} {rem : Fin 2 → ℕ}
    {snapR : RAMSnapshot R.r} {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs R.r r_B)}
    {X_rem oa_spec : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool},
    c_mp_rem ≤ c_exec →
    W_rem ≤ W_exec →
    rem 0 ≤ keyIndKindCounts b 0 →
    rem 1 ≤ keyIndKindCounts b 1 →
    ShcrAdvHalts Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B c_B →
    ShcrAdvCanon Pt S ℓ P p_B T_exec fuel_B c_B →
    ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) fuel_B W_rem c_B →
    RAMDataFits P.w c_B.data →
    ShcrSysInv P c_L.data →
    AdvPhaseInv .shifted P.w P.bankSz c_B c_L →
    c_L.pc = advBase1PC (r_B := r_B) R + c_B.pc →
    c_L.data.regs mRegQF = fuel_R ∧ fuel_R ≤ b.q_total ∧ fuel_R < 2 ^ P.w →
    c_L.data.regs mRegRem0 = rem 0 ∧ rem 0 < 2 ^ P.w →
    c_L.data.regs mRegRem1 = rem 1 ∧ rem 1 < 2 ^ P.w →
    c_L.data.regs (mCapReg 0) ≤ P.cap0 →
    c_L.data.regs (mCapReg 1) ≤ P.cap1 →
    RAMDataFits P.w snapR.data →
    (∀ i : Fin R.r, c_L.data.regs (mEmbR i) = snapR.data.regs i) →
    (∀ j < P.bankSz, c_L.data.mem (4 * P.bankSz + j) = snapR.data.mem j) →
    RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
      qCD qRes qFin qPreK qPostK P.n (keyIndNIO P.n) S_R pqPrimAnsBudget pqPrimAnsBudget
      (fun _ => True) fuel_R rem snapR →
    RAMStage1LoopHonestResp (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total P.n
      ShcrIn₂Honest PrimAnsHonest PrimAnsHonest (fun _ => True) fuel_R rem snapR →
    shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem P.n c_B c_L ≤
      32 * (T_H - 7) →
    eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
      (decodeExecOut dBOut <$>
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B) X_rem →
    eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
      (decodeExecOut dBOut <$>
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B) oa_spec →
    IsQueryBoundP oa_spec (fun t => t matches .inr (.inl _)) c_mp_rem →
    c_mp_rem ≤ c_L.data.regs (mCapReg 1) →
    AdvGameBounded (shcrWire (keyIndGame S)).game fuel_R rem P.n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa_spec) →
    (∀ x₂ : Bytes × Bytes,
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
            R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
            (shcrWire (keyIndGame S)).cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa_spec) fuel_R snapR >>=
            fun (_, mid) =>
              R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total))
        (fun q => q.isRight = true) (c_L.data.regs (mCapReg 0))) →
    CoupPure
      (fun (x : Bytes × _) (y : Bytes × _) => x.1 = y.1 ∧
        ShcrRelMachCore S b ℓ MP P R p_B dBOut T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
          x.2 y.2)
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
          (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
          R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
          (shcrWire (keyIndGame S)).cAOut X_rem fuel_R snapR))
      (decodeChooseOut <$>
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L))

@[reducible] private def stage1PostPreComp {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (S : Setup) (ℓ : ℕ)
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer) (f_R' : ℕ) (kq : KeyIndQuery S)
    (snap' : RAMSnapshot R.r)
    (k_X : KeyIndResponse → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (out_R : List Bool) :
    OracleComp (unifSpec + MPrimGA ℓ Pt)
      (Bytes × RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r) :=
  match out_R with
  | true :: chBits =>
      pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
        RAMTransducerMid.paused (.inr kq) snap' k_X)
  | false :: respBits =>
      mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
        (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
        R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
        (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
        (k_X ((shcrWire (keyIndGame S)).game.decR kq respBits)) f_R' snap'
  | [] =>
      mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
        (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
        R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
        (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
        (k_X ((shcrWire (keyIndGame S)).game.decR kq [])) f_R' snap'

private theorem stage1_advLoop_honest_postPre {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt)
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ}
    {useUnif : Bool} {stepMax qPreK qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B} {dBOut : Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hTH_fit : T_H * (P.w + 1) < P.bankSz)
    {fuel_B c_mp_rem W_rem f_R' : ℕ} {rem : Fin 2 → ℕ}
    {c_B : RAMCfg r_B} {c_L c_pre c_exit : RAMCfg (mprimRegs R.r r_B)}
    {c_R_end : RAMCfg R.r} {out_R : List Bool}
    {k_X k_oa : KeyIndResponse → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (ih : Stage1HonestGoal S b ℓ MP P R T_H T_exec c_exec W_exec Sp_B S_R
      qCD qRes qFin useUnif stepMax qPreK qPostK p_B dBOut fuel_B)
    (hcMpLe : c_mp_rem ≤ c_exec) (hWRemLe : W_rem ≤ W_exec)
    (hRem0Le : rem 0 ≤ keyIndKindCounts b 0) (hRem1Le : rem 1 ≤ keyIndKindCounts b 1)
    (hQF : c_L.data.regs mRegQF = f_R' + 1)
    (hQFQtot : f_R' + 1 ≤ b.q_total) (hQFFit : f_R' + 1 < 2 ^ P.w)
    (hR0 : c_L.data.regs mRegRem0 = rem 0) (hR0Fit : rem 0 < 2 ^ P.w)
    (hR1 : c_L.data.regs mRegRem1 = rem 1) (hR1Fit : rem 1 < 2 ^ P.w)
    (hCap0Le : c_L.data.regs (mCapReg 0) ≤ P.cap0)
    (hCap1Le : c_L.data.regs (mCapReg 1) ≤ P.cap1)
    (hPot : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem P.n c_B c_L ≤
      32 * (T_H - 7))
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S)
    (nextB : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } → RAMCfg r_B)
    (hkSite : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite] = (c_B.pc, ptr, len, outR, outLen))
    (hkEqX : ∀ r (hr : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) (.inr kq) r),
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
        (decodeExecOut dBOut <$>
          ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
            (nextB ⟨r, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq r).1 hr⟩))
        (k_X r))
    (hkEqOA : ∀ r (hr : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) (.inr kq) r),
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
        (decodeExecOut dBOut <$>
          ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec
            (nextB ⟨r, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq r).1 hr⟩))
        (k_oa r))
    (hCapMP : IsQueryBoundP
      (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq)) k_oa)
      (fun t => t matches .inr (.inl _)) c_mp_rem)
    (hcMpCap1 : c_mp_rem ≤ c_L.data.regs (mCapReg 1))
    (hAdvBndNext : ∀ r : KeyIndResponse,
      AdvGameBounded (shcrWire (keyIndGame S)).game f_R'
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) P.n
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa r)))
    (htQ : ℕ) (htQ_le : htQ ≤ c_L.time + 10)
    (hKqLen : (BitCodec.encode kq).length ≤ P.n)
    (htPre : c_pre.time ≤ htQ + (22 * P.n + 68))
    (hSysPre : ShcrSysInv P c_pre.data)
    (hQFPre : c_pre.data.regs mRegQF = f_R')
    (hQSavePre : c_pre.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length)
    (hSQMemPre : ∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
      c_pre.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj)
    (hR0Pre : c_pre.data.regs mRegRem0 =
      (if keyIndQueryKind kq = 1 then rem 0 else rem 0 - 1))
    (hR1Pre : c_pre.data.regs mRegRem1 =
      (if keyIndQueryKind kq = 1 then rem 1 - 1 else rem 1))
    (hAOutPre : c_pre.data.regs mRegAOut = c_B.data.regs outR)
    (hARetPre : c_pre.data.regs mRegARet = kSite)
    (hRegsBPre : ∀ j : Fin r_B, c_pre.data.regs (mEmbB j) = c_B.data.regs j)
    (hMemLowPre : ∀ a < 4 * P.bankSz, c_pre.data.mem a = c_B.data.mem a)
    (hCap0Pre : c_pre.data.regs (mCapReg 0) = c_L.data.regs (mCapReg 0))
    (hCap1Pre : c_pre.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1))
    (hDecStep : stepFuel P.w R.tPre R.tPreK (keyIndGame S) kq +
        remSteps2 useUnif (max R.tPre R.tPost) stepMax (c_L.data.regs mRegQF - 1)
          (if keyIndQueryKind kq = 1 then c_L.data.regs mRegRem0 else c_L.data.regs mRegRem0 - 1)
          (if keyIndQueryKind kq = 1 then c_L.data.regs mRegRem1 - 1 else c_L.data.regs mRegRem1) ≤
      remSteps2 useUnif (max R.tPre R.tPost) stepMax (c_L.data.regs mRegQF)
        (c_L.data.regs mRegRem0) (c_L.data.regs mRegRem1))
    (hDecQs : qPreK (keyIndQueryKind kq) +
        remQs2 useUnif qPreK (c_L.data.regs mRegQF - 1)
          (if keyIndQueryKind kq = 1 then c_L.data.regs mRegRem0 else c_L.data.regs mRegRem0 - 1)
          (if keyIndQueryKind kq = 1 then c_L.data.regs mRegRem1 - 1 else c_L.data.regs mRegRem1) ≤
      remQs2 useUnif qPreK (c_L.data.regs mRegQF)
        (c_L.data.regs mRegRem0) (c_L.data.regs mRegRem1))
    (hPostResp : ShcrAdvPostResp Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B W_rem c_B ptr len outR outLen kq nextB)
    (hpcEx : c_exit.pc = postPre1PC (r_B := r_B) R)
    (htREnd : c_R_end.time ≤ stepFuel P.w R.tPre R.tPreK (keyIndGame S) kq)
    (hqREnd : c_R_end.queries ≤ qPreK (keyIndQueryKind kq))
    (hPostNil : out_R = [] → False)
    (hPostTrue : ∀ chBits, out_R = true :: chBits →
      (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
      RAMStage2PausedHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
        qRes qPostK qFin P.n (keyIndNIO P.n) S_R pqPrimAnsBudget kq
        ⟨c_R_end.data, c_R_end.touched⟩)
    (hPostFalse : ∀ respBits, out_R = false :: respBits →
      respBits = BitCodec.encode ((shcrWire (keyIndGame S)).game.decR kq respBits) ∧
      RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
        qCD qRes qFin qPreK qPostK P.n (keyIndNIO P.n) S_R pqPrimAnsBudget pqPrimAnsBudget
        (fun _ => True) f_R'
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
        ⟨c_R_end.data, c_R_end.touched⟩)
    (hHonTrue : ∀ chBits, out_R = true :: chBits →
      True ∧
      RAMStage2PausedHonestResp (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) P.n
        ShcrIn₂Honest PrimAnsHonest ((shcrWire (keyIndGame S)).cCh.decodeOut chBits) kq
        ⟨c_R_end.data, c_R_end.touched⟩)
    (hHonFalse : ∀ respBits, out_R = false :: respBits →
      respBits = BitCodec.encode ((shcrWire (keyIndGame S)).game.decR kq respBits) ∧
      respBits.length ≤ P.n ∧
      RAMStage1LoopHonestResp (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total P.n
        ShcrIn₂Honest PrimAnsHonest PrimAnsHonest (fun _ => True) f_R'
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
        ⟨c_R_end.data, c_R_end.touched⟩)
    (hFitsREnd : RAMDataFits P.w c_R_end.data)
    (hRelREnd : RPhaseInv P.w P.bankSz c_R_end c_exit)
    (hOutEq : unpackWords P.w c_exit.data.mem (c_exit.data.regs mRegROutR)
      (c_exit.data.regs mRegRLen) = out_R)
    (hOB1 : 4 * P.bankSz ≤ c_exit.data.regs mRegROutR)
    (hOB2 : c_exit.data.regs mRegROutR + wordsFor P.w (c_exit.data.regs mRegRLen) ≤ 5 * P.bankSz)
    (htEx2 : 32 * c_exit.time + 300 * wordsFor P.w (c_exit.data.regs mRegRLen) ≤
      32 * c_pre.time + 314 * c_R_end.time + 2512 * c_R_end.queries)
    (hMemEx : ∀ x, x < 4 * P.bankSz ∨ 7 * P.bankSz ≤ x → c_exit.data.mem x = c_pre.data.mem x)
    (hPrEx : ∀ rg, RPreservedReg rg → c_exit.data.regs rg = c_pre.data.regs rg)
    (hCap0Ex : c_exit.data.regs (mCapReg 0) = c_pre.data.regs (mCapReg 0) - c_R_end.queries)
    (hCap1Ex : c_exit.data.regs (mCapReg 1) = c_pre.data.regs (mCapReg 1))
    (hCapContPaused : ∀ chBits, out_R = true :: chBits → ∀ x₂,
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S))
            (.paused kq ⟨c_R_end.data, c_R_end.touched⟩
              (fun r => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa r)))
            x₂ b.q_total))
        (fun q => q.isRight = true) (c_pre.data.regs (mCapReg 0) - c_R_end.queries))
    (hCapContFalse : ∀ respBits, out_R = false :: respBits → ∀ x₂,
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
            R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
            (shcrWire (keyIndGame S)).cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (k_oa ((shcrWire (keyIndGame S)).game.decR kq respBits)))
            f_R' ⟨c_R_end.data, c_R_end.touched⟩ >>=
            fun (_, mid) =>
              R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total))
        (fun q => q.isRight = true) (c_pre.data.regs (mCapReg 0) - c_R_end.queries)) :
    CoupPure
      (fun (x : Bytes × _) (y : Bytes × _) => x.1 = y.1 ∧
        ShcrRelMachCore S b ℓ MP P R p_B dBOut T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
          x.2 y.2)
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (stage1PostPreComp (Pt := Pt) S ℓ P R f_R' kq ⟨c_R_end.data, c_R_end.touched⟩ k_X out_R))
      (decodeChooseOut <$>
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_exit)) := by
  cases And.intro htQ_le (And.intro hKqLen (And.intro htPre (And.intro htREnd
    (And.intro hqREnd (And.intro hQFQtot (And.intro hQFFit (And.intro hR0Fit
      (And.intro hR1Fit (And.intro hRem0Le (And.intro hRem1Le
        (And.intro hCap0Le hCap1Le)))))))))))
  obtain ⟨_, hB16, _, _, _, _, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, hSI2, _, _, _⟩ := shcrParams_addrs P
  obtain ⟨_, _, _, _, _, _, sPostPre1, _, _, _, _, _, sAdv1, _⟩ :=
    mprimShcrProg1_segments P R p_B
  let k := keyIndQueryKind kq
  have hQFMul : c_L.data.regs mRegQF * (64 * P.n + 720) =
      (64 * P.n + 720) + f_R' * (64 * P.n + 720) := by
    rw [hQF, Nat.succ_mul]; ring
  have h0fR : 0 ≤ f_R' * (64 * P.n + 720) := Nat.zero_le _
  have hSysEx : ShcrSysInv P c_exit.data := shcrSysInv_of_rExit hSysPre hRelREnd hPrEx
  have hTimePP : 32 * c_exit.time + 32 * (42 * P.n + 7000) +
      300 * wordsFor P.w (c_exit.data.regs mRegRLen) ≤ 32 * T_H := by
    unfold shcrTimePot1 at hPot
    have h32 : 32 * c_exit.time + 32 * (42 * P.n + 7000) +
        300 * wordsFor P.w (c_exit.data.regs mRegRLen) ≤ 32 * (T_H - 7) := by linarith
    exact le_trans h32 (Nat.mul_le_mul_left 32 (Nat.sub_le T_H 7))
  have hRLenFitW : c_exit.data.regs mRegRLen + P.w < 2 ^ P.w :=
    rlen_add_w_lt_of_time hLay.w_ge hLay.w_le hB16 (by omega) hTH_fit (by omega)
  have hPkKqLe := packBits_kq_le hLay (by omega : 1 + (BitCodec.encode kq).length ≤ P.n + 1)
  have hQSaveEx : c_exit.data.regs mRegQSaveL = 1 + (BitCodec.encode kq).length :=
    (hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQSaveL, mSys], by simp [mRegQSaveL, mSys]⟩)))).trans hQSavePre
  have hSQMemEx : ∀ j (hj : j < (packBits P.w (true :: BitCodec.encode kq)).length),
      c_exit.data.mem (P.saveQBase + j) = (packBits P.w (true :: BitCodec.encode kq))[j]'hj :=
    fun j hj => (hMemEx _ (Or.inr (by rw [hSQB]; omega))).trans (hSQMemPre j hj)
  have hAOutEx : c_exit.data.regs mRegAOut = c_B.data.regs outR :=
    (hPrEx _ (Or.inl ⟨by simp [mRegAOut, mSys], by simp [mRegAOut, mSys]⟩)).trans hAOutPre
  have hARetEx : c_exit.data.regs mRegARet = kSite :=
    (hPrEx _ (Or.inl ⟨by simp [mRegARet, mSys], by simp [mRegARet, mSys]⟩)).trans hARetPre
  have hRegsBEx : ∀ j : Fin r_B, c_exit.data.regs (mEmbB j) = c_B.data.regs j :=
    fun j => (hPrEx _ (Or.inr (Or.inr (Or.inr (by simp [mEmbB]))))).trans (hRegsBPre j)
  have hMemLowEx : ∀ a < 4 * P.bankSz, c_exit.data.mem a = c_B.data.mem a :=
    fun a ha => (hMemEx _ (Or.inl ha)).trans (hMemLowPre a ha)
  rcases exec_segPostPre1 (spec := MPrimGA ℓ Pt) hLay sPostPre1 sAdv1 hpcEx hSysEx
      hQSaveEx (by omega) hSQMemEx ⟨hOB1, hOB2⟩ hRLenFitW hOutEq
      (fun respBits hFalse => (hPostFalse respBits hFalse).1)
      hAOutEx hARetEx hkSite hSiteEq
      (fun r hr => (hPostResp ⟨r, hr⟩).1)
      hRegsBEx hMemLowEx hTimePP with
    ⟨hNil, _⟩ |
    ⟨chBits, hTrue, c_end, hExEnd, _, _, _, hPaused2, hSaveLowE, hLowHighE,
      hMemBankE, hMemSQE, hRegsE⟩ |
    ⟨respBits, hFalse, hShortEff, c_out, hExOut, hpcOut, htOut, _, _, hSysOut,
      hRegsBOut, hMemLowOut, hMemMidOut, hRegsOut⟩
  · exact False.elim (hPostNil hNil)
  · -- PAUSED at `kq`!
    obtain ⟨_, hPausedCert⟩ := hPostTrue chBits hTrue
    obtain ⟨_, hPausedHR0⟩ := hHonTrue chBits hTrue
    rw [hTrue]
    dsimp only [stage1PostPreComp]
    have hPausedHR : RAMStage2PausedHonestResp (shcrWire (keyIndGame S)) R P.w
        RAMMacros.none 2 b.q_total (Function.update rem k (rem k - 1)) P.n
        ShcrIn₂Honest PrimAnsHonest ([] : Bytes) kq ⟨c_R_end.data, c_R_end.touched⟩ :=
      hPausedHR0
    rw [hExEnd, simulateQ_pure, simulateQ_pure, map_pure]
    let rem' : Fin 2 → ℕ := Function.update rem k (rem k - 1)
    have hCap0End : c_end.data.regs (mCapReg 0) =
        c_pre.data.regs (mCapReg 0) - c_R_end.queries :=
      (hRegsE _ (by simp [mCapReg, mSys])).trans hCap0Ex
    have hCap1End : c_end.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) :=
      (hRegsE _ (by simp [mCapReg, mSys])).trans (hCap1Ex.trans hCap1Pre)
    rw [isQueryBoundP_qb_iff] at hCapMP
    refine CoupPure.pure ⟨rfl, ?_, ?_, ?_⟩
    · dsimp only [decodeChooseOut]; rw [hCap0End, hCap0Pre]; omega
    · dsimp only [decodeChooseOut]; rw [hCap1End]; exact hCap1Le
    · refine ⟨fuel_B, c_mp_rem, W_rem, c_B, ptr, len, outR, outLen, kSite,
        nextB, k_oa, rem', hkSite, hPaused2, hcMpLe,
        by dsimp only [decodeChooseOut]; rw [hCap1End]; exact hcMpCap1,
        hWRemLe,
        by dsimp only [rem']; rw [update_dec_fin2_zero]; split_ifs <;> omega,
        by dsimp only [rem']; rw [update_dec_fin2_one]; split_ifs <;> omega,
        ?_, ?_, ?_, by omega, ?_, ?_, ?_, hSiteEq, ?_,
        hSaveLowE, hLowHighE, hFitsREnd, ?_, ?_, hPausedCert, hPausedHR, ?_, ?_⟩
      · dsimp only [decodeChooseOut]
        rw [hRegsE _ (by simp [mRegRem0, mSys]),
            hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩))),
            hR0Pre]
        exact (update_dec_fin2_zero rem k).symm
      · dsimp only [decodeChooseOut]
        rw [hRegsE _ (by simp [mRegRem1, mSys]),
            hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩))),
            hR1Pre]
        exact (update_dec_fin2_one rem k).symm
      · exact (hRegsE _ (by simp [mRegQSaveL, mSys])).trans hQSaveEx
      · intro j hj
        exact (hMemSQE _ ⟨by omega, by rw [hSQB, hSI2]; omega⟩).trans (hSQMemEx j hj)
      · exact (hRegsE _ (by simp [mRegAOut, mSys])).trans hAOutEx
      · exact (hRegsE _ (by simp [mRegARet, mSys])).trans hARetEx
      · intro j
        exact (hRegsE _ (by simp [mEmbB]; omega)).trans (hRegsBEx j)
      · intro i
        exact (hRegsE _ (by simp [mEmbR]; omega)).trans (hRelREnd.regs_eq i)
      · intro j hj
        exact (hMemBankE _ ⟨by omega, by omega⟩).trans (hRelREnd.mem_eq j hj)
      · intro r
        have hShortSumR : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) (.inr kq) r.1 :=
          (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq r.1).2 r.2
        obtain ⟨h1, h2, _, h4, h5, h6, h7, h8⟩ := hPostResp r
        exact ⟨h1, h2, h4, h5, h6, h7, h8,
          hkEqX r.1 hShortSumR, hkEqOA r.1 hShortSumR,
          by simpa using hCapMP.2 r.1,
          advGameBounded_mono_fuel (by omega) (hAdvBndNext r.1)⟩
      · intro x₂ hx₂
        dsimp only [decodeChooseOut]
        rw [hCap0End]
        exact hCapContPaused chBits hTrue x₂ hx₂
  · -- CONTINUE in Stage 1 (`false :: respBits`)!
    have hCapContR := hCapContFalse respBits hFalse
    obtain ⟨_, hNextLoop1⟩ := hPostFalse respBits hFalse
    obtain ⟨_, hRespLenLe, hHonNext1⟩ := hHonFalse respBits hFalse
    rw [hFalse]
    dsimp only [stage1PostPreComp]
    rw [hExOut]
    obtain ⟨rSub, hrSub_def⟩ :
        ∃ rSub : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r },
          rSub = ⟨if P.n < respBits.length then KeyIndResponse.noneResp
            else decodeOrDefault KeyIndResponse.noneResp respBits, hShortEff⟩ := ⟨_, rfl⟩
    have hrSubEq : rSub.1 = (shcrWire (keyIndGame S)).game.decR kq respBits := by
      rw [hrSub_def]; dsimp only
      rw [ite_eq_right_iff.2 fun hlt => False.elim ((Nat.not_lt.2 hRespLenLe) hlt)]
      rfl
    have hShortSumK : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) (.inr kq) rSub.1 :=
      (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ kq rSub.1).2 rSub.2
    obtain ⟨_, hNextBEq, htBLtR, htBLeR, hHBR, hCBR, hWBR, hFBR⟩ := hPostResp rSub
    have hRelOut : AdvPhaseInv .shifted P.w P.bankSz (nextB rSub) c_out :=
      hSysOut.toAdvPhaseInv
        (fun j => by rw [hNextBEq, hrSub_def]; exact hRegsBOut j)
        (fun a ha => by rw [hNextBEq, hrSub_def]; exact hMemLowOut a ha)
    clear hrSub_def
    let rem' : Fin 2 → ℕ := Function.update rem k (rem k - 1)
    have hQFOut : c_out.data.regs mRegQF = f_R' := by
      rw [hRegsOut _ (Or.inl (by simp [mRegQF, mSys])),
          hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩))),
          hQFPre]
    have hR0Out : c_out.data.regs mRegRem0 = rem' 0 := by
      rw [hRegsOut _ (Or.inl (by simp [mRegRem0, mSys])),
          hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩))),
          hR0Pre]
      exact (update_dec_fin2_zero rem k).symm
    have hR1Out : c_out.data.regs mRegRem1 = rem' 1 := by
      rw [hRegsOut _ (Or.inl (by simp [mRegRem1, mSys])),
          hPrEx _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩))),
          hR1Pre]
      exact (update_dec_fin2_one rem k).symm
    have hCap0Out : c_out.data.regs (mCapReg 0) =
        c_pre.data.regs (mCapReg 0) - c_R_end.queries :=
      (hRegsOut _ (Or.inl (by simp [mCapReg, mSys]))).trans hCap0Ex
    have hCap1Out : c_out.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) :=
      (hRegsOut _ (Or.inl (by simp [mCapReg, mSys]))).trans (hCap1Ex.trans hCap1Pre)
    have hPotOut : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem P.n
        (nextB rSub) c_out ≤ 32 * (T_H - 7) := by
      unfold shcrTimePot1 at hPot ⊢
      rw [hQFOut, hR0Out, hR1Out]
      have hSubT : T_exec - (nextB rSub).time ≤ T_exec - c_B.time :=
        Nat.sub_le_sub_left (Nat.le_of_lt htBLtR) T_exec
      have hR0EqIf : rem' 0 = (if k = 1 then c_L.data.regs mRegRem0 else c_L.data.regs mRegRem0 - 1) := by
        rw [hR0]; exact update_dec_fin2_zero rem k
      have hR1EqIf : rem' 1 = (if k = 1 then c_L.data.regs mRegRem1 - 1 else c_L.data.regs mRegRem1) := by
        rw [hR1]; exact update_dec_fin2_one rem k
      have hF_eq : c_L.data.regs mRegQF - 1 = f_R' := by rw [hQF, Nat.add_sub_cancel]
      rw [hF_eq] at hDecStep hDecQs
      rw [hR0EqIf, hR1EqIf]
      linarith
    rw [← hrSubEq]
    rw [isQueryBoundP_qb_iff] at hCapMP
    exact ih hcMpLe hWRemLe
      (by dsimp only [rem']; rw [update_dec_fin2_zero]; split_ifs <;> omega)
      (by dsimp only [rem']; rw [update_dec_fin2_one]; split_ifs <;> omega)
      hHBR hCBR hWBR hFBR
      hSysOut hRelOut (by rw [hNextBEq]; exact hpcOut)
      ⟨hQFOut, by omega, by omega⟩
      ⟨hR0Out, by dsimp only [rem']; rw [update_dec_fin2_zero]; split_ifs <;> omega⟩
      ⟨hR1Out, by dsimp only [rem']; rw [update_dec_fin2_one]; split_ifs <;> omega⟩
      (by rw [hCap0Out, hCap0Pre]; omega)
      (by rw [hCap1Out]; exact hCap1Le)
      hFitsREnd
      (fun i => (hRegsOut _ (Or.inr ⟨by simp [mEmbR], by simp [mEmbR]⟩)).trans
        (hRelREnd.regs_eq i))
      (fun j hj => (hMemMidOut _ (Or.inl ⟨by omega, by omega⟩)).trans
        (hRelREnd.mem_eq j hj))
      hNextLoop1 hHonNext1 hPotOut
      (hkEqX rSub.1 hShortSumK) (hkEqOA rSub.1 hShortSumK)
      (by simpa using hCapMP.2 rSub.1)
      (by rw [hCap1Out]; exact hcMpCap1)
      (hAdvBndNext rSub.1)
      (fun x₂ hx₂ => by
        rw [hCap0Out, hrSubEq]
        exact hCapContR x₂ hx₂)

private theorem stage1_advLoop_honest_keyInd {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ}
    {useUnif : Bool} {stepMax qPreK qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B} {dBOut : Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hTH_fit : T_H * (P.w + 1) < P.bankSz)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLen2 : R.tPreK.length = 2)
    (hStepS : useUnif = false →
      ∀ k : Fin 2, stepMax k = max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n)
    {fuel_B c_mp_rem W_rem fuel_R : ℕ} {rem : Fin 2 → ℕ}
    {snapR : RAMSnapshot R.r} {c_B : RAMCfg r_B} {c_L : RAMCfg (mprimRegs R.r r_B)}
    {X_rem oa_spec : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (ih : Stage1HonestGoal S b ℓ MP P R T_H T_exec c_exec W_exec Sp_B S_R
      qCD qRes qFin useUnif stepMax qPreK qPostK p_B dBOut fuel_B)
    (hcMpLe : c_mp_rem ≤ c_exec) (hWRemLe : W_rem ≤ W_exec)
    (hRem0Le : rem 0 ≤ keyIndKindCounts b 0) (hRem1Le : rem 1 ≤ keyIndKindCounts b 1)
    (hSys : ShcrSysInv P c_L.data)
    (hQF : c_L.data.regs mRegQF = fuel_R) (hQFQtot : fuel_R ≤ b.q_total) (hQFFit : fuel_R < 2 ^ P.w)
    (hR0 : c_L.data.regs mRegRem0 = rem 0) (hR0Fit : rem 0 < 2 ^ P.w)
    (hR1 : c_L.data.regs mRegRem1 = rem 1) (hR1Fit : rem 1 < 2 ^ P.w)
    (hCap0Le : c_L.data.regs (mCapReg 0) ≤ P.cap0)
    (hCap1Le : c_L.data.regs (mCapReg 1) ≤ P.cap1)
    (hFitsSnap : RAMDataFits P.w snapR.data)
    (hRegsR : ∀ i : Fin R.r, c_L.data.regs (mEmbR i) = snapR.data.regs i)
    (hMemR : ∀ j < P.bankSz, c_L.data.mem (4 * P.bankSz + j) = snapR.data.mem j)
    (hLoop1 : RAMStage1LoopHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total
      qCD qRes qFin qPreK qPostK P.n (keyIndNIO P.n) S_R pqPrimAnsBudget pqPrimAnsBudget
      (fun _ => True) fuel_R rem snapR)
    (hHon1 : RAMStage1LoopHonestResp (shcrWire (keyIndGame S)) R P.w RAMMacros.none 2 b.q_total P.n
      ShcrIn₂Honest PrimAnsHonest PrimAnsHonest (fun _ => True) fuel_R rem snapR)
    (hPot : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_mp_rem W_rem P.n c_B c_L ≤
      32 * (T_H - 7))
    (hEqX : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
      (decodeExecOut dBOut <$>
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B) X_rem)
    (hEqOA : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
      (decodeExecOut dBOut <$>
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B) oa_spec)
    (hCapMP : IsQueryBoundP oa_spec (fun t => t matches .inr (.inl _)) c_mp_rem)
    (hcMpCap1 : c_mp_rem ≤ c_L.data.regs (mCapReg 1))
    (hAdvBnd : AdvGameBounded (shcrWire (keyIndGame S)).game fuel_R rem P.n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa_spec))
    (hCapAll : ∀ x₂ : Bytes × Bytes,
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
            R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
            (shcrWire (keyIndGame S)).cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa_spec) fuel_R snapR >>=
            fun (_, mid) =>
              R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total))
        (fun q => q.isRight = true) (c_L.data.regs (mCapReg 0)))
    (ptr len outR outLen : Fin r_B) (kSite : ℕ) (kq : KeyIndQuery S)
    (nextB : { r : KeyIndResponse // ShortAnsAt (keyIndSpec S) (fun _ => P.n) kq r } → RAMCfg r_B)
    (c_q : RAMCfg (mprimRegs R.r r_B))
    (hkSite : kSite < (advQuerySitesAux 0 p_B).length)
    (hSiteEq : (advQuerySitesAux 0 p_B)[kSite] = (c_B.pc, ptr, len, outR, outLen))
    (hSimB : ShcrAdvQSimB Pt S ℓ P p_B T_exec c_B kq nextB)
    (hExQ : ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L =
      ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_q)
    (hpcQ : c_q.pc = qHandler1PC (r_B := r_B) R)
    (htQ : c_q.time ≤ c_L.time + 10)
    (hRelQ : AdvPhaseInv .shifted P.w P.bankSz c_B c_q)
    (hAPtr : c_q.data.regs mRegAPtr = c_B.data.regs ptr)
    (hALen : c_q.data.regs mRegALen = c_B.data.regs len)
    (hAOut : c_q.data.regs mRegAOut = c_B.data.regs outR)
    (hARet : c_q.data.regs mRegARet = kSite)
    (hUnp : unpackWords P.w c_B.data.mem (c_B.data.regs ptr) (c_B.data.regs len) =
      true :: BitCodec.encode kq)
    (hLenLe : c_B.data.regs len ≤ P.n + 1)
    (hPtrFit : c_B.data.regs ptr + wordsFor P.w (c_B.data.regs len) ≤ 4 * P.bankSz)
    (hMemQ : ∀ x, c_q.data.mem x = c_L.data.mem x)
    (hPrQ : ∀ rg, AdvPreservedReg .shifted rg → c_q.data.regs rg = c_L.data.regs rg)
    (hMpCapQ : c_q.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1))
    (hPostResp : ShcrAdvPostResp Pt S b ℓ P p_B T_exec c_exec Sp_B fuel_B W_rem c_B ptr len outR outLen kq nextB) :
    CoupPure
      (fun (x : Bytes × _) (y : Bytes × _) => x.1 = y.1 ∧
        ShcrRelMachCore S b ℓ MP P R p_B dBOut T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
          x.2 y.2)
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
          (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
          R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
          (shcrWire (keyIndGame S)).cAOut X_rem fuel_R snapR))
      (decodeChooseOut <$>
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L)) := by
  have hKindLt : ∀ t : KeyIndQuery S, (shcrWire (keyIndGame S)).game.kind t < 2 :=
    fun t => (keyIndQueryKind t).isLt
  have hPrQF : AdvPreservedReg (r_R := R.r) (r_B := r_B) .shifted mRegQF :=
    Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩)
  have hPrR0 : AdvPreservedReg (r_R := R.r) (r_B := r_B) .shifted mRegRem0 :=
    Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩)
  have hPrR1 : AdvPreservedReg (r_R := R.r) (r_B := r_B) .shifted mRegRem1 :=
    Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩)
  have hPrCap0 : AdvPreservedReg (r_R := R.r) (r_B := r_B) .shifted (mCapReg 0) :=
    Or.inr (Or.inr (Or.inr ⟨0, by decide, rfl⟩))
  have hPrEmbR : ∀ i : Fin R.r, AdvPreservedReg (r_B := r_B) .shifted (mEmbR i) :=
    fun i => Or.inr (Or.inr (Or.inl ⟨by simp [mEmbR], by simp [mEmbR]⟩))
  obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
  obtain ⟨_, _, _, _, hSQB, hSI2, _, _, _⟩ := shcrParams_addrs P
  obtain ⟨_, _, _, _, sQH1, sPre1, sPostPre1, _, _, _, sSub1, _, sAdv1, _⟩ :=
    mprimShcrProg1_segments P R p_B
  obtain ⟨_, slPre1, _⟩ := rLeaves1_slices (r_B := r_B) R
  obtain ⟨_, _, hTime80⟩ := pot1_adv_time hPot
  have hw0 : 0 < P.w := by have := hLay.w_ge; omega
  have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
  obtain ⟨k_X, rfl, hkEqX⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqX
  obtain ⟨k_oa, rfl, hkEqOA⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqOA
  obtain ⟨hRTPos_spec, hkRemPos_spec, _, hAdvBndNext⟩ :=
    advGameBounded_step_game hKindLt hAdvBnd
  let k := keyIndQueryKind kq
  have hkEqSpec : (⟨(shcrWire (keyIndGame S)).game.kind kq, hKindLt kq⟩ : Fin 2) = k :=
    Fin.ext rfl
  rw [hkEqSpec] at hkRemPos_spec hAdvBndNext
  rw [hExQ]
  have hSysQ : ShcrSysInv P c_q.data := shcrSysInv_of_advStep hSys hRelQ hPrQ
  obtain ⟨hUnpQ, hALenQ, hAPtrFitQ, hKqLen⟩ :=
    keyIndQuery_unp_and_len hw0 hRelQ hAPtr hALen hUnp hLenLe hPtrFit
  have hQFQ : c_q.data.regs mRegQF = fuel_R := (hPrQ _ hPrQF).trans hQF
  have hR0Q : c_q.data.regs mRegRem0 = rem 0 := (hPrQ _ hPrR0).trans hR0
  have hR1Q : c_q.data.regs mRegRem1 = rem 1 := (hPrQ _ hPrR1).trans hR1
  rcases exec_segQHandler1 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sQH1 hpcQ hSysQ
      hFitsSnap
      (fun i => (hPrQ _ (hPrEmbR i)).trans (hRegsR i))
      (fun j hj => (hMemQ _).trans (hMemR j hj))
      hUnpQ hALenQ hAPtrFitQ (by rw [hQFQ]; exact hQFFit)
      ⟨by rw [hR0Q]; exact hR0Fit, by rw [hR1Q]; exact hR1Fit⟩
      (by omega) with
    ⟨hQFZero, _⟩ | ⟨_, hRemZero, _⟩ |
    ⟨hQFPos, hRemPos, c_R0, c_pre, hLoadR0, hFitsR0, hExPre, hpcPre, htPre, _,
      _, hSysPre, hRelPre, hQFPre, hQSavePre, hSQMemPre, hR0Pre, hR1Pre,
      hMemPre, hRegsPre⟩
  · exfalso; rw [hQFQ] at hQFZero; omega
  · exfalso
    change (if k = 1 then c_q.data.regs mRegRem1 else c_q.data.regs mRegRem0) = 0 at hRemZero
    rcases fin2_eq_zero_or_one k with hk0 | hk1
    · rw [hk0] at hRemZero hkRemPos_spec
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hR0Q] at hRemZero; omega
    · rw [hk1] at hRemZero hkRemPos_spec
      simp only [↓reduceIte, hR1Q] at hRemZero; omega
  · rw [hExPre]
    obtain ⟨f_R', rfl⟩ : ∃ f_R', fuel_R = f_R' + 1 := ⟨fuel_R - 1, by omega⟩
    have hkPos : 0 < rem k := hkRemPos_spec
    have hPhasePre := hLoop1.2 kq k rfl hkPos hKqLen
    have hRunPre := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR0
      (fun _ _ hp => hp.1) hPhasePre
    obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR0
    let tGq := stepFuel P.w R.tPre R.tPreK (keyIndGame S) kq
    obtain ⟨htGqU0, htGqS0⟩ := stepFuel_bounds_2 R.tPre R.tPreK P.w P.n hLen2 kq hKqLen
    have hRemPosQ : 1 ≤ (if k = 1 then c_L.data.regs mRegRem1 else c_L.data.regs mRegRem0) := by
      rw [← hPrQ _ hPrR0, ← hPrQ _ hPrR1]; exact hRemPos
    have hDecStep := remSteps2_dec (useUnif := useUnif) (tUnif := max R.tPre R.tPost)
      (stepMax := stepMax) (remQF := c_L.data.regs mRegQF)
      (r0 := c_L.data.regs mRegRem0) (r1 := c_L.data.regs mRegRem1)
      (tGq := tGq) (k := k) (by rw [← hPrQ _ hPrQF]; exact hQFPos) hRemPosQ
      (fun _ => le_trans htGqU0 (Nat.le_max_left _ _))
      (fun hF => by
        rw [hStepS hF k]
        exact le_trans htGqS0 (Nat.add_le_add_right (Nat.le_max_left _ _) _))
    have hDecQs := remQs2_dec (useUnif := useUnif) (qKind := qPreK)
      (remQF := c_L.data.regs mRegQF) (r0 := c_L.data.regs mRegRem0)
      (r1 := c_L.data.regs mRegRem1) (k := k)
      (by rw [← hPrQ _ hPrQF]; exact hQFPos) hRemPosQ
    have hQFMul : c_L.data.regs mRegQF * (64 * P.n + 720) =
        (64 * P.n + 720) + f_R' * (64 * P.n + 720) := by
      rw [hQF, Nat.succ_mul]; ring
    have h0fR : 0 ≤ f_R' * (64 * P.n + 720) := Nat.zero_le _
    have hTimePre : 32 * c_pre.time + 314 * tGq + 2512 * qPreK k + 640 ≤ 32 * (T_H - 7) := by
      unfold shcrTimePot1 at hPot; linarith
    have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
    have hLHS_eq :
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
            (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
            R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
            (shcrWire (keyIndGame S)).cAOut
            (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
              (.inr (.inr kq)) k_X) (f_R' + 1) snapR) =
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (ramExec (spec := primSpec) P.w R.handlePreP tGq c_R0)) >>=
          fun o =>
            let res : List Bool × RAMSnapshot R.r :=
              match o with
              | some (out, c) => (out, ⟨c.data, c.touched⟩)
              | none => ([], RAMSnapshot.empty R.r)
            simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
              (match res.1 with
               | true :: chBits =>
                   pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
                     RAMTransducerMid.paused (.inr kq) res.2 k_X)
               | false :: respBits =>
                   mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
                     (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                     R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                     (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                     (k_X ((shcrWire (keyIndGame S)).game.decR kq respBits)) f_R' res.2
               | [] =>
                   mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
                     (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                     R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                     (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                     (k_X ((shcrWire (keyIndGame S)).game.decR kq [])) f_R' res.2) := by
      have hUnf :
          mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
            (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
            R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
            (shcrWire (keyIndGame S)).cAOut
            (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
              (.inr (.inr kq)) k_X) (f_R' + 1) snapR =
          simulateQ (embedPrimOnly ℓ Pt)
            (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePreP tGq snapR
              (BitCodec.encode kq)) >>=
            fun p =>
              match p.1 with
              | true :: chBits =>
                  pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
                    RAMTransducerMid.paused (.inr kq) p.2 k_X)
              | false :: respBits =>
                  mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
                    (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                    R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                    (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                    (k_X ((shcrWire (keyIndGame S)).game.decR kq respBits)) f_R' p.2
              | [] =>
                  mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
                    (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                    R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                    (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                    (k_X ((shcrWire (keyIndGame S)).game.decR kq [])) f_R' p.2 := rfl
      rw [hUnf, simulateQ_bind, evalRAMPhase_eq_ramExec_pure hLoadR0]
      simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
      refine bind_congr fun o => ?_
      rcases o with _ | ⟨out, c⟩ <;> rfl
    rw [hLHS_eq]
    let cont_sim := fun r => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa r)
    let K_pre (x₂ : Bytes × Bytes) :
        List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) Bytes :=
      fun p =>
        (match p.1 with
         | true :: chBits =>
             pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
               RAMTransducerMid.paused kq p.2 cont_sim)
         | false :: respBits =>
             MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none
               R.handlePreP (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
               R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
               (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
               (cont_sim ((shcrWire (keyIndGame S)).game.decR kq respBits)) f_R' p.2
         | [] =>
             MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none
               R.handlePreP (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
               R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
               (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
               (cont_sim ((shcrWire (keyIndGame S)).game.decR kq [])) f_R' p.2) >>=
        fun (_, mid) =>
          R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total
    have hCap0Pre : c_pre.data.regs (mCapReg 0) = c_L.data.regs (mCapReg 0) :=
      (hRegsPre _ (Or.inl (by simp [mCapReg, mSys]))).trans (hPrQ _ hPrCap0)
    have hCap1Pre : c_pre.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) :=
      (hRegsPre _ (Or.inl (by simp [mCapReg, mSys]))).trans hMpCapQ
    have hCapEvalPre : ∀ x₂,
        ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePreP tGq snapR
              (BitCodec.encode kq) >>= K_pre x₂))
          (fun q => q.isRight = true) (c_pre.data.regs (mCapReg 0)) := fun x₂ hx₂ => by
      rw [hCap0Pre]
      have hC0 := hCapAll x₂ hx₂
      have hSimKq :
          simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
              (.inr (.inr kq)) k_oa) =
          query (spec := unifSpec + keyIndSpec S) (.inr kq) >>= cont_sim := rfl
      rw [hSimKq] at hC0
      have hLoopKq :
          MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
            R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
            (shcrWire (keyIndGame S)).cAOut
            (query (spec := unifSpec + keyIndSpec S) (.inr kq) >>= cont_sim)
            (f_R' + 1) snapR =
          evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePreP tGq snapR
            (BitCodec.encode kq) >>= fun p =>
            match p.1 with
            | true :: chBits =>
                pure ((shcrWire (keyIndGame S)).cCh.decodeOut chBits,
                  RAMTransducerMid.paused kq p.2 cont_sim)
            | false :: respBits =>
                MainSecurity.runRAMStage1Loop P.w RAMMacros.none R.handlePreP
                  (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                  (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                  (cont_sim ((shcrWire (keyIndGame S)).game.decR kq respBits)) f_R' p.2
            | [] =>
                MainSecurity.runRAMStage1Loop P.w RAMMacros.none R.handlePreP
                  (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game
                  (shcrWire (keyIndGame S)).cCh (shcrWire (keyIndGame S)).cAOut
                  (cont_sim ((shcrWire (keyIndGame S)).game.decR kq [])) f_R' p.2 := rfl
      rw [hLoopKq, bind_assoc] at hC0
      exact hC0
    have hDummy2 : ((shcrWire (keyIndGame S)).cIn₂.encode (([] : Bytes), ([] : Bytes))).length ≤
        keyIndNIO P.n := by
      have hE : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length = 2 := by decide
      change (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ P.n + 2 ^ 18
      rw [hE]; omega
    refine rPhase_exec_coup_honest_prim MP
      (S₀ := support
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (ramExec (spec := primSpec) P.w R.handlePreP tGq c_R0))))
      hw8 hBanks7 hSR_fit (Nat.sub_le T_H 7) hLay.leaves1_le slPre1 sPre1 sSub1
      hRunPre hFitsR0 hRelPre
      (by rw [hpcPre, hpcR0, Nat.add_zero])
      (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTimePre)
      (fun _ hz => hz)
      (isQueryBoundP_rPhaseRemComp_of_evalRAMPhase_bind hLoadR0 (K_pre ([], []))
        (hCapEvalPre ([], []) hDummy2))
      (fun out_R c_R_end c_exit hMemS₀ hpcEx _ _ htREnd hqREnd
        ⟨_, hPostOut⟩ hFitsREnd hRelREnd hOutEq hOB1 hOB2 htEx2 _
        _ hMemEx hPrEx hCap0Ex hCap1Ex => ?_)
    simp only [htR0, hqR0, Nat.sub_zero] at htEx2 hCap0Ex
    have hHonExec := support_embedPrimOnly_restrictHonest_local hP hSpqr _ hMemS₀
    have hHonEval : (out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot R.r)) ∈
        supportHonest PrimAnsHonest
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.handlePreP tGq snapR
            ((shcrWire (keyIndGame S)).game.encQ kq)) := by
      dsimp only [supportHonest] at hHonExec ⊢
      change _ ∈ support (simulateQ (restrictHonest PrimAnsHonest)
        (evalRAMPhase P.w RAMMacros.none R.handlePreP tGq snapR (BitCodec.encode kq)))
      rw [evalRAMPhase_eq_ramExec_pure hLoadR0, simulateQ_bind, mem_support_bind_iff]
      exact ⟨some (out_R, c_R_end), hHonExec, by simp⟩
    have hHonBranch := hHon1.2 kq k rfl hkPos hKqLen _ hHonEval
    have hAnsMem := support_embedPrimOnly_subset_supportAnsAt _ hMemS₀
    have hCapContPaused : ∀ chBits, out_R = true :: chBits → ∀ x₂,
        ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S))
              (.paused kq ⟨c_R_end.data, c_R_end.touched⟩
                (fun r => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa r)))
              x₂ b.q_total))
          (fun q => q.isRight = true) (c_pre.data.regs (mCapReg 0) - c_R_end.queries) := by
      intro chBits hTrue x₂ hx₂
      have hCont := isQueryBoundP_cont_of_evalRAMPhase_mem hLoadR0 hAnsMem (hCapEvalPre x₂ hx₂)
      simp only [K_pre, hTrue, pure_bind] at hCont
      exact hCont
    have hCapContFalse : ∀ respBits, out_R = false :: respBits → ∀ x₂,
        ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO P.n →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
              (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                (k_oa ((shcrWire (keyIndGame S)).game.decR kq respBits)))
              f_R' ⟨c_R_end.data, c_R_end.touched⟩ >>=
              fun (_, mid) =>
                R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total))
          (fun q => q.isRight = true) (c_pre.data.regs (mCapReg 0) - c_R_end.queries) := by
      intro respBits hFalse x₂ hx₂
      have hCont := isQueryBoundP_cont_of_evalRAMPhase_mem hLoadR0 hAnsMem (hCapEvalPre x₂ hx₂)
      simp only [K_pre, hFalse, cont_sim] at hCont
      exact hCont
    clear K_pre cont_sim hCapEvalPre hLHS_eq
    dsimp only
    exact stage1_advLoop_honest_postPre MP hLay hTH_fit
      ih hcMpLe hWRemLe hRem0Le hRem1Le
      hQF hQFQtot hQFFit hR0 hR0Fit hR1 hR1Fit hCap0Le hCap1Le hPot
      ptr len outR outLen kSite kq nextB hkSite hSiteEq hkEqX hkEqOA hCapMP hcMpCap1 hAdvBndNext
      c_q.time htQ hKqLen htPre hSysPre
      (by rw [hQFPre, hQFQ, Nat.add_sub_cancel])
      hQSavePre hSQMemPre
      (by rw [hR0Pre, hR0Q])
      (by rw [hR1Pre, hR1Q])
      ((hRegsPre _ (Or.inl (by simp [mRegAOut, mSys]))).trans hAOut)
      ((hRegsPre _ (Or.inl (by simp [mRegARet, mSys]))).trans hARet)
      (fun j => (hRegsPre _ (Or.inr (by simp [mEmbB]))).trans (hRelQ.regs_eq j))
      (fun a ha => (hMemPre _ (Or.inl ha)).trans (hRelQ.mem_low a ha))
      hCap0Pre hCap1Pre hDecStep hDecQs hPostResp
      hpcEx htREnd hqREnd
      (fun hNil => by rw [hNil] at hPostOut; exact hPostOut)
      (fun chBits hTrue => by rw [hTrue] at hPostOut; exact hPostOut)
      (fun respBits hFalse => by rw [hFalse] at hPostOut; exact hPostOut)
      (fun chBits hTrue => by rw [hTrue] at hHonBranch; exact hHonBranch)
      (fun respBits hFalse => by rw [hFalse] at hHonBranch; exact hHonBranch)
      hFitsREnd hRelREnd hOutEq hOB1 hOB2 htEx2
      hMemEx hPrEx hCap0Ex hCap1Ex hCapContPaused hCapContFalse

private theorem stage1_advLoop_honest {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {b : QueryBudget} {ℓ : ℕ}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {P : MPrimShcrParams} {R : TwoStageRAMTransducer}
    {r_B T_H T_exec c_exec W_exec Sp_B S_R qCD qRes qFin : ℕ}
    {useUnif : Bool} {stepMax qPreK qPostK : Fin 2 → ℕ}
    {p_B : RAMProgram r_B} {dBOut : Bool}
    (hLay : ShcrLayoutOK P R p_B)
    (hNE_MP : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hP_n : P.n ≥ 2)
    (h7TH : 7 ≤ T_H)
    (hTH_fit : T_H * (P.w + 1) < P.bankSz)
    (hSR_lt : S_R < P.bankSz)
    (hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz)
    (hLen2 : R.tPreK.length = 2)
    (hStepS : useUnif = false →
      ∀ k : Fin 2, stepMax k = max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n) :
    ∀ fuel_B, Stage1HonestGoal S b ℓ MP P R T_H T_exec c_exec W_exec Sp_B S_R
      qCD qRes qFin useUnif stepMax qPreK qPostK p_B dBOut fuel_B := by
  have hPrQF := advPr_mRegQF (r_R := R.r) (r_B := r_B)
  have hPrR0 := advPr_mRegRem0 (r_R := R.r) (r_B := r_B)
  have hPrR1 := advPr_mRegRem1 (r_R := R.r) (r_B := r_B)
  have hPrCap0 := advPr_mCap0 (r_R := R.r) (r_B := r_B)
  have hPrEmbR := advPr_mEmbR (r_R := R.r) (r_B := r_B)
  intro fuel_B
  induction fuel_B with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ hHaltsB
      exact False.elim hHaltsB
  | succ fuel_B ih =>
      intro c_mp_rem W_rem fuel_R rem snapR c_B c_L X_rem oa_spec
        hcMpLe hWRemLe hRem0Le hRem1Le
        hHaltsB hCanonB hWordsB hFitsB hSys hRelB hpcL
        ⟨hQF, hQFQtot, hQFFit⟩ ⟨hR0, hR0Fit⟩ ⟨hR1, hR1Fit⟩
        hCap0Le hCap1Le hFitsSnap hRegsR hMemR hLoop1 hHon1 hPot
        hEqX hEqOA hCapMP hcMpCap1 hAdvBnd hCapAll
      obtain ⟨hB60, hB16, _, _, _, _, _⟩ := hLay.bounds
      obtain ⟨_, _, _, _, _, _, _, sHH1, _, _, _, _, sAdv1, _⟩ :=
        mprimShcrProg1_segments P R p_B
      obtain ⟨hTimeAdv, _, hTime80⟩ := pot1_adv_time hPot
      rcases advStep_classify (advModeWire_shifted ℓ Pt) hLay.w_ge hB16
          (by omega) hP_n hLay.p_B_fit hNE_MP sAdv1 hHaltsB hCanonB hWordsB hFitsB hRelB hpcL
          (by simpa using hTimeAdv) with
        ⟨c_B', c_L', hHB', hCB', hWB', hFB', hExB, hExL, hRel', hpc', ⟨htBLt, htBLe⟩, htL,
          _, _, hMOut, hPr, hMpCap⟩ |
        ⟨s, nextB, nextL, hSimB, hSimL, hBr⟩ |
        ⟨mpq, _, _, hCapZero, hSimB, _, _, _, _, _, _, _⟩ |
        ⟨mpq, nextB, nextL, hCapPos, hSimB, hSimL, hBr⟩ |
        ⟨ptr, len, outR, outLen, kSite, kq, nextB, c_q, hkSite, hSiteEq, _, hSimB, hExQ, hpcQ,
          htQ, _, hRelQ, hAPtr, hALen, hAOut, hARet, hUnp, hLenLe, hPtrFit, _, hMemQ,
          hPrQ, hMpCapQ, hPostResp⟩ |
        ⟨bOut, remOut, c_B_end, c_h, hExB, hExH, hpcH, ⟨htH, _, _⟩, hDecB, hRelH, hPtrLt, hUnpH,
          _, hMemH, hPrH, hMpCapH⟩
      · -- 1. `detNext`
        rw [hExL]
        rw [hExB] at hEqX hEqOA
        dsimp only [AdvMPrimMode.mpCls] at hMpCap
        exact ih hcMpLe hWRemLe hRem0Le hRem1Le hHB' hCB' hWB' hFB'
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          ⟨(hPr _ hPrQF).trans hQF, hQFQtot, hQFFit⟩
          ⟨(hPr _ hPrR0).trans hR0, hR0Fit⟩
          ⟨(hPr _ hPrR1).trans hR1, hR1Fit⟩
          (by rw [hPr _ hPrCap0]; exact hCap0Le)
          (by rw [hMpCap]; exact hCap1Le)
          hFitsSnap
          (fun i => (hPr _ (hPrEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _ (by omega)).trans (hMemR j hj))
          hLoop1 hHon1
          (pot1_det hPot htBLe (Nat.le_of_lt htBLt) (le_of_eq htL)
            (hPr _ hPrQF) (hPr _ hPrR0) (hPr _ hPrR1))
          hEqX hEqOA hCapMP (by rw [hMpCap]; exact hcMpCap1) hAdvBnd
          (fun x₂ hx₂ => by rw [hPr _ hPrCap0]; exact hCapAll x₂ hx₂)
      · -- 2. `randStep`
        obtain ⟨k_X, rfl, hkEqX⟩ := eqOnAnsAt_inv_rand hSimB hEqX
        obtain ⟨k_oa, rfl, hkEqOA⟩ := eqOnAnsAt_inv_rand hSimB hEqOA
        have hRHS := shcr_ramExec_honest_rand MP decodeChooseOut hSimL
        have hUnfX :
            mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
              (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut
              (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                (.inl (c_B.data.regs s)) k_X) fuel_R snapR =
            (query (spec := unifSpec + MPrimGA ℓ Pt) (.inl (c_B.data.regs s))) >>= fun v =>
              mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
                (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                (shcrWire (keyIndGame S)).cAOut (k_X v) fuel_R snapR := rfl
        rw [hRHS, hUnfX, simulateQ_bind, simulateQ_oq]
        dsimp only [restrictHonest]
        refine CoupPure.bind (CoupPure.refl _) fun v _ hv => ?_
        subst hv
        obtain ⟨hHB', hCB', hWB', hFB', hRel', hpc', ⟨htBLt, htBLe⟩, htL, _, _,
          hMOut, hPr, hMpCap⟩ := hBr v
        dsimp only [AdvMPrimMode.mpCls] at hMpCap
        rw [isQueryBoundP_qb_iff] at hCapMP
        exact ih hcMpLe hWRemLe hRem0Le hRem1Le hHB' hCB' hWB' hFB'
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          ⟨(hPr _ hPrQF).trans hQF, hQFQtot, hQFFit⟩
          ⟨(hPr _ hPrR0).trans hR0, hR0Fit⟩
          ⟨(hPr _ hPrR1).trans hR1, hR1Fit⟩
          (by rw [hPr _ hPrCap0]; exact hCap0Le)
          (by rw [hMpCap]; exact hCap1Le)
          hFitsSnap
          (fun i => (hPr _ (hPrEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _).trans (hMemR j hj))
          hLoop1 hHon1
          (pot1_det hPot htBLe (Nat.le_of_lt htBLt) (le_of_eq htL)
            (hPr _ hPrQF) (hPr _ hPrR0) (hPr _ hPrR1))
          (hkEqX v) (hkEqOA v)
          (by simpa using hCapMP.2 v)
          (by rw [hMpCap]; exact hcMpCap1)
          (advGameBounded_step_inl hAdvBnd v)
          (fun x₂ hx₂ => by
            rw [hPr _ hPrCap0]
            have hC0 := hCapAll x₂ hx₂
            have hSimInl :
                simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                  (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                    (.inl (c_B.data.regs s)) k_oa) =
                query (spec := unifSpec + keyIndSpec S) (.inl (c_B.data.regs s)) >>=
                  fun v' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa v') := rfl
            rw [hSimInl] at hC0
            have hLoopInl :
                MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
                  (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                  (shcrWire (keyIndGame S)).cAOut
                  (query (spec := unifSpec + keyIndSpec S) (.inl (c_B.data.regs s)) >>=
                    fun v' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa v'))
                  fuel_R snapR =
                query (spec := unifSpec + primSpec) (.inl (c_B.data.regs s)) >>=
                  fun v' => MainSecurity.runRAMStage1Loop P.w RAMMacros.none R.handlePreP
                    (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                    R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                    (shcrWire (keyIndGame S)).cAOut
                    (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa v'))
                    fuel_R snapR := rfl
            rw [hLoopInl, bind_assoc, simulateQ_bind, simulateQ_oq] at hC0
            dsimp only [restrictAnsAt] at hC0
            rw [isQueryBoundP_oq_bind_iff] at hC0
            simpa using hC0.2 v)
      · -- 3. `mprimAbort` (impossible!)
        exfalso
        obtain ⟨k_oa, rfl, _⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqOA
        dsimp only [AdvMPrimMode.mpCls] at hCapZero
        have hcMp0 : c_mp_rem = 0 := by omega
        rw [hcMp0, isQueryBoundP_qb_iff] at hCapMP
        simp at hCapMP
      · -- 4. `mprimStep`
        obtain ⟨k_X, rfl, hkEqX⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqX
        obtain ⟨k_oa, rfl, hkEqOA⟩ := eqOnAnsAt_inv_query dBOut hSimB hEqOA
        dsimp only [advModeWire_shifted, AdvMPrimMode.mpCls, id_eq] at nextL hCapPos hSimL hBr
        let ansOf : { a : (MPrimGA ℓ Pt).Range mpq // MPrimAnsHonest ℓ Pt MP mpq a } →
            { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } :=
          fun s => ⟨s.1, mprimAnsHonest_shortAnsAt mpq s.1 s.2⟩
        have hRHS := shcr_ramExec_honest_mprim MP decodeChooseOut hSimL
        have hUnfX :
            mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
              (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
              R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
              (shcrWire (keyIndGame S)).cAOut
              (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                (.inr (.inl mpq)) k_X) fuel_R snapR =
            (query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq)) >>= fun a =>
              mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
                (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                (shcrWire (keyIndGame S)).cAOut (k_X a) fuel_R snapR := rfl
        rw [hRHS, hUnfX, simulateQ_bind, simulateQ_oq]
        dsimp only [restrictHonest]
        rw [map_eq_bind_pure_comp, bind_assoc]
        simp only [Function.comp_apply, pure_bind]
        refine CoupPure.bind (CoupPure.refl _) fun s _ hs => ?_
        subst hs
        let ans := ansOf s
        obtain ⟨hWStep, hHB', hCB', hWB', hFB', hRel', hpc', ⟨htBLt, htBLe⟩, htL, _, _,
          hMOut, hPr, hMpCap⟩ := hBr ans
        dsimp only [Equiv.refl_apply, ans, ansOf] at hWStep hHB' hCB' hWB' hFB' htBLt htBLe htL
        rw [isQueryBoundP_qb_iff] at hCapMP
        have hMpPos : 0 < c_mp_rem := by simp at hCapMP; exact hCapMP.1
        have hShortSum : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n)) (.inl mpq) s.1 :=
          (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S) _ _ mpq s.1).2 ans.2
        exact ih (by omega) (by omega) hRem0Le hRem1Le hHB' hCB' hWB' hFB'
          (shcrSysInv_of_advStep hSys hRel' hPr) hRel' hpc'
          ⟨(hPr _ hPrQF).trans hQF, hQFQtot, hQFFit⟩
          ⟨(hPr _ hPrR0).trans hR0, hR0Fit⟩
          ⟨(hPr _ hPrR1).trans hR1, hR1Fit⟩
          (by rw [hPr _ hPrCap0]; exact hCap0Le)
          (by rw [hMpCap]; omega)
          hFitsSnap
          (fun i => (hPr _ (hPrEmbR i)).trans (hRegsR i))
          (fun j hj => (hMOut _ ⟨by omega, by omega⟩).trans (hMemR j hj))
          hLoop1 hHon1
          (pot1_mp hPot hMpPos hWStep htBLe (Nat.le_of_lt htBLt) (by simpa using htL)
            (hPr _ hPrQF) (hPr _ hPrR0) (hPr _ hPrR1))
          (hkEqX s.1 hShortSum) (hkEqOA s.1 hShortSum)
          (by simpa using hCapMP.2 s.1)
          (by rw [hMpCap]; omega)
          (advGameBounded_step_mprimAnsHonest hAdvBnd s.2)
          (fun x₂ hx₂ => by
            rw [hPr _ hPrCap0]
            have hC0 := hCapAll x₂ hx₂
            let K_loop := fun a =>
              MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
                (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                (shcrWire (keyIndGame S)).cAOut
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa a)) fuel_R snapR >>=
                fun (_, mid) =>
                  R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total
            rcases mpq with pq | spq
            · have hSimP :
                  simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                      (.inr (.inl (.inl pq))) k_oa) =
                  (liftM (primImpl MP.P pq) : OracleComp (unifSpec + keyIndSpec S) _) >>=
                    fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa a) := rfl
              rw [hSimP, runRAMStage1Loop_liftM_bind_local2, bind_assoc] at hC0
              exact isQueryBoundP_restrictAnsAt_liftM_bind (K := K_loop) s.2.1 hC0
            · have hSimS :
                  simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (OracleComp.queryBind (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
                      (.inr (.inl (.inr spq))) k_oa) =
                  (liftM (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh
                    MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam spq) :
                    OracleComp (unifSpec + keyIndSpec S) _) >>=
                    fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (k_oa a) := rfl
              rw [hSimS, runRAMStage1Loop_liftM_bind_local2, bind_assoc] at hC0
              exact isQueryBoundP_restrictAnsAt_liftM_bind (K := K_loop) s.2.1 hC0)
      · -- 5. `keyIndQuery`
        exact stage1_advLoop_honest_keyInd MP hP hSpqr hLay hTH_fit hSR_lt hSR_fit hLen2 hStepS
          ih hcMpLe hWRemLe hRem0Le hRem1Le hSys
          hQF hQFQtot hQFFit hR0 hR0Fit hR1 hR1Fit hCap0Le hCap1Le
          hFitsSnap hRegsR hMemR hLoop1 hHon1 hPot hEqX hEqOA hCapMP hcMpCap1 hAdvBnd hCapAll
          ptr len outR outLen kSite kq nextB c_q hkSite hSiteEq hSimB hExQ hpcQ htQ
          hRelQ hAPtr hALen hAOut hARet hUnp hLenLe hPtrFit hMemQ hPrQ hMpCapQ hPostResp
      · -- 6. `haltStep`
        rw [hExB] at hEqX hEqOA
        have hDecOutB : decodeExecOut dBOut (some (bOut :: remOut, c_B_end)) = bOut := by
          cases bOut <;> rfl
        simp only [map_pure, hDecOutB] at hEqX hEqOA
        have rflX := eqOnAnsAt_pure_left hEqX
        have rflOA := eqOnAnsAt_pure_left hEqOA
        subst rflX; subst rflOA
        rw [hExH]
        have hSysH : ShcrSysInv P c_h.data := shcrSysInv_of_advStep hSys hRelH hPrH
        obtain ⟨c_R0, c_cd, hLoadCD, hFitsCD, hExCD, hpcCD, htCD, _, _,
          _, hRelCD, hPausedCD, hRegsCD⟩ :=
          exec_segHHandler1 (spec := MPrimGA ℓ Pt) (maxTime := T_H) hLay sHH1 hpcH hSysH hFitsSnap
            (fun i => (hPrH _ (hPrEmbR i)).trans (hRegsR i))
            (fun j hj => (hMemH _).trans (hMemR j hj))
            hPtrLt hUnpH (by omega)
        rw [hExCD]
        have hCDCert : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.chDoneP R.tCD qCD S_R
            pqPrimAnsBudget
            (fun chBits snap' =>
              (∀ a ∈ snap'.touched, a < S_R) ∧
              (∃ ch tail, (shcrWire (keyIndGame S)).cCh.decode chBits = some (ch, tail) ∧ True) ∧
              RAMStage2DoneHaltsByKind (shcrWire (keyIndGame S)) R P.w RAMMacros.none qFin
                (keyIndNIO P.n) S_R pqPrimAnsBudget bOut snap')
            snapR ((shcrWire (keyIndGame S)).cAOut.encode bOut) := by
          cases fuel_R with
          | zero => exact hLoop1 bOut (by cases bOut <;> (change 1 ≤ P.n; omega))
          | succ _ => exact hLoop1.1 bOut (by cases bOut <;> (change 1 ≤ P.n; omega))
        have hTimeCD : 32 * c_cd.time + 314 * R.tCD + 2512 * qCD + 640 ≤ 32 * (T_H - 7) := by
          unfold shcrTimePot1 at hPot
          have := Nat.zero_le (c_L.data.regs mRegQF * (64 * P.n + 720))
          linarith
        have hCap0CD : c_cd.data.regs (mCapReg 0) = c_L.data.regs (mCapReg 0) :=
          (hRegsCD _ (by simp [mCapReg, mSys])).trans (hPrH _ hPrCap0)
        have hCap1CD : c_cd.data.regs (mCapReg 1) = c_L.data.regs (mCapReg 1) :=
          (hRegsCD _ (by simp [mCapReg, mSys])).trans hMpCapH
        dsimp only [mprimCoinStage1Loop]
        simp only [OracleComp.construct_pure]
        exact stage1_cd_honest MP hLay h7TH hSR_lt hSR_fit hLoadCD hFitsCD hRelCD hpcCD
          hPausedCD (by rw [hCap0CD]; exact hCap0Le) (by rw [hCap1CD]; exact hCap1Le)
          hTimeCD hCDCert
          (fun x₂ hx₂ => by
            rw [hCap0CD]
            simpa [MainSecurity.runRAMStage1Loop, simMPrimAdv] using hCapAll x₂ hx₂)

/-- **Unconditional discharge of `ShcrMPrimExecSound` (`shcrMPrimExecSound`)** (`COMP-KITR-shcr`)! -/
theorem shcrMPrimExecSound {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ShcrMPrimExecSound (Pt := Pt) S ℓ where
  shcr_exec := by
    intro _ hPt512 _ MP hP hSpqr b w n T_ki T_exec _D_B cAdvK c_exec W_exec nIO
      hw hnMin hnMax hW hSlack hcLe B g_B r_B p_B dBOut Sp_B hpBLt
      _hQ_ki hQ_mp hHaltB hCanonB hWordsB hEqB hSimB hFitB D_ki R hDki hRed
    dsimp only
    refine ⟨stage12_halts hPt512 MP hP hSpqr b w n T_ki T_exec cAdvK c_exec W_exec
      hw hnMin hnMax hW hSlack g_B p_B dBOut Sp_B hpBLt hQ_mp hHaltB hCanonB hWordsB hEqB
      R hDki hRed, ?_⟩
    set T_H := pqxdhTimeH S b b.q_ro T_ki nIO
    set P := mkShcrParams S b w n (primQueryBudget S b) cAdvK
    set X_B := evalOracleRAM (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_B dBOut T_exec ()
    obtain ⟨kPt, hkPtLe, hkPtEq⟩ := hPt512
    have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkPtEq p).le.trans hkPtLe
    have hNE_MP := mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr
    obtain ⟨_, hQFEq, hC0Eq, hC1Eq, hcExecCap1⟩ :=
      mkShcrParams_exact hw hW (by omega) hcLe
    obtain ⟨_, _, hAddrW1⟩ := widthOK_bounds hw hW
    obtain ⟨T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
      hTu, hTs, _, _, hTimeU, hKindB, hChainH⟩ := hRed.res.budgetAndChain
    let S_R := min T_unif T_split + nIO + 2
    have hSR1_le_addr : S_R + 1 ≤ pqxdhAddrBudget S b T_ki nIO :=
      Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.minT_add_nIO_le_pqxdhAddrBudget S b (Nat.le_add_right _ _) hTu hTs
    have hSR_fit : (S_R + 1) * (P.w + 1) < P.bankSz :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (w + 1) hSR1_le_addr) hAddrW1
    have hSR_lt : S_R < P.bankSz := by
      have : S_R < (S_R + 1) * (P.w + 1) :=
        calc S_R < S_R + 1 := Nat.lt_succ_self _
          _ ≤ (S_R + 1) * (P.w + 1) := Nat.le_mul_of_pos_right _ (by have := hw.1; omega)
      exact lt_trans this hSR_fit
    have hTH_fit : T_H * (P.w + 1) < P.bankSz :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (w + 1) (Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhTimeH_le_addrBudget S b (Nat.le_add_right _ _) T_ki nIO))
        hAddrW1
    have hDesc := hRed.res.desc
    have hDescUnf : R.descBits = ramProgramBits R.initP + ramProgramBits R.handlePreP +
        ramProgramBits R.chDoneP + ramProgramBits R.resumeP + ramProgramBits R.handlePostP +
        ramProgramBits R.finishP := rfl
    have hRLen_le : ∀ p_R : RAMProgram R.r, p_R.length ≤ ramProgramBits p_R := fun p_R => by
      have := prog_length_le_bits p_R; unfold ramProgramBits; omega
    have hLay : ShcrLayoutOK P R p_B :=
      { w_ge := hw.1
        w_le := hw.2
        n_min := hnMin
        n_max := hnMax
        p_B_fit := hpBLt
        leaves1_le := by
          dsimp [rLeaves1, rPhaseDispLeaves]
          simp only [List.length_append, List.length_map]
          have := rQuerySitesAux_length_le 0 R.initP
          have := rQuerySitesAux_length_le 0 R.handlePreP
          have := rQuerySitesAux_length_le 0 R.chDoneP
          have := hRLen_le R.initP; have := hRLen_le R.handlePreP; have := hRLen_le R.chDoneP
          omega
        leaves2_le := by
          dsimp [rLeaves2, rPhaseDispLeaves]
          simp only [List.length_append, List.length_map]
          have := rQuerySitesAux_length_le 0 R.resumeP
          have := rQuerySitesAux_length_le 0 R.handlePostP
          have := rQuerySitesAux_length_le 0 R.finishP
          have := hRLen_le R.resumeP; have := hRLen_le R.handlePostP; have := hRLen_le R.finishP
          omega }
    have hAdvBndB := keyIndBoundedAdv_advGameBounded B hFitB
    have hAdvBndG : AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by
      rw [← hSimB]; exact hAdvBndB
    refine ⟨ShcrRelMach S b ℓ MP P R p_B dBOut T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK,
      ?_, ?_⟩
    · -- `hStage1Mach`
      intro ps hHonPS hx₁
      obtain ⟨hB60, hB16, _, _, _, hN16, _⟩ := hLay.bounds
      have hw8 : 8 ≤ P.w := by have := hLay.w_ge; omega
      obtain ⟨c_B0, hLoadB0, hRunB0⟩ := hHaltB
      have hCanonB0 := hCanonB c_B0 hLoadB0
      have hWordsB0 := hWordsB c_B0 hLoadB0
      have hFitsB0 := ramDataFits_ramLoad (ramDataFits_empty w r_B) hLoadB0
      obtain ⟨hpcB0, htB0, _⟩ := ramLoad_zero_fields hLoadB0
      have hcB0_mem : ∀ a, c_B0.data.mem a = 0 := by
        intro a
        unfold ramLoad at hLoadB0; dsimp only [RAMSnapshot.empty, RAMData.zero] at hLoadB0
        split_ifs at hLoadB0; cases hLoadB0
        have hUnit : BitCodec.encode (() : Unit) = [] := rfl
        dsimp only; rw [hUnit, packBits_nil]
        by_cases ha0 : a = 0
        · subst ha0; simp [writeWords_cons, writeWords_nil]
        · exact writeWords_out _ 0 [0] a (Or.inr (by simp; omega))
      have hcB0_regs : ∀ j : Fin r_B, c_B0.data.regs j = 0 := by
        intro j
        unfold ramLoad at hLoadB0; dsimp only [RAMSnapshot.empty, RAMData.zero] at hLoadB0
        split_ifs at hLoadB0; cases hLoadB0; rfl
      have hXB_eq : X_B = decodeExecOut dBOut <$>
          ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B0 :=
        evalOracleRAM_eq_map_ramExec hLoadB0
      have hEqX0 : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
          (decodeExecOut dBOut <$>
            ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B0) X_B := by
        rw [hXB_eq]; unfold eqOnAnsAt; rfl
      have hEqOA0 : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => P.n))
          (decodeExecOut dBOut <$>
            ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_B T_exec c_B0) g_B := by
        rw [← hXB_eq]; exact hEqB
      obtain ⟨c_L0, hLoadL0, _, _, _, _⟩ :=
        ramLoad_some_of_le_wireMin hLay (RAMSnapshot.empty (mprimRegs R.r r_B)) hx₁
      have hFitsL0 := ramDataFits_ramLoad (ramDataFits_empty w (mprimRegs R.r r_B)) hLoadL0
      rw [mprimShcrChooseW_eq_map_ramExec P R p_B T_H ps hLoadL0, simulateQ_map]
      have hSuppFits : ∀ y ∈ support
          (decodeChooseOut <$>
            simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
              (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L0)),
          RAMDataFits P.w y.2.data := by
        intro y hy
        rw [support_map, Set.mem_image] at hy
        obtain ⟨o, ho, rfl⟩ := hy
        rcases o with _ | ⟨out, c_end⟩
        · exact ramDataFits_empty P.w _
        · exact ramDataFits_ramRunWithin hFitsL0
            (support_simulateQ_subset (restrictHonest (MPrimAnsHonest ℓ Pt MP)) _ ho)
      suffices hCore : CoupPure
          (fun x y => x.1 = y.1 ∧
            ShcrRelMachCore S b ℓ MP P R p_B dBOut T_exec c_exec W_exec Sp_B S_R qRes qFin qPostK
              x.2 y.2)
          (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (mprimStage1 ℓ Pt R w (shcrWire (keyIndGame S)) X_B ps b.q_total))
          (decodeChooseOut <$>
            simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
              (ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_L0)) by
        exact CoupPure.mono (coupPure_and_right_support hCore hSuppFits)
          (fun _ _ ⟨hF, h1, h2⟩ => ⟨h1, hF, h2⟩)
      obtain ⟨sBoot1, sPreI1, sInit1, sPostInit1, _, _, _, _, _, _, sSub1, _, _, _⟩ :=
        mprimShcrProg1_segments P R p_B
      obtain ⟨slInit1, _, _⟩ := rLeaves1_slices (r_B := r_B) R
      have hBud0 := shcr_entry_budget S b b.q_ro T_ki T_exec c_exec W_exec P.w P.n
        R T_unif T_split qInit qCD qRes qFin qPreK qPostK hnMin hnMax
        hSlack hTu hTs hTimeU hKindB
        (tBoot := 11000) (cMp0 := c_exec) (qf0 := P.qf) (r00 := P.c0) (r10 := P.c1)
        (by decide) le_rfl (le_of_eq hQFEq) (le_of_eq hC0Eq) (le_of_eq hC1Eq)
      have h7TH : 7 ≤ T_H := hBud0.1
      have hBud1 := hBud0.2.1
      set useUnif := decide (stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro)
      set stepMax : Fin 2 → ℕ :=
        if useUnif then fun _ => max R.tPre R.tPost
        else fun k => max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n
      change 32 * 11000 + 314 * R.tInit + 2512 * qInit + 32 +
        32 * (T_exec + 36 * c_exec + 12 * W_exec) +
        32 * (P.qf * (64 * P.n + 720)) +
        314 * (remSteps2 useUnif (max R.tPre R.tPost) stepMax P.qf P.c0 P.c1 + R.tCD) +
        2512 * (remQs2 useUnif qPreK P.qf P.c0 P.c1 + qCD) +
        32 * (22 * P.n + 8000) + 640 ≤ 32 * (T_H - 7) at hBud1
      have h0qf1 : 0 ≤ P.qf * (64 * P.n + 720) := Nat.zero_le _
      have h11000_TH : 11000 ≤ T_H := by
        have h32 : 32 * 11000 ≤ 32 * (T_H - 7) := by linarith
        exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
      obtain ⟨c_R0, c_init, hLoadR0, hFitsR0, hExBoot, hpcInit, htInit, _, _,
        hSysInit, hRelInit, hCap0Init, hCap1Init, hQFInit, hR0Init, hR1Init, _,
        hEmbBInit, hMemLowInit⟩ :=
        exec_segBoot1_preInit1 (spec := MPrimGA ℓ Pt) hLay hx₁ hLoadL0 sBoot1 sPreI1 h11000_TH
      rw [hExBoot]
      have hps_nIO : ((shcrWire (keyIndGame S)).cIn₁.encode ps).length ≤ nIO := by
        change (BitCodec.encode ps).length ≤ n + 2 ^ 18
        have : ramWireMin = 65536 := rfl; omega
      have hPhaseInit := hChainH ps hps_nIO
      have hRunInit := rPhaseHaltsAt_to_ramRunHaltsAt_prim hSR_lt hLoadR0
        (fun _ _ hp => hp.1) hPhaseInit
      obtain ⟨hpcR0, htR0, hqR0⟩ := ramLoad_zero_fields hLoadR0
      have hBanks7 : 7 * P.bankSz < 2 ^ P.w := by omega
      have hTimeInit : 32 * c_init.time + 314 * R.tInit + 2512 * qInit + 640 ≤ 32 * (T_H - 7) := by
        linarith
      have hLHS_init :
          simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (mprimStage1 ℓ Pt R w (shcrWire (keyIndGame S)) X_B ps b.q_total) =
          simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (simulateQ (embedPrimOnly ℓ Pt)
              (ramExec (spec := primSpec) P.w R.initP R.tInit c_R0)) >>=
            fun o =>
              let snap₀ : RAMSnapshot R.r :=
                match o with
                | some (_, c) => ⟨c.data, c.touched⟩
                | none => RAMSnapshot.empty R.r
              simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                (mprimCoinStage1Loop ℓ Pt P.w R.handlePreP
                  (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
                  R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
                  (shcrWire (keyIndGame S)).cAOut X_B b.q_total snap₀) := by
        unfold mprimStage1
        change simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt)
            (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.initP R.tInit
              (RAMSnapshot.empty R.r) (BitCodec.encode ps)) >>= _) = _
        rw [simulateQ_bind, evalRAMPhase_eq_ramExec_pure hLoadR0]
        simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
        refine bind_congr fun o => ?_
        rcases o with _ | ⟨out, c⟩ <;> rfl
      rw [hLHS_init]
      let K_init (x₂ : Bytes × Bytes) :
          List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) Bytes :=
        fun p₀ =>
          MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
            (stepFuel P.w R.tPre R.tPreK (shcrWire (keyIndGame S)).game)
            R.chDoneP R.tCD (shcrWire (keyIndGame S)).game (shcrWire (keyIndGame S)).cCh
            (shcrWire (keyIndGame S)).cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) b.q_total p₀.2 >>=
            fun (_, mid) =>
              R.eval2Kernel P.w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total
      have hCapEvalInit : ∀ x₂,
          ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO →
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
              (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.initP R.tInit
                (RAMSnapshot.empty R.r) (BitCodec.encode ps) >>= K_init x₂))
            (fun q => q.isRight = true) (c_init.data.regs (mCapReg 0)) := fun x₂ hx₂ => by
        rw [hCap0Init]
        have h0 := eval12_isQueryBoundP_cap0 (cAdvK := cAdvK) R hw hnMin hW hRed hAdvBndG
          (by rw [← hSimB]; exact B.2) hps_nIO hx₂
        unfold TwoStageRAMTransducer.eval1Kernel at h0
        rw [bind_assoc] at h0
        exact h0
      have hDummy2 : ((shcrWire (keyIndGame S)).cIn₂.encode (([] : Bytes), ([] : Bytes))).length ≤
          nIO := by
        have hE : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length = 2 := by decide
        change (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ n + 2 ^ 18
        rw [hE]; omega
      refine rPhase_exec_coup_honest_prim MP
        (S₀ := support
          (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (simulateQ (embedPrimOnly ℓ Pt)
              (ramExec (spec := primSpec) P.w R.initP R.tInit c_R0))))
        hw8 hBanks7 hSR_fit (Nat.sub_le T_H 7) hLay.leaves1_le slInit1 sInit1 sSub1
        hRunInit hFitsR0 hRelInit
        (by rw [hpcInit, hpcR0, Nat.add_zero])
        (by rw [htR0, hqR0, Nat.sub_zero, Nat.sub_zero]; exact hTimeInit)
        (fun _ hz => hz)
        (isQueryBoundP_rPhaseRemComp_of_evalRAMPhase_bind hLoadR0 (K_init ([], []))
          (hCapEvalInit ([], []) hDummy2))
        (fun out_R c_R_end c_ex0 hMemS₀ hpcEx0 _ _ _ _
          ⟨_, _, hLoop0⟩ hFitsREnd0 hRelREnd0 _ _ _ htEx20 _
          _ hMemEx0 hPrEx0 hCap0Ex0 hCap1Ex0 => ?_)
      simp only [htR0, hqR0, Nat.sub_zero] at htEx20 hCap0Ex0
      have hHonExec0 := support_embedPrimOnly_restrictHonest_local hP hSpqr _ hMemS₀
      have hHonEval0 : (out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot R.r)) ∈
          supportHonest PrimAnsHonest
            (evalRAMPhase (spec := primSpec) P.w RAMMacros.none R.initP R.tInit
              (RAMSnapshot.empty R.r) ((shcrWire (keyIndGame S)).cIn₁.encode ps)) := by
        dsimp only [supportHonest] at hHonExec0 ⊢
        change _ ∈ support (simulateQ (restrictHonest PrimAnsHonest)
          (evalRAMPhase P.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r)
            (BitCodec.encode ps)))
        rw [evalRAMPhase_eq_ramExec_pure hLoadR0, simulateQ_bind, mem_support_bind_iff]
        exact ⟨some (out_R, c_R_end), hHonExec0, by simp⟩
      have hHonLoop0 := hRed.res.honestResp ps hHonPS _ hHonEval0
      have hAnsMem0 := support_embedPrimOnly_subset_supportAnsAt _ hMemS₀
      let c_adv0 : RAMCfg (mprimRegs R.r r_B) :=
        ⟨advBase1PC (r_B := r_B) R, c_ex0.data, c_ex0.time + 1, c_ex0.queries, c_ex0.touched⟩
      have hpJmp : (mprimShcrProg1 P R p_B)[c_ex0.pc]? = some (.jump (advBase1PC (r_B := r_B) R)) := by
        rw [hpcEx0]; exact sPostInit1 0 (by simp)
      have htJmp : c_ex0.time + 1 ≤ T_H := by
        have h32 : 32 * (c_ex0.time + 1) ≤ 32 * (T_H - 7) := by linarith
        exact le_trans (Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)) (Nat.sub_le T_H 7)
      have hsJmp : ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_ex0 =
          ramExec (spec := MPrimGA ℓ Pt) P.w (mprimShcrProg1 P R p_B) T_H c_adv0 :=
        exec_jump c_ex0 hpJmp htJmp
      rw [hsJmp]
      have hSysEx0 : ShcrSysInv P c_ex0.data := shcrSysInv_of_rExit hSysInit hRelREnd0 hPrEx0
      have hSysAdv0 : ShcrSysInv P c_adv0.data := hSysEx0
      have hRelAdv0 : AdvPhaseInv .shifted P.w P.bankSz c_B0 c_adv0 :=
        hSysAdv0.toAdvPhaseInv
          (fun j => ((hPrEx0 _ (Or.inr (Or.inr (Or.inr (by simp [mEmbB]))))).trans
            (hEmbBInit j)).trans (hcB0_regs j).symm)
          (fun a ha => ((hMemEx0 _ (Or.inl ha)).trans (hMemLowInit a ha)).trans (hcB0_mem a).symm)
      have hQFAdv0 : c_adv0.data.regs mRegQF = b.q_total :=
        ((hPrEx0 _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegQF, mSys], by simp [mRegQF, mSys]⟩)))).trans
          hQFInit).trans hQFEq
      have hR0Adv0 : c_adv0.data.regs mRegRem0 = keyIndKindCounts b 0 :=
        ((hPrEx0 _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem0, mSys], by simp [mRegRem0, mSys]⟩)))).trans
          hR0Init).trans hC0Eq
      have hR1Adv0 : c_adv0.data.regs mRegRem1 = keyIndKindCounts b 1 :=
        ((hPrEx0 _ (Or.inr (Or.inr (Or.inl ⟨by simp [mRegRem1, mSys], by simp [mRegRem1, mSys]⟩)))).trans
          hR1Init).trans hC1Eq
      have hPot0 : shcrTimePot1 useUnif R stepMax qPreK qCD T_exec c_exec W_exec P.n c_B0 c_adv0 ≤
          32 * (T_H - 7) := by
        unfold shcrTimePot1
        rw [hQFAdv0, hR0Adv0, hR1Adv0, htB0, Nat.sub_zero]
        rw [hQFEq, hC0Eq, hC1Eq] at hBud1
        dsimp only [c_adv0]
        have := Nat.zero_le (b.q_total * (64 * P.n + 720))
        linarith
      exact stage1_advLoop_honest MP hP hSpqr hLay hNE_MP (by omega) h7TH hTH_fit hSR_lt hSR_fit
        hKindB.1 (fun hF k => by dsimp [stepMax]; rw [hF]; rfl)
        T_exec le_rfl le_rfl le_rfl le_rfl
        hRunB0 hCanonB0 hWordsB0 hFitsB0
        hSysAdv0 hRelAdv0 (by rw [hpcB0, Nat.add_zero])
        ⟨hQFAdv0, le_rfl, by
          have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
          rw [← hQFEq]; dsimp only [P, MPrimShcrParams.qf, mkShcrParams]; omega⟩
        ⟨hR0Adv0, by
          have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
          rw [← hC0Eq]; dsimp only [P, MPrimShcrParams.c0, mkShcrParams]; omega⟩
        ⟨hR1Adv0, by
          have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
          rw [← hC1Eq]; dsimp only [P, MPrimShcrParams.c1, mkShcrParams]; omega⟩
        (by dsimp only [c_adv0]; rw [hCap0Ex0, hCap0Init]; omega)
        (by dsimp only [c_adv0]; rw [hCap1Ex0, hCap1Init])
        hFitsREnd0
        (fun i => hRelREnd0.regs_eq i)
        (fun j hj => hRelREnd0.mem_eq j hj)
        hLoop0 hHonLoop0 hPot0
        hEqX0 hEqOA0 hQ_mp
        (by dsimp only [c_adv0]; rw [hCap1Ex0, hCap1Init]; exact hcExecCap1)
        hAdvBndG
        (fun x₂ hx₂ => by
          dsimp only [c_adv0]
          rw [hCap0Ex0]
          exact isQueryBoundP_cont_of_evalRAMPhase_mem hLoadR0 hAnsMem0 (hCapEvalInit x₂ hx₂))
    · -- `hStage2Mach`
      intro _ps pk' mid st sc _hHonPS _hx₁ hHonSC hx₂ hRelM
      exact stage2_honest_eq MP hP hSpqr hQFEq hLay hNE_MP hSlack hTu hTs hTimeU hKindB
        hSR_lt hSR_fit hHonSC hx₂ hRelM

/-- **Unconditional 2-stage `KemShCr` `MPrim` native transducer link (`COMP-KITR-shcr`, #65)** for
any `D_ki ≤ 2 ^ 38`. -/
theorem keyInd_mprim_shcr_link {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {D_ki : ℕ} (hDki : D_ki ≤ 2 ^ 38)
    (S : Setup) (ℓ : ℕ) :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    SetupFits32 S →
    ∀ (MP : ModelPrimBundle ℓ Pt), CryptoWellFormedPrimitivesδ MP.P → SpqrOutBounded MP.P →
    ∀ (b : QueryBudget) (w n T_ki T_exec D_B cAdvK c_exec W_exec : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki nIO) nIO → Fits w D_B →
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki → c_exec ≤ cAdvK →
      ∀ (B : BoundedAdv (KeyIndAdversary S) b),
        KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b.q_total c_exec W_exec B.1.run →
        ∀ R_shcr : TwoStageRAMTransducer,
          RAMRed2ForAbstract D_ki S b w n nIO b.q_ro (keyIndKindCounts b)
            ShcrIn₁Honest ShcrIn₂Honest
            (primQueryBudget S b) (shcrWire (keyIndGame S)) R_shcr
            (fun _ => True) (KeyIndAdvOK S b) →
          let shcr := shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total (primQueryBudget S b)
          shcr.Bounded →
          ∃ shcrNat : KemShCrAdv,
            (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b + cAdvK) ∧
            KemShCrMPrimRAMWithin ℓ Pt MP.sP w (2 * pqxdhTimeH S b b.q_ro T_ki nIO)
              (pqxdhDescH D_ki D_B) cAdvK shcrNat ∧
            KemShCr MP.P shcr ≤ KemShCr MP.P shcrNat :=
  shcr_link_of_exec hDki (shcrMPrimExecSound S ℓ)

/-- **Unconditional `KeyIndMPrimTransducerLinksSlack` producer** for any `D_ki ≤ 2 ^ 38`,
combining 1-stage `sig_link` (#63), 1-stage `gdh_link` (#64), and 2-stage `shcr_link` (#65). -/
theorem keyIndMPrimTransducerLinksSlack_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {D_ki : ℕ} (hDki : D_ki ≤ 2 ^ 38)
    (S : Setup) (ℓ : ℕ) :
    KeyIndMPrimTransducerLinksSlack (Pt := Pt) D_ki S ℓ :=
  keyIndMPrimTransducerLinksSlack_of_oneStage hDki S ℓ
    (keyInd_mprim_sig_link (hDki.trans (Nat.pow_le_pow_right (by decide) (by decide))) S ℓ)
    (keyInd_mprim_gdh_link (hDki.trans (Nat.pow_le_pow_right (by decide) (by decide))) S ℓ)
    (shcrMPrimExecSound S ℓ)

/-- **Unconditional `KeyIndMPrimTransducerLinksSlack` producer** at `keyIndAdviceBudget = 2 ^ 35`. -/
theorem keyIndMPrimTransducerLinksSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    KeyIndMPrimTransducerLinksSlack (Pt := Pt) keyIndAdviceBudget S ℓ :=
  keyIndMPrimTransducerLinksSlack_le
    (by unfold keyIndAdviceBudget; exact Nat.pow_le_pow_right (by decide) (by decide)) S ℓ

end Computational.Proofs.WordRAM.Form1.Composition.ShcrMPrimExec
