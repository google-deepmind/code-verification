/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import
import Computational.Specifications.Pqxdh.Security.NativeCodecs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics

/-!
# Full Two-Stage Execution & Coupling Proof for `(linkProg1, linkProg2)` (`TransducerLink2Exec`)

Untrusted leaf module (`0` `ReductionDsl` imports, `std3` axioms only) discharging the 18-segment
step-simulation and observational coupling of `(linkProg1, linkProg2)` for all certified 2-stage
PQXDH transducers (`RAMRed2ForAbstract`):

1. **Address layout & unified split/uniform step-budget arithmetic (`§§1–2`):**
   * `PrimLink2Layout` & `mkPrimLink2Layout`: packages all bank-0 / bank-1 / scratch address bounds,
     `Fits w` side conditions, and the unified step-budget lemma `pqxdhTimeH_budget` covering both
     uniform (`stepCostBudgetRAM`) and per-kind (`stepCostBudgetSplitRAM`) transducer regimes,
     including `wordShiftRight1Code`'s `17 * (nw / 2) + 19` pause shift against `relocProg`'s `-2 * nw`
     halt savings.
   * `clampGameAns`, `advCompOfCfg`, `emitDummy`, and `withQueryCount`: couples `(linkProg1, linkProg2)`
     against `clampGameAns n ans₀ (evalOracleRAM ... p_A)` along **all** `pqPrimAnsBudget` branches
     (ruling out `abortPC` globally via `Res2ForAbstract.queryCaps`), simultaneously yielding both
     worst-case `RAMPhaseHaltsStepAt` and honest `primBaseImpl P` game equivalence.
2. **Deterministic glue segment `_exec` lemmas (`§3`):**
   * Exact `ramExec` step specifications for all 14 Stage-1 and Stage-2 non-relocated segments of
     `linkProg1` and `linkProg2`, parameterized over an arbitrary `OracleSpec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.TransducerLink2Exec

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep RAMTransducerMid RAMWidthOK RAMWordWindow ShortAns ShortAnsAt
  TwoStageRAMTransducer TwoStageWireSpec WireCodec bitsToNat capDec capImpl capQ decodeOrDefault
  eqOnAnsAt evalOracleRAM evalRAMPhase linkOverhead natFieldBits natToBits nativeWire packBits
  ramComposeD ramInstrBits ramInstrPreCost ramKindIO ramLinkFactor ramLoad ramProgramBits
  ramQueryIOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin ramTime ramTime0
  ramTimeK ramWireMax restrictAnsAt runnerIOK specAnsAt stepFuel supportAnsAt unifBridge
  unpackWords wordBits wordsFor writeWords)
open _root_.SignalPqxdh (AeadIndCpa AeadIndCpaAdv AuthResponse Bytes CryptoWellFormedPrimitivesδ
  KemShCr KemShCrAdv KeyIndResponse PrimBaseSpec PrimQuery Primitives QueryBudget Setup
  aeadIndCpaExp authSpec isPrimQuery₀ kemShCrExp keyIndSpec primBaseImpl primImpl primQueryBudget
  primSpec sampleCoins32 sampleKemKeyGen sampleMessageKeys80)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind keyIndKindCounts keyIndQueryKind
  stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame cpaAdvOf cpaWire keyIndGame pqxdhRAMTime
  pqxdhRAMTimeSplit shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded authWireMin pqxdhAddrBudget pqxdhTimeH
  primAnsBudget ramWireMin)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len encode_bytes_len
  encode_option_some_len encode_prod_len primImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_authQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded CpaIn₂Honest
  PrimAnsHonest RAMPhaseHaltsAt RAMRed2ForAbstract RAMStage1ChainHaltsByKind
  RAMStage1ChainHonestResp RAMStage1LoopHaltsByKind RAMStage1LoopHonestResp
  RAMStage2DoneHaltsByKind RAMStage2PausedHaltsByKind RAMStage2PausedHonestResp
  RAMStage2PostLoopHaltsByKind RAMStage2PostLoopHonestResp Res2ForAbstract ShcrIn₁Honest
  ShcrIn₂Honest UnitInHonest authNIO cpaChOK isGameKind isQueryBoundP_min isQueryBoundP_mono_pred
  pqPrimAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_branch_true ramExec_straight_jump ramLoad_eq_fields straightData
  straightData_mem_of_no_store straightData_regs_of_not_mem straightTouched)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  ramExec ramExec_det_halt ramExec_det_next ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec
  ramRunWithin_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode IsRelocPreservedReg ModeSpec
  PhaseRel RAMDataFits StreamAppendRegs capReg capReg_ne_fA capReg_ne_fR capReg_ne_other_sys
  capReg_ne_sys clampBootHeader clampBootHeader_exec clsPredOne concatPackToACode
  concatPackToACode_exec constBootHeader constBootHeader_exec exec_bin exec_branch_eq_false
  exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const exec_copy exec_jump
  exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA fits_min_two_pow_sub_one
  isRelocPreservedReg_fA isRelocPreservedReg_sys linkRegs modeNumClasses modeSpec_one
  packBits_length packBits_mem_lt packBits_nil phaseRemComp ramDataFits_empty ramDataFits_ramLoad
  ramLoadAtBankCode ramLoadAtBankCode_exec regALen regAOut regAPtr regBank regBankSz regCap0
  regCap1 regCap2 regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage
  regTmp1 regTmp2 regTmp3 regW regZero relocOff relocProg relocProg_exec_coup_tight
  relocProg_halts_sim_tight streamAppendCode streamAppendCode_exec sysReg sysReg_ne sysReg_ne_fA
  sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length unpackWords_zero
  wordsFor_le_self wordsFor_mono wordsFor_zero writeWords_cons writeWords_in writeWords_nil
  writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt AllQueriesFitShortAt
  CoupPure Link2Params abortPtr_ne_abortLen advDispBasePC advDispFuel advDispLeaves
  advHaltSitesAux advQuerySitesAux adv_step_classify_at allQueriesFitShortAt_of_allQueriesFit
  bitSliceAppendCode bitSliceAppendCode_exec compileAdvBodyAux compileAdvUnit compileHaltStubs
  compileQueryStubsAux copyMemRange copyWordsCode copyWordsCode_exec copyWordsCode_length
  coupPure_simulateQ_of_ansAt embA2 embA2_injective embA2_ne_abortLen embA2_ne_abortPtr
  eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left
  le_two_pow_advDispFuel
  linkProg1 linkProg1_segments linkProg2 linkProg2_segments np_coupPure_iff np_ramRunHaltsAt_iff
  packBits_singleton_bool packBoolBitCode packBoolBitCode_exec ramCanonQueriesAt_at_query
  ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand regAbortLen regAbortPtr restore_ramLoad_bank0
  wordShiftRight1Code_length
  shortAnsNonemptyAt_of_answersFitAt testBit_zero_eq_and_one unpackWords_head_of_decode_bool
  unpackWords_writeWords_packBits wordShiftRight1Code wordShiftRight1Code_exec writeConstWordsCode
  writeConstWordsCode_exec zeroMemRange zeroWordsCode zeroWordsCode_exec)

/-! ## 1. Concrete `Link2Params` instantiation, address layout, and unified step-budget bounds -/

/-- Single-oracle `primSpec` `Link2Params` configuration matching `PqxdhLink2Witness.mkPrimLink2Params`
by `rfl`. -/
@[expose] def primLink2Params (w n nIO qFuel q_prim : ℕ)
    (dAOut : Bool) (dAnsBits dChBits dOutBits : List Bool) : Link2Params where
  w := w
  addrBound := 2 ^ (w - 4)
  bankSize := 2 ^ (w - 4)
  n := n
  nAns := n
  nIO := nIO
  qFuel₁ := qFuel
  qFuel₂ := qFuel
  dAOut := dAOut
  dAnsBits := dAnsBits
  dChBits := dChBits
  dOutBits := dOutBits
  mode₁ := .one
  mode₂ := .one
  caps₁ := ![q_prim, 0, 0, 0]
  caps₂ := ![q_prim, 0, 0, 0]

/-- Validated address, width, and fuel bounds for `P_lk := primLink2Params ...`. -/
structure PrimLink2Layout (P_lk : Link2Params) {r_A : ℕ} (p_A : RAMProgram r_A) : Prop where
  hw64 : 64 ≤ P_lk.w
  hw192 : P_lk.w ≤ 192
  hnMin : ramWireMin ≤ P_lk.n
  hnMax : P_lk.n ≤ ramWireMax
  hnIO_ge : P_lk.n + 2 ^ 18 ≤ P_lk.nIO
  hdAns : P_lk.dAnsBits.length ≤ 8
  hdCh : P_lk.dChBits.length ≤ 64
  hdOut : P_lk.dOutBits.length ≤ 64
  hAddrEq : P_lk.addrBound = 2 ^ (P_lk.w - 4)
  hBankSzEq : P_lk.bankSize = 2 ^ (P_lk.w - 4)
  hNAnsEq : P_lk.nAns = P_lk.n
  hMode1 : P_lk.mode₁ = .one
  hMode2 : P_lk.mode₂ = .one
  hCapsEq : P_lk.caps₂ = P_lk.caps₁
  hQFuelEq : P_lk.qFuel₂ = P_lk.qFuel₁
  hSaveWordsLe : P_lk.saveWords ≤ P_lk.nIO + 3
  hSaveLtBank : 4 * P_lk.saveWords + 16 < P_lk.bankSize
  hBankBaseEq : P_lk.bankBase = 2 ^ (P_lk.w - 4)
  hMemTopLt : P_lk.memTop < 4 * 2 ^ (P_lk.w - 4)
  hFourBanksLt : 4 * 2 ^ (P_lk.w - 4) ≤ 2 ^ P_lk.w
  hMemTopFits : Fits P_lk.w P_lk.memTop
  hNIOFits : Fits P_lk.w P_lk.nIO
  hNIO1Fits : Fits P_lk.w (P_lk.nIO + 1)
  hQFuelFits : Fits P_lk.w P_lk.qFuel₁
  hwChLe : P_lk.wCh ≤ 1
  hwOutLe : P_lk.wOut ≤ 1
  hwAns1Eq : P_lk.wAns1 = 1
  hwAns2Le : P_lk.wAns2 ≤ 1
  hPLenFits : p_A.length < 2 ^ P_lk.w
  hDispFuelLe : advDispFuel (advQuerySitesAux 0 p_A).length ≤ P_lk.w

private theorem wordsFor_le_of_pos {w k : ℕ} (_hw : 1 ≤ w) : wordsFor w k ≤ k :=
  NativePhaseReloc.wordsFor_le_self w k

private theorem wordsFor_le_one_of_le {w k : ℕ} (hw : 1 ≤ w) (hk : k ≤ w) : wordsFor w k ≤ 1 := by
  unfold wordsFor
  rw [ite_eq_right_iff.2 fun h => by omega]
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))

private theorem advQuerySitesAux_length_le {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases instr <;> (simp only [advQuerySitesAux, List.length_cons]; omega)

/-- Construct `PrimLink2Layout` from `HeadlineAbstract` parameter bounds. -/
theorem mkPrimLink2Layout {S : Setup} {b : QueryBudget} {w n nIO T_A q_prim : ℕ}
    {dAOut : Bool} {dAnsBits dChBits dOutBits : List Bool}
    {r_A : ℕ} (p_A : RAMProgram r_A)
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hnIO : n + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    (hPLen : p_A.length < 2 ^ w)
    (hdAns : dAnsBits.length ≤ 8) (hdCh : dChBits.length ≤ 64) (hdOut : dOutBits.length ≤ 64) :
    PrimLink2Layout (primLink2Params w n nIO b.q_total q_prim dAOut dAnsBits dChBits dOutBits)
      p_A := by
  set P_lk := primLink2Params w n nIO b.q_total q_prim dAOut dAnsBits dChBits dOutBits
  have hPlkW : P_lk.w = w := rfl
  have hPlkBankSz : P_lk.bankSize = 2 ^ (w - 4) := rfl
  obtain ⟨hw64, hw192⟩ := hw
  have hFourEq : 16 * 2 ^ (w - 4) = 2 ^ w := by
    have hw4 : w = (w - 4) + 4 := by omega
    conv_rhs => rw [hw4, Nat.pow_add]
    ring
  have hW_lt : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hOK
    by_cases h0 : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) = 0
    · have := Nat.pow_pos (a := 2) (n := w) (by decide); omega
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by omega)
  have hw65 : 65 ≤ w + 1 := by omega
  have h65_le : 65 * (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) ≤
      (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) := by
    rw [Nat.mul_comm _ (w + 1)]
    exact Nat.mul_le_mul_right _ hw65
  have hPow60 : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hAddr_lt_bank : pqxdhAddrBudget S b T_A nIO + nIO + 64 < 2 ^ (w - 4) := by omega
  have hQ_le_addr : b.q_total ≤ pqxdhAddrBudget S b T_A nIO := by
    unfold pqxdhAddrBudget pqxdhTimeH linkOverhead
    dsimp only
    have : b.q_total ≤ (b.q_total + 1) * (nIO + 1) :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    omega
  have hSaveLe : P_lk.saveWords ≤ nIO + 3 := by
    dsimp only [P_lk, primLink2Params, Link2Params.saveWords]
    have := wordsFor_le_of_pos (w := w) (k := nIO) (by omega)
    omega
  have hSaveLtBank : 4 * P_lk.saveWords + 16 < 2 ^ (w - 4) := by
    have hnIO_ge_218 : 2 ^ 18 ≤ nIO := by omega
    omega
  have hBankBase : P_lk.bankBase = 2 ^ (w - 4) := by
    dsimp only [Link2Params.bankBase]
    change max (2 ^ (w - 4)) P_lk.saveWords = 2 ^ (w - 4)
    exact Nat.max_eq_left (by omega)
  have hMemTopLt : P_lk.memTop < 4 * 2 ^ (w - 4) := by
    dsimp only [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
      Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase,
      Link2Params.ioOutBase]
    rw [hBankBase, hPlkBankSz]
    omega
  have hwChLe : P_lk.wCh ≤ 1 := by
    dsimp only [P_lk, primLink2Params, Link2Params.wCh]
    rw [packBits_length (by omega)]
    exact wordsFor_le_one_of_le (by omega) (by omega)
  have hwOutLe : P_lk.wOut ≤ 1 := by
    dsimp only [P_lk, primLink2Params, Link2Params.wOut]
    rw [packBits_length (by omega)]
    exact wordsFor_le_one_of_le (by omega) (by omega)
  have hwAns1Eq : P_lk.wAns1 = 1 := by
    dsimp only [P_lk, primLink2Params, Link2Params.wAns1]
    rw [packBits_length (by omega), List.length_cons]
    have hle1 : wordsFor w (dAnsBits.length + 1) ≤ 1 :=
      wordsFor_le_one_of_le (by omega) (by omega)
    have hge1 : 1 ≤ wordsFor w (dAnsBits.length + 1) := by
      unfold wordsFor
      rw [ite_eq_right_iff.2 fun h => by omega]
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    omega
  have hwAns2Le : P_lk.wAns2 ≤ 1 := by
    dsimp only [P_lk, primLink2Params, Link2Params.wAns2]
    rw [packBits_length (by omega)]
    exact wordsFor_le_one_of_le (by omega) (by omega)
  have hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w :=
    lt_of_le_of_lt (advQuerySitesAux_length_le 0 p_A) hPLen
  have hDispLe : advDispFuel (advQuerySitesAux 0 p_A).length ≤ w :=
    TransducerLink2.advDispFuel_le_of_lt_pow (by omega) hSitesLt
  exact
    { hw64 := hw64
      hw192 := hw192
      hnMin := hnMin
      hnMax := hnMax
      hnIO_ge := hnIO
      hdAns := hdAns
      hdCh := hdCh
      hdOut := hdOut
      hAddrEq := rfl
      hBankSzEq := rfl
      hNAnsEq := rfl
      hMode1 := rfl
      hMode2 := rfl
      hCapsEq := rfl
      hQFuelEq := rfl
      hSaveWordsLe := hSaveLe
      hSaveLtBank := hSaveLtBank
      hBankBaseEq := hBankBase
      hMemTopLt := hMemTopLt
      hFourBanksLt := by rw [hPlkW]; omega
      hMemTopFits := by unfold Fits; rw [hPlkW]; omega
      hNIOFits := by dsimp [P_lk, primLink2Params]; unfold Fits; omega
      hNIO1Fits := by dsimp [P_lk, primLink2Params]; unfold Fits; omega
      hQFuelFits := by dsimp [P_lk, primLink2Params]; unfold Fits; omega
      hwChLe := hwChLe
      hwOutLe := hwOutLe
      hwAns1Eq := hwAns1Eq
      hwAns2Le := hwAns2Le
      hPLenFits := hPLen
      hDispFuelLe := hDispLe }

/-- Selected uniform-vs-split transducer step/query budget witness for `R`. -/
structure PrimStepBudget {ιG : Type} {G : OracleSpec ιG} (g : GameWireCodec G)
    (R : TwoStageRAMTransducer) (w n nIO T_A T_H bankSize : ℕ)
    (qFuel : ℕ) (counts : Fin 2 → ℕ)
    (qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (S_R : ℕ) : Prop where
  hSpaceLtBank : S_R < bankSize
  hQMinFits :
    min (qInit + qFuel * max (qPreK 0) (qPreK 1) + qCD +
          qRes + qFuel * max (qPostK 0) (qPostK 1) + qFin)
        (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
          counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) ≤ 2 ^ w - 1
  /-- Unified stage step-budget inequality: in either Stage 1 (`m` handled queries, optional pause
  word-shift `nw_pause ≤ tPauseMax`) or Stage 2 (`m` handled queries, `nw_pause = 0`), any run
  within `R`'s uniform AND per-kind phase budgets finishes well inside `T_H`. -/
  stage_time_le :
    ∀ (tUsed qUsed nw_pause : ℕ),
      (tUsed ≤ R.tInit + R.tCD + R.tRes + R.tFin + qFuel * max R.tPre R.tPost ∧
       qUsed ≤ qInit + qFuel * max (qPreK 0) (qPreK 1) + qCD +
         qRes + qFuel * max (qPostK 0) (qPostK 1) + qFin ∧
       nw_pause ≤ R.tPre) →
      (∀ (tSplitMax qSplitMax : ℕ),
        tSplitMax = R.tInit + R.tCD + R.tRes + R.tFin +
          (∑ k : Fin 2,
            counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n)) →
        qSplitMax = qInit + counts 0 * max (qPreK 0) (qPostK 0) +
          counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin →
        tUsed ≤ tSplitMax ∧ qUsed ≤ qSplitMax ∧ nw_pause ≤ tSplitMax) →
      T_A + 2 * tUsed + 16 * qUsed + (17 * (nw_pause / 2) - nw_pause) +
        120 * ((qFuel + 1) * (nIO + 1)) ≤ T_H

private theorem stepFuel_le_split {ιG : Type} {G : OracleSpec ιG}
    {w tStep n : ℕ} {tStepK : List ℕ} {g : GameWireCodec G} {t : G.Domain} {k : Fin 2}
    (hLen : tStepK.length = 2) (hKind : g.kind t = k.val) (hEnc : (g.encQ t).length ≤ n) :
    stepFuel w tStep tStepK g t ≤ tStepK.getD k.val 0 + ramKindIO w n := by
  unfold stepFuel ramKindIO
  cases hL : tStepK with
  | nil => simp [hL] at hLen
  | cons a rest =>
      dsimp only
      rw [← hL, hKind]
      have hDiv : (g.encQ t).length / w ≤ n / w := Nat.div_le_div_right hEnc
      have hGetD : tStepK.getD k.val tStep = tStepK.getD k.val 0 := by
        have hkLt : k.val < tStepK.length := by rw [hLen]; exact k.isLt
        simp [List.getD, List.getElem?_eq_getElem hkLt]
      rw [hGetD]
      have : runnerIOK * ((g.encQ t).length / w + 1) ≤ runnerIOK * (n / w + 1) :=
        Nat.mul_le_mul_left runnerIOK (by omega)
      exact le_trans (Nat.min_le_right _ _) (by omega)

theorem stepFuel_le_unif {ιG : Type} {G : OracleSpec ιG}
    (w tStep : ℕ) (tStepK : List ℕ) (g : GameWireCodec G) (t : G.Domain) :
    stepFuel w tStep tStepK g t ≤ tStep := by
  unfold stepFuel
  cases tStepK with
  | nil => exact le_rfl
  | cons _ _ => exact Nat.min_le_left _ _

/-- Derive `PrimStepBudget` from `Res2ForAbstract.budgetAndChain` and `RAMWidthOK`. -/
theorem mkPrimStepBudget {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type}
    {S : Setup} {b : QueryBudget} {w n nIO q_off T_A : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer}
    {T_unif T_split qInit qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnIO : n + 2 ^ 18 ≤ nIO)
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    (hUnifB : 2 * T_unif +
      16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      pqxdhRAMTime S b nIO)
    (hSplitB : 2 * T_split +
      16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
        counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      pqxdhRAMTimeSplit S b q_off nIO)
    (htPreLe : R.tPre ≤ T_unif)
    (hTotUnif : R.tInit + R.tCD + R.tRes + R.tFin + b.q_total * max R.tPre R.tPost ≤ T_unif)
    (hKind2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2 ∧
      R.tInit + R.tCD + R.tRes + R.tFin +
        (∑ k : Fin 2,
          counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n)) ≤
        T_split) :
    PrimStepBudget wire.game R w n nIO T_A (pqxdhTimeH S b q_off T_A nIO) (2 ^ (w - 4))
      b.q_total counts qInit qCD qRes qFin qPreK qPostK (min T_unif T_split + nIO + 2) := by
  obtain ⟨hw64, _⟩ := hw
  have hFourEq : 16 * 2 ^ (w - 4) = 2 ^ w := by
    have hw4 : w = (w - 4) + 4 := by omega
    conv_rhs => rw [hw4, Nat.pow_add]
    ring
  have hW_lt : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hOK
    by_cases h0 : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) = 0
    · have := Nat.pow_pos (a := 2) (n := w) (by decide); omega
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by omega)
  have hAddr_lt_bank : pqxdhAddrBudget S b T_A nIO + nIO + 64 < 2 ^ (w - 4) := by
    have hw65 : 65 ≤ w + 1 := by omega
    have h1 : 65 * (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) ≤
        (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) := by
      rw [Nat.mul_comm _ (w + 1)]; exact Nat.mul_le_mul_right _ hw65
    have h2 : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hRamMin_le_addr :
      min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) ≤
        pqxdhAddrBudget S b T_A nIO :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhRAMTimeMin_le_addrBudget
      S b hqOff T_A nIO
  have hMinT : min T_unif T_split ≤ min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) :=
    min_le_min (by clear * - hUnifB; omega) (by clear * - hSplitB; omega)
  have hSpaceLt : min T_unif T_split + nIO + 2 < 2 ^ (w - 4) := by
    clear * - hMinT hRamMin_le_addr hAddr_lt_bank; omega
  have hQMinFits :
      min (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
            qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin)
          (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
            counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) ≤ 2 ^ w - 1 := by
    have h2 : 2 ^ (w - 4) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    have hQU : qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin ≤ pqxdhRAMTime S b nIO := by
      clear * - hUnifB; omega
    have hQS : qInit + counts 0 * max (qPreK 0) (qPostK 0) +
        counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin ≤ pqxdhRAMTimeSplit S b q_off nIO := by
      clear * - hSplitB; omega
    have hQMin := min_le_min hQU hQS
    clear * - hQMin hRamMin_le_addr hAddr_lt_bank h2; omega
  refine ⟨hSpaceLt, hQMinFits, ?_⟩
  intro tUsed qUsed nw_pause hU hS
  have hnIO_num : 327680 ≤ nIO := by
    unfold ramWireMin at hnMin
    omega
  have hCoreIneq : ∀ (c_v T_R Q_R : ℕ),
      2 * T_R + 16 * Q_R + 64 ≤ ramTime c_v b.q_total nIO →
      tUsed ≤ T_R → qUsed ≤ Q_R → nw_pause ≤ T_R →
      T_A + 2 * tUsed + 16 * qUsed + (17 * (nw_pause / 2) - nw_pause) +
        120 * ((b.q_total + 1) * (nIO + 1)) ≤
        T_A + 4 * ramTime c_v b.q_total nIO + linkOverhead b.q_total nIO + c_v * (nIO + 64) := by
    intro c_v T_R Q_R hTR htU hqU hnw
    have hShiftLe : 2 * (17 * (nw_pause / 2) - nw_pause) ≤ 15 * T_R := by
      have h2div : 2 * (nw_pause / 2) ≤ nw_pause := Nat.mul_div_le nw_pause 2
      clear * - h2div hnw; omega
    have hTR2 : 2 * T_R ≤ ramTime c_v b.q_total nIO - 64 := by clear * - hTR; omega
    have hUsed2 : 2 * tUsed + 16 * qUsed ≤ ramTime c_v b.q_total nIO - 64 := by
      clear * - hTR htU hqU; omega
    have hc_nIO : 327744 * c_v ≤ c_v * (nIO + 64) := by
      rw [Nat.mul_comm c_v (nIO + 64)]
      exact Nat.mul_le_mul_right c_v (by clear * - hnIO_num; omega)
    have hq_nIO_pos : 327681 ≤ (b.q_total + 1) * (nIO + 1) := by
      simpa using Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le b.q_total)) (show 327681 ≤ nIO + 1 by clear * - hnIO_num; omega)
    clear * - hShiftLe hTR2 hUsed2 hc_nIO hq_nIO_pos
    unfold ramTime ramTimeK ramQueryIOK ramTime0 at hTR2 hUsed2 ⊢
    unfold linkOverhead
    omega
  unfold pqxdhTimeH
  dsimp only
  by_cases hCmp : stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off
  · rw [Nat.min_eq_left hCmp]
    exact hCoreIneq _ T_unif
      (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin)
      hUnifB (le_trans hU.1 hTotUnif) hU.2.1 (le_trans hU.2.2 htPreLe)
  · rw [Nat.min_eq_right (Nat.le_of_not_le hCmp)]
    obtain ⟨htS, hqS, hnwS⟩ := hS _ _ rfl rfl
    exact hCoreIneq _ T_split
      (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
        counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin)
      hSplitB (le_trans htS hKind2.2.2) hqS (le_trans hnwS hKind2.2.2)

/-! ## 2. Clamped adversary tree (`clampGameAns`), `emitDummy`, and `withQueryCount` -/

/-- Clamp every game-query response `a : G.Range t` exceeding `n` encoded bits to `ans₀ t`,
matching the machine-level fallback `if respLen ≤ n then resp else dAnsBits` of `segPostPre1`,
`segPostRes2`, and `segPostPost2`. -/
@[expose] def clampGameAns {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    (n : ℕ) (ans₀ : (t : G.Domain) → G.Range t) {α : Type} :
    OracleComp (unifSpec + G) α → OracleComp (unifSpec + G) α
  | .pure x => .pure x
  | .queryBind (.inl u) k => .queryBind (.inl u) fun r => clampGameAns n ans₀ (k r)
  | .queryBind (.inr t) k =>
      .queryBind (.inr t) fun (a : G.Range t) =>
        clampGameAns n ans₀ (k (if (BitCodec.encode a).length ≤ n then a else ans₀ t))

private theorem queryBind_eq_liftM_bind {ι' : Type} {S : OracleSpec ι'} {β : Type}
    (q : S.Domain) (k : S.Range q → OracleComp S β) :
    OracleComp.queryBind q k = (liftM (S.query q) >>= k) := rfl

theorem clampGameAns_shortAns {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {n : ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n)
    (t : G.Domain) (a : G.Range t) :
    ShortAnsAt G (fun _ => n) t (if (BitCodec.encode a).length ≤ n then a else ans₀ t) := by
  unfold ShortAnsAt
  dsimp only
  rw [hSig, List.length_append]
  split_ifs with hle
  · omega
  · have hlen0 : (BitCodec.encode (ans₀ t)).length ≤ n := by rw [← hAns₀ t]; exact hdAnsN
    omega

theorem clampGameAns_eqOnAnsAt {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {n : ℕ} {ans₀ : (t : G.Domain) → G.Range t} {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α),
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      eqOnAnsAt (spec := G) (fun _ => n) (clampGameAns n ans₀ oa₁) oa₂
  | .pure x, oa₂, hEq => by
      have rfl_oa := eqOnAnsAt_pure_left hEq
      subst rfl_oa
      rfl
  | .queryBind (.inl u) k₁, oa₂, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      unfold eqOnAnsAt
      simp only [clampGameAns, queryBind_eq_liftM_bind, simulateQ_bind]
      exact bind_congr fun r => clampGameAns_eqOnAnsAt hSig (k₁ r) (k₂ r) (hk r)
  | .queryBind (.inr t) k₁, oa₂, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      unfold eqOnAnsAt
      dsimp only [clampGameAns]
      change simulateQ (restrictAnsAt (spec := G) (fun _ => n))
          (liftM ((unifSpec + G).query (.inr t)) >>= fun (a : G.Range t) =>
            clampGameAns n ans₀ (k₁ (if (BitCodec.encode a).length ≤ n then a else ans₀ t))) =
        simulateQ (restrictAnsAt (spec := G) (fun _ => n))
          (liftM ((unifSpec + G).query (.inr t)) >>= k₂)
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
      change (Subtype.val <$>
          (OracleSpec.query (spec := unifSpec + specAnsAt G (fun _ => n)) (.inr t) :
            OracleComp (unifSpec + specAnsAt G (fun _ => n))
              ((specAnsAt G (fun _ => n)).Range t))) >>= _ =
        (Subtype.val <$>
          (OracleSpec.query (spec := unifSpec + specAnsAt G (fun _ => n)) (.inr t) :
            OracleComp (unifSpec + specAnsAt G (fun _ => n))
              ((specAnsAt G (fun _ => n)).Range t))) >>= _
      rw [map_eq_bind_pure_comp, bind_assoc, bind_assoc]
      refine bind_congr fun ⟨a, ha⟩ => ?_
      simp only [Function.comp, pure_bind]
      have hle : (BitCodec.encode a).length ≤ n := by
        unfold ShortAnsAt at ha
        dsimp only at ha
        rw [hSig, List.length_append] at ha
        omega
      rw [ite_eq_left_iff.2 fun h => absurd hle h]
      exact clampGameAns_eqOnAnsAt hSig (k₁ a) (k₂ a) (hk a ha)

theorem clampGameAns_isQueryBoundP {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {n : ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n)
    (P : (unifSpec + G).Domain → Prop) [DecidablePred P] {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α) {m : ℕ},
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      IsQueryBoundP oa₂ P m →
      IsQueryBoundP (clampGameAns n ans₀ oa₁) P m
  | .pure _, _, _, _, _ => isQueryBoundP_pure _ _ _
  | .queryBind (.inl u) k₁, oa₂, m, hEq, hB => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      simp only [clampGameAns, queryBind_eq_liftM_bind] at hB ⊢
      rw [isQueryBoundP_query_bind_iff] at hB ⊢
      exact ⟨hB.1, fun r =>
        clampGameAns_isQueryBoundP hSig hAns₀ hdAnsN P (k₁ r) (k₂ r) (hk r) (hB.2 r)⟩
  | .queryBind (.inr t) k₁, oa₂, m, hEq, hB => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      simp only [clampGameAns, queryBind_eq_liftM_bind] at hB ⊢
      rw [isQueryBoundP_query_bind_iff] at hB ⊢
      refine ⟨hB.1, fun (a : G.Range t) => ?_⟩
      have hShort := clampGameAns_shortAns hSig hAns₀ hdAnsN t a
      exact clampGameAns_isQueryBoundP hSig hAns₀ hdAnsN P
        (k₁ (if (BitCodec.encode a).length ≤ n then a else ans₀ t))
        (k₂ (if (BitCodec.encode a).length ≤ n then a else ans₀ t))
        (hk _ hShort) (hB.2 _)

theorem clampGameAns_allGameQueriesFit {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {n : ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n) {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α),
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      AllGameQueriesFit n oa₂ →
      AllGameQueriesFit n (clampGameAns n ans₀ oa₁)
  | .pure _, _, _, _ => trivial
  | .queryBind (.inl _) k₁, oa₂, hEq, hFit => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      exact fun r => clampGameAns_allGameQueriesFit hSig hAns₀ hdAnsN (k₁ r) (k₂ r) (hk r) (hFit r)
  | .queryBind (.inr t) k₁, oa₂, hEq, hFit => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      refine ⟨hFit.1, fun (a : G.Range t) => ?_⟩
      have hShort := clampGameAns_shortAns hSig hAns₀ hdAnsN t a
      exact clampGameAns_allGameQueriesFit hSig hAns₀ hdAnsN
        (k₁ (if (BitCodec.encode a).length ≤ n then a else ans₀ t))
        (k₂ (if (BitCodec.encode a).length ≤ n then a else ans₀ t))
        (hk _ hShort) (hFit.2 _)

theorem clampGameAns_advGameBounded {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {g : GameWireCodec G} {qFuel : ℕ} {counts : Fin 2 → ℕ} {n : ℕ}
    {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n)
    {oa₁ oa₂ : OracleComp (unifSpec + G) Bool}
    (hEq : eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂)
    (hB : AdvGameBounded g qFuel counts n oa₂) :
    AdvGameBounded g qFuel counts n (clampGameAns n ans₀ oa₁) :=
  ⟨clampGameAns_isQueryBoundP hSig hAns₀ hdAnsN _ oa₁ oa₂ hEq hB.1,
   fun k => clampGameAns_isQueryBoundP hSig hAns₀ hdAnsN _ oa₁ oa₂ hEq (hB.2.1 k),
   clampGameAns_allGameQueriesFit hSig hAns₀ hdAnsN oa₁ oa₂ hEq hB.2.2⟩

/-- Output decoder of `evalOracleRAM` from a `ramExec` result. -/
@[expose] def decodeAdvRes {r_A : ℕ} (dAOut : Bool) :
    Option (List Bool × RAMCfg r_A) → Bool
  | some (out, _) => match BitCodec.decode (α := Bool) out with
      | some (y, _) => y
      | none => dAOut
  | none => dAOut

/-- Residual `OracleComp` tree of `p_A` from configuration `c_A`. -/
@[expose] def advCompOfCfg {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w : ℕ) (p_A : RAMProgram r_A) (dAOut : Bool) (T_A : ℕ) (c_A : RAMCfg r_A) :
    OracleComp (unifSpec + G) Bool :=
  decodeAdvRes dAOut <$> ramExec (spec := G) w p_A T_A c_A

theorem evalOracleRAM_eq_advCompOfCfg {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w : ℕ) (p_A : RAMProgram r_A) (dAOut : Bool) (T_A : ℕ)
    {c_A₀ : RAMCfg r_A}
    (hLoad : ramLoad w (RAMSnapshot.empty r_A) (BitCodec.encode ()) = some c_A₀) :
    evalOracleRAM (spec := G) w RAMMacros.none p_A dAOut T_A () =
      advCompOfCfg w p_A dAOut T_A c_A₀ := by
  unfold evalOracleRAM advCompOfCfg
  rw [ramRunPhase_eq_ramExec (spec := G), hLoad]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some oc =>
      rcases oc with ⟨out, _⟩
      dsimp only [Function.comp, decodeAdvRes]
      cases BitCodec.decode (α := Bool) out <;> rfl

/-- Step `clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A)` across a deterministic step. -/
theorem clampAdvComp_detStep {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} {w n T_A : ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {p_A : RAMProgram r_A} {dAOut : Bool} {c_A c_A' : RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A'))
    (htLt : c_A.time < T_A) :
    clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A) =
      clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A') := by
  have hEx : ramExec (spec := G) w p_A T_A c_A = ramExec (spec := G) w p_A T_A c_A' := by
    rw [NativeRelocCap.ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, pure_bind]
  unfold advCompOfCfg
  rw [hEx]

/-- Step `clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A)` across `.rand`. -/
theorem clampAdvComp_randStep {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} {w n T_A : ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {p_A : RAMProgram r_A} {dAOut : Bool} {c_A : RAMCfg r_A}
    {s : Fin r_A} {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
        fun v => pure (.next (c_A_next v))))
    (htLt : c_A.time < T_A) :
    clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A) =
      OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s))
        fun (v : Fin (c_A.data.regs s + 1)) =>
          clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A (c_A_next v)) := by
  have hEx : advCompOfCfg (G := G) w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s))
        fun (v : Fin (c_A.data.regs s + 1)) =>
          advCompOfCfg w p_A dAOut T_A (c_A_next v) := by
    unfold advCompOfCfg
    rw [NativeRelocCap.ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, bind_assoc, map_bind]
    simp only [pure_bind]
    rfl
  rw [hEx]
  rfl

/-- Step `clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A)` across `.halt`. -/
theorem clampAdvComp_haltSite {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} {w n T_A : ℕ} {ans₀ : (t : G.Domain) → G.Range t}
    {p_A : RAMProgram r_A} {dAOut b : Bool} {rem : List Bool}
    {outBits : List Bool} {c_A c_A' : RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A'))
    (htLt : c_A.time < T_A)
    (hDec : BitCodec.decode (α := Bool) outBits = some (b, rem)) :
    clampGameAns n ans₀ (advCompOfCfg (G := G) w p_A dAOut T_A c_A) = .pure b := by
  have hEx : advCompOfCfg (G := G) w p_A dAOut T_A c_A = .pure b := by
    unfold advCompOfCfg
    rw [NativeRelocCap.ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, pure_bind,
      map_eq_bind_pure_comp, pure_bind]
    simp only [Function.comp, decodeAdvRes, hDec]
    rfl
  rw [hEx]
  rfl

/-- Step `clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A)` across `.query`. -/
theorem clampAdvComp_querySite {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {r_A : ℕ} {w n T_A : ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n)
    {p_A : RAMProgram r_A} {dAOut : Bool} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem))
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => n) gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧
      Fits w (c_A.data.regs outR + ws.length) ∧
      c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length ≤ T_A) :
    let nextCfg : G.Range gq → RAMCfg r_A := fun ans =>
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits w bits
      { pc := c_A.pc + 1
        data := ⟨Function.update c_A.data.regs outLen bits.length,
          writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
        time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
        queries := c_A.queries + 1
        touched := c_A.touched ∪
          Finset.Ico (c_A.data.regs ptr)
            (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
          Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
    clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A) =
      OracleComp.queryBind (spec := unifSpec + G) (.inr gq) fun (a : G.Range gq) =>
        clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A
          (nextCfg (if (BitCodec.encode a).length ≤ n then a else ans₀ gq))) := by
  intro nextCfg
  have htLt : c_A.time < T_A := by omega
  have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
  let rawCont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
    let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
    let wL := packBits w b
    if Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) then
      if c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length ≤ T_A then
        advCompOfCfg w p_A dAOut T_A (nextCfg a)
      else pure dAOut
    else pure dAOut
  have hAdvEq : advCompOfCfg w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inr gq) rawCont := by
    unfold advCompOfCfg
    rw [NativeRelocCap.ramExec_step (spec := G) w p_A T_A c_A htLt]
    unfold ramStepWithin ramStep
    simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc, map_bind]
    rw [queryBind_eq_liftM_bind]
    refine bind_congr fun (a : G.Range gq) => ?_
    dsimp only [rawCont, nextCfg]
    by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
        Fits w (c_A.data.regs outR +
          (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
    · by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
          (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T_A
      · simp [h1, h2, advCompOfCfg, Finset.union_assoc]
      · simp [h1, h2, decodeAdvRes]
    · simp [h1, decodeAdvRes]
  rw [hAdvEq]
  dsimp only [clampGameAns]
  congr 1
  funext (a : G.Range gq)
  have hShort := clampGameAns_shortAns hSig hAns₀ hdAnsN gq a
  obtain ⟨hFB, hFO, hTO⟩ := hShortStep _ hShort
  let a' : G.Range gq := if (BitCodec.encode a).length ≤ n then a else ans₀ gq
  have hRaw : rawCont a' = advCompOfCfg w p_A dAOut T_A (nextCfg a') := by
    dsimp only [rawCont]
    have hBoth : Fits w (BitCodec.encode (⟨gq, a'⟩ : Σ q', G.Range q')).length ∧
        Fits w (c_A.data.regs outR +
          (packBits w (BitCodec.encode (⟨gq, a'⟩ : Σ q', G.Range q'))).length) := ⟨hFB, hFO⟩
    rw [ite_eq_left_iff.2 fun h => absurd hBoth h, ite_eq_left_iff.2 fun h => absurd hTO h]
  change clampGameAns n ans₀ (rawCont a') = clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A (nextCfg a'))
  rw [hRaw]

private theorem ramStep_halt_words {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} (hw : 0 < w) {p : RAMProgram r} {c : RAMCfg r}
    {out : List Bool} {c_end : RAMCfg r}
    (hs : RAMStep.halt out c_end ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    1 + wordsFor w out.length ≤ c_end.time := by
  unfold ramStep at hs
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs
  · rw [hp] at hs
    cases instr with
    | halt ptr len =>
        dsimp only at hs
        split_ifs at hs with hFit
        · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          rw [unpackWords_length hw]
          dsimp only
          omega
        · simp at hs
    | const _ _ | bin _ _ _ _ | branch _ _ =>
        dsimp only at hs; split_ifs at hs <;> simp at hs
    | copy _ _ | load _ _ | store _ _ | jump _ =>
        simp at hs
    | rand _ _ =>
        dsimp only at hs; rw [mem_support_bind_iff] at hs
        obtain ⟨_, _, hv⟩ := hs; split_ifs at hv <;> simp at hv
    | query _ _ _ _ =>
        dsimp only at hs; split_ifs at hs
        · split at hs
          · simp at hs
          · rw [mem_support_bind_iff] at hs
            obtain ⟨_, _, hv⟩ := hs; split_ifs at hv <;> simp at hv
        · simp at hs
    | «macro» _ _ _ _ _ =>
        dsimp only at hs; split_ifs at hs <;> simp [RAMMacros.none] at hs

private theorem ramRunWithin_halt_words {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxT : ℕ} (hw : 0 < w) {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (out : List Bool) (c_end : RAMCfg r),
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxT fuel c) →
      1 + wordsFor w out.length ≤ c_end.time
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, out, c_end, h => by
      simp only [ramRunWithin, mem_support_bind_iff] at h
      obtain ⟨st, hst, hcont⟩ := h
      cases st with
      | fault => simp at hcont
      | next c' => exact ramRunWithin_halt_words hw fuel c' out c_end hcont
      | halt out' c' =>
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hcont
          obtain ⟨rfl, rfl⟩ := hcont
          unfold ramStepWithin at hst
          rcases hp : p[c.pc]? with _ | instr
          · simp [hp] at hst
          · simp only [hp] at hst
            split_ifs at hst with hpre
            · rw [mem_support_bind_iff] at hst
              obtain ⟨s, hs0, hs1⟩ := hst
              cases s with
              | next _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
              | fault => simp at hs1
              | halt o' c'' =>
                  dsimp only at hs1
                  split_ifs at hs1 with hT
                  · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs1
                    obtain ⟨rfl, rfl⟩ := hs1
                    exact ramStep_halt_words hw hs0
                  · simp at hs1
            · simp at hst

/-- Convert `UnboundedAssembly.RAMPhaseHaltsAt` directly into `NativePhaseReloc.ramRunHaltsAt`
with `1 + wordsFor w out.length ≤ T` recorded in the postcondition. -/
theorem ramPhaseHaltsAt_to_ramRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S bankSize : ℕ} {ansW : spec.Domain → ℕ}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w)
    (hNE : NativePhaseReloc.ShortAnsNonemptyAt spec ansW)
    (hHalts : RAMPhaseHaltsAt spec w RAMMacros.none p T Q S ansW post snap bs)
    (hAddr : ∀ out snap', post out snap' → ∀ a ∈ snap'.touched, a < bankSize) :
    ∃ c₀ : RAMCfg r,
      ramLoad w snap bs = some c₀ ∧
      c₀.time = 0 ∧
      c₀.queries = 0 ∧
      NativePhaseReloc.ramRunHaltsAt spec w p T Q S ansW
        (fun s => ∀ a ∈ s, a < bankSize)
        (fun out snap' => post out snap' ∧ 1 + wordsFor w out.length ≤ T) T c₀ := by
  rcases hL : ramLoad w snap bs with _ | c₀
  · exfalso
    obtain ⟨o₀, ho₀⟩ := NativePhaseReloc.supportAnsAt_nonempty hNE
      (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs)
    have ho₀' : o₀ ∈ supportAnsAt (spec := spec) ansW
        (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) := ho₀
    obtain ⟨_, _, hEq, -⟩ := hHalts o₀ ho₀'
    simp [ramRunPhase, hL] at ho₀
    subst ho₀
    cases hEq
  · have hc0_t : c₀.time = 0 := by
      unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl
    have hc0_q : c₀.queries = 0 := by
      unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl
    refine ⟨c₀, rfl, hc0_t, hc0_q,
      NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt spec hNE
        (fun hsub hm a ha => hm a (hsub ha)) fun o ho => ?_⟩
    have ho_phase : o ∈ supportAnsAt (spec := spec) ansW
        (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) := by
      simpa [ramRunPhase, hL] using (show o ∈ supportAnsAt (spec := spec) ansW
        (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀) from ho)
    obtain ⟨out, c_end, rfl, ht, hq, hs, hp⟩ := hHalts o ho_phase
    have hSubSupp := NativePhaseReloc.supportAnsAt_subset_support ansW
      (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀) ho
    have hWords := le_trans (ramRunWithin_halt_words hw T c₀ out c_end hSubSupp) ht
    exact ⟨out, c_end, rfl, ht, hq, hs, ⟨hp, hWords⟩, hAddr out ⟨c_end.data, c_end.touched⟩ hp⟩

/-- Dummy `specAnsAt` query emitter used solely as `W_exit` in `relocProg_exec_coup_tight` so the
post-phase `capReg 0` value recovers `cap₀ - (c_R_end.queries - c_R.queries)` with zero dependence
on the Stage-2 input `x₂`. -/
@[expose] def emitDummy {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (q₀ : spec.Domain) :
    ℕ → OracleComp (unifSpec + specAnsAt spec ansBudget) Unit
  | 0 => pure ()
  | m + 1 =>
      liftM ((unifSpec + specAnsAt spec ansBudget).query (.inr q₀)) >>=
        fun _ => emitDummy ansBudget q₀ m

theorem isQueryBoundP_emitDummy_iff {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {q₀ : spec.Domain}
    (u₀ : (specAnsAt spec ansBudget).Range q₀) :
    ∀ (m B : ℕ),
      IsQueryBoundP (emitDummy ansBudget q₀ m)
        (fun t => liftPred (clsPredOne 0) t = true) B ↔ m ≤ B
  | 0, _ => by simp [emitDummy]
  | m + 1, B => by
      dsimp only [emitDummy]
      rw [isQueryBoundP_query_bind_iff]
      have hPred : liftPred (clsPredOne 0)
          (Sum.inr q₀ : (unifSpec + specAnsAt spec ansBudget).Domain) = true := rfl
      rw [hPred]
      simp only [not_true_eq_false, false_or, ↓reduceIte]
      constructor
      · rintro ⟨hPos, hAll⟩
        have hm := (isQueryBoundP_emitDummy_iff u₀ m (B - 1)).1 (hAll u₀)
        clear * - hPos hm; omega
      · intro hle
        exact ⟨by clear * - hle; omega,
          fun _ => (isQueryBoundP_emitDummy_iff u₀ m (B - 1)).2 (by clear * - hle; omega)⟩

/-- Instrument an `OracleComp (unifSpec + S)` computation with the exact count of `.inr` queries
emitted along each execution path. -/
@[expose] def withQueryCount {ι : Type} {S : OracleSpec ι} {α : Type} :
    OracleComp (unifSpec + S) α → OracleComp (unifSpec + S) (α × ℕ)
  | .pure x => .pure (x, 0)
  | .queryBind (.inl u) k => .queryBind (.inl u) fun r => withQueryCount (k r)
  | .queryBind (.inr q) k =>
      .queryBind (.inr q) fun a => (fun p => (p.1, p.2 + 1)) <$> withQueryCount (k a)

theorem fst_map_withQueryCount {ι : Type} {S : OracleSpec ι} {α : Type} :
    ∀ (M : OracleComp (unifSpec + S) α), Prod.fst <$> withQueryCount M = M
  | .pure _ => rfl
  | .queryBind (.inl _) k => by
      simp only [withQueryCount, queryBind_eq_liftM_bind, map_bind]
      exact bind_congr fun r => fst_map_withQueryCount (k r)
  | .queryBind (.inr _) k => by
      simp only [withQueryCount, queryBind_eq_liftM_bind, map_bind, Functor.map_map]
      exact bind_congr fun a => fst_map_withQueryCount (k a)

theorem withQueryCount_bind {ι : Type} {S : OracleSpec ι} {α β : Type} :
    ∀ (M : OracleComp (unifSpec + S) α) (N : α → OracleComp (unifSpec + S) β),
      withQueryCount (M >>= N) =
        (withQueryCount M >>= fun p => (fun q => (q.1, p.2 + q.2)) <$> withQueryCount (N p.1))
  | .pure _, _ => by simp [withQueryCount]
  | .queryBind (.inl u) k, N => by
      have hLHS : (OracleComp.queryBind (.inl u) k >>= N) =
          OracleComp.queryBind (.inl u) fun r => k r >>= N := by
        rw [queryBind_eq_liftM_bind, queryBind_eq_liftM_bind, bind_assoc]
      rw [hLHS]
      simp only [withQueryCount, queryBind_eq_liftM_bind, bind_assoc]
      exact bind_congr fun r => withQueryCount_bind (k r) N
  | .queryBind (.inr q) k, N => by
      have hLHS : (OracleComp.queryBind (.inr q) k >>= N) =
          OracleComp.queryBind (.inr q) fun a => k a >>= N := by
        rw [queryBind_eq_liftM_bind, queryBind_eq_liftM_bind, bind_assoc]
      rw [hLHS]
      simp only [withQueryCount, queryBind_eq_liftM_bind, bind_assoc, bind_map_left]
      refine bind_congr fun a => ?_
      rw [withQueryCount_bind (k a) N, map_bind]
      refine bind_congr fun p => ?_
      rw [Functor.map_map]
      congr 1
      funext y
      exact Prod.ext rfl (by omega)

/-- Residual `IsQueryBoundP` extraction along any `(o, k) ∈ support (withQueryCount M)`. -/
theorem isQueryBoundP_of_withQueryCount {ι : Type} {S : OracleSpec ι} {α β : Type} :
    ∀ (M : OracleComp (unifSpec + S) α) (N : α → OracleComp (unifSpec + S) β)
      {B o k},
      (o, k) ∈ support (withQueryCount M) →
      IsQueryBoundP (M >>= N) (fun t => t.isRight = true) B →
      k ≤ B ∧ IsQueryBoundP (N o) (fun t => t.isRight = true) (B - k)
  | .pure x, N, B, o, k, hMem, hQB => by
      change (o, k) ∈ support (pure (x, 0)) at hMem
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hMem
      obtain ⟨rfl, rfl⟩ := hMem
      exact ⟨Nat.zero_le B, by simpa using hQB⟩
  | .queryBind (.inl u) mx, N, B, o, k, hMem, hQB => by
      simp only [withQueryCount, queryBind_eq_liftM_bind, support_bind, Set.mem_iUnion] at hMem
      rw [queryBind_eq_liftM_bind, bind_assoc, isQueryBoundP_query_bind_iff] at hQB
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and] at hQB
      obtain ⟨r, _, hSub⟩ := hMem
      exact isQueryBoundP_of_withQueryCount (mx r) N hSub (hQB r)
  | .queryBind (.inr q) mx, N, B, o, k, hMem, hQB => by
      simp only [withQueryCount, queryBind_eq_liftM_bind, support_bind, Set.mem_iUnion] at hMem
      rw [queryBind_eq_liftM_bind, bind_assoc, isQueryBoundP_query_bind_iff] at hQB
      simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hQB
      obtain ⟨hPos, hAll⟩ := hQB
      obtain ⟨a, _, hSubMap⟩ := hMem
      rw [support_map, Set.mem_image] at hSubMap
      obtain ⟨⟨o', k'⟩, hSub, hPair⟩ := hSubMap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      obtain ⟨hkLe, hRes⟩ := isQueryBoundP_of_withQueryCount (mx a) N hSub (hAll a)
      exact ⟨by omega, by simpa [show B - 1 - k' = B - (k' + 1) by omega] using hRes⟩

@[simp] private theorem withQueryCount_pure {ι : Type} {S : OracleSpec ι} {α : Type} (x : α) :
    withQueryCount (pure x : OracleComp (unifSpec + S) α) = pure (x, 0) := rfl

private theorem ramStep_withQueryCount {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxT : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {c : RAMCfg r} {st : RAMStep r} {k : ℕ}
    (h : (st, k) ∈ support
      (withQueryCount (simulateQ (restrictAnsAt (spec := spec) ansBudget)
        (ramStepWithin (spec := spec) w RAMMacros.none maxT p c)))) :
    (∀ c', st = .next c' → c'.queries = c.queries + k) ∧
    (∀ out c', st = .halt out c' → c'.queries = c.queries + k) := by
  unfold ramStepWithin at h
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at h; rcases h with ⟨rfl, rfl⟩; simp
  · simp only [hp] at h
    split_ifs at h with hpre
    · rw [simulateQ_bind, withQueryCount_bind] at h
      simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image] at h
      obtain ⟨⟨s, k₁⟩, hs, ⟨⟨st', k₂⟩, hst', hEq⟩⟩ := h
      dsimp only at hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hStep : (∀ c', s = .next c' → c'.queries = c.queries + k₁) ∧
          (∀ out c', s = .halt out c' → c'.queries = c.queries + k₁) := by
        unfold ramStep at hs
        rw [hp] at hs
        cases instr with
        | const _ _ | bin _ _ _ _ =>
            dsimp only at hs
            split_ifs at hs <;> (simp at hs; rcases hs with ⟨rfl, rfl⟩; simp)
        | branch _ _ =>
            dsimp only at hs
            split_ifs at hs <;> (simp at hs; rcases hs with ⟨rfl, rfl⟩; simp)
        | copy _ _ | load _ _ | store _ _ | jump _ =>
            simp at hs; rcases hs with ⟨rfl, rfl⟩; simp
        | halt _ _ =>
            dsimp only at hs
            split_ifs at hs <;> (simp at hs; rcases hs with ⟨rfl, rfl⟩; simp)
        | «macro» _ _ _ _ _ =>
            dsimp only at hs
            split_ifs at hs <;> (simp [RAMMacros.none] at hs; rcases hs with ⟨rfl, rfl⟩; simp)
        | rand d src =>
            simp only [simulateQ_bind, withQueryCount_bind, support_bind, Set.mem_iUnion,
              support_map, Set.mem_image] at hs
            obtain ⟨⟨v, kv⟩, hv, ⟨⟨s', ks⟩, hs', hE⟩⟩ := hs
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hE
            have hkv0 : kv = 0 := by
              have hSimR : simulateQ (restrictAnsAt (spec := spec) ansBudget)
                  (query (spec := unifSpec + spec) (Sum.inl (c.data.regs src))) =
                  OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget)
                    (.inl (c.data.regs src)) pure := by
                rw [simulateQ_HasQuery_query]; rfl
              rw [hSimR] at hv
              simp [withQueryCount] at hv
              exact hv.symm
            subst hkv0
            split_ifs at hs' <;> (simp at hs'; rcases hs' with ⟨rfl, rfl⟩; simp)
        | query ptr len outR outLen =>
            dsimp only at hs
            split_ifs at hs with hFQ
            · rcases hDec : BitCodec.decode (α := spec.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, _⟩
              · rw [hDec] at hs; simp at hs; rcases hs with ⟨rfl, rfl⟩; simp
              · rw [hDec] at hs
                simp only [simulateQ_bind, withQueryCount_bind, support_bind, Set.mem_iUnion,
                  support_map, Set.mem_image] at hs
                obtain ⟨⟨ans, ka⟩, ha, ⟨⟨s', ks⟩, hs', hE⟩⟩ := hs
                dsimp only at hE
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hE
                have hka1 : ka = 1 := by
                  have hSimQ : simulateQ (restrictAnsAt (spec := spec) ansBudget)
                      (query (spec := unifSpec + spec) (Sum.inr q)) =
                      OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget)
                        (.inr q) (fun u => pure u.1) := by
                    rw [simulateQ_HasQuery_query]
                    dsimp [restrictAnsAt]
                    rw [map_eq_bind_pure_comp]
                    rfl
                  rw [hSimQ] at ha
                  simp [withQueryCount] at ha
                  obtain ⟨_, _, rfl⟩ := ha
                  rfl
                subst hka1
                split_ifs at hs'
                · simp at hs'
                  rcases hs' with ⟨rfl, rfl⟩
                  simp
                · simp at hs'
                  rcases hs' with ⟨rfl, rfl⟩
                  simp
            · simp at hs; rcases hs with ⟨rfl, rfl⟩; simp
      cases s with
      | fault =>
          simp at hst'
          rcases hst' with ⟨rfl, rfl⟩
          simp
      | next c₁ =>
          dsimp only at hst'
          split_ifs at hst'
          · simp at hst'
            rcases hst' with ⟨rfl, rfl⟩
            exact ⟨(fun c' h => by injection h with h1; subst h1; simpa using hStep.1 c₁ rfl),
              (fun _ _ h => by cases h)⟩
          · simp at hst'
            rcases hst' with ⟨rfl, rfl⟩
            simp
      | halt o₁ c₁ =>
          dsimp only at hst'
          split_ifs at hst'
          · simp at hst'
            rcases hst' with ⟨rfl, rfl⟩
            exact ⟨(fun _ h => by cases h),
              (fun out' c' h => by
                injection h with h1 h2; subst h1; subst h2; simpa using hStep.2 o₁ c₁ rfl)⟩
          · simp at hst'
            rcases hst' with ⟨rfl, rfl⟩
            simp
    · simp at h; rcases h with ⟨rfl, rfl⟩; simp

private theorem ramRunWithin_withQueryCount {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxT : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (out : List Bool) (c_end : RAMCfg r) (k : ℕ),
      (some (out, c_end), k) ∈ support
        (withQueryCount (simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramRunWithin (spec := spec) w RAMMacros.none p maxT fuel c))) →
      c_end.queries = c.queries + k
  | 0, _, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, out, c_end, k, h => by
      simp only [ramRunWithin, simulateQ_bind, withQueryCount_bind, support_bind, Set.mem_iUnion,
        support_map, Set.mem_image] at h
      obtain ⟨⟨st, k₁⟩, hst, ⟨⟨res, k₂⟩, hres, hEq⟩⟩ := h
      obtain ⟨rfl, hkEq⟩ := Prod.mk.inj hEq
      have hStep := ramStep_withQueryCount hst
      cases st with
      | fault => simp at hres
      | halt o' c' =>
          simp at hres
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hres
          have := hStep.2 out c_end rfl
          omega
      | next c' =>
          have hc' := hStep.1 c' rfl
          have ih := ramRunWithin_withQueryCount fuel c' out c_end k₂ hres
          omega

private theorem isQueryBoundP_bind_sub_count {ι : Type} {S : OracleSpec ι} {α β : Type}
    {G : α → ℕ → OracleComp (unifSpec + S) β}
    (hG : ∀ x m, IsQueryBoundP (G x m) (fun t => t.isRight = true) m) :
    ∀ (M : OracleComp (unifSpec + S) α) {F : α → ℕ} (cap₀ : ℕ),
      (∀ x, (∀ m₁ m₂, G x m₁ = G x m₂) ∨ ∀ k, (x, k) ∈ support (withQueryCount M) → F x = k) →
      IsQueryBoundP M (fun t => t.isRight = true) cap₀ →
      IsQueryBoundP (M >>= fun x => G x (cap₀ - F x)) (fun t => t.isRight = true) cap₀
  | .pure x, F, cap₀, hF, _ => by
      change IsQueryBoundP (G x (cap₀ - F x)) (fun t => t.isRight = true) cap₀
      rcases hF x with hConst | hEq
      · rw [hConst (cap₀ - F x) cap₀]
        exact hG x cap₀
      · have hFx : F x = 0 := hEq 0 (by change (x, 0) ∈ support (pure (x, 0)); simp)
        rw [hFx, Nat.sub_zero]
        exact hG x cap₀
  | .queryBind (.inl u) mx, F, cap₀, hF, hQB => by
      rw [queryBind_eq_liftM_bind] at hQB ⊢
      rw [bind_assoc]
      rw [isQueryBoundP_query_bind_iff] at hQB ⊢
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and] at hQB ⊢
      intro r
      refine isQueryBoundP_bind_sub_count hG (mx r) cap₀ (fun x => ?_) (hQB r)
      rcases hF x with hConst | hEq
      · exact Or.inl hConst
      · refine Or.inr fun k hxk => hEq k ?_
        simp only [withQueryCount, queryBind_eq_liftM_bind, support_bind, Set.mem_iUnion]
        exact ⟨r, by rw [support_query]; exact Set.mem_univ _, hxk⟩
  | .queryBind (.inr q) mx, F, cap₀, hF, hQB => by
      rw [queryBind_eq_liftM_bind] at hQB ⊢
      rw [bind_assoc]
      rw [isQueryBoundP_query_bind_iff] at hQB ⊢
      simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hQB ⊢
      refine ⟨hQB.1, fun a => ?_⟩
      let F' : α → ℕ := fun x => F x - 1
      have hSub := isQueryBoundP_bind_sub_count hG (mx a) (F := F') (cap₀ - 1)
        (fun x => by
          rcases hF x with hConst | hEq
          · exact Or.inl hConst
          · refine Or.inr fun k hxk => ?_
            have hFk : F x = k + 1 := hEq (k + 1) (by
              simp only [withQueryCount, queryBind_eq_liftM_bind, support_bind, Set.mem_iUnion,
                support_map, Set.mem_image]
              exact ⟨a, by rw [support_query]; exact Set.mem_univ _, (x, k), hxk, rfl⟩)
            dsimp [F']; omega)
        (hQB.2 a)
      refine (OracleComp.bind_congr_of_forall_mem_support (mx a) fun x hx => ?_) ▸ hSub
      rcases hF x with hConst | hEq
      · exact hConst _ _
      · have hMemWC : ∃ k, (x, k) ∈ support (withQueryCount (mx a)) := by
          have hImg : x ∈ Prod.fst '' support (withQueryCount (mx a)) := by
            rw [← support_map, fst_map_withQueryCount]
            exact hx
          obtain ⟨⟨x', k⟩, hxk, rfl⟩ := hImg
          exact ⟨k, hxk⟩
        obtain ⟨k, hxk⟩ := hMemWC
        have hFk : F x = k + 1 := hEq (k + 1) (by
          simp only [withQueryCount, queryBind_eq_liftM_bind, support_bind, Set.mem_iUnion,
            support_map, Set.mem_image]
          exact ⟨a, by rw [support_query]; exact Set.mem_univ _, (x, k), hxk, rfl⟩)
        have hPos := hQB.1
        have hEqCap : cap₀ - F x = cap₀ - 1 - F' x := by dsimp [F']; omega
        rw [hEqCap]

private theorem isQueryBoundP_congr_pred {ι : Type} {S : OracleSpec ι} {α : Type}
    {P Q : S.Domain → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ t, P t ↔ Q t) :
    ∀ (oa : OracleComp S α) {B : ℕ}, IsQueryBoundP oa P B ↔ IsQueryBoundP oa Q B
  | .pure _, _ => Iff.rfl
  | .queryBind t mx, B => by
      rw [queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      by_cases hPt : P t
      · have hQt : Q t := (hPQ t).1 hPt
        simp only [hPt, hQt, ↓reduceIte]
        exact and_congr Iff.rfl (forall_congr' fun u => isQueryBoundP_congr_pred hPQ (mx u))
      · have hQt : ¬ Q t := fun h => hPt ((hPQ t).2 h)
        simp only [hPt, hQt, ↓reduceIte]
        exact and_congr Iff.rfl (forall_congr' fun u => isQueryBoundP_congr_pred hPQ (mx u))

theorem isQueryBoundP_phaseRemComp_emitDummy {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxT : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    (q₀ : spec.Domain) (u₀ : (specAnsAt spec ansBudget).Range q₀)
    (c : RAMCfg r) (cap₀ : ℕ)
    (hQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxT c))
      (fun t => t.isRight = true) cap₀) :
    IsQueryBoundP
      (phaseRemComp w p maxT ansBudget
        (fun _ c_end => emitDummy ansBudget q₀ (cap₀ - (c_end.queries - c.queries))) c)
      (fun t => liftPred (clsPredOne 0) t = true) cap₀ := by
  have hPred : ∀ (t : (unifSpec + specAnsAt spec ansBudget).Domain),
      (liftPred (clsPredOne 0) t = true) ↔ (t.isRight = true) := by
    intro t; cases t <;> rfl
  rw [isQueryBoundP_congr_pred hPred]
  unfold phaseRemComp
  let G : Option (List Bool × RAMCfg r) → ℕ →
      OracleComp (unifSpec + specAnsAt spec ansBudget) (Option Unit) :=
    fun o m => match o with
      | some _ => some <$> emitDummy ansBudget q₀ m
      | none => pure none
  let F : Option (List Bool × RAMCfg r) → ℕ :=
    fun o => match o with
      | some (_, c_end) => c_end.queries - c.queries
      | none => 0
  have hG : ∀ o m, IsQueryBoundP (G o m) (fun t => t.isRight = true) m := by
    intro o m
    cases o with
    | none => simp [G]
    | some _ =>
        dsimp only [G]
        rw [OracleComp.isQueryBoundP_map_iff, ← isQueryBoundP_congr_pred hPred]
        exact (isQueryBoundP_emitDummy_iff u₀ m m).2 le_rfl
  refine (OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_) ▸
    isQueryBoundP_bind_sub_count hG
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxT c))
      (F := F) cap₀
      (fun o' => ?_) hQB
  · cases o <;> rfl
  · cases o' with
    | none => exact Or.inl fun _ _ => rfl
    | some oc =>
        rcases oc with ⟨out, c_end⟩
        refine Or.inr fun k hok => ?_
        have hq := ramRunWithin_withQueryCount (maxT - c.time) c out c_end k hok
        dsimp [F]; omega

/-! ## 3. Deterministic glue segment `_exec` lemmas (Stage 1 & Stage 2) -/

section GlueExec

variable {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-! ### Shared layout arithmetic, register-disjointness, and segment micro-combinators -/

private theorem PrimLink2Layout.memFacts {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) :
    2 ≤ P.w ∧ 2 ^ 64 ≤ 2 ^ P.w ∧ 2 ≤ P.saveWords ∧ 4 * P.saveWords + 16 < P.bankSize ∧
    P.bankBase = P.bankSize ∧ P.ioOutBase = P.bankBase + P.bankSize ∧
    P.qSaveBase = P.ioOutBase + P.bankSize ∧ P.bSaveBase = P.qSaveBase + P.saveWords ∧
    P.x2SaveBase = P.bSaveBase + 2 ∧ P.saveBase = P.x2SaveBase + P.saveWords ∧
    P.abortOutBase = P.saveBase + P.saveWords ∧ P.memTop = P.abortOutBase + 2 ∧
    P.memTop < 2 ^ P.w := by
  have h64 : 2 ^ 64 ≤ 2 ^ P.w := Nat.pow_le_pow_right (by decide) hL.hw64
  have hSW : 2 ≤ P.saveWords := by dsimp [Link2Params.saveWords]; omega
  exact ⟨by have := hL.hw64; omega, h64, hSW, hL.hSaveLtBank,
    hL.hBankBaseEq.trans hL.hBankSzEq.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hL.hMemTopFits⟩

private theorem PrimLink2Layout.fits_le {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) {x : ℕ} (hx : x ≤ P.memTop) : Fits P.w x := by
  have hF := hL.memFacts; unfold Fits; omega

private theorem PrimLink2Layout.fits_small {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) {x : ℕ} (hx : x < 2 ^ 64) : Fits P.w x := by
  have hF := hL.memFacts; unfold Fits; omega

private theorem PrimLink2Layout.fits_nAns1 {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) : Fits P.w (P.nAns + 1) := by
  rw [hL.hNAnsEq]; have := hL.hnMax; unfold ramWireMax at this
  exact hL.fits_small (by omega)

private theorem nd_copy (r_R r_A : ℕ) :
    List.Nodup ([NativePhaseReloc.regOne, NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2,
      NativePhaseReloc.regTmp3, NativePhaseReloc.regCur] : List (Fin (linkRegs r_R (r_A + 2)))) := by
  simp [NativePhaseReloc.regOne, NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2,
    NativePhaseReloc.regTmp3, NativePhaseReloc.regCur, sysReg, Fin.ext_iff]

private theorem nd_zero (r_R r_A : ℕ) :
    List.Nodup ([NativePhaseReloc.regZero, NativePhaseReloc.regOne, NativePhaseReloc.regTmp1,
      NativePhaseReloc.regTmp2] : List (Fin (linkRegs r_R (r_A + 2)))) := by
  simp [NativePhaseReloc.regZero, NativePhaseReloc.regOne, NativePhaseReloc.regTmp1,
    NativePhaseReloc.regTmp2, sysReg, Fin.ext_iff]

private theorem nd_pb (r_R r_A : ℕ) :
    List.Nodup ([NativePhaseReloc.regOne, NativePhaseReloc.regAPtr, NativePhaseReloc.regCur,
      NativePhaseReloc.regTmp1] : List (Fin (linkRegs r_R (r_A + 2)))) := by
  simp [NativePhaseReloc.regOne, NativePhaseReloc.regAPtr, NativePhaseReloc.regCur,
    NativePhaseReloc.regTmp1, sysReg, Fin.ext_iff]

private theorem mkStreamAppendRegs {r_R r_A : ℕ}
    (rPtr rLen rDst rBit rZero rOne rW rCur rT1 rT2 rT3 : Fin (linkRegs r_R (r_A + 2)))
    (hMut : List.Nodup [rBit, rCur, rT1, rT2, rT3])
    (hDisj : ∀ x ∈ ([rPtr, rLen, rDst, rZero, rOne, rW] : List _),
      x ∉ ([rBit, rCur, rT1, rT2, rT3] : List _)) :
    StreamAppendRegs rPtr rLen rDst rBit rZero rOne rW rCur rT1 rT2 rT3 :=
  ⟨hMut, hDisj⟩

private theorem streamAppendRegs_qSave (r_R r_A : ℕ) :
    StreamAppendRegs (r := linkRegs r_R (r_A + 2))
      regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
  mkStreamAppendRegs _ _ _ _ _ _ _ _ _ _ _
    (by simp [NativePhaseReloc.regSrcB, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3, sysReg, Fin.ext_iff])
    (by intro x hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hy with h | h | h | h | h <;> ram_ne)

private theorem streamAppendRegs_postPre (r_R r_A : ℕ) :
    StreamAppendRegs (r := linkRegs r_R (r_A + 2))
      regPaused regALen regAOut regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
  mkStreamAppendRegs _ _ _ _ _ _ _ _ _ _ _
    (by simp [NativePhaseReloc.regSrcB, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3, sysReg, Fin.ext_iff])
    (by intro x hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hy with h | h | h | h | h <;> ram_ne)

private theorem streamAppendRegs_bitSlice (r_R r_A : ℕ) :
    StreamAppendRegs (r := linkRegs r_R (r_A + 2))
      regOutPtr regOutLen regAOut regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
  mkStreamAppendRegs _ _ _ _ _ _ _ _ _ _ _
    (by simp [NativePhaseReloc.regSrcB, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3, sysReg, Fin.ext_iff])
    (by intro x hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hy with h | h | h | h | h <;> ram_ne)

private theorem streamAppendRegs_finPrep (r_R r_A : ℕ)
    (rLen : Fin (linkRegs r_R (r_A + 2)))
    (hLenNot : rLen ∉ ([regOutLen, regCur, regTmp1, regTmp2, regTmp3] :
      List (Fin (linkRegs r_R (r_A + 2))))) :
    StreamAppendRegs (r := linkRegs r_R (r_A + 2))
      regOutPtr rLen regSrcB regOutLen regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
  mkStreamAppendRegs _ _ _ _ _ _ _ _ _ _ _
    (by simp [NativePhaseReloc.regOutLen, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3, sysReg, Fin.ext_iff])
    (by intro x hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h | h | h | h <;> ram_ne
        · exact hLenNot hy
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h | h | h | h <;> ram_ne
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h | h | h | h <;> ram_ne
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h | h | h | h <;> ram_ne
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h | h | h | h <;> ram_ne)

private theorem progAt_right {r : ℕ} {p a b : RAMProgram r} {off off' : ℕ}
    (h : ProgAt p off (a ++ b)) (hEq : off + a.length = off') : ProgAt p off' b :=
  hEq ▸ (ProgAt.split_append h).2

private theorem halt_exec_helper {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {p : RAMProgram (linkRegs R.r (r_A + 2))} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A) {rPtr rLen : Fin (linkRegs R.r (r_A + 2))} {out_R : List Bool}
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hp : p[c.pc]? = some (.halt rPtr rLen))
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs rPtr) (c.data.regs rLen) = out_R)
    (hEnd : c.data.regs rPtr + wordsFor P.w (c.data.regs rLen) ≤ P.memTop)
    (hTime : c.time + wordsFor P.w (c.data.regs rLen) + 1 ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = pure (some (out_R, c_end)) ∧
      c_end.queries = c.queries ∧
      c_end.time = c.time + wordsFor P.w (c.data.regs rLen) + 1 ∧
      c_end.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c_end.data = c.data := by
  let c_end : RAMCfg (linkRegs R.r (r_A + 2)) :=
    { c with
      time := c.time + 1 + wordsFor P.w (c.data.regs rLen)
      touched := c.touched ∪ Finset.Ico (c.data.regs rPtr) (c.data.regs rPtr + wordsFor P.w (c.data.regs rLen)) }
  have hFitH : Fits P.w (c.data.regs rPtr + wordsFor P.w (c.data.regs rLen)) := hL.fits_le hEnd
  refine ⟨c_end, ramExec_det_halt (spec := W) hp (by simp only [ramInstrPreCost]; omega)
    (by unfold ramStep; rw [hp]; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd hFitH h, hOutUnp])
    (by dsimp [c_end]; omega), rfl, by dsimp [c_end]; omega, ?_, rfl⟩
  dsimp [c_end]; ico_subset

/-- **Glue 1 (`bootAndPreInit1_exec`):** executes `constBootHeader ++ segPreInit1` (`0 → P.initRelocPC₁`)
from `ramLoad P.w (RAMSnapshot.empty _) bs` (`bs.length ≤ P.nIO`), setting up `PhaseRel` for
`R.initP`, zeroing bank 0 (`< P.bankBase`), and writing `packBits P.w P.dChBits` to `P.abortOutBase`. -/
theorem bootAndPreInit1_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {bs : List Bool} (hbs : bs.length ≤ P.nIO)
    {c₀ : RAMCfg (linkRegs R.r (r_A + 2))}
    (hLoadL : ramLoad P.w (RAMSnapshot.empty (linkRegs R.r (r_A + 2))) bs = some c₀)
    {c_R0 : RAMCfg R.r}
    (hLoadR : ramLoad P.w (RAMSnapshot.empty R.r) bs = some c_R0)
    (hTime : 10 * P.saveWords + 3 * P.wCh + 22 ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c₀ = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.initRelocPC₁ ∧
      c'.queries = 0 ∧
      c'.time ≤ 10 * P.saveWords + 3 * P.wCh + 22 ∧
      c'.touched ⊆ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs NativePhaseReloc.regW = P.w ∧
      c'.data.regs NativePhaseReloc.regPaused = 2 ∧
      c'.data.regs regAbortPtr = P.abortOutBase ∧
      c'.data.regs regAbortLen = P.dChBits.length ∧
      c'.data.regs NativePhaseReloc.regCap0 = min (P.caps₁ 0) (2 ^ P.w - 1) ∧
      (∀ j : Fin r_A, c'.data.regs (embA2 j) = 0) ∧
      (∀ a < P.bankBase, c'.data.mem a = 0) ∧
      unpackWords P.w c'.data.mem P.abortOutBase P.dChBits.length = P.dChBits := by
  intro p
  have hF := hL.memFacts
  obtain ⟨hc0_pc, hc0_t, hc0_q, hc0_regs, hc0_mem, hc0_tc⟩ := ramLoad_eq_fields hLoadL
  obtain ⟨_, _, _, hcR_regs, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  have hPackLen : (packBits P.w bs).length + 1 ≤ P.saveWords := by
    rw [packBits_length (by omega)]; have := wordsFor_mono P.w hbs; dsimp [Link2Params.saveWords]; omega
  obtain ⟨hBootP, hSegP, _⟩ := linkProg1_segments P R p_A
  obtain ⟨c₁, hs1, hpc1, hmem1, hq1, htc1, ht1, hc1_zero, hc1_one, hc1_cap0, hc1_cap1,
      hc1_cap2, hc1_cap3, hFr1⟩ :=
    constBootHeader_exec (spec := W) (w := P.w) (maxTime := maxTime) (by omega) hBootP c₀ hc0_pc
      (by rw [hc0_t]; clear * - hTime; omega)
  obtain ⟨hP_012, hP_zero⟩ := ProgAt.split_append hSegP
  obtain ⟨hP_01, hP_copy⟩ := ProgAt.split_append hP_012
  obtain ⟨hP_wc, hP_mid⟩ := ProgAt.split_append hP_01
  obtain ⟨c₂, hs2, hpc2, hmem2, hq2, htc2, ht2, hFr2⟩ :=
    writeConstWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2 (by ram_ne)
      (packBits P.w P.dChBits) P.abortOutBase 6 c₁ hP_wc
      (fun _ hv => packBits_mem_lt _ hv) (hL.fits_le (by have := hL.hwChLe; dsimp [Link2Params.wCh] at this; omega))
      hpc1 (by rw [hc0_t] at ht1; change c₁.time + 3 * P.wCh ≤ maxTime; clear * - ht1 hTime; omega)
  set baseM := 6 + 3 * P.wCh
  have ht2_bound : c₂.time ≤ baseM := by rw [hc0_t] at ht1; dsimp [baseM, Link2Params.wCh]; omega
  have hc2_zero : c₂.data.regs NativePhaseReloc.regZero = 0 :=
    (hFr2 _ (by ram_ne) (by ram_ne)).trans hc1_zero
  have hc2_one : c₂.data.regs NativePhaseReloc.regOne = 1 :=
    (hFr2 _ (by ram_ne) (by ram_ne)).trans hc1_one
  have hMem2At0 : c₂.data.mem 0 = bs.length := by
    rw [hmem2, writeWords_out _ P.abortOutBase _ 0 (Or.inl (by omega)), hmem1, hc0_mem]
    have h0 := writeWords_in (fun _ => 0) 0 (bs.length :: packBits P.w bs) 0 (by simp)
    simpa [RAMSnapshot.empty, RAMData.zero] using h0
  let midIs : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .const regAbortPtr P.abortOutBase, .const regAbortLen P.dChBits.length,
      .const NativePhaseReloc.regW P.w, .const NativePhaseReloc.regBank P.bankBase,
      .const NativePhaseReloc.regBankSz P.bankSize, .const NativePhaseReloc.regPaused 2,
      .load NativePhaseReloc.regTmp1 NativePhaseReloc.regZero,
      .const NativePhaseReloc.regTmp2 P.nIO,
      .branch (.lt NativePhaseReloc.regTmp2 NativePhaseReloc.regTmp1) (P.abortPC₁ R) ]
  have hMidP : ProgAt p baseM midIs := by simpa [baseM, midIs, Link2Params.wCh] using hP_mid
  have hMidOk : AutoLinkNativeRamExec.straightOk P.w midIs c₂.data := by
    refine ⟨hL.fits_le (by omega), hL.fits_small (by have := hL.hdCh; omega), Nat.lt_two_pow_self,
      hL.fits_le (by omega), hL.fits_le (by omega), hL.fits_small (by decide),
      hL.hNIOFits, ?_, trivial⟩
    change ¬ _ < _; ram_upd [regAbortPtr, regAbortLen]; rw [hc2_zero, hMem2At0]; omega
  let s9 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨baseM + midIs.length, straightData midIs c₂.data, c₂.time + midIs.length,
      c₂.queries, straightTouched midIs c₂.data c₂.touched⟩
  have esMid : ramExec (spec := W) P.w p maxTime c₂ = ramExec (spec := W) P.w p maxTime s9 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) hMidP
      (by dsimp [baseM, Link2Params.wCh]; exact hpc2) hMidOk (by dsimp [midIs]; clear * - ht2_bound hTime; omega)
  have hs9_mem : s9.data.mem = c₂.data.mem := straightData_mem_of_no_store midIs c₂.data rfl
  have hs9_tc : s9.touched = insert 0 c₂.touched := by
    dsimp only [s9, midIs, straightTouched]; ram_upd [regAbortPtr, regAbortLen]; rw [hc2_zero]
  have hs9_Fr : ∀ rg, rg ∉ ([regAbortPtr, regAbortLen, NativePhaseReloc.regW,
      NativePhaseReloc.regBank, NativePhaseReloc.regBankSz, NativePhaseReloc.regPaused,
      NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2] : List _) →
      s9.data.regs rg = c₂.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem midIs c₂.data rg (by simpa [midIs, AutoLinkNativeRamExec.straightWrittenRegs] using hrg)
  obtain ⟨c₃, hs_cp, hpc3, hmem3, hq3, htc3, ht3, hFr3⟩ :=
    copyWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regOne NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2
      NativePhaseReloc.regTmp3 NativePhaseReloc.regCur (nd_copy R.r r_A)
      0 P.bankBase P.saveWords (baseM + 9) (hL.fits_le (by omega)) (hL.fits_le (by omega))
      (Or.inl (by omega)) (by simpa [baseM, Link2Params.wCh, Nat.add_assoc] using hP_copy)
      s9 (by dsimp [s9, midIs]) (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]; exact hc2_one)
      (by dsimp [s9, midIs]; clear * - ht2_bound hTime; omega)
  obtain ⟨c₄, hs_zr, hpc4, hmem4, hq4, htc4, ht4, hFr4⟩ :=
    zeroWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regZero NativePhaseReloc.regOne NativePhaseReloc.regTmp1
      NativePhaseReloc.regTmp2 (nd_zero R.r r_A) 0 P.saveWords (baseM + 18)
      (hL.fits_le (by omega)) (by simpa [baseM, Link2Params.wCh, Nat.add_assoc] using hP_zero)
      c₃ (by omega)
      ((hFr3 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]; exact hc2_zero))
      ((hFr3 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]; exact hc2_one))
      (by dsimp [s9, midIs] at ht3; clear * - ht2_bound ht3 hTime; omega)
  have hKeep : ∀ rg, rg ≠ NativePhaseReloc.regTmp1 → rg ≠ NativePhaseReloc.regTmp2 →
      rg ≠ NativePhaseReloc.regTmp3 → rg ≠ NativePhaseReloc.regCur →
      c₄.data.regs rg = s9.data.regs rg := fun rg h1 h2 h3 h4 =>
    (hFr4 rg h1 h2).trans (hFr3 rg h1 h2 h3 h4)
  have hCaps : ∀ j : Fin 4, c₄.data.regs (capReg j) = c₁.data.regs (capReg j) := fun j => by
    rw [hKeep _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne),
      hs9_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen]),
      hFr2 _ (by ram_ne) (by ram_ne)]
  have hMem2 : ∀ a, a < P.abortOutBase → c₂.data.mem a = writeWords (fun _ => 0) 0 (bs.length :: packBits P.w bs) a := fun a ha => by
    rw [hmem2, writeWords_out _ P.abortOutBase _ a (Or.inl ha), hmem1, hc0_mem]; rfl
  refine ⟨c₄, hs1.trans (hs2.trans (esMid.trans (hs_cp.trans hs_zr))),
    by dsimp [baseM, Link2Params.initRelocPC₁] at hpc4 ⊢; omega,
    by rw [hq4, hq3]; dsimp [s9]; rw [hq2, hq1, hc0_q],
    by dsimp [s9, midIs] at ht3; clear * - ht2_bound ht3 ht4; omega,
    by
      have hwCh := hL.hwChLe; dsimp [Link2Params.wCh] at hwCh
      intro x hx; rw [htc4] at hx; rcases Finset.mem_union.1 hx with hx3 | hxZ
      · rw [htc3] at hx3; rcases Finset.mem_union.1 hx3 with hx3a | hxD
        · rcases Finset.mem_union.1 hx3a with hxS | hxS0
          · rw [hs9_tc] at hxS; rcases Finset.mem_insert.1 hxS with rfl | hx2
            · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
            · rcases Finset.mem_union.1 (htc2 hx2) with hx1 | hxAb
              · rw [htc1, hc0_tc] at hx1; simp only [RAMSnapshot.empty, Finset.empty_union, Finset.mem_range] at hx1
                exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩
              · rw [Finset.mem_Ico] at hxAb ⊢; omega
          · rw [Finset.mem_Ico] at hxS0 ⊢; omega
        · rw [Finset.mem_Ico] at hxD ⊢; omega
      · rw [Finset.mem_Ico] at hxZ ⊢; omega,
    ⟨(hKeep _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]; exact hc2_zero),
     (hKeep _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]; exact hc2_one),
     (hKeep _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]),
     (hKeep _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]),
     fun j => by
       rw [hCaps j]; fin_cases j
       · change Fits P.w (c₁.data.regs NativePhaseReloc.regCap0); rw [hc1_cap0]; exact fits_min_two_pow_sub_one P.w _
       · change Fits P.w (c₁.data.regs NativePhaseReloc.regCap1); rw [hc1_cap1]; exact fits_min_two_pow_sub_one P.w _
       · change Fits P.w (c₁.data.regs NativePhaseReloc.regCap2); rw [hc1_cap2]; exact fits_min_two_pow_sub_one P.w _
       · change Fits P.w (c₁.data.regs NativePhaseReloc.regCap3); rw [hc1_cap3]; exact fits_min_two_pow_sub_one P.w _,
     fun i => by
       rw [hKeep _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne),
         hs9_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen]),
         hFr2 _ (by ram_ne) (by ram_ne),
         hFr1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne),
         hc0_regs, hcR_regs]; rfl,
     fun a ha => by
       rw [hmem4]; dsimp only [zeroMemRange]; rw [ite_eq_right_iff.2 fun _ => by omega, hmem3]; dsimp only [copyMemRange]
       rw [hs9_mem]; by_cases haS : a < P.saveWords
       · rw [ite_eq_left_iff.2 fun h => absurd ⟨by omega, by omega⟩ h, Nat.add_sub_cancel_left, Nat.zero_add, hMem2 a (by omega), hcR_mem]; rfl
       · rw [ite_eq_right_iff.2 fun _ => by omega, hMem2 (P.bankBase + a) (by omega), hcR_mem,
           writeWords_out _ 0 _ (P.bankBase + a) (Or.inr (by simp; omega)),
           writeWords_out _ 0 _ a (Or.inr (by simp; omega))]; rfl⟩,
    (hKeep _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]),
    (hKeep _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]),
    (hKeep _ (by ram_ne [regAbortPtr]) (by ram_ne [regAbortPtr]) (by ram_ne [regAbortPtr]) (by ram_ne [regAbortPtr])).trans
      (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]),
    (hKeep _ (by ram_ne [regAbortLen]) (by ram_ne [regAbortLen]) (by ram_ne [regAbortLen]) (by ram_ne [regAbortLen])).trans
      (by dsimp [s9, midIs]; ram_upd [regAbortPtr, regAbortLen]),
    by change c₄.data.regs (capReg 0) = _; rw [hCaps 0]; exact hc1_cap0,
    fun j => by
      rw [hKeep _ (by ram_ne [embA2]) (by ram_ne [embA2]) (by ram_ne [embA2]) (by ram_ne [embA2]),
        hs9_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen, embA2]),
        hFr2 _ (by ram_ne [embA2]) (by ram_ne [embA2]),
        hFr1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne [embA2]),
        hc0_regs]; rfl,
    fun a ha => by
      rw [hmem4]; dsimp only [zeroMemRange]; by_cases hIn : 0 ≤ a ∧ a < 0 + P.saveWords
      · rw [ite_eq_left_iff.2 fun h => absurd hIn h]
      · rw [ite_eq_right_iff.2 fun h => absurd h hIn, hmem3]; dsimp only [copyMemRange]; rw [ite_eq_right_iff.2 fun _ => by omega, hs9_mem,
          hMem2 a (by omega), writeWords_out _ 0 _ a (Or.inr (by simp; omega))],
    by
      refine (unpackWords_congr (mem₂ := c₂.data.mem) P.w _ _ fun q _ => ?_).trans (by rw [hmem2]; exact unpackWords_writeWords_packBits (by omega) _ P.abortOutBase P.dChBits)
      rw [hmem4]; dsimp only [zeroMemRange]; rw [ite_eq_right_iff.2 fun _ => by omega, hmem3]; dsimp only [copyMemRange]
      rw [ite_eq_right_iff.2 fun _ => by omega, hs9_mem]⟩

/-- **Glue 2 (`segPostInit1_exec`):** executes `segPostInit1` (`P.postInitPC₁ R → P.advBasePC₁ R`)
in `2` steps, loading `regStage := P.qFuel₁`. -/
theorem segPostInit1_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.postInitPC₁ R)
    (hTime : c.time + 2 ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.advBasePC₁ R ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time = c.time + 2 ∧
      c'.data.regs NativePhaseReloc.regStage = P.qFuel₁ ∧
      ∀ rg, rg ≠ NativePhaseReloc.regStage → c'.data.regs rg = c.data.regs rg := by
  intro p
  obtain ⟨_, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
  have hEx := ramExec_straight_jump (spec := W) (w := P.w) (maxTime := maxTime)
    (is := [.const NativePhaseReloc.regStage P.qFuel₁]) (target := P.advBasePC₁ R)
    (by simpa [TransducerLink2.segPostInit1] using hSeg) hpc ⟨hL.hQFuelFits, trivial⟩ (by simp; omega)
  exact ⟨_, hEx, rfl, rfl, rfl, rfl, rfl, by ram_upd, fun rg hne => by
    dsimp only [straightData, RAMData.set]; exact Function.update_of_ne hne _ _⟩

/-- Unified execution core for `segQPre1_pos_exec` (`midOff = 13`) and `segQPre2_pos_exec` (`midOff = 7`). -/
private theorem segQPre_pos_exec_core {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {p : RAMProgram (linkRegs R.r (r_A + 2))} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A) {base midOff brTgt : ℕ}
    {snap_R : RAMSnapshot R.r} {qBits : List Bool} {c_R0 : RAMCfg R.r}
    (hqLen : qBits.length ≤ P.n) (hLoadR : ramLoad P.w snap_R qBits = some c_R0)
    (hHdr : ProgAt p base
      [ .branch (.eq NativePhaseReloc.regStage NativePhaseReloc.regZero) brTgt,
        .bin .sub NativePhaseReloc.regStage NativePhaseReloc.regStage NativePhaseReloc.regOne,
        .jump (base + midOff) ])
    (hCsts : ProgAt p (base + midOff)
      [ .const NativePhaseReloc.regOutPtr P.qSaveBase, .const NativePhaseReloc.regSrcB 0 ])
    (hStrQ : ProgAt p (base + midOff + 2)
      (streamAppendCode NativePhaseReloc.regAPtr NativePhaseReloc.regALen
        NativePhaseReloc.regOutPtr NativePhaseReloc.regSrcB NativePhaseReloc.regZero
        NativePhaseReloc.regOne NativePhaseReloc.regW NativePhaseReloc.regCur
        NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2 NativePhaseReloc.regTmp3 (base + midOff + 2)))
    (hLoadB : ProgAt p (base + midOff + 24)
      (ramLoadAtBankCode NativePhaseReloc.regAPtr NativePhaseReloc.regALen (base + midOff + 24)))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = base)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0) (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hBank : c.data.regs NativePhaseReloc.regBank = P.bankBase)
    (hBankSz : c.data.regs NativePhaseReloc.regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hStagePos : 0 < c.data.regs NativePhaseReloc.regStage)
    (hStageFit : Fits P.w (c.data.regs NativePhaseReloc.regStage))
    (hQUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regAPtr) (c.data.regs NativePhaseReloc.regALen) = qBits)
    (hQInBank0 : c.data.regs NativePhaseReloc.regAPtr + wordsFor P.w (c.data.regs NativePhaseReloc.regALen) ≤ P.bankBase)
    (hTime : c.time + (42 * qBits.length + 12) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = base + midOff + 49 ∧ c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * qBits.length + 12) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs NativePhaseReloc.regStage = c.data.regs NativePhaseReloc.regStage - 1 ∧
      unpackWords P.w c'.data.mem P.qSaveBase qBits.length = qBits ∧
      (∀ a < P.bankBase, c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase + P.saveWords ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [NativePhaseReloc.regStage, NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen,
          NativePhaseReloc.regSrcB, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  have hF := hL.memFacts
  have hALenEq : c.data.regs NativePhaseReloc.regALen = qBits.length :=
    (unpackWords_length (by omega) _ _ _).symm.trans (congrArg List.length hQUnp)
  let hdr2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .branch (.eq NativePhaseReloc.regStage NativePhaseReloc.regZero) brTgt,
      .bin .sub NativePhaseReloc.regStage NativePhaseReloc.regStage NativePhaseReloc.regOne ]
  let s3 : RAMCfg (linkRegs R.r (r_A + 2)) := ⟨base + midOff, straightData hdr2 c.data, c.time + 3, c.queries, c.touched⟩
  have eHdr : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s3 :=
    ramExec_straight_jump (spec := W) (w := P.w) (maxTime := maxTime) (is := hdr2) (target := base + midOff)
      hHdr hpc ⟨by change ¬ _ = _; rw [hZero]; omega, by dsimp [RAMBinOp.eval]; rw [hOne]; unfold Fits at hStageFit ⊢; omega, trivial⟩
      (by dsimp [hdr2]; omega)
  let csts2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .const NativePhaseReloc.regOutPtr P.qSaveBase, .const NativePhaseReloc.regSrcB 0 ]
  let s5 : RAMCfg (linkRegs R.r (r_A + 2)) := ⟨base + midOff + 2, straightData csts2 s3.data, s3.time + 2, s3.queries, s3.touched⟩
  have eCst : ramExec (spec := W) P.w p maxTime s3 = ramExec (spec := W) P.w p maxTime s5 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) hCsts rfl
      ⟨hL.fits_le (by omega), hL.fits_le (by omega), trivial⟩ (by dsimp [s3, csts2]; omega)
  have hs5_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regStage, NativePhaseReloc.regOutPtr, NativePhaseReloc.regSrcB] : List _) →
      s5.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    dsimp [s5, s3, hdr2, csts2, straightData, RAMData.set]
    rw [Function.update_of_ne hrg.2.2, Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]
  have hQWordsLt : wordsFor P.w qBits.length + 1 ≤ P.saveWords := by
    have := wordsFor_mono P.w (show qBits.length ≤ P.nIO by have := hL.hnIO_ge; omega)
    dsimp [Link2Params.saveWords]; omega
  have hFitQLen : Fits P.w qBits.length := by have h1 := hL.hNIOFits; have h2 := hL.hnIO_ge; unfold Fits at h1 ⊢; omega
  obtain ⟨c₆, eStr, hpc6, _, hmem6, hq6, htc6, ht6, hFr6⟩ :=
    streamAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by omega)
      (streamAppendRegs_qSave R.r r_A) hStrQ c.data.mem [] s5 rfl
      ((hs5_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne)).trans hZero)
      ((hs5_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne)).trans hOne)
      ((hs5_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne)).trans hW)
      (by dsimp [s5, csts2]; ram_upd) (by dsimp [s5, s3, hdr2, csts2, straightData, RAMData.set]; rw [packBits_nil, writeWords_nil])
      (by left; dsimp [s5, s3, hdr2, csts2]; ram_upd; rw [hALenEq] at hQInBank0 ⊢; omega)
      (by dsimp [s5, s3, hdr2, csts2]; ram_upd; rw [hALenEq]; exact hFitQLen)
      (by dsimp [s5, s3, hdr2, csts2]; ram_upd; rw [hALenEq] at hQInBank0 ⊢; exact hL.fits_le (by omega))
      (by dsimp [s5, s3, hdr2, csts2]; ram_upd; simp [hALenEq, hFitQLen])
      (by dsimp [s5, s3, hdr2, csts2]; ram_upd; simp only [Nat.zero_add, hALenEq]; exact hL.fits_le (by omega))
      (by dsimp [s5, s3, hdr2, csts2]; ram_upd; rw [hALenEq]; omega)
  have hc6_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regStage, NativePhaseReloc.regOutPtr,
      NativePhaseReloc.regSrcB, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
      NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List _) → c₆.data.regs rg = c.data.regs rg :=
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr6 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2⟩)).trans
        (hs5_Fr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.1, hrg.2.1, hrg.2.2.1⟩))
  have hc6_APtr : c₆.data.regs NativePhaseReloc.regAPtr = c.data.regs NativePhaseReloc.regAPtr :=
    hc6_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne)
  have hc6_ALen : c₆.data.regs NativePhaseReloc.regALen = qBits.length :=
    (hc6_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne)).trans hALenEq
  have hc6_Bank : c₆.data.regs NativePhaseReloc.regBank = P.bankBase :=
    (hc6_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne)).trans hBank
  have hUnpQ6 : unpackWords P.w c₆.data.mem (c₆.data.regs NativePhaseReloc.regAPtr) (c₆.data.regs NativePhaseReloc.regALen) = qBits := by
    rw [hc6_APtr, hc6_ALen, ← hALenEq, ← hQUnp]
    refine unpackWords_congr P.w _ _ fun q hq => ?_
    rw [hmem6, writeWords_out]; left; dsimp [s5, csts2]; ram_upd; omega
  have hSrcNotMut : ∀ x ∈ ([NativePhaseReloc.regSrcB, NativePhaseReloc.regOutLen, NativePhaseReloc.regCur,
      NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List (Fin (linkRegs R.r (r_A + 2)))),
      NativePhaseReloc.regAPtr ≠ x ∧ NativePhaseReloc.regALen ≠ x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by ram_ne, by ram_ne⟩
  have hS5_OP : s5.data.regs NativePhaseReloc.regOutPtr = P.qSaveBase := by dsimp [s5, csts2]; ram_upd
  have hS5_AP : s5.data.regs NativePhaseReloc.regAPtr = c.data.regs NativePhaseReloc.regAPtr := by dsimp [s5, s3, hdr2, csts2]; ram_upd
  have hS5_AL : s5.data.regs NativePhaseReloc.regALen = qBits.length := by dsimp [s5, s3, hdr2, csts2]; ram_upd; exact hALenEq
  obtain ⟨c₇, eLd, hpc7, hmem7, hq7, htc7, ht7, hFr7⟩ :=
    ramLoadAtBankCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regAPtr NativePhaseReloc.regALen (base + midOff + 24) (by omega) hSrcNotMut hLoadB c₆
      (by omega)
      ((hc6_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne)).trans hZero)
      ((hc6_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne)).trans hOne)
      ((hc6_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne)).trans hW)
      (by left; rw [hc6_APtr, hc6_ALen, hc6_Bank]; rw [hALenEq] at hQInBank0; omega)
      (by rw [hc6_ALen]; exact hFitQLen)
      (by rw [hc6_APtr, hc6_ALen]; rw [hALenEq] at hQInBank0; exact hL.fits_le (by omega))
      (by rw [hc6_Bank, hc6_ALen]; exact hL.fits_le (by omega))
      (by rw [hc6_ALen]; rw [hS5_AL] at ht6; dsimp [s5, s3] at ht6; omega)
  have hc7_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regStage, NativePhaseReloc.regOutPtr,
      NativePhaseReloc.regOutLen, NativePhaseReloc.regSrcB, NativePhaseReloc.regCur,
      NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List _) →
      c₇.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hFr7 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.2.1, hrg.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2⟩)).trans
      (hc6_Fr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.1, hrg.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2⟩))
  obtain ⟨_, _, _, hcR_regs, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  rw [hUnpQ6, hc6_Bank] at hmem7
  have hS5_Unp : unpackWords P.w s5.data.mem (s5.data.regs NativePhaseReloc.regAPtr) (s5.data.regs NativePhaseReloc.regALen) = qBits := by
    rw [hS5_AP, hS5_AL, ← hALenEq]; exact hQUnp
  rw [hS5_OP, hS5_Unp, List.nil_append] at hmem6
  refine ⟨c₇, eHdr.trans (eCst.trans (eStr.trans eLd)), by omega,
    by rw [hq7, hq6],
    by rw [hc6_ALen] at ht7; rw [hS5_AL] at ht6; dsimp [s5, s3] at ht6; omega,
    by
      rw [hc6_APtr, hc6_ALen, hc6_Bank] at htc7
      rw [hS5_AP, hS5_AL, hS5_OP] at htc6; rw [hALenEq] at hQInBank0
      intro x hx; rcases Finset.mem_union.1 (htc7 hx) with hx6 | hxB
      · rcases Finset.mem_union.1 hx6 with hx6' | hxA
        · rcases Finset.mem_insert.1 hx6' with rfl | hx6''
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
          · rcases Finset.mem_union.1 (htc6 hx6'') with hx5 | hxQ
            · rcases Finset.mem_union.1 hx5 with hx5' | hxA0
              · exact Finset.mem_union_left _ hx5'
              · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxA0; omega⟩)
            · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by simp only [List.length_nil, Nat.zero_add, Finset.mem_Ico] at hxQ; omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxA; omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxB; omega⟩),
    ⟨(hc7_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hZero,
     (hc7_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hOne,
     (hc7_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hBank,
     (hc7_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hBankSz,
     fun j => by
       rw [hc7_Fr (capReg j) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)]
       exact hCaps j,
     fun i => by
       rw [hc7_Fr (fR i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne),
         hRegsR i, hcR_regs i],
     fun a ha => by
       rw [hmem7, hcR_mem]; by_cases haL : a < (qBits.length :: packBits P.w qBits).length
       · have h1 := writeWords_in c₆.data.mem P.bankBase (qBits.length :: packBits P.w qBits) a haL
         have h2 := writeWords_in snap_R.data.mem 0 (qBits.length :: packBits P.w qBits) a haL
         rw [Nat.zero_add] at h2; exact h1.trans h2.symm
       · rw [writeWords_out _ P.bankBase _ (P.bankBase + a) (Or.inr (by omega)),
           writeWords_out _ 0 _ a (Or.inr (by omega)), hmem6,
           writeWords_out _ P.qSaveBase _ (P.bankBase + a) (Or.inl (by omega))]; exact hMemR a ha⟩,
    (hFr7 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans
      ((hFr6 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)).trans
        (by dsimp [s5, s3, hdr2, csts2]; ram_upd; rw [hOne])),
    by
      refine (unpackWords_congr (mem₂ := c₆.data.mem) P.w _ _ fun q _ => ?_).trans
        (by rw [hmem6]; exact unpackWords_writeWords_packBits (by omega) _ P.qSaveBase qBits)
      rw [hmem7, writeWords_out _ P.bankBase _ (P.qSaveBase + q) (Or.inr (by rw [List.length_cons, packBits_length (w := P.w) (by omega)]; omega))],
    fun a ha => by
      rw [hmem7, writeWords_out _ P.bankBase _ a (Or.inl ha), hmem6,
        writeWords_out _ P.qSaveBase _ a (Or.inl (by omega))],
    fun a ha => by
      rw [hmem7, writeWords_out _ P.bankBase _ a (Or.inr (by rw [List.length_cons, packBits_length (by omega)]; omega)),
        hmem6, writeWords_out _ P.qSaveBase _ a (Or.inr (by rw [packBits_length (by omega)]; omega))],
    hc7_Fr⟩

/-- **Glue 3 (`segQPre1_pos_exec`):** executes `segQPre1` (`P.qHandlerPC₁ R → P.preRelocPC₁ R`) when
`0 < c.data.regs regStage`, saving `qBits` at `P.qSaveBase` and loading `qBits` into bank 1 for
`R.handlePreP` in `≤ 42 * qBits.length + 12` steps. -/
theorem segQPre1_pos_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {qBits : List Bool} {c_R0 : RAMCfg R.r}
    (hqLen : qBits.length ≤ P.n)
    (hLoadR : ramLoad P.w snap_R qBits = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.qHandlerPC₁ R)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0)
    (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hBank : c.data.regs NativePhaseReloc.regBank = P.bankBase)
    (hBankSz : c.data.regs NativePhaseReloc.regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hStagePos : 0 < c.data.regs NativePhaseReloc.regStage)
    (hStageFit : Fits P.w (c.data.regs NativePhaseReloc.regStage))
    (hQUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regAPtr)
      (c.data.regs NativePhaseReloc.regALen) = qBits)
    (hQInBank0 : c.data.regs NativePhaseReloc.regAPtr +
      wordsFor P.w (c.data.regs NativePhaseReloc.regALen) ≤ P.bankBase)
    (hTime : c.time + (42 * qBits.length + 12) ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.preRelocPC₁ R ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * qBits.length + 12) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs NativePhaseReloc.regStage = c.data.regs NativePhaseReloc.regStage - 1 ∧
      unpackWords P.w c'.data.mem P.qSaveBase qBits.length = qBits ∧
      (∀ a < P.bankBase, c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase + P.saveWords ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [NativePhaseReloc.regStage, NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen,
          NativePhaseReloc.regSrcB, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p
  obtain ⟨_, _, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
  obtain ⟨hS01234, hP_loadB⟩ := ProgAt.split_append hSeg
  obtain ⟨hS0123, hP_strQ⟩ := ProgAt.split_append hS01234
  obtain ⟨hS012, hP_csts⟩ := ProgAt.split_append hS0123
  obtain ⟨hS01, _⟩ := ProgAt.split_append hS012
  obtain ⟨hP_hdr, _⟩ := ProgAt.split_append hS01
  obtain ⟨_, hCsts2⟩ := ProgAt.split_append (s₁ := [.jump (P.chDoneRelocPC₁ R)]) (by simpa [Nat.add_assoc] using hP_csts)
  exact segQPre_pos_exec_core (W := W) (maxTime := maxTime) hL (midOff := 13) hqLen hLoadR hP_hdr
    (by simpa [Nat.add_assoc] using hCsts2) (by simpa [Nat.add_assoc] using hP_strQ)
    (by simpa [Nat.add_assoc] using hP_loadB) c hpc hZero hOne hW hBank hBankSz hCaps hRegsR hMemR
    hStagePos hStageFit hQUnp hQInBank0 hTime

/-- Shared helper: execute `.jump (advDispBasePC advBase p_A)` followed by `binTreeAux` return
dispatch inside `compileAdvUnit`, landing at `advBase + pc_k + 1` in `≤ 2 * P.w + 3` steps. -/
private theorem dispatchReturn_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {p : RAMProgram (linkRegs R.r (r_A + 2))} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {advBase qH hH faultPC k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hUnit : ProgAt p advBase
      (compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBase qH hH faultPC p_A))
    (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hJump : p[c.pc]? = some (.jump (advDispBasePC advBase p_A)))
    (hRet : c.data.regs NativePhaseReloc.regRetIdx = k)
    (hTime : c.time + (2 * P.w + 3) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = advBase + pc_k + 1 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + (2 * P.w + 3) ∧
      c'.data.regs (embA2 outLen_k) = c.data.regs NativePhaseReloc.regSrcB ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ≠ NativePhaseReloc.regTmp1 → rg ≠ embA2 outLen_k → c'.data.regs rg = c.data.regs rg := by
  let qSites := advQuerySitesAux 0 p_A
  let leaves := advDispLeaves (embA2 (r_R := R.r)) advBase qSites
  have hTree : ProgAt p (advDispBasePC advBase p_A)
      (binTreeAux NativePhaseReloc.regRetIdx NativePhaseReloc.regTmp1 NativePhaseReloc.regSrcB
        (advDispFuel qSites.length) 0 (advDispBasePC advBase p_A) leaves) :=
    progAt_right hUnit (by
      simp only [List.length_append, TransducerLink2.compileAdvBodyAux_length,
        TransducerLink2.compileQueryStubsAux_length, TransducerLink2.compileHaltStubs_length, advDispBasePC]
      omega)
  let c₁ := RAMCfg.mk (advDispBasePC advBase p_A) c.data (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c₁ :=
    exec_jump (spec := W) (maxTime := maxTime) c hJump (by omega)
  have hFuelLe := hL.hDispFuelLe
  obtain ⟨c₂, hs1, hpc2, hmem2, hq2, htc2, ht2, hout2, hFr2⟩ :=
    binTreeAux_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regRetIdx NativePhaseReloc.regTmp1 NativePhaseReloc.regSrcB
      (by ram_ne) (by ram_ne) (advDispFuel qSites.length) 0 (advDispBasePC advBase p_A) leaves k
      (by simp [leaves, advDispLeaves, qSites, hkLt])
      (by simp only [leaves, advDispLeaves, List.length_map]; exact le_two_pow_advDispFuel _)
      (by simp only [Nat.zero_add, leaves, advDispLeaves, List.length_map]
          exact lt_of_le_of_lt (advQuerySitesAux_length_le 0 p_A) hL.hPLenFits)
      hTree c₁ rfl (by simp [c₁, hRet]) (by dsimp [c₁, qSites]; omega)
  have hSiteEq : qSites[k]'hkLt = (pc_k, ptr_k, len_k, outR_k, outLen_k) :=
    Option.some.inj ((List.getElem?_eq_getElem hkLt).symm.trans hSite)
  have hLeafEq : leaves[k]'(by simp [leaves, advDispLeaves, qSites, hkLt]) = (embA2 outLen_k, advBase + pc_k + 1) := by simp [leaves, advDispLeaves, hSiteEq]
  rw [hLeafEq] at hpc2 hout2 hFr2
  exact ⟨c₂, hs0.trans hs1, hpc2, hmem2, hq2, htc2, by dsimp [c₁, qSites] at ht2; omega, hout2, hFr2⟩

/-- **Glue 4 (`segPostPre1_pause_exec`):** executes `segPostPre1` on a paused output
`true :: chBits` (`P.postPrePC₁ R → halt`), word-shifting `chBits` into `P.ioOutBase`, setting
`regPaused := 1`, saving `[0, P.saveWords)` to `P.saveBase`, and halting with `chBits` in
`≤ 17 * (nw / 2) + 6 * P.saveWords + nw + 29` steps. -/
theorem segPostPre1_pause_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {chBits : List Bool}
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.postPrePC₁ R)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0)
    (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hFitOutLen : Fits P.w (c.data.regs NativePhaseReloc.regOutLen))
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regOutPtr)
      (c.data.regs NativePhaseReloc.regOutLen) = true :: chBits)
    (hOutRange : P.bankBase ≤ c.data.regs NativePhaseReloc.regOutPtr ∧
      c.data.regs NativePhaseReloc.regOutPtr +
        wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) ≤ P.ioOutBase)
    (hWordsFit : ∀ q < wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen),
      c.data.mem (c.data.regs NativePhaseReloc.regOutPtr + q) < 2 ^ P.w)
    (hTime : c.time + (17 * (wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) / 2) +
      6 * P.saveWords + wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) + 29) ≤ maxTime) :
    let p := linkProg1 P R p_A
    let nw := wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen)
    ∃ (c_end : RAMCfg (linkRegs R.r (r_A + 2))) (m_mid : ℕ → ℕ),
      ramExec (spec := W) P.w p maxTime c = pure (some (chBits, c_end)) ∧
      c_end.queries = c.queries ∧
      c_end.time ≤ c.time + (17 * (nw / 2) + 6 * P.saveWords + nw + 29) ∧
      c_end.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c_end.data.regs NativePhaseReloc.regPaused = 1 ∧
      c_end.data.mem = copyMemRange m_mid 0 P.saveBase P.saveWords ∧
      (∀ a < P.ioOutBase, m_mid a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → m_mid a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [NativePhaseReloc.regSrcB, NativePhaseReloc.regTmp3, NativePhaseReloc.regCur,
          NativePhaseReloc.regTmp1, NativePhaseReloc.regStage, NativePhaseReloc.regPaused,
          NativePhaseReloc.regOutLen, NativePhaseReloc.regTmp2] →
        c_end.data.regs rg = c.data.regs rg := by
  intro p nw
  have hF := hL.memFacts
  have hOutLenEq : c.data.regs NativePhaseReloc.regOutLen = chBits.length + 1 :=
    (unpackWords_length (w := P.w) (by omega) _ _ _).symm.trans (by rw [hOutUnp, List.length_cons])
  obtain ⟨hOutPos, hBit0, _⟩ := unpackWords_head_of_decode_bool hF.1 c.data.mem
    (c.data.regs NativePhaseReloc.regOutPtr) (c.data.regs NativePhaseReloc.regOutLen) (by rw [hOutUnp]; rfl)
  have hAnd1 : c.data.mem (c.data.regs NativePhaseReloc.regOutPtr) &&& 1 = 1 := by
    rw [← TransducerLink2.testBit_zero_eq_and_one, hBit0]; rfl
  obtain ⟨_, _, _, _, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
  set base := P.postPrePC₁ R
  obtain ⟨hS0_9, _⟩ := ProgAt.split_append hSeg
  obtain ⟨hS0_8, _⟩ := ProgAt.split_append hS0_9
  obtain ⟨hS0_7, _⟩ := ProgAt.split_append hS0_8
  obtain ⟨hS0_6, _⟩ := ProgAt.split_append hS0_7
  obtain ⟨hS0_5, _⟩ := ProgAt.split_append hS0_6
  obtain ⟨hS0_4, _⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, hTailHalt⟩ := ProgAt.split_append hS0_4
  obtain ⟨hS0_2, hCopy0⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, hConstP0⟩ := ProgAt.split_append hS0_2
  obtain ⟨hHdr, hShift0⟩ := ProgAt.split_append hS0_1
  let hdrIs : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .branch (.eq NativePhaseReloc.regOutLen NativePhaseReloc.regZero) (base + 51),
      .load NativePhaseReloc.regTmp1 NativePhaseReloc.regOutPtr,
      .bin .and NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp1 NativePhaseReloc.regOne,
      .branch (.eq NativePhaseReloc.regTmp1 NativePhaseReloc.regZero) (base + 51) ]
  let s4 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨base + 4, straightData hdrIs c.data, c.time + 4, c.queries, straightTouched hdrIs c.data c.touched⟩
  have eHdr : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s4 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := hdrIs) hHdr hpc
      ⟨by change _ ≠ _; rw [hOutLenEq, hZero]; omega,
       by ram_upd; rw [hOne, hAnd1]; exact hL.fits_small (by decide),
       by change _ ≠ _; ram_upd; rw [hOne, hAnd1, hZero]; decide,
       trivial⟩ (by dsimp [hdrIs]; clear * - hTime; omega)
  have hs4_mem : s4.data.mem = c.data.mem := straightData_mem_of_no_store hdrIs c.data rfl
  have hs4_tc : s4.touched = insert (c.data.regs NativePhaseReloc.regOutPtr) c.touched := by
    dsimp [s4, hdrIs, straightTouched]
  have hs4_Fr : ∀ rg, rg ≠ NativePhaseReloc.regTmp1 → s4.data.regs rg = c.data.regs rg := fun rg hne =>
    straightData_regs_of_not_mem hdrIs c.data rg (by simpa [hdrIs, AutoLinkNativeRamExec.straightWrittenRegs] using hne)
  obtain ⟨c₁, esh, hpc1, hc1_Stg, hc1_SB, hc1_unp, hc1_memOut, hq1, htc1, ht1, hFr1⟩ :=
    wordShiftRight1Code_exec (spec := W) (w := P.w) (maxTime := maxTime) hF.1 (by simpa [base] using hShift0)
      s4 rfl ((hs4_Fr _ (by ram_ne)).trans hZero) ((hs4_Fr _ (by ram_ne)).trans hOne) ((hs4_Fr _ (by ram_ne)).trans hW)
      (by rw [hs4_Fr _ (by ram_ne)]; exact hOutPos) (by rw [hs4_Fr _ (by ram_ne)]; exact hFitOutLen)
      (by rw [hs4_mem, hs4_Fr _ (by ram_ne), hs4_Fr _ (by ram_ne)]; exact hWordsFit)
      (by rw [hs4_Fr _ (by ram_ne), hs4_Fr _ (by ram_ne)]; exact hOutRange.2)
      (by rw [hs4_Fr _ (by ram_ne)]; exact hL.fits_le (by have := hOutRange.1; have := hOutRange.2; omega))
      (by rw [hs4_Fr _ (by ram_ne)]; dsimp [s4, nw] at hTime ⊢; clear * - hTime; omega)
  rw [hs4_Fr _ (by ram_ne), hs4_Fr _ (by ram_ne)] at hc1_unp htc1
  rw [hs4_mem] at hc1_unp
  rw [hs4_Fr _ (by ram_ne)] at hc1_SB ht1 hc1_memOut
  let c₂ : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨base + 41, c₁.data.set NativePhaseReloc.regPaused 1, c₁.time + 1, c₁.queries, c₁.touched⟩
  have ec2 : ramExec (spec := W) P.w p maxTime c₁ = ramExec (spec := W) P.w p maxTime c₂ := by
    have h0 := exec_const (spec := W) (w := P.w) (maxTime := maxTime) c₁
      (by rw [hpc1]; simpa [base, Nat.add_assoc] using hConstP0 0 (by simp))
      (hL.fits_small (by decide)) (by dsimp [s4, nw] at ht1 hTime; clear * - ht1 hTime; omega)
    simpa [c₂, hpc1] using h0
  obtain ⟨c₃, ecp, hpc3, hmem3, hq3, htc3, ht3, hFr3⟩ :=
    copyWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regOne NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2
      NativePhaseReloc.regTmp3 NativePhaseReloc.regCur (nd_copy R.r r_A)
      0 P.saveBase P.saveWords (base + 41) (hL.fits_le (by omega)) (hL.fits_le (by omega))
      (Or.inl (by omega)) (by simpa [base, Nat.add_assoc] using hCopy0) c₂ rfl
      (by dsimp only [c₂, RAMData.set]; rw [Function.update_of_ne (by ram_ne)]; exact (hFr1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans ((hs4_Fr _ (by ram_ne)).trans hOne))
      (by dsimp [c₂, s4, nw] at ht1 hTime ⊢; clear * - ht1 hTime; omega)
  have hc3_Stg : c₃.data.regs NativePhaseReloc.regStage = P.ioOutBase :=
    (hFr3 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp only [c₂, RAMData.set]; rw [Function.update_of_ne (by ram_ne)]; exact hc1_Stg)
  have hc3_SB : c₃.data.regs NativePhaseReloc.regSrcB = chBits.length :=
    (hFr3 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp only [c₂, RAMData.set]; rw [Function.update_of_ne (by ram_ne)]; rw [hc1_SB, hOutLenEq]; omega)
  have hChWordsLe : wordsFor P.w chBits.length ≤ nw := wordsFor_mono P.w (by rw [hOutLenEq]; omega)
  have hc3_unp : unpackWords P.w c₃.data.mem (c₃.data.regs NativePhaseReloc.regStage) (c₃.data.regs NativePhaseReloc.regSrcB) = chBits := by
    rw [hc3_Stg, hc3_SB]
    refine (unpackWords_congr (mem₂ := c₁.data.mem) P.w _ _ fun q hq => ?_).trans (by
      rw [show chBits.length = c.data.regs NativePhaseReloc.regOutLen - 1 by omega, hc1_unp, hOutUnp]; rfl)
    rw [hmem3]; dsimp only [copyMemRange, c₂]; rw [ite_eq_right_iff.2 fun _ => by omega]; rfl
  obtain ⟨c_end, eHalt, hqE, htE, htcE, hdataE⟩ :=
    halt_exec_helper (W := W) (maxTime := maxTime) hL c₃
      (by rw [hpc3]; simpa [base, Nat.add_assoc] using hTailHalt 0 (by simp))
      hc3_unp (by rw [hc3_Stg, hc3_SB]; have := hOutRange.1; have := hOutRange.2; omega)
      (by rw [hc3_SB]; dsimp [c₂, s4, nw] at ht1 ht3 hTime ⊢; clear * - ht1 ht3 hChWordsLe hTime; omega)
  refine ⟨c_end, c₁.data.mem, eHdr.trans (esh.trans (ec2.trans (ecp.trans eHalt))),
    by rw [hqE, hq3, hq1],
    by rw [htE, hc3_SB]; dsimp [c₂, s4, nw] at ht1 ht3 ⊢; clear * - ht1 ht3 hChWordsLe; omega,
    by
      intro x hx; rcases Finset.mem_union.1 (htcE hx) with hx3 | hxH
      · rw [htc3] at hx3; rcases Finset.mem_union.1 hx3 with hx3a | hxD
        · rcases Finset.mem_union.1 hx3a with hx1 | hxS
          · rcases Finset.mem_union.1 (htc1 hx1) with hx4 | hxIO
            · rcases Finset.mem_union.1 hx4 with hx4' | hxR
              · rw [hs4_tc] at hx4'; rcases Finset.mem_insert.1 hx4' with rfl | hxC
                · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by have := hOutRange.2; omega⟩)
                · exact Finset.mem_union_left _ hxC
              · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxR; have := hOutRange.2; omega⟩)
            · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxIO; have := hOutRange.1; have := hOutRange.2; omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxS; omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxD; omega⟩)
      · exact Finset.mem_union_right _ hxH,
    by rw [hdataE]; exact (hFr3 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans (by dsimp only [c₂, RAMData.set]; rw [Function.update_self]),
    by rw [hdataE, hmem3]; rfl,
    fun a ha => by rw [hc1_memOut a (Or.inl ha), hs4_mem],
    fun a ha => by rw [hc1_memOut a (Or.inr (by have := hOutRange.1; have := hOutRange.2; omega)), hs4_mem],
    fun rg hrg => by
      rw [hdataE]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rw [hFr3 rg hrg.2.2.2.1 hrg.2.2.2.2.2.2.2 hrg.2.1 hrg.2.2.1]
      dsimp [c₂, RAMData.set]; rw [Function.update_of_ne hrg.2.2.2.2.2.1]
      exact (hFr1 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hrg)).trans (hs4_Fr rg hrg.2.2.2.1)⟩

/-- Unified response-length clamp helper covering both `segPostPre1` (`withTag = true`, `11` steps)
and `segPostRes2`/`segPostPost2` (`withTag = false`, `8` steps). -/
private theorem clampResp_exec_core {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {p : RAMProgram (linkRegs R.r (r_A + 2))} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A) (withTag : Bool) {base packPC : ℕ} {respBits : List Bool}
    (hClamp : ProgAt p base
      [ .const NativePhaseReloc.regTmp1 (if withTag then P.nAns + 1 else P.nAns),
        .branch (.lt NativePhaseReloc.regTmp1 NativePhaseReloc.regOutLen) (base + 3),
        .jump packPC ])
    (hWC : ProgAt p (base + 3)
      (writeConstWordsCode NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2
        P.ioOutBase (packBits P.w (if withTag then false :: P.dAnsBits else P.dAnsBits))))
    (hSet : ProgAt p (base + 3 + 3 * (if withTag then P.wAns1 else P.wAns2))
      [ .const NativePhaseReloc.regOutPtr P.ioOutBase,
        .const NativePhaseReloc.regOutLen (if withTag then P.dAnsBits.length + 1 else P.dAnsBits.length) ])
    (hPackEq : packPC = base + 5 + 3 * (if withTag then P.wAns1 else P.wAns2))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = base)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regOutPtr)
      (c.data.regs NativePhaseReloc.regOutLen) = if withTag then false :: respBits else respBits)
    (hOutRange : P.bankBase ≤ c.data.regs NativePhaseReloc.regOutPtr ∧
      c.data.regs NativePhaseReloc.regOutPtr +
        wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) ≤ P.ioOutBase)
    (hTime : c.time + 8 ≤ maxTime) :
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c_pk : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c_pk ∧
      c_pk.pc = packPC ∧ c_pk.queries = c.queries ∧ c_pk.time ≤ c.time + 8 ∧
      c_pk.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c_pk.data.regs NativePhaseReloc.regOutLen = (if withTag then effResp.length + 1 else effResp.length) ∧
      unpackWords P.w c_pk.data.mem (c_pk.data.regs NativePhaseReloc.regOutPtr)
        (c_pk.data.regs NativePhaseReloc.regOutLen) = (if withTag then false :: effResp else effResp) ∧
      P.bankBase ≤ c_pk.data.regs NativePhaseReloc.regOutPtr ∧
      c_pk.data.regs NativePhaseReloc.regOutPtr +
        wordsFor P.w (c_pk.data.regs NativePhaseReloc.regOutLen) ≤ P.qSaveBase ∧
      (∀ a < P.ioOutBase, c_pk.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c_pk.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen,
          NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2] →
        c_pk.data.regs rg = c.data.regs rg := by
  intro effResp
  have hF := hL.memFacts
  have hOutLenEq : c.data.regs NativePhaseReloc.regOutLen = if withTag then respBits.length + 1 else respBits.length := by
    have h := (unpackWords_length (by omega) c.data.mem (c.data.regs NativePhaseReloc.regOutPtr)
      (c.data.regs NativePhaseReloc.regOutLen)).symm.trans (congrArg List.length hOutUnp)
    cases withTag <;> simpa using h
  have hFitCap : Fits P.w (if withTag then P.nAns + 1 else P.nAns) := by
    have h1 := hL.fits_nAns1; cases withTag <;> (unfold Fits at h1 ⊢; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  by_cases hShort : respBits.length ≤ P.n
  · have hEff : effResp = respBits := ite_eq_left_iff.2 fun h => absurd hShort h
    let pre2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
      [ .const NativePhaseReloc.regTmp1 (if withTag then P.nAns + 1 else P.nAns),
        .branch (.lt NativePhaseReloc.regTmp1 NativePhaseReloc.regOutLen) (base + 3) ]
    have hEx := ramExec_straight_jump (spec := W) (w := P.w) (maxTime := maxTime) (is := pre2) (target := packPC)
      hClamp hpc ⟨hFitCap, by
        change ¬ _ < _; ram_upd; rw [hOutLenEq, hL.hNAnsEq]
        cases withTag <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega), trivial⟩ (by dsimp [pre2]; omega)
    refine ⟨_, hEx, rfl, rfl, by dsimp [pre2]; omega, Finset.subset_union_left,
      by dsimp [pre2]; ram_upd; rw [hOutLenEq, hEff],
      by dsimp [pre2]; ram_upd; rw [hEff]; exact hOutUnp,
      by dsimp [pre2]; ram_upd; exact hOutRange.1,
      by dsimp [pre2]; ram_upd; have := hOutRange.2; omega,
      fun _ _ => rfl, fun _ _ => rfl,
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        dsimp [pre2, straightData, RAMData.set]; exact Function.update_of_ne hrg.2.2.1 _ _⟩
  · have hEff : effResp = P.dAnsBits := ite_eq_right_iff.2 fun h => absurd h hShort
    obtain ⟨hPre2, _⟩ := ProgAt.split_append (s₁ :=
      [ .const NativePhaseReloc.regTmp1 (if withTag then P.nAns + 1 else P.nAns),
        .branch (.lt NativePhaseReloc.regTmp1 NativePhaseReloc.regOutLen) (base + 3) ]) hClamp
    let s2 : RAMCfg (linkRegs R.r (r_A + 2)) :=
      ⟨base + 3, straightData [.const NativePhaseReloc.regTmp1 (if withTag then P.nAns + 1 else P.nAns)] c.data,
        c.time + 2, c.queries, c.touched⟩
    have eBr : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s2 :=
      ramExec_straight_branch_true (spec := W) (w := P.w) (maxTime := maxTime)
        (is := [.const NativePhaseReloc.regTmp1 (if withTag then P.nAns + 1 else P.nAns)]) hPre2 hpc
        ⟨hFitCap, trivial⟩ (by
          change _ < _; ram_upd; rw [hOutLenEq, hL.hNAnsEq]
          cases withTag <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)) (by dsimp only [List.length]; omega)
    have hwAnsLe : (packBits P.w (if withTag then false :: P.dAnsBits else P.dAnsBits)).length ≤ 1 := by
      cases withTag
      · simpa [Link2Params.wAns2] using hL.hwAns2Le
      · simpa [Link2Params.wAns1] using (le_of_eq hL.hwAns1Eq)
    have hwAnsEq : (packBits P.w (if withTag then false :: P.dAnsBits else P.dAnsBits)).length =
        if withTag then P.wAns1 else P.wAns2 := by cases withTag <;> rfl
    obtain ⟨s3, ewc, hpc3, hmem3, hq3, htc3, ht3, hFr3⟩ :=
      writeConstWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
        NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2 (by ram_ne)
        (packBits P.w (if withTag then false :: P.dAnsBits else P.dAnsBits)) P.ioOutBase (base + 3) s2
        hWC (fun _ hv => packBits_mem_lt _ hv) (hL.fits_le (by omega)) rfl (by dsimp [s2]; omega)
    let set2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
      [ .const NativePhaseReloc.regOutPtr P.ioOutBase,
        .const NativePhaseReloc.regOutLen (if withTag then P.dAnsBits.length + 1 else P.dAnsBits.length) ]
    have hSetOk : AutoLinkNativeRamExec.straightOk P.w set2 s3.data :=
      ⟨hL.fits_le (by omega), hL.fits_small (by have := hL.hdAns; cases withTag <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)), trivial⟩
    have eSet := ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) hSet (by rw [← hwAnsEq]; exact hpc3) hSetOk
      (by dsimp [set2]; rw [ht3]; dsimp [s2]; omega)
    refine ⟨_, eBr.trans (ewc.trans eSet), by dsimp [set2]; omega, hq3,
      by dsimp [set2]; rw [ht3]; dsimp [s2]; omega,
      by
        intro x hx; rcases Finset.mem_union.1 (htc3 hx) with hx2 | hxW
        · exact Finset.mem_union_left _ hx2
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxW; omega⟩),
      by dsimp [set2]; ram_upd; rw [hEff],
      by
        dsimp [set2]; ram_upd; rw [hEff, hmem3]
        have hlenEq : (if withTag then P.dAnsBits.length + 1 else P.dAnsBits.length) =
            (if withTag then false :: P.dAnsBits else P.dAnsBits).length := by cases withTag <;> simp
        rw [hlenEq]; exact unpackWords_writeWords_packBits (w := P.w) (by omega) _ P.ioOutBase _,
      by dsimp [set2]; ram_upd; omega,
      by
        dsimp [set2]; ram_upd
        have hwf1 : wordsFor P.w (if withTag then P.dAnsBits.length + 1 else P.dAnsBits.length) ≤ 1 :=
          wordsFor_le_one_of_le (by omega) (by have h1 := hL.hdAns; have h2 := hL.hw64; cases withTag <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega))
        omega,
      fun a ha => by dsimp [set2, straightData, RAMData.set]; rw [hmem3, writeWords_out _ P.ioOutBase _ a (Or.inl ha)]; rfl,
      fun a ha => by dsimp [set2, straightData, RAMData.set]; rw [hmem3, writeWords_out _ P.ioOutBase _ a (Or.inr (by omega))]; rfl,
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        dsimp [set2, straightData, RAMData.set]
        rw [Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1, hFr3 rg hrg.2.2.1 hrg.2.2.2]
        dsimp [s2, straightData, RAMData.set]; exact Function.update_of_ne hrg.2.2.1 _ _⟩

/-- **Glue 5 (`segPostPre1_cont_exec`):** executes `segPostPre1` + `compileAdvUnit` return dispatch
on a continue output `false :: respBits` (`P.postPrePC₁ R → P.advBasePC₁ R + pc_k + 1`), clamping
`respBits` to `P.dAnsBits` iff `respBits.length > P.n`, packing `qBits ++ effResp` at `regAOut` in
bank 0, restoring `regPaused = 2`, setting `embA2 outLen_k = (qBits ++ effResp).length`, and
finishing in `≤ 42 * P.n + 2 * P.w + 25` steps. -/
theorem segPostPre1_cont_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {qBits respBits : List Bool}
    {k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hqLen : qBits.length ≤ P.n)
    (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.postPrePC₁ R)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0)
    (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hALen : c.data.regs NativePhaseReloc.regALen = qBits.length)
    (hRet : c.data.regs NativePhaseReloc.regRetIdx = k)
    (hQSave : unpackWords P.w c.data.mem P.qSaveBase qBits.length = qBits)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regOutPtr)
      (c.data.regs NativePhaseReloc.regOutLen) = false :: respBits)
    (hOutRange : P.bankBase ≤ c.data.regs NativePhaseReloc.regOutPtr ∧
      c.data.regs NativePhaseReloc.regOutPtr +
        wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) ≤ P.ioOutBase)
    (_hFitOutPtrWord : Fits P.w (c.data.mem (c.data.regs NativePhaseReloc.regOutPtr)))
    (hAOutBank0 : c.data.regs NativePhaseReloc.regAOut +
      wordsFor P.w (qBits.length + (if respBits.length ≤ P.n then respBits else P.dAnsBits).length) ≤
        P.bankBase)
    (hTime : c.time + (42 * P.n + 2 * P.w + 25) ≤ maxTime) :
    let p := linkProg1 P R p_A
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.advBasePC₁ R + pc_k + 1 ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * P.n + 2 * P.w + 25) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c'.data.regs NativePhaseReloc.regPaused = 2 ∧
      c'.data.regs (embA2 outLen_k) = (qBits ++ effResp).length ∧
      (∀ a < P.bankBase,
        c'.data.mem a =
          writeWords c.data.mem (c.data.regs NativePhaseReloc.regAOut)
            (packBits P.w (qBits ++ effResp)) a) ∧
      (∀ a, P.bankBase ≤ a → a < P.ioOutBase → c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [embA2 outLen_k, NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen,
          NativePhaseReloc.regPaused, NativePhaseReloc.regSrcB, NativePhaseReloc.regCur,
          NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p effResp
  have hF := hL.memFacts
  have hEffLen : effResp.length ≤ P.n := by
    dsimp [effResp]; split_ifs with hle; exact hle
    have := hL.hdAns; have := hL.hnMin; unfold ramWireMin at this; omega
  have hOutLenEq : c.data.regs NativePhaseReloc.regOutLen = respBits.length + 1 :=
    (unpackWords_length (w := P.w) (by omega) _ _ _).symm.trans (by rw [hOutUnp, List.length_cons])
  obtain ⟨_, hBit0, _⟩ := unpackWords_head_of_decode_bool hF.1 c.data.mem
    (c.data.regs NativePhaseReloc.regOutPtr) (c.data.regs NativePhaseReloc.regOutLen) (by rw [hOutUnp]; rfl)
  have hAnd0 : c.data.mem (c.data.regs NativePhaseReloc.regOutPtr) &&& 1 = 0 := by
    rw [← TransducerLink2.testBit_zero_eq_and_one, hBit0]; rfl
  obtain ⟨_, _, _, _, _, _, hSeg, _, _, _, _, hAdvUnit, _⟩ := linkProg1_segments P R p_A
  set base := P.postPrePC₁ R
  set packPC := base + 56 + 3 * P.wAns1
  obtain ⟨hS0_9, hJmp0⟩ := ProgAt.split_append hSeg
  obtain ⟨hS0_8, hBitSl0⟩ := ProgAt.split_append hS0_9
  obtain ⟨hS0_7, hP20⟩ := ProgAt.split_append hS0_8
  obtain ⟨hS0_6, hStr0⟩ := ProgAt.split_append hS0_7
  obtain ⟨hS0_5, hMidC0⟩ := ProgAt.split_append hS0_6
  obtain ⟨hS0_4, hWC0⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, hCH0⟩ := ProgAt.split_append hS0_4
  obtain ⟨hS0_2, _⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, _⟩ := ProgAt.split_append hS0_2
  obtain ⟨hHdr, _⟩ := ProgAt.split_append hS0_1
  have hLenWC : (writeConstWordsCode (r := linkRegs R.r (r_A + 2)) NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2
      P.ioOutBase (packBits P.w (false :: P.dAnsBits))).length = 3 * P.wAns1 := by simp [Link2Params.wAns1]
  let hdr3 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .branch (.eq NativePhaseReloc.regOutLen NativePhaseReloc.regZero) (base + 51),
      .load NativePhaseReloc.regTmp1 NativePhaseReloc.regOutPtr,
      .bin .and NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp1 NativePhaseReloc.regOne ]
  let s4 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨base + 51, straightData hdr3 c.data, c.time + 4, c.queries, straightTouched hdr3 c.data c.touched⟩
  have eHdr : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s4 :=
    ramExec_straight_branch_true (spec := W) (w := P.w) (maxTime := maxTime) (is := hdr3) hHdr hpc
      ⟨by change _ ≠ _; rw [hOutLenEq, hZero]; omega,
       by ram_upd; rw [hOne, hAnd0]; exact hL.fits_le (by omega), trivial⟩
      (by change _ = _; dsimp only [hdr3, straightData, RAMData.set, RAMBinOp.eval]; simp only [Function.update_self, Function.update_of_ne (by ram_ne : (NativePhaseReloc.regOne : Fin (linkRegs R.r (r_A + 2))) ≠ NativePhaseReloc.regTmp1), Function.update_of_ne (by ram_ne : (NativePhaseReloc.regZero : Fin (linkRegs R.r (r_A + 2))) ≠ NativePhaseReloc.regTmp1), hOne, hAnd0, hZero])
      (by dsimp only [hdr3, List.length]; clear * - hTime; omega)
  have hs4_mem : s4.data.mem = c.data.mem := straightData_mem_of_no_store hdr3 c.data rfl
  have hs4_tc : s4.touched = insert (c.data.regs NativePhaseReloc.regOutPtr) c.touched := by dsimp [s4, hdr3, straightTouched]
  have hs4_Fr : ∀ rg, rg ≠ NativePhaseReloc.regTmp1 → s4.data.regs rg = c.data.regs rg := fun rg hne =>
    straightData_regs_of_not_mem hdr3 c.data rg (by simpa [hdr3, AutoLinkNativeRamExec.straightWrittenRegs] using hne)
  have hContHdr : ProgAt p (base + 50)
      [ .halt NativePhaseReloc.regStage NativePhaseReloc.regSrcB, .const NativePhaseReloc.regTmp1 (P.nAns + 1),
        .branch (.lt NativePhaseReloc.regTmp1 NativePhaseReloc.regOutLen) (base + 54), .jump packPC ] :=
    progAt_right hS0_4 (by simp only [List.length_append, wordShiftRight1Code_length, copyWordsCode_length]; rfl)
  obtain ⟨_, hClamp3⟩ := ProgAt.split_append (s₁ := [.halt NativePhaseReloc.regStage NativePhaseReloc.regSrcB]) hContHdr
  have hMidC : ProgAt p (base + 54 + 3 * P.wAns1)
      [ .const NativePhaseReloc.regOutPtr P.ioOutBase, .const NativePhaseReloc.regOutLen (P.dAnsBits.length + 1),
        .const NativePhaseReloc.regPaused P.qSaveBase, .const NativePhaseReloc.regSrcB 0 ] :=
    progAt_right hS0_6 (by simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length]; dsimp only [List.length]; omega)
  obtain ⟨hSet2, hMid2⟩ := ProgAt.split_append (s₁ := [.const NativePhaseReloc.regOutPtr P.ioOutBase, .const NativePhaseReloc.regOutLen (P.dAnsBits.length + 1)]) hMidC
  obtain ⟨c_pk, eClamp, hpcPk, hqPk, htPk, htcPk, hPkOL, hPkUnp, hPkOP_lo, hPkOP_hi, hPkMemLo, hPkMemHi, hPkFr⟩ :=
    clampResp_exec_core (W := W) (maxTime := maxTime) hL true (base := base + 51) (packPC := packPC)
      hClamp3 (progAt_right hS0_5 (by simp only [List.length_append, wordShiftRight1Code_length, copyWordsCode_length]; rfl))
      hSet2 rfl s4 rfl
      (by rw [hs4_mem, hs4_Fr _ (by ram_ne), hs4_Fr _ (by ram_ne)]; exact hOutUnp)
      (by rw [hs4_Fr _ (by ram_ne), hs4_Fr _ (by ram_ne)]; exact hOutRange)
      (by dsimp [s4]; clear * - hTime; omega)
  simp only [↓reduceIte] at hPkOL hPkUnp
  let mid2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .const NativePhaseReloc.regPaused P.qSaveBase, .const NativePhaseReloc.regSrcB 0 ]
  let p2 : RAMCfg (linkRegs R.r (r_A + 2)) := ⟨packPC + 2, straightData mid2 c_pk.data, c_pk.time + 2, c_pk.queries, c_pk.touched⟩
  have eMid2 : ramExec (spec := W) P.w p maxTime c_pk = ramExec (spec := W) P.w p maxTime p2 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := mid2)
      (AutoLinkNativeRamExec.ProgAt.congr_off hMid2 (by dsimp only [packPC, List.length]; omega)) hpcPk
      ⟨hL.fits_le (by omega), hL.fits_le (by omega), trivial⟩ (by dsimp [mid2, s4] at htPk ⊢; clear * - htPk hTime; omega)
  have hp2_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regPaused, NativePhaseReloc.regSrcB,
      NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen, NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2] : List _) →
      p2.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    dsimp [p2, mid2, straightData, RAMData.set]; rw [Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]
    exact (hPkFr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hrg.2.2)).trans (hs4_Fr rg hrg.2.2.2.2.1)
  have hQWordsLt : wordsFor P.w qBits.length ≤ P.saveWords := by
    have := wordsFor_mono P.w (show qBits.length ≤ P.nIO by have := hL.hnIO_ge; omega); dsimp [Link2Params.saveWords]; omega
  have hFitTot : Fits P.w (qBits.length + effResp.length) :=
    hL.fits_small (by have := hL.hnMax; unfold ramWireMax at this; omega)
  have hFitQLen : Fits P.w qBits.length := by unfold Fits at hFitTot ⊢; omega
  have hAOutQLe : c.data.regs NativePhaseReloc.regAOut + wordsFor P.w qBits.length ≤ P.bankBase :=
    le_trans (Nat.add_le_add_left (wordsFor_mono P.w (Nat.le_add_right _ _)) _) hAOutBank0
  have hp2_UnpQ : unpackWords P.w p2.data.mem P.qSaveBase qBits.length = qBits :=
    (unpackWords_congr P.w _ _ fun q _ => (hPkMemHi (P.qSaveBase + q) (by omega)).trans (congrFun hs4_mem _)).trans hQSave
  have hp2_AL : p2.data.regs NativePhaseReloc.regALen = qBits.length :=
    (hp2_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans hALen
  have hp2_AO : p2.data.regs NativePhaseReloc.regAOut = c.data.regs NativePhaseReloc.regAOut :=
    hp2_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)
  obtain ⟨p3, estr, hpc3, hp3_SB, hp3_mem, hq3, htc3, ht3, hFr3⟩ :=
    streamAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by omega)
      (streamAppendRegs_postPre R.r r_A)
      (progAt_right hS0_7 (by simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length]; dsimp only [List.length, packPC]; omega))
      c_pk.data.mem [] p2 rfl
      ((hp2_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans hZero)
      ((hp2_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans hOne)
      ((hp2_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans hW)
      (by dsimp [p2, mid2]; ram_upd) (by rw [packBits_nil, writeWords_nil]; exact straightData_mem_of_no_store mid2 c_pk.data rfl)
      (by right; rw [hp2_AO, hp2_AL]; dsimp [p2, mid2]; ram_upd; simp only [Nat.zero_add]; omega)
      (by rw [hp2_AL]; exact hFitQLen)
      (by rw [hp2_AL]; dsimp [p2, mid2]; ram_upd; exact hL.fits_le (by omega))
      (by simp [hp2_AL, hFitQLen])
      (by rw [hp2_AO, hp2_AL]; simp only [List.length_nil, Nat.zero_add]; exact hL.fits_le (by omega))
      (by change p2.time + (21 * p2.data.regs NativePhaseReloc.regALen + 2) ≤ maxTime
          rw [hp2_AL]; dsimp [p2, s4] at htPk ⊢; clear * - htPk hqLen hTime; omega)
  have hP2_P : p2.data.regs NativePhaseReloc.regPaused = P.qSaveBase := by dsimp [p2, mid2]; ram_upd
  rw [hP2_P, hp2_AL, hp2_AO, hp2_UnpQ, List.nil_append] at hp3_mem
  rw [hp2_AL, List.length_nil, Nat.zero_add] at hp3_SB
  let p4 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨packPC + 25, p3.data.set NativePhaseReloc.regPaused 2, p3.time + 1, p3.queries, p3.touched⟩
  have ep4 : ramExec (spec := W) P.w p maxTime p3 = ramExec (spec := W) P.w p maxTime p4 := by
    have hR := progAt_right hS0_8 (off' := packPC + 24) (by
      simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length]
      dsimp only [List.length, packPC, streamAppendCode]; omega)
    have h0 := exec_const (spec := W) (w := P.w) (maxTime := maxTime) p3 (by rw [show p3.pc = packPC + 24 by omega]; exact hR 0 (by simp))
      (hL.fits_small (by decide)) (by rw [hp2_AL] at ht3; dsimp [p2, s4] at htPk ht3; clear * - htPk ht3 hqLen hTime; omega)
    simpa [p4, show p3.pc = packPC + 24 by omega] using h0
  have hp4_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regPaused, NativePhaseReloc.regSrcB, NativePhaseReloc.regCur,
      NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List _) →
      p4.data.regs rg = c_pk.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    dsimp [p4, RAMData.set]; rw [Function.update_of_ne hrg.1]
    rw [hFr3 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hrg.2)]
    dsimp [p2, mid2, straightData, RAMData.set]; rw [Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]
  have hp4_OP : p4.data.regs NativePhaseReloc.regOutPtr = c_pk.data.regs NativePhaseReloc.regOutPtr :=
    hp4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)
  have hp4_OL : p4.data.regs NativePhaseReloc.regOutLen = effResp.length + 1 :=
    (hp4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans hPkOL
  have hp4_AO : p4.data.regs NativePhaseReloc.regAOut = c.data.regs NativePhaseReloc.regAOut :=
    (hp4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans
      ((hPkFr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h) <;> ram_ne)).trans (hs4_Fr _ (by ram_ne)))
  have hp4_SB : p4.data.regs NativePhaseReloc.regSrcB = qBits.length := by dsimp only [p4, RAMData.set]; rw [Function.update_of_ne (by ram_ne)]; exact hp3_SB
  have hp4_UnpOut : unpackWords P.w p4.data.mem (p4.data.regs NativePhaseReloc.regOutPtr) (p4.data.regs NativePhaseReloc.regOutLen) = false :: effResp := by
    rw [hp4_OP, hp4_OL, ← hPkOL]
    refine (unpackWords_congr P.w _ _ fun q _ => ?_).trans hPkUnp
    dsimp [p4]; rw [hp3_mem, writeWords_out _ (c.data.regs NativePhaseReloc.regAOut) _ _ (Or.inr (by rw [packBits_length (by omega)]; omega))]
  have hAOBank : c.data.regs NativePhaseReloc.regAOut + wordsFor P.w (qBits.length + effResp.length) ≤ P.bankBase := hAOutBank0
  obtain ⟨p5, ebs, hpc5, hp5_SB, hp5_mem, hq5, htc5, ht5, hFr5⟩ :=
    bitSliceAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by omega)
      (streamAppendRegs_bitSlice R.r r_A)
      (progAt_right hS0_9 (by simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length]; dsimp only [List.length, packPC, streamAppendCode]; omega))
      c_pk.data.mem qBits p4 rfl
      ((hp4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans ((hPkFr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h) <;> ram_ne)).trans ((hs4_Fr _ (by ram_ne)).trans hZero)))
      ((hp4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans ((hPkFr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h) <;> ram_ne)).trans ((hs4_Fr _ (by ram_ne)).trans hOne)))
      ((hp4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans ((hPkFr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h) <;> ram_ne)).trans ((hs4_Fr _ (by ram_ne)).trans hW)))
      hp4_SB (by rw [hp4_AO]; dsimp [p4]; exact hp3_mem)
      (by right; rw [hp4_AO, hp4_OP, hp4_OL]; simp only [Nat.add_sub_cancel]; exact le_trans hAOBank hPkOP_lo)
      (by rw [hp4_OL]; exact hL.fits_small (by have := hL.hnMax; unfold ramWireMax at this; omega))
      (by rw [hp4_OP, hp4_OL, ← hPkOL]; exact hL.fits_le (by omega))
      (by rw [hp4_OL]; exact hL.fits_small (by have := hL.hnMax; unfold ramWireMax at this; omega))
      (by rw [hp4_AO, hp4_OL]; simp only [Nat.add_sub_cancel]; exact hL.fits_le (by omega))
      (by rw [hp4_OL]; dsimp [p4, p2, s4] at htPk ht3 ⊢; rw [hp2_AL] at ht3; clear * - htPk ht3 hqLen hEffLen hTime; omega)
  rw [hp4_UnpOut, List.drop_one, List.tail_cons, hp4_AO] at hp5_mem
  rw [hp4_OL, show effResp.length + 1 - 1 = effResp.length by omega] at hp5_SB
  obtain ⟨c_end, edisp, hpcE, hmemE, hqE, htcE, htE, houtE, hFrE⟩ :=
    dispatchReturn_exec (W := W) (maxTime := maxTime) hL hAdvUnit hkLt hSite p5
      (by rw [show p5.pc = packPC + 48 by omega]
          have hJ := progAt_right hSeg (off' := packPC + 48) (by
            simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length]
            dsimp only [List.length, packPC, streamAppendCode, bitSliceAppendCode]; omega)
          exact hJ 0 (by simp))
      ((hFr5 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)).trans
        ((hp4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h) <;> ram_ne)).trans
          ((hPkFr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h) <;> ram_ne)).trans
            ((hs4_Fr _ (by ram_ne)).trans hRet))))
      (by rw [hp4_OL] at ht5; rw [hp2_AL] at ht3; dsimp [p4, p2, s4] at htPk ht3 ht5; clear * - htPk ht3 ht5 hqLen hEffLen hTime; omega)
  refine ⟨c_end, eHdr.trans (eClamp.trans (eMid2.trans (estr.trans (ep4.trans (ebs.trans edisp))))),
    hpcE, by rw [hqE, hq5, hq3, hqPk],
    by rw [hp4_OL] at ht5; rw [hp2_AL] at ht3; dsimp [p4, p2, s4] at htPk ht3 ht5; clear * - htPk ht3 ht5 htE hqLen hEffLen; omega,
    by
      rw [htcE]; intro x hx; rw [hp4_OP, hp4_OL, ← hPkOL, hp4_AO] at htc5
      rw [hP2_P, hp2_AL, hp2_AO] at htc3
      rcases Finset.mem_union.1 (htc5 hx) with hx4 | hxW5
      · rcases Finset.mem_union.1 hx4 with hx4' | hxR5
        · rcases Finset.mem_union.1 (htc3 hx4') with hx2 | hxW3
          · rcases Finset.mem_union.1 hx2 with hx2' | hxR3
            · rcases Finset.mem_union.1 (htcPk hx2') with hxS4 | hxPk
              · rw [hs4_tc] at hxS4; rcases Finset.mem_insert.1 hxS4 with rfl | hxC
                · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by have := hOutRange.2; omega⟩)
                · exact Finset.mem_union_left _ hxC
              · exact Finset.mem_union_right _ hxPk
            · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxR3; omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by simp only [List.length_nil, Nat.zero_add, Finset.mem_Ico] at hxW3; omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxR5; omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico, hPkOL] at hxW5; simp only [Nat.add_sub_cancel] at hxW5; omega⟩),
    by
      rw [hFrE _ (by ram_ne) (by ram_ne [embA2]),
        hFr5 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)]
      dsimp only [p4, RAMData.set]; rw [Function.update_self],
    by rw [houtE, hp5_SB, List.length_append],
    fun a ha => by
      rw [hmemE, hp5_mem]; by_cases haW : c.data.regs NativePhaseReloc.regAOut ≤ a ∧
          a < c.data.regs NativePhaseReloc.regAOut + (packBits P.w (qBits ++ effResp)).length
      · have hk : a - c.data.regs NativePhaseReloc.regAOut < (packBits P.w (qBits ++ effResp)).length := by omega
        have h1 := writeWords_in c_pk.data.mem (c.data.regs NativePhaseReloc.regAOut) (packBits P.w (qBits ++ effResp)) _ hk
        have h2 := writeWords_in c.data.mem (c.data.regs NativePhaseReloc.regAOut) (packBits P.w (qBits ++ effResp)) _ hk
        rw [Nat.add_sub_cancel' haW.1] at h1 h2; exact h1.trans h2.symm
      · rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega)]
        exact (hPkMemLo a (by omega)).trans (congrFun hs4_mem a),
    fun a haLo haHi => by
      rw [hmemE, hp5_mem, writeWords_out _ _ _ a (Or.inr (by rw [packBits_length (by omega), List.length_append]; omega))]
      exact (hPkMemLo a haHi).trans (congrFun hs4_mem a),
    fun a ha => by
      rw [hmemE, hp5_mem, writeWords_out _ _ _ a (Or.inr (by rw [packBits_length (by omega), List.length_append]; omega))]
      exact (hPkMemHi a ha).trans (congrFun hs4_mem a),
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rw [hFrE rg hrg.2.2.2.2.2.2.1 hrg.1,
        hFr5 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2⟩),
        hp4_Fr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2⟩),
        hPkFr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.1, hrg.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1⟩)]
      exact hs4_Fr rg hrg.2.2.2.2.2.2.1⟩

/-- **Glue 6 (`segHPre1_exec`):** executes `segHPre1` (`P.hHandlerPC₁ R → P.chDoneRelocPC₁ R`) in
`7` steps, saving `packBits P.w [b]` at `P.bSaveBase` and loading `[b]` into bank 1 for `R.chDoneP`. -/
theorem segHPre1_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {b : Bool} {rem : List Bool} {c_R0 : RAMCfg R.r}
    (hLoadR : ramLoad P.w snap_R (BitCodec.encode b) = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.hHandlerPC₁ R)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0)
    (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hBank : c.data.regs NativePhaseReloc.regBank = P.bankBase)
    (hBankSz : c.data.regs NativePhaseReloc.regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hAPtrBank0 : c.data.regs NativePhaseReloc.regAPtr < P.bankBase)
    (hDec : BitCodec.decode (α := Bool)
      (unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regAPtr)
        (c.data.regs NativePhaseReloc.regALen)) = some (b, rem))
    (hTime : c.time + 7 ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.chDoneRelocPC₁ R ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 7 ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      unpackWords P.w c'.data.mem P.bSaveBase 1 = [b] ∧
      (∀ a < P.bankBase, c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.bSaveBase + 1 ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [NativePhaseReloc.regCur, NativePhaseReloc.regTmp1] →
        c'.data.regs rg = c.data.regs rg := by
  intro p
  have hF := hL.memFacts
  obtain ⟨_, _, hBitPack⟩ := unpackWords_head_of_decode_bool hF.1 c.data.mem
    (c.data.regs NativePhaseReloc.regAPtr) (c.data.regs NativePhaseReloc.regALen) hDec
  have hEncB : BitCodec.encode b = [b] := rfl
  rw [hEncB] at hBitPack hLoadR
  obtain ⟨_, _, _, _, _, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
  set base := P.hHandlerPC₁ R
  obtain ⟨hPB, hSt3⟩ := ProgAt.split_append hSeg
  obtain ⟨c₁, epb, hpc1, hmem1, hq1, htc1, ht1, hc1_Cur, hFr1⟩ :=
    packBoolBitCode_exec (spec := W) (w := P.w) (maxTime := maxTime) hF.1
      NativePhaseReloc.regOne NativePhaseReloc.regAPtr NativePhaseReloc.regCur NativePhaseReloc.regTmp1
      (nd_pb R.r r_A) P.bSaveBase base (hL.fits_le (by omega)) hPB c hpc hOne (by omega)
  have hc1_Bank : c₁.data.regs NativePhaseReloc.regBank = P.bankBase := (hFr1 _ (by ram_ne) (by ram_ne)).trans hBank
  have hc1_One : c₁.data.regs NativePhaseReloc.regOne = 1 := (hFr1 _ (by ram_ne) (by ram_ne)).trans hOne
  let st3 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .store NativePhaseReloc.regBank NativePhaseReloc.regOne,
      .bin .add NativePhaseReloc.regTmp1 NativePhaseReloc.regBank NativePhaseReloc.regOne,
      .store NativePhaseReloc.regTmp1 NativePhaseReloc.regCur ]
  let c₄ : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨base + 7, straightData st3 c₁.data, c₁.time + 3, c₁.queries, straightTouched st3 c₁.data c₁.touched⟩
  have eSt : ramExec (spec := W) P.w p maxTime c₁ = ramExec (spec := W) P.w p maxTime c₄ :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := st3) (by simpa [st3] using hSt3) hpc1
      ⟨by dsimp [RAMBinOp.eval]; rw [hc1_Bank, hc1_One]; exact hL.fits_le (by omega), trivial⟩ (by dsimp [st3]; omega)
  have hc4_mem : c₄.data.mem = Function.update (Function.update c₁.data.mem P.bankBase 1)
      (P.bankBase + 1) (c.data.mem (c.data.regs NativePhaseReloc.regAPtr) &&& 1) := by
    dsimp [c₄, st3]; ram_upd; rw [hc1_Bank, hc1_One, hc1_Cur]
  have hc4_tc : c₄.touched = insert (P.bankBase + 1) (insert P.bankBase c₁.touched) := by
    dsimp [c₄, st3, straightTouched]; ram_upd; rw [hc1_Bank, hc1_One]
  have hc4_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regCur, NativePhaseReloc.regTmp1] : List _) →
      c₄.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (straightData_regs_of_not_mem st3 c₁.data rg (by simpa [st3, AutoLinkNativeRamExec.straightWrittenRegs] using hrg.2)).trans
      (hFr1 rg hrg.1 hrg.2)
  obtain ⟨_, _, _, hcR_regs, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  refine ⟨c₄, epb.trans eSt, rfl, hq1, by dsimp [c₄]; omega,
    by
      rw [hc4_tc, htc1]; intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | hxC
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl hxC,
    ⟨(hc4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h) <;> ram_ne)).trans hZero,
     (hc4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h) <;> ram_ne)).trans hOne,
     (hc4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h) <;> ram_ne)).trans hBank,
     (hc4_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h) <;> ram_ne)).trans hBankSz,
     fun j => by rw [hc4_Fr (capReg j) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h) <;> ram_ne)]; exact hCaps j,
     fun i => by rw [hc4_Fr (fR i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h) <;> ram_ne), hRegsR i, hcR_regs i],
     fun a ha => by
       rw [hc4_mem, hcR_mem, ← hBitPack]; simp only [List.length_singleton]
       rcases a with _ | _ | a'
       · simp only [Nat.add_zero]; rw [Function.update_of_ne (by omega), Function.update_self]
         simpa using (writeWords_in snap_R.data.mem 0 [1, c.data.mem (c.data.regs NativePhaseReloc.regAPtr) &&& 1] 0 (by simp)).symm
       · rw [Function.update_self]
         simpa using (writeWords_in snap_R.data.mem 0 [1, c.data.mem (c.data.regs NativePhaseReloc.regAPtr) &&& 1] 1 (by simp)).symm
       · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem1,
           writeWords_out _ P.bSaveBase _ _ (Or.inl (by omega)),
           writeWords_out snap_R.data.mem 0 [1, _] _ (Or.inr (by simp))]
         exact hMemR _ ha⟩,
    by
      refine (unpackWords_congr (mem₂ := c₁.data.mem) P.w _ _ fun q _ => ?_).trans
        (by rw [hmem1]; change unpackWords P.w (writeWords c.data.mem P.bSaveBase [_]) P.bSaveBase [b].length = [b]
            rw [hBitPack]; exact unpackWords_writeWords_packBits (by omega) _ P.bSaveBase [b])
      rw [hc4_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
    fun a ha => by rw [hc4_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem1, writeWords_out _ P.bSaveBase _ a (Or.inl (by omega))],
    fun a ha => by rw [hc4_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem1, writeWords_out _ P.bSaveBase _ a (Or.inr (by simp; omega))],
    hc4_Fr⟩

/-- **Glue 7 (`chDoneExit1_exec`):** executes `[.const regPaused 0, .halt regOutPtr regOutLen]` at
`P.chDoneExitPC₁ R`, halting with `out_R` and `regPaused = 0` in `nw + 2` steps. -/
theorem chDoneExit1_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {out_R : List Bool}
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.chDoneExitPC₁ R)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regOutPtr)
      (c.data.regs NativePhaseReloc.regOutLen) = out_R)
    (hOutRange : P.bankBase ≤ c.data.regs NativePhaseReloc.regOutPtr ∧
      c.data.regs NativePhaseReloc.regOutPtr +
        wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) ≤ P.ioOutBase)
    (hTime : c.time + wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) + 2 ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c_end : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = pure (some (out_R, c_end)) ∧
      c_end.queries = c.queries ∧
      c_end.time = c.time + wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) + 2 ∧
      c_end.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c_end.data.regs NativePhaseReloc.regPaused = 0 ∧
      c_end.data.mem = c.data.mem ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ≠ NativePhaseReloc.regPaused → c_end.data.regs rg = c.data.regs rg := by
  intro p
  have hF := hL.memFacts
  obtain ⟨_, _, _, _, _, _, _, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
  let c₁ := RAMCfg.mk (c.pc + 1) (c.data.set NativePhaseReloc.regPaused 0) (c.time + 1) c.queries c.touched
  have es0 : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c₁ :=
    exec_const (spec := W) (w := P.w) (maxTime := maxTime) c (hpc ▸ hSeg 0 (by simp)) (Nat.two_pow_pos P.w) (by omega)
  have hc1_OP : c₁.data.regs NativePhaseReloc.regOutPtr = c.data.regs NativePhaseReloc.regOutPtr := by dsimp only [c₁]; ram_upd
  have hc1_OL : c₁.data.regs NativePhaseReloc.regOutLen = c.data.regs NativePhaseReloc.regOutLen := by dsimp only [c₁]; ram_upd
  obtain ⟨c_end, es1, hqE, htE, htcE, hdataE⟩ :=
    halt_exec_helper (W := W) (maxTime := maxTime) (out_R := out_R) hL c₁ (by dsimp only [c₁]; rw [hpc]; exact hSeg 1 (by simp))
      (by rw [hc1_OP, hc1_OL]; exact hOutUnp) (by rw [hc1_OP, hc1_OL]; have := hOutRange.2; omega)
      (by rw [hc1_OL]; dsimp only [c₁]; omega)
  exact ⟨c_end, es0.trans es1, hqE, by rw [htE, hc1_OL]; dsimp only [c₁]; omega, htcE,
    by rw [hdataE]; dsimp only [c₁]; ram_upd, by rw [hdataE]; rfl,
    fun rg hne => by rw [hdataE]; dsimp [c₁, RAMData.set]; exact Function.update_of_ne hne _ _⟩

/-- **Glue 8 (`finExit2_exec`):** executes `[.halt regOutPtr regOutLen]` at `P.finExitPC₂ R` in
`linkProg2`, halting with `out_R` in `nw + 1` steps. -/
theorem finExit2_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {out_R : List Bool}
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.finExitPC₂ R)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regOutPtr)
      (c.data.regs NativePhaseReloc.regOutLen) = out_R)
    (hOutRange : P.bankBase ≤ c.data.regs NativePhaseReloc.regOutPtr ∧
      c.data.regs NativePhaseReloc.regOutPtr +
        wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) ≤ P.ioOutBase)
    (hTime : c.time + wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) + 1 ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c_end : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = pure (some (out_R, c_end)) ∧
      c_end.queries = c.queries ∧
      c_end.time = c.time + wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) + 1 ∧
      c_end.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop := by
  intro p
  have hF := hL.memFacts
  obtain ⟨_, _, _, _, _, _, _, _, _, hSeg, _⟩ := linkProg2_segments P R p_A
  obtain ⟨c_end, es0, hqE, htE, htcE, _⟩ :=
    halt_exec_helper (W := W) (maxTime := maxTime) hL c (hpc ▸ hSeg 0 (by simp)) hOutUnp
      (by have := hOutRange.2; omega) hTime
  exact ⟨c_end, es0, hqE, htE, htcE⟩

/-- Shared Stage-2 boot prefix (`0 → 14 + 3 * P.wOut + 19`) for both `bootAndPre2_paused_exec`
and `bootAndPre2_done_exec`: runs `clampBootHeader`, `writeConstWordsCode`, the 10-instruction
header, and `copyWordsCode 0 → P.x2SaveBase`. -/
private theorem bootAndPre2_prefix_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))} {bs₂ : List Bool}
    {c₀ : RAMCfg (linkRegs R.r (r_A + 2))}
    (hbs₂ : bs₂.length ≤ P.nIO) (hLoadL : ramLoad P.w snap₁ bs₂ = some c₀)
    (hPausedNe2 : snap₁.data.regs NativePhaseReloc.regPaused ≠ 2)
    (hTcSnap1 : snap₁.touched ⊆ Finset.Ico 0 P.memTop)
    (hTime : 6 * P.saveWords + 3 * P.wOut + 28 ≤ maxTime) :
    let p := linkProg2 P R p_A
    let baseM := 14 + 3 * P.wOut
    ∃ (c₁ c₂ c₃ : RAMCfg (linkRegs R.r (r_A + 2))),
      ramExec (spec := W) P.w p maxTime c₀ = ramExec (spec := W) P.w p maxTime c₃ ∧
      c₃.pc = baseM + 19 ∧ c₃.queries = 0 ∧
      c₃.time ≤ 6 * P.saveWords + 3 * P.wOut + 28 ∧
      c₃.touched ⊆ Finset.Ico 0 P.memTop ∧
      c₃.data.regs NativePhaseReloc.regZero = 0 ∧ c₃.data.regs NativePhaseReloc.regOne = 1 ∧
      c₃.data.regs NativePhaseReloc.regW = P.w ∧ c₃.data.regs NativePhaseReloc.regBank = P.bankBase ∧
      c₃.data.regs NativePhaseReloc.regBankSz = P.bankSize ∧
      c₃.data.regs NativePhaseReloc.regPaused = snap₁.data.regs NativePhaseReloc.regPaused ∧
      c₃.data.regs NativePhaseReloc.regCap0 =
        min (snap₁.data.regs NativePhaseReloc.regCap0) (min (P.caps₂ 0) (2 ^ P.w - 1)) ∧
      (∀ j : Fin 4, Fits P.w (c₃.data.regs (capReg j))) ∧
      c₃.data.mem = copyMemRange c₂.data.mem 0 P.x2SaveBase P.saveWords ∧
      (∀ a < P.abortOutBase, c₂.data.mem a = writeWords snap₁.data.mem 0 (bs₂.length :: packBits P.w bs₂) a) ∧
      c₃.data.mem P.x2SaveBase = bs₂.length ∧
      unpackWords P.w c₃.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂ ∧
      (∀ rg, rg ∉ ([regAbortPtr, regAbortLen, NativePhaseReloc.regW, NativePhaseReloc.regBank,
        NativePhaseReloc.regBankSz, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
        NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List _) → c₃.data.regs rg = c₁.data.regs rg) ∧
      (∀ rg, rg ∉ ([NativePhaseReloc.regZero, NativePhaseReloc.regOne, NativePhaseReloc.regCap0,
        NativePhaseReloc.regCap1, NativePhaseReloc.regCap2, NativePhaseReloc.regCap3,
        NativePhaseReloc.regTmp1] : List _) → c₁.data.regs rg = snap₁.data.regs rg) := by
  intro p baseM
  have hF := hL.memFacts
  obtain ⟨hc0_pc, hc0_t, hc0_q, hc0_regs, hc0_mem, hc0_tc⟩ := ramLoad_eq_fields hLoadL
  have hPackLen : (packBits P.w bs₂).length + 1 ≤ P.saveWords := by
    rw [packBits_length (by omega)]; have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; omega
  obtain ⟨hBootP, hSegP, _⟩ := linkProg2_segments P R p_A
  obtain ⟨c₁, hs1, hpc1, hmem1, hq1, htc1, ht1, hc1_zero, hc1_one, hc1_cap0, hc1_cap1,
      hc1_cap2, hc1_cap3, hFr1⟩ :=
    clampBootHeader_exec (spec := W) (w := P.w) (maxTime := maxTime) (by omega) hBootP c₀ hc0_pc
      (by rw [hc0_t]; clear * - hTime; omega)
  obtain ⟨hS0_5, _⟩ := ProgAt.split_append hSegP
  obtain ⟨hS0_4, _⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, _⟩ := ProgAt.split_append hS0_4
  obtain ⟨hS0_2, _⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, hP_cpX2_0⟩ := ProgAt.split_append hS0_2
  obtain ⟨hP_wc, hP_mid0⟩ := ProgAt.split_append hS0_1
  obtain ⟨c₂, hs2, hpc2, hmem2, hq2, htc2, ht2, hFr2⟩ :=
    writeConstWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2 (by ram_ne)
      (packBits P.w P.dOutBits) P.abortOutBase 14 c₁ hP_wc
      (fun _ hv => packBits_mem_lt _ hv) (hL.fits_le (by have := hL.hwOutLe; dsimp [Link2Params.wOut] at this; omega))
      hpc1 (by rw [hc0_t] at ht1; change c₁.time + 3 * P.wOut ≤ maxTime; clear * - ht1 hTime; omega)
  have ht2_bound : c₂.time ≤ baseM := by rw [hc0_t] at ht1; dsimp [baseM, Link2Params.wOut]; omega
  have hC2Mem : ∀ a < P.abortOutBase, c₂.data.mem a = writeWords snap₁.data.mem 0 (bs₂.length :: packBits P.w bs₂) a :=
    fun a ha => by rw [hmem2, writeWords_out _ P.abortOutBase _ a (Or.inl ha), hmem1, hc0_mem]
  have hMem2At0 : c₂.data.mem 0 = bs₂.length := by
    rw [hC2Mem 0 (by omega)]; have h0 := writeWords_in snap₁.data.mem 0 (bs₂.length :: packBits P.w bs₂) 0 (by simp); simpa using h0
  have hc2_zero : c₂.data.regs NativePhaseReloc.regZero = 0 := (hFr2 _ (by ram_ne) (by ram_ne)).trans hc1_zero
  have hc2_one : c₂.data.regs NativePhaseReloc.regOne = 1 := (hFr2 _ (by ram_ne) (by ram_ne)).trans hc1_one
  have hc2_paused : c₂.data.regs NativePhaseReloc.regPaused = snap₁.data.regs NativePhaseReloc.regPaused := by
    rw [hFr2 _ (by ram_ne) (by ram_ne), hFr1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne), hc0_regs]
  let midA : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .const regAbortPtr P.abortOutBase, .const regAbortLen P.dOutBits.length,
      .const NativePhaseReloc.regW P.w, .const NativePhaseReloc.regBank P.bankBase,
      .const NativePhaseReloc.regBankSz P.bankSize ]
  let midB : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .load NativePhaseReloc.regTmp1 NativePhaseReloc.regZero,
      .const NativePhaseReloc.regTmp2 P.nIO,
      .branch (.lt NativePhaseReloc.regTmp2 NativePhaseReloc.regTmp1) (P.abortPC₂ R),
      .const NativePhaseReloc.regTmp1 2,
      .branch (.eq NativePhaseReloc.regPaused NativePhaseReloc.regTmp1) (P.abortPC₂ R) ]
  obtain ⟨hMidA, hMidB⟩ := ProgAt.split_append (s₁ := midA) (s₂ := midB)
    (by simpa [baseM, midA, midB, Link2Params.wOut, Nat.add_assoc] using hP_mid0)
  let s5 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨baseM + 5, straightData midA c₂.data, c₂.time + 5, c₂.queries, c₂.touched⟩
  have eMidA : ramExec (spec := W) P.w p maxTime c₂ = ramExec (spec := W) P.w p maxTime s5 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := midA) hMidA
      (by dsimp only [baseM, Link2Params.wOut] at hpc2 ⊢; exact hpc2)
      ⟨hL.fits_le (by omega), hL.fits_small (by have := hL.hdOut; omega), Nat.lt_two_pow_self,
       hL.fits_le (by omega), hL.fits_le (by omega), trivial⟩
      (by dsimp [midA]; have := hL.hwOutLe; clear * - ht2_bound hTime this; dsimp [baseM] at ht2_bound; omega)
  have hs5_mem : s5.data.mem = c₂.data.mem := straightData_mem_of_no_store midA c₂.data rfl
  have hs5_Fr : ∀ rg, rg ∉ ([regAbortPtr, regAbortLen, NativePhaseReloc.regW, NativePhaseReloc.regBank,
      NativePhaseReloc.regBankSz] : List _) → s5.data.regs rg = c₂.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem midA c₂.data rg (by simpa [midA, AutoLinkNativeRamExec.straightWrittenRegs] using hrg)
  have hs5_zero : s5.data.regs NativePhaseReloc.regZero = 0 :=
    (hs5_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen])).trans hc2_zero
  have hs5_paused : s5.data.regs NativePhaseReloc.regPaused = snap₁.data.regs NativePhaseReloc.regPaused :=
    (hs5_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen])).trans hc2_paused
  let s10 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨baseM + 10, straightData midB s5.data, s5.time + 5, s5.queries, straightTouched midB s5.data s5.touched⟩
  have eMidB : ramExec (spec := W) P.w p maxTime s5 = ramExec (spec := W) P.w p maxTime s10 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := midB)
      (AutoLinkNativeRamExec.ProgAt.congr_off hMidB (by dsimp only [baseM, Link2Params.wOut, midA, List.length])) rfl
      ⟨hL.hNIOFits,
       by change ¬ _ < _; ram_upd; rw [hs5_zero, hs5_mem, hMem2At0]; omega,
       hL.fits_small (by decide),
       by change _ ≠ _; ram_upd; rw [hs5_paused]; exact hPausedNe2, trivial⟩
      (by dsimp [s5, midB]; have := hL.hwOutLe; clear * - ht2_bound hTime this; dsimp [baseM] at ht2_bound; omega)
  have eMid : ramExec (spec := W) P.w p maxTime c₂ = ramExec (spec := W) P.w p maxTime s10 := eMidA.trans eMidB
  have hs10_mem : s10.data.mem = c₂.data.mem := (straightData_mem_of_no_store midB s5.data rfl).trans hs5_mem
  have hs10_tc : s10.touched = insert 0 c₂.touched := by
    dsimp only [s10, midB, straightTouched]; rw [hs5_zero]
  have hs10_FrB : ∀ rg, rg ≠ NativePhaseReloc.regTmp1 → rg ≠ NativePhaseReloc.regTmp2 →
      s10.data.regs rg = s5.data.regs rg := fun rg h1 h2 =>
    straightData_regs_of_not_mem midB s5.data rg (by simp only [midB, AutoLinkNativeRamExec.straightWrittenRegs, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl|rfl|rfl) <;> contradiction)
  have hs10_Fr : ∀ rg, rg ∉ ([regAbortPtr, regAbortLen, NativePhaseReloc.regW, NativePhaseReloc.regBank,
      NativePhaseReloc.regBankSz, NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2] : List _) →
      s10.data.regs rg = c₂.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hs10_FrB rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2).trans
      (hs5_Fr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1⟩))
  obtain ⟨c₃, ecp1, hpc3, hmem3, hq3, htc3, ht3, hFr3⟩ :=
    copyWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regOne NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2
      NativePhaseReloc.regTmp3 NativePhaseReloc.regCur (nd_copy R.r r_A)
      0 P.x2SaveBase P.saveWords (baseM + 10) (hL.fits_le (by omega)) (hL.fits_le (by omega))
      (Or.inl (by omega)) (by simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_cpX2_0)
      s10 rfl ((hs10_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen])).trans hc2_one)
      (by dsimp [s10, s5]; clear * - ht2_bound hTime; omega)
  have hFromC1 : ∀ rg, rg ∉ ([regAbortPtr, regAbortLen, NativePhaseReloc.regW, NativePhaseReloc.regBank,
      NativePhaseReloc.regBankSz, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
      NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List _) → c₃.data.regs rg = c₁.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rw [hFr3 rg hrg.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.2 hrg.2.2.2.2.2.1,
      hs10_Fr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1⟩),
      hFr2 rg hrg.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.1]
  rw [hs10_mem] at hmem3
  refine ⟨c₁, c₂, c₃, hs1.trans (hs2.trans (eMid.trans ecp1)), by omega,
    by rw [hq3]; dsimp [s10, s5]; rw [hq2, hq1, hc0_q],
    by dsimp [s10, s5] at ht3; clear * - ht2_bound ht3; omega,
    by
      have hwO := hL.hwOutLe; dsimp [Link2Params.wOut] at hwO
      intro x hx; rw [htc3] at hx; rcases Finset.mem_union.1 hx with hx3a | hxD
      · rcases Finset.mem_union.1 hx3a with hxS10 | hxS0
        · rw [hs10_tc] at hxS10; rcases Finset.mem_insert.1 hxS10 with rfl | hx2
          · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
          · rcases Finset.mem_union.1 (htc2 hx2) with hx1 | hxAb
            · rw [htc1, hc0_tc] at hx1; rcases Finset.mem_union.1 hx1 with hS | hR
              · exact hTcSnap1 hS
              · exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_range] at hR; omega⟩
            · rw [Finset.mem_Ico] at hxAb ⊢; omega
        · rw [Finset.mem_Ico] at hxS0 ⊢; omega
      · rw [Finset.mem_Ico] at hxD ⊢; omega,
    (hFromC1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen])).trans hc1_zero,
    (hFromC1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen])).trans hc1_one,
    (hFr3 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans ((hs10_FrB _ (by ram_ne) (by ram_ne)).trans (by dsimp [s5, midA]; ram_upd [regAbortPtr, regAbortLen])),
    (hFr3 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans ((hs10_FrB _ (by ram_ne) (by ram_ne)).trans (by dsimp [s5, midA]; ram_upd [regAbortPtr, regAbortLen])),
    (hFr3 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans ((hs10_FrB _ (by ram_ne) (by ram_ne)).trans (by dsimp [s5, midA]; ram_upd [regAbortPtr, regAbortLen])),
    (hFr3 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans ((hs10_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen])).trans hc2_paused),
    by rw [hFromC1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen]), hc1_cap0, hc0_regs],
    fun j => by
      rw [hFromC1 (capReg j) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen])]
      fin_cases j
      · change Fits P.w (c₁.data.regs NativePhaseReloc.regCap0); rw [hc1_cap0]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (fits_min_two_pow_sub_one P.w _)
      · change Fits P.w (c₁.data.regs NativePhaseReloc.regCap1); rw [hc1_cap1]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (fits_min_two_pow_sub_one P.w _)
      · change Fits P.w (c₁.data.regs NativePhaseReloc.regCap2); rw [hc1_cap2]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (fits_min_two_pow_sub_one P.w _)
      · change Fits P.w (c₁.data.regs NativePhaseReloc.regCap3); rw [hc1_cap3]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (fits_min_two_pow_sub_one P.w _),
    hmem3, hC2Mem,
    by rw [hmem3]; dsimp only [copyMemRange]; rw [ite_eq_left_iff.2 fun h => absurd ⟨le_rfl, by omega⟩ h, Nat.sub_self]; exact hMem2At0,
    by
      refine (unpackWords_congr P.w _ _ fun q hq => ?_).trans (unpackWords_writeWords_packBits (by omega) snap₁.data.mem (P.x2SaveBase + 1) bs₂)
      have hqS : 1 + q < P.saveWords := by have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; omega
      rw [hmem3]; dsimp only [copyMemRange]; rw [ite_eq_left_iff.2 fun h => absurd ⟨by omega, by omega⟩ h, show 0 + (P.x2SaveBase + 1 + q - P.x2SaveBase) = q + 1 by omega, hC2Mem (q + 1) (by omega)]
      have hqLt : q < (packBits P.w bs₂).length := by rw [packBits_length (by omega)]; exact hq
      have h1 := writeWords_in snap₁.data.mem 0 (bs₂.length :: packBits P.w bs₂) (q + 1) (by simp [hqLt])
      have h2 := writeWords_in snap₁.data.mem (P.x2SaveBase + 1) (packBits P.w bs₂) q hqLt
      rw [Nat.zero_add] at h1; exact h1.trans h2.symm,
    hFromC1, fun rg hrg => (hFr1 rg hrg).trans (hc0_regs rg)⟩

/-- **Glue 9 (`bootAndPre2_paused_exec`):** executes `clampBootHeader ++ segPre2` (`0 → P.resRelocPC₂`)
in `linkProg2` when Stage 1 paused (`regPaused = 1` and `snap₁.data.mem = copyMemRange m_mid 0 P.saveBase P.saveWords`),
restoring bank 0 (`< P.bankBase`) to `m_mid`, saving `bs₂` at `P.x2SaveBase`, and loading `bs₂` into
bank 1 (`PhaseRel` for `R.resumeP`) in `≤ 12 * P.saveWords + 21 * bs₂.length + 3 * P.wOut + 41` steps. -/
theorem bootAndPre2_paused_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))} {m_mid : ℕ → ℕ}
    {snap_R : RAMSnapshot R.r} {bs₂ : List Bool} {c₀ : RAMCfg (linkRegs R.r (r_A + 2))}
    {c_R0 : RAMCfg R.r}
    (hbs₂ : bs₂.length ≤ P.nIO)
    (hLoadL : ramLoad P.w snap₁ bs₂ = some c₀)
    (hLoadR : ramLoad P.w snap_R bs₂ = some c_R0)
    (hPaused1 : snap₁.data.regs NativePhaseReloc.regPaused = 1)
    (hMemSnap1 : snap₁.data.mem = copyMemRange m_mid 0 P.saveBase P.saveWords)
    (hRegsR : ∀ i : Fin R.r, snap₁.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, m_mid (P.bankBase + a) = snap_R.data.mem a)
    (hTcSnap1 : snap₁.touched ⊆ Finset.Ico 0 P.memTop)
    (hTime : 12 * P.saveWords + 21 * bs₂.length + 3 * P.wOut + 41 ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c₀ = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.resRelocPC₂ ∧
      c'.queries = 0 ∧
      c'.time ≤ 12 * P.saveWords + 21 * bs₂.length + 3 * P.wOut + 41 ∧
      c'.touched ⊆ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs NativePhaseReloc.regW = P.w ∧
      c'.data.regs NativePhaseReloc.regCap0 =
        min (snap₁.data.regs NativePhaseReloc.regCap0) (min (P.caps₂ 0) (2 ^ P.w - 1)) ∧
      c'.data.mem P.x2SaveBase = bs₂.length ∧
      unpackWords P.w c'.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂ ∧
      (∀ a < P.bankBase, c'.data.mem a = m_mid a) ∧
      (∀ a, P.qSaveBase ≤ a → a < P.x2SaveBase → c'.data.mem a = m_mid a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [NativePhaseReloc.regZero, NativePhaseReloc.regOne,
          NativePhaseReloc.regCap0, NativePhaseReloc.regCap1,
          NativePhaseReloc.regCap2, NativePhaseReloc.regCap3,
          regAbortPtr, regAbortLen, NativePhaseReloc.regW,
          NativePhaseReloc.regBank, NativePhaseReloc.regBankSz,
          NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen,
          NativePhaseReloc.regStage, NativePhaseReloc.regSrcB,
          NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] →
        c'.data.regs rg = snap₁.data.regs rg := by
  intro p
  have hF := hL.memFacts
  obtain ⟨_, _, _, hcR_regs, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  have hPackLen : (bs₂.length :: packBits P.w bs₂).length + 1 ≤ P.saveWords := by
    have hw0 : 0 < P.w := by have := hF.1; omega
    simp only [List.length_cons, packBits_length hw0]; have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; omega
  obtain ⟨c₁, c₂, c₃, ePre, hpc3, hq3, ht3, htc3, hc3_Z, hc3_1, hc3_W, hc3_B, hc3_BSz, hc3_P,
      hc3_C0, hc3_Caps, hmem3, hC2Mem, hc3_X2L, hc3_X2U, hFromC1, hC1Snap⟩ :=
    bootAndPre2_prefix_exec (W := W) (maxTime := maxTime) hL hbs₂ hLoadL (by omega) hTcSnap1 (by clear * - hTime; omega)
  obtain ⟨_, hSegP, _⟩ := linkProg2_segments P R p_A
  obtain ⟨hS0_5, hP_loadB0⟩ := ProgAt.split_append hSegP
  obtain ⟨hS0_4, hP_preLd0⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, hP_cpRest0⟩ := ProgAt.split_append hS0_4
  obtain ⟨_, hP_brDone0⟩ := ProgAt.split_append hS0_3
  set baseM := 14 + 3 * P.wOut
  let c₄ := RAMCfg.mk (baseM + 20) c₃.data (c₃.time + 1) c₃.queries c₃.touched
  have ebr0 : ramExec (spec := W) P.w p maxTime c₃ = ramExec (spec := W) P.w p maxTime c₄ := by
    have h0 := exec_branch_eq_false (spec := W) (w := P.w) (maxTime := maxTime) c₃
      (by rw [hpc3]; simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_brDone0 0 (by simp))
      (by rw [hc3_P, hPaused1, hc3_Z]; decide) (by clear * - ht3 hTime; omega)
    simpa [c₄, hpc3] using h0
  obtain ⟨c₅, ecp2, hpc5, hmem5, hq5, htc5, ht5, hFr5⟩ :=
    copyWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regOne NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2
      NativePhaseReloc.regTmp3 NativePhaseReloc.regCur (nd_copy R.r r_A)
      P.saveBase 0 P.saveWords (baseM + 20) (hL.fits_le (by omega)) (hL.fits_le (by omega))
      (Or.inr (by omega)) (by simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_cpRest0)
      c₄ rfl hc3_1 (by dsimp [c₄]; clear * - ht3 hTime; omega)
  have hc5_X2L : c₅.data.mem P.x2SaveBase = bs₂.length := by
    rw [hmem5]; dsimp only [copyMemRange, c₄]; rw [ite_eq_right_iff.2 fun _ => by omega]; exact hc3_X2L
  have hc5_X2U : unpackWords P.w c₅.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂ :=
    (unpackWords_congr P.w _ _ fun q _ => by rw [hmem5]; dsimp only [copyMemRange, c₄]; rw [ite_eq_right_iff.2 fun _ => by omega]).trans hc3_X2U
  let preLd : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .const NativePhaseReloc.regOutPtr (P.x2SaveBase + 1),
      .const NativePhaseReloc.regTmp1 P.x2SaveBase,
      .load NativePhaseReloc.regStage NativePhaseReloc.regTmp1 ]
  let l3 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨baseM + 32, straightData preLd c₅.data, c₅.time + 3, c₅.queries, straightTouched preLd c₅.data c₅.touched⟩
  have ePreLd : ramExec (spec := W) P.w p maxTime c₅ = ramExec (spec := W) P.w p maxTime l3 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := preLd)
      (by simpa [baseM, preLd, Link2Params.wOut, Nat.add_assoc] using hP_preLd0)
      (by dsimp only [baseM, Link2Params.wOut] at hpc5 ⊢; omega)
      ⟨hL.fits_le (by omega), hL.fits_le (by omega), trivial⟩
      (by dsimp [preLd, c₄] at ht5 ⊢; clear * - ht3 ht5 hTime; omega)
  have hl3_mem : l3.data.mem = c₅.data.mem := straightData_mem_of_no_store preLd c₅.data rfl
  have hl3_tc : l3.touched = insert P.x2SaveBase c₅.touched := by dsimp only [l3, preLd, straightTouched]; ram_upd
  have hl3_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regOutPtr, NativePhaseReloc.regTmp1, NativePhaseReloc.regStage] : List _) →
      l3.data.regs rg = c₅.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem preLd c₅.data rg (by simpa [preLd, AutoLinkNativeRamExec.straightWrittenRegs] using hrg)
  have hl3_OP : l3.data.regs NativePhaseReloc.regOutPtr = P.x2SaveBase + 1 := by dsimp [l3, preLd]; ram_upd
  have hl3_Stg : l3.data.regs NativePhaseReloc.regStage = bs₂.length := by dsimp [l3, preLd]; ram_upd; exact hc5_X2L
  have hSrcNotMut2 : ∀ x ∈ ([NativePhaseReloc.regSrcB, NativePhaseReloc.regOutLen, NativePhaseReloc.regCur,
      NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List (Fin (linkRegs R.r (r_A + 2)))),
      NativePhaseReloc.regOutPtr ≠ x ∧ NativePhaseReloc.regStage ≠ x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by ram_ne, by ram_ne⟩
  have hBs2WordsLt : 1 + wordsFor P.w bs₂.length ≤ P.saveWords := by
    have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; omega
  obtain ⟨c₆, eld, hpc6, hmem6, hq6, htc6, ht6, hFr6⟩ :=
    ramLoadAtBankCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      NativePhaseReloc.regOutPtr NativePhaseReloc.regStage (baseM + 32) (by omega) hSrcNotMut2
      (by simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_loadB0) l3 rfl
      ((hl3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne)).trans ((hFr5 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans hc3_Z))
      ((hl3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne)).trans ((hFr5 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans hc3_1))
      ((hl3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne)).trans ((hFr5 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans hc3_W))
      (by right; rw [hl3_OP, hl3_Stg, hl3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne),
            hFr5 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne), hc3_B]; omega)
      (by rw [hl3_Stg]; have := hL.hNIOFits; unfold Fits at this ⊢; omega)
      (by rw [hl3_OP, hl3_Stg]; exact hL.fits_le (by omega))
      (by rw [hl3_Stg, hl3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne),
            hFr5 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne), hc3_B]; exact hL.fits_le (by omega))
      (by rw [hl3_Stg]; dsimp [l3, c₄] at ht5 ⊢; clear * - ht3 ht5 hTime; omega)
  have hl3_B : l3.data.regs NativePhaseReloc.regBank = P.bankBase :=
    (hl3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne)).trans
      ((hFr5 _ (by ram_ne) (by ram_ne) (by ram_ne) (by ram_ne)).trans hc3_B)
  have hl3_X2U : unpackWords P.w l3.data.mem (l3.data.regs NativePhaseReloc.regOutPtr) (l3.data.regs NativePhaseReloc.regStage) = bs₂ := by
    rw [hl3_mem, hl3_OP, hl3_Stg]; exact hc5_X2U
  rw [hl3_X2U, hl3_B] at hmem6
  have hc5_B0 : ∀ a < P.bankBase, c₅.data.mem a = m_mid a := fun a ha => by
    rw [hmem5]
    have hPreEq : copyMemRange c₄.data.mem P.saveBase 0 P.saveWords a =
        copyMemRange (writeWords (copyMemRange m_mid 0 P.saveBase P.saveWords) 0 (bs₂.length :: packBits P.w bs₂)) P.saveBase 0 P.saveWords a := by
      dsimp only [copyMemRange]; split_ifs with hIn0
      · dsimp [c₄]; rw [hmem3]; dsimp only [copyMemRange]; rw [ite_eq_right_iff.2 fun _ => by omega, hC2Mem _ (by omega), hMemSnap1]
      · dsimp [c₄]; rw [hmem3]; dsimp only [copyMemRange]; rw [ite_eq_right_iff.2 fun _ => by omega, hC2Mem _ (by omega), hMemSnap1]
    rw [hPreEq]
    exact restore_ramLoad_bank0 m_mid (bs₂.length :: packBits P.w bs₂) P.saveWords P.bankBase P.saveBase hPackLen (by omega) (by omega) a ha
  have hc5_Mid : ∀ a, P.bankBase ≤ a → a < P.x2SaveBase → c₅.data.mem a = m_mid a := fun a haLo haHi => by
    rw [hmem5]; dsimp only [copyMemRange, c₄]; rw [ite_eq_right_iff.2 fun _ => by omega, hmem3]
    dsimp only [copyMemRange]; rw [ite_eq_right_iff.2 fun _ => by omega, hC2Mem _ (by omega), writeWords_out _ 0 _ a (Or.inr (by omega)), hMemSnap1]
    dsimp only [copyMemRange]; rw [ite_eq_right_iff.2 fun _ => by omega]
  have hc6_Fr3 : ∀ rg, rg ∉ ([NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen, NativePhaseReloc.regStage,
      NativePhaseReloc.regSrcB, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2,
      NativePhaseReloc.regTmp3] : List _) → c₆.data.regs rg = c₃.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rw [hFr6 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.2.1, hrg.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2⟩),
      hl3_Fr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.1, hrg.2.2.2.2.2.1, hrg.2.2.1⟩),
      hFr5 rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2 hrg.2.2.2.2.1]
  refine ⟨c₆, ePre.trans (ebr0.trans (ecp2.trans (ePreLd.trans eld))),
    by dsimp [baseM, Link2Params.resRelocPC₂] at hpc6 ⊢; omega,
    by rw [hq6, hq5]; exact hq3,
    by rw [hl3_Stg] at ht6; dsimp [l3, c₄] at ht5 ht6; clear * - ht3 ht5 ht6; omega,
    by
      rw [hl3_OP, hl3_Stg, hl3_B] at htc6
      intro x hx; rcases Finset.mem_union.1 (htc6 hx) with hx3a | hxB
      · rcases Finset.mem_union.1 hx3a with hxL3 | hxR
        · rcases Finset.mem_insert.1 hxL3 with rfl | hxL3'
          · exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩
          · rw [hl3_tc] at hxL3'; rcases Finset.mem_insert.1 hxL3' with rfl | hx5
            · exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩
            · rw [htc5] at hx5; rcases Finset.mem_union.1 hx5 with hx5a | hxD
              · rcases Finset.mem_union.1 hx5a with hx4 | hxS
                · exact htc3 hx4
                · exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxS; omega⟩
              · exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxD; omega⟩
        · exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxR; omega⟩
      · exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxB; omega⟩,
    ⟨(hc6_Fr3 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hc3_Z,
     (hc6_Fr3 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hc3_1,
     (hc6_Fr3 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hc3_B,
     (hc6_Fr3 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hc3_BSz,
     fun j => by rw [hc6_Fr3 (capReg j) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)]; exact hc3_Caps j,
     fun i => by
       rw [hc6_Fr3 (fR i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne),
         hFromC1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen]),
         hC1Snap _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne), hRegsR i, hcR_regs i],
     fun a ha => by
       rw [hmem6, hcR_mem]; by_cases haL : a < (bs₂.length :: packBits P.w bs₂).length
       · have h1 := writeWords_in l3.data.mem P.bankBase (bs₂.length :: packBits P.w bs₂) a haL
         have h2 := writeWords_in snap_R.data.mem 0 (bs₂.length :: packBits P.w bs₂) a haL
         rw [Nat.zero_add] at h2; exact h1.trans h2.symm
       · rw [writeWords_out _ P.bankBase _ (P.bankBase + a) (Or.inr (by omega)),
           writeWords_out _ 0 _ a (Or.inr (by omega)), hl3_mem, hc5_Mid _ (by omega) (by omega)]; exact hMemR a ha⟩,
    (hc6_Fr3 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hc3_W,
    (hc6_Fr3 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hc3_C0,
    by rw [hmem6, writeWords_out _ P.bankBase _ P.x2SaveBase (Or.inr (by rw [List.length_cons, packBits_length (w := P.w) (by omega)]; omega)), hl3_mem]; exact hc5_X2L,
    (unpackWords_congr P.w _ _ fun q _ => by
      rw [hmem6, writeWords_out _ P.bankBase _ (P.x2SaveBase + 1 + q) (Or.inr (by rw [List.length_cons, packBits_length (w := P.w) (by omega)]; omega)), hl3_mem]).trans hc5_X2U,
    fun a ha => by rw [hmem6, writeWords_out _ P.bankBase _ a (Or.inl ha), hl3_mem]; exact hc5_B0 a ha,
    fun a haLo haHi => by
      rw [hmem6, writeWords_out _ P.bankBase _ a (Or.inr (by rw [List.length_cons, packBits_length (w := P.w) (by omega)]; omega)), hl3_mem]
      exact hc5_Mid a (by omega) haHi,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      obtain ⟨hZ, h1, hC0, hC1, hC2, hC3, hAP, hAL, hW, hB, hBS, hOP, hOL, hSt, hSB, hCur, hT1, hT2, hT3⟩ := hrg
      rw [hc6_Fr3 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hOP, hOL, hSt, hSB, hCur, hT1, hT2, hT3⟩),
        hFromC1 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hAP, hAL, hW, hB, hBS, hCur, hT1, hT2, hT3⟩),
        hC1Snap rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hZ, h1, hC0, hC1, hC2, hC3, hT1⟩)]⟩

/-- **Glue 10 (`bootAndPre2_done_exec`):** executes `clampBootHeader ++ segPre2` (`0 → P.finPrepPC₂ R`)
in `linkProg2` when Stage 1 finished without pausing (`regPaused = 0`), saving `bs₂` at `P.x2SaveBase`
and jumping directly to `P.finPrepPC₂ R` in `≤ 6 * P.saveWords + 3 * P.wOut + 29` steps. -/
theorem bootAndPre2_done_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {b : Bool} {bs₂ : List Bool}
    {c₀ : RAMCfg (linkRegs R.r (r_A + 2))}
    (hbs₂ : bs₂.length ≤ P.nIO)
    (hLoadL : ramLoad P.w snap₁ bs₂ = some c₀)
    (hPaused0 : snap₁.data.regs NativePhaseReloc.regPaused = 0)
    (hBSave : unpackWords P.w snap₁.data.mem P.bSaveBase 1 = [b])
    (hRegsR : ∀ i : Fin R.r, snap₁.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, snap₁.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hTcSnap1 : snap₁.touched ⊆ Finset.Ico 0 P.memTop)
    (hTime : 6 * P.saveWords + 3 * P.wOut + 29 ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c₀ = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.finPrepPC₂ R ∧
      c'.queries = 0 ∧
      c'.time ≤ 6 * P.saveWords + 3 * P.wOut + 29 ∧
      c'.touched ⊆ Finset.Ico 0 P.memTop ∧
      c'.data.regs NativePhaseReloc.regZero = 0 ∧
      c'.data.regs NativePhaseReloc.regOne = 1 ∧
      c'.data.regs NativePhaseReloc.regW = P.w ∧
      c'.data.regs NativePhaseReloc.regBank = P.bankBase ∧
      c'.data.regs NativePhaseReloc.regBankSz = P.bankSize ∧
      c'.data.regs NativePhaseReloc.regCap0 =
        min (snap₁.data.regs NativePhaseReloc.regCap0) (min (P.caps₂ 0) (2 ^ P.w - 1)) ∧
      (∀ j : Fin 4, Fits P.w (c'.data.regs (capReg j))) ∧
      (∀ i : Fin R.r, c'.data.regs (fR i) = snap_R.data.regs i) ∧
      (∀ a < P.bankSize, c'.data.mem (P.bankBase + a) = snap_R.data.mem a) ∧
      unpackWords P.w c'.data.mem P.bSaveBase 1 = [b] ∧
      c'.data.mem P.x2SaveBase = bs₂.length ∧
      unpackWords P.w c'.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂ := by
  intro p
  have hF := hL.memFacts
  have hPackLen : (packBits P.w bs₂).length + 1 ≤ P.saveWords := by
    rw [packBits_length (by omega)]; have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; omega
  obtain ⟨c₁, c₂, c₃, ePre, hpc3, hq3, ht3, htc3, hc3_Z, hc3_1, hc3_W, hc3_B, hc3_BSz, hc3_P,
      hc3_C0, hc3_Caps, hmem3, hC2Mem, hc3_X2L, hc3_X2U, hFromC1, hC1Snap⟩ :=
    bootAndPre2_prefix_exec (W := W) (maxTime := maxTime) hL hbs₂ hLoadL (by omega) hTcSnap1 (by clear * - hTime; omega)
  obtain ⟨_, hSegP, _⟩ := linkProg2_segments P R p_A
  obtain ⟨hS0_5, _⟩ := ProgAt.split_append hSegP
  obtain ⟨hS0_4, _⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, _⟩ := ProgAt.split_append hS0_4
  obtain ⟨_, hP_brDone0⟩ := ProgAt.split_append hS0_3
  set baseM := 14 + 3 * P.wOut
  let c₄ := RAMCfg.mk (P.finPrepPC₂ R) c₃.data (c₃.time + 1) c₃.queries c₃.touched
  have ebr : ramExec (spec := W) P.w p maxTime c₃ = ramExec (spec := W) P.w p maxTime c₄ :=
    exec_branch_eq_true (spec := W) (w := P.w) (maxTime := maxTime) c₃
      (by rw [hpc3]; simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_brDone0 0 (by simp))
      (by rw [hc3_P, hPaused0, hc3_Z]) (by clear * - ht3 hTime; omega)
  refine ⟨c₄, ePre.trans ebr, rfl, hq3, by dsimp [c₄]; omega, htc3, hc3_Z, hc3_1, hc3_W, hc3_B, hc3_BSz,
    hc3_C0, hc3_Caps,
    fun i => by
      dsimp [c₄]; rw [hFromC1 (fR i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h|h) <;> ram_ne [regAbortPtr, regAbortLen]),
        hC1Snap (fR i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h) <;> ram_ne), hRegsR i],
    fun a ha => by
      dsimp [c₄]; rw [hmem3]; dsimp only [copyMemRange]; rw [ite_eq_right_iff.2 fun _ => by omega, hC2Mem _ (by omega),
        writeWords_out _ 0 _ (P.bankBase + a) (Or.inr (by simp; omega))]; exact hMemR a ha,
    (unpackWords_congr P.w _ _ fun q hq => by
      have hq1 : q < 1 := by
        have hw64 := hL.hw64; have := wordsFor_le_one_of_le (w := P.w) (k := 1) (by omega) (by omega); omega
      dsimp [c₄]; rw [hmem3]; dsimp only [copyMemRange]; rw [ite_eq_right_iff.2 fun _ => by omega, hC2Mem _ (by omega),
        writeWords_out _ 0 _ (P.bSaveBase + q) (Or.inr (by simp; omega))]).trans hBSave,
    hc3_X2L, hc3_X2U⟩

/-- Unified execution core for `segPostRes2_exec` (`saveStage = false`) and `segPostPost2_exec`
(`saveStage = true`). -/
private theorem segPostStage2_exec_core {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {p : RAMProgram (linkRegs R.r (r_A + 2))} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A) (saveStage : Bool) {base advBase : ℕ}
    {qBits respBits : List Bool} {k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hqLen : qBits.length ≤ P.n)
    (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (hAdvUnit : ProgAt p advBase
      (compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBase (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A))
    (hSeg : ProgAt p base
      ([ .const NativePhaseReloc.regTmp1 P.nAns,
         .branch (.lt NativePhaseReloc.regTmp1 NativePhaseReloc.regOutLen) (base + 3),
         .jump (base + 5 + 3 * P.wAns2) ] ++
       writeConstWordsCode NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2 P.ioOutBase (packBits P.w P.dAnsBits) ++
       ([ .const NativePhaseReloc.regOutPtr P.ioOutBase, .const NativePhaseReloc.regOutLen P.dAnsBits.length ] ++
         (if saveStage then [.copy NativePhaseReloc.regPaused NativePhaseReloc.regStage, .const NativePhaseReloc.regStage P.qSaveBase]
          else [.const NativePhaseReloc.regStage P.qSaveBase])) ++
       concatPackToACode (base + 5 + 3 * P.wAns2 + (if saveStage then 2 else 1)) ++
       [ if saveStage then .copy NativePhaseReloc.regStage NativePhaseReloc.regPaused
         else .const NativePhaseReloc.regStage P.qFuel₂,
         .jump (advDispBasePC advBase p_A) ]))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = base)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0) (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hALen : c.data.regs NativePhaseReloc.regALen = qBits.length)
    (hRet : c.data.regs NativePhaseReloc.regRetIdx = k)
    (hQSave : unpackWords P.w c.data.mem P.qSaveBase qBits.length = qBits)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regOutPtr) (c.data.regs NativePhaseReloc.regOutLen) = respBits)
    (hOutRange : P.bankBase ≤ c.data.regs NativePhaseReloc.regOutPtr ∧
      c.data.regs NativePhaseReloc.regOutPtr + wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) ≤ P.ioOutBase)
    (hAOutBank0 : c.data.regs NativePhaseReloc.regAOut +
      wordsFor P.w (qBits.length + (if respBits.length ≤ P.n then respBits else P.dAnsBits).length) ≤ P.bankBase)
    (hTime : c.time + (42 * P.n + 2 * P.w + (if saveStage then 19 else 18)) ≤ maxTime) :
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = advBase + pc_k + 1 ∧ c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * P.n + 2 * P.w + (if saveStage then 19 else 18)) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c'.data.regs NativePhaseReloc.regStage = (if saveStage then c.data.regs NativePhaseReloc.regStage else P.qFuel₂) ∧
      c'.data.regs (embA2 outLen_k) = (qBits ++ effResp).length ∧
      (∀ a < P.bankBase, c'.data.mem a = writeWords c.data.mem (c.data.regs NativePhaseReloc.regAOut) (packBits P.w (qBits ++ effResp)) a) ∧
      (∀ a, P.bankBase ≤ a → a < P.ioOutBase → c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ ([embA2 outLen_k, if saveStage then NativePhaseReloc.regPaused else NativePhaseReloc.regStage,
          NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen, NativePhaseReloc.regSrcB,
          NativePhaseReloc.regCur, NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro effResp
  have hF := hL.memFacts
  have hEffLen : effResp.length ≤ P.n := by
    dsimp [effResp]; split_ifs with hle; exact hle
    have := hL.hdAns; have := hL.hnMin; unfold ramWireMin at this; omega
  set packPC := base + 5 + 3 * P.wAns2
  have hLenWC : (writeConstWordsCode (r := linkRegs R.r (r_A + 2)) NativePhaseReloc.regTmp1 NativePhaseReloc.regTmp2
      P.ioOutBase (packBits P.w P.dAnsBits)).length = 3 * P.wAns2 := by simp [Link2Params.wAns2]
  obtain ⟨hS0_3, hTail2⟩ := ProgAt.split_append hSeg
  obtain ⟨hS0_2, hConcat0⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, hMid0⟩ := ProgAt.split_append hS0_2
  obtain ⟨hHdr, hWC0⟩ := ProgAt.split_append hS0_1
  have hMid : ProgAt p (base + 3 + 3 * P.wAns2)
      ([ .const NativePhaseReloc.regOutPtr P.ioOutBase, .const NativePhaseReloc.regOutLen P.dAnsBits.length ] ++
        (if saveStage then [.copy NativePhaseReloc.regPaused NativePhaseReloc.regStage, .const NativePhaseReloc.regStage P.qSaveBase]
         else [.const NativePhaseReloc.regStage P.qSaveBase])) :=
    progAt_right hS0_2 (by simp only [List.length_append, hLenWC]; dsimp only [List.length]; omega)
  obtain ⟨hSet2, hSetup0⟩ := ProgAt.split_append hMid
  obtain ⟨c_pk, eClamp, hpcPk, hqPk, htPk, htcPk, hPkOL, hPkUnp, hPkOP_lo, hPkOP_hi, hPkMemLo, hPkMemHi, hPkFr⟩ :=
    clampResp_exec_core (W := W) (maxTime := maxTime) hL false (base := base) (packPC := packPC)
      hHdr hWC0 hSet2 rfl c hpc hOutUnp hOutRange (by cases saveStage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hTime; clear * - hTime; omega))
  simp only [Bool.false_eq_true, ↓reduceIte] at hPkOL hPkUnp
  let setupIs : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    if saveStage then [.copy NativePhaseReloc.regPaused NativePhaseReloc.regStage, .const NativePhaseReloc.regStage P.qSaveBase]
    else [.const NativePhaseReloc.regStage P.qSaveBase]
  have hSetupLen : setupIs.length = if saveStage then 2 else 1 := by cases saveStage <;> rfl
  have hSetupTc : straightTouched setupIs c_pk.data c_pk.touched = c_pk.touched := by cases saveStage <;> rfl
  let p1 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨packPC + setupIs.length, straightData setupIs c_pk.data, c_pk.time + setupIs.length, c_pk.queries, c_pk.touched⟩
  have eSetup : ramExec (spec := W) P.w p maxTime c_pk = ramExec (spec := W) P.w p maxTime p1 := by
    have h0 := ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := setupIs)
      (AutoLinkNativeRamExec.ProgAt.congr_off hSetup0 (by dsimp [packPC]; omega)) hpcPk
      (by cases saveStage <;> exact ⟨hL.fits_le (by omega), trivial⟩)
      (by rw [hSetupLen]; cases saveStage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢; clear * - htPk hTime; omega))
    simpa [p1, hSetupTc] using h0
  have hp1_mem : p1.data.mem = c_pk.data.mem := straightData_mem_of_no_store setupIs c_pk.data (by cases saveStage <;> rfl)
  have hp1_FrPk : ∀ rg, rg ≠ NativePhaseReloc.regStage → (saveStage = true → rg ≠ NativePhaseReloc.regPaused) →
      p1.data.regs rg = c_pk.data.regs rg := fun rg hS hP => by
    cases saveStage
    · dsimp [p1, setupIs, straightData, RAMData.set]; exact Function.update_of_ne hS _ _
    · dsimp [p1, setupIs, straightData, RAMData.set]; rw [Function.update_of_ne hS, Function.update_of_ne (hP rfl)]
  have hp1_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regStage, NativePhaseReloc.regOutPtr,
      NativePhaseReloc.regOutLen, NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2] : List _) →
      (saveStage = true → rg ≠ NativePhaseReloc.regPaused) → p1.data.regs rg = c.data.regs rg := fun rg hrg hP => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hp1_FrPk rg hrg.1 hP).trans (hPkFr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hrg.2))
  have hp1_Stg : p1.data.regs NativePhaseReloc.regStage = P.qSaveBase := by cases saveStage <;> (dsimp [p1, setupIs]; ram_upd)
  have hp1_Paused : saveStage = true → p1.data.regs NativePhaseReloc.regPaused = c.data.regs NativePhaseReloc.regStage := by
    rintro rfl; dsimp [p1, setupIs]; ram_upd
    exact hPkFr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h) <;> ram_ne)
  have hp1_OP : p1.data.regs NativePhaseReloc.regOutPtr = c_pk.data.regs NativePhaseReloc.regOutPtr :=
    hp1_FrPk _ (by ram_ne) (fun _ => by ram_ne)
  have hp1_OL : p1.data.regs NativePhaseReloc.regOutLen = effResp.length :=
    (hp1_FrPk _ (by ram_ne) (fun _ => by ram_ne)).trans hPkOL
  have hp1_AL : p1.data.regs NativePhaseReloc.regALen = qBits.length :=
    (hp1_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne) (fun _ => by ram_ne)).trans hALen
  have hp1_AO : p1.data.regs NativePhaseReloc.regAOut = c.data.regs NativePhaseReloc.regAOut :=
    hp1_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne) (fun _ => by ram_ne)
  have hQWordsLt : wordsFor P.w qBits.length ≤ P.saveWords := by
    have := wordsFor_mono P.w (show qBits.length ≤ P.nIO by have := hL.hnIO_ge; omega); dsimp [Link2Params.saveWords]; omega
  have hFitTot : Fits P.w (qBits.length + effResp.length) :=
    hL.fits_small (by have := hL.hnMax; unfold ramWireMax at this; omega)
  have hAOutQLe : c.data.regs NativePhaseReloc.regAOut + wordsFor P.w qBits.length ≤ P.bankBase :=
    le_trans (Nat.add_le_add_left (wordsFor_mono P.w (Nat.le_add_right _ _)) _) hAOutBank0
  have hConcat : ProgAt p (packPC + setupIs.length) (concatPackToACode (packPC + setupIs.length)) := by
    rw [hSetupLen]; exact progAt_right hS0_3 (by
      cases saveStage <;> (simp only [List.length_append, hLenWC, Bool.false_eq_true, ↓reduceIte]; dsimp only [List.length, packPC]; omega))
  obtain ⟨p2, ecat, hpc2, hp2_SB, hp2_mem, hq2, htc2, ht2, hFr2⟩ :=
    concatPackToACode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by omega) hConcat p1 rfl
      ((hp1_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne) (fun _ => by ram_ne)).trans hZero)
      ((hp1_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne) (fun _ => by ram_ne)).trans hOne)
      ((hp1_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne) (fun _ => by ram_ne)).trans hW)
      (by right; rw [hp1_AO, hp1_Stg, hp1_AL]; omega) (by right; rw [hp1_AO, hp1_OP, hp1_AL, hp1_OL]; exact le_trans hAOutBank0 hPkOP_lo)
      (by rw [hp1_AL]; unfold Fits at hFitTot ⊢; omega) (by rw [hp1_Stg, hp1_AL]; exact hL.fits_le (by omega))
      (by rw [hp1_OL]; unfold Fits at hFitTot ⊢; omega) (by rw [hp1_OP, hp1_OL, ← hPkOL]; exact hL.fits_le (by omega))
      (by rw [hp1_AL, hp1_OL]; exact hFitTot) (by rw [hp1_AO, hp1_AL, hp1_OL]; exact hL.fits_le (by have hAO : c.data.regs NativePhaseReloc.regAOut + wordsFor P.w (qBits.length + effResp.length) ≤ P.bankBase := hAOutBank0; omega))
      (by rw [hp1_AL, hp1_OL]; dsimp [p1]; rw [hSetupLen]; cases saveStage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢; clear * - htPk hqLen hEffLen hTime; omega))
  have hp1_UnpQ : unpackWords P.w p1.data.mem (p1.data.regs NativePhaseReloc.regStage) (p1.data.regs NativePhaseReloc.regALen) = qBits := by
    rw [hp1_mem, hp1_Stg, hp1_AL]; exact (unpackWords_congr P.w _ _ fun q _ => hPkMemHi (P.qSaveBase + q) (by omega)).trans hQSave
  have hp1_UnpR : unpackWords P.w p1.data.mem (p1.data.regs NativePhaseReloc.regOutPtr) (p1.data.regs NativePhaseReloc.regOutLen) = effResp := by
    rw [hp1_mem, hp1_OP, hp1_OL, ← hPkOL]; exact hPkUnp
  rw [hp1_UnpQ, hp1_UnpR, hp1_AO, hp1_mem] at hp2_mem
  rw [hp1_UnpQ, hp1_UnpR] at hp2_SB
  rw [hp1_AL, hp1_OL] at ht2
  have hTail : ProgAt p (packPC + setupIs.length + 45)
      [ if saveStage then .copy NativePhaseReloc.regStage NativePhaseReloc.regPaused
        else .const NativePhaseReloc.regStage P.qFuel₂, .jump (advDispBasePC advBase p_A) ] :=
    AutoLinkNativeRamExec.ProgAt.congr_off hTail2 (by
      rw [hSetupLen]; cases saveStage <;>
        (simp only [List.length_append, hLenWC, NativePhaseReloc.concatPackToACode_length, Bool.false_eq_true, ↓reduceIte]; dsimp only [List.length, packPC]; omega))
  let tail1 : RAMInstr (linkRegs R.r (r_A + 2)) :=
    if saveStage then .copy NativePhaseReloc.regStage NativePhaseReloc.regPaused
    else .const NativePhaseReloc.regStage P.qFuel₂
  let p3 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨packPC + setupIs.length + 46, straightData [tail1] p2.data, p2.time + 1, p2.queries, p2.touched⟩
  have eTail1 : ramExec (spec := W) P.w p maxTime p2 = ramExec (spec := W) P.w p maxTime p3 := by
    have hST3 : straightTouched [tail1] p2.data p2.touched = p2.touched := by cases saveStage <;> rfl
    have h0 := ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := [tail1])
      (by exact (ProgAt.split_append (s₁ := [tail1]) hTail).1)
      (by omega) (by cases saveStage <;> [exact ⟨hL.hQFuelEq ▸ hL.hQFuelFits, trivial⟩; exact trivial])
      (by dsimp [p1] at ht2; rw [hSetupLen] at ht2; cases saveStage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hTime ht2 ⊢; dsimp only [List.length]; clear * - htPk ht2 hqLen hEffLen hTime; omega))
    simpa [p3, hST3] using h0
  have hp3_Fr2 : ∀ rg, rg ≠ NativePhaseReloc.regStage → p3.data.regs rg = p2.data.regs rg := fun rg hS =>
    straightData_regs_of_not_mem [tail1] p2.data rg (by cases saveStage <;> simpa [tail1, AutoLinkNativeRamExec.straightWrittenRegs] using hS)
  have hp3_mem : p3.data.mem = p2.data.mem := straightData_mem_of_no_store [tail1] p2.data (by cases saveStage <;> rfl)
  obtain ⟨c_end, edisp, hpcE, hmemE, hqE, htcE, htE, houtE, hFrE⟩ :=
    dispatchReturn_exec (W := W) (maxTime := maxTime) hL hAdvUnit hkLt hSite p3
      (by simpa [p3, Nat.add_assoc] using hTail 1 (by simp))
      ((hp3_Fr2 _ (by ram_ne)).trans ((hFr2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)).trans
        ((hp1_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne) (fun _ => by ram_ne)).trans hRet)))
      (by dsimp [p3, p1] at ht2 ⊢; rw [hSetupLen] at ht2; cases saveStage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hTime ht2 ⊢; clear * - htPk ht2 hqLen hEffLen hTime; omega))
  have hAOBank : c.data.regs NativePhaseReloc.regAOut + wordsFor P.w (qBits.length + effResp.length) ≤ P.bankBase := hAOutBank0
  refine ⟨c_end, eClamp.trans (eSetup.trans (ecat.trans (eTail1.trans edisp))), hpcE,
    by rw [hqE]; exact hq2.trans hqPk,
    by dsimp [p3, p1] at ht2 htE; rw [hSetupLen] at ht2; cases saveStage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at ht2 htE ⊢; clear * - htPk ht2 htE hqLen hEffLen; omega),
    by
      rw [htcE]; dsimp only [p3]; rw [hp1_Stg, hp1_AL, hp1_OP, hp1_OL, ← hPkOL, hp1_AO] at htc2
      intro x hx; rcases Finset.mem_union.1 (htc2 hx) with hx2a | hxW
      · rcases Finset.mem_union.1 hx2a with hx2b | hxR2
        · rcases Finset.mem_union.1 hx2b with hx1 | hxR1
          · exact htcPk hx1
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxR1; omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxR2; omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxW; rw [hPkOL] at hxW; omega⟩),
    by
      rw [hFrE _ (by ram_ne) (by ram_ne [embA2])]
      cases saveStage
      · dsimp [p3, tail1]; ram_upd
      · dsimp [p3, tail1]; ram_upd
        rw [hFr2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)]
        exact hp1_Paused rfl,
    by rw [houtE, hp3_Fr2 _ (by ram_ne), hp2_SB],
    fun a ha => by
      rw [hmemE, hp3_mem, hp2_mem]
      by_cases haW : c.data.regs NativePhaseReloc.regAOut ≤ a ∧
          a < c.data.regs NativePhaseReloc.regAOut + (packBits P.w (qBits ++ effResp)).length
      · have hk : a - c.data.regs NativePhaseReloc.regAOut < (packBits P.w (qBits ++ effResp)).length := by omega
        have h1 := writeWords_in c_pk.data.mem (c.data.regs NativePhaseReloc.regAOut) (packBits P.w (qBits ++ effResp)) _ hk
        have h2 := writeWords_in c.data.mem (c.data.regs NativePhaseReloc.regAOut) (packBits P.w (qBits ++ effResp)) _ hk
        rw [Nat.add_sub_cancel' haW.1] at h1 h2; exact h1.trans h2.symm
      · rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega)]; exact hPkMemLo a (by omega),
    fun a haLo haHi => by
      rw [hmemE, hp3_mem, hp2_mem, writeWords_out _ _ _ a (Or.inr (by rw [packBits_length (by omega), List.length_append]; omega))]
      exact hPkMemLo a haHi,
    fun a ha => by
      rw [hmemE, hp3_mem, hp2_mem, writeWords_out _ _ _ a (Or.inr (by rw [packBits_length (by omega), List.length_append]; omega))]
      exact hPkMemHi a ha,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      by_cases hStg : rg = NativePhaseReloc.regStage
      · subst hStg; cases saveStage
        · exact absurd rfl hrg.2.1
        · rw [hFrE _ (by ram_ne) (by ram_ne [embA2])]; dsimp [p3, tail1]; ram_upd
          rw [hFr2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)]
          exact hp1_Paused rfl
      · rw [hFrE rg hrg.2.2.2.2.2.2.1 hrg.1, hp3_Fr2 rg hStg,
          hFr2 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2⟩)]
        exact hp1_Fr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hStg, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1⟩)
          (fun hT => by subst hT; exact hrg.2.1)⟩

/-- **Glue 11 (`segPostRes2_exec`):** executes `segPostRes2` + `compileAdvUnit` return dispatch
(`P.postResPC₂ R → P.advBasePC₂ R + pc_k + 1`), clamping `respBits` to `P.dAnsBits` iff
`respBits.length > P.n`, packing `qBits ++ effResp` at `regAOut` in bank 0, loading
`regStage := P.qFuel₂`, and returning to `P.advBasePC₂ R + pc_k + 1` in `≤ 42 * P.n + 2 * P.w + 18` steps. -/
theorem segPostRes2_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {qBits respBits : List Bool}
    {k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hqLen : qBits.length ≤ P.n)
    (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.postResPC₂ R)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0)
    (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hALen : c.data.regs NativePhaseReloc.regALen = qBits.length)
    (hRet : c.data.regs NativePhaseReloc.regRetIdx = k)
    (hQSave : unpackWords P.w c.data.mem P.qSaveBase qBits.length = qBits)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regOutPtr)
      (c.data.regs NativePhaseReloc.regOutLen) = respBits)
    (hOutRange : P.bankBase ≤ c.data.regs NativePhaseReloc.regOutPtr ∧
      c.data.regs NativePhaseReloc.regOutPtr +
        wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) ≤ P.ioOutBase)
    (hAOutBank0 : c.data.regs NativePhaseReloc.regAOut +
      wordsFor P.w (qBits.length + (if respBits.length ≤ P.n then respBits else P.dAnsBits).length) ≤
        P.bankBase)
    (hTime : c.time + (42 * P.n + 2 * P.w + 18) ≤ maxTime) :
    let p := linkProg2 P R p_A
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.advBasePC₂ R + pc_k + 1 ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * P.n + 2 * P.w + 18) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c'.data.regs NativePhaseReloc.regStage = P.qFuel₂ ∧
      c'.data.regs (embA2 outLen_k) = (qBits ++ effResp).length ∧
      (∀ a < P.bankBase,
        c'.data.mem a =
          writeWords c.data.mem (c.data.regs NativePhaseReloc.regAOut)
            (packBits P.w (qBits ++ effResp)) a) ∧
      (∀ a, P.bankBase ≤ a → a < P.ioOutBase → c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [embA2 outLen_k, NativePhaseReloc.regStage, NativePhaseReloc.regOutPtr,
          NativePhaseReloc.regOutLen, NativePhaseReloc.regSrcB, NativePhaseReloc.regCur,
          NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p effResp
  obtain ⟨_, _, _, hSeg, _, _, _, _, _, _, _, hAdvUnit, _⟩ := linkProg2_segments P R p_A
  exact segPostStage2_exec_core (W := W) (maxTime := maxTime) hL false hqLen hkLt hSite hAdvUnit hSeg
    c hpc hZero hOne hW hALen hRet hQSave hOutUnp hOutRange hAOutBank0 hTime

/-- **Glue 12 (`segQPre2_pos_exec`):** executes `segQPre2` (`P.qHandlerPC₂ R → P.postRelocPC₂ R`)
when `0 < c.data.regs regStage`, saving `qBits` at `P.qSaveBase` and loading `qBits` into bank 1
for `R.handlePostP` in `≤ 42 * qBits.length + 12` steps. -/
theorem segQPre2_pos_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {qBits : List Bool} {c_R0 : RAMCfg R.r}
    (hqLen : qBits.length ≤ P.n)
    (hLoadR : ramLoad P.w snap_R qBits = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.qHandlerPC₂ R)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0)
    (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hBank : c.data.regs NativePhaseReloc.regBank = P.bankBase)
    (hBankSz : c.data.regs NativePhaseReloc.regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hStagePos : 0 < c.data.regs NativePhaseReloc.regStage)
    (hStageFit : Fits P.w (c.data.regs NativePhaseReloc.regStage))
    (hQUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regAPtr)
      (c.data.regs NativePhaseReloc.regALen) = qBits)
    (hQInBank0 : c.data.regs NativePhaseReloc.regAPtr +
      wordsFor P.w (c.data.regs NativePhaseReloc.regALen) ≤ P.bankBase)
    (hTime : c.time + (42 * qBits.length + 12) ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.postRelocPC₂ R ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * qBits.length + 12) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs NativePhaseReloc.regStage = c.data.regs NativePhaseReloc.regStage - 1 ∧
      unpackWords P.w c'.data.mem P.qSaveBase qBits.length = qBits ∧
      (∀ a < P.bankBase, c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase + P.saveWords ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [NativePhaseReloc.regStage, NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen,
          NativePhaseReloc.regSrcB, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p
  obtain ⟨_, _, _, _, hSeg, _⟩ := linkProg2_segments P R p_A
  obtain ⟨hS0123, hP_loadB⟩ := ProgAt.split_append hSeg
  obtain ⟨hS012, hP_strQ⟩ := ProgAt.split_append hS0123
  obtain ⟨hS01, hP_csts⟩ := ProgAt.split_append hS012
  obtain ⟨hP_hdr, _⟩ := ProgAt.split_append hS01
  obtain ⟨_, hCsts2⟩ := ProgAt.split_append (s₁ := [.jump (P.finPrepPC₂ R)]) (by simpa [Nat.add_assoc] using hP_csts)
  exact segQPre_pos_exec_core (W := W) (maxTime := maxTime) hL (midOff := 7) hqLen hLoadR hP_hdr
    (by simpa [Nat.add_assoc] using hCsts2) (by simpa [Nat.add_assoc] using hP_strQ)
    (by simpa [Nat.add_assoc] using hP_loadB) c hpc hZero hOne hW hBank hBankSz hCaps hRegsR hMemR
    hStagePos hStageFit hQUnp hQInBank0 hTime

/-- **Glue 13 (`segPostPost2_exec`):** executes `segPostPost2` + `compileAdvUnit` return dispatch
(`P.postPostPC₂ R → P.advBasePC₂ R + pc_k + 1`), clamping `respBits` to `P.dAnsBits` iff
`respBits.length > P.n`, packing `qBits ++ effResp` at `regAOut` in bank 0, preserving `regStage`,
and returning to `P.advBasePC₂ R + pc_k + 1` in `≤ 42 * P.n + 2 * P.w + 19` steps. -/
theorem segPostPost2_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {qBits respBits : List Bool}
    {k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hqLen : qBits.length ≤ P.n)
    (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.postPostPC₂ R)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0)
    (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hALen : c.data.regs NativePhaseReloc.regALen = qBits.length)
    (hRet : c.data.regs NativePhaseReloc.regRetIdx = k)
    (hQSave : unpackWords P.w c.data.mem P.qSaveBase qBits.length = qBits)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regOutPtr)
      (c.data.regs NativePhaseReloc.regOutLen) = respBits)
    (hOutRange : P.bankBase ≤ c.data.regs NativePhaseReloc.regOutPtr ∧
      c.data.regs NativePhaseReloc.regOutPtr +
        wordsFor P.w (c.data.regs NativePhaseReloc.regOutLen) ≤ P.ioOutBase)
    (hAOutBank0 : c.data.regs NativePhaseReloc.regAOut +
      wordsFor P.w (qBits.length + (if respBits.length ≤ P.n then respBits else P.dAnsBits).length) ≤
        P.bankBase)
    (hTime : c.time + (42 * P.n + 2 * P.w + 19) ≤ maxTime) :
    let p := linkProg2 P R p_A
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.advBasePC₂ R + pc_k + 1 ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * P.n + 2 * P.w + 19) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c'.data.regs NativePhaseReloc.regStage = c.data.regs NativePhaseReloc.regStage ∧
      c'.data.regs (embA2 outLen_k) = (qBits ++ effResp).length ∧
      (∀ a < P.bankBase,
        c'.data.mem a =
          writeWords c.data.mem (c.data.regs NativePhaseReloc.regAOut)
            (packBits P.w (qBits ++ effResp)) a) ∧
      (∀ a, P.bankBase ≤ a → a < P.ioOutBase → c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [embA2 outLen_k, NativePhaseReloc.regPaused, NativePhaseReloc.regOutPtr,
          NativePhaseReloc.regOutLen, NativePhaseReloc.regSrcB, NativePhaseReloc.regCur,
          NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p effResp
  obtain ⟨_, _, _, _, _, _, hSeg, _, _, _, _, hAdvUnit, _⟩ := linkProg2_segments P R p_A
  exact segPostStage2_exec_core (W := W) (maxTime := maxTime) hL true hqLen hkLt hSite hAdvUnit hSeg
    c hpc hZero hOne hW hALen hRet hQSave hOutUnp hOutRange hAOutBank0 hTime

/-- **Glue 14a (`segFinPrep2_exec`):** executes the 52-instruction `finPrep` tail of
`segHAndFinPrep2` (`P.finPrepPC₂ R → P.finRelocPC₂ R`), assembling
`(1 + bs₂.length) :: packBits P.w ([b] ++ bs₂)` at `P.bankBase` from `P.bSaveBase` and
`P.x2SaveBase` (`PhaseRel` for `R.finishP`) in `≤ 21 * bs₂.length + 34` steps. -/
theorem segFinPrep2_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {b : Bool} {bs₂ : List Bool} {c_R0 : RAMCfg R.r}
    (hbs₂ : bs₂.length ≤ P.nIO)
    (hLoadR : ramLoad P.w snap_R (BitCodec.encode b ++ bs₂) = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.finPrepPC₂ R)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0)
    (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hBank : c.data.regs NativePhaseReloc.regBank = P.bankBase)
    (hBankSz : c.data.regs NativePhaseReloc.regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hBSave : unpackWords P.w c.data.mem P.bSaveBase 1 = [b])
    (hX2Len : c.data.mem P.x2SaveBase = bs₂.length)
    (hX2Unp : unpackWords P.w c.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂)
    (hTime : c.time + (21 * bs₂.length + 34) ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.finRelocPC₂ R ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * bs₂.length + 34) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [NativePhaseReloc.regStage, NativePhaseReloc.regSrcB, NativePhaseReloc.regOutLen,
          NativePhaseReloc.regOutPtr, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p
  have hF := hL.memFacts
  have hEncB : BitCodec.encode b = [b] := rfl
  rw [hEncB] at hLoadR
  obtain ⟨_, _, _, _, _, _, _, hSeg, _⟩ := linkProg2_segments P R p_A
  set fp := P.finPrepPC₂ R
  obtain ⟨hS0_3, hStr2_0⟩ := ProgAt.split_append hSeg
  obtain ⟨hS0_2, hCstX2_0⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, hStr1_0⟩ := ProgAt.split_append hS0_2
  obtain ⟨_, hPre7_0⟩ := ProgAt.split_append hS0_1
  let pre4 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .const NativePhaseReloc.regTmp1 P.x2SaveBase,
      .load NativePhaseReloc.regStage NativePhaseReloc.regTmp1,
      .bin .add NativePhaseReloc.regTmp1 NativePhaseReloc.regStage NativePhaseReloc.regOne,
      .store NativePhaseReloc.regBank NativePhaseReloc.regTmp1 ]
  let pre3 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [ .bin .add NativePhaseReloc.regSrcB NativePhaseReloc.regBank NativePhaseReloc.regOne,
      .const NativePhaseReloc.regOutLen 0,
      .const NativePhaseReloc.regOutPtr P.bSaveBase ]
  obtain ⟨hPre4, hPre3⟩ := ProgAt.split_append (s₁ := pre4) (s₂ := pre3)
    (AutoLinkNativeRamExec.ProgAt.congr_off hPre7_0 (by dsimp only [fp, Link2Params.finPrepPC₂, packBoolBitCode, List.length]))
  let s4 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨fp + 4, straightData pre4 c.data, c.time + 4, c.queries, straightTouched pre4 c.data c.touched⟩
  have hFit1Bs2 : Fits P.w (bs₂.length + 1) := lt_of_le_of_lt (Nat.succ_le_succ hbs₂) hL.hNIO1Fits
  have ePre4 : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s4 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := pre4) hPre4 hpc
      ⟨hL.fits_le (by omega),
       by ram_upd; rw [hX2Len, hOne]; exact hFit1Bs2, trivial⟩ (by dsimp [pre4]; omega)
  let m1 := Function.update c.data.mem P.bankBase (bs₂.length + 1)
  have hs4_mem : s4.data.mem = m1 := by
    dsimp only [s4, pre4, m1]; ram_upd; rw [hBank, hX2Len, hOne]
  have hs4_tc : s4.touched = insert P.bankBase (insert P.x2SaveBase c.touched) := by
    dsimp only [s4, pre4, straightTouched]; ram_upd; rw [hBank]
  have hs4_Fr : ∀ rg, rg ≠ NativePhaseReloc.regTmp1 → rg ≠ NativePhaseReloc.regStage →
      s4.data.regs rg = c.data.regs rg := fun rg h1 h2 =>
    straightData_regs_of_not_mem pre4 c.data rg (by simp only [pre4, AutoLinkNativeRamExec.straightWrittenRegs, List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl|rfl|rfl) <;> contradiction)
  have hs4_Stg : s4.data.regs NativePhaseReloc.regStage = bs₂.length := by dsimp [s4, pre4]; ram_upd; exact hX2Len
  have hs4_Bank : s4.data.regs NativePhaseReloc.regBank = P.bankBase := (hs4_Fr _ (by ram_ne) (by ram_ne)).trans hBank
  have hs4_One : s4.data.regs NativePhaseReloc.regOne = 1 := (hs4_Fr _ (by ram_ne) (by ram_ne)).trans hOne
  let s7 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨fp + 7, straightData pre3 s4.data, s4.time + 3, s4.queries, s4.touched⟩
  have ePre3 : ramExec (spec := W) P.w p maxTime s4 = ramExec (spec := W) P.w p maxTime s7 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := pre3)
      (AutoLinkNativeRamExec.ProgAt.congr_off hPre3 (by dsimp only [fp, Link2Params.finPrepPC₂, pre4, List.length])) rfl
      ⟨by ram_upd; rw [hs4_Bank, hs4_One]; exact hL.fits_le (by omega),
       hL.fits_le (by omega), hL.fits_le (by omega), trivial⟩ (by dsimp [s4, pre3]; omega)
  have ePre7 : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s7 := ePre4.trans ePre3
  have hs7_mem : s7.data.mem = m1 := (straightData_mem_of_no_store pre3 s4.data rfl).trans hs4_mem
  have hs7_tc : s7.touched = insert P.bankBase (insert P.x2SaveBase c.touched) := hs4_tc
  have hs7_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regTmp1, NativePhaseReloc.regStage, NativePhaseReloc.regSrcB,
      NativePhaseReloc.regOutLen, NativePhaseReloc.regOutPtr] : List _) → s7.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (straightData_regs_of_not_mem pre3 s4.data rg (by simp only [pre3, AutoLinkNativeRamExec.straightWrittenRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2⟩)).trans
      (hs4_Fr rg hrg.1 hrg.2.1)
  have hOneNotMut : NativePhaseReloc.regOne ∉ ([NativePhaseReloc.regOutLen, NativePhaseReloc.regCur,
      NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List (Fin (linkRegs R.r (r_A + 2)))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne
  have hStgNotMut : NativePhaseReloc.regStage ∉ ([NativePhaseReloc.regOutLen, NativePhaseReloc.regCur,
      NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] : List (Fin (linkRegs R.r (r_A + 2)))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne
  have hwf1_eq : wordsFor P.w 1 = 1 := by
    have hw64 := hL.hw64; have hle := wordsFor_le_one_of_le (w := P.w) (k := 1) (by omega) (by omega)
    have hge : 1 ≤ wordsFor P.w 1 := by unfold wordsFor; rw [ite_eq_right_iff.2 fun _ => by omega]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    omega
  have hs7_Z : s7.data.regs NativePhaseReloc.regZero = 0 := (hs7_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)).trans hZero
  have hs7_1 : s7.data.regs NativePhaseReloc.regOne = 1 := (hs7_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)).trans hOne
  have hs7_W : s7.data.regs NativePhaseReloc.regW = P.w := (hs7_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)).trans hW
  have hs7_OP : s7.data.regs NativePhaseReloc.regOutPtr = P.bSaveBase := by dsimp [s7, pre3]; ram_upd
  have hs7_OL : s7.data.regs NativePhaseReloc.regOutLen = 0 := by dsimp [s7, pre3]; ram_upd
  have hs7_SB : s7.data.regs NativePhaseReloc.regSrcB = P.bankBase + 1 := by dsimp [s7, pre3]; ram_upd; rw [hs4_Bank, hs4_One]
  have hs7_Stg : s7.data.regs NativePhaseReloc.regStage = bs₂.length := by
    exact (straightData_regs_of_not_mem pre3 s4.data _ (by simp only [pre3, AutoLinkNativeRamExec.straightWrittenRegs, List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h) <;> ram_ne)).trans hs4_Stg
  have hs7_UnpB : unpackWords P.w s7.data.mem P.bSaveBase 1 = [b] := by
    rw [hs7_mem]; exact (unpackWords_congr P.w _ _ fun q _ => Function.update_of_ne (by omega) _ _).trans hBSave
  obtain ⟨c₁, es_b, hpc1, hc1_OL, hc1_mem, hq1, htc1, ht1, hFr1⟩ :=
    streamAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by omega)
      (streamAppendRegs_finPrep R.r r_A NativePhaseReloc.regOne hOneNotMut)
      (AutoLinkNativeRamExec.ProgAt.congr_off hStr1_0 (by simp only [List.length_append]; dsimp only [fp, Link2Params.finPrepPC₂, packBoolBitCode, List.length]))
      m1 [] s7 rfl hs7_Z hs7_1 hs7_W (by simp [hs7_OL]) (by rw [hs7_mem, packBits_nil, writeWords_nil])
      (by right; rw [hs7_SB, hs7_OP, hs7_1]; simp only [List.length_nil, Nat.zero_add, hwf1_eq]; omega)
      (by rw [hs7_1]; exact hL.fits_small (by decide))
      (by rw [hs7_OP, hs7_1, hwf1_eq]; exact hL.fits_le (by omega))
      (by simp [hs7_1]; exact hL.fits_small (by decide))
      (by simp [hs7_SB, hs7_1, hwf1_eq]; exact hL.fits_le (by omega))
      (by change s7.time + (21 * s7.data.regs NativePhaseReloc.regOne + 2) ≤ maxTime; rw [hs7_1]; dsimp [s7, s4]; omega)
  rw [hs7_OP, hs7_1, hs7_SB, hs7_UnpB, List.nil_append] at hc1_mem
  rw [hs7_1, List.length_nil, Nat.zero_add] at hc1_OL
  let c₂ : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨fp + 30, c₁.data.set NativePhaseReloc.regOutPtr (P.x2SaveBase + 1), c₁.time + 1, c₁.queries, c₁.touched⟩
  have ec2 : ramExec (spec := W) P.w p maxTime c₁ = ramExec (spec := W) P.w p maxTime c₂ := by
    have hR := AutoLinkNativeRamExec.ProgAt.congr_off hCstX2_0 (by
      simp only [List.length_append, NativePhaseReloc.streamAppendCode_length]; dsimp only [fp, Link2Params.finPrepPC₂, packBoolBitCode, List.length])
    have h0 := exec_const (spec := W) (w := P.w) (maxTime := maxTime) c₁ (by rw [show c₁.pc = fp + 29 by omega]; exact hR 0 (by simp))
      (hL.fits_le (by omega)) (by rw [hs7_1] at ht1; dsimp [s7, s4] at ht1; clear * - ht1 hTime; omega)
    simpa [c₂, show c₁.pc = fp + 29 by omega] using h0
  have hc2_Fr1 : ∀ rg, rg ≠ NativePhaseReloc.regOutPtr → c₂.data.regs rg = c₁.data.regs rg := fun rg hne => by
    dsimp [c₂, RAMData.set]; exact Function.update_of_ne hne _ _
  have hc2_Stg : c₂.data.regs NativePhaseReloc.regStage = bs₂.length :=
    (hc2_Fr1 _ (by ram_ne)).trans ((hFr1 _ hStgNotMut).trans hs7_Stg)
  have hc2_SB : c₂.data.regs NativePhaseReloc.regSrcB = P.bankBase + 1 :=
    (hc2_Fr1 _ (by ram_ne)).trans ((hFr1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)).trans hs7_SB)
  have hc2_OP : c₂.data.regs NativePhaseReloc.regOutPtr = P.x2SaveBase + 1 := by dsimp only [c₂]; ram_upd
  have hTotWordsLe : 1 + wordsFor P.w (1 + bs₂.length) ≤ P.saveWords := by
    have hwf : wordsFor P.w (1 + bs₂.length) ≤ wordsFor P.w P.nIO + 1 := by
      unfold wordsFor; rw [ite_eq_right_iff.2 fun _ => by omega, ite_eq_right_iff.2 fun _ => by omega]
      calc (1 + bs₂.length + P.w - 1) / P.w ≤ ((P.nIO + P.w - 1) + P.w) / P.w := Nat.div_le_div_right (by omega)
        _ = (P.nIO + P.w - 1) / P.w + 1 := Nat.add_div_right _ (by omega)
    dsimp [Link2Params.saveWords]; omega
  have hX2WordsLe : 1 + wordsFor P.w bs₂.length ≤ P.saveWords := by
    have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; omega
  obtain ⟨c₃, es_x2, hpc3, _, hc3_mem, hq3, htc3, ht3, hFr3⟩ :=
    streamAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by omega)
      (streamAppendRegs_finPrep R.r r_A NativePhaseReloc.regStage hStgNotMut)
      (AutoLinkNativeRamExec.ProgAt.congr_off hStr2_0 (by
        simp only [List.length_append, NativePhaseReloc.streamAppendCode_length]; dsimp only [fp, Link2Params.finPrepPC₂, packBoolBitCode, List.length]))
      m1 [b] c₂ rfl
      ((hc2_Fr1 _ (by ram_ne)).trans ((hFr1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)).trans hs7_Z))
      ((hc2_Fr1 _ (by ram_ne)).trans ((hFr1 _ hOneNotMut).trans hs7_1))
      ((hc2_Fr1 _ (by ram_ne)).trans ((hFr1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;> ram_ne)).trans hs7_W))
      ((hc2_Fr1 _ (by ram_ne)).trans hc1_OL) (by rw [hc2_SB]; exact hc1_mem)
      (by right; rw [hc2_SB, hc2_OP, hc2_Stg]; simp only [List.length_singleton]; omega)
      (by rw [hc2_Stg]; unfold Fits at hFit1Bs2 ⊢; omega)
      (by rw [hc2_OP, hc2_Stg]; exact hL.fits_le (by omega))
      (by rw [hc2_Stg]; simpa [Nat.add_comm] using hFit1Bs2)
      (by rw [hc2_SB, hc2_Stg]; simp only [List.length_singleton]; exact hL.fits_le (by omega))
      (by change c₂.time + (21 * c₂.data.regs NativePhaseReloc.regStage + 2) ≤ maxTime
          rw [hc2_Stg]; rw [hs7_1] at ht1; dsimp [c₂, s7, s4] at ht1 ⊢; clear * - ht1 hTime; omega)
  have hc2_UnpX2 : unpackWords P.w c₂.data.mem (c₂.data.regs NativePhaseReloc.regOutPtr) (c₂.data.regs NativePhaseReloc.regStage) = bs₂ := by
    rw [hc2_OP, hc2_Stg]
    refine (unpackWords_congr P.w _ _ fun q _ => ?_).trans hX2Unp
    dsimp [c₂]; rw [hc1_mem, writeWords_out _ (P.bankBase + 1) _ _ (Or.inr (by rw [packBits_length (by omega)]; simp only [List.length_singleton, hwf1_eq]; omega))]
    exact Function.update_of_ne (by omega) _ _
  rw [hc2_UnpX2, hc2_SB] at hc3_mem
  have hc3_Fr : ∀ rg, rg ∉ ([NativePhaseReloc.regStage, NativePhaseReloc.regSrcB, NativePhaseReloc.regOutLen,
      NativePhaseReloc.regOutPtr, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2,
      NativePhaseReloc.regTmp3] : List _) → c₃.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rw [hFr3 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2⟩),
      hc2_Fr1 rg hrg.2.2.2.1,
      hFr1 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2⟩),
      hs7_Fr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hrg.2.2.2.2.2.1, hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1⟩)]
  obtain ⟨_, _, _, hcR_regs, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  refine ⟨c₃, ePre7.trans (es_b.trans (ec2.trans es_x2)),
    by dsimp [fp, Link2Params.finRelocPC₂] at hpc3 ⊢; omega,
    hq3.trans hq1,
    by rw [hc2_Stg] at ht3; rw [hs7_1] at ht1; dsimp [c₂, s7, s4] at ht1 ht3; clear * - ht1 ht3; omega,
    by
      rw [hc2_OP, hc2_Stg, hc2_SB] at htc3; rw [hs7_OP, hs7_1, hs7_SB] at htc1
      intro x hx; rcases Finset.mem_union.1 (htc3 hx) with hx2 | hxW2
      · rcases Finset.mem_union.1 hx2 with hx2' | hxR2
        · rcases Finset.mem_union.1 (htc1 hx2') with hx7 | hxW1
          · rcases Finset.mem_union.1 hx7 with hx7' | hxR1
            · rw [hs7_tc] at hx7'; simp only [Finset.mem_insert] at hx7'
              rcases hx7' with rfl | rfl | hxC
              · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
              · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
              · exact Finset.mem_union_left _ hxC
            · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico, hwf1_eq] at hxR1; omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by simp only [List.length_nil, Nat.zero_add, hwf1_eq, Finset.mem_Ico] at hxW1; omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hxR2; omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by simp only [List.length_singleton, Finset.mem_Ico] at hxW2; omega⟩),
    ⟨(hc3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hZero,
     (hc3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hOne,
     (hc3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hBank,
     (hc3_Fr _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)).trans hBankSz,
     fun j => by rw [hc3_Fr (capReg j) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne)]; exact hCaps j,
     fun i => by rw [hc3_Fr (fR i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h|h|h|h) <;> ram_ne), hRegsR i, hcR_regs i],
     fun a ha => by
       rw [hc3_mem, hcR_mem]; simp only [List.singleton_append]
       rcases a with _ | a'
       · simp only [Nat.add_zero]
         rw [writeWords_out _ (P.bankBase + 1) _ P.bankBase (Or.inl (by omega))]
         dsimp [m1]; rw [Function.update_self]
         have h0 := writeWords_in snap_R.data.mem 0 ((b :: bs₂).length :: packBits P.w (b :: bs₂)) 0 (by simp)
         simpa [List.length_cons] using h0.symm
       · by_cases haL : a' < (packBits P.w (b :: bs₂)).length
         · have h1 := writeWords_in m1 (P.bankBase + 1) (packBits P.w (b :: bs₂)) a' haL
           have h2 := writeWords_in snap_R.data.mem 0 ((b :: bs₂).length :: packBits P.w (b :: bs₂)) (a' + 1) (by simp [haL])
           rw [show P.bankBase + (a' + 1) = P.bankBase + 1 + a' by omega]; rw [Nat.zero_add] at h2
           exact h1.trans h2.symm
         · rw [writeWords_out _ (P.bankBase + 1) _ _ (Or.inr (by omega)),
             writeWords_out _ 0 _ (a' + 1) (Or.inr (by simp; omega))]
           dsimp [m1]; rw [Function.update_of_ne (by omega)]; exact hMemR (a' + 1) ha⟩,
    hc3_Fr⟩

/-- **Glue 14b (`segHAndFinPrep2_from_h_exec`):** executes the full 56-instruction `segHAndFinPrep2`
(`P.hHandlerPC₂ R → P.finRelocPC₂ R`) when Stage-2 `p_A` halts with `b`, packing `[b]` into
`P.bSaveBase` and running `segFinPrep2_exec` in `≤ 21 * bs₂.length + 38` steps. -/
theorem segHAndFinPrep2_from_h_exec {P : Link2Params} {R : TwoStageRAMTransducer}
    {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}
    (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {b : Bool} {rem bs₂ : List Bool} {c_R0 : RAMCfg R.r}
    (hbs₂ : bs₂.length ≤ P.nIO)
    (hLoadR : ramLoad P.w snap_R (BitCodec.encode b ++ bs₂) = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = P.hHandlerPC₂ R)
    (hZero : c.data.regs NativePhaseReloc.regZero = 0)
    (hOne : c.data.regs NativePhaseReloc.regOne = 1)
    (hW : c.data.regs NativePhaseReloc.regW = P.w)
    (hBank : c.data.regs NativePhaseReloc.regBank = P.bankBase)
    (hBankSz : c.data.regs NativePhaseReloc.regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hAPtrBank0 : c.data.regs NativePhaseReloc.regAPtr < P.bankBase)
    (hDec : BitCodec.decode (α := Bool)
      (unpackWords P.w c.data.mem (c.data.regs NativePhaseReloc.regAPtr)
        (c.data.regs NativePhaseReloc.regALen)) = some (b, rem))
    (hX2Len : c.data.mem P.x2SaveBase = bs₂.length)
    (hX2Unp : unpackWords P.w c.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂)
    (hTime : c.time + (21 * bs₂.length + 38) ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.finRelocPC₂ R ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * bs₂.length + 38) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [NativePhaseReloc.regStage, NativePhaseReloc.regSrcB, NativePhaseReloc.regOutLen,
          NativePhaseReloc.regOutPtr, NativePhaseReloc.regCur, NativePhaseReloc.regTmp1,
          NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p
  have hF := hL.memFacts
  obtain ⟨_, _, hBitPack⟩ := unpackWords_head_of_decode_bool hF.1 c.data.mem
    (c.data.regs NativePhaseReloc.regAPtr) (c.data.regs NativePhaseReloc.regALen) hDec
  have hEncB : BitCodec.encode b = [b] := rfl
  rw [hEncB] at hBitPack
  obtain ⟨_, _, _, _, _, _, _, hSeg, _⟩ := linkProg2_segments P R p_A
  obtain ⟨hS0_3, _⟩ := ProgAt.split_append hSeg
  obtain ⟨hS0_2, _⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, _⟩ := ProgAt.split_append hS0_2
  obtain ⟨hPB, _⟩ := ProgAt.split_append hS0_1
  obtain ⟨c₁, epb, hpc1, hmem1, hq1, htc1, ht1, _, hFr1⟩ :=
    packBoolBitCode_exec (spec := W) (w := P.w) (maxTime := maxTime) hF.1
      NativePhaseReloc.regOne NativePhaseReloc.regAPtr NativePhaseReloc.regCur NativePhaseReloc.regTmp1
      (nd_pb R.r r_A) P.bSaveBase (P.hHandlerPC₂ R) (hL.fits_le (by omega)) hPB c hpc hOne (by omega)
  obtain ⟨c₂, efp, hpc2, hq2, ht2, htc2, hRel2, hFr2⟩ :=
    segFinPrep2_exec (W := W) (maxTime := maxTime) hL hbs₂ hLoadR c₁ hpc1
      ((hFr1 _ (by ram_ne) (by ram_ne)).trans hZero) ((hFr1 _ (by ram_ne) (by ram_ne)).trans hOne)
      ((hFr1 _ (by ram_ne) (by ram_ne)).trans hW) ((hFr1 _ (by ram_ne) (by ram_ne)).trans hBank)
      ((hFr1 _ (by ram_ne) (by ram_ne)).trans hBankSz)
      (fun j => by rw [hFr1 (capReg j) (by ram_ne) (by ram_ne)]; exact hCaps j)
      (fun i => by rw [hFr1 (fR i) (by ram_ne) (by ram_ne)]; exact hRegsR i)
      (fun a ha => by rw [hmem1, writeWords_out _ P.bSaveBase _ _ (Or.inl (by omega))]; exact hMemR a ha)
      (by rw [hmem1]; change unpackWords P.w (writeWords c.data.mem P.bSaveBase [_]) P.bSaveBase [b].length = [b]
          rw [hBitPack]; exact unpackWords_writeWords_packBits (by omega) c.data.mem P.bSaveBase [b])
      (by rw [hmem1, writeWords_out _ P.bSaveBase _ P.x2SaveBase (Or.inr (by simp; omega))]; exact hX2Len)
      ((unpackWords_congr P.w _ _ fun q _ => by rw [hmem1, writeWords_out _ P.bSaveBase _ _ (Or.inr (by simp; omega))]).trans hX2Unp)
      (by omega)
  refine ⟨c₂, epb.trans efp, hpc2, hq2.trans hq1, by omega,
    by
      intro x hx; rcases Finset.mem_union.1 (htc2 hx) with hx1 | hxFP
      · rw [htc1] at hx1; rcases Finset.mem_insert.1 hx1 with rfl | hx1a
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
        · rcases Finset.mem_insert.1 hx1a with rfl | hxC
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
          · exact Finset.mem_union_left _ hxC
      · exact Finset.mem_union_right _ hxFP,
    hRel2,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr2 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hrg)).trans
        (hFr1 rg hrg.2.2.2.2.1 hrg.2.2.2.2.2.1)⟩

end GlueExec

end Computational.Proofs.WordRAM.Link.TransducerLink2Exec
