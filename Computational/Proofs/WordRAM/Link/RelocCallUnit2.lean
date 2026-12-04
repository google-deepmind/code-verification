/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import rChain, foldSub, linkRegs, RAMProgram appear in public signatures
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall

/-!
# Register-Banked Single-Relocation Phase Unit (`relocCallUnit2`)

Proof-only variant of `TransducerCompose.relocCallUnit` in which `.load`/`.store` add a dedicated
bank-base register `bankReg` (instead of materialising `bankBase` with a `.const`), so every
relocated memory access costs `2` steps rather than `3`. Provides the length, `ProgAllowed`,
instruction-bit, and CPS `foldSub` execution (`relocCallUnit2_exec_foldQB`) lemmas.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.RelocCallUnit2


open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinAt GameWireCodec
  LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMTransducerMid
  RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec WireCodec ansBudgetSum bitsToNat capQ decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma linkOverhead natFieldBits natToBits
  nativeWire packBits ramCanonQueriesWhere ramComposeD ramInstrBits ramInstrPreCost ramLinkFactor
  ramLoad ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel supportAnsAt unifBridge unpackWords
  wordBits wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  binTreeAux_length_le isQueryBoundP_mono_nat liftPred natFieldBits_le_of_lt_pow
  natFieldBits_mono natToBits_length_mono ramExec ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec RAMDataFits
  ShortAnsNonemptyAt StreamAppendRegs ValidCapTarget capLeafCode capReg capReg_ne_fA capReg_ne_fR
  capReg_ne_sys clsPredOne clsPredTwoSum concatPackToACode concatPackToACode_exec
  concatPackToACode_length constBootHeader constBootHeader_exec constBootHeader_length
  copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_copy exec_jump exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA
  isProtectedCapReg leafBitTag linkRegs modeNumClasses modeSpec_one modeSpec_twoSum
  natFieldBits_pos_two not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys
  packBits_length packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep ramInstrBits_ge_six
  ramLoadAtBankCode ramLoadAtBankCode_exec ramLoadAtBankCode_length regALen regAOut regAPtr
  regBank regBankSz regCap0 regCap1 regCap2 regCap3 regCur regOne regOutLen regOutPtr regPaused
  regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero streamAppendCode
  streamAppendCode_exec streamAppendCode_length sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR
  unpackWords_bank_eq unpackWords_congr unpackWords_getElem unpackWords_length writeWords_bank_eq
  writeWords_cons writeWords_in writeWords_nil writeWords_out wordsFor_ge wordsFor_le_self
  wordsFor_mono wordsFor_succ wordsFor_zero)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt AllQueriesFitShortAt
  CoupPure InstrAllowed ProgAllowed advDispBasePC advDispFuel advDispFuel_le_of_lt_pow
  advDispLeaves advHaltSitesAux advQuerySitesAux adv_step_classify_at
  allQueriesFitShortAt_of_allQueriesFit compileAdvBodyAux compileAdvBodyAux_length compileAdvUnit
  compileAdvUnit_length_le compileAdvUnit_progAllowed compileHaltStubs compileHaltStubs_length
  compileQueryStub compileQueryStubsAux compileQueryStubsAux_length compileHaltStub
  coupPure_simulateQ_of_ansAt eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left exec_advHaltStub exec_advQueryStub le_two_pow_advDispFuel mapCond
  np_ramRunHaltsAt_iff progAllowed_append progAllowed_cons progAllowed_nil
  ramCanonQueriesAt_at_query ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand
  ramLoadAtBankCode_progAllowed streamAppendCode_progAllowed unpackWords_writeWords_packBits
  writeConstWordsCode writeConstWordsCode_exec writeConstWordsCode_length
  writeConstWordsCode_progAllowed zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (RelocCallStepOutcome callOff
  extractBoolBitCode extractBoolBitCode_exec extractBoolBitCode_length
  extractBoolBitCode_progAllowed halts_and_eqOnAnsAt_of_coup hubFlipTagEntryPC
  hubLiftInrRawEntryPC hubPassEntryPC hubRetTreePC hubStripFalseEntryPC idxTableCode
  idxTableCode_exec idxTableCode_length idxTableCode_progAllowed liftCoin1 liftCoin2
  liftCoinHandleLoop liftCoinStage1Loop liftEval1 liftEval2 liftHandleLoop liftPrimInrAdv
  liftPrimInrCoin liftStage1Loop loadBoolAtBankCode loadBoolAtBankCode_exec
  loadBoolAtBankCode_length loadBoolAtBankCode_progAllowed packBits_singleton_bool
  primHubTailCode primHubTailCode_length primHubTailCode_progAllowed qRouter2Code
  qRouter2Code_exec qRouter2Code_length qRouter2Code_progAllowed ramLoadCtxCode
  ramLoadCtxCode_exec ramLoadCtxCode_length ramLoadCtxCode_progAllowed regHubCaller
  regHubSaveOut regHubWrap relocCallDispPC relocCallDisp_exec relocCallUnit
  relocCallUnit_length_le relocCallUnit_progAllowed
  relocCall_step_classify shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff simPrimAdv simPrimCoin
  simulateQ_liftPrimInrAdv_comm simulateQ_simPrimAdv_liftEval1
  simulateQ_simPrimAdv_liftEval2 simulateQ_simPrimCoin_liftCoin1 simulateQ_simPrimCoin_liftCoin2
  singleHub_isQueryBoundP_one singleHub_isQueryBoundP_twoSum_inl
  singleHub_isQueryBoundP_twoSum_inr wordShiftLeft1Code wordShiftLeft1Code_exec
  wordShiftLeft1Code_length wordShiftLeft1Code_progAllowed wordShiftRight1PackCode
  wordShiftRight1PackCode_exec wordShiftRight1PackCode_length wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_flipTag hubExec_liftInrRaw hubExec_pass hubExec_stripFalse isHubSavedReg_fA
  isHubSavedReg_fR regSmall_cap regSmall_fR regSmall_sys unpackWords_update_out
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (AllGameQueriesShortAt BankGeom
  GlobalStateInv InitBelow InstrSmallC IsSavedAbove IsSavedMemAbove PrimEnv ProgSmallC
  advQBridgeAndRetCode advQBridgeAndRetCode_length advQBridgeAndRetCode_progAllowed
  advQBridgeAndRetCode_progSmallC advQSaveSlot allGameQueriesShortAt_liftGameToPrim bankSz
  concatPackToACode_progSmallC constBootHeader_progSmallC copyWordsCode_progSmallC ctxSlotAddr
  embStage embStage_injective eqOnAnsAt_liftGameToPrim extractBoolBitCode_progSmallC foldSub
  hrChain hubBuf1Addr hubBuf2Addr idxTableCode_progSmallC immCapC isHubSavedReg_of_isSavedAbove
  isSavedAbove_mono isSavedAbove_ne_embStage isSavedAbove_ne_fA isSavedAbove_ne_low_fR
  isSavedAbove_ne_sys_work isSavedMemAbove_mono isSavedMemAbove_not_hub liftGameToPrim
  loadBoolAtBankCode_progSmallC primEnv_l2Adv primEnv_l2Coin primEnv_l3Adv primEnv_l3Coin
  primHubTailCode_progSmallC progSmallC_append qRouter2Code_progSmallC queryDispatchCode_progSmallC
  rChain ramInstrBits_le_of_instrSmallC ramInstrBits_sum_le_of_progSmallC
  ramLoadAtBankCode_progSmallC ramLoadCtxCode_progSmallC regAdvSaveOut regAdvSaveQLen
  regAdvSaveRet regChainInLen regSmall_fR_chain sBit sFuel1 sFuel2 sGQSlot sMode
  sRawQSlot sSaveOut sSavePh sSaveQLen sSaveRet simulateQ_simPrimAdv_liftGameToPrim slotBase
  stageBank streamAppendCode_progSmallC wordShiftLeft1Code_progSmallC
  wordShiftRight1PackCode_progSmallC writeConstWordsCode_progSmallC zeroWordsCode_progSmallC)


open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallQStub compileCallQStubsAux
  compileCallQStubsAux_length compileCallQStubsAux_progAt compileCallHStub compileCallHStubsAux
  compileCallHStubsAux_length compileCallHStubsAux_progAt exec_callQStub exec_callHStub)
open _root_.MainSecurity (ramQueryPreOK)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ramExec_det_next)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (wordsFor_gt_div_of_lt)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (pc_lt_length_of_ramRunHaltsAt
  binTreeAux_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB PrimEnvQB foldSub_bind
  foldSub_pure)


section RelocCallUnit2


/-- Per-instruction inline body length in `relocCallUnit2`: `2` for `.load`/`.store`, `1` otherwise. -/
@[expose] def callInstrLen2 {r₀ : ℕ} : RAMInstr r₀ → ℕ
  | .load _ _ | .store _ _ => 2
  | _ => 1

theorem callInstrLen2_le_two {r₀ : ℕ} (instr : RAMInstr r₀) : callInstrLen2 instr ≤ 2 := by
  cases instr <;> simp [callInstrLen2]

@[expose] def callOff2 {r₀ : ℕ} (p : RAMProgram r₀) (t : ℕ) : ℕ :=
  ((p.take t).map callInstrLen2).sum

@[simp] theorem callOff2_zero {r₀ : ℕ} (p : RAMProgram r₀) : callOff2 p 0 = 0 := by
  simp [callOff2]

theorem callOff2_succ {r₀ : ℕ} (p : RAMProgram r₀) {i : ℕ} (hi : i < p.length) :
    callOff2 p (i + 1) = callOff2 p i + callInstrLen2 p[i] := by
  unfold callOff2
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

theorem callOff2_le_sum {r₀ : ℕ} (p : RAMProgram r₀) (t : ℕ) :
    callOff2 p t ≤ (p.map callInstrLen2).sum := by
  unfold callOff2
  conv_rhs => rw [← List.take_append_drop t p, List.map_append, List.sum_append]
  omega

theorem sum_callInstrLen2_le {r₀ : ℕ} :
    ∀ (xs : List (RAMInstr r₀)), (xs.map callInstrLen2).sum ≤ 2 * xs.length
  | [] => by simp
  | instr :: rest => by
      have h1 := callInstrLen2_le_two instr
      have h2 := sum_callInstrLen2_le rest
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Inline instruction translation in `relocCallUnit2`, addressing the bank through `bankReg`. -/
@[expose] def compileCallInstr2 {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀)
    (qOrd hOrd : ℕ) (instr : RAMInstr r₀) : RAMProgram (linkRegs r_R r_A) :=
  let regOf : Fin r₀ → Fin (linkRegs r_R r_A) := fun i => fR (emb i)
  let safeT : ℕ → ℕ := fun t => if t < p.length then basePC + callOff2 p t else faultPC
  match instr with
  | .const d v => [.const (regOf d) v]
  | .copy d s => [.copy (regOf d) (regOf s)]
  | .bin op d j₁ j₂ => [.bin op (regOf d) (regOf j₁) (regOf j₂)]
  | .load d a =>
      [ .bin .add regTmp1 (regOf a) bankReg,
        .load (regOf d) regTmp1 ]
  | .store a s =>
      [ .bin .add regTmp1 (regOf a) bankReg,
        .store regTmp1 (regOf s) ]
  | .jump t => [.jump (safeT t)]
  | .branch cnd t => [.branch (mapCond regOf cnd) (safeT t)]
  | .rand d s => [.rand (regOf d) (regOf s)]
  | .macro _ _ _ _ _ => [.jump faultPC]
  | .query _ _ _ _ => [.jump (qStubsBase + 11 * qOrd)]
  | .halt _ _ => [.jump (hStubsBase + 5 * hOrd)]

@[simp] theorem compileCallInstr2_length {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀)
    (qOrd hOrd : ℕ) (instr : RAMInstr r₀) :
    (compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p
        qOrd hOrd instr).length = callInstrLen2 instr := by
  cases instr <;> rfl

/-- Compile `xs` inline (bank via `bankReg`), routing `.query` and `.halt` to parameterized stubs. -/
@[expose] def compileCallBodyAux2 {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ℕ → ℕ → List (RAMInstr r₀) → RAMProgram (linkRegs r_R r_A)
  | _, _, [] => [.jump faultPC]
  | qOrd, hOrd, instr :: rest =>
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      compileCallInstr2 emb bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd instr ++
        compileCallBodyAux2 emb bankReg basePC qStubsBase hStubsBase faultPC p qOrd' hOrd' rest

@[simp] theorem compileCallBodyAux2_length {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p
          qOrd hOrd xs).length = (xs.map callInstrLen2).sum + 1
  | _, _, [] => rfl
  | qOrd, hOrd, instr :: rest => by
      simp [compileCallBodyAux2, compileCallBodyAux2_length _ _ _ _ _ _ _ _ _ rest, Nat.add_assoc]

theorem compileCallBodyAux2_progAt {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p₀ : RAMProgram r₀)
    {p : RAMProgram (linkRegs r_R r_A)} :
    ∀ (off pc qOrd hOrd : ℕ) (xs : List (RAMInstr r₀))
      (_hP : ProgAt p off
        (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p₀
          qOrd hOrd xs))
      (i : ℕ) (hi : i < xs.length),
      let curOff := off + ((xs.take i).map callInstrLen2).sum
      match xs[i] with
      | .query ptr len outR outLen =>
          ∃ (k : ℕ) (hk : k < (advQuerySitesAux pc xs).length),
            ProgAt p curOff [.jump (qStubsBase + 11 * (qOrd + k))] ∧
            (advQuerySitesAux pc xs)[k] = (pc + i, ptr, len, outR, outLen)
      | .halt ptr len =>
          ∃ (m : ℕ) (hm : m < (advHaltSitesAux pc xs).length),
            ProgAt p curOff [.jump (hStubsBase + 5 * (hOrd + m))] ∧
            (advHaltSitesAux pc xs)[m] = (pc + i, ptr, len)
      | instr =>
          ProgAt p curOff
            (compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              0 0 instr)
  | _, _, _, _, [], _, _, hi => by simp at hi
  | off, pc, qOrd, hOrd, instr :: rest, hP, 0, _ => by
      obtain ⟨hHead, -⟩ := ProgAt.split_append hP
      dsimp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      cases instr with
      | query ptr len outR outLen =>
          exact ⟨0, Nat.zero_lt_succ _, by simpa [compileCallInstr2] using hHead,
            by simp [advQuerySitesAux]⟩
      | halt ptr len =>
          exact ⟨0, Nat.zero_lt_succ _, by simpa [compileCallInstr2] using hHead,
            by simp [advHaltSitesAux]⟩
      | _ => simpa [compileCallInstr2] using hHead
  | off, pc, qOrd, hOrd, instr :: rest, hP, i + 1, hi => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hi' : i < rest.length := by simp at hi; omega
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      have hTail' : ProgAt p (off + callInstrLen2 instr)
          (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p₀
            qOrd' hOrd' rest) := by
        rw [← compileCallInstr2_length (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase
          faultPC p₀ qOrd hOrd instr]
        exact hTail
      have ih := compileCallBodyAux2_progAt emb bankReg basePC qStubsBase hStubsBase faultPC p₀
        (off + callInstrLen2 instr) (pc + 1) qOrd' hOrd' rest hTail' i hi'
      have hOffEq : off + ((List.take (i + 1) (instr :: rest)).map callInstrLen2).sum =
          (off + callInstrLen2 instr) + ((rest.take i).map callInstrLen2).sum := by
        simp [Nat.add_assoc]
      dsimp only at ih ⊢
      simp only [List.getElem_cons_succ, hOffEq]
      cases hxi : rest[i] with
      | query ptr len outR outLen =>
          rw [hxi] at ih
          obtain ⟨k', hk', hPr, hSite⟩ := ih
          cases instr with
          | query _ _ _ _ =>
              refine ⟨k' + 1, Nat.succ_lt_succ hk', ?_, ?_⟩
              · convert hPr using 3; dsimp [qOrd']; omega
              · simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite
          | _ =>
              refine ⟨k', hk', hPr, ?_⟩
              simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite
      | halt ptr len =>
          rw [hxi] at ih
          obtain ⟨m', hm', hPr, hSite⟩ := ih
          cases instr with
          | halt _ _ =>
              refine ⟨m' + 1, Nat.succ_lt_succ hm', ?_, ?_⟩
              · convert hPr using 3; dsimp [hOrd']; omega
              · simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite
          | _ =>
              refine ⟨m', hm', hPr, ?_⟩
              simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite
      | _ => rw [hxi] at ih; exact ih

/-- Return-dispatch leaves for `relocCallUnit2`: leaf `k` sets `fR (emb outLen_k) := regOutLen`
and jumps to `basePC + callOff2 p (pc_k + 1)`. -/
@[expose] def callDispLeaves2 {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R) (basePC : ℕ)
    (p : RAMProgram r₀) (qSites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)) :
    List (Fin (linkRegs r_R r_A) × ℕ) :=
  qSites.map fun (pc, _, _, _, outLen) => (fR (emb outLen), basePC + callOff2 p (pc + 1))

/-- Entry PC of `relocCallUnit2`'s `binTreeAux` return dispatcher. -/
@[expose] def relocCallDispPC2 {r₀ : ℕ} (basePC : ℕ) (p : RAMProgram r₀) : ℕ :=
  basePC + (p.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
    5 * (advHaltSitesAux 0 p).length

/-- Complete single-relocation bank-embedded phase unit placed at `basePC`:
relocates `p` to `[bankBase, bankBase + bankSize)` over register slice `fR ∘ emb`, routing `.query`
sites to `qCallPC` (returning via `relocCallDispPC2 basePC p`) and `.halt` sites to `exitPC`, with
`0` inline `.query` or `.halt` instructions (`≤ 252 * ramProgramBits p` bits). -/
@[expose] def relocCallUnit2 {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    RAMProgram (linkRegs r_R r_A) :=
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves2 (r_A := r_A) emb basePC p qSites
  (((compileCallBodyAux2 emb bankReg basePC qStubsBase hStubsBase faultPC p 0 0 p ++
      compileCallQStubsAux emb bankBase bankSize qCallPC qStubsBase 0 qSites) ++
    compileCallHStubsAux emb bankBase exitPC hStubsBase hSites) ++
    binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves)

theorem relocCallUnit2_length_le {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length ≤
      2 * p.length + 17 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length + 2 := by
  dsimp only [relocCallUnit2]
  simp only [List.length_append, compileCallBodyAux2_length, compileCallQStubsAux_length,
    compileCallHStubsAux_length]
  have hSum := sum_callInstrLen2_le p
  have hbt := binTreeAux_length_le (r := linkRegs r_R r_A) regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p).length) 0 (relocCallDispPC2 basePC p)
    (callDispLeaves2 emb basePC p (advQuerySitesAux 0 p))
  have hLL : (callDispLeaves2 (r_A := r_A) emb basePC p (advQuerySitesAux 0 p)).length =
      (advQuerySitesAux 0 p).length := by simp [callDispLeaves2]
  rw [hLL] at hbt
  change _ + _ + _ + (binTreeAux regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p).length) 0 (relocCallDispPC2 basePC p)
    (callDispLeaves2 emb basePC p (advQuerySitesAux 0 p))).length ≤ _
  omega

private theorem advQuerySitesAux_len_le {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advQuerySitesAux]
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_len_le (pc + 1) rest
      cases instr <;> simp [advQuerySitesAux] <;> omega

private theorem advHaltSitesAux_len_le {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advHaltSitesAux]
  | pc, instr :: rest => by
      have ih := advHaltSitesAux_len_le (pc + 1) rest
      cases instr <;> simp [advHaltSitesAux] <;> omega

private theorem advQuerySitesAux_pc_lt {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)) (s : ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀),
      s ∈ advQuerySitesAux pc xs → s.1 < pc + xs.length
  | _, [], _, h => by simp [advQuerySitesAux] at h
  | pc, instr :: rest, s, h => by
      cases instr with
      | query ptr len outR outLen =>
          simp only [advQuerySitesAux, List.mem_cons] at h
          rcases h with rfl | h'
          · simp
          · have ih := advQuerySitesAux_pc_lt (pc + 1) rest s h'
            simp; omega
      | _ =>
          have ih := advQuerySitesAux_pc_lt (pc + 1) rest s h
          simp; omega

theorem relocCallUnit2_length_le_linear {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length ≤
      24 * p.length + 2 := by
  have h1 := relocCallUnit2_length_le (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC
    faultPC p
  have h2 := advQuerySitesAux_len_le 0 p
  have h3 := advHaltSitesAux_len_le 0 p
  omega


theorem relocCallDisp2_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hProg : ProgAt p basePC
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    {k pc_k : ℕ} {ptr len outR outLen : Fin r₀}
    (hk : k < (advQuerySitesAux 0 p₀).length)
    (hSite : (advQuerySitesAux 0 p₀)[k] = (pc_k, ptr, len, outR, outLen))
    (hFitsN : Fits w (advQuerySitesAux 0 p₀).length)
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = relocCallDispPC2 basePC p₀)
    (hRet : c.data.regs regRetIdx = k)
    (hTime : c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + callOff2 p₀ (pc_k + 1) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ∧
      c'.data.regs (fR (emb outLen)) = c.data.regs regOutLen ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨_, hTree0⟩ := ProgAt.split_append hProg
  let qSites := advQuerySitesAux 0 p₀
  let leaves := callDispLeaves2 (r_A := r_A) emb basePC p₀ qSites
  have hDispOff : basePC +
      (((compileCallBodyAux2 (r_A := r_A) emb bankReg basePC
            (basePC + (p₀.map callInstrLen2).sum + 1)
            (basePC + (p₀.map callInstrLen2).sum + 1 + 11 * qSites.length) faultPC p₀ 0 0 p₀ ++
          compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC
            (basePC + (p₀.map callInstrLen2).sum + 1) 0 qSites) ++
        compileCallHStubsAux (r_A := r_A) emb bankBase exitPC
          (basePC + (p₀.map callInstrLen2).sum + 1 + 11 * qSites.length)
          (advHaltSitesAux 0 p₀))).length =
      relocCallDispPC2 basePC p₀ := by
    simp [relocCallDispPC2, qSites]
    omega
  have hTree : ProgAt p (relocCallDispPC2 basePC p₀)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0
        (relocCallDispPC2 basePC p₀) leaves) := by
    simpa only [hDispOff, relocCallDispPC2, qSites, leaves] using hTree0
  have hLL : leaves.length = qSites.length := by simp [leaves, callDispLeaves2]
  have hkL : k < leaves.length := hLL ▸ hk
  have hLeafEq : leaves[k]'hkL = (fR (emb outLen), basePC + callOff2 p₀ (pc_k + 1)) := by
    simp only [leaves, callDispLeaves2, List.getElem_map]
    rw [hSite]
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩ :=
    binTreeAux_exec (spec := spec) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regOutLen
      (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel qSites.length) 0 (relocCallDispPC2 basePC p₀) leaves k hkL
      (hLL ▸ le_two_pow_advDispFuel qSites.length)
      (by simpa [hLL] using hFitsN)
      hTree c hpc (by simpa using hRet) hTime
  rw [hLeafEq] at hpc' hval' hfr'
  exact ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩

/-- Single-step classification of `relocCallUnit2` against `ramRunHaltsAt` on `p₀`. -/
inductive RelocCallStepOutcome2 {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (w T₀ Q₀ Sp₀ : ℕ) (ansBudget₀ : G.Domain → ℕ)
    (bankBase bankSize maxTime_L basePC qCallPC exitPC : ℕ)
    (p₀ : RAMProgram r₀) (p : RAMProgram (linkRegs r_R r_A))
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (fuel : ℕ) (c₀ : RAMCfg r₀) (c_L : RAMCfg (linkRegs r_R r_A)) : Prop where
  | detStep (c₀' : RAMCfg r₀) :
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') →
      ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀' →
      c₀'.time = c₀.time + 1 →
      c₀'.queries = c₀.queries →
      (c_L.time + 2 ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = basePC + callOff2 p₀ c₀'.pc ∧
          (∀ i : Fin r₀, c_L'.data.regs (fR (emb i)) = c₀'.data.regs i) ∧
          (∀ rg : Fin (linkRegs r_R r_A),
            rg ≠ regTmp1 → (∀ i, rg ≠ fR (emb i)) → c_L'.data.regs rg = c_L.data.regs rg) ∧
          (∀ a < bankSize, c_L'.data.mem (bankBase + a) = c₀'.data.mem a) ∧
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
            c_L'.data.mem addr = c_L.data.mem addr) ∧
          c_L'.time ≤ c_L.time + 2 ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize)) →
      RelocCallStepOutcome2 G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L
  | randStep (d s : Fin r₀) (c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀) :
      p₀[c₀.pc]? = some (.rand d s) →
      c₀.time + 1 ≤ T₀ →
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
        ((OracleSpec.query (spec := unifSpec + G) (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + G) (Fin (c₀.data.regs s + 1))) >>=
          fun v => pure (.next (c₀_next v))) →
      (∀ v, ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun x => ∀ a ∈ x, a < bankSize)
        post₀ fuel (c₀_next v)) →
      (∀ v, (c₀_next v).time = c₀.time + 1 ∧ (c₀_next v).queries = c₀.queries ∧
        (c₀_next v).data.mem = c₀.data.mem) →
      (c_L.time + 1 ≤ maxTime_L →
        ∃ c_L_next : Fin (c₀.data.regs s + 1) → RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L =
            ((OracleSpec.query (spec := unifSpec + W) (.inl (c₀.data.regs s)) :
                OracleComp (unifSpec + W) (Fin (c₀.data.regs s + 1))) >>=
              fun v => ramExec (spec := W) w p maxTime_L (c_L_next v)) ∧
          ∀ v,
            (c_L_next v).pc = basePC + callOff2 p₀ (c₀_next v).pc ∧
            (∀ i : Fin r₀, (c_L_next v).data.regs (fR (emb i)) = (c₀_next v).data.regs i) ∧
            (∀ rg : Fin (linkRegs r_R r_A),
              (∀ i, rg ≠ fR (emb i)) → (c_L_next v).data.regs rg = c_L.data.regs rg) ∧
            (c_L_next v).data.mem = c_L.data.mem ∧
            (c_L_next v).time = c_L.time + 1 ∧
            (c_L_next v).queries = c_L.queries ∧
            (c_L_next v).touched = c_L.touched) →
      RelocCallStepOutcome2 G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L
  | querySite (ptr len outR outLen : Fin r₀) (k : ℕ) (gq : G.Domain) (rem : List Bool) :
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      (∃ hk : k < (advQuerySitesAux 0 p₀).length,
        (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen)) →
      c₀.queries + 1 ≤ Q₀ →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)),
        x < bankSize) →
      BitCodec.decode (α := G.Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (gq, rem) →
      (∀ ans : G.Range gq, ShortAnsAt G ansBudget₀ gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
        let ws := packBits w bits
        let c₀' : RAMCfg r₀ :=
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length,
              writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr)
                (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
        Fits w bits.length ∧
        Fits w (c₀.data.regs outR + ws.length) ∧
        c₀'.time ≤ T₀ ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
        ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
          post₀ fuel c₀') →
      (Fits w k → c_L.time + 11 ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = qCallPC ∧
          c_L'.data.mem = c_L.data.mem ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched = c_L.touched ∧
          c_L'.time ≤ c_L.time + 11 ∧
          c_L'.data.regs regALen = c₀.data.regs len ∧
          bankBase ≤ c_L'.data.regs regAPtr ∧
          c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤ bankBase + bankSize ∧
          unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr) (c_L'.data.regs regALen) =
            unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) ∧
          c_L'.data.regs regAOut =
            (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) ∧
          c_L'.data.regs regRetIdx = k ∧
          ∀ rg : Fin (linkRegs r_R r_A),
            rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List (Fin (linkRegs r_R r_A))) →
            c_L'.data.regs rg = c_L.data.regs rg) →
      RelocCallStepOutcome2 G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L
  | haltSite (ptr len : Fin r₀) (outBits : List Bool) (c₀' : RAMCfg r₀) :
      p₀[c₀.pc]? = some (.halt ptr len) →
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀') →
      outBits = unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)),
        x < bankSize) →
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ →
      (c_L.time + 6 ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = exitPC ∧
          c_L'.data.mem = c_L.data.mem ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched = c_L.touched ∧
          c_L'.time ≤ c_L.time + 6 ∧
          c_L'.data.regs regALen = c₀.data.regs len ∧
          bankBase ≤ c_L'.data.regs regAPtr ∧
          c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤ bankBase + bankSize ∧
          unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr) (c_L'.data.regs regALen) = outBits ∧
          ∀ rg : Fin (linkRegs r_R r_A),
            rg ∉ ([regAPtr, regALen] : List (Fin (linkRegs r_R r_A))) →
            c_L'.data.regs rg = c_L.data.regs rg) →
      RelocCallStepOutcome2 G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L

private theorem mem_supportAnsAt_pure_c {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansBudget : G.Domain → ℕ) {α : Type} (x : α) :
    x ∈ supportAnsAt (spec := G) ansBudget (pure x) := by
  simp [supportAnsAt]

private theorem mem_supportAnsAt_inl_c {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansBudget : G.Domain → ℕ} {α : Type} (u : ℕ)
    (k : Fin (u + 1) → OracleComp (unifSpec + G) α) (v : Fin (u + 1)) {x : α}
    (hx : x ∈ supportAnsAt (spec := G) ansBudget (k v)) :
    x ∈ supportAnsAt (spec := G) ansBudget
      ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
        OracleComp (unifSpec + G) (Fin (u + 1))) >>= k) := by
  simp only [supportAnsAt, simulateQ_bind] at hx ⊢
  rw [mem_support_bind_iff]
  exact ⟨v, by simp [restrictAnsAt], hx⟩

private theorem mem_supportAnsAt_inr_c {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansBudget : G.Domain → ℕ} {α : Type} (gq : G.Domain)
    (k : G.Range gq → OracleComp (unifSpec + G) α) (ans : G.Range gq)
    (hShort : ShortAnsAt G ansBudget gq ans) {x : α}
    (hx : x ∈ supportAnsAt (spec := G) ansBudget (k ans)) :
    x ∈ supportAnsAt (spec := G) ansBudget
      ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
        OracleComp (unifSpec + G) (G.Range gq)) >>= k) := by
  simp only [supportAnsAt, simulateQ_bind] at hx ⊢
  rw [mem_support_bind_iff]
  refine ⟨ans, ?_, hx⟩
  change ans ∈ support (restrictAnsAt (spec := G) ansBudget (.inr gq))
  simp only [restrictAnsAt, support_map, Set.mem_image]
  exact ⟨⟨ans, hShort⟩, by simp, rfl⟩

private def evalCondC {r : ℕ} (cnd : RAMCond r) (regs : Fin r → ℕ) : Bool :=
  match cnd with
  | .eq i j => decide (regs i = regs j)
  | .lt i j => decide (regs i < regs j)

/-- **Universal single-step classifier for `relocCallUnit2` (`relocCall2_step_classify`)**:
steps `c₀` and `c_L` in lockstep across `[bankBase, bankBase + bankSize)`. -/
theorem relocCall2_step_classify {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R) (hInj : Function.Injective emb)
    {w T₀ Q₀ Sp₀ : ℕ} {ansBudget₀ : G.Domain → ℕ}
    {bankReg : Fin (linkRegs r_R r_A)}
    {bankBase bankSize maxTime_L basePC qCallPC exitPC faultPC : ℕ}
    {p₀ : RAMProgram r₀} {p : RAMProgram (linkRegs r_R r_A)}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs r_R r_A)}
    (hw : 0 < w)
    (hFitAll : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hProg : ProgAt p basePC
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hHalts : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
      post₀ (fuel + 1) c₀)
    (hpcL : c_L.pc = basePC + callOff2 p₀ c₀.pc)
    (hZero : c_L.data.regs regZero = 0)
    (hRegs : ∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i)
    (hMem : ∀ a < bankSize, c_L.data.mem (bankBase + a) = c₀.data.mem a)
    (hBankReg : c_L.data.regs bankReg = bankBase) :
    RelocCallStepOutcome2 G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
      basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L := by
  have hInjFR : Function.Injective (fun i : Fin r₀ => fR (r_A := r_A) (emb i)) :=
    fR_injective.comp hInj
  have hpc_lt : c₀.pc < p₀.length := pc_lt_length_of_ramRunHaltsAt G hHalts
  obtain ⟨_, _, _, _, hPreQ, hStep⟩ := hHalts
  obtain ⟨hP012, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hPHStubs0⟩ := ProgAt.split_append hP012
  obtain ⟨hPBody, hPQStubs0⟩ := ProgAt.split_append hP01
  let qStubsBase := basePC + (p₀.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * (advQuerySitesAux 0 p₀).length
  have hPQStubs : ProgAt p qStubsBase
      (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC qStubsBase 0
        (advQuerySitesAux 0 p₀)) := by
    have hOffQ : basePC + ((p₀.map callInstrLen2).sum + 1) = qStubsBase := by
      dsimp [qStubsBase]; omega
    simpa [hOffQ] using hPQStubs0
  have hPHStubs : ProgAt p hStubsBase
      (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC hStubsBase
        (advHaltSitesAux 0 p₀)) := by
    have hOffH : basePC + (((p₀.map callInstrLen2).sum + 1) +
        11 * (advQuerySitesAux 0 p₀).length) = hStubsBase := by
      dsimp [hStubsBase, qStubsBase]; omega
    simpa [hOffH] using hPHStubs0
  have hBodyAt := compileCallBodyAux2_progAt (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase
    faultPC p₀ basePC 0 0 0 p₀ hPBody c₀.pc hpc_lt
  have hNotFault : ¬ (ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure .fault) := by
    intro hEqF
    apply hStep .fault
    rw [hEqF]
    exact mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault
  have hp₀_some : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hpc_lt
  have hCallSucc := callOff2_succ p₀ hpc_lt
  dsimp only [callOff2] at hpcL hCallSucc ⊢
  dsimp only at hBodyAt
  cases hInstr : p₀[c₀.pc] with
  | const d v =>
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.const (fR (emb d)) v) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, ramInstrPreCost, hNP]
      have hFV : Fits w v := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        simp [hp₀_some, ramInstrPreCost, hPre0, hNF]
      let c₀' : RAMCfg r₀ := { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v, time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, hFV, c₀']
      have hH' : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
          post₀ fuel c₀' := by
        have hMemS := mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀')
        rw [← hSW] at hMemS
        exact hStep (.next c₀') hMemS
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let c_L' : RAMCfg (linkRegs r_R r_A) :=
        { c_L with pc := c_L.pc + 1, data := c_L.data.set (fR (emb d)) v, time := c_L.time + 1 }
      refine ⟨c_L', exec_const c_L hpL hFV (by omega),
        by dsimp [c_L', c₀', callOff2]; simp only [callInstrLen2] at hCallSucc; omega, ?_, ?_,
        fun a ha => hMem a ha, fun _ _ => rfl, by dsimp [c_L']; omega, rfl,
        Finset.subset_union_left⟩
      · intro i; by_cases hi : i = d
        · subst hi; simp [c_L', c₀', RAMData.set]
        · simp [c_L', c₀', RAMData.set, Function.update_of_ne hi,
            Function.update_of_ne (hInjFR.ne hi), hRegs i]
      · intro rg _ hrg; simp [c_L', RAMData.set, Function.update_of_ne (hrg d)]
  | copy d s =>
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.copy (fR (emb d)) (fR (emb s))) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, ramInstrPreCost, hNP]
      let c₀' : RAMCfg r₀ :=
        { c₀ with pc := c₀.pc + 1, data := c₀.data.set d (c₀.data.regs s), time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, c₀']
      have hH' : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
          post₀ fuel c₀' := by
        have hMemS := mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀')
        rw [← hSW] at hMemS
        exact hStep (.next c₀') hMemS
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let c_L' : RAMCfg (linkRegs r_R r_A) :=
        { c_L with pc := c_L.pc + 1, data := c_L.data.set (fR (emb d)) (c₀.data.regs s),
                   time := c_L.time + 1 }
      refine ⟨c_L', exec_copy c_L hpL (hRegs s) (by omega),
        by dsimp [c_L', c₀', callOff2]; simp only [callInstrLen2] at hCallSucc; omega, ?_, ?_,
        fun a ha => hMem a ha, fun _ _ => rfl, by dsimp [c_L']; omega, rfl,
        Finset.subset_union_left⟩
      · intro i; by_cases hi : i = d
        · subst hi; simp [c_L', c₀', RAMData.set]
        · simp [c_L', c₀', RAMData.set, Function.update_of_ne hi,
            Function.update_of_ne (hInjFR.ne hi), hRegs i]
      · intro rg _ hrg; simp [c_L', RAMData.set, Function.update_of_ne (hrg d)]
  | bin f d j₁ j₂ =>
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.bin f (fR (emb d)) (fR (emb j₁)) (fR (emb j₂))) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, ramInstrPreCost, hNP]
      let res := f.eval (c₀.data.regs j₁) (c₀.data.regs j₂)
      have hFR : Fits w res := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        simp [hp₀_some, ramInstrPreCost, hPre0, res, hNF]
      let c₀' : RAMCfg r₀ :=
        { c₀ with pc := c₀.pc + 1, data := c₀.data.set d res, time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, res, hFR, c₀']
      have hH' : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
          post₀ fuel c₀' := by
        have hMemS := mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀')
        rw [← hSW] at hMemS
        exact hStep (.next c₀') hMemS
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let c_L' : RAMCfg (linkRegs r_R r_A) :=
        { c_L with pc := c_L.pc + 1, data := c_L.data.set (fR (emb d)) res, time := c_L.time + 1 }
      refine ⟨c_L', exec_bin c_L hpL (by simp [RAMBinOp.eval, hRegs j₁, hRegs j₂]; rfl) hFR (by omega),
        by dsimp [c_L', c₀', callOff2]; simp only [callInstrLen2] at hCallSucc; omega, ?_, ?_,
        fun a ha => hMem a ha, fun _ _ => rfl, by dsimp [c_L']; omega, rfl,
        Finset.subset_union_left⟩
      · intro i; by_cases hi : i = d
        · subst hi; simp [c_L', c₀', RAMData.set]
        · simp [c_L', c₀', RAMData.set, Function.update_of_ne hi,
            Function.update_of_ne (hInjFR.ne hi), hRegs i]
      · intro rg _ hrg; simp [c_L', RAMData.set, Function.update_of_ne (hrg d)]
  | load d a =>
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hp1 : p[c_L.pc]? = some (.bin .add regTmp1 (fR (emb a)) bankReg) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2])
      have hp2 : p[c_L.pc + 1]? = some (.load (fR (emb d)) regTmp1) := by
        rw [hpcL]; exact hBodyAt 1 (by simp [compileCallInstr2])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, ramInstrPreCost, hNP]
      let addr := c₀.data.regs a
      let c₀' : RAMCfg r₀ :=
        RAMCfg.mk (c₀.pc + 1) (c₀.data.set d (c₀.data.mem addr))
          (c₀.time + 1) c₀.queries (insert addr c₀.touched)
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, addr, c₀']
      have hH' : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
          post₀ fuel c₀' := by
        have hMemS := mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀')
        rw [← hSW] at hMemS
        exact hStep (.next c₀') hMemS
      have hAddrLt : addr < bankSize := by
        cases fuel with
        | zero => exact False.elim hH'
        | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hFitAddr : Fits w (bankBase + addr) := by unfold Fits; omega
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let c₂ := RAMCfg.mk (c_L.pc + 1) (c_L.data.set regTmp1 (bankBase + addr))
        (c_L.time + 1) c_L.queries c_L.touched
      let c₃ := RAMCfg.mk (c_L.pc + 2) (c₂.data.set (fR (emb d)) (c₀.data.mem addr))
        (c₂.time + 1) c₂.queries (insert (bankBase + addr) c₂.touched)
      have e1 : ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c₂ :=
        exec_bin c_L hp1
          (by simp [RAMBinOp.eval, hRegs a, hBankReg, addr, Nat.add_comm])
          hFitAddr (by omega)
      have e2 : ramExec (spec := W) w p maxTime_L c₂ = ramExec (spec := W) w p maxTime_L c₃ :=
        exec_load c₂ hp2 (by simp [c₂, RAMData.set])
          (by simpa [c₂, RAMData.set] using hMem addr hAddrLt)
          (by dsimp [c₂]; omega)
      refine ⟨c₃, e1.trans e2,
        by dsimp [c₃, c₂, c₀', callOff2]; simp only [callInstrLen2] at hCallSucc; omega, ?_, ?_,
        fun x hx => hMem x hx, fun _ _ => rfl, by dsimp [c₃, c₂]; omega, rfl, ?_⟩
      · intro i; by_cases hi : i = d
        · subst hi; simp [c₃, c₀', RAMData.set]
        · simp [c₃, c₂, c₀', RAMData.set, Function.update_of_ne hi,
            Function.update_of_ne (hInjFR.ne hi),
            Function.update_of_ne (sysReg_ne_fR 16 (by decide) (emb i)).symm, hRegs i]
      · intro rg hnT1 hrg
        simp [c₃, c₂, RAMData.set, Function.update_of_ne (hrg d), Function.update_of_ne hnT1]
      · intro x hx
        simp only [c₃, c₂, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl hx
  | store a s =>
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hp1 : p[c_L.pc]? = some (.bin .add regTmp1 (fR (emb a)) bankReg) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2])
      have hp2 : p[c_L.pc + 1]? = some (.store regTmp1 (fR (emb s))) := by
        rw [hpcL]; exact hBodyAt 1 (by simp [compileCallInstr2])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, ramInstrPreCost, hNP]
      let addr := c₀.data.regs a
      let val := c₀.data.regs s
      let c₀' : RAMCfg r₀ :=
        RAMCfg.mk (c₀.pc + 1) ⟨c₀.data.regs, Function.update c₀.data.mem addr val⟩
          (c₀.time + 1) c₀.queries (insert addr c₀.touched)
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, addr, val, c₀']
      have hH' : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun x => ∀ y ∈ x, y < bankSize)
          post₀ fuel c₀' := by
        have hMemS := mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀')
        rw [← hSW] at hMemS
        exact hStep (.next c₀') hMemS
      have hAddrLt : addr < bankSize := by
        cases fuel with
        | zero => exact False.elim hH'
        | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hFitAddr : Fits w (bankBase + addr) := by unfold Fits; omega
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let c₂ := RAMCfg.mk (c_L.pc + 1) (c_L.data.set regTmp1 (bankBase + addr))
        (c_L.time + 1) c_L.queries c_L.touched
      let c₃ := RAMCfg.mk (c_L.pc + 2)
        ⟨c₂.data.regs, Function.update c_L.data.mem (bankBase + addr) val⟩
        (c₂.time + 1) c₂.queries (insert (bankBase + addr) c₂.touched)
      have e1 : ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c₂ :=
        exec_bin c_L hp1
          (by simp [RAMBinOp.eval, hRegs a, hBankReg, addr, Nat.add_comm])
          hFitAddr (by omega)
      have e2 : ramExec (spec := W) w p maxTime_L c₂ = ramExec (spec := W) w p maxTime_L c₃ :=
        exec_store c₂ hp2 (by simp [c₂, RAMData.set])
          (by simp [c₂, RAMData.set,
            Function.update_of_ne (sysReg_ne_fR 16 (by decide) (emb s)).symm, hRegs s, val])
          (by dsimp [c₂]; omega)
      refine ⟨c₃, e1.trans e2,
        by dsimp [c₃, c₂, c₀', callOff2]; simp only [callInstrLen2] at hCallSucc; omega,
        fun i => by simp [c₃, c₂, c₀', RAMData.set,
          Function.update_of_ne (sysReg_ne_fR 16 (by decide) (emb i)).symm, hRegs i],
        fun rg hnT1 _ => by simp [c₃, c₂, RAMData.set, Function.update_of_ne hnT1],
        ?_, ?_, by dsimp [c₃, c₂]; omega, rfl, ?_⟩
      · intro x hx; by_cases hxa : x = addr
        · subst hxa; simp [c₃, c₀']
        · have hne : bankBase + x ≠ bankBase + addr := by omega
          simp [c₃, c₀', Function.update_of_ne hxa, Function.update_of_ne hne, hMem x hx]
      · intro x hx
        have hne : x ≠ bankBase + addr := by omega
        exact Function.update_of_ne hne val c_L.data.mem
      · intro x hx
        simp only [c₃, c₂, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl hx
  | jump t =>
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.jump (if t < p₀.length then basePC + callOff2 p₀ t else faultPC)) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, ramInstrPreCost, hNP]
      let c₀' : RAMCfg r₀ := { c₀ with pc := t, time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, c₀']
      have hH' : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
          post₀ fuel c₀' := by
        have hMemS := mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀')
        rw [← hSW] at hMemS
        exact hStep (.next c₀') hMemS
      have ht_lt : t < p₀.length := pc_lt_length_of_ramRunHaltsAt G hH'
      simp only [ht_lt, ↓reduceIte] at hpL
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let c_L' : RAMCfg (linkRegs r_R r_A) :=
        { c_L with pc := basePC + callOff2 p₀ t, time := c_L.time + 1 }
      exact ⟨c_L', exec_jump c_L hpL (by omega), rfl, hRegs, fun _ _ _ => rfl, hMem,
        fun _ _ => rfl, by dsimp [c_L']; omega, rfl, Finset.subset_union_left⟩
  | branch cnd t =>
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? =
          some (.branch (mapCond (fun i => fR (emb i)) cnd)
            (if t < p₀.length then basePC + callOff2 p₀ t else faultPC)) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, ramInstrPreCost, hNP]
      let bVal : Bool := evalCondC cnd c₀.data.regs
      let nextPC₀ := if bVal then t else c₀.pc + 1
      let c₀' : RAMCfg r₀ := { c₀ with pc := nextPC₀, time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by
        unfold ramStepWithin ramStep
        cases cnd <;> simp [hp₀_some, ramInstrPreCost, hPre0, bVal, evalCondC, nextPC₀, c₀']
      have hH' : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
          post₀ fuel c₀' := by
        have hMemS := mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀')
        rw [← hSW] at hMemS
        exact hStep (.next c₀') hMemS
      have hNextLt : nextPC₀ < p₀.length := pc_lt_length_of_ramRunHaltsAt G hH'
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let c_L' : RAMCfg (linkRegs r_R r_A) :=
        { c_L with pc := basePC + callOff2 p₀ nextPC₀, time := c_L.time + 1 }
      refine ⟨c_L', ramExec_det_next hpL (by simp [ramInstrPreCost]; omega) ?_
        (by dsimp [c_L']; omega),
        rfl, hRegs, fun _ _ _ => rfl, hMem, fun _ _ => rfl, by dsimp [c_L']; omega, rfl,
        Finset.subset_union_left⟩
      cases cnd with
      | eq i j =>
          unfold ramStep; rw [hpL]; dsimp only [mapCond]
          simp only [hRegs i, hRegs j]
          have hbEq : decide (c₀.data.regs i = c₀.data.regs j) = bVal := rfl
          rw [hbEq]
          cases hb : bVal
          · simp only [c_L', nextPC₀, hb, Bool.false_eq_true, ↓reduceIte, hpcL, callOff2]
            simp only [callInstrLen2] at hCallSucc
            rw [hCallSucc, Nat.add_assoc]
          · have ht_lt : t < p₀.length := by simpa [nextPC₀, hb] using hNextLt
            simp [c_L', nextPC₀, hb, ht_lt]
      | lt i j =>
          unfold ramStep; rw [hpL]; dsimp only [mapCond]
          simp only [hRegs i, hRegs j]
          have hbLt : decide (c₀.data.regs i < c₀.data.regs j) = bVal := rfl
          rw [hbLt]
          cases hb : bVal
          · simp only [c_L', nextPC₀, hb, Bool.false_eq_true, ↓reduceIte, hpcL, callOff2]
            simp only [callInstrLen2] at hCallSucc
            rw [hCallSucc, Nat.add_assoc]
          · have ht_lt : t < p₀.length := by simpa [nextPC₀, hb] using hNextLt
            simp [c_L', nextPC₀, hb, ht_lt]
  | rand d s =>
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.rand (fR (emb d)) (fR (emb s))) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, ramInstrPreCost, hNP]
      let c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀ := fun v =>
        { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 }
      have hRandEq : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + G) (Fin (c₀.data.regs s + 1))) >>=
            fun v => if Fits w v.val then pure (.next (c₀_next v)) else pure .fault) := by
        unfold ramStepWithin ramStep
        simp only [hp₀_some, ramInstrPreCost, hPre0, ↓reduceIte, bind_assoc]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        by_cases hF : Fits w v.val <;> simp [hF, hPre0, c₀_next]
      have hFitV : ∀ v : Fin (c₀.data.regs s + 1), Fits w v.val := by
        intro v
        by_contra hNF
        apply hStep .fault
        rw [hRandEq]
        refine mem_supportAnsAt_inl_c (c₀.data.regs s) _ v ?_
        simp only [hNF, ↓reduceIte]
        exact mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + G) (Fin (c₀.data.regs s + 1))) >>=
            fun v => pure (.next (c₀_next v))) := by
        rw [hRandEq]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        simp [hFitV v]
      have hHV : ∀ v, ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀
          (fun x => ∀ a ∈ x, a < bankSize) post₀ fuel (c₀_next v) := by
        intro v
        apply hStep (.next (c₀_next v))
        rw [hSW]
        exact mem_supportAnsAt_inl_c (c₀.data.regs s) _ v (mem_supportAnsAt_pure_c ansBudget₀ _)
      refine .randStep d s c₀_next hp₀_some hPre0 hSW hHV (fun _ => ⟨rfl, rfl, rfl⟩) fun hTL => ?_
      let c_L_next : Fin (c₀.data.regs s + 1) → RAMCfg (linkRegs r_R r_A) := fun v =>
        RAMCfg.mk (basePC + callOff2 p₀ (c₀.pc + 1)) (c_L.data.set (fR (emb d)) v.val)
          (c_L.time + 1) c_L.queries c_L.touched
      refine ⟨c_L_next, ?_, fun v => ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩⟩
      · rw [ramExec_step w p maxTime_L c_L (by omega)]
        unfold ramStepWithin ramStep
        simp only [hpL, ramInstrPreCost, hTL, ↓reduceIte, bind_assoc]
        rw [hRegs s]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        simp only [hFitV v, ↓reduceIte, pure_bind, hTL]
        congr 1
        dsimp [c_L_next, callOff2]
        simp only [callInstrLen2] at hCallSucc
        congr 1; omega
      · intro i; by_cases hi : i = d
        · subst hi; simp [c_L_next, c₀_next, RAMData.set]
        · simp [c_L_next, c₀_next, RAMData.set, Function.update_of_ne hi,
            Function.update_of_ne (hInjFR.ne hi), hRegs i]
      · intro rg hrg; simp [c_L_next, RAMData.set, Function.update_of_ne (hrg d)]
  | «macro» m p₁ p₂ p₃ p₄ =>
      rw [hInstr] at hp₀_some
      exfalso
      apply hNotFault
      unfold ramStepWithin ramStep
      rw [hp₀_some]
      dsimp only
      split_ifs <;> simp [RAMMacros.none]
  | query ptr len outR outLen =>
      rw [hInstr] at hBodyAt hp₀_some
      obtain ⟨k, hk, hOutJump, hSiteEq⟩ := hBodyAt
      simp only [Nat.zero_add] at hOutJump hSiteEq
      unfold ramQueryPreOK at hPreQ
      rw [hp₀_some] at hPreQ
      obtain ⟨hQA, _, hMemPre⟩ := hPreQ
      have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr)
          (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
        fun x hx => hMemPre x (Finset.mem_union_right _ hx)
      have hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin
        simp only [hp₀_some, ramInstrPreCost]
        have : ¬ (c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀) := by omega
        simp [this]
      have hFitQ : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        simp [hp₀_some, ramInstrPreCost, hPreT', hNF]
      rcases hDec : BitCodec.decode (α := G.Domain)
          (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with _ | ⟨gq, rem⟩
      · exfalso; apply hNotFault; unfold ramStepWithin ramStep
        have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        simp [hp₀_some, ramInstrPreCost, hPreT', hFitQ, hDec]
      · refine .querySite ptr len outR outLen k gq rem hp₀_some ⟨hk, hSiteEq⟩ hQA hPreT hFitQ
          hIco hDec ?_ ?_
        · intro ans hShort
          let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
          let ws := packBits w bits
          have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
          let kAns : G.Range gq → OracleComp (unifSpec + G) (RAMStep r₀) := fun a =>
            let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
            let wL := packBits w b
            let cN : RAMCfg r₀ :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen b.length,
                  writeWords c₀.data.mem (c₀.data.regs outR) wL⟩
                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + wL.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪
                  Finset.Ico (c₀.data.regs ptr)
                    (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                  Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + wL.length) }
            if Fits w b.length ∧ Fits w (c₀.data.regs outR + wL.length) then
              if cN.time ≤ T₀ then pure (.next cN) else pure .fault
            else pure .fault
          have hQSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
              ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
                  OracleComp (unifSpec + G) (G.Range gq)) >>= kAns) := by
            unfold ramStepWithin ramStep
            simp only [hp₀_some, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
            dsimp only [kAns]
            by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
                Fits w (c₀.data.regs outR +
                  (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
            · by_cases h2 : c₀.time + 1 + wordsFor w (c₀.data.regs len) +
                  (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T₀
              · simp [h1, h2, Finset.union_assoc]
              · simp [h1, h2]
            · simp [h1]
          have hFitBoth : Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) := by
            by_contra hNFO
            apply hStep .fault
            rw [hQSW]
            refine mem_supportAnsAt_inr_c gq kAns ans hShort ?_
            have hkF : kAns ans = pure .fault := by
              dsimp only [kAns]; exact ite_eq_right_iff.2 fun h => absurd h hNFO
            rw [hkF]; exact mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault
          have hTimeOut : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
            by_contra hNTO
            apply hStep .fault
            rw [hQSW]
            refine mem_supportAnsAt_inr_c gq kAns ans hShort ?_
            have hkF : kAns ans = pure .fault := by
              dsimp only [kAns]
              rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h]
              exact ite_eq_right_iff.2 fun h => absurd h hNTO
            rw [hkF]; exact mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault
          let c₀' : RAMCfg r₀ :=
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen bits.length,
                writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
              time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
              queries := c₀.queries + 1
              touched := c₀.touched ∪
                Finset.Ico (c₀.data.regs ptr)
                  (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
          have hHAns : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀
              (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀' := by
            apply hStep (.next c₀')
            rw [hQSW]
            refine mem_supportAnsAt_inr_c gq kAns ans hShort ?_
            have hkN : kAns ans = pure (.next c₀') := by
              dsimp only [kAns]
              rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h]
              exact ite_eq_left_iff.2 fun h => absurd hTimeOut h
            rw [hkN]; exact mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀')
          have hOutIco : ∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length),
              x < bankSize := by
            cases fuel with
            | zero => exact False.elim hHAns
            | succ _ => exact fun x hx => hHAns.2.2.2.1 x (Finset.mem_union_right _ hx)
          exact ⟨hFitBoth.1, hFitBoth.2, hTimeOut, hOutIco, hHAns⟩
        · intro hFitK hTL
          have hStubK := compileCallQStubsAux_progAt (r_A := r_A) emb bankBase bankSize qCallPC
            qStubsBase 0 (advQuerySitesAux 0 p₀) hPQStubs k hk
          simp only [Nat.zero_add, hSiteEq] at hStubK
          have hPtrLt : c_L.data.regs (fR (emb len)) ≠ 0 →
              c_L.data.regs (fR (emb ptr)) < bankSize := by
            rw [hRegs len, hRegs ptr]
            intro hne
            have hwf_pos : 0 < wordsFor w (c₀.data.regs len) := by
              have h := wordsFor_gt_div_of_lt hw (by omega : 0 < c₀.data.regs len)
              rw [Nat.zero_div] at h
              omega
            exact hIco (c₀.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP, hAO, hRI, hFr⟩ :=
            exec_callQStub (spec := W) emb bankBase bankSize qStubsBase qCallPC k
              (basePC + ((p₀.take c₀.pc).map callInstrLen2).sum) c₀.pc ptr len outR outLen
              hFitAll hBankFit hBankSzFit hFitK hOutJump hStubK c_L hpcL hZero hPtrLt hTL
          rw [hRegs len] at hAL hAP
          rw [hRegs ptr] at hAP
          rw [hRegs outR] at hAO
          have hAP_lo : bankBase ≤ c_L'.data.regs regAPtr := by
            rw [hAP]; split_ifs <;> omega
          have hAP_hi : c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤
              bankBase + bankSize := by
            rw [hAP, hAL]
            by_cases hl0 : c₀.data.regs len = 0
            · simp [hl0, wordsFor_zero]
            · simp only [hl0, ↓reduceIte]
              have hwf_pos : 0 < wordsFor w (c₀.data.regs len) := by
                have h := wordsFor_gt_div_of_lt hw (by omega : 0 < c₀.data.regs len)
                rw [Nat.zero_div] at h
                omega
              have hlast := hIco (c₀.data.regs ptr + (wordsFor w (c₀.data.regs len) - 1))
                (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
              omega
          have hUnp : unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr)
              (c_L'.data.regs regALen) =
              unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) := by
            rw [hmem', hAP, hAL]
            exact unpackWords_bank_eq hMem hIco
          exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP_lo, hAP_hi, hUnp, hAO, hRI, hFr⟩
  | halt ptr len =>
      rw [hInstr] at hBodyAt hp₀_some
      obtain ⟨m, hm, hOutJump, hSiteEq⟩ := hBodyAt
      simp only [Nat.zero_add] at hOutJump hSiteEq
      have hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin
        simp only [hp₀_some, ramInstrPreCost]
        have : ¬ (c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀) := by omega
        simp [this]
      have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
      have hFitH : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        simp [hp₀_some, ramInstrPreCost, hPreT', hNF]
      let outBits := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      let c₀' : RAMCfg r₀ :=
        { c₀ with time := c₀.time + 1 + wordsFor w (c₀.data.regs len)
                  touched := c₀.touched ∪
                    Finset.Ico (c₀.data.regs ptr)
                      (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          pure (.halt outBits c₀') := by
        unfold ramStepWithin ramStep
        simp [hp₀_some, ramInstrPreCost, hPreT', hPreT, hFitH, outBits, c₀']
      have hPostAll : c₀'.time ≤ T₀ ∧ c₀'.queries ≤ Q₀ ∧ c₀'.touched.card ≤ Sp₀ ∧
          (∀ x ∈ c₀'.touched, x < bankSize) ∧ post₀ outBits ⟨c₀'.data, c₀'.touched⟩ := by
        have hMemS := mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.halt outBits c₀')
        rw [← hSW] at hMemS
        exact hStep (.halt outBits c₀') hMemS
      have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr)
          (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
        fun x hx => hPostAll.2.2.2.1 x (Finset.mem_union_right _ hx)
      refine .haltSite ptr len outBits c₀' hp₀_some hSW rfl hPreT hFitH hIco
        hPostAll.2.2.2.2 fun hTL => ?_
      have hStubM := compileCallHStubsAux_progAt (r_A := r_A) emb bankBase exitPC hStubsBase
        (advHaltSitesAux 0 p₀) hPHStubs m hm
      rw [hSiteEq] at hStubM
      have hPtrFit : c_L.data.regs (fR (emb len)) ≠ 0 →
          Fits w (bankBase + c_L.data.regs (fR (emb ptr))) := by
        rw [hRegs len, hRegs ptr]
        intro hne
        have hwf_pos : 0 < wordsFor w (c₀.data.regs len) := by
          have h := wordsFor_gt_div_of_lt hw (by omega : 0 < c₀.data.regs len)
          rw [Nat.zero_div] at h
          omega
        have hpLt := hIco (c₀.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        unfold Fits; omega
      obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP, hFr⟩ :=
        exec_callHStub (spec := W) emb bankBase hStubsBase exitPC m
          (basePC + ((p₀.take c₀.pc).map callInstrLen2).sum) c₀.pc ptr len
          hBankFit hOutJump hStubM c_L hpcL hZero hPtrFit hTL
      rw [hRegs len] at hAL hAP
      rw [hRegs ptr] at hAP
      have hAP_lo : bankBase ≤ c_L'.data.regs regAPtr := by
        rw [hAP]; split_ifs <;> omega
      have hAP_hi : c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤
          bankBase + bankSize := by
        rw [hAP, hAL]
        by_cases hl0 : c₀.data.regs len = 0
        · simp [hl0, wordsFor_zero]
        · simp only [hl0, ↓reduceIte]
          have hwf_pos : 0 < wordsFor w (c₀.data.regs len) := by
            have h := wordsFor_gt_div_of_lt hw (by omega : 0 < c₀.data.regs len)
            rw [Nat.zero_div] at h
            omega
          have hlast := hIco (c₀.data.regs ptr + (wordsFor w (c₀.data.regs len) - 1))
            (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          omega
      have hUnp : unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr)
          (c_L'.data.regs regALen) = outBits := by
        rw [hmem', hAP, hAL]
        exact unpackWords_bank_eq hMem hIco
      exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP_lo, hAP_hi, hUnp, hFr⟩

private theorem compileCallBodyAux2_progAllowed {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankReg : Fin (linkRegs r_R r_A)) (basePC qStubsBase hStubsBase faultPC : ℕ)
    (p₀ : RAMProgram r₀)
    (hEmb : ∀ i, regOK (fR (emb i)) = true)
    (hT1 : regOK regTmp1 = true)
    (hFault : tgtOK faultPC)
    (hQGe : basePC ≤ qStubsBase) (hHGe : basePC ≤ hStubsBase)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ∀ (qIdx hIdx : ℕ) (rem : RAMProgram r₀),
      ProgAllowed regOK tgtOK
        (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC
          p₀ qIdx hIdx rem)
  | _, _, [] => by simp [compileCallBodyAux2, InstrAllowed, hFault]
  | qIdx, hIdx, instr :: rest => by
      cases instr with
      | const d _ | copy d _ | bin _ d _ _ | rand d _ =>
          simp only [compileCallBodyAux2, compileCallInstr2]
          exact progAllowed_append (by simp [InstrAllowed, hEmb d])
            (compileCallBodyAux2_progAllowed emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | load d _ =>
          simp only [compileCallBodyAux2, compileCallInstr2]
          exact progAllowed_append (by simp [InstrAllowed, hT1, hEmb d])
            (compileCallBodyAux2_progAllowed emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | store _ _ =>
          simp only [compileCallBodyAux2, compileCallInstr2]
          exact progAllowed_append (by simp [InstrAllowed, hT1])
            (compileCallBodyAux2_progAllowed emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | «macro» _ _ _ _ _ =>
          simp only [compileCallBodyAux2, compileCallInstr2]
          exact progAllowed_append (by simp [InstrAllowed, hFault])
            (compileCallBodyAux2_progAllowed emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | jump t =>
          simp only [compileCallBodyAux2, compileCallInstr2]
          have hT : tgtOK (if t < p₀.length then basePC + callOff2 p₀ t else faultPC) := by
            split_ifs with ht <;> [exact hGe _ (by omega); exact hFault]
          exact progAllowed_append (by simp [InstrAllowed, hT])
            (compileCallBodyAux2_progAllowed emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | branch _ t =>
          simp only [compileCallBodyAux2, compileCallInstr2]
          have hT : tgtOK (if t < p₀.length then basePC + callOff2 p₀ t else faultPC) := by
            split_ifs with ht <;> [exact hGe _ (by omega); exact hFault]
          exact progAllowed_append (by simp [InstrAllowed, hT])
            (compileCallBodyAux2_progAllowed emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | query _ _ _ _ =>
          simp only [compileCallBodyAux2, compileCallInstr2]
          exact progAllowed_append (by simp [InstrAllowed, hGe (qStubsBase + 11 * qIdx) (by omega)])
            (compileCallBodyAux2_progAllowed emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe (qIdx + 1) hIdx rest)
      | halt _ _ =>
          simp only [compileCallBodyAux2, compileCallInstr2]
          exact progAllowed_append (by simp [InstrAllowed, hGe (hStubsBase + 5 * hIdx) (by omega)])
            (compileCallBodyAux2_progAllowed emb bankReg basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx (hIdx + 1) rest)

private theorem compileCallQStubsAux_progAllowed {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankBase bankSize qCallPC : ℕ)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true)
    (hAO : regOK regAOut = true) (hRI : regOK regRetIdx = true) (hT1 : regOK regTmp1 = true)
    (hQCall : tgtOK qCallPC) :
    ∀ (stubPC k : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      (∀ t, stubPC ≤ t → tgtOK t) →
      ProgAllowed regOK tgtOK
        (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC stubPC k sites)
  | _, _, [], _ => by simp [compileCallQStubsAux]
  | stubPC, k, (_, _, _, _, _) :: rest, hGe => by
      simp only [compileCallQStubsAux]
      refine progAllowed_append ?_
        (compileCallQStubsAux_progAllowed emb bankBase bankSize qCallPC hAP hAL hAO hRI hT1 hQCall
          (stubPC + 11) (k + 1) rest fun t ht => hGe t (by omega))
      simp [compileCallQStub, InstrAllowed, hAP, hAL, hAO, hRI, hT1, hQCall,
        hGe (stubPC + 4) (by omega), hGe (stubPC + 8) (by omega), hGe (stubPC + 9) (by omega)]

private theorem compileCallHStubsAux_progAllowed {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankBase exitPC : ℕ)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true)
    (hExit : tgtOK exitPC) :
    ∀ (stubPC : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      (∀ t, stubPC ≤ t → tgtOK t) →
      ProgAllowed regOK tgtOK (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC stubPC sites)
  | _, [], _ => by simp [compileCallHStubsAux]
  | stubPC, (_, _, _) :: rest, hGe => by
      simp only [compileCallHStubsAux]
      refine progAllowed_append ?_
        (compileCallHStubsAux_progAllowed emb bankBase exitPC hAP hAL hExit (stubPC + 5) rest
          fun t ht => hGe t (by omega))
      simp [compileCallHStub, InstrAllowed, hAP, hAL, hExit, hGe (stubPC + 4) (by omega)]

/-- **`ProgAllowed` certificate for `relocCallUnit2`:** contains zero `.query`s, writes no protected
cap register, and jumps only to `≥ basePC` or `{qCallPC, exitPC, faultPC}`. -/
theorem relocCallUnit2_progAllowed {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {tgtOK : ℕ → Prop}
    (hQCall : tgtOK qCallPC) (hExit : tgtOK exitPC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀) := by
  have hEmb : ∀ i, (!isProtectedCapReg (fR (r_A := r_A) (emb i))) = true := by
    intro i; simp [not_isProtectedCapReg_fR]
  have hAP : (!isProtectedCapReg (regAPtr (r_R := r_R) (r_A := r_A))) = true := rfl
  have hAL : (!isProtectedCapReg (regALen (r_R := r_R) (r_A := r_A))) = true := rfl
  have hAO : (!isProtectedCapReg (regAOut (r_R := r_R) (r_A := r_A))) = true := rfl
  have hRI : (!isProtectedCapReg (regRetIdx (r_R := r_R) (r_A := r_A))) = true := rfl
  have hT1 : (!isProtectedCapReg (regTmp1 (r_R := r_R) (r_A := r_A))) = true := rfl
  dsimp only [relocCallUnit2]
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · exact compileCallBodyAux2_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankReg basePC _ _ faultPC p₀ hEmb hT1 hFault (by omega) (by omega) hGe 0 0 p₀
  · exact compileCallQStubsAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankBase bankSize qCallPC hAP hAL hAO hRI hT1 hQCall _ 0 _ fun t ht => hGe t (by omega)
  · exact compileCallHStubsAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankBase exitPC hAP hAL hExit _ _ fun t ht => hGe t (by omega)
  · refine binTreeAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      regRetIdx regTmp1 regOutLen hT1 _ 0 _ _ ?_ fun t ht => hGe t (by omega)
    intro x hx
    dsimp only [callDispLeaves2] at hx
    obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨hEmb outLen, hGe _ (by omega)⟩


private def binTreeLen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | _, 1 => 2
  | 0, _ + 2 => 1
  | fuel + 1, n + 2 =>
      let m := (n + 2) / 2
      2 + binTreeLen fuel ((n + 2) - m) + binTreeLen fuel m

private theorem binTreeAux_length_eq {r : ℕ} (regRet regTmp regVal : Fin r) :
    ∀ (fuel idxBase basePC : ℕ) (ls : List (Fin r × ℕ)),
      (binTreeAux regRet regTmp regVal fuel idxBase basePC ls).length = binTreeLen fuel ls.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro idxBase basePC ls
      rcases ls with _ | ⟨⟨a, b⟩, _ | ⟨l₂, rest⟩⟩ <;> rfl
  | succ fuel ih =>
      intro idxBase basePC ls
      rcases ls with _ | ⟨⟨a, b⟩, _ | ⟨l₂, rest⟩⟩
      · rfl
      · rfl
      · have hD : (List.drop ((rest.length + 2) / 2) ((a, b) :: l₂ :: rest)).length =
            rest.length + 2 - (rest.length + 2) / 2 := by
          simp
        have hT : (List.take ((rest.length + 2) / 2) ((a, b) :: l₂ :: rest)).length =
            (rest.length + 2) / 2 := by
          rw [List.length_take_of_le (by simp; omega)]
        change (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC ((a, b) :: l₂ :: rest)).length =
          binTreeLen (fuel + 1) (rest.length + 2)
        dsimp only [binTreeAux, binTreeLen]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [ih, ih]
        change 0 + 1 + 1 +
          binTreeLen fuel (List.drop ((rest.length + 2) / 2) ((a, b) :: l₂ :: rest)).length +
          binTreeLen fuel (List.take ((rest.length + 2) / 2) ((a, b) :: l₂ :: rest)).length = _
        rw [hD, hT]

/-- `binTreeAux` length depends only on `fuel` and `leaves.length` (independent of `idxBase`,
`basePC`, and leaf contents). -/
theorem binTreeAux_length_of_eq_len {r : ℕ} (regRet regTmp regVal : Fin r)
    (fuel idx₁ base₁ idx₂ base₂ : ℕ) (ls₁ ls₂ : List (Fin r × ℕ))
    (hLen : ls₁.length = ls₂.length) :
    (binTreeAux regRet regTmp regVal fuel idx₁ base₁ ls₁).length =
      (binTreeAux regRet regTmp regVal fuel idx₂ base₂ ls₂).length := by
  rw [binTreeAux_length_eq, binTreeAux_length_eq, hLen]

/-- `relocCallUnit2` length is completely independent of `bankBase`, `bankSize`, `basePC`, `qCallPC`,
`exitPC`, and `faultPC`. -/
theorem relocCallUnit2_length_eq_zero {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length =
      (relocCallUnit2 (r_A := r_A) emb bankReg 0 0 0 0 0 0 p).length := by
  dsimp only [relocCallUnit2]
  simp only [List.length_append, compileCallBodyAux2_length, compileCallQStubsAux_length,
    compileCallHStubsAux_length]
  have hBT := binTreeAux_length_of_eq_len (r := linkRegs r_R r_A) regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p).length)
    0 (basePC + (p.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length)
    0 (0 + (p.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length)
    (callDispLeaves2 emb basePC p (advQuerySitesAux 0 p))
    (callDispLeaves2 emb 0 p (advQuerySitesAux 0 p))
    (by simp [callDispLeaves2])
  omega

/-- **`< immCapC` (`2 ^ 192`) instruction-bit bound for `relocCallUnit2`:**
holds for all PCs `< 2 ^ 192` (covering both `w = 64` and `w = 192` even when `D_A ≥ 2 ^ 64`). -/
theorem relocCallUnit2_instrSum_le_len_immCapC {r₀ r_A : ℕ} (emb : Fin r₀ → Fin rChain)
    (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hBankReg : RegSmall bankReg = true)
    (hBank : bankBase < immCapC)
    (hBankSz : bankSize < immCapC)
    (hEnd : basePC + (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC
      faultPC p).length < immCapC)
    (hQC : qCallPC < immCapC)
    (hEx : exitPC < immCapC)
    (hFl : faultPC < immCapC) :
    ((relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤
      ramProgramBits p + 10000 * p.length + 1000 := by
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * (advQuerySitesAux 0 p).length
  have hBodyLe : basePC + (p.map callInstrLen2).sum < immCapC := by
    simp only [relocCallUnit2, List.length_append, compileCallBodyAux2_length] at hEnd; omega
  have hSafeT : ∀ t, (if t < p.length then basePC + callOff2 p t else faultPC) < immCapC := fun t => by
    split_ifs with ht
    · have := callOff2_le_sum p t; omega
    · exact hFl
  refine AutoLinkNativeRelocCall.relocCallUnit_instrSum_gen emb bankBase bankSize basePC qCallPC
    exitPC faultPC p callInstrLen2
    (compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p)
    (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p)
    (callDispLeaves2 (r_A := r_A) emb basePC p (advQuerySitesAux 0 p)) _
    hBank hBankSz hEnd hQC hEx hFl rfl (compileCallBodyAux2_length _ _ _ _ _ _ _ _ _ _)
    (fun _ _ => rfl) (fun _ _ instr rest => by cases instr <;> rfl)
    (fun qOrd hOrd instr hQ hH => by
      cases instr with
      | const d v =>
          have hR := regSmall_fR_chain (r_A := r_A) (emb d)
          simp only [RegSmall, decide_eq_true_eq] at hR
          have hd : natFieldBits (fR (r_A := r_A) (emb d)).val ≤ 26 :=
            le_trans (natFieldBits_le_of_lt_pow hR) (by decide)
          simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
      | branch cnd t =>
          refine le_trans (ramInstrBits_sum_le_of_progSmallC ?_) ?_
          · cases cnd <;> simp [ProgSmallC, compileCallInstr2, mapCond, InstrSmallC, regSmall_fR_chain, hSafeT t]
          · rw [compileCallInstr2_length]; dsimp only [callInstrLen2]; omega
      | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | rand _ _ | «macro» _ _ _ _ _ | query _ _ _ _ | halt _ _ =>
          refine le_trans (ramInstrBits_sum_le_of_progSmallC ?_) ?_
          · simp [ProgSmallC, compileCallInstr2, InstrSmallC, regSmall_sys, regSmall_fR_chain,
              hBankReg, hFl, hSafeT, qStubsBase, hStubsBase, hQ, hH]
          · rw [compileCallInstr2_length]; dsimp only [callInstrLen2]; omega)
    (by simp [callDispLeaves2])
    (fun l hl => by
      obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hl
      exact ⟨regSmall_fR_chain _, by dsimp only; have := callOff2_le_sum p (pc + 1); omega⟩)

/-- **CPS + Query-Bounded Phase Engine (`relocCallUnit2_exec_foldQB`):**
couples `ramExec` on a bank-relocated phase `p₀` (over `Prim + G`) directly against CPS `foldSub`,
allowing `.inl pq` calls to step through `PE.exec_midPrim` (decrementing `cap0` via `PrimEnvQB`)
and `.inr gq` calls to invoke CPS `stepGame` (supporting short-circuiting when parent fuel hits `0`
as well as 2-stage pause/resume!). -/
theorem relocCallUnit2_exec_foldQB {ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {clsP : Fin 4 → spec_out.Domain → Bool}
    {r₀ r_A : ℕ} {σ_ext β : Type}
    (emb : Fin r₀ → Fin rChain) (hInj : Function.Injective emb)
    (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {w T₀ Q₀ Sp₀ maxTime : ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {p : RAMProgram (linkRegs rChain r_A)}
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : (gq : G.Domain) → σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (K_cont : List Bool → RAMCfg r₀ → σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_none : σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hw : 1 ≤ w)
    (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hProg : ProgAt p basePC
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hInvStep : ∀ {tRem₁ tRem₂ qRem cap0 cap1 : ℕ} {st : σ_ext}
        {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem₁ qRem cap0 cap1 st c₁ →
      tRem₂ + 1 ≤ tRem₁ →
      c₂.time ≤ c₁.time + 2 →
      c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (emb i)) →
        c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c₂.data.mem addr = c₁.data.mem addr) →
      Inv_ext tRem₂ qRem cap0 cap1 st c₂)
    (hInvBank : ∀ {tRem qRem cap0 cap1 : ℕ} {st : σ_ext}
        {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem qRem cap0 cap1 st c_L → c_L.data.regs bankReg = bankBase)
    (hTimeBudget : ∀ {tRem qRem cap0 cap1 : ℕ} {st : σ_ext}
        {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem qRem cap0 cap1 st c_L →
      c_L.time + 16 ≤ maxTime)
    (hQueryPrim : ∀ (qRem cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (pq : Prim.Domain) (rem : List Bool)
        (K_after : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      let dispPC := relocCallDispPC2 basePC p₀
      RAMDataFits w c₀.data →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.queries + (qRem + 1) ≤ Q₀ →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      BitCodec.decode (α := (Prim + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) =
          some (.inl pq, rem) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G).Range q')
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀ ∧
        Fits w bits.length ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR)
          (c₀.data.regs outR + (packBits w bits).length), x < bankSize)) →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) →
      c_q.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext (T₀ - c₀.time) (qRem + 1) cap0 cap1 st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧
        c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
          (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits
        let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
        c_d.pc = dispPC →
        c_d.data.regs regZero = 0 →
        c_d.data.regs regOutLen = bits.length →
        c_d.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
        (∀ u < bankSize,
          c_d.data.mem (bankBase + u) = (writeWords c₀.data.mem (c₀.data.regs outR) ws) u) →
        c_d.time + (2 * w + 4) ≤ maxTime →
        (∀ c_L' : RAMCfg (linkRegs rChain r_A),
          c_L'.time ≤ c_d.time + (2 * w + 4) →
          c_L'.queries = c_d.queries →
          c_L'.touched = c_d.touched →
          c_L'.data.mem = c_d.data.mem →
          (∀ rg : Fin (linkRegs rChain r_A),
            rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
          Inv_ext (T₀ - tNext) qRem (cap0 - 1) cap1 st c_L') →
        CoupPureQB
          (liftPred (clsP 0))
          (liftPred (clsP 1))
          Rel_final (cap0 - 1) cap1
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans)) →
      CoupPureQB
        (liftPred (clsP 0))
        (liftPred (clsP 1))
        Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (simPrim pq >>= K_after))
    (hQueryGame : ∀ (qRem cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (gq : G.Domain) (rem : List Bool)
        (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      let dispPC := relocCallDispPC2 basePC p₀
      RAMDataFits w c₀.data →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.queries + (qRem + 1) ≤ Q₀ →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      BitCodec.decode (α := (Prim + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) =
          some (.inr gq, rem) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : G.Range gq // ShortAnsAt G ansG gq a },
        let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G).Range q')
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀ ∧
        Fits w bits.length ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR)
          (c₀.data.regs outR + (packBits w bits).length), x < bankSize)) →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) →
      c_q.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext (T₀ - c₀.time) (qRem + 1) cap0 cap1 st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧
        c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a })
          (st' : σ_ext) (cap0' cap1' : ℕ) (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits
        let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
        c_d.pc = dispPC →
        c_d.data.regs regZero = 0 →
        c_d.data.regs regOutLen = bits.length →
        c_d.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
        (∀ u < bankSize,
          c_d.data.mem (bankBase + u) = (writeWords c₀.data.mem (c₀.data.regs outR) ws) u) →
        c_d.time + (2 * w + 4) ≤ maxTime →
        (∀ c_L' : RAMCfg (linkRegs rChain r_A),
          c_L'.time ≤ c_d.time + (2 * w + 4) →
          c_L'.queries = c_d.queries →
          c_L'.touched = c_d.touched →
          c_L'.data.mem = c_d.data.mem →
          (∀ rg : Fin (linkRegs rChain r_A),
            rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
          Inv_ext (T₀ - tNext) qRem cap0' cap1' st' c_L') →
        CoupPureQB
          (liftPred (clsP 0))
          (liftPred (clsP 1))
          Rel_final cap0' cap1'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans st')) →
      CoupPureQB
        (liftPred (clsP 0))
        (liftPred (clsP 1))
        Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (stepGame gq st K_after))
    (hExit : ∀ (qRem cap0 cap1 : ℕ) (st : σ_ext) (out₀ : List Bool) (c₀_end : RAMCfg r₀)
        (c_pre c_ex : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w c₀_end.data →
      c₀_end.time ≤ T₀ →
      c₀_end.queries + qRem ≤ Q₀ →
      post₀ out₀ ⟨c₀_end.data, c₀_end.touched⟩ →
      Inv_ext (T₀ - c₀_end.time + 1) qRem cap0 cap1 st c_pre ∨
        (∃ tRem, Inv_ext tRem qRem cap0 cap1 st c_pre ∧ 1 ≤ tRem) →
      c_ex.pc = exitPC →
      c_ex.data.regs regZero = 0 →
      c_ex.data.regs regALen = out₀.length →
      bankBase ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out₀ →
      (∀ i : Fin r₀, c_ex.data.regs (fR (emb i)) = c₀_end.data.regs i) →
      (∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀_end.data.mem u) →
      c_ex.time ≤ c_pre.time + 6 →
      c_ex.queries = c_pre.queries →
      c_ex.touched = c_pre.touched →
      c_ex.data.mem = c_pre.data.mem →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regALen] : List _) → c_ex.data.regs rg = c_pre.data.regs rg) →
      CoupPureQB
        (liftPred (clsP 0))
        (liftPred (clsP 1))
        Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_ex))
        (K_cont out₀ c₀_end st)) :
    ∀ {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs rChain r_A)}
      {cap0 cap1 : ℕ} {st₀ : σ_ext},
      RAMDataFits w c₀.data →
      ramRunHaltsAt (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
        (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ (ansBudgetSum bPrim ansG) fuel c₀ →
      c_L.pc = basePC + callOff2 p₀ c₀.pc →
      c_L.data.regs regZero = 0 →
      (∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext (T₀ - c₀.time) (Q₀ - c₀.queries) cap0 cap1 st₀ c_L →
      CoupPureQB
        (liftPred (clsP 0))
        (liftPred (clsP 1))
        Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub simPrim stepGame
          (fun o₀ st' => match o₀ with
            | some (out₀, c₀_end) => K_cont out₀ c₀_end st'
            | none => K_none st')
          (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramExec (spec := Prim + G) w p₀ T₀ c₀))
          st₀) := by
  intro fuel c₀ c_L cap0 cap1 st₀ hFits₀ hH hCanon hpcL hZero hRegs hMem hInv
  exact AutoLinkNativeRelocCall.relocCall_exec_fold_gen (QSt := ℕ)
    (bPrim := bPrim) (ansG := ansG) (ansOut := ansOut) (clsP := clsP)
    emb hInj bankBase bankSize basePC qCallPC exitPC (callOff2 p₀) (relocCallDispPC2 basePC p₀) 2 p₀
    simPrim stepGame Inv_ext (fun qRem c _ => qRem = Q₀ - c.queries)
    (fun qRem c _ => qRem = Q₀ - c.queries) (fun qRem c _ => qRem = Q₀ - c.queries)
    (fun qRem _ _ => qRem - 1) (fun qRem _ _ => qRem - 1) Rel_final K_cont K_none hw hSitesLt
    (fun hH' hpc hZ hR hM hI => by
      rcases relocCall2_step_classify (Prim + G) spec_out emb hInj (maxTime_L := maxTime)
          (by omega) hEndBank hBankFit hBankSzFit hProg hH' hpc hZ hR hM (hInvBank hI) with
        ⟨c', a, b, c, d, e⟩ | ⟨d, s, cn, a, b, c, f, g, h⟩ |
        ⟨ptr, len, outR, outLen, k, q_src, rem, a, b, c, d, e, f, g, h, i⟩ |
        ⟨ptr, len, outBits, c', a, b, c, d, e, f, g, h⟩
      · exact .detStep c' a b c d e
      · exact .randStep d s cn a b c f g h
      · exact .querySite ptr len outR outLen k q_src rem a b c d e f g h i
      · exact .haltSite ptr len outBits c' a b c d e f g h)
    (fun hk hSite c_d hpc hRI hT => by
      obtain ⟨c', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        relocCallDisp2_exec (spec := spec_out) (maxTime := maxTime) emb bankReg bankBase bankSize
          basePC qCallPC exitPC faultPC p₀ hProg hk hSite (by unfold Fits; exact hSitesLt) c_d hpc hRI (by omega)
      exact ⟨c', h1, h2, h3, h4, h5, by omega, h7, h8⟩)
    (fun hq hB => by rw [hq]; exact hB)
    (fun hq hB v => by rw [hq v]; exact hB)
    (fun hPreQ hq hB => ⟨hB, fun ans => by rw [hq ans, hB]; omega⟩)
    (fun hPreQ hq hB => ⟨hB, fun ans => by rw [hq ans, hB]; omega⟩)
    (fun hI htr ht hq htc hfr hmo => hInvStep hI htr ht hq htc hfr hmo)
    (fun hI => hTimeBudget hI)
    (fun qRem c0 c1 st c c_q ptr len outR outLen k hk pq rem K_a hF hPOK hS hp hPT hPQ hQB hDec hIco hAns
         hpc hZ hAL hAPL hAPH hU hAO hRI hR hM ⟨c_pre, hIPre, hRest⟩ hCont => by
      have hSub : qRem = (qRem - 1) + 1 := by omega
      exact hQueryPrim (qRem - 1) c0 c1 st c c_q ptr len outR outLen k hk pq rem K_a hF hS hp hPT (by omega)
        hQB hDec hIco hAns hpc hZ hAL hAPL hAPH hU hAO hRI hR hM ⟨c_pre, hSub ▸ hIPre, hRest⟩ hCont)
    (fun qRem c0 c1 st c c_q ptr len outR outLen k hk gq rem K_a hF hGOK hS hp hPT hPQ hQB hDec hIco hAns
         hpc hZ hAL hAPL hAPH hU hAO hRI hR hM ⟨c_pre, hIPre, hRest⟩ hCont => by
      have hSub : qRem = (qRem - 1) + 1 := by omega
      exact hQueryGame (qRem - 1) c0 c1 st c c_q ptr len outR outLen k hk gq rem K_a hF hS hp hPT (by omega)
        hQB hDec hIco hAns hpc hZ hAL hAPL hAPH hU hAO hRI hR hM ⟨c_pre, hSub ▸ hIPre, hRest⟩ hCont)
    (fun qRem c0 c1 st out₀ c_end c_pre c_ex hF hT hQ hBud hPost hIPre =>
      hExit qRem c0 c1 st out₀ c_end c_pre c_ex hF hT (by omega) hPost (Or.inr hIPre))
    ⟨by decide, by decide⟩ hFits₀ hH hCanon rfl hpcL hZero hRegs hMem hInv

end RelocCallUnit2

end Computational.Proofs.WordRAM.Link.RelocCallUnit2
