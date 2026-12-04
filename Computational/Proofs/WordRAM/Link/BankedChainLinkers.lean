/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSub, AmbEnv, BankGeom, PhaseQSpec, StageInMode, PassAInMode, rChain appear in public signatures
public import Computational.Specifications.Session.AbstractInSec -- proof-setup: allow-public-import SessOracleAdvRAMWithin, SessPrgAdvRAMWithin, sessionTimeH, sessionDescH appear in public witness theorems
public import Computational.Specifications.LibsignalCli.CliBudgets -- proof-setup: allow-public-import X25519Pt, cliSessPrimsA appear in public §5 witness theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked
import Computational.Proofs.WordRAM.Link.AutoLinkNativeBitLoop
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics

/-!
# Top-Level Single-Hub Banked Chain Closers (`BankedChainLinkers`)

Untrusted companion module to `BankedChainStages` (`0` `ReductionDsl/` or `Proofs/WordRAM/Session/`
imports; `std3` axioms only) closing banked coroutine chains into standalone `OracleWordRAM`
programs (`TargetRAMWithin` + syntactic `IsQueryBoundP` with zero behavioural hypotheses):

1. **§1. Top-Level Bank-`14` Slots (`28..31`), `dropPrefixPackCode`, `canonBoolHaltCode`, &
   `simPrimAdv` / `simPrimCoin` Answer-Restriction Bridges.**
2. **§2. Parametric `TopPrologue` & `SubSkel` Interface + Concrete L2 Prologues (`l2AdvPrologue`,
   `l2CoinPrologue`):** unifies static-context L2 chains (`Ctx = Unit`) and dynamic-context L3/Main
   2-stage prefix chains (`Ctx = PrefixCtx × St` in `BankedPrefixLink`).
3. **§3. Top-Level Challenger Closer (`closeAdvSub` & `closeAdvSub_single`):** links any `d ≤ 8`
   `AdvSub` (`CapMode.twoSum`, covering both `ambEnv_l2Adv` and `ambEnv_l3Adv`) into a single-hub
   `RAMProgram (linkRegs rChain r_A)` with unconditional syntactic `IsQueryBoundP` on `.inr (.inl _)`
   (`q_prim`) and `.inr (.inr _)` (`q_chal`), `TargetRAMWithin`, and `eqOnAnsAt` commutation.
4. **§4. Top-Level PRG Distinguisher Closers (`CoinTopEnv`, `closeCoin1`, `closeCoin2`):** links
   any outer 1-stage (`OracleRAMTransducer`, `liftCoin1`) or 2-stage (`TwoStageRAMTransducer`,
   `liftCoin2`) `Prim`-only distinguisher around a `d ≤ 7` `AdvSub` (`CapMode.one`, covering both
   `ambEnv_l2Coin` and `ambEnv_l3Coin`) with unconditional syntactic `IsQueryBoundP` (`q_prim`),
   `TargetRAMWithin`, and exact `=` / `eqOnAnsAt` commutation.
5. **§5. Real-Hook Session Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`)
   Satisfiability Witnesses:** instantiates `closeAdvSub_single` and `closeCoin1_single` over real
   `sessPrimSpec ℓ Pt`, `sessPrimAnsBudget ℓ`, `WireGA ℓ`, `wireAnsBudget ℓ`, `bPrimWords = 2 ^ 18`
   (`> 2 ^ 23 / 64` words), and `wPrimExtra`, proving `T_H ≤ sessionTimeH` and `D_H ≤ sessionDescH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.BankedChainLinkers

open Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics (regUpdate_self)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_jump straightData straightData_mem_of_no_store straightData_regs_of_not_mem
  straightTouched straightWrittenRegs)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeBanked (bankSz_pos globalStateInv_of_frame
  globalStateInv_of_mem_eq globalStateInv_of_single_fR memFits_writeWords_packBits
  outBank_bound_of_ico slotBase_end slotBase_ge stageBank_end writeWords_stageBank_eq writeWords_zero_congr)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeBitLoop (bitCopyLoopCode bitCopyLoop_exec)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall (ramDataFits_of_stepWithin_gen)

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (SessAdvA SessGA SessOracleAdvRAMWithin SessPrgAdvRAMWithin
  SessPrimBundle WireGA cliSessPrimsA fsQA instBitCodecX25519PtAbstract
  instInhabitedX25519PtAbstract ratchetFsAdapterBudgetA sessPrimAnsBudget
  sessionAdviceBudget sessionAnsSlack sessionCostSum sessionDescH sessionGameAnsBound
  sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH sessionWireMin simSessAdv
  simSessCoin wireAnsBudget)
open SessionPrim (sessPrimImpl sessPrimSpec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinAns GameAdvRAMWithinAt
  GameWireCodec LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec WireCodec ansBudgetSum bitCodecPt bitsToNat capQ
  decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma linkOverhead
  natFieldBits natToBits nativeWire packBits ramCanonQueriesWhere ramComposeD ramInstrBits
  ramInstrPreCost ramLinkFactor ramLoad ramProgramBits ramQueryIOK ramQueryPreOK ramRunHaltsAt
  ramRunPhase ramRunWithin ramStep ramStepWithin ramTime ramTime0 ramTimeK ramWireMax
  restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel supportAnsAt unifBridge
  unpackWords wordBits wordsFor writeWords)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len
  encode_prod_len sessPrimImpl_shortAnsAt x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey
  lawful_sessG_domain lawful_sessPrimDomain lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  binTreeAux_length_le isQueryBoundP_mono_nat liftPred natFieldBits_le_of_lt_pow
  natFieldBits_mono natToBits_length_mono ramExec ramExec_det_halt ramExec_step
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec RAMDataFits
  ShortAnsNonemptyAt StreamAppendRegs ValidCapTarget and_two_pow_div bitsToNat_append_single
  capLeafCode capReg
  capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredOne clsPredTwoSum concatPackToACode
  concatPackToACode_exec concatPackToACode_length constBootHeader constBootHeader_exec
  constBootHeader_length copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem
  exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true
  exec_const exec_copy exec_jump exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA
  isProtectedCapReg leafBitTag linkRegs modeNumClasses modeSpec_one modeSpec_twoSum
  natFieldBits_pos_two not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys
  packBits_length packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep
  ramDataFits_ramStepWithin ramInstrBits_ge_six ramLoadAtBankCode ramLoadAtBankCode_exec
  ramLoadAtBankCode_length regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2
  regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero streamAppendCode streamAppendCode_exec streamAppendCode_length
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR tailBits tailBits_length
  tailBits_nil tail_word_lt tail_word_writeWords unpackWords_bank_eq unpackWords_congr
  unpackWords_getElem unpackWords_length wordsFor_ge wordsFor_gt_div_of_lt wordsFor_le_self
  wordsFor_mono wordsFor_succ wordsFor_zero writeWords_bank_eq writeWords_cons writeWords_in
  writeWords_nil writeWords_out writeWords_packBits_snoc)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt AllQueriesFitShortAt
  CoupPure InstrAllowed ProgAllowed advDispBasePC advDispFuel advDispFuel_le_of_lt_pow
  advDispLeaves advHaltSitesAux advQuerySitesAux adv_step_classify_at
  allQueriesFitShortAt_of_allQueriesFit compileAdvUnit
  compileAdvUnit_progAllowed coupPure_simulateQ_of_ansAt np_ramRunHaltsAt_iff progAllowed_append
  progAllowed_cons progAllowed_nil ramCanonQueriesAt_at_query ramCanonQueriesAt_of_det
  ramCanonQueriesAt_of_rand ramLoadAtBankCode_progAllowed streamAppendCode_progAllowed
  unpackWords_writeWords_packBits writeConstWordsCode writeConstWordsCode_exec
  writeConstWordsCode_length writeConstWordsCode_progAllowed zeroMemRange zeroWordsCode
  zeroWordsCode_exec zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (RelocCallStepOutcome callDispLeaves
  callInstrLen callOff callOff_zero extractBoolBitCode extractBoolBitCode_exec
  extractBoolBitCode_length extractBoolBitCode_progAllowed halts_and_eqOnAnsAt_of_coup
  hubFlipTagEntryPC hubLiftInrRawEntryPC hubPassEntryPC hubRetTreePC hubStripFalseEntryPC
  idxTableCode idxTableCode_exec idxTableCode_length idxTableCode_progAllowed liftCoin1 liftCoin2
  liftCoinHandleLoop liftCoinStage1Loop liftEval1 liftEval2 liftHandleLoop liftPrimInrAdv
  liftPrimInrCoin liftStage1Loop loadBoolAtBankCode loadBoolAtBankCode_exec
  loadBoolAtBankCode_length loadBoolAtBankCode_progAllowed packBits_singleton_bool
  primHubTailCode primHubTailCode_length primHubTailCode_progAllowed regHubCaller regHubSaveOut
  regHubWrap relocCallDispPC relocCallDisp_exec relocCallUnit relocCallUnit_length_le_linear
  relocCallUnit_progAllowed relocCall_step_classify shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff
  simPrimAdv simPrimCoin simulateQ_liftPrimInrAdv_comm
  simulateQ_simPrimAdv_liftEval1 simulateQ_simPrimAdv_liftEval2 simulateQ_simPrimCoin_liftCoin1
  simulateQ_simPrimCoin_liftCoin2 singleHub_isQueryBoundP_one singleHub_isQueryBoundP_twoSum_inl
  singleHub_isQueryBoundP_twoSum_inr)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_liftInrRaw hubExec_pass isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap
  isHubSavedReg_regOne isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero
  regSmall_cap regSmall_fR regSmall_sys unpackWords_update_out writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (AllGameQueriesShortAt BankGeom
  GlobalStateInv InitBelow InstrSmallC IsSavedAbove IsSavedMemAbove PrimEnv ProgSmallC
  bankSz constBootHeader_progSmallC copyWordsCode_progSmallC ctxSlotAddr embStage
  embStage_injective extractBoolBitCode_progSmallC foldSub globalStateInv_of_hubNext hrChain
  hubBuf1Addr hubBuf2Addr idxTableCode_progSmallC immCapC isHubSavedReg_of_isSavedAbove isSavedAbove_mono
  isSavedAbove_ne_embStage isSavedAbove_ne_fA isSavedAbove_ne_low_fR isSavedAbove_ne_sys_work
  isSavedMemAbove_mono isSavedMemAbove_not_hub liftGameToPrim primEnv_l2Adv primEnv_l2Coin
  primEnv_l3Adv primEnv_l3Coin primHubTailCode_progSmallC progSmallC_append
  queryDispatchCode_progSmallC rChain ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain
  sBit sFuel1 sFuel2 sMode sRawQSlot slotBase stageBank streamAppendCode_progSmallC
  writeConstWordsCode_progSmallC zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AdvSub AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow PassAInMode PrimEnvQB StageInFits StageInMode advSubOfGameAdv ambEnv_l2Adv
  ambEnv_l2Coin ambEnv_l3Adv ambEnv_l3Coin bankGeom_regimeB foldSub_bind
  foldSub_pure isHubSavedReg_of_isSavedBelow isQueryBoundP_inr_step isSavedBelow_mono
  isSavedBelow_ne_cap isSavedBelow_ne_embStage isSavedBelow_ne_high_fR isSavedBelow_ne_sys
  isSavedMemBelow_mono isSavedMemBelow_not_highSlot isSavedMemBelow_not_hub
  isSavedMemBelow_not_stageBank passAInCode passAInCode_exec passAInCode_progAllowed
  passAInCode_progSmallC passAInStepBound stageInBits stageInCode stageInCode_exec
  stageInCode_progAllowed stageInCode_progSmallC stageInStepBound stageScratchSlot upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  AmbEnvLiftSupp Mode2State PhaseQSpec
  SplitQWithin StageInSmall StagePhaseQBound Step1Spec Step2Spec advSubToWhere ambEnvLiftSupp_l2Adv
  ambEnvLiftSupp_l2Coin ambEnvLiftSupp_l3Adv ambEnvLiftSupp_l3Coin ambEval1
  fits_succ_and_wordsFor_succ_of_wordsFor_lt foldSub_congr_support
  loadBoolForStageCode loadBoolForStageCode_exec loadBoolForStageCode_length
  loadBoolForStageCode_progAllowed loadBoolForStageCode_progSmallC
  loadEmptyAtStageBankCode loadEmptyAtStageBankCode_exec loadEmptyAtStageBankCode_length
  loadEmptyAtStageBankCode_progAllowed loadEmptyAtStageBankCode_progSmallC
  loadGQAtStageBankCode loadGQAtStageBankCode_exec loadGQAtStageBankCode_length
  loadGQAtStageBankCode_progAllowed loadGQAtStageBankCode_progSmallC
  preExitCode preExitCode_exec_false preExitCode_exec_nil
  preExitCode_exec_true preExitCode_length preExitCode_progAllowed preExitCode_progSmallC
  primCallWords relocCallDispPC_bounds
  relocCallUnit_instrSum_le_len_immCapC
  relocCallUnit_length_eq_zero relocCallUnit_stage_length shortAnsAt_of_pair_encode_append
  splitQWithin_of_bind_pure stageGameQueryGlue stageInCodeLen stageInCode_length stagePhaseCost
  stagePrimQueryGlue
  stageUnitLen step1AdvSub step2AdvSub stepFuel_le_tStep
  support_restrictAnsAt_evalRAMPhase_of_halts)

/-! ## §1. Top-Level Bank-`14` Slots (`28..31`), `dropPrefixPackCode`, `canonBoolHaltCode`,
& Answer-Restriction Bridges -/


/-- Top-level control register (`fR 112`, disjoint from `IsSavedBelow d` for all `d ≤ 8` and
from `embStage j` `≥ 128`, and preserved by `PrimHub` since `112 ≠ 1, 2`). -/
@[expose] def regTopQLen {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨112, by decide⟩

/-- Top-level Bank-`14` scratch slots (`28..31`, disjoint from `IsSavedMemBelow w slotWords d`
`< slotBase 27` for all `d ≤ 8`, and `< 15 * bankSz w` by `32 * slotWords ≤ bankSz w`):
* `topSlot28` (`slots 28..29`, `2 * slotWords` capacity): raw `PrimHub` `.inr` answer buffer in
  `closeAdvSub`, and unpacked challenge input `rc` buffer in `closeCoin1` / `closeCoin2`.
* `topSlot30` (`slot 30`, `slotWords` capacity): prefix-stripped `ansBits` buffer (`≥ slotBase 28`,
  satisfying `AdvSub.exec`'s `slotBase (4 + 3 * d) ≤ regAPtr` requirement for all `d ≤ 8`).
* `topBoolSlot` (`slot 31`, `1`-word capacity): canonical `[b]` `.halt` output buffer. -/
@[expose] def topSlot28 (w slotWords : ℕ) : ℕ := slotBase w slotWords 28
@[expose] def topSlot30 (w slotWords : ℕ) : ℕ := slotBase w slotWords 30
@[expose] def topBoolSlot (w slotWords : ℕ) : ℕ := slotBase w slotWords 31

theorem isHubSavedReg_topF {r_A : ℕ} (clsL : Fin 4) (k : ℕ) (hk1 : 112 ≤ k) (hk2 : k < 128) :
    IsHubSavedReg (r_A := r_A) hrChain clsL (fR ⟨k, by unfold rChain; omega⟩) :=
  isHubSavedReg_fR hrChain clsL ⟨k, by unfold rChain; omega⟩ (by dsimp; omega) (by dsimp; omega)

local macro "linker_ne" : tactic =>
  `(tactic| ((try dsimp only [regTopQLen]); chain_ne))

local macro "linker_not_mem" : tactic =>
  `(tactic| ((try dsimp only [regTopQLen]); chain_not_mem))

local macro "linker_upd" : tactic =>
  `(tactic| ((try dsimp only [regTopQLen]); chain_upd))

private theorem isSavedBelow_not_mem_work {r_A depth : ℕ} (_hd : depth ≤ 8)
    {rg : Fin (linkRegs rChain r_A)} {xs : List (Fin (linkRegs rChain r_A))}
    (hB : IsSavedBelow depth rg)
    (h : ∀ x ∈ xs, x.val < 22 ∨
      ∃ i : Fin rChain, x = fR i ∧ (i.val < 3 ∨ (16 + 12 * depth ≤ i.val ∧ i.val < 128))) :
    rg ∉ xs := by
  intro hM
  rcases h rg hM with hSys | ⟨i, rfl, hi⟩
  · exact isSavedBelow_ne_sys hB hSys rfl
  · rcases hi with h1 | ⟨hLo, hHi⟩
    · rcases hB with ⟨k, hk⟩ | ⟨i', hi', hEq⟩
      · exact fR_ne_fA i k hk
      · have := congrArg Fin.val (fR_injective hEq); omega
    · exact isSavedBelow_ne_high_fR hB i hLo hHi rfl

local macro "linker_savedB_not_mem" hd:term "," hB:term : tactic =>
  `(tactic| (
    refine isSavedBelow_not_mem_work $hd $hB ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | (left; simp only [sysReg, regZero, regOne, regW, regBank, regBankSz, regAPtr, regALen,
          regAOut, regOutPtr, regOutLen, regStage, regSrcB, regCur, regPaused, regRetIdx,
          regTmp1, regTmp2, regTmp3, Fin.val_mk]; omega)
      | (right
         dsimp only [regHubCaller, regTopQLen, sFuel1, sFuel2, sMode, sBit]
         refine ⟨_, rfl, ?_⟩; dsimp only [Fin.val_mk]; omega)))

private theorem globalStateInv_of_extractBool {r_A w slotWords : ℕ} (j : Fin 8)
    {c c_ext : RAMCfg (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords) (hGDone : GlobalStateInv w c)
    (hFrExt : ∀ rg : Fin (linkRegs rChain r_A), rg ≠ sBit j → c_ext.data.regs rg = c.data.regs rg)
    (hMemExt : c_ext.data.mem = c.data.mem)
    (hTcZ : c.data.regs regALen = 0 → c_ext.touched = c.touched)
    (hTcSub : c_ext.touched ⊆ insert (c.data.regs regAPtr) c.touched)
    (hIcoD : ∀ x ∈ Finset.Ico (c.data.regs regAPtr)
      (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)), x < (4 + j.val) * bankSz w) :
    GlobalStateInv w c_ext :=
  { hZero := (hFrExt regZero (by linker_ne)).trans hGDone.hZero
    hOne := (hFrExt regOne (by linker_ne)).trans hGDone.hOne
    hW := (hFrExt regW (by linker_ne)).trans hGDone.hW
    hMemFits := fun a => by rw [hMemExt]; exact hGDone.hMemFits a
    hTouched := fun a ha => by
      by_cases hAL0 : c.data.regs regALen = 0
      · rw [hTcZ hAL0] at ha; exact hGDone.hTouched a ha
      · rcases Finset.mem_insert.1 (hTcSub ha) with rfl | ha0
        · have hw0 : 0 < w := by have := G_geom.hw_lo; omega
          have hWFPos : 1 ≤ wordsFor w (c.data.regs regALen) := by
            unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
            exact Nat.div_pos (by omega) hw0
          have hLt := hIcoD (c.data.regs regAPtr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          have : (4 + j.val) * bankSz w ≤ 15 * bankSz w := Nat.mul_le_mul_right _ (by have := j.isLt; omega)
          omega
        · exact hGDone.hTouched a ha0
    hCapsFit := fun cls => by rw [hFrExt (capReg cls) (by linker_ne)]; exact hGDone.hCapsFit cls }

private theorem initBelow_of_saved {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (j : Fin 8)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {rf₁ rf₂ : Fin r_A → ℕ}, initP0 m₁ rf₁ →
      (∀ addr, IsSavedMemBelow w slotWords 0 addr → m₂ addr = m₁ addr) →
      (∀ k, rf₂ k = rf₁ k) → initP0 m₂ rf₂)
    {c_ent c_sub : RAMCfg (linkRegs rChain r_A)}
    (hInitB : InitBelow w initP0 (j.val + 1) c_ent)
    (hRSub : ∀ rg, IsSavedBelow j.val rg → c_sub.data.regs rg = c_ent.data.regs rg)
    (hMSub : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c_sub.data.mem addr = c_ent.data.mem addr) :
    InitBelow w initP0 j.val c_sub :=
  ⟨hInitP0Pres hInitB.1 (fun addr hM0 => hMSub addr (isSavedMemBelow_mono (Nat.zero_le _) hM0))
     (fun k => hRSub (fA k) (Or.inl ⟨k, rfl⟩)),
   fun a ha1 ha2 => (hMSub a (Or.inl ha2)).trans
     (hInitB.2.1 a ha1 (lt_of_lt_of_le ha2 (Nat.mul_le_mul_right _ (by omega)))),
   fun i hi1 hi2 => (hRSub (fR i) (Or.inr ⟨i, Or.inr ⟨hi1, hi2⟩, rfl⟩)).trans
     (hInitB.2.2 i hi1 (by omega))⟩

private theorem progAt_of_eq_zero {r : ℕ} {p q : RAMProgram r} (h : p = q) : ProgAt p 0 q := by
  rw [← h]; exact fun k hk => by simp [hk]

private theorem progAt_of_eq_off {r : ℕ} {p seg : RAMProgram r} {o₁ o₂ : ℕ}
    (h : ProgAt p o₁ seg) (heq : o₁ = o₂) : ProgAt p o₂ seg := heq ▸ h

private theorem progAt_split_off {r : ℕ} {p p₁ p₂ : RAMProgram r} {off : ℕ} (off' : ℕ)
    (h : ProgAt p off (p₁ ++ p₂)) (hOff : off + p₁.length = off') :
    ProgAt p off p₁ ∧ ProgAt p off' p₂ :=
  let ⟨h1, h2⟩ := ProgAt.split_append h; ⟨h1, progAt_of_eq_off h2 hOff⟩

private theorem mkTopHubCtx {r_A w slotWords T_linked abortPC : ℕ} {mode : CapMode}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords) (hNotU : mode ≠ .uncapped)
    (hPDisp : ProgAt p 8 (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8))
    (hPTail : ProgAt p (8 + queryDispatchLen mode)
      (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 (8 + queryDispatchLen mode) retTargets abortPC))
    (hRetsFit : Fits w retTargets.length) :
    HubCtx hrChain w T_linked abortPC 8 mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets abortPC p :=
  have hw := G_geom.hw_lo; have hPow := G_geom.pow_eq
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  { hw := by omega, hNotU := hNotU, hDisp := hPDisp, hTail := hPTail, hBufPos := G_geom.bank_ge_four,
    hBufDisj := by unfold hubBuf1Addr hubBuf2Addr; omega,
    hFitBuf1End := by unfold Fits hubBuf1Addr; omega,
    hFitBuf2End := by unfold Fits hubBuf2Addr; omega,
    hFitDPC := by unfold Fits; have : 64 ≤ 2 ^ w := le_trans (by decide : 64 ≤ 2 ^ 64) hPow64; omega,
    hRetsFit := hRetsFit }

private theorem map_sum_append_le {α : Type} (f : α → ℕ) {l₁ l₂ : List α} {b₁ b₂ : ℕ}
    (h₁ : (l₁.map f).sum ≤ b₁) (h₂ : (l₂.map f).sum ≤ b₂) :
    ((l₁ ++ l₂).map f).sum ≤ b₁ + b₂ := by
  simp only [List.map_append, List.sum_append]; omega

private theorem set_regs_ne {r : ℕ} (d : RAMData r) {a b : Fin r} {v : ℕ} (h : b ≠ a) :
    (d.set a v).regs b = d.regs b := by dsimp only [RAMData.set]; exact Function.update_of_ne h v d.regs

private theorem set_regs_self {r : ℕ} (d : RAMData r) (a : Fin r) (v : ℕ) :
    (d.set a v).regs a = v := by dsimp only [RAMData.set]; exact Function.update_self a v d.regs

private theorem stageBank_add_lt_12 {w : ℕ} (j : Fin 8) {u : ℕ} (hu : u < bankSz w) :
    stageBank w j + u < 12 * bankSz w :=
  lt_of_lt_of_le (Nat.add_lt_add_left hu _) (stageBank_end j)

private theorem isSavedAbove_sReg {r_A : ℕ} {primCls : Fin 4} (j : Fin 8) {k : ℕ}
    (hk1 : 16 + 12 * j.val ≤ k) (hk2 : k < 112) :
    IsSavedAbove (r_A := r_A) primCls j.val (fR ⟨k, by unfold rChain; omega⟩) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨hk1, hk2⟩, rfl⟩)))

private theorem isSavedAbove_embStage {r₀ r_A : ℕ} {primCls : Fin 4} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (idx : Fin r₀) :
    IsSavedAbove (r_A := r_A) primCls j.val (fR (embStage j hr₀ idx)) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inr (by dsimp [embStage]; omega), rfl⟩)))

private theorem isSavedMemAbove_stageBank {w slotWords : ℕ} (j : Fin 8) {u : ℕ} (hu : u < bankSz w) :
    IsSavedMemAbove w slotWords j.val (stageBank w j + u) :=
  Or.inl ⟨Nat.le_add_right _ _, stageBank_add_lt_12 j hu⟩

private theorem getElem_append_tail {α : Type} {l₁ l₂ : List α} {k i : ℕ}
    (hk : l₁.length = k) (hi : i < l₂.length) :
    (l₁ ++ l₂)[k + i]'(by rw [List.length_append, hk]; omega) = l₂[i]'hi := by
  rw [List.getElem_append_right (by omega)]; simp [hk]

private theorem coin_decFuel_loadGQ {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC zeroPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (iFuel : Fin rChain) (hiLo : 16 + 12 * j.val ≤ iFuel.val) (hiHi : iFuel.val < 128)
    (fuel' : ℕ) (hFuelFit : Fits w fuel')
    (qBits : List Bool) (G_geom : BankGeom w slotWords)
    (hPHdr : ProgAt p basePC [ .branch (.eq (fR iFuel) regZero) zeroPC, .bin .sub (fR iFuel) (fR iFuel) regOne ])
    (hPLoad : ProgAt p (basePC + 2) (loadGQAtStageBankCode w j (basePC + 2)))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = basePC)
    (hG : GlobalStateInv w c) (hFuel : c.data.regs (fR iFuel) = fuel' + 1)
    (hOP : c.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOL : c.data.regs regOutLen = qBits.length)
    (hUnp : unpackWords w c.data.mem (upGQSlot w slotWords j.val) qBits.length = qBits)
    (hFitQL : Fits w qBits.length) (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (hTime : c.time + (21 * qBits.length + 12) ≤ maxTime) :
    ∃ c_hl : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_hl ∧
      GlobalStateInv w c_hl ∧
      c_hl.pc = basePC + 30 ∧
      (∀ u < bankSz w, c_hl.data.mem (stageBank w j + u) =
        (writeWords (fun k => c.data.mem (stageBank w j + k)) 0 (qBits.length :: packBits w qBits)) u) ∧
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c_hl.data.mem addr = c.data.mem addr) ∧
      c_hl.queries = c.queries ∧
      c_hl.time ≤ c.time + (21 * qBits.length + 12) ∧
      c_hl.data.regs (fR iFuel) = fuel' ∧
      (∀ rg, IsSavedBelow j.val rg → c_hl.data.regs rg = c.data.regs rg) ∧
      ∀ rg : Fin (linkRegs rChain r_A), rg ≠ fR iFuel →
        rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_hl.data.regs rg = c.data.regs rg := by
  let c₁ := RAMCfg.mk (basePC + 1) c.data (c.time + 1) c.queries c.touched
  let c₂ := RAMCfg.mk (basePC + 2) (c₁.data.set (fR iFuel) fuel') (c₁.time + 1) c₁.queries c₁.touched
  have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_branch_eq_false (spec := spec) c (by rw [hpc]; exact hPHdr 0 (by simp))
      (by rw [hFuel, hG.hZero]; omega) (by omega)
  have hs2 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
    exec_bin c₁ (hPHdr 1 (by simp)) (by dsimp only [c₁]; simp [RAMBinOp.eval, hFuel, hG.hOne])
      hFuelFit (by dsimp [c₁]; omega)
  have hG2 : GlobalStateInv w c₂ := globalStateInv_of_single_fR hG rfl rfl (Finset.Subset.refl _)
  obtain ⟨c_hl, hsL, hGHl, hpcHl, hMemB, hMemO, hqHl, htHl, hFrHl⟩ :=
    loadGQAtStageBankCode_exec (spec := spec) (maxTime := maxTime) j qBits G_geom hPLoad c₂ rfl hG2
      (by change (c.data.set (fR iFuel) fuel').regs regOutPtr = _; rw [set_regs_ne _ (sysReg_ne_fR 14 (by decide) _)]; exact hOP)
      (by change (c.data.set (fR iFuel) fuel').regs regOutLen = _; rw [set_regs_ne _ (sysReg_ne_fR 15 (by decide) _)]; exact hOL)
      hUnp hFitQL hSlotQ (by dsimp [c₂, c₁]; omega)
  have hFuelNotMem : (fR iFuel : Fin (linkRegs rChain r_A)) ∉
      ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) := fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> exact sysReg_ne_fR _ (by decide) _ h.symm
  exact ⟨c_hl, hs1.trans (hs2.trans hsL), hGHl, by omega, hMemB,
    fun addr hM => hMemO addr (isSavedMemBelow_not_stageBank j le_rfl hM), hqHl,
    by dsimp [c₂, c₁] at htHl; omega,
    (hFrHl _ hFuelNotMem).trans (set_regs_self c.data (fR iFuel) fuel'),
    fun rg hB => (hFrHl rg (by linker_savedB_not_mem (by have := j.isLt; omega), hB)).trans
      (set_regs_ne c.data (isSavedBelow_ne_high_fR hB iFuel hiLo hiHi)),
    fun rg hNe hNM => (hFrHl rg hNM).trans (set_regs_ne c.data hNe)⟩

private theorem coinPhase_localPres_5 {r_A w slotWords : ℕ} (j : Fin 8)
    {c_up c₁ c₂ : RAMCfg (linkRegs rChain r_A)} {f1 f2 md : ℕ}
    (h : (∀ rg, IsSavedBelow j.val rg → c₁.data.regs rg = c_up.data.regs rg) ∧
         (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₁.data.mem addr = c_up.data.mem addr) ∧
         c₁.data.regs (sFuel1 j) = f1 ∧ c₁.data.regs (sFuel2 j) = f2 ∧ c₁.data.regs (sMode j) = md)
    (hR : ∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg)
    (hM : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr)
    (hF1 : c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j))
    (hF2 : c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j))
    (hMd : c₂.data.regs (sMode j) = c₁.data.regs (sMode j))
    (_hBt : c₂.data.regs (sBit j) = c₁.data.regs (sBit j)) :
    (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c_up.data.regs rg) ∧
    (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c_up.data.mem addr) ∧
    c₂.data.regs (sFuel1 j) = f1 ∧ c₂.data.regs (sFuel2 j) = f2 ∧ c₂.data.regs (sMode j) = md :=
  ⟨fun rg hB => (hR rg hB).trans (h.1 rg hB), fun addr hMB => (hM addr hMB).trans (h.2.1 addr hMB),
   hF1.trans h.2.2.1, hF2.trans h.2.2.2.1, hMd.trans h.2.2.2.2⟩

private theorem coinPhase_localPres_3 {r_A w slotWords : ℕ} (j : Fin 8)
    {c_up c₁ c₂ : RAMCfg (linkRegs rChain r_A)} {f1 : ℕ}
    (h : (∀ rg, IsSavedBelow j.val rg → c₁.data.regs rg = c_up.data.regs rg) ∧
         (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₁.data.mem addr = c_up.data.mem addr) ∧
         c₁.data.regs (sFuel1 j) = f1)
    (hR : ∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg)
    (hM : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr)
    (hF1 : c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j))
    (_hF2 : c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j))
    (_hMd : c₂.data.regs (sMode j) = c₁.data.regs (sMode j))
    (_hBt : c₂.data.regs (sBit j) = c₁.data.regs (sBit j)) :
    (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c_up.data.regs rg) ∧
    (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c_up.data.mem addr) ∧
    c₂.data.regs (sFuel1 j) = f1 :=
  ⟨fun rg hB => (hR rg hB).trans (h.1 rg hB), fun addr hMB => (hM addr hMB).trans (h.2.1 addr hMB),
   hF1.trans h.2.2⟩

/-- Unbounded-`r_A` self-delimiting register-count bit bound (`linkRegs rChain r_A = 2201 + r_A`),
requiring zero upper bound on `r_A` (`r_A` may exceed `2 ^ 64` or `2 ^ 192` when `w = 192`). -/
theorem natFieldBits_linkRegs_rChain_le (r_A : ℕ) :
    natFieldBits (linkRegs rChain r_A) ≤ 28 + natFieldBits r_A := by
  by_cases hSmall : r_A < 2 ^ 12
  · have hLt : linkRegs rChain r_A < 2 ^ 13 := by
      unfold linkRegs rChain; omega
    have h1 := le_trans (natFieldBits_le_of_lt_pow hLt) (by decide : 2 * 13 + 2 ≤ 28)
    omega
  · rcases r_A with _ | k
    · omega
    · have hLe : linkRegs rChain (k + 1) ≤ 2 * (k + 1) := by
        unfold linkRegs rChain; omega
      have hMono := natFieldBits_mono hLe
      have hTwo : natFieldBits (2 * (k + 1)) = natFieldBits (k + 1) + 2 := by
        have hEq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        have hDiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
        unfold natFieldBits
        rw [hEq, natToBits]
        simp only [List.length_cons, hDiv]
        omega
      omega

section TopLevelGadgets

/-- **`dropPrefixPackCode` (`25` instructions, `≤ 21 * ansBits.length + 5` steps, `0` `.query`s):**
given `qBits ++ ansBits` unpacked at `srcAddr` (`regs regTopQLen = qBits.length`,
`regs regOutLen = (qBits ++ ansBits).length`), copies bits `qBits.length .. regOutLen - 1` into
`dstAddr`, leaving `regAPtr = dstAddr`, `regALen = ansBits.length`, and `packBits w ansBits` written
at `dstAddr`. Mutates only `[regStage, regAPtr, regALen, regCur, regTmp1, regTmp2, regTmp3]`. -/
@[expose] def dropPrefixPackCode {r_A : ℕ} (srcAddr dstAddr basePC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let o := basePC + 5
  [ .const regStage srcAddr,
    .const regAPtr dstAddr,
    .const regALen 0,
    .copy regCur regTopQLen,
    .branch (.eq regCur regOutLen) (basePC + 25),
    .bin .mod regTmp1 regCur regW,
    .bin .shiftLeft regTmp1 regOne regTmp1,
    .bin .div regTmp2 regCur regW,
    .bin .add regTmp2 regStage regTmp2,
    .load regTmp2 regTmp2,
    .bin .and regTmp2 regTmp2 regTmp1,
    .bin .div regTmp1 regTmp2 regTmp1,
    .bin .add regCur regCur regOne,
    .bin .div regTmp3 regALen regW,
    .bin .add regTmp3 regAPtr regTmp3,
    .bin .mod regTmp2 regALen regW,
    .branch (.eq regTmp2 regZero) (o + 13),
    .jump (o + 14),
    .store regTmp3 regZero,
    .bin .shiftLeft regTmp1 regTmp1 regTmp2,
    .load regTmp2 regTmp3,
    .bin .or regTmp2 regTmp2 regTmp1,
    .store regTmp3 regTmp2,
    .bin .add regALen regALen regOne,
    .jump (basePC + 4) ]

@[simp] theorem dropPrefixPackCode_length {r_A : ℕ} (srcAddr dstAddr basePC : ℕ) :
    (dropPrefixPackCode (r_A := r_A) srcAddr dstAddr basePC).length = 25 := rfl

theorem dropPrefixPackCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (srcAddr dstAddr basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 25 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (dropPrefixPackCode srcAddr dstAddr basePC) := by
  have p5  : isProtectedCapReg (regStage (r_R := rChain) (r_A := r_A)) = false := rfl
  have p10 : isProtectedCapReg (regAPtr  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p16 : isProtectedCapReg (regTmp1  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p18 : isProtectedCapReg (regTmp3  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p19 : isProtectedCapReg (regCur   (r_R := rChain) (r_A := r_A)) = false := rfl
  have t25 := hIn (basePC + 25) (by omega) (by omega)
  have t18 := hIn (basePC + 5 + 13) (by omega) (by omega)
  have t19 := hIn (basePC + 5 + 14) (by omega) (by omega)
  have t4  := hIn (basePC + 4) (by omega) (by omega)
  simp [dropPrefixPackCode, ProgAllowed, InstrAllowed,
    p5, p10, p11, p16, p17, p18, p19, t25, t18, t19, t4]

theorem dropPrefixPackCode_progSmallC {r_A srcAddr dstAddr basePC : ℕ}
    (hSrc : srcAddr < immCapC) (hDst : dstAddr < immCapC) (hPC : basePC + 26 < immCapC) :
    ProgSmallC (dropPrefixPackCode (r_A := r_A) srcAddr dstAddr basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have t25 : basePC + 25 < immCapC := by omega
  have t18 : basePC + 5 + 13 < immCapC := by omega
  have t19 : basePC + 5 + 14 < immCapC := by omega
  have t4  : basePC + 4 < immCapC := by omega
  have rsT : RegSmall (regTopQLen (r_A := r_A)) = true := regSmall_fR_chain _
  simp [dropPrefixPackCode, ProgSmallC, InstrSmallC, regSmall_sys, rsT,
    hSrc, hDst, c0, t25, t18, t19, t4]

/-- Full execution specification of `dropPrefixPackCode` (`≤ 21 * ansBits.length + 5` steps). -/
theorem dropPrefixPackCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime srcAddr dstAddr basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hw : 1 ≤ w)
    (hProg : ProgAt p basePC (dropPrefixPackCode srcAddr dstAddr basePC))
    (qBits ansBits : List Bool)
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = basePC)
    (hGInv : GlobalStateInv w c)
    (hTopQ : c.data.regs regTopQLen = qBits.length)
    (hOutL : c.data.regs regOutLen = qBits.length + ansBits.length)
    (hUnp : unpackWords w c.data.mem srcAddr (qBits.length + ansBits.length) = qBits ++ ansBits)
    (hLenFit : Fits w (qBits.length + ansBits.length))
    (hDisj : srcAddr + wordsFor w (qBits.length + ansBits.length) ≤ dstAddr ∨
      dstAddr + wordsFor w ansBits.length ≤ srcAddr)
    (hSrcBound : srcAddr + wordsFor w (qBits.length + ansBits.length) ≤ 15 * bankSz w)
    (hDstBound : dstAddr + wordsFor w ansBits.length ≤ 15 * bankSz w)
    (hPow : 16 * bankSz w = 2 ^ w)
    (hTime : c.time + (21 * ansBits.length + 5) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 25 ∧
      c'.data.regs regAPtr = dstAddr ∧
      c'.data.regs regALen = ansBits.length ∧
      unpackWords w c'.data.mem dstAddr ansBits.length = ansBits ∧
      (∀ addr, addr < dstAddr ∨ dstAddr + wordsFor w ansBits.length ≤ addr →
        c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * ansBits.length + 5) ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regStage, regAPtr, regALen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  have hBankPos := bankSz_pos w
  have hFitSrc : Fits w (srcAddr + wordsFor w (qBits.length + ansBits.length)) := by unfold Fits; omega
  have hFitDst : Fits w (dstAddr + wordsFor w ansBits.length) := by unfold Fits; omega
  let bSetup : RAMProgram (linkRegs rChain r_A) :=
    [ .const regStage srcAddr, .const regAPtr dstAddr, .const regALen 0, .copy regCur regTopQLen ]
  obtain ⟨hPSetup, hPLoop0⟩ := ProgAt.split_append (show ProgAt p basePC (bSetup ++
    bitCopyLoopCode regStage regOutLen regAPtr regALen regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 4)) from hProg)
  have hs4 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bSetup) hPSetup hpc
    ⟨by unfold Fits at hFitSrc ⊢; omega, by unfold Fits at hFitDst ⊢; omega, Nat.two_pow_pos w, trivial⟩ (by dsimp [bSetup]; omega)
  let s4 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 4, straightData bSetup c.data, c.time + 4, c.queries, c.touched⟩
  have hs4' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s4 := by simpa [s4, bSetup, straightTouched] using hs4
  have hMem4 : s4.data.mem = c.data.mem := straightData_mem_of_no_store bSetup c.data rfl
  have hFr4 : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regStage, regAPtr, regALen, regCur] : List _) → s4.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem bSetup c.data rg hrg
  have hS4St : s4.data.regs regStage = srcAddr := by dsimp only [s4, bSetup, straightData]; linker_upd
  have hS4AP : s4.data.regs regAPtr = dstAddr := by dsimp only [s4, bSetup, straightData]; linker_upd
  have hS4AL : s4.data.regs regALen = 0 := by dsimp only [s4, bSetup, straightData]; linker_upd
  have hS4Cur : s4.data.regs regCur = qBits.length := by dsimp only [s4, bSetup, straightData]; linker_upd; exact hTopQ
  have hS4OL : s4.data.regs regOutLen = qBits.length + ansBits.length := (hFr4 _ (by linker_not_mem)).trans hOutL
  have hSR : StreamAppendRegs (r := linkRegs rChain r_A) regStage regOutLen regAPtr regALen regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
    ⟨by simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]; exact ⟨by linker_not_mem, by linker_not_mem, by linker_not_mem, by linker_not_mem⟩,
     fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> linker_not_mem⟩
  obtain ⟨c', hsL, hpcL, hALL, hMemL, hqL, hTcL, htL, hFrL⟩ :=
    bitCopyLoop_exec (spec := spec) (maxTime := maxTime) hw0 hSR (by simpa [bSetup] using hPLoop0)
      c.data.mem s4.data.regs c.touched qBits.length []
      (by rw [hS4OL]; omega) ((hFr4 _ (by linker_not_mem)).trans hGInv.hZero)
      ((hFr4 _ (by linker_not_mem)).trans hGInv.hOne) ((hFr4 _ (by linker_not_mem)).trans hGInv.hW)
      (by rw [hS4St, hS4OL, hS4AP]; simpa using hDisj) (by rw [hS4OL]; exact hLenFit)
      (by rw [hS4St, hS4OL]; exact hFitSrc) (by rw [hS4OL]; unfold Fits at hLenFit ⊢; simp; omega)
      (by rw [hS4AP, hS4OL]; simpa using hFitDst) ansBits.length qBits.length s4 le_rfl (by rw [hS4OL]) rfl hS4Cur
      (by simp [hS4AL]) (by rw [hMem4]; simp [packBits_nil, writeWords_nil])
      (fun _ _ => rfl) (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [s4]; omega)
  rw [hS4OL, List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left] at hALL
  rw [hS4St, hS4OL, hS4AP, hUnp, List.nil_append, List.drop_left] at hMemL
  rw [hS4St, hS4OL, hS4AP, List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left] at hTcL
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regStage, regAPtr, regALen, regCur, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg :=
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact (hFrL rg (by simp [h3, h4, h5, h6, h7])).trans (hFr4 rg (by simp [h1, h2, h3, h4]))
  exact ⟨c', hs4'.trans hsL,
    globalStateInv_of_frame hGInv hFrAll (by linker_not_mem) (by linker_not_mem) (by linker_not_mem) (fun _ => by linker_not_mem)
      (fun a => by rw [hMemL]; exact memFits_writeWords_packBits hGInv.hMemFits a)
      (fun a ha => by have ha' := hTcL ha; simp only [Finset.mem_union, Finset.mem_Ico] at ha'; rcases ha' with (hc | hs) | hd; exact hGInv.hTouched a hc; omega; omega),
    by omega, (hFrL regAPtr (by linker_not_mem)).trans hS4AP, hALL,
    by rw [hMemL]; exact unpackWords_writeWords_packBits hw0 _ _ ansBits,
    fun addr hOut => by rw [hMemL]; exact writeWords_out _ _ _ addr (by rw [packBits_length hw0]; exact hOut),
    hqL, by dsimp [s4] at htL; omega, hFrAll⟩

/-- **`canonBoolHaltCode` (`8` instructions, `≤ 9` steps):** extracts `decodeOrDefault false` of
`(regAPtr, regALen)`, writes `[b]` to `topBoolSlot w slotWords`, and `.halt`s cleanly. -/
@[expose] def canonBoolHaltCode {r_A : ℕ} (w slotWords basePC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  extractBoolBitCode regTmp1 basePC ++
  [ .const regAPtr (topBoolSlot w slotWords),
    .store regAPtr regTmp1,
    .halt regAPtr regOne ]

@[simp] theorem canonBoolHaltCode_length {r_A : ℕ} (w slotWords basePC : ℕ) :
    (canonBoolHaltCode (r_A := r_A) w slotWords basePC).length = 8 := by
  simp [canonBoolHaltCode]

theorem canonBoolHaltCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords basePC : ℕ) (h5 : tgtOK (basePC + 5)) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (canonBoolHaltCode w slotWords basePC) := by
  have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have r16 : (!isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A))) = true := rfl
  exact progAllowed_append (extractBoolBitCode_progAllowed regTmp1 basePC r16 h5)
    (by simp [ProgAllowed, InstrAllowed, p10])

theorem canonBoolHaltCode_progSmallC {r_A w slotWords basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hPC : basePC + 8 < immCapC) :
    ProgSmallC (canonBoolHaltCode (r_A := r_A) w slotWords basePC) := by
  have hB : topBoolSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  exact progSmallC_append
    (extractBoolBitCode_progSmallC regTmp1 basePC (regSmall_sys _) (by omega))
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hB])

private theorem storeBoolAndHalt_exec_at15 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    {rVal : Fin (linkRegs rChain r_A)} (hValNe : rVal ≠ regAPtr)
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC [ .const regAPtr (topBoolSlot w slotWords), .store regAPtr rVal, .halt regAPtr regOne ])
    (b : Bool) (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = basePC)
    (hOne : c.data.regs regOne = 1) (hVal : c.data.regs rVal = if b then 1 else 0)
    (hTcC : ∀ a ∈ c.touched, a < 15 * bankSz w) (hTime : c.time + 4 ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = pure (some ([b], c_end)) ∧
      c_end.time ≤ c.time + 4 ∧ c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
      BitCodec.decode (α := Bool) ([b] : List Bool) = some (b, []) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSlotLo := G_geom.hSlot_lo
  have hBankPos := bankSz_pos w
  have hBoolEnd : topBoolSlot w slotWords + 1 ≤ 15 * bankSz w := by unfold topBoolSlot slotBase; omega
  have hFitBool : Fits w (topBoolSlot w slotWords) := by unfold Fits; omega
  have hWf1 : wordsFor w 1 = 1 := by unfold wordsFor; simp [show w ≠ 0 by omega, Nat.div_self hw0]
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regAPtr (topBoolSlot w slotWords)) (c.time + 1) c.queries c.touched
  let c₂ := RAMCfg.mk (basePC + 2)
    ⟨c₁.data.regs, Function.update c.data.mem (topBoolSlot w slotWords) (if b then 1 else 0)⟩
    (c₁.time + 1) c₁.queries (insert (topBoolSlot w slotWords) c₁.touched)
  have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hProg 0 (by simp)) hFitBool (by omega)
  have hs2 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
    exec_store c₁ (hProg 1 (by simp)) (by simp [c₁, RAMData.set])
      (by simp [c₁, RAMData.set, Function.update_of_ne hValNe, hVal]) (by dsimp [c₁]; omega)
  have hC2AP : c₂.data.regs regAPtr = topBoolSlot w slotWords := by simp [c₂, c₁, RAMData.set]
  have hC2O : c₂.data.regs regOne = 1 := by dsimp only [c₂, c₁]; linker_upd; exact hOne
  let out := unpackWords w c₂.data.mem (topBoolSlot w slotWords) 1
  let c_end := RAMCfg.mk (basePC + 2) c₂.data (c₂.time + 1 + 1) c₂.queries
    (c₂.touched ∪ Finset.Ico (topBoolSlot w slotWords) (topBoolSlot w slotWords + 1))
  have hs3 : ramExec (spec := spec) w p maxTime c₂ = pure (some (out, c_end)) :=
    ramExec_det_halt (hProg 2 (by simp))
      (by simp [ramInstrPreCost, hC2O, hWf1]; dsimp [c₂, c₁]; omega)
      (by
        have hFitEnd1 : Fits w (topBoolSlot w slotWords + 1) := by unfold Fits; omega
        dsimp only [ramStep]
        rw [show p[c₂.pc]? = some (.halt regAPtr regOne) from hProg 2 (by simp)]
        dsimp only; rw [hC2AP, hC2O, hWf1]; simp only [hFitEnd1, ↓reduceIte]; rfl)
      (by dsimp [c_end, c₂, c₁]; omega)
  have hOutEq : out = [b] := by
    have hWriteEq : c₂.data.mem = writeWords c.data.mem (topBoolSlot w slotWords) (packBits w [b]) := by
      rw [packBits_singleton_bool hw0 b]; funext x
      by_cases hx : x = topBoolSlot w slotWords
      · subst hx; simp [c₂, writeWords]
      · dsimp [c₂]; rw [Function.update_of_ne hx, writeWords_out _ _ _ x (by simp; omega)]
    dsimp [out]; rw [hWriteEq]; exact unpackWords_writeWords_packBits hw0 _ _ [b]
  refine ⟨c_end, hs1.trans (hs2.trans (by rwa [hOutEq] at hs3)), by dsimp [c_end, c₂, c₁]; omega, rfl,
    fun a ha => by
      dsimp [c_end, c₂, c₁] at ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha
      rcases ha with (rfl | ha0) | ⟨_, haHi⟩
      · omega
      · exact hTcC a ha0
      · omega,
    by cases b <;> rfl⟩

theorem canonBoolHaltCode_exec_at15 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p basePC (canonBoolHaltCode w slotWords basePC))
    (b : Bool) (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hGInv : GlobalStateInv w c)
    (_hFitAP : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hIcoAP : ∀ x ∈ Finset.Ico (c.data.regs regAPtr)
      (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)), x < 15 * bankSz w)
    (hDec : decodeOrDefault false
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = b)
    (hTime : c.time + 9 ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = pure (some ([b], c_end)) ∧
      c_end.time ≤ c.time + 9 ∧
      c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
      BitCodec.decode (α := Bool) ([b] : List Bool) = some (b, []) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  obtain ⟨hEx, hTl0⟩ := ProgAt.split_append hProg
  obtain ⟨c₁, hs1, hpc1, hBit1, hFr1, _, hq1, hAL0Tc, hTc1, ht1⟩ :=
    extractBoolBitCode_exec (spec := spec) (w := w) (maxTime := maxTime) (by omega)
      (by linker_ne) (by linker_ne) (by linker_ne) (by linker_ne)
      hEx c hpc hGInv.hZero hGInv.hOne (by omega)
  rw [hDec] at hBit1
  obtain ⟨c_end, hsEnd, htEnd, hqEnd, hTcEnd, hDecEnd⟩ :=
    storeBoolAndHalt_exec_at15 (spec := spec) (maxTime := maxTime) (by linker_ne) G_geom
      (by simpa [extractBoolBitCode_length] using hTl0) b c₁ hpc1
      ((hFr1 regOne (by linker_ne)).trans hGInv.hOne) hBit1
      (fun a ha1 => by
        by_cases hAL0 : c.data.regs regALen = 0
        · rw [hAL0Tc hAL0] at ha1; exact hGInv.hTouched a ha1
        · rcases Finset.mem_insert.1 (hTc1 ha1) with rfl | hac
          · have hWFPos : 1 ≤ wordsFor w (c.data.regs regALen) := by
              unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
            exact hIcoAP (c.data.regs regAPtr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          · exact hGInv.hTouched a hac)
      (by omega)
  exact ⟨c_end, hs1.trans hsEnd, by omega, hqEnd.trans hq1, hTcEnd, hDecEnd⟩

/-- **`abortHaltCode` (`3` instructions):** clean `[false]` `.halt` sink at the end of `p` for
`queryDispatchCode` cap exhaustion / fault targets. -/
@[expose] def abortHaltCode {r_A : ℕ} (w slotWords : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .const regAPtr (topBoolSlot w slotWords),
    .store regAPtr regZero,
    .halt regAPtr regOne ]

@[simp] theorem abortHaltCode_length {r_A : ℕ} (w slotWords : ℕ) :
    (abortHaltCode (r_A := r_A) w slotWords).length = 3 := rfl

theorem abortHaltCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords : ℕ) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (abortHaltCode w slotWords) := by
  have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [abortHaltCode, ProgAllowed, InstrAllowed, p10]

theorem abortHaltCode_progSmallC {r_A w slotWords : ℕ} (G_geom : BankGeom w slotWords) :
    ProgSmallC (abortHaltCode (r_A := r_A) w slotWords) := by
  have hB : topBoolSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  simp [abortHaltCode, ProgSmallC, InstrSmallC, regSmall_sys, hB]

theorem abortHaltCode_exec_at15 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime abortPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p abortPC (abortHaltCode w slotWords))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = abortPC)
    (hGInv : GlobalStateInv w c)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = pure (some ([false], c_end)) ∧
      c_end.time ≤ c.time + 4 ∧
      c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
      BitCodec.decode (α := Bool) ([false] : List Bool) = some (false, []) :=
  storeBoolAndHalt_exec_at15 (spec := spec) (maxTime := maxTime) (by linker_ne) G_geom hProg false c hpc
    hGInv.hOne hGInv.hZero hGInv.hTouched hTime

/-! ### Answer-Restriction & Query-Bound Commutation Bridges (`simPrimAdv`, `simPrimCoin`) -/

private def simPrimAdvResImpl {ι₀ ιW : Type} {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW))
      (OracleComp (unifSpec + specAnsAt W_leaf ansW))
  | .inl u =>
      (OracleSpec.query (spec := unifSpec + specAnsAt W_leaf ansW) (.inl u) :
        OracleComp (unifSpec + specAnsAt W_leaf ansW) (unifSpec.Range u))
  | .inr (.inl pq) =>
      (fun x : { a : S₀.Range pq // a ∈ support (s0Impl pq) } =>
        (⟨x.1, (shortAnsAt_sum_inl_iff bS₀ ansW pq x.1).2 (hShort pq x.1 x.2)⟩ :
          { a : (S₀ + W_leaf).Range (.inl pq) //
            ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inl pq) a })) <$>
        liftM (MonadAttach.attach (s0Impl pq))
  | .inr (.inr wq) =>
      (fun a : { x : W_leaf.Range wq // ShortAnsAt W_leaf ansW wq x } =>
        (⟨a.1, (shortAnsAt_sum_inr_iff bS₀ ansW wq a.1).2 a.2⟩ :
          { x : (S₀ + W_leaf).Range (.inr wq) //
            ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inr wq) x })) <$>
        (OracleSpec.query (spec := unifSpec + specAnsAt W_leaf ansW) (.inr wq) :
          OracleComp (unifSpec + specAnsAt W_leaf ansW) ((specAnsAt W_leaf ansW).Range wq))

/-- When `s0Impl` always emits `ShortAnsAt S₀ bS₀` answers, `eqOnAnsAt (ansBudgetSum bS₀ ansW)`
commutes through `simulateQ (simPrimAdv s0Impl W_leaf)` to `eqOnAnsAt ansW`. -/
theorem eqOnAnsAt_simPrimAdv_of_short {ι₀ ιW : Type} {S₀ : OracleSpec ι₀}
    {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + (S₀ + W_leaf)) α}
    (hEq : eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ ansW) oa₁ oa₂) :
    eqOnAnsAt (spec := W_leaf) ansW
      (simulateQ (simPrimAdv s0Impl W_leaf) oa₁)
      (simulateQ (simPrimAdv s0Impl W_leaf) oa₂) := by
  have hSub : ∀ {β : Type} (u : ProbComp β),
      simulateQ (restrictAnsAt (spec := W_leaf) ansW) (liftM u : OracleComp (unifSpec + W_leaf) β) = (liftM u : OracleComp (unifSpec + specAnsAt W_leaf ansW) β) := by
    intro β u; rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind n _ ihu =>
        simp only [liftComp_bind, liftComp_query, simulateQ_bind]
        exact bind_congr fun r => ihu r
  have hFactor : ∀ X : OracleComp (unifSpec + (S₀ + W_leaf)) α,
      simulateQ (restrictAnsAt (spec := W_leaf) ansW) (simulateQ (simPrimAdv s0Impl W_leaf) X) =
        simulateQ (simPrimAdvResImpl s0Impl hShort) (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ ansW)) X) := by
    intro X; induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        rcases q with u | (pq | wq)
        · simp [simPrimAdv, restrictAnsAt, simPrimAdvResImpl]; exact bind_congr fun r => ih r
        · conv_lhs => simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]; rw [← WeaklyLawfulMonadAttach.map_attach (x := s0Impl pq), liftM_map, simulateQ_map]; simp only [map_eq_bind_pure_comp, bind_assoc, hSub, Function.comp_def, pure_bind]
          conv_rhs => simp [restrictAnsAt, simPrimAdvResImpl]
          exact bind_congr fun x => ih x.1
        · conv_lhs => simp [simPrimAdv, restrictAnsAt]
          conv_rhs => simp [restrictAnsAt, simPrimAdvResImpl]
          exact bind_congr fun a => ih a.1
  unfold eqOnAnsAt at hEq ⊢; rw [hFactor oa₁, hFactor oa₂, hEq]

private def simPrimCoinResImpl {ι₀ : Type} {S₀ : OracleSpec ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl (unifSpec + specAnsAt S₀ bS₀) ProbComp
  | .inl u => (OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u))
  | .inr pq =>
      (fun x =>
        (⟨x.1, hShort pq x.1 x.2⟩ : { a : S₀.Range pq // ShortAnsAt S₀ bS₀ pq a })) <$>
        MonadAttach.attach (s0Impl pq)

/-- When `s0Impl` always emits `ShortAnsAt S₀ bS₀` answers, `eqOnAnsAt bS₀` implies **exact `=`**
under `simulateQ (simPrimCoin s0Impl)`. -/
theorem eq_simPrimCoin_of_eqOnAnsAt {ι₀ : Type} {S₀ : OracleSpec ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + S₀) α}
    (hEq : eqOnAnsAt (spec := S₀) bS₀ oa₁ oa₂) :
    simulateQ (simPrimCoin s0Impl) oa₁ = simulateQ (simPrimCoin s0Impl) oa₂ := by
  have hFactor : ∀ X : OracleComp (unifSpec + S₀) α,
      simulateQ (simPrimCoin s0Impl) X = simulateQ (simPrimCoinResImpl s0Impl hShort) (simulateQ (restrictAnsAt (spec := S₀) bS₀) X) := by
    intro X; induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | pq
        · simp [simPrimCoin, restrictAnsAt, simPrimCoinResImpl]; exact bind_congr fun r => ih r
        · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt, simPrimCoin]
          rw [simulateQ_bind]; simp [simPrimCoinResImpl]
          rw [show (MonadAttach.attach (s0Impl pq) >>= fun a => simulateQ (simPrimCoinResImpl s0Impl hShort) (simulateQ (restrictAnsAt bS₀) (mx a.1))) =
            (MonadAttach.attach (s0Impl pq) >>= fun a => simulateQ (simPrimCoin s0Impl) (mx a.1)) from bind_congr fun a => (ih a.1).symm]
          exact (WeaklyLawfulMonadAttach.attach_bind_val (x := s0Impl pq) (f := fun u => simulateQ (simPrimCoin s0Impl) (mx u))).symm
  unfold eqOnAnsAt at hEq; rw [hFactor oa₁, hFactor oa₂, hEq]

/-- `IsQueryBoundP` on `.inr (.inr _)` transfers across `simulateQ (simPrimAdv s0Impl W_leaf)`. -/
theorem isQueryBoundP_simPrimAdv_inr {ι₀ ιW : Type} {S₀ : OracleSpec ι₀}
    {W_leaf : OracleSpec ιW}
    (s0Impl : QueryImpl S₀ ProbComp) {α : Type}
    {oa : OracleComp (unifSpec + (S₀ + W_leaf)) α} {Q : ℕ}
    (h : IsQueryBoundP oa (fun q => q matches .inr (.inr _)) Q) :
    IsQueryBoundP (simulateQ (simPrimAdv s0Impl W_leaf) oa)
      (fun q : (unifSpec + W_leaf).Domain => q.isRight = true) Q := by
  have hInl0 : ∀ {β : Type} (u : ProbComp β) (k : β → OracleComp (unifSpec + W_leaf) α) (c : ℕ),
      (∀ x, IsQueryBoundP (k x) (fun q : (unifSpec + W_leaf).Domain => q.isRight = true) c) →
      IsQueryBoundP ((liftM u : OracleComp (unifSpec + W_leaf) β) >>= k) (fun q : (unifSpec + W_leaf).Domain => q.isRight = true) c := by
    intro β u k c hk; rw [← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure x => simpa using hk x
    | query_bind n _ ihu =>
        simp only [liftComp_bind, liftComp_query, bind_assoc]
        change IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + W_leaf) (.inl n)) : OracleComp (unifSpec + W_leaf) _) >>= _) _ c
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun r => ihu r⟩
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure _ => simp
  | query_bind q _ ih =>
      obtain ⟨hPos, hNext⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rcases q with u | (pq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun r => ih r (by simpa using hNext r)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        exact hInl0 (s0Impl pq) _ Q fun a => ih a (by simpa using hNext a)
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (hPos.resolve_left (fun h => absurd rfl h)), fun a => by simpa using ih a (by simpa using hNext a)⟩

theorem isQueryBoundP_map_iff {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) (oa : OracleComp spec α) (P : spec.Domain → Prop) [DecidablePred P] (Q : ℕ) :
    IsQueryBoundP (f <$> oa) P Q ↔ IsQueryBoundP oa P Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure _ => simp
  | query_bind q _ ih =>
      rw [map_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      exact and_congr_right fun _ => forall_congr' fun r => ih r _

theorem isQueryBoundP_or_add {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {oa : OracleComp spec α} {P P₀ P₁ : spec.Domain → Prop} [DecidablePred P] [DecidablePred P₀] [DecidablePred P₁]
    {Q₀ Q₁ : ℕ} (hOr : ∀ q, P q → P₀ q ∨ P₁ q) (h₀ : IsQueryBoundP oa P₀ Q₀) (h₁ : IsQueryBoundP oa P₁ Q₁) :
    IsQueryBoundP oa P (Q₀ + Q₁) := by
  induction oa using OracleComp.inductionOn generalizing Q₀ Q₁ with
  | pure _ => simp
  | query_bind q _ ih =>
      obtain ⟨hp0, hn0⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h₀
      obtain ⟨hp1, hn1⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h₁
      rw [isQueryBoundP_query_bind_iff]
      by_cases hPq : P q
      · rcases hOr q hPq with hP0 | hP1
        · have := hp0.resolve_left (not_not.2 hP0)
          refine ⟨Or.inr (by omega), fun r => ?_⟩
          simp only [hPq, ↓reduceIte]
          exact isQueryBoundP_mono_nat (ih r (hn0 r) (hn1 r)) (by simp only [hP0, ↓reduceIte]; split_ifs <;> omega)
        · have := hp1.resolve_left (not_not.2 hP1)
          refine ⟨Or.inr (by omega), fun r => ?_⟩
          simp only [hPq, ↓reduceIte]
          exact isQueryBoundP_mono_nat (ih r (hn0 r) (hn1 r)) (by simp only [hP1, ↓reduceIte]; split_ifs <;> omega)
      · refine ⟨Or.inl hPq, fun r => ?_⟩
        simp only [hPq, ↓reduceIte]
        exact isQueryBoundP_mono_nat (ih r (hn0 r) (hn1 r)) (by split_ifs <;> omega)

theorem isQueryBoundP_restrictAnsAt {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} {oa : OracleComp (unifSpec + spec) α}
    (P : spec.Domain → Bool) {Q : ℕ} (h : IsQueryBoundP oa (fun q => liftPred P q = true) Q) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec) ansBudget) oa) (fun q => liftPred P q = true) Q := by
  let S' := unifSpec + specAnsAt spec ansBudget
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure _ => simp
  | query_bind q _ ih =>
      obtain ⟨hp, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rcases q with u | wq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        change IsQueryBoundP ((OracleSpec.query (spec := S') (.inl u) : OracleComp S' _) >>= _) _ Q
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp [liftPred]), fun r => ih r (by simpa [liftPred] using hn r)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        change IsQueryBoundP ((OracleSpec.query (spec := S') (.inr wq) : OracleComp S' _) >>= _) _ Q
        rw [isQueryBoundP_query_bind_iff]; exact ⟨hp, fun a => ih a.1 (hn a.1)⟩

theorem isQueryBoundP_false_cls1 {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp (unifSpec + spec) α) :
    IsQueryBoundP oa (fun q => liftPred (clsPredOne 1) q = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by rcases q with u | wq <;> simp [liftPred, clsPredOne]), fun r => by simpa using ih r⟩

theorem bind_congr_of_mem_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (oa : OracleComp spec α) {f g : α → OracleComp spec β} (h : ∀ a ∈ support oa, f a = g a) :
    (oa >>= f) = (oa >>= g) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [pure_bind]; exact h a (by simp)
  | query_bind q _ ih =>
      simp only [bind_assoc]; exact bind_congr fun r => ih r fun a ha => h a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)

private theorem ramRunWithin_queries_le_of_qb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (Q : ℕ),
      IsQueryBoundP (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) (fun q : (unifSpec + spec).Domain => q.isRight = true) Q →
      ∀ (out : List Bool) (c_end : RAMCfg r),
        some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
        c_end.queries ≤ c.queries + Q
  | 0, _, _, _, _, _, hMem => by simp [ramRunWithin] at hMem
  | fuel + 1, c, Q, hQB, out, c_end, hMem => by
      have hPureStep : ∀ (s : RAMStep r), ramStep (spec := spec) w RAMMacros.none p c = pure s →
          (∀ c', s = .next c' → c'.queries = c.queries) → (∀ o' c', s = .halt o' c' → c'.queries = c.queries) →
          c_end.queries ≤ c.queries + Q := by
        intro s hs hN hH; dsimp only [ramRunWithin, ramStepWithin] at hQB hMem
        rcases hp : p[c.pc]? with _ | instr
        · simp [hp] at hMem
        · simp only [hp] at hQB hMem; split_ifs at hQB hMem with hPre
          · rw [hs, pure_bind] at hQB hMem
            cases s with
            | fault => simp at hMem
            | halt o' c' =>
                have hq := hH o' c' rfl; dsimp only at hMem; split_ifs at hMem with hPost
                · simp only [pure_bind, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hMem; rcases hMem with ⟨_, rfl⟩; omega
                · simp at hMem
            | next c' =>
                have hq := hN c' rfl; dsimp only at hQB hMem; split_ifs at hQB hMem with hPost
                · simp only [pure_bind] at hQB hMem; have := ramRunWithin_queries_le_of_qb fuel c' Q hQB out c_end hMem; omega
                · simp at hMem
          · simp at hMem
      rcases hp0 : p[c.pc]? with _ | instr
      · exact hPureStep .fault (by simp [ramStep, hp0]) (by intro _ h; cases h) (by intro _ _ h; cases h)
      · cases instr with
        | const _ _ | bin _ _ _ _ =>
            exact hPureStep _ (by dsimp only [ramStep]; rw [hp0])
              (fun _ h => by split_ifs at h; injection h with h'; rw [← h']) (fun _ _ h => by split_ifs at h)
        | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
            exact hPureStep _ (by dsimp only [ramStep]; rw [hp0])
              (fun _ h => by injection h with h'; rw [← h']) (fun _ _ h => by cases h)
        | «macro» _ _ _ _ _ =>
            exact hPureStep .fault (by dsimp only [ramStep]; rw [hp0]; dsimp only [RAMMacros.none]; split_ifs <;> simp)
              (fun _ h => by cases h) (fun _ _ h => by cases h)
        | halt ptr len =>
            by_cases hF : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
            · exact hPureStep _ (by dsimp only [ramStep]; rw [hp0]; simp [hF]; rfl) (fun _ h => by cases h) (fun _ _ h => by injection h with _ h'; rw [← h'])
            · exact hPureStep .fault (by dsimp only [ramStep]; rw [hp0]; simp [hF]) (fun _ h => by cases h) (fun _ _ h => by cases h)
        | rand d s =>
            dsimp only [ramRunWithin, ramStepWithin] at hQB hMem; rw [hp0] at hQB hMem; dsimp only at hQB hMem
            split_ifs at hQB hMem with hPre
            · dsimp only [ramStep] at hQB hMem; rw [hp0] at hQB hMem; simp only [bind_assoc] at hQB hMem
              obtain ⟨_, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
              rw [mem_support_bind_iff] at hMem; obtain ⟨v, _, hMemV⟩ := hMem
              have hQBV := hn v; simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hQBV
              split_ifs at hQBV hMemV with hFitV
              · simp only [pure_bind] at hQBV hMemV; split_ifs at hQBV hMemV with hPost
                · simp only [pure_bind] at hQBV hMemV; exact ramRunWithin_queries_le_of_qb fuel _ Q hQBV out c_end hMemV
                · simp at hMemV
              · simp at hMemV
            · simp at hMem
        | query ptr len outR outLen =>
            dsimp only [ramRunWithin, ramStepWithin] at hQB hMem; rw [hp0] at hQB hMem; dsimp only at hQB hMem
            split_ifs at hQB hMem with hPre
            · dsimp only [ramStep] at hQB hMem; rw [hp0] at hQB hMem; dsimp only at hQB hMem
              split_ifs at hQB hMem with hFitIn
              · rcases hDec : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rem⟩
                · simp [hDec] at hMem
                · simp only [hDec, bind_assoc] at hQB hMem
                  obtain ⟨hPos, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
                  have hQPos : 0 < Q := hPos.resolve_left (fun h => absurd rfl h)
                  rw [mem_support_bind_iff] at hMem; obtain ⟨ans, _, hMemA⟩ := hMem
                  have hQBA := hn ans; simp only [Sum.isRight_inr, ↓reduceIte] at hQBA
                  split_ifs at hQBA hMemA with hFitOut
                  · simp only [pure_bind] at hQBA hMemA; split_ifs at hQBA hMemA with hPost
                    · simp only [pure_bind] at hQBA hMemA; have hIH := ramRunWithin_queries_le_of_qb fuel _ (Q - 1) hQBA out c_end hMemA; dsimp only at hIH; omega
                    · simp at hMemA
                  · simp at hMemA
              · simp at hMem
            · simp at hMem

private theorem ramRunHaltsAt_mono_memOK {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hImpl : ∀ s, memOK₁ s → memOK₂ s) :
    ∀ fuel c, _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK₁ post fuel c →
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK₂ post fuel c
  | 0, _, h => h
  | fuel + 1, c, ⟨ht, hq, hc, hm, hpre, hstep⟩ =>
      ⟨ht, hq, hc, hImpl _ hm,
       by unfold _root_.MainSecurity.ramQueryPreOK at hpre ⊢
          rcases hpc : p[c.pc]? with _ | instr
          · trivial
          · rw [hpc] at hpre; cases instr <;> try trivial
            exact ⟨hpre.1, hpre.2.1, hImpl _ hpre.2.2⟩,
       fun st hst => by
         have hs := hstep st hst
         cases st with
         | fault => exact hs
         | next c' => exact ramRunHaltsAt_mono_memOK hImpl fuel c' hs
         | halt _ _ => exact ⟨hs.1, hs.2.1, hs.2.2.1, hImpl _ hs.2.2.2.1, hs.2.2.2.2⟩⟩

private theorem ramPhaseHaltsStepAt_mono_memOK {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hImpl : ∀ s, memOK₁ s → memOK₂ s) (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK₁ post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK₂ post snap bs :=
  let ⟨c₀, hL, hR⟩ := h; ⟨c₀, hL, ramRunHaltsAt_mono_memOK hImpl T c₀ hR⟩

theorem halts_and_eqOnAnsAt_of_coup_at15 {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q addrMax : ℕ} {ansBudget : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (p : RAMProgram r) (dOut : Out) (f : In → OracleComp (unifSpec + spec) Out)
    (x : In) {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀)
    (hCoup : CoupPure
      (fun o_L y => ∃ (out : List Bool) (c_end : RAMCfg r) (y' : Out) (rem : List Bool),
          o_L = some (out, c_end) ∧ c_end.time ≤ T ∧ c_end.queries ≤ Q ∧
          (∀ a ∈ c_end.touched, a < addrMax) ∧ BitCodec.decode (α := Out) out = some (y', rem) ∧ y' = y)
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀))
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (f x))) :
    RAMPhaseHaltsStepAt spec w p T Q addrMax ansBudget (fun s => ∀ a ∈ s, a < addrMax)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
    eqOnAnsAt (spec := spec) ansBudget (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x) (f x) := by
  refine ⟨⟨c₀, hLoad, ?_⟩, (halts_and_eqOnAnsAt_of_coup spec hNE p dOut f x hLoad hCoup).2⟩
  rw [← np_ramRunHaltsAt_iff]
  refine Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt
    spec hNE (fun hSub h2 a ha => h2 a (hSub ha)) fun o ho => ?_
  have ho' : o ∈ support (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀)) := by
    dsimp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt] at ho
    rwa [ramRunWithin_eq_ramExec w p T T c₀ (by omega)] at ho
  obtain ⟨J, h1, _, hR⟩ := hCoup; rw [← h1, support_map] at ho'; obtain ⟨pq, hpq, rfl⟩ := ho'
  obtain ⟨out, c_end, y', rem, hO1, ht, hq, hAd, hDec, -⟩ := hR pq hpq
  exact ⟨out, c_end, hO1, ht, hq, le_trans (Finset.card_le_card fun a ha => Finset.mem_range.2 (hAd a ha)) (by simp), ⟨y', rem, hDec⟩, hAd⟩

theorem halts_and_eqOnAnsAt_of_coup_noQ_at15 {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q addrMax : ℕ} {ansBudget : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (p : RAMProgram r) (dOut : Out) (f : In → OracleComp (unifSpec + spec) Out)
    (x : In) {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀)
    (hQBEval : IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x)
      (fun q : (unifSpec + spec).Domain => q.isRight = true) Q)
    (hCoup : CoupPure
      (fun o_L y => ∃ (out : List Bool) (c_end : RAMCfg r) (y' : Out) (rem : List Bool),
          o_L = some (out, c_end) ∧ c_end.time ≤ T ∧ (∀ a ∈ c_end.touched, a < addrMax) ∧
          BitCodec.decode (α := Out) out = some (y', rem) ∧ y' = y)
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀))
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (f x))) :
    RAMPhaseHaltsStepAt spec w p T Q addrMax ansBudget (fun s => ∀ a ∈ s, a < addrMax)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
    eqOnAnsAt (spec := spec) ansBudget (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x) (f x) := by
  have hc0 : c₀.time = 0 ∧ c₀.queries = 0 := by unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; exact ⟨rfl, rfl⟩
  have hEqRun : ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ = ramExec (spec := spec) w p T c₀ :=
    ramRunWithin_eq_ramExec w p T T c₀ (by omega)
  have hEvalEq : evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x =
      (fun o : Option (List Bool × RAMCfg r) => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
      ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ := by
    unfold evalOracleRAM; rw [ramRunPhase_eq_ramExec, hLoad, hEqRun]; dsimp only; rw [map_eq_bind_pure_comp]
    refine bind_congr fun o => by cases o with | none => simp | some oc => dsimp only [Function.comp, decodeOrDefault]; cases BitCodec.decode (α := Out) oc.1 <;> simp
  have hQBRun := (isQueryBoundP_map_iff _ _ (fun q : (unifSpec + spec).Domain => q.isRight = true) Q).1 (hEvalEq ▸ hQBEval)
  obtain ⟨J, h1, h2, hR⟩ := hCoup
  refine halts_and_eqOnAnsAt_of_coup_at15 spec hNE p dOut f x hLoad ⟨J, h1, h2, fun pq hpq => ?_⟩
  obtain ⟨out, c_end, y', rem, hO, ht, hAd, hDec, hY⟩ := hR pq hpq
  have hInSupp := supportAnsAt_subset_support ansBudget (ramRunWithin w RAMMacros.none p T T c₀)
    (show some (out, c_end) ∈ support (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀)) by
      rw [hEqRun, ← h1, ← hO, support_map]; exact Set.mem_image_of_mem Prod.fst hpq)
  have hQEnd : c_end.queries ≤ Q := by have := ramRunWithin_queries_le_of_qb T c₀ Q hQBRun out c_end hInSupp; omega
  exact ⟨out, c_end, y', rem, hO, ht, hQEnd, hAd, hDec, hY⟩



theorem halts_and_eqOnAnsAt_of_coup_noQ {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q addrMax : ℕ} {ansBudget : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (p : RAMProgram r) (dOut : Out) (f : In → OracleComp (unifSpec + spec) Out)
    (x : In) {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀)
    (hQBEval : IsQueryBoundP
      (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x)
      (fun q : (unifSpec + spec).Domain => q.isRight = true) Q)
    (hCoup : CoupPure
      (fun o_L y =>
        ∃ (out : List Bool) (c_end : RAMCfg r) (y' : Out) (rem : List Bool),
          o_L = some (out, c_end) ∧
          c_end.time ≤ T ∧
          (∀ a ∈ c_end.touched, a < addrMax) ∧
          BitCodec.decode (α := Out) out = some (y', rem) ∧
          y' = y)
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀))
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (f x))) :
    RAMPhaseHaltsStepAt spec w p T Q addrMax ansBudget (fun _ => True)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
    eqOnAnsAt (spec := spec) ansBudget
      (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x) (f x) :=
  let ⟨hH, hEq⟩ := halts_and_eqOnAnsAt_of_coup_noQ_at15 spec hNE p dOut f x hLoad hQBEval hCoup
  ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) hH, hEq⟩

end TopLevelGadgets

/-! ## §2. Parametric `TopPrologue` & `SubSkel` Interface + Concrete L2 Prologues -/

section ProloguesAndSkeleton

/-- Context-extended `initP0` storing `ctxBits o` (`768`-bit `(idA, (idB, s))`) at `ctxSlotAddr`:
preserved automatically by `IsSavedMemBelow w slotWords 0` whenever `baseInitP0` only reads
addresses `< 4 * bankSz w` and `wordsFor w (ctxBits o).length ≤ slotWords`! -/
@[expose] def ctxExtendedInitP0 {Ctx : Type} {r_A : ℕ} (w slotWords : ℕ)
    (ctxBits : Ctx → List Bool)
    (baseInitP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (o : Ctx) (mem : ℕ → ℕ) (regsA : Fin r_A → ℕ) : Prop :=
  baseInitP0 o mem regsA ∧
  unpackWords w mem (ctxSlotAddr w slotWords) (ctxBits o).length = ctxBits o

theorem ctxExtendedInitP0_pres {Ctx : Type} {r_A : ℕ} {w slotWords : ℕ}
    {ctxBits : Ctx → List Bool}
    {baseInitP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {o : Ctx}
    (hBasePres : ∀ (m₁ m₂ : ℕ → ℕ) (regsA : Fin r_A → ℕ),
      (∀ addr, addr < 4 * bankSz w → m₂ addr = m₁ addr) →
      baseInitP0 o m₁ regsA → baseInitP0 o m₂ regsA)
    (hCtxSlot : wordsFor w (ctxBits o).length ≤ slotWords) :
    ∀ (m₁ m₂ : ℕ → ℕ) (regsA : Fin r_A → ℕ),
      (∀ addr, IsSavedMemBelow w slotWords 0 addr → m₂ addr = m₁ addr) →
      ctxExtendedInitP0 w slotWords ctxBits baseInitP0 o m₁ regsA →
      ctxExtendedInitP0 w slotWords ctxBits baseInitP0 o m₂ regsA := by
  intro m₁ m₂ regsA hSaved ⟨hBase, hCtx⟩
  refine ⟨hBasePres m₁ m₂ regsA (fun addr ha => hSaved addr (Or.inl ha)) hBase, ?_⟩
  have hUnpEq : unpackWords w m₂ (ctxSlotAddr w slotWords) (ctxBits o).length =
      unpackWords w m₁ (ctxSlotAddr w slotWords) (ctxBits o).length := by
    refine unpackWords_congr w (ctxSlotAddr w slotWords) (ctxBits o).length fun j hj => ?_
    refine hSaved _ (Or.inr ?_)
    unfold ctxSlotAddr slotBase
    exact ⟨by omega, by omega⟩
  exact hUnpEq.trans hCtx

/-- Context-independent code skeleton of an `AdvSub` coroutine block (`step1AdvSub` and
`step2AdvSub` have identical `(mkCode, mkRetTargets, codeLen, entryOff, qRetOff, numCallers)`
across all `o : Ctx`). -/
structure SubSkel (r_A : ℕ) where
  numCallers : ℕ
  mkRetTargets : ℕ → List ℕ
  hRetLen : ∀ basePC, (mkRetTargets basePC).length = numCallers
  codeLen : ℕ
  entryOff : ℕ
  qRetOff : ℕ
  hEntryOff : entryOff ≤ codeLen
  hQRetOff : qRetOff ≤ codeLen
  mkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A)
  hCodeLen : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    (mkCode basePC qUpPC hDonePC midPrimPC faultPC).length = codeLen
  hRetBounds : ∀ basePC t, t ∈ mkRetTargets basePC → basePC ≤ t ∧ t ≤ basePC + codeLen
  hProgAllowed : ∀ {tgtOK : ℕ → Prop} (basePC qUpPC hDonePC midPrimPC faultPC : ℕ),
    tgtOK qUpPC → tgtOK hDonePC → tgtOK midPrimPC → tgtOK faultPC →
    (∀ t, basePC ≤ t → tgtOK t) →
    (∀ t, 21 ≤ t → tgtOK t) →
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (mkCode basePC qUpPC hDonePC midPrimPC faultPC)
  instrBitsBound : ℕ
  hInstrBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    basePC + codeLen + 10 < immCapC →
    qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
    ((mkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ instrBitsBound
  timeBudget : ℕ
  queryBudget : ℕ

@[expose] def SubMatchesSkel {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (skel : SubSkel r_A)
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth) : Prop :=
  sub.numCallers = skel.numCallers ∧
  sub.mkRetTargets = skel.mkRetTargets ∧
  sub.codeLen = skel.codeLen ∧
  sub.entryOff = skel.entryOff ∧
  sub.qRetOff = skel.qRetOff ∧
  sub.mkCode = skel.mkCode

/-- Trivial `SubSkel` projection for a single static `AdvSubWhere` (`Ctx = Unit` in L2). -/
@[expose] def skelOfAdvSub {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth) : SubSkel r_A where
  numCallers := sub.numCallers
  mkRetTargets := sub.mkRetTargets
  hRetLen := sub.hRetLen
  codeLen := sub.codeLen
  entryOff := sub.entryOff
  qRetOff := sub.qRetOff
  hEntryOff := sub.hEntryOff
  hQRetOff := sub.hQRetOff
  mkCode := sub.mkCode
  hCodeLen := sub.hCodeLen
  hRetBounds := sub.hRetBounds
  hProgAllowed := sub.hProgAllowed
  instrBitsBound := sub.instrBitsBound
  hInstrBits := sub.hInstrBits
  timeBudget := sub.timeBudget
  queryBudget := sub.queryBudget

theorem subMatchesSkel_self {ιP₀ ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP₀} {bPrim : Prim.Domain → ℕ}
    {Prim_amb : OracleSpec ιP} {bAmb : Prim_amb.Domain → ℕ}
    {spec_out : OracleSpec ιOut} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere (G := G) AE ansG n_G qPred aIn r_A w slotWords initP0 depth) :
    SubMatchesSkel (skelOfAdvSub sub) sub :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `2`-instruction pre-dispatch boot body (`PC = 6..7` → `dPC = 8`): sets `regW := w` and jumps
past `queryDispatchCode` + `primHubTailCode` to `prolEntryPC`. -/
@[expose] def bootPreBody {r_A : ℕ} (w prolEntryPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .const regW w, .jump prolEntryPC ]

@[simp] theorem bootPreBody_length {r_A : ℕ} (w prolEntryPC : ℕ) :
    (bootPreBody (r_A := r_A) w prolEntryPC).length = 2 := rfl

private theorem validCapTarget_ge {r_A w prolPC : ℕ} (mode : CapMode) {t : ℕ}
    (ht : 8 + queryDispatchLen mode ≤ t) :
    ValidCapTarget 6 (queryDispatchLen mode) [6 + (bootPreBody (r_A := r_A) w prolPC).length] t :=
  ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩

private theorem validCapTarget_8 {r_A w prolPC : ℕ} (mode : CapMode) :
    ValidCapTarget 6 (queryDispatchLen mode) [6 + (bootPreBody (r_A := r_A) w prolPC).length] 8 :=
  ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩

theorem bootPreBody_progAllowed {r_A : ℕ} {dLen : ℕ} (w prolEntryPC : ℕ)
    (hEntry : 8 + dLen ≤ prolEntryPC) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      (ValidCapTarget 6 dLen [8]) (bootPreBody w prolEntryPC) := by
  have p2 : isProtectedCapReg (regW (r_R := rChain) (r_A := r_A)) = false := rfl
  have hV : ValidCapTarget 6 dLen [8] prolEntryPC := ⟨by omega, fun _ hm => by simp at hm; omega⟩
  simp [bootPreBody, ProgAllowed, InstrAllowed, p2, hV]

theorem bootPreBody_progSmallC {r_A w prolEntryPC : ℕ} (hw : w ≤ 192)
    (hEntry : prolEntryPC < immCapC) :
    ProgSmallC (bootPreBody (r_A := r_A) w prolEntryPC) := by
  have hwC : w < immCapC := by unfold immCapC; omega
  simp [bootPreBody, ProgSmallC, InstrSmallC, regSmall_sys, hwC, hEntry]

/-- Combined `ramLoad` + `constBootHeader` + `bootPreBody` execution (`8` steps, `0` `.query`s),
establishing `GlobalStateInv` and exact `(capReg 0, capReg 1)` values when `Fits w cap0`, `Fits w cap1`. -/
theorem bootHeaderAndPre_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime cap0 cap1 prolEntryPC : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hBoot : ProgAt p 0 (constBootHeader w cap0 cap1 0 0))
    (hPre : ProgAt p 6 (bootPreBody w prolEntryPC))
    (hCap0Fit : Fits w cap0) (hCap1Fit : Fits w cap1)
    (inBits : List Bool) (hInLenFit : Fits w inBits.length)
    (hInWords : 1 + wordsFor w inBits.length ≤ 4 * bankSz w)
    (hMaxTime : 8 ≤ maxTime) :
    ∃ c₀ c_prol : RAMCfg (linkRegs rChain r_A),
      ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) inBits = some c₀ ∧
      ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c_prol ∧
      GlobalStateInv w c_prol ∧
      c_prol.pc = prolEntryPC ∧
      c_prol.data.regs (capReg 0) = cap0 ∧
      c_prol.data.regs (capReg 1) = cap1 ∧
      (∀ i : Fin rChain, c_prol.data.regs (fR i) = 0) ∧
      (∀ k : Fin r_A, c_prol.data.regs (fA k) = 0) ∧
      c_prol.data.mem 0 = inBits.length ∧
      (∀ j (hj : j < (packBits w inBits).length),
        c_prol.data.mem (1 + j) = (packBits w inBits)[j]) ∧
      (∀ a, 1 + wordsFor w inBits.length ≤ a → c_prol.data.mem a = 0) ∧
      c_prol.queries = 0 ∧
      c_prol.time = 8 := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq; have hlt_pow : w < 2 ^ w := Nat.lt_two_pow_self
  have hPackLen : (packBits w inBits).length = wordsFor w inBits.length := packBits_length hw0 inBits
  have hFitWs1 : Fits w ((packBits w inBits).length + 1) := by unfold Fits; rw [hPackLen]; omega
  let ws := packBits w inBits
  let c₀ : RAMCfg (linkRegs rChain r_A) :=
    { pc := 0, data := ⟨(RAMSnapshot.empty (linkRegs rChain r_A)).data.regs,
        writeWords (RAMSnapshot.empty (linkRegs rChain r_A)).data.mem 0 (inBits.length :: ws)⟩,
      time := 0, queries := 0, touched := (RAMSnapshot.empty (linkRegs rChain r_A)).touched ∪ Finset.range (ws.length + 1) }
  have hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) inBits = some c₀ := by
    unfold ramLoad; simp only [hInLenFit, hFitWs1, and_self, ↓reduceIte]; rfl
  have hDataFits0 := ramDataFits_ramLoad (ramDataFits_empty w (linkRegs rChain r_A)) hLoad
  obtain ⟨c₁, hsB, hpc1, hMem1, hq1, hTc1, ht1, hZ1, hO1, hC01, hC11, hC21, hC31, hFr1⟩ :=
    constBootHeader_exec (spec := spec) hw1 hBoot c₀ rfl (by change 0 + 6 ≤ maxTime; omega)
  let c₂ := RAMCfg.mk 7 (c₁.data.set regW w) (c₁.time + 1) c₁.queries c₁.touched
  let c_prol := RAMCfg.mk prolEntryPC c₂.data (c₂.time + 1) c₂.queries c₂.touched
  have hs6 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ := by
    simpa [c₂, hpc1] using exec_const (spec := spec) c₁ (by rw [hpc1]; exact hPre 0 (by simp)) hlt_pow (by rw [ht1]; dsimp [c₀]; omega)
  have hs7 : ramExec (spec := spec) w p maxTime c₂ = ramExec (spec := spec) w p maxTime c_prol :=
    exec_jump c₂ (hPre 1 (by simp)) (by dsimp [c₂]; rw [ht1]; dsimp [c₀]; omega)
  have hMin0 : min cap0 (2 ^ w - 1) = cap0 := Nat.min_eq_left (by unfold Fits at hCap0Fit; omega)
  have hMin1 : min cap1 (2 ^ w - 1) = cap1 := Nat.min_eq_left (by unfold Fits at hCap1Fit; omega)
  have hGProl : GlobalStateInv w c_prol :=
    { hZero := by dsimp only [c_prol, c₂]; linker_upd; exact hZ1
      hOne := by dsimp only [c_prol, c₂]; linker_upd; exact hO1
      hW := by simp [c_prol, c₂, RAMData.set]
      hMemFits := fun a => by change c₁.data.mem a < 2 ^ w; rw [hMem1]; exact hDataFits0.2 a
      hTouched := fun a ha => by
        change a ∈ c₁.touched at ha; rw [hTc1] at ha
        simp only [c₀, ws, RAMSnapshot.empty, Finset.empty_union, Finset.mem_range, hPackLen] at ha; omega
      hCapsFit := fun cls => by
        dsimp only [c_prol, c₂]; linker_upd; fin_cases cls
        · change Fits w (c₁.data.regs regCap0); rw [hC01, hMin0]; exact hCap0Fit
        · change Fits w (c₁.data.regs regCap1); rw [hC11, hMin1]; exact hCap1Fit
        · change Fits w (c₁.data.regs regCap2); rw [hC21]; simp only [Nat.zero_min]; exact Nat.two_pow_pos w
        · change Fits w (c₁.data.regs regCap3); rw [hC31]; simp only [Nat.zero_min]; exact Nat.two_pow_pos w }
  exact ⟨c₀, c_prol, hLoad, hsB.trans (hs6.trans hs7), hGProl, rfl,
    by dsimp only [c_prol, c₂]; linker_upd; simpa [regCap0, capReg] using hC01.trans hMin0,
    by dsimp only [c_prol, c₂]; linker_upd; simpa [regCap1, capReg] using hC11.trans hMin1,
    fun i => by dsimp only [c_prol, c₂]; linker_upd; exact (hFr1 (fR i) (by linker_not_mem)).trans rfl,
    fun k => by dsimp only [c_prol, c₂]; linker_upd; exact (hFr1 (fA k) (by linker_not_mem)).trans rfl,
    by change c₁.data.mem 0 = _; rw [hMem1]; dsimp [c₀]; rw [writeWords_cons, writeWords_out _ 1 ws 0 (Or.inl (by decide)), Function.update_self],
    fun j hj => by change c₁.data.mem (1 + j) = ws[j]; rw [hMem1]; dsimp [c₀]; rw [writeWords_cons]; exact writeWords_in _ 1 ws j hj,
    fun a ha => by change c₁.data.mem a = 0; rw [hMem1]; dsimp [c₀]; rw [writeWords_out _ 0 (inBits.length :: ws) a (by simp [ws, hPackLen]; omega)]; rfl,
    hq1, by dsimp [c_prol, c₂]; rw [ht1]⟩

/-- Parametric top-level prologue decoupling `closeAdvSub` / `closeCoin1` / `closeCoin2` from
whether `(idA, (idB, s))` and bank-0 initial state come from static constants (L2 `Ctx = Unit`)
or from running Stage-1 `p₁` over `PrimHub` (L3/Main `Ctx = PrefixCtx × St`). -/
structure TopPrologue {ιOut : Type} (spec_out : OracleSpec ιOut)
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode)
    (clsP : Fin 4 → spec_out.Domain → Bool)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (In_top Ctx : Type) [BitCodec In_top]
    (inBitLen r_A w slotWords depth : ℕ)
    (initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (saveTopSlot28 : Bool) where
  comp : In_top → OracleComp (unifSpec + spec_out) Ctx
  numCallers : ℕ
  callerBase : ℕ
  mkRetTargets : ℕ → List ℕ
  hRetLen : ∀ basePC, (mkRetTargets basePC).length = numCallers
  codeLen : ℕ
  mkCode : (basePC nextPC afterDPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A)
  hCodeLen : ∀ basePC nextPC afterDPC faultPC,
    (mkCode basePC nextPC afterDPC faultPC).length = codeLen
  hRetBounds : ∀ basePC t, t ∈ mkRetTargets basePC → basePC ≤ t ∧ t ≤ basePC + codeLen
  hProgAllowed : ∀ {tgtOK : ℕ → Prop} (basePC nextPC afterDPC faultPC : ℕ),
    tgtOK nextPC →
    (∀ off, off ≤ 447 → tgtOK (afterDPC + off)) →
    tgtOK faultPC →
    (∀ t, basePC ≤ t → t ≤ basePC + codeLen → tgtOK t) →
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (mkCode basePC nextPC afterDPC faultPC)
  instrBitsBound : ℕ
  hInstrBits : ∀ basePC nextPC afterDPC faultPC,
    basePC + codeLen + 10 < immCapC →
    nextPC < immCapC → afterDPC + 460 < immCapC → faultPC < immCapC →
    ((mkCode basePC nextPC afterDPC faultPC).map ramInstrBits).sum ≤ instrBitsBound
  subTime : Ctx → ℕ
  subQueries : Ctx → ℕ
  totalBudget : ℕ
  totalQueries : ℕ
  exec : ∀ {β : Type}
    {maxTime abortPC dPC faultPC basePC nextPC : ℕ}
    {preRets postRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (_hMode : ModeSpec mode spec_out w clsP)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (preRets ++ mkRetTargets basePC ++ postRets) faultPC p)
    (_hPreLen : preRets.length = callerBase)
    (_hCallerFit : Fits w (preRets.length + numCallers + postRets.length))
    (_hProg : ProgAt p basePC (mkCode basePC nextPC (dPC + queryDispatchLen mode) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (postReserve : ℕ)
    (K_next : Ctx → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : In_top) (_hInEq : (BitCodec.encode x).length = inBitLen)
    (cap0 cap1 : ℕ) (c_prol : RAMCfg (linkRegs rChain r_A)),
    GlobalStateInv w c_prol →
    c_prol.pc = basePC →
    c_prol.data.regs (capReg 0) = cap0 →
    c_prol.data.regs (capReg 1) = cap1 →
    (∀ i : Fin rChain, c_prol.data.regs (fR i) = 0) →
    (∀ k : Fin r_A, c_prol.data.regs (fA k) = 0) →
    c_prol.data.mem 0 = inBitLen →
    (∀ j (hj : j < (packBits w (BitCodec.encode x)).length),
      c_prol.data.mem (1 + j) = (packBits w (BitCodec.encode x))[j]) →
    (∀ a, 1 + wordsFor w inBitLen ≤ a → c_prol.data.mem a = 0) →
    c_prol.queries = 0 →
    c_prol.time + totalBudget + postReserve ≤ maxTime →
    (∀ (o : Ctx) (cap0' cap1' : ℕ) (c_next : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_next →
      InitBelow w (initP0 o) depth c_next →
      c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0' →
      c_next.data.regs (capReg 1) = cap1' →
      cap1' = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_next.time + subTime o + postReserve ≤ maxTime →
      c_next.queries + subQueries o ≤ totalQueries →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_next))
        (K_next o)) →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_prol))
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (comp x) >>= K_next)

/-- Empty-memory + zero-registers bank-0 predicate (`RAMSnapshot.empty` on banks `0..3` + `fA`). -/
@[expose] def emptyBank0InitP0 {r_A : ℕ} (w : ℕ) (mem : ℕ → ℕ) (regsA : Fin r_A → ℕ) : Prop :=
  (∀ a, a < 4 * bankSz w → mem a = 0) ∧ (∀ k : Fin r_A, regsA k = 0)

/-- **Concrete L2 Challenger Prologue (`l2AdvPrologue`):** writes static `ctxBits` (`768` bits, or
`[]` if unused) into `ctxSlotAddr w slotWords` (`3 * wordsFor w ctxBits.length + 1` instructions,
`0` queries) and jumps to `nextPC`. -/
@[expose] def l2AdvPrologue {ιOut : Type} {spec_out : OracleSpec ιOut}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords depth : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (callerBase subBudget subQ : ℕ)
    (ctxBits : List Bool)
    (hCtxSlot : wordsFor w ctxBits.length ≤ slotWords) :
    TopPrologue spec_out ansOut mode clsP Unit Unit 0 r_A w slotWords depth
      (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w)) false where
  comp _ := pure ()
  numCallers := 0
  callerBase := callerBase
  mkRetTargets _ := []
  hRetLen _ := rfl
  codeLen := 3 * (packBits w ctxBits).length + 1
  mkCode _ nextPC _ _ :=
    writeConstWordsCode regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++
      [ .jump nextPC ]
  hCodeLen _ _ _ _ := by simp [writeConstWordsCode_length]
  hRetBounds _ _ hm := by simp at hm
  hProgAllowed _ nextPC _ _ hNext _ _ _ :=
    progAllowed_append (writeConstWordsCode_progAllowed regTmp1 regTmp2 rfl rfl (ctxSlotAddr w slotWords) (packBits w ctxBits))
      (by simp [ProgAllowed, InstrAllowed, hNext])
  instrBitsBound := 500 * (3 * (packBits w ctxBits).length + 1)
  hInstrBits _ nextPC _ _ _ hNext _ _ := by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hEnd : ctxSlotAddr w slotWords + (packBits w ctxBits).length < immCapC := by
      have hS2 : slotBase w slotWords 2 < immCapC := G_geom.slot_lt_immCap (by decide)
      rw [packBits_length hw0]; unfold ctxSlotAddr slotBase at *; omega
    have hV : ∀ v ∈ packBits w ctxBits, v < immCapC := fun v hv => by
      have := packBits_mem_lt ctxBits hv
      have : 2 ^ w ≤ immCapC := by unfold immCapC; exact Nat.pow_le_pow_right (by decide) (le_trans G_geom.hw_hi (by decide))
      omega
    have hSm : ProgSmallC (writeConstWordsCode (r := linkRegs rChain r_A) regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++ [ .jump nextPC ]) :=
      progSmallC_append (writeConstWordsCode_progSmallC regTmp1 regTmp2 (regSmall_sys _) (regSmall_sys _) _ _ hEnd hV) (by simp [ProgSmallC, InstrSmallC, hNext])
    simpa [writeConstWordsCode_length] using ramInstrBits_sum_le_of_progSmallC hSm
  subTime _ := subBudget
  subQueries _ := subQ
  totalBudget := 3 * (packBits w ctxBits).length + 1 + subBudget
  totalQueries := subQ
  exec {_ maxTime _ _ _ basePC nextPC _ _ p} _ _ _ _ hProg Rel_final postReserve K_next
      x _ cap0 cap1 c_prol hGInv hpc hCap0 hCap1 hFR0 hFA0 hM0 _ hMZero hQ0 hTime hCont := by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hBankPos := bankSz_pos w; have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit
    have hCtxEnd : ctxSlotAddr w slotWords + (packBits w ctxBits).length ≤ 15 * bankSz w := by
      rw [packBits_length hw0]; unfold ctxSlotAddr slotBase; omega
    obtain ⟨hWr, hJmp0⟩ := ProgAt.split_append hProg
    obtain ⟨c₁, hs1, hpc1, hMem1, hq1, hTc1, ht1, hFr1⟩ :=
      writeConstWordsCode_exec (spec := spec_out) (maxTime := maxTime) regTmp1 regTmp2 (by linker_ne)
        (packBits w ctxBits) (ctxSlotAddr w slotWords) basePC c_prol hWr (fun v hv => packBits_mem_lt ctxBits hv) (by unfold Fits; omega) hpc (by omega)
    let c_next := RAMCfg.mk nextPC c₁.data (c₁.time + 1) c₁.queries c₁.touched
    have hs2 : ramExec (spec := spec_out) w p maxTime c₁ = ramExec (spec := spec_out) w p maxTime c_next := by
      simpa [c_next, hpc1] using exec_jump (spec := spec_out) c₁ (by rw [hpc1]; exact (by simpa [writeConstWordsCode_length, Nat.add_assoc] using hJmp0 : ProgAt p _ [.jump nextPC]) 0 (by simp)) (by omega)
    have hGN : GlobalStateInv w c_next :=
      { hZero := (hFr1 regZero (by linker_ne) (by linker_ne)).trans hGInv.hZero
        hOne := (hFr1 regOne (by linker_ne) (by linker_ne)).trans hGInv.hOne
        hW := (hFr1 regW (by linker_ne) (by linker_ne)).trans hGInv.hW
        hMemFits := fun a => by change c₁.data.mem a < 2 ^ w; rw [hMem1]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a
        hTouched := fun a ha => by rcases Finset.mem_union.1 (hTc1 ha) with hc | hctx; exact hGInv.hTouched a hc; rw [Finset.mem_Ico] at hctx; omega
        hCapsFit := fun cls => by rw [hFr1 (capReg cls) (by linker_ne) (by linker_ne)]; exact hGInv.hCapsFit cls }
    have hInitBelow : InitBelow w (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w) ()) depth c_next := by
      refine ⟨⟨⟨fun a ha => ?_, fun k => (hFr1 (fA k) (by linker_ne) (by linker_ne)).trans (hFA0 k)⟩,
          by change unpackWords w c₁.data.mem (ctxSlotAddr w slotWords) ctxBits.length = ctxBits; rw [hMem1]; exact unpackWords_writeWords_packBits hw0 _ _ ctxBits⟩,
        fun a _ ha => ?_, fun i _ _ => (hFr1 (fR i) (by linker_ne) (by linker_ne)).trans (hFR0 i)⟩
      · change c₁.data.mem a = 0; rw [hMem1, writeWords_out _ _ _ a (by unfold ctxSlotAddr slotBase; omega)]
        by_cases ha0 : a = 0; subst ha0; exact hM0; exact hMZero a (by rw [wordsFor_zero]; omega)
      · change c₁.data.mem a = 0; have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
        rw [hMem1, writeWords_out _ _ _ a (by unfold ctxSlotAddr slotBase; omega)]; exact hMZero a (by rw [wordsFor_zero]; have := G_geom.bank_ge_four; omega)
    have hStep := hCont () cap0 cap1 c_next hGN hInitBelow rfl
      ((hFr1 (capReg 0) (by linker_ne) (by linker_ne)).trans hCap0)
      ((hFr1 (capReg 1) (by linker_ne) (by linker_ne)).trans hCap1) rfl (fun h => by cases h)
      (by dsimp [c_next]; omega) (by change c₁.queries + subQ ≤ subQ; rw [hq1, hQ0]; omega)
    intro hB0 hB1; rw [hs1, hs2]; simpa using hStep (by simpa using hB0) (by simpa using hB1)

/-- **Concrete L2 PRG Distinguisher Prologue (`l2CoinPrologue`):** copies the `inBitLen`-bit
challenge `rc` from `mem[1..]` into `topSlot28 w slotWords`, zeros `mem[0 .. 1 + wordsFor w inBitLen]`,
writes `ctxBits` into `ctxSlotAddr w slotWords`, and jumps to `nextPC`. -/
@[expose] def l2CoinPrologue {ιOut : Type} {spec_out : OracleSpec ιOut}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_c : Type} [BitCodec In_c] {inBitLen r_A w slotWords depth : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8) (callerBase subBudget subQ : ℕ)
    (hInSlot : wordsFor w inBitLen ≤ 2 * slotWords) (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (ctxBits : List Bool) (hCtxSlot : wordsFor w ctxBits.length ≤ slotWords) :
    TopPrologue spec_out ansOut mode clsP In_c Unit inBitLen r_A w slotWords depth
      (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w)) true where
  comp _ := pure ()
  numCallers := 0
  callerBase := callerBase
  mkRetTargets _ := []
  hRetLen _ := rfl
  codeLen := 18 + 3 * (packBits w ctxBits).length
  mkCode basePC nextPC _ _ :=
    let nw := wordsFor w inBitLen
    [ .const regAPtr 1, .const regOutPtr (topSlot28 w slotWords), .const regALen nw ] ++
    copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
    zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + nw) (basePC + 11) ++
    writeConstWordsCode regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++
    [ .jump nextPC ]
  hCodeLen _ _ _ _ := by simp [copyWordsCode_length, zeroWordsCode_length, writeConstWordsCode_length]; omega
  hRetBounds _ _ hm := by simp at hm
  hProgAllowed basePC nextPC _ _ hNext _ _ hIn := by
    have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
    have p11 : isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false := rfl
    have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
    have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
    have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
    have p19 : isProtectedCapReg (regCur (r_R := rChain) (r_A := r_A)) = false := rfl
    refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (by simp [ProgAllowed, InstrAllowed, p10, p14, p11])
      (by simp [copyWordsCode, ProgAllowed, InstrAllowed, p19, p16, p17, hIn (basePC + 3 + 8) (by omega) (by omega), hIn (basePC + 3 + 1) (by omega) (by omega)]))
      (zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11) rfl rfl
        (hIn (basePC + 11 + 2) (by omega) (by omega)) (hIn (basePC + 11 + 6) (by omega) (by omega))))
      (writeConstWordsCode_progAllowed regTmp1 regTmp2 rfl rfl (ctxSlotAddr w slotWords) (packBits w ctxBits)))
      (by simp [ProgAllowed, InstrAllowed, hNext])
  instrBitsBound := 500 * (18 + 3 * (packBits w ctxBits).length)
  hInstrBits basePC nextPC _ _ hEnd hNext _ _ := by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hT28 : topSlot28 w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
    have hB4 : 4 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
    have hCtxEnd : ctxSlotAddr w slotWords + (packBits w ctxBits).length < immCapC := by
      have hS2 : slotBase w slotWords 2 < immCapC := G_geom.slot_lt_immCap (by decide)
      rw [packBits_length hw0]; unfold ctxSlotAddr slotBase at *; omega
    have hV : ∀ v ∈ packBits w ctxBits, v < immCapC := fun v hv => by
      have := packBits_mem_lt ctxBits hv
      have : 2 ^ w ≤ immCapC := by unfold immCapC; exact Nat.pow_le_pow_right (by decide) (le_trans G_geom.hw_hi (by decide))
      omega
    have hSm : ProgSmallC (([ .const regAPtr 1, .const regOutPtr (topSlot28 w slotWords), .const regALen (wordsFor w inBitLen) ] : RAMProgram (linkRegs rChain r_A)) ++
        copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
        zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11) ++
        writeConstWordsCode regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++ [ .jump nextPC ]) :=
      progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, show (1 : ℕ) < immCapC by unfold immCapC; decide, hT28, show wordsFor w inBitLen < immCapC by omega])
        (copyWordsCode_progSmallC _ _ _ _ _ _ _ (basePC + 3) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
        (zeroWordsCode_progSmallC _ _ _ _ 0 (1 + wordsFor w inBitLen) (basePC + 11) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega) (by omega)))
        (writeConstWordsCode_progSmallC regTmp1 regTmp2 (regSmall_sys _) (regSmall_sys _) _ _ hCtxEnd hV))
        (by simp [ProgSmallC, InstrSmallC, hNext])
    have hSum := ramInstrBits_sum_le_of_progSmallC hSm
    have hLen : (([ .const regAPtr 1, .const regOutPtr (topSlot28 w slotWords), .const regALen (wordsFor w inBitLen) ] : RAMProgram (linkRegs rChain r_A)) ++
        copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
        zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11) ++
        writeConstWordsCode regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits) ++ [ RAMInstr.jump nextPC ]).length =
        18 + 3 * (packBits w ctxBits).length := by
      simp [copyWordsCode_length, zeroWordsCode_length, writeConstWordsCode_length]; omega
    rwa [hLen] at hSum
  subTime _ := subBudget
  subQueries _ := subQ
  totalBudget := 11 * wordsFor w inBitLen + 3 * (packBits w ctxBits).length + 13 + subBudget
  totalQueries := subQ
  exec {_ maxTime _ _ _ basePC nextPC _ _ p} _ _ _ _ hProg Rel_final postReserve K_next
      x hInEq cap0 cap1 c_prol hGInv hpc hCap0 hCap1 hFR0 hFA0 _ hMIn hMZero hQ0 hTime hCont := by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hBankPos := bankSz_pos w; have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit
    let nw := wordsFor w inBitLen
    have hPackXLen : (packBits w (BitCodec.encode x)).length = nw := by rw [packBits_length hw0, hInEq]
    have hT28B15 : topSlot28 w slotWords + nw ≤ 15 * bankSz w := by unfold topSlot28 slotBase; omega
    have hCtxB15 : ctxSlotAddr w slotWords + (packBits w ctxBits).length ≤ 15 * bankSz w := by rw [packBits_length hw0]; unfold ctxSlotAddr slotBase; omega
    obtain ⟨h0123, hJmp0⟩ := ProgAt.split_append hProg; obtain ⟨h012, hWr0⟩ := ProgAt.split_append h0123
    obtain ⟨h01, hZr0⟩ := ProgAt.split_append h012; obtain ⟨hHd, hCp0⟩ := ProgAt.split_append h01
    let bHd : RAMProgram (linkRegs rChain r_A) := [ .const regAPtr 1, .const regOutPtr (topSlot28 w slotWords), .const regALen nw ]
    have hs3 := ramExec_straight (spec := spec_out) (w := w) (maxTime := maxTime) (is := bHd) hHd hpc
      ⟨by unfold Fits; have := G_geom.hw_lo; exact Nat.one_lt_two_pow (by omega), by unfold Fits; omega, by unfold Fits; omega, trivial⟩ (by dsimp [bHd]; omega)
    let s3 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 3, straightData bHd c_prol.data, c_prol.time + 3, c_prol.queries, c_prol.touched⟩
    have hs3' : ramExec (spec := spec_out) w p maxTime c_prol = ramExec (spec := spec_out) w p maxTime s3 := by simpa [s3, bHd, straightTouched] using hs3
    have hS3Mem : s3.data.mem = c_prol.data.mem := straightData_mem_of_no_store bHd c_prol.data rfl
    have hS3AP : s3.data.regs regAPtr = 1 := by dsimp only [s3, bHd, straightData]; linker_upd
    have hS3OP : s3.data.regs regOutPtr = topSlot28 w slotWords := by dsimp only [s3, bHd, straightData]; linker_upd
    have hS3AL : s3.data.regs regALen = nw := by dsimp only [s3, bHd, straightData]; linker_upd
    have hFr3 : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regAPtr, regOutPtr, regALen] : List _) → s3.data.regs rg = c_prol.data.regs rg :=
      fun rg hrg => straightData_regs_of_not_mem bHd c_prol.data rg hrg
    have hCR : CopyWordsRegs (r := linkRegs rChain r_A) regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 := by constructor <;> linker_ne
    obtain ⟨c_cp, hsCp, hpcCp, hMemCp, hqCp, hTcCp, htCp, hFrCp⟩ :=
      copyWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) hCR (by simpa [Nat.add_assoc] using hCp0) s3 rfl
        ((hFr3 regOne (by linker_not_mem)).trans hGInv.hOne) (by rw [hS3AP, hS3AL, hS3OP]; left; unfold topSlot28 slotBase; omega)
        (by rw [hS3AP, hS3AL]; unfold Fits; dsimp [nw] at *; omega) (by rw [hS3OP, hS3AL]; unfold Fits; dsimp [nw] at *; omega) (by rw [hS3AL]; dsimp [s3, nw] at *; omega)
    have hNDZ : List.Nodup ([regZero, regOne, regTmp1, regTmp2] : List (Fin (linkRegs rChain r_A))) := by
      simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]; exact ⟨by linker_not_mem, by linker_not_mem, by linker_not_mem⟩
    obtain ⟨c_zr, hsZr, hpcZr, hMemZr, hqZr, hTcZr, htZr, hFrZr⟩ :=
      zeroWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) regZero regOne regTmp1 regTmp2 hNDZ 0 (1 + nw) (basePC + 11)
        (by unfold Fits; dsimp [nw] at *; omega) (by simpa [copyWordsCode_length, Nat.add_assoc] using hZr0) c_cp hpcCp
        ((hFrCp regZero (by linker_ne) (by linker_ne) (by linker_ne)).trans ((hFr3 regZero (by linker_not_mem)).trans hGInv.hZero))
        ((hFrCp regOne (by linker_ne) (by linker_ne) (by linker_ne)).trans ((hFr3 regOne (by linker_not_mem)).trans hGInv.hOne))
        (by rw [hS3AL] at htCp; dsimp [s3] at htCp; omega)
    obtain ⟨c_wr, hsWr, hpcWr, hMemWr, hqWr, hTcWr, htWr, hFrWr⟩ :=
      writeConstWordsCode_exec (spec := spec_out) (maxTime := maxTime) regTmp1 regTmp2 (by linker_ne)
        (packBits w ctxBits) (ctxSlotAddr w slotWords) (basePC + 17) c_zr (by simpa [copyWordsCode_length, zeroWordsCode_length, Nat.add_assoc] using hWr0)
        (fun v hv => packBits_mem_lt ctxBits hv) (by unfold Fits; omega) (by omega) (by rw [hS3AL] at htCp; dsimp [s3] at htCp; omega)
    let c_next := RAMCfg.mk nextPC c_wr.data (c_wr.time + 1) c_wr.queries c_wr.touched
    have hsJ : ramExec (spec := spec_out) w p maxTime c_wr = ramExec (spec := spec_out) w p maxTime c_next := by
      have hOffEq : basePC + (([ .const regAPtr 1, .const regOutPtr (topSlot28 w slotWords), .const regALen nw ] : RAMProgram (linkRegs rChain r_A)) ++
          copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
          zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + nw) (basePC + 11) ++
          writeConstWordsCode regTmp1 regTmp2 (ctxSlotAddr w slotWords) (packBits w ctxBits)).length = basePC + 17 + 3 * (packBits w ctxBits).length := by
        simp [copyWordsCode_length, zeroWordsCode_length, writeConstWordsCode_length]; omega
      simpa [c_next, hpcWr, Nat.add_assoc] using exec_jump (spec := spec_out) c_wr (by rw [hpcWr]; exact (hOffEq ▸ hJmp0) 0 (by simp))
        (by rw [hS3AL] at htCp; dsimp [s3] at htCp; omega)
    have hFrAll : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List _) → c_next.data.regs rg = c_prol.data.regs rg :=
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; rcases hrg with ⟨h1, h2, h3, h4, h5, h6⟩
        exact (hFrWr rg h5 h6).trans ((hFrZr rg h5 h6).trans ((hFrCp rg h4 h5 h6).trans (hFr3 rg (by simp [h1, h2, h3]))))
    have hMemZrFits : ∀ a, c_zr.data.mem a < 2 ^ w := fun a => by
      rw [hMemZr]; dsimp [zeroMemRange]; split_ifs
      · exact Nat.two_pow_pos w
      · rw [hMemCp, hS3AP, hS3OP, hS3AL, hS3Mem]; dsimp [copyWordsMem]; split_ifs <;> exact hGInv.hMemFits _
    have hGN : GlobalStateInv w c_next :=
      globalStateInv_of_frame hGInv hFrAll (by linker_not_mem) (by linker_not_mem) (by linker_not_mem) (fun _ => by linker_not_mem)
        (fun a => by change c_wr.data.mem a < 2 ^ w; rw [hMemWr]; exact writeWords_packBits_lt hMemZrFits _ _ a)
        fun a ha => by
          have ha1 := hTcWr ha; rw [hTcZr] at ha1; simp only [Finset.mem_union, Finset.mem_Ico] at ha1
          rcases ha1 with (haCp | haZ) | haC
          · have haCp' := hTcCp haCp; rw [hS3AP, hS3OP, hS3AL] at haCp'; dsimp [s3] at haCp'
            simp only [Finset.mem_union, Finset.mem_Ico] at haCp'; rcases haCp' with (hc | hs) | hd; exact hGInv.hTouched a hc; omega; omega
          · omega
          · omega
    have hInitBelow : InitBelow w (ctxExtendedInitP0 w slotWords (fun _ => ctxBits) (fun _ => emptyBank0InitP0 w) ()) depth c_next := by
      have hMul : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
      have hZeroLow : ∀ a < 12 * bankSz w, c_next.data.mem a = 0 := fun a ha => by
        change c_wr.data.mem a = 0; rw [hMemWr, writeWords_out _ _ _ a (by unfold ctxSlotAddr slotBase; omega), hMemZr]
        dsimp [zeroMemRange]; split_ifs with hz; rfl
        rw [hMemCp, hS3AP, hS3OP, hS3AL, hS3Mem]; dsimp [copyWordsMem]; split_ifs with hc; unfold topSlot28 slotBase at hc; omega; exact hMZero a (by omega)
      exact ⟨⟨⟨fun a ha => hZeroLow a (by omega), fun k => (hFrAll (fA k) (by linker_not_mem)).trans (hFA0 k)⟩,
          by change unpackWords w c_wr.data.mem (ctxSlotAddr w slotWords) ctxBits.length = ctxBits; rw [hMemWr]; exact unpackWords_writeWords_packBits hw0 _ _ ctxBits⟩,
        fun a _ haHi => hZeroLow a (by omega), fun i _ _ => (hFrAll (fR i) (by linker_not_mem)).trans (hFR0 i)⟩
    have hUnpSlot28 : unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x := by
      have hMemEq : unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen =
          unpackWords w (writeWords c_prol.data.mem (topSlot28 w slotWords) (packBits w (BitCodec.encode x))) (topSlot28 w slotWords) inBitLen :=
        unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j hj => by
          change c_wr.data.mem (topSlot28 w slotWords + j) = _
          rw [hMemWr, writeWords_out _ _ _ _ (by rw [packBits_length hw0]; unfold topSlot28 ctxSlotAddr slotBase at *; omega), hMemZr]
          dsimp [zeroMemRange]; split_ifs with hz; unfold topSlot28 slotBase at hz; omega
          rw [hMemCp, hS3AP, hS3OP, hS3AL, hS3Mem]; dsimp [copyWordsMem]; split_ifs with hc
          · rw [Nat.add_sub_cancel_left, writeWords_in _ _ _ j (by rw [hPackXLen]; exact hj)]; exact hMIn j (by rw [hPackXLen]; exact hj)
          · omega
      rw [hMemEq, ← hInEq]; exact unpackWords_writeWords_packBits hw0 _ _ (BitCodec.encode x)
    have hStep := hCont () cap0 cap1 c_next hGN hInitBelow rfl
      ((hFrAll (capReg 0) (by linker_not_mem)).trans hCap0) ((hFrAll (capReg 1) (by linker_not_mem)).trans hCap1) rfl (fun _ => hUnpSlot28)
      (by dsimp [c_next]; rw [hS3AL] at htCp; dsimp [s3] at htCp; omega)
      (by change c_wr.queries + subQ ≤ subQ; rw [hqWr, hqZr, hqCp]; dsimp [s3]; rw [hQ0]; omega)
    intro hB0 hB1; rw [hs3', hsCp, hsZr, hsWr, hsJ]; simpa using hStep (by simpa using hB0) (by simpa using hB1)

end ProloguesAndSkeleton

/-! ## §3. Top-Level Challenger Closer (`closeAdvSub` & `closeAdvSub_single`) -/

section TopChallengerCloser

/-- `7`-instruction top-level challenger query entry stub: branches to `abortPC` if `capReg 1 = 0`,
otherwise saves `regOutLen` into `regTopQLen` and prepares `(regAPtr, regALen, regAOut, regHubCaller)`
for `hubLiftInrRawEntryPC 21` (`clsL = 1`), writing `BitCodec.encode ⟨wq, a⟩` into `topSlot28 w slotWords`. -/
@[expose] def topChalUpCode {r_A : ℕ} (w slotWords topCallerID abortPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .branch (.eq (capReg 1) regZero) abortPC,
    .copy regAPtr regOutPtr,
    .copy regALen regOutLen,
    .copy regTopQLen regOutLen,
    .const regAOut (topSlot28 w slotWords),
    .const (regHubCaller hrChain) topCallerID,
    .jump (hubLiftInrRawEntryPC 21) ]

@[simp] theorem topChalUpCode_length {r_A : ℕ} (w slotWords topCallerID abortPC : ℕ) :
    (topChalUpCode (r_A := r_A) w slotWords topCallerID abortPC).length = 7 := rfl

theorem topChalUpCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords topCallerID abortPC : ℕ)
    (hHub : tgtOK (hubLiftInrRawEntryPC 21)) (hAb : tgtOK abortPC) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (topChalUpCode w slotWords topCallerID abortPC) := by
  have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false := rfl
  have p12 : isProtectedCapReg (regAOut (r_R := rChain) (r_A := r_A)) = false := rfl
  have pQL : isProtectedCapReg (regTopQLen (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pHC : isProtectedCapReg (regHubCaller (r_A := r_A) hrChain) = false :=
    not_isProtectedCapReg_fR _
  simp [topChalUpCode, ProgAllowed, InstrAllowed, p10, p11, p12, pQL, pHC, hHub, hAb]

theorem topChalUpCode_progSmallC {r_A w slotWords topCallerID abortPC : ℕ}
    (G_geom : BankGeom w slotWords) (hID : topCallerID < immCapC) (hAb : abortPC < immCapC) :
    ProgSmallC (topChalUpCode (r_A := r_A) w slotWords topCallerID abortPC) := by
  have hT28 : topSlot28 w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  have rsQL : RegSmall (regTopQLen (r_A := r_A)) = true := regSmall_fR_chain _
  have rsHC : RegSmall (regHubCaller (r_A := r_A) hrChain) = true := regSmall_fR_chain _
  have rsC1 : RegSmall (capReg (r_R := rChain) (r_A := r_A) 1) = true := regSmall_cap 1
  have hHub : hubLiftInrRawEntryPC 21 < immCapC := by
    unfold hubLiftInrRawEntryPC immCapC; decide
  simp [topChalUpCode, ProgSmallC, InstrSmallC, regSmall_sys, rsQL, rsHC, rsC1, hT28, hID, hHub, hAb]

/-- Per-challenger-query linked step cost at the top of `closeAdvSub`: covers `topChalUpCode` (`7`),
`hubExec_liftInrRaw` (`≤ 75 + 2 * (topCallerID + 1) + 12 * nw_q + 12 * nw_qa`),
`dropPrefixPackCode` (`≤ 21 * nAns_W + 5`), and `.jump` (`1`). -/
@[expose] def topChalStepCost (w numCallers n_W nAns_W : ℕ) : ℕ :=
  90 + 2 * (numCallers + 1) + 12 * wordsFor w n_W + 12 * wordsFor w (n_W + nAns_W) + 21 * nAns_W

/-- Assembled single-hub `CapMode.twoSum` challenger program (`dPC = 8, afterDPC = 21`). -/
@[expose] def closeAdvSubProg {ιOut : Type} {spec_out : OracleSpec ιOut}
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool} {Ctx : Type}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (midPrimHubPC : ℕ → ℕ)
    (prol : TopPrologue spec_out ansOut .twoSum clsP Unit Ctx 0 r_A w slotWords depth
      initP0 false)
    (skel : SubSkel r_A)
    (q_prim q_chal : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let topCallerID := skel.numCallers + prol.numCallers
  let hubTailLen := 448 + 2 * (topCallerID + 1)
  let prolPC := 21 + hubTailLen
  let subBasePC := prolPC + prol.codeLen
  let topQUpPC := subBasePC + skel.codeLen
  let topQRetPC := topQUpPC + 7
  let topHDonePC := topQRetPC + 26
  let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ [topQRetPC]
  constBootHeader w q_prim q_chal 0 0 ++
  bootPreBody w prolPC ++
  queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++
  primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC ++
  prol.mkCode prolPC (subBasePC + skel.entryOff) 21 abortPC ++
  skel.mkCode subBasePC topQUpPC topHDonePC (midPrimHubPC 21) abortPC ++
  topChalUpCode w slotWords topCallerID abortPC ++
  (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++
    [ .jump (subBasePC + skel.qRetOff) ]) ++
  canonBoolHaltCode w slotWords topHDonePC ++
  abortHaltCode w slotWords

/-- Challenger-query (`.inr (.inr _)`) fuel capper on `unifSpec + (S₀ + W_leaf)` returning `pure false`
when fuel hits `0`, leaving coin (`.inl _`) and primitive (`.inr (.inl _)`) queries untouched. -/
@[expose] def capInrChal {ι₀ ιW : Type} {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
    (fuel : ℕ) (oa : OracleComp (unifSpec + (S₀ + W_leaf)) Bool) :
    OracleComp (unifSpec + (S₀ + W_leaf)) Bool :=
  OracleComp.construct
    (C := fun _ => ℕ → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (fun b _ => pure b)
    (fun q _ rec st =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + (S₀ + W_leaf)) (.inl u) :
            OracleComp (unifSpec + (S₀ + W_leaf)) _) >>= fun r => rec r st
      | .inr (.inl pq) =>
          (OracleSpec.query (spec := unifSpec + (S₀ + W_leaf)) (.inr (.inl pq)) :
            OracleComp (unifSpec + (S₀ + W_leaf)) _) >>= fun a => rec a st
      | .inr (.inr wq) =>
          match st with
          | 0 => pure false
          | st' + 1 =>
              (OracleSpec.query (spec := unifSpec + (S₀ + W_leaf)) (.inr (.inr wq)) :
                OracleComp (unifSpec + (S₀ + W_leaf)) _) >>= fun a => rec a st')
    oa fuel

theorem capInrChal_eq_self_of_isQueryBoundP {ι₀ ιW : Type} {S₀ : OracleSpec ι₀}
    {W_leaf : OracleSpec ιW} {fuel : ℕ} {oa : OracleComp (unifSpec + (S₀ + W_leaf)) Bool}
    (h : IsQueryBoundP oa (fun q => liftPred (clsPredTwoSum 1) q = true) fuel) :
    capInrChal fuel oa = oa := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure b => rfl
  | query_bind q mx ih =>
      obtain ⟨hPos, hNext⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rcases q with u | (pq | wq)
      · dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind]
        exact bind_congr fun r => ih r (by have := hNext r; simp only [liftPred, clsPredTwoSum, Bool.false_eq_true, ↓reduceIte] at this; exact this)
      · dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind]
        exact bind_congr fun a => ih a (by have := hNext a; simp only [liftPred, clsPredTwoSum, Bool.false_eq_true, ↓reduceIte] at this; exact this)
      · have h1 : 1 ≤ fuel := hPos.resolve_left (by simp [liftPred, clsPredTwoSum])
        obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
        dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind]
        exact bind_congr fun a => ih a (by have := hNext a; simp only [liftPred, clsPredTwoSum, Nat.add_sub_cancel] at this; exact this)

private theorem isQueryBoundP_restrictAnsAt_capInrChal_inl {ι₀ ιW : Type}
    {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bS₀ : S₀.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    {fuel m : ℕ} {oa : OracleComp (unifSpec + (S₀ + W_leaf)) Bool}
    (h : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) oa)
      (fun q => liftPred (clsPredTwoSum 0) q = true) m) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (capInrChal fuel oa))
      (fun q => liftPred (clsPredTwoSum 0) q = true) m := by
  induction oa using OracleComp.inductionOn generalizing fuel m with
  | pure _ => simp [capInrChal]
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at h ⊢
        exact ⟨h.1, fun r => ih r (h.2 r)⟩
      · dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
        exact ⟨h.1, fun a => ih a.1 (h.2 a)⟩
      · cases fuel with
        | zero => simp [capInrChal]
        | succ fuel' =>
            dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
            exact ⟨h.1, fun a => ih a.1 (h.2 a)⟩

private theorem isQueryBoundP_bind_capInrChal_inl {ι₀ ιW : Type}
    {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW} {Ctx : Type}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bS₀ : S₀.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (X : OracleComp (unifSpec + (S₀ + W_leaf)) Ctx)
    (k : Ctx → OracleComp (unifSpec + (S₀ + W_leaf)) Bool) {fuel m : ℕ}
    (h : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (X >>= k))
      (fun q => liftPred (clsPredTwoSum 0) q = true) m) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (X >>= fun o => capInrChal fuel (k o)))
      (fun q => liftPred (clsPredTwoSum 0) q = true) m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure o => simpa only [pure_bind] using isQueryBoundP_restrictAnsAt_capInrChal_inl bS₀ bChal (by simpa only [pure_bind] using h)
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at h ⊢; dsimp only [restrictAnsAt] at h ⊢
        exact ⟨h.1, fun r => ih r (h.2 r)⟩
      · rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at h ⊢; dsimp only [restrictAnsAt] at h ⊢
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
        exact ⟨h.1, fun a => ih a.1 (h.2 a)⟩
      · rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at h ⊢; dsimp only [restrictAnsAt] at h ⊢
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
        exact ⟨h.1, fun a => ih a.1 (h.2 a)⟩

private theorem isQueryBoundP_restrictAnsAt_capInrChal_inr {ι₀ ιW : Type}
    {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bS₀ : S₀.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (fuel : ℕ) (oa : OracleComp (unifSpec + (S₀ + W_leaf)) Bool) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (capInrChal fuel oa))
      (fun q => liftPred (clsPredTwoSum 1) q = true) fuel := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp [capInrChal]
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · dsimp only [capInrChal]; simp [OracleComp.construct_query_bind, restrictAnsAt, liftPred, clsPredTwoSum]
        exact fun r => ih r fuel
      · dsimp only [capInrChal]; simp [OracleComp.construct_query_bind, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, liftPred, clsPredTwoSum]
        exact fun a _ => ih a fuel
      · cases fuel with
        | zero => simp [capInrChal]
        | succ fuel' =>
            dsimp only [capInrChal]; simp [OracleComp.construct_query_bind, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, liftPred, clsPredTwoSum]
            exact fun a _ => ih a fuel'

private theorem isQueryBoundP_bind_zero_left {ι : Type} {S : OracleSpec ι} {α β : Type}
    {P : S.Domain → Prop} [DecidablePred P]
    {X : OracleComp S α} {k : α → OracleComp S β} {m : ℕ}
    (hX : IsQueryBoundP X P 0) (hk : ∀ a, IsQueryBoundP (k a) P m) :
    IsQueryBoundP (X >>= k) P m := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind q mx ih =>
      obtain ⟨hPos, hNext⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hX
      have hNotP : ¬ P q := by
        rcases hPos with hnp | h1
        · exact hnp
        · omega
      rw [bind_assoc]
      refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl hNotP, fun r => ?_⟩
      simp only [hNotP, ↓reduceIte]
      exact ih r (by simpa [hNotP] using hNext r)

/-- Identity law for `foldSub` when `simPrim = (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim` and
`stepGame` caps `.inr wq` queries at `st` (returning `pure false` at `0`), matching `capInrChal st`. -/
private theorem foldSub_topChal_cap_eq {ι₀ ιW : Type} {S₀ : OracleSpec ι₀} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bS₀ : S₀.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (oa : OracleComp (unifSpec + (S₀ + W_leaf)) Bool) :
    ∀ st : ℕ,
      foldSub (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim
        (fun (wq : W_leaf.Domain) (st : ℕ) K_after =>
          match st with
          | 0 => pure false
          | st' + 1 =>
              (OracleSpec.query
                (spec := unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
                (.inr (.inr wq)) :
                OracleComp (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) _) >>=
                fun ansW =>
                  K_after ⟨ansW.1, (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2⟩ st')
        (fun b _ => pure b)
        (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) oa) st =
      simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (capInrChal st oa) := by
  let S_ans := unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
  let simP := (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim
  let stepG : (wq : W_leaf.Domain) → ℕ → (({ a : W_leaf.Range wq // ShortAnsAt W_leaf bChal wq a } → ℕ → OracleComp S_ans Bool) → OracleComp S_ans Bool) :=
    fun wq st K_after => match st with
      | 0 => pure false
      | st' + 1 =>
        (OracleSpec.query (spec := S_ans) (.inr (.inr wq)) : OracleComp S_ans _) >>= fun ansW =>
          K_after ⟨ansW.1, (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2⟩ st'
  let kh : Bool → ℕ → OracleComp S_ans Bool := fun b _ => pure b
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; rfl
  | query_bind q mx ih =>
      intro st; rcases q with u | (pq | wq)
      · dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact bind_congr fun r => ih r st
      · dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        change (simP pq >>= fun ans => foldSub simP stepG kh (simulateQ (restrictAnsAt (ansBudgetSum bS₀ bChal)) (mx ans.1)) st) = _
        dsimp only [simP, primEnv_l2Adv]; simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        exact bind_congr fun (ansW : S_ans.Range (.inr (.inl pq))) => ih ansW.1 st
      · cases st with
        | zero => dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_pure, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]; rfl
        | succ st' =>
            dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
            change (stepG wq (st' + 1) (fun ans s' => foldSub simP stepG kh (simulateQ (restrictAnsAt (ansBudgetSum bS₀ bChal)) (mx ans.1)) s')) = _
            dsimp only [stepG]; exact bind_congr fun (ansW : S_ans.Range (.inr (.inr wq))) => ih ansW.1 st'

/-- **`closeAdvSub`:** links any `TopPrologue` + `depth ≤ 8` `AdvSubWhere` family over `S₀ + W_leaf`
(handling BOTH `ambEnv_l2Adv` where `S₀ = Prim` AND `ambEnv_l3Adv` where `S₀ = Base + Prim`!)
into a single-hub `OracleWordRAM` computation `g : Unit → OracleComp (unifSpec + (S₀ + W_leaf)) Bool`
with **unconditional syntactic `IsQueryBoundP`** on `.inr (.inl _)` (`q_prim`) and `.inr (.inr _)`
(`q_chal`), `TargetRAMWithin (S₀ + W_leaf) w 0`, and `eqOnAnsAt` equivalence to
`prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ())` (no syntactic `q_chal` pre-bound
required on `sub`; `simPrimAdv_capInrChal_eq_of_isQueryBoundP` strips `capInrChal q_chal` after
`simPrimAdv` from semantic `IsQueryBoundP`!). -/
theorem closeAdvSub_prog_at15 {ι₀ ιP₀ : Type} {S₀ : OracleSpec ι₀} {Prim : OracleSpec ιP₀}
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {bPrim : Prim.Domain → ℕ} {bChal : W_leaf.Domain → ℕ}
    (AE : AmbEnv Prim bPrim S₀ bS₀ (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum)
    (hSimAmbEq : AE.simAmb = (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim)
    {Ctx : Type} {n_W nAns_W r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hLawW : LawfulBitCodec W_leaf.Domain)
    (hNE : ShortAnsNonemptyAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * slotWords)
    (hSlotAns : wordsFor w nAns_W ≤ slotWords)
    (hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w)
    (hFitQA : Fits w (n_W + nAns_W + 1))
    (prol : TopPrologue (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum
      Unit Ctx 0 r_A w slotWords depth initP0 false)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) → AdvSubWhere (G := W_leaf) AE bChal n_W (fun _ => True) Unit r_A w slotWords
      (initP0 o) depth)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (q_prim q_chal : ℕ)
    (hFitQPrim : Fits w q_prim) (hFitQChal : Fits w q_chal)
    (hCallersFit : skel.numCallers + prol.numCallers + 1 < 2 ^ 64)
    (hProgLenSmall : 535 + 2 * (skel.numCallers + prol.numCallers) +
      prol.codeLen + skel.codeLen < immCapC)
    (hProlNoChal : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (prol.comp ()))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0)
    (hQBPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (prol.comp () >>= fun o => (sub o).comp ()))
      (fun q => liftPred (clsPredTwoSum 0) q = true) q_prim) :
    let topCallerID := skel.numCallers + prol.numCallers
    let T_linked := 8 + prol.totalBudget +
      (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      500 * (515 + 2 * topCallerID) + 800
    let p := closeAdvSubProg AE.PE.midPrimHubPC prol skel q_prim q_chal
    let g : Unit → OracleComp (unifSpec + (S₀ + W_leaf)) Bool :=
      fun () => evalOracleRAM (spec := S₀ + W_leaf) w RAMMacros.none p false T_linked ()
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim ∧
    ramProgramBits p + (BitCodec.encode false).length ≤ D_linked ∧
    RAMPhaseHaltsStepAt (S₀ + W_leaf) w p T_linked (q_chal + q_prim) (15 * bankSz w)
      (ansBudgetSum bS₀ bChal) (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode ()) ∧
    eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
      (g ()) (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ())) := by
  intro topCallerID T_linked D_linked p g
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hBank4 := G_geom.bank_ge_four
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  let hubTailLen := 448 + 2 * (topCallerID + 1); let prolPC := 21 + hubTailLen
  let subBasePC := prolPC + prol.codeLen; let topQUpPC := subBasePC + skel.codeLen
  let topQRetPC := topQUpPC + 7; let topHDonePC := topQRetPC + 26; let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ [topQRetPC]
  have hDispLen : queryDispatchLen .twoSum = 13 := rfl
  have hRetLen : retTargets.length = topCallerID + 1 := by simp [retTargets, skel.hRetLen, prol.hRetLen, topCallerID]; omega
  let postBody :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC ++
    prol.mkCode prolPC (subBasePC + skel.entryOff) 21 abortPC ++
    skel.mkCode subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC ++
    topChalUpCode w slotWords topCallerID abortPC ++
    (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++ [ .jump (subBasePC + skel.qRetOff) ]) ++
    canonBoolHaltCode w slotWords topHDonePC ++ abortHaltCode w slotWords
  have hpEq : p = constBootHeader w q_prim q_chal 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ postBody := by
    dsimp only [p, closeAdvSubProg, postBody, topCallerID, hubTailLen, prolPC, subBasePC, topQUpPC, topQRetPC, topHDonePC, abortPC, retTargets]
    simp only [List.append_assoc]
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe21 : ∀ t, 21 ≤ t → tgtOK t := fun _ ht => validCapTarget_ge .twoSum ht
  have hEntryOffLe := skel.hEntryOff; have hQRetOffLe := skel.hQRetOff; have hMidOff := AE.PE.hMidHubOff 21
  have hGeProl : 21 ≤ prolPC := Nat.le_add_right 21 _
  have hGeSub : 21 ≤ subBasePC := le_trans hGeProl (Nat.le_add_right _ _)
  have hGeUp : 21 ≤ topQUpPC := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeRet : 21 ≤ topQRetPC := le_trans hGeUp (Nat.le_add_right _ _)
  have hGeHD : 21 ≤ topHDonePC := le_trans hGeRet (Nat.le_add_right _ _)
  have hGeAb : 21 ≤ abortPC := le_trans hGeHD (Nat.le_add_right _ _)
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK (bootPreBody w prolPC) :=
    bootPreBody_progAllowed w prolPC hGeProl
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK postBody := by
    dsimp only [postBody]; repeat' (with_reducible apply progAllowed_append)
    · exact primHubTailCode_progAllowed hrChain _ _ 8 21 retTargets abortPC (validCapTarget_8 .twoSum) (hTgtGe21 _ hGeAb)
        (fun t ht _ => hTgtGe21 t ht) fun t ht => by
          dsimp [retTargets] at ht; simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with (ht1 | ht2) | rfl
          · exact hTgtGe21 t (le_trans hGeSub (skel.hRetBounds subBasePC t ht1).1)
          · exact hTgtGe21 t (le_trans hGeProl (prol.hRetBounds prolPC t ht2).1)
          · exact hTgtGe21 _ hGeRet
    · exact prol.hProgAllowed prolPC (subBasePC + skel.entryOff) 21 abortPC
        (hTgtGe21 _ (le_trans hGeSub (Nat.le_add_right _ _))) (fun _ _ => hTgtGe21 _ (Nat.le_add_right 21 _))
        (hTgtGe21 _ hGeAb) (fun t ht _ => hTgtGe21 t (le_trans hGeProl ht))
    · exact skel.hProgAllowed subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC
        (hTgtGe21 _ hGeUp) (hTgtGe21 _ hGeHD) (hTgtGe21 _ hMidOff.1) (hTgtGe21 _ hGeAb) (fun t ht => hTgtGe21 t (le_trans hGeSub ht)) hTgtGe21
    · exact topChalUpCode_progAllowed w slotWords topCallerID abortPC (hTgtGe21 _ (by unfold hubLiftInrRawEntryPC; omega)) (hTgtGe21 _ hGeAb)
    · exact dropPrefixPackCode_progAllowed _ _ topQRetPC (fun t ht _ => hTgtGe21 t (le_trans hGeRet ht))
    · simp [ProgAllowed, InstrAllowed, hTgtGe21 (subBasePC + skel.qRetOff) (le_trans hGeSub (Nat.le_add_right _ _))]
    · exact canonBoolHaltCode_progAllowed w slotWords topHDonePC (hTgtGe21 _ (le_trans hGeHD (Nat.le_add_right _ _)))
    · exact abortHaltCode_progAllowed w slotWords
  have hAbortGe : 6 + (bootPreBody (r_A := r_A) w prolPC).length + queryDispatchLen .twoSum ≤ abortPC := by
    dsimp [bootPreBody_length, queryDispatchLen, abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega
  have hSynInl : IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim := by
    dsimp only [g]; rw [hpEq]; exact singleHub_isQueryBoundP_twoSum_inl S₀ W_leaf hw1 hAbortGe hPreAllow hPostAllow false ()
  have hSynInr : IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal := by
    dsimp only [g]; rw [hpEq]; exact singleHub_isQueryBoundP_twoSum_inr S₀ W_leaf hw1 hAbortGe hPreAllow hPostAllow false ()
  have hSynAll : IsQueryBoundP (g ()) (fun q => q.isRight = true) (q_chal + q_prim) :=
    isQueryBoundP_or_add (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hSynInr hSynInl
  have hpLen : p.length = 515 + 2 * topCallerID + prol.codeLen + skel.codeLen := by
    rw [hpEq]; dsimp only [postBody, bootPreBody, retTargets]
    simp only [List.length_append, constBootHeader_length, queryDispatchCode_length, hDispLen, primHubTailCode_length,
      skel.hRetLen, prol.hRetLen, prol.hCodeLen, skel.hCodeLen, topChalUpCode_length, dropPrefixPackCode_length,
      canonBoolHaltCode_length, abortHaltCode_length, List.length_cons, List.length_nil]
    dsimp only [topCallerID]; omega
  have hDescLe : ramProgramBits p + (BitCodec.encode false).length ≤ D_linked := by
    have hNfbReg := natFieldBits_linkRegs_rChain_le r_A
    have hNfbLen : natFieldBits p.length ≤ 392 :=
      le_trans (natFieldBits_le_of_lt_pow (show p.length < immCapC by rw [hpLen]; dsimp only [topCallerID]; omega)) (by decide)
    have hAllPC : abortPC + 15 < immCapC := by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen, topCallerID]; omega
    have sBoot := ramInstrBits_sum_le_of_progSmallC (constBootHeader_progSmallC (r_R := rChain) (r_A := r_A) (w := w) (cap0 := q_prim) (cap1 := q_chal) (cap2 := 0) (cap3 := 0) G_geom.hw_hi)
    have sPre := ramInstrBits_sum_le_of_progSmallC (bootPreBody_progSmallC (r_A := r_A) G_geom.hw_hi (by omega : prolPC < immCapC))
    have sDisp := ramInstrBits_sum_le_of_progSmallC (queryDispatchCode_progSmallC (n_q := 2 ^ w - 1) .twoSum (regALen (r_R := rChain) (r_A := r_A)) regOutLen abortPC 8 G_geom.hw_hi (regSmall_sys _) (regSmall_sys _) (by omega) (by unfold immCapC; decide))
    have sTail := ramInstrBits_sum_le_of_progSmallC (primHubTailCode_progSmallC (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC (G_geom.bank_lt_immCap (by decide)) (G_geom.bank_lt_immCap (by decide)) (by unfold immCapC; decide) (by unfold immCapC; decide) (by omega) (by rw [hRetLen]; exact hCallersFit) fun t ht => by
      dsimp [retTargets] at ht; simp only [List.mem_append, List.mem_singleton] at ht; rcases ht with (ht1 | ht2) | rfl
      · have := (skel.hRetBounds subBasePC t ht1).2; dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC] at hAllPC; omega
      · have := (prol.hRetBounds prolPC t ht2).2; dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC] at hAllPC; omega
      · dsimp [abortPC, topHDonePC] at hAllPC; omega)
    have sProl := prol.hInstrBits prolPC (subBasePC + skel.entryOff) 21 abortPC (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC] at hAllPC; omega) (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC] at hAllPC; omega) (by unfold immCapC; decide) (by omega)
    have sSkel := skel.hInstrBits subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC] at hAllPC; omega) (by dsimp [abortPC, topHDonePC, topQRetPC] at hAllPC; omega) (by dsimp [abortPC] at hAllPC; omega) (by unfold immCapC; omega) (by omega)
    have sUp := ramInstrBits_sum_le_of_progSmallC (topChalUpCode_progSmallC (r_A := r_A) G_geom (topCallerID := topCallerID) (abortPC := abortPC) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_of_lt_of_le hCallersFit (by unfold immCapC; norm_num))) (by omega))
    have sDrop := ramInstrBits_sum_le_of_progSmallC (progSmallC_append (p₁ := dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC) (p₂ := [ .jump (subBasePC + skel.qRetOff) ]) (dropPrefixPackCode_progSmallC (r_A := r_A) (G_geom.slot_lt_immCap (s := 28) (by decide)) (G_geom.slot_lt_immCap (s := 30) (by decide)) (by dsimp [abortPC, topHDonePC] at hAllPC; omega)) (by simp only [ProgSmallC, List.mem_singleton, forall_eq, InstrSmallC]; dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC] at hAllPC; omega))
    have sHalt := ramInstrBits_sum_le_of_progSmallC (canonBoolHaltCode_progSmallC (r_A := r_A) (basePC := topHDonePC) G_geom (by dsimp [abortPC] at hAllPC; omega))
    have sAb := ramInstrBits_sum_le_of_progSmallC (abortHaltCode_progSmallC (r_A := r_A) G_geom)
    dsimp only [bootPreBody] at sPre
    simp only [constBootHeader_length, queryDispatchCode_length, hDispLen, primHubTailCode_length, hRetLen, topChalUpCode_length, List.length_append, dropPrefixPackCode_length, List.length_cons, List.length_nil, canonBoolHaltCode_length, abortHaltCode_length] at sBoot sPre sDisp sTail sUp sDrop sHalt sAb
    have hMapEq : (p.map ramInstrBits).sum = ((constBootHeader w q_prim q_chal 0 0 ++ bootPreBody w prolPC ++ queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ postBody).map ramInstrBits).sum := by rw [hpEq]
    unfold ramProgramBits; rw [show (BitCodec.encode false).length = 1 from rfl, hMapEq]
    dsimp only [postBody, D_linked, topCallerID, bootPreBody] at sPre sTail sUp sDrop hRetLen ⊢
    simp only [List.map_append, List.sum_append] at sDrop ⊢; omega
  have hProgR := progAt_of_eq_zero (show p = constBootHeader w q_prim q_chal 0 0 ++ (bootPreBody w prolPC ++ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC ++ (prol.mkCode prolPC (subBasePC + skel.entryOff) 21 abortPC ++ (skel.mkCode subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC ++ (topChalUpCode w slotWords topCallerID abortPC ++ (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++ ([ .jump (subBasePC + skel.qRetOff) ] ++ (canonBoolHaltCode w slotWords topHDonePC ++ abortHaltCode w slotWords))))))))) by rw [hpEq]; dsimp only [postBody]; simp only [List.append_assoc])
  obtain ⟨hPBoot, hR1⟩ := progAt_split_off 6 hProgR (by simp only [constBootHeader_length])
  obtain ⟨hPPre, hR2⟩ := progAt_split_off 8 hR1 (by simp only [bootPreBody_length])
  obtain ⟨hPDisp, hR3⟩ := progAt_split_off 21 hR2 (by simp only [queryDispatchCode_length, hDispLen])
  obtain ⟨hPTail, hR4⟩ := progAt_split_off prolPC hR3 (by simp only [primHubTailCode_length, hRetLen]; rfl)
  obtain ⟨hPProl, hR5⟩ := progAt_split_off subBasePC hR4 (by simp only [prol.hCodeLen]; rfl)
  obtain ⟨hPSkel, hR6⟩ := progAt_split_off topQUpPC hR5 (by simp only [skel.hCodeLen]; rfl)
  obtain ⟨hPUp, hR7⟩ := progAt_split_off topQRetPC hR6 (by simp only [topChalUpCode_length]; rfl)
  obtain ⟨hPDrop, hR8⟩ := progAt_split_off (topQRetPC + 25) hR7 (by simp only [dropPrefixPackCode_length])
  obtain ⟨hPRetJmp, hR9⟩ := progAt_split_off topHDonePC hR8 (by simp only [List.length_singleton]; rfl)
  obtain ⟨hPHalt, hPAb⟩ := progAt_split_off abortPC hR9 (by simp only [canonBoolHaltCode_length]; rfl)
  have hMode : ModeSpec .twoSum (S₀ + W_leaf) w clsPredTwoSum := modeSpec_twoSum S₀ W_leaf hw1
  have H_hub : HubCtx hrChain w T_linked abortPC 8 .twoSum (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) retTargets abortPC p :=
    mkTopHubCtx G_geom (by decide) hPDisp hPTail (by rw [hRetLen]; exact lt_of_lt_of_le hCallersFit hPow64)
  let f : Unit → OracleComp (unifSpec + (S₀ + W_leaf)) Bool := fun () => prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ())
  have hMain : RAMPhaseHaltsStepAt (S₀ + W_leaf) w p T_linked (q_chal + q_prim) (15 * bankSz w) (ansBudgetSum bS₀ bChal) (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode ()) ∧
      eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (g ()) (f ()) := by
    obtain ⟨c₀, c_prol, hLoad, hsBoot, hGProl, hpcProl, hCap0P, hCap1P, hFR0, hFA0, hM0, hMIn, hMZero, hQ0, htProl⟩ :=
      bootHeaderAndPre_exec (spec := S₀ + W_leaf) (maxTime := T_linked) G_geom hPBoot hPPre hFitQPrim hFitQChal []
        (by simp; exact Nat.two_pow_pos w) (by rw [List.length_nil, wordsFor_zero]; omega) (by dsimp [T_linked]; omega)
    let Rel_noQ : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → Bool → Prop := fun o_L y =>
      ∃ (out : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (y' : Bool) (rem : List Bool),
        o_L = some (out, c_end) ∧ c_end.time ≤ T_linked ∧ (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
        BitCodec.decode (α := Bool) out = some (y', rem) ∧ y' = y
    let stepCost := topChalStepCost w topCallerID n_W nAns_W; let postReserve := q_chal * stepCost + 10
    have hCoupQB : CoupPureQB (liftPred (clsPredTwoSum 0)) (liftPred (clsPredTwoSum 1)) Rel_noQ q_prim q_chal
        (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (ramExec (spec := S₀ + W_leaf) w p T_linked c_prol))
        (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (prol.comp ()) >>=
          fun o => simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (capInrChal q_chal ((sub o).comp ()))) := by
      refine prol.exec hMode H_hub (by rw [skel.hRetLen, hProlCaller])
        (by rw [skel.hRetLen]; simp only [List.length_singleton]; exact lt_of_lt_of_le hCallersFit hPow64)
        hPProl Rel_noQ postReserve
        (fun o => simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (capInrChal q_chal ((sub o).comp ())))
        () rfl q_prim q_chal c_prol hGProl hpcProl hCap0P hCap1P hFR0 hFA0 hM0 hMIn hMZero hQ0 (by rw [htProl])
        (fun o cap0' cap1' c_next hGNext hInitB hpcN hCap0N hCap1N hCap1Eq _ hTimeN _ => ?_)
      obtain ⟨hNumEq, hRetEq, _, hEntEq, hQREq, hMkEq⟩ := hSkelMatch o; have hSubTB := hSubTime o
      let parentReserve : ℕ → ℕ := fun st => st * stepCost + 10
      let stepGame_top : (wq : W_leaf.Domain) → ℕ →
          (({ a : W_leaf.Range wq // ShortAnsAt W_leaf bChal wq a } → ℕ → OracleComp (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) Bool) →
            OracleComp (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) Bool) := fun wq st K_after =>
        match st with
        | 0 => pure false
        | st' + 1 =>
          (OracleSpec.query (spec := unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (.inr (.inr wq)) : OracleComp (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) _) >>=
            fun ansW => K_after ⟨ansW.1, (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2⟩ st'
      rw [← hCap1Eq, ← foldSub_topChal_cap_eq bS₀ bChal ((sub o).comp ()) cap1', ← hSimAmbEq]
      have H_sub : HubCtx hrChain w T_linked abortPC 8 .twoSum (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
          ((sub o).mkRetTargets subBasePC ++ (prol.mkRetTargets prolPC ++ [topQRetPC])) abortPC p := by
        rw [hRetEq, ← List.append_assoc]; exact H_hub
      refine (sub o).exec hMode H_sub (by rw [hNumEq, List.length_append, prol.hRetLen, List.length_singleton]; exact lt_of_lt_of_le hCallersFit hPow64)
        (hMkEq.symm ▸ hPSkel) Rel_noQ parentReserve (fun st c => c.data.regs (capReg 1) = st)
        (fun {st c₁ c₂} hInv hAbv _ => (hAbv (capReg 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by rw [AE.hPE_QB.hPrimCls0]; decide, rfl⟩))))).trans hInv)
        stepGame_top (fun b _ => pure b)
        (fun wq st cap0_u cap1_u bRem _ c_up K_after _ hWQLen hGUp hPInv hCap0U hCap1U hpcUp hOPUp hOLUp hUnpUp hTimeUp _ hResume => ?_)
        (fun b st cap0_d cap1_d _ c_done hGDone _ _ _ hpcDone hFitDone hIcoDone hDecDone hTimeDone _ => ?_)
        () cap1' cap0' cap1' c_next hGNext hInitB hCap1N hCap0N hCap1N (by rw [hpcN, hEntEq]) (by rw [hSubAIn0 o]; rfl)
        (by dsimp [parentReserve, postReserve] at hTimeN ⊢; rw [hCap1Eq]; omega)
      · cases cap1_u with
        | zero =>
            have hStEq : st = 0 := hPInv.symm.trans hCap1U; subst hStEq; intro _ _
            let c_ab := RAMCfg.mk abortPC c_up.data (c_up.time + 1) c_up.queries c_up.touched
            have hsBr : ramExec (spec := S₀ + W_leaf) w p T_linked c_up = ramExec (spec := S₀ + W_leaf) w p T_linked c_ab := by
              simpa [c_ab, hpcUp] using exec_branch_eq_true (spec := S₀ + W_leaf) c_up (by rw [hpcUp]; exact hPUp 0 (by simp))
                (by rw [hCap1U, hGUp.hZero]) (by dsimp [parentReserve] at hTimeUp; omega)
            obtain ⟨c_end, hsEnd, htEnd, _, hTcEnd, hDecEnd⟩ := abortHaltCode_exec_at15 (spec := S₀ + W_leaf) (maxTime := T_linked) G_geom hPAb
              c_ab rfl ⟨hGUp.hZero, hGUp.hOne, hGUp.hW, hGUp.hMemFits, hGUp.hTouched, hGUp.hCapsFit⟩ (by dsimp [c_ab, parentReserve] at hTimeUp ⊢; omega)
            rw [hsBr, hsEnd, simulateQ_pure]; dsimp only [stepGame_top]
            exact CoupPure.pure ⟨[false], c_end, false, [], rfl, by dsimp [c_ab] at htEnd; dsimp [parentReserve] at hTimeUp; omega, hTcEnd, hDecEnd, rfl⟩
        | succ cap1' =>
            have hStEq : st = cap1' + 1 := hPInv.symm.trans hCap1U; subst hStEq; intro hB0 hB1; dsimp only [stepGame_top] at hB0 hB1 ⊢
            obtain ⟨_, hNext1⟩ := isQueryBoundP_inr_step (spec := specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (liftPred (clsPredTwoSum 1)) (.inr wq) _ (cap1' + 1) hB1
            obtain ⟨_, hNext0⟩ := isQueryBoundP_inr_step (spec := specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (liftPred (clsPredTwoSum 0)) (.inr wq) _ cap0_u hB0
            simp only [show liftPred (clsPredTwoSum 1) (.inr (.inr wq : (S₀ + W_leaf).Domain)) = true from rfl, ↓reduceIte, Nat.add_sub_cancel] at hNext1
            simp only [show liftPred (clsPredTwoSum 0) (.inr (.inr wq : (S₀ + W_leaf).Domain)) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hNext0
            have hStepBudget : c_up.time + bRem + cap1' * stepCost + stepCost + 10 ≤ T_linked := by
              dsimp only [parentReserve] at hTimeUp; rw [Nat.add_mul, Nat.one_mul] at hTimeUp; omega
            let qLen := (BitCodec.encode wq).length
            have hUpSlotEnd : upGQSlot w slotWords depth + wordsFor w qLen ≤ 15 * bankSz w := by
              have hSW : wordsFor w qLen ≤ 2 * slotWords := le_trans (wordsFor_mono w (le_trans hWQLen (Nat.le_add_right _ _))) hSlotQA
              unfold upGQSlot slotBase; have h32 : (3 + 3 * depth + 2) * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul] at h32; omega
            let bUp : RAMProgram (linkRegs rChain r_A) :=
              [ .branch (.eq (capReg 1) regZero) abortPC, .copy regAPtr regOutPtr, .copy regALen regOutLen,
                .copy regTopQLen regOutLen, .const regAOut (topSlot28 w slotWords), .const (regHubCaller hrChain) topCallerID ]
            have hsUp := ramExec_straight_jump (spec := S₀ + W_leaf) (w := w) (maxTime := T_linked) (is := bUp) hPUp hpcUp
              ⟨by dsimp only [AutoLinkNativeRamExec.ramCondProp]; rw [hCap1U, hGUp.hZero]; omega,
               by unfold Fits topSlot28 slotBase; omega, lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) hCallersFit) hPow64, trivial⟩
              (by dsimp [bUp, stepCost, topChalStepCost] at hStepBudget ⊢; omega)
            let c_hub : RAMCfg (linkRegs rChain r_A) := ⟨hubLiftInrRawEntryPC 21, straightData bUp c_up.data, c_up.time + 7, c_up.queries, c_up.touched⟩
            have hsUp' : ramExec (spec := S₀ + W_leaf) w p T_linked c_up = ramExec (spec := S₀ + W_leaf) w p T_linked c_hub := by simpa [c_hub, bUp, straightTouched] using hsUp
            have hMemHub : c_hub.data.mem = c_up.data.mem := straightData_mem_of_no_store bUp c_up.data rfl
            have hFrHub : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regAPtr, regALen, regTopQLen, regAOut, regHubCaller hrChain] : List _) → c_hub.data.regs rg = c_up.data.regs rg :=
              fun rg hrg => straightData_regs_of_not_mem bUp c_up.data rg hrg
            have hGHub := globalStateInv_of_mem_eq hGUp hFrHub (by linker_not_mem) (by linker_not_mem) (by linker_not_mem) (fun _ => by linker_not_mem) hMemHub (Finset.Subset.refl _)
            have hCap1Hub : c_hub.data.regs (capReg 1) = cap1' + 1 := (hFrHub _ (by linker_not_mem)).trans hCap1U
            have hCap0Hub : c_hub.data.regs (capReg 0) = cap0_u := (hFrHub _ (by linker_not_mem)).trans hCap0U
            have hHubAP : c_hub.data.regs regAPtr = upGQSlot w slotWords depth := by dsimp only [c_hub, bUp, straightData]; linker_upd; exact hOPUp
            have hHubAL : c_hub.data.regs regALen = qLen := by dsimp only [c_hub, bUp, straightData]; linker_upd; exact hOLUp
            have hHubAO : c_hub.data.regs regAOut = topSlot28 w slotWords := by dsimp only [c_hub, bUp, straightData]; linker_upd
            have hHubHC : c_hub.data.regs (regHubCaller hrChain) = topCallerID := by dsimp only [c_hub, bUp, straightData]; linker_upd
            have hHubQL : c_hub.data.regs regTopQLen = qLen := by dsimp only [c_hub, bUp, straightData]; linker_upd; exact hOLUp
            have hCallerLt : topCallerID < retTargets.length := by rw [hRetLen]; omega
            have hRetTgtEq : retTargets[topCallerID]'hCallerLt = topQRetPC := by
              dsimp [retTargets]; rw [List.getElem_append_right (by simp [skel.hRetLen, prol.hRetLen, topCallerID])]
              simp [skel.hRetLen, prol.hRetLen, topCallerID]
            have hW1 : wordsFor w qLen ≤ wordsFor w n_W := wordsFor_mono w hWQLen
            obtain ⟨nextW, hSimW, hPropsW⟩ :=
              hubExec_liftInrRaw (Base := S₀) (Prim := W_leaf) (ansBudget := ansBudgetSum bS₀ bChal)
                hMode hCallerLt H_hub (clsL := 1) (by decide) (pq := wq) rfl c_hub rfl
                hGHub.hZero hGHub.hOne hGHub.hW hHubHC (by rw [hCap1Hub]; exact Nat.succ_pos _) (hGHub.hCapsFit 1)
                (by rw [hHubAL]; unfold Fits at hFitQA ⊢; omega) (by rw [hHubAP, hHubAL]; unfold Fits; omega)
                (by rw [hHubAL]; exact le_trans (wordsFor_mono w (by omega)) hBufQA)
                (Or.inr (by rw [hHubAP]; unfold hubBuf2Addr upGQSlot slotBase; omega)) hGHub.hMemFits
                (by rw [hMemHub, hHubAP, hHubAL, hUnpUp]; simpa using hLawW wq [])
                (fun ansW => by
                  have hSh := (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2; obtain ⟨ansB, hEncPair⟩ := hSigmaW wq ansW.1
                  have hAnsBLen : ansB.length ≤ nAns_W := by unfold ShortAnsAt at hSh; have := hAnsWLe wq hWQLen; rw [hEncPair, List.length_append] at hSh; omega
                  have hPairLen : (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q')).length ≤ n_W + nAns_W := by rw [hEncPair, List.length_append]; omega
                  have hPWords : (packBits w (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q'))).length ≤ wordsFor w (n_W + nAns_W) := by rw [packBits_length hw0]; exact wordsFor_mono w hPairLen
                  refine ⟨by unfold Fits at hFitQA ⊢; omega, le_trans (wordsFor_mono w (by omega)) hBufQA,
                    by rw [hHubAO]; unfold Fits topSlot28 slotBase; omega, Or.inr (by rw [hHubAO]; unfold hubBuf2Addr topSlot28 slotBase; omega),
                    by rw [hHubAL]; dsimp [c_hub]; dsimp [stepCost, topChalStepCost] at hStepBudget; omega⟩)
                (by rw [hHubAL]; dsimp [c_hub]; dsimp [stepCost, topChalStepCost] at hStepBudget; omega)
            rw [hsUp', hSimW]
            refine CoupPure.bind (CoupPure.refl (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (.inr (.inr wq))) : OracleComp _ _)) fun ansW ansW' hAnsEq => by
              subst ansW'; obtain ⟨hpcN, hOLN, _, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ := hPropsW ansW
              rw [hRetTgtEq] at hpcN
              have hSh := (shortAnsAt_sum_inr_iff bS₀ bChal wq ansW.1).1 ansW.2; obtain ⟨ansBits, hEncPair⟩ := hSigmaW wq ansW.1
              have hAnsBLen : ansBits.length ≤ bChal wq := by unfold ShortAnsAt at hSh; rw [hEncPair, List.length_append] at hSh; omega
              have hAnsBN := le_trans hAnsBLen (hAnsWLe wq hWQLen)
              have hPWords : (packBits w (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q'))).length ≤ wordsFor w (n_W + nAns_W) := by
                rw [packBits_length hw0, hEncPair, List.length_append]; exact wordsFor_mono w (by omega)
              have hGN : GlobalStateInv w (nextW ansW) :=
                { hZero := (hSavedN regZero (isHubSavedReg_regZero hrChain 1)).trans hGHub.hZero
                  hOne := (hSavedN regOne (isHubSavedReg_regOne hrChain 1)).trans hGHub.hOne
                  hW := (hSavedN regW (isHubSavedReg_regW hrChain 1)).trans hGHub.hW
                  hMemFits := hFitsN
                  hTouched := fun a ha => by
                    have ha' := hTcN ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'; unfold hubBuf2Addr at ha'
                    have hWQSlot := le_trans (wordsFor_mono w (by omega : qLen ≤ n_W + nAns_W)) hSlotQA
                    have hUpSlot : (3 + 3 * depth) * slotWords ≤ 27 * slotWords := Nat.mul_le_mul_right _ (by omega)
                    rcases ha' with (((rfl | hOld) | hIn) | hOut) | hHub
                    · rw [hHubAP]; unfold upGQSlot slotBase; omega
                    · exact hGHub.hTouched a hOld
                    · rw [hHubAP, hHubAL] at hIn; unfold upGQSlot slotBase at hIn; omega
                    · rw [hHubAO] at hOut; unfold topSlot28 slotBase at hOut; omega
                    · omega
                  hCapsFit := fun cls => by
                    by_cases hc : cls = 1
                    · subst hc; rw [hCapN]; have := hGHub.hCapsFit 1; unfold Fits at *; omega
                    · rw [hSavedN (capReg cls) (isHubSavedReg_otherCap hrChain hc)]; exact hGHub.hCapsFit cls }
              have hUnpT28 : unpackWords w (nextW ansW).data.mem (topSlot28 w slotWords) (qLen + ansBits.length) = BitCodec.encode wq ++ ansBits := by
                have hEqW := unpackWords_congr (mem₁ := (nextW ansW).data.mem) (mem₂ := writeWords c_hub.data.mem (topSlot28 w slotWords) (packBits w (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q')))) w (topSlot28 w slotWords) (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q')).length fun j hj => by
                  have hj' : j < (packBits w (BitCodec.encode (⟨wq, ansW.1⟩ : Σ q', W_leaf.Range q'))).length := by rwa [packBits_length hw0]
                  rw [writeWords_in _ _ _ j hj', ← hHubAO]; exact hInN j hj'
                have h2 := hEqW.trans (unpackWords_writeWords_packBits hw0 c_hub.data.mem (topSlot28 w slotWords) _)
                rwa [hEncPair, List.length_append] at h2
              have hWQA : wordsFor w ((BitCodec.encode wq).length + ansBits.length) ≤ 2 * slotWords := le_trans (wordsFor_mono w (by dsimp [qLen] at *; omega)) hSlotQA
              have hWAns := le_trans (wordsFor_mono w hAnsBN) hSlotAns
              obtain ⟨c_dr, hsDr, hGDr, hpcDr, hAPDr, hALDr, hUnpDr, hMemDr, hqDr, htDr, hFrDr⟩ :=
                dropPrefixPackCode_exec (spec := S₀ + W_leaf) (maxTime := T_linked) hw1 hPDrop (BitCodec.encode wq) ansBits (nextW ansW) hpcN hGN
                  ((hSavedN regTopQLen (isHubSavedReg_topF 1 112 (by decide) (by decide))).trans hHubQL)
                  (by rw [hOLN, hEncPair, List.length_append]) hUnpT28 (by unfold Fits at hFitQA ⊢; dsimp [qLen] at *; omega)
                  (Or.inl (by unfold topSlot28 topSlot30 slotBase; omega)) (by unfold topSlot28 slotBase; omega) (by unfold topSlot30 slotBase; omega) hPow
                  (by rw [hHubAL] at htN; dsimp [c_hub] at htN; dsimp [stepCost, topChalStepCost] at hStepBudget; omega)
              let cRet := RAMCfg.mk (subBasePC + (sub o).qRetOff) c_dr.data (c_dr.time + 1) c_dr.queries c_dr.touched
              have hsJ : ramExec (spec := S₀ + W_leaf) w p T_linked c_dr = ramExec (spec := S₀ + W_leaf) w p T_linked cRet := by
                have hpJ : p[topQRetPC + 25]? = some (.jump (subBasePC + (sub o).qRetOff)) := by have h0 := hPRetJmp 0 (by simp); rw [Nat.add_zero] at h0; simpa [hQREq] using h0
                simpa [cRet, hpcDr] using exec_jump (spec := S₀ + W_leaf) c_dr (by rw [hpcDr]; exact hpJ)
                  (by rw [hHubAL] at htN; dsimp [c_hub] at htN; dsimp [stepCost, topChalStepCost] at hStepBudget; omega)
              have hCap1Ret : cRet.data.regs (capReg 1) = cap1' := by change c_dr.data.regs (capReg 1) = _; rw [hFrDr _ (by linker_not_mem), hCapN, hCap1Hub, Nat.add_sub_cancel]
              rw [hsDr, hsJ]
              exact hResume ⟨ansW.1, hSh⟩ ansBits cap1' cap0_u cap1' 1 cRet hEncPair hAnsBLen ⟨hGDr.hZero, hGDr.hOne, hGDr.hW, hGDr.hMemFits, hGDr.hTouched, hGDr.hCapsFit⟩
                hCap1Ret (by change c_dr.data.regs (capReg 0) = _; rw [hFrDr _ (by linker_not_mem), hSavedN (capReg 0) (isHubSavedReg_otherCap hrChain (by decide)), hCap0Hub])
                hCap1Ret rfl hALDr (by rw [hAPDr]; exact hUnpDr)
                (by rw [hAPDr]; unfold topSlot30 slotBase; have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega); omega)
                (Or.inr ⟨by rw [hAPDr]; unfold topSlot30 slotBase; have : (4 + 3 * depth) * slotWords ≤ 30 * slotWords := Nat.mul_le_mul_right _ (by omega); omega, by rw [hAPDr]; unfold topSlot30 slotBase; omega⟩)
                (fun rg hSB => by change c_dr.data.regs rg = _; rw [hFrDr rg (by linker_savedB_not_mem hd, hSB), hSavedN rg (isHubSavedReg_of_isSavedBelow 1 hSB), hFrHub rg (by linker_savedB_not_mem hd, hSB)])
                (fun addr hSMB => by
                  have hLt27 := isSavedMemBelow_not_highSlot hd hSMB; change c_dr.data.mem addr = _
                  rw [hMemDr addr (Or.inl (by unfold topSlot30 slotBase at *; have : (3 + 3 * depth) * slotWords ≤ 30 * slotWords := Nat.mul_le_mul_right _ (by omega); omega)),
                    hOutN addr (isSavedMemBelow_not_hub hd hSMB) (Or.inl (by rw [hHubAO]; unfold topSlot28 slotBase at *; have : (3 + 3 * depth) * slotWords ≤ 28 * slotWords := Nat.mul_le_mul_right _ (by omega); omega))]
                  exact congrFun hMemHub addr)
                (by dsimp [cRet, parentReserve, stepCost, topChalStepCost]; rw [hHubAL] at htN; dsimp [c_hub] at htN; dsimp [stepCost, topChalStepCost] at hStepBudget; omega)
                (by dsimp [cRet]; rw [hqDr, hqN]) (hNext0 ansW) (hNext1 ansW)
      · obtain ⟨c_end, hsEnd, htEnd, _, hTcEnd, hDecEnd⟩ :=
          canonBoolHaltCode_exec_at15 (spec := S₀ + W_leaf) (maxTime := T_linked) G_geom hPHalt b c_done hpcDone hGDone hFitDone
            (fun x hx => lt_of_lt_of_le (hIcoDone x hx) (Nat.mul_le_mul_right _ (by omega))) hDecDone (by dsimp [parentReserve] at hTimeDone; omega)
        rw [hsEnd, simulateQ_pure]; exact CoupPureQB.pure ⟨[b], c_end, b, [], rfl, by dsimp [parentReserve] at hTimeDone; omega, hTcEnd, hDecEnd, rfl⟩
    have hSem0 := isQueryBoundP_bind_capInrChal_inl (fuel := q_chal) bS₀ bChal (prol.comp ()) (fun o => (sub o).comp ()) hQBPrim
    have hSem1 : IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (f ())) (fun q => liftPred (clsPredTwoSum 1) q = true) q_chal := by
      dsimp only [f]; rw [simulateQ_bind]
      exact isQueryBoundP_bind_zero_left hProlNoChal (fun o => isQueryBoundP_restrictAnsAt_capInrChal_inr bS₀ bChal q_chal ((sub o).comp ()))
    rw [simulateQ_bind] at hSem0 hSem1
    exact halts_and_eqOnAnsAt_of_coup_noQ_at15 (S₀ + W_leaf) hNE p false f () hLoad hSynAll
      (by rw [hsBoot]; dsimp only [f]; rw [simulateQ_bind]; exact hCoupQB hSem0 hSem1)
  exact ⟨hSynInr, hSynInl, hDescLe, hMain.1, hMain.2⟩




theorem closeAdvSub {ι₀ ιP₀ : Type} {S₀ : OracleSpec ι₀} {Prim : OracleSpec ιP₀}
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {bPrim : Prim.Domain → ℕ} {bChal : W_leaf.Domain → ℕ}
    (AE : AmbEnv Prim bPrim S₀ bS₀ (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum)
    (hSimAmbEq : AE.simAmb = (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim)
    {Ctx : Type} {n_W nAns_W r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hLawW : LawfulBitCodec W_leaf.Domain)
    (hNE : ShortAnsNonemptyAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * slotWords)
    (hSlotAns : wordsFor w nAns_W ≤ slotWords)
    (hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w)
    (hFitQA : Fits w (n_W + nAns_W + 1))
    (prol : TopPrologue (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum
      Unit Ctx 0 r_A w slotWords depth initP0 false)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) → AdvSubWhere (G := W_leaf) AE bChal n_W (fun _ => True) Unit r_A w slotWords
      (initP0 o) depth)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (q_prim q_chal : ℕ)
    (hFitQPrim : Fits w q_prim) (hFitQChal : Fits w q_chal)
    (hCallersFit : skel.numCallers + prol.numCallers + 1 < 2 ^ 64)
    (hProgLenSmall : 535 + 2 * (skel.numCallers + prol.numCallers) +
      prol.codeLen + skel.codeLen < immCapC)
    (hProlNoChal : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (prol.comp ()))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0)
    (hQBPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (prol.comp () >>= fun o => (sub o).comp ()))
      (fun q => liftPred (clsPredTwoSum 0) q = true) q_prim) :
    let topCallerID := skel.numCallers + prol.numCallers
    let T_linked := 8 + prol.totalBudget +
      (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      500 * (515 + 2 * topCallerID) + 800
    ∃ g : Unit → OracleComp (unifSpec + (S₀ + W_leaf)) Bool,
      IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal ∧
      IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim ∧
      TargetRAMWithin (S₀ + W_leaf) w 0 (ansBudgetSum bS₀ bChal) T_linked (q_chal + q_prim)
        D_linked g ∧
      eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
        (g ()) (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ())) := by
  intro topCallerID T_linked D_linked
  obtain ⟨hInr, hInl, hDesc, hHalt, hEq⟩ :=
    closeAdvSub_prog_at15 AE hSimAmbEq G_geom hd hLawW hNE hSigmaW hAnsWLe
      hSlotQA hSlotAns hBufQA hFitQA prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      q_prim q_chal hFitQPrim hFitQChal hCallersFit hProgLenSmall hProlNoChal hQBPrim
  refine ⟨_, hInr, hInl,
    ⟨15 * bankSz w, linkRegs rChain r_A, closeAdvSubProg AE.PE.midPrimHubPC prol skel q_prim q_chal,
      false, hDesc, fun () _ => ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) hHalt, rfl⟩⟩,
    hEq⟩

end TopChallengerCloser

/-! ## §4. Top-Level PRG Distinguisher Closers (`CoinTopEnv`, `closeCoin1`, `closeCoin2`) -/

section CoinDistinguisherCloser

/-- Top-level `CapMode.one` environment for closing outer `Prim`-only distinguishers (`closeCoin1`,
`closeCoin2`) over either `S₀ = Prim` (`coinTopEnv_l2`) or `S₀ = Base + Prim` (`coinTopEnv_l3`). -/
structure CoinTopEnv {ιP ι₀ : Type}
    (Prim : OracleSpec ιP) (bPrim : Prim.Domain → ℕ)
    (S₀ : OracleSpec ι₀) (bS₀ : S₀.Domain → ℕ)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)] where
  AE : AmbEnv Prim bPrim S₀ bS₀ S₀ bS₀ .one clsPredOne
  hSimAmbEq : AE.simAmb = (primEnv_l2Coin S₀ bS₀).simPrim
  hLiftSupp : AmbEnvLiftSupp AE
  rawPrimHubPC : ℕ → ℕ
  hRawHubOff : ∀ afterDPC, afterDPC ≤ rawPrimHubPC afterDPC ∧ rawPrimHubPC afterDPC ≤ afterDPC + 447
  liftCoin : ∀ {α : Type}, OracleComp (unifSpec + Prim) α → OracleComp (unifSpec + S₀) α
  restrict_liftCoin_eq : ∀ {α : Type} (X : OracleComp (unifSpec + Prim) α),
    simulateQ (restrictAnsAt (spec := S₀) bS₀) (liftCoin X) =
      simulateQ
        (fun q : (unifSpec + specAnsAt Prim bPrim).Domain =>
          match q with
          | .inl u =>
              (OracleSpec.query (spec := unifSpec + specAnsAt S₀ bS₀) (.inl u) :
                OracleComp (unifSpec + specAnsAt S₀ bS₀) (unifSpec.Range u))
          | .inr pq => AE.PE.simPrim pq)
        (simulateQ (restrictAnsAt (spec := Prim) bPrim) X)
  exec_rawPrim : ∀ {r_A w slotWords maxTime abortPC dPC faultPC callerID : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (_G_geom : BankGeom w slotWords)
    (_hMode : ModeSpec .one S₀ w clsPredOne)
    (_hCaller : callerID < retTargets.length)
    (_H : HubCtx hrChain w maxTime abortPC dPC .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (pq : Prim.Domain) (rem : List Bool)
    (c : RAMCfg (linkRegs rChain r_A)),
    GlobalStateInv w c →
    c.pc = rawPrimHubPC (dPC + queryDispatchLen .one) →
    c.data.regs (regHubCaller hrChain) = callerID →
    0 < c.data.regs (capReg 0) →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w →
    Fits w (c.data.regs regALen + 1) →
    wordsFor w (c.data.regs regALen + 1) ≤ bankSz w →
    BitCodec.decode (α := Prim.Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (pq, rem) →
    (∀ a : { x : Prim.Range pq // ShortAnsAt Prim bPrim pq x },
      let bits := BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')
      Fits w (bits.length + 1) ∧
      wordsFor w (bits.length + 1) ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w bits).length ≤ 12 * bankSz w ∧
      c.time + 150 + 2 * (callerID + 1) +
        34 * wordsFor w (c.data.regs regALen) + 34 * (packBits w bits).length ≤ maxTime) →
    c.time + 150 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) ≤ maxTime →
    ∃ next : { x : Prim.Range pq // ShortAnsAt Prim bPrim pq x } → RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w p maxTime c) =
        (AE.PE.simPrim pq >>= fun a =>
          simulateQ (restrictAnsAt (spec := S₀) bS₀)
            (ramExec (spec := S₀) w p maxTime (next a))) ∧
      ∀ a,
        GlobalStateInv w (next a) ∧
        (next a).pc = retTargets[callerID]'_hCaller ∧
        (next a).data.regs regOutLen =
          (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')).length ∧
        (next a).data.regs regAOut = c.data.regs regAOut ∧
        (next a).data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg, IsHubSavedReg hrChain 0 rg → (next a).data.regs rg = c.data.regs rg) ∧
        (∀ j : ℕ, (hj : j < (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length) →
          (next a).data.mem (c.data.regs regAOut + j) =
            (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')))[j]) ∧
        (∀ addr, (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
          (addr < c.data.regs regAOut ∨
            c.data.regs regAOut +
              (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length ≤ addr) →
          (next a).data.mem addr = c.data.mem addr) ∧
        (next a).queries = c.queries + 1 ∧
        (next a).time ≤ c.time + 150 + 2 * (callerID + 1) +
          34 * wordsFor w (c.data.regs regALen) +
          34 * (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length

/-- L2 `CoinTopEnv` (`S₀ = Prim`, raw `Prim` queries routed via `hubPassEntryPC`). -/
@[expose] def coinTopEnv_l2 {ιP : Type} (Prim : OracleSpec ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) :
    CoinTopEnv Prim bPrim Prim bPrim where
  AE := ambEnv_l2Coin Prim bPrim
  hSimAmbEq := rfl
  hLiftSupp := ambEnvLiftSupp_l2Coin Prim bPrim
  rawPrimHubPC := hubPassEntryPC
  hRawHubOff afterDPC := by unfold hubPassEntryPC; omega
  liftCoin X := X
  restrict_liftCoin_eq X := by
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | pq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          exact bind_congr fun r => ih r
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
          dsimp only [ambEnv_l2Coin, primEnv_l2Coin]
          exact bind_congr fun a => ih a.1
  exec_rawPrim := by
    intro r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit1 _ hDec hAns hTimePre
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    obtain ⟨next, hSim, hProps⟩ :=
      hubExec_pass (spec := Prim) (ansBudget := bPrim) hMode hCaller H (clsL := 0) (by decide)
        (q := pq) (rem := rem) rfl c
        hpc hGInv.hZero hGInv.hOne hHC hCapPos (hGInv.hCapsFit 0)
        (by unfold Fits at hLenFit1 ⊢; omega)
        (by unfold Fits; omega)
        hGInv.hMemFits hDec
        (fun a => ⟨by have := (hAns a).1; unfold Fits at *; omega,
          by have := (hAns a).2.2.1; unfold Fits; omega,
          by have := (hAns a).2.2.2; omega⟩)
        (by omega)
    refine ⟨next, hSim, fun a => ?_⟩
    obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ := hProps a
    have hGN : GlobalStateInv w (next a) :=
      globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN hInBank (hAns a).2.2.1 hTcN
    exact ⟨hGN, hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hqN, by omega⟩

/-- L3/Main `CoinTopEnv` (`S₀ = Base + Prim`, raw `Prim` queries lifted via `hubLiftInrRawEntryPC`). -/
@[expose] def coinTopEnv_l3 {ιB ιP : Type} (Base : OracleSpec ιB) (Prim : OracleSpec ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    CoinTopEnv Prim bPrim (Base + Prim) (ansBudgetSum bBase bPrim) where
  AE := ambEnv_l3Coin Base Prim bBase bPrim
  hSimAmbEq := rfl
  hLiftSupp := ambEnvLiftSupp_l3Coin Base Prim bBase bPrim
  rawPrimHubPC := hubLiftInrRawEntryPC
  hRawHubOff afterDPC := by unfold hubLiftInrRawEntryPC; omega
  liftCoin X := simulateQ (liftPrimInrCoin Base Prim) X
  restrict_liftCoin_eq X := by
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | pq
        · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, restrictAnsAt]
          exact bind_congr fun r => ih r
        · simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
          dsimp only [ambEnv_l3Coin, primEnv_l3Coin]
          simp only [map_eq_bind_pure_comp, Function.comp_def]
          exact bind_congr fun (a : { x : (Base + Prim).Range (.inr pq) //
            ShortAnsAt (Base + Prim) (ansBudgetSum bBase bPrim) (.inr pq) x }) => ih a.1
  exec_rawPrim := by
    intro r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit1 hInBuf1 hDec hAns
      hTimePre
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    obtain ⟨next, hSim, hProps⟩ :=
      hubExec_liftInrRaw (Base := Base) (Prim := Prim) (ansBudget := ansBudgetSum bBase bPrim)
        hMode hCaller H (clsL := 0) (by decide) (pq := pq) (rem := rem) rfl c hpc
        hGInv.hZero hGInv.hOne hGInv.hW hHC hCapPos (hGInv.hCapsFit 0)
        hLenFit1 (by unfold Fits; omega) hInBuf1
        (Or.inl (by unfold hubBuf1Addr; omega)) hGInv.hMemFits hDec
        (fun ans => by
          have hSh : ShortAnsAt Prim bPrim pq ans.1 :=
            (shortAnsAt_sum_inr_iff bBase bPrim pq ans.1).1 ans.2
          obtain ⟨hF, hB, hAO, hT⟩ := hAns ⟨ans.1, hSh⟩
          exact ⟨hF, hB, by dsimp only at hAO ⊢; unfold Fits; omega,
            Or.inl (by dsimp only at hAO ⊢; unfold hubBuf1Addr; omega),
            by dsimp only at hT ⊢; omega⟩)
        (by omega)
    let liftAns : { x : Prim.Range pq // ShortAnsAt Prim bPrim pq x } →
        { x : (Base + Prim).Range (.inr pq) //
          ShortAnsAt (Base + Prim) (ansBudgetSum bBase bPrim) (.inr pq) x } :=
      fun a => ⟨a.1, (shortAnsAt_sum_inr_iff bBase bPrim pq a.1).2 a.2⟩
    refine ⟨fun a => next (liftAns a), ?_, fun a => ?_⟩
    · rw [hSim]
      dsimp only [ambEnv_l3Coin, primEnv_l3Coin]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      refine bind_congr fun ans => ?_
      have hEq : liftAns ⟨ans.1, (shortAnsAt_sum_inr_iff bBase bPrim pq ans.1).1 ans.2⟩ = ans :=
        Subtype.ext rfl
      rw [hEq]
    · obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ :=
        hProps (liftAns a)
      have hGN : GlobalStateInv w (next (liftAns a)) :=
        globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN hInBank (hAns a).2.2.1 hTcN
      refine ⟨hGN, hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hqN, ?_⟩
      dsimp only
      change (next (liftAns a)).time ≤ c.time + 67 + 2 * (callerID + 1) +
        12 * wordsFor w (c.data.regs regALen) +
        12 * (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length at htN
      omega

/-- Split primitive-query budget for a `Prim`-only transducer phase (`qPrim` calls at base word
allowance `bPrimWords` plus optional aggregate `wPrimExtra` excess words). -/
structure CoinPhaseQSpec where
  qPrim : ℕ
  bPrimWords : ℕ
  wPrimExtra : ℕ := 0

/-- Tree-inductive `Prim` query-word accounting on `unifSpec + specAnsAt Prim bPrim`. -/
@[expose] def CoinQWithin {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (w : ℕ) (bPrim : Prim.Domain → ℕ) (bPrimWords : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + specAnsAt Prim bPrim) α) : ℕ → ℕ → Prop :=
  OracleComp.construct
    (C := fun _ => ℕ → ℕ → Prop)
    (fun _ _ _ => True)
    (fun q _ rec qP wEx =>
      match q with
      | .inl _ => ∀ v, rec v qP wEx
      | .inr pq =>
          let cw := primCallWords w bPrim pq
          1 ≤ qP ∧ cw ≤ bPrimWords + wEx ∧
            ∀ a, rec a (qP - 1) (wEx - (cw - bPrimWords)))
    oa

/-- Per-phase `CoinQWithin` certificate on `evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀`. -/
@[expose] def CoinPhaseQBound {ιP : Type} (Prim : OracleSpec ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r₀ : ℕ} (w : ℕ) (bPrim : Prim.Domain → ℕ) (p₀ : RAMProgram r₀) (T₀ : ℕ)
    (qs : CoinPhaseQSpec) (snap : RAMSnapshot r₀) (bs : List Bool) : Prop :=
  CoinQWithin w bPrim qs.bPrimWords
    (simulateQ (restrictAnsAt (spec := Prim) bPrim)
      (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs))
    qs.qPrim qs.wPrimExtra

theorem coinQWithin_of_bind_pure {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ} {α β : Type}
    {t : OracleComp (unifSpec + specAnsAt Prim bPrim) α}
    {g : α → β} {qP wEx : ℕ}
    (h : CoinQWithin w bPrim bPrimWords (t >>= fun x => pure (g x)) qP wEx) :
    CoinQWithin w bPrim bPrimWords t qP wEx := by
  induction t using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => trivial
  | query_bind q mx ih =>
      rw [bind_assoc] at h
      simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
      rcases q with u | pq
      · exact fun v => ih v (h v)
      · exact ⟨h.1, h.2.1, fun a => ih a (h.2.2 a)⟩

/-- Linked step cost of a `Prim`-only phase `(T₀, qs)` at `totalCallers` (`3 * T₀` non-query slope). -/
@[expose] def coinPhaseCost (w totalCallers T₀ : ℕ) (qs : CoinPhaseQSpec) : ℕ :=
  3 * T₀ +
    qs.qPrim * (36 * qs.bPrimWords + 2 * w + 2 * (totalCallers + 1) + 200) +
    36 * qs.wPrimExtra +
    20

private theorem coinQWithin_query_inl {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ} {α : Type}
    (u : ℕ)
    (k : unifSpec.Range u → OracleComp (unifSpec + specAnsAt Prim bPrim) α)
    {qP wEx : ℕ}
    (h : CoinQWithin w bPrim bPrimWords
      ((OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inl u) :
        OracleComp (unifSpec + specAnsAt Prim bPrim) (unifSpec.Range u)) >>= k) qP wEx) :
    ∀ v, CoinQWithin w bPrim bPrimWords (k v) qP wEx := by
  change CoinQWithin w bPrim bPrimWords
    (liftM ((unifSpec + specAnsAt Prim bPrim).query (.inl u)) >>= k) qP wEx at h
  simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
  exact fun v => h v

private theorem coinQWithin_query_inr {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {w bPrimWords : ℕ} {bPrim : Prim.Domain → ℕ} {α : Type}
    (pq : Prim.Domain)
    (k : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
      OracleComp (unifSpec + specAnsAt Prim bPrim) α)
    {qP wEx : ℕ}
    (h : CoinQWithin w bPrim bPrimWords
      ((OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inr pq) :
        OracleComp (unifSpec + specAnsAt Prim bPrim) _) >>= k) qP wEx) :
    let cw := primCallWords w bPrim pq
    1 ≤ qP ∧ cw ≤ bPrimWords + wEx ∧
      ∀ a, CoinQWithin w bPrim bPrimWords (k a) (qP - 1) (wEx - (cw - bPrimWords)) := by
  change CoinQWithin w bPrim bPrimWords
    (liftM ((unifSpec + specAnsAt Prim bPrim).query (.inr pq)) >>= k) qP wEx at h
  simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
  exact ⟨h.1, h.2.1, fun a => h.2.2 a⟩

private theorem relocCoin_exec_qb {ιP ι₀ : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    {r₀ r_A : ℕ} {β : Type}
    (emb : Fin r₀ → Fin rChain) (hInj : Function.Injective emb)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {w bPrimWords T₀ Q₀ Sp₀ maxTime : ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {p : RAMProgram (linkRegs rChain r_A)}
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt S₀ bS₀)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → RAMCfg (linkRegs rChain r_A) → Prop)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (K_cont : List Bool → RAMCfg r₀ → OracleComp (unifSpec + specAnsAt S₀ bS₀) β)
    (K_none : OracleComp (unifSpec + specAnsAt S₀ bS₀) β)
    (hw : 1 ≤ w)
    (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hProg : ProgAt p basePC
      (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hInvStep : ∀ {tRem₁ tRem₂ qP wEx cap0 : ℕ} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem₁ qP wEx cap0 c₁ →
      tRem₂ + 1 ≤ tRem₁ →
      c₂.time ≤ c₁.time + 3 →
      c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (emb i)) → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c₂.data.mem addr = c₁.data.mem addr) →
      Inv_ext tRem₂ qP wEx cap0 c₂)
    (hTimeBudget : ∀ {tRem qP wEx cap0 : ℕ} {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem qP wEx cap0 c_L → c_L.time + 16 ≤ maxTime)
    (hQuery : ∀ (qP wEx cap0 : ℕ) (c₀ : RAMCfg r₀) (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (_hk : k < (advQuerySitesAux 0 p₀).length)
        (pq : Prim.Domain) (rem : List Bool)
        (K_after : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
          OracleComp (unifSpec + specAnsAt S₀ bS₀) β),
      let dispPC := relocCallDispPC basePC p₀
      let cw := primCallWords w bPrim pq
      RAMDataFits w c₀.data →
      1 ≤ qP →
      cw ≤ bPrimWords + wEx →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      BitCodec.decode (α := Prim.Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (pq, rem) →
      (∀ ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a },
        let bits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q', Prim.Range q')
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
        Inv_ext (T₀ - c₀.time) qP wEx cap0 c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧
        c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
          (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q', Prim.Range q')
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
          Inv_ext (T₀ - tNext) (qP - 1) (wEx - (cw - bPrimWords)) (cap0 - 1) c_L') →
        CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1))
          Rel_final (cap0 - 1) 0
          (simulateQ (restrictAnsAt (spec := S₀) bS₀)
            (ramExec (spec := S₀) w p maxTime c_d))
          (K_after ans)) →
      CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1))
        Rel_final cap0 0
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ramExec (spec := S₀) w p maxTime c_q))
        (simPrim pq >>= K_after))
    (hExit : ∀ (qP wEx cap0 : ℕ) (out₀ : List Bool) (c₀_end : RAMCfg r₀)
        (c_pre c_ex : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w c₀_end.data →
      c₀_end.time ≤ T₀ ∧ c₀_end.queries ≤ Q₀ →
      Fits w out₀.length ∧ post₀ out₀ ⟨c₀_end.data, c₀_end.touched⟩ →
      (∃ tRem, Inv_ext tRem qP wEx cap0 c_pre ∧ 1 ≤ tRem) →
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
      CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1))
        Rel_final cap0 0
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ramExec (spec := S₀) w p maxTime c_ex))
        (K_cont out₀ c₀_end)) :
    let simP_top : QueryImpl (unifSpec + specAnsAt Prim bPrim)
        (OracleComp (unifSpec + specAnsAt S₀ bS₀)) :=
      fun q => match q with
        | .inl u => (OracleSpec.query (spec := unifSpec + specAnsAt S₀ bS₀) (.inl u) :
            OracleComp (unifSpec + specAnsAt S₀ bS₀) (unifSpec.Range u))
        | .inr pq => simPrim pq
    ∀ {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs rChain r_A)}
      {qP wEx cap0 : ℕ},
      RAMDataFits w c₀.data →
      ramRunHaltsAt Prim w p₀ T₀ Q₀ Sp₀ bPrim (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      ramCanonQueriesWhere Prim w qBufOK p₀ T₀ bPrim fuel c₀ →
      CoinQWithin w bPrim bPrimWords
        (simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramExec (spec := Prim) w p₀ T₀ c₀))
        qP wEx →
      c_L.pc = basePC + callOff p₀ c₀.pc →
      c_L.data.regs regZero = 0 →
      (∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext (T₀ - c₀.time) qP wEx cap0 c_L →
      CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1))
        Rel_final cap0 0
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ramExec (spec := S₀) w p maxTime c_L))
        (simulateQ simP_top
          (simulateQ (restrictAnsAt (spec := Prim) bPrim)
            (ramExec (spec := Prim) w p₀ T₀ c₀)) >>=
          fun o₀ => match o₀ with
            | some (out₀, c₀_end) => K_cont out₀ c₀_end
            | none => K_none) := by
  intro simP_top fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c₀ c_L qP wEx cap0 hFits₀ hH hCanon hQSp hpcL hZero hRegs hMem hInv
      have hc₀T : c₀.time ≤ T₀ := hH.1; have hc₀Q : c₀.queries ≤ Q₀ := hH.2.1; have hTB := hTimeBudget hInv
      obtain ⟨hCanonHere, hCanonNext⟩ := hCanon
      rcases relocCall_step_classify Prim S₀ emb hInj (maxTime_L := maxTime) (by omega) hEndBank hBankFit hBankSzFit hProg hH hpcL hZero hRegs hMem with
        ⟨c₀', hSW, hH', hts, _, hStepL⟩ | ⟨d, s, c₀_next, hp₀, _, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, pq, rem, hp₀, ⟨hk, hSite⟩, _, hPreT, hFitIn₀, hIcoIn, hDec, hAns₀, hStubL⟩ |
        ⟨ptr, len, outBits, c₀', hp₀, hSW, hts, hPreT, hFitH, _, hPost, hStubL⟩
      · obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', hqL', hTcL'⟩ := hStepL (by omega)
        have hc₀T_lt : c₀.time < T₀ := by cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; omega
        have hEx₀ : ramExec (spec := Prim) w p₀ T₀ c₀ = ramExec (spec := Prim) w p₀ T₀ c₀' := by rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW, pure_bind]
        rw [hEx₀] at hQSp ⊢; rw [hExL]
        exact ih (ramDataFits_of_stepWithin_gen hFits₀ (by rw [hSW]; simp)) hH' (hCanonNext (.next c₀') (by rw [hSW]; simp [supportAnsAt])) hQSp hpcL'
          ((hFrR regZero (by linker_ne) fun _ => sysReg_ne_fR 0 (by decide) _).trans hZero) hRegs' hMem' (hInvStep hInv (by omega) htL' hqL' hTcL' hFrR hMemO)
      · obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
        have hSimL : simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w p maxTime c_L) =
            ((OracleSpec.query (spec := unifSpec + specAnsAt S₀ bS₀) (.inl (c₀.data.regs s)) : OracleComp (unifSpec + specAnsAt S₀ bS₀) _) >>= fun v =>
              simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w p maxTime (c_L_next v))) := by
          rw [hExL, simulateQ_bind]; change (restrictAnsAt (spec := S₀) bS₀ (.inl (c₀.data.regs s)) >>= _) = _; simp [restrictAnsAt]
        have hSimR : simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramExec (spec := Prim) w p₀ T₀ c₀) =
            ((OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inl (c₀.data.regs s)) : OracleComp (unifSpec + specAnsAt Prim bPrim) _) >>= fun v =>
              simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramExec (spec := Prim) w p₀ T₀ (c₀_next v))) := by
          rw [ramExec_step w p₀ T₀ c₀ (by omega), hSW, bind_assoc]; simp only [pure_bind, simulateQ_bind]; rfl
        rw [hSimR] at hQSp ⊢; have hQSpNext := coinQWithin_query_inl _ _ hQSp
        rw [hSimL]; simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc, simP_top]
        refine CoupPureQB.query_inl (c₀.data.regs s) rfl rfl _ _ fun v => ?_
        obtain ⟨htv, _, hMem₀v⟩ := hTQv v; obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htLv, hqLv, hTcLv⟩ := hBrL v
        have hMemSv : RAMStep.next (c₀_next v) ∈ supportAnsAt (spec := Prim) bPrim (ramStepWithin (spec := Prim) w RAMMacros.none T₀ p₀ c₀) := by
          rw [hSW, supportAnsAt, simulateQ_bind]; change _ ∈ support (liftM (OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inl _)) >>= _)
          rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
        exact ih (ramDataFits_of_stepWithin_gen hFits₀ (by rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩))
          (hHv v) (hCanonNext (.next (c₀_next v)) hMemSv) (hQSpNext v) hpcLv
          ((hFrv regZero (fun _ => sysReg_ne_fR 0 (by decide) _)).trans hZero) hRegsv (fun u hu => by rw [hMemv, hMem₀v, hMem u hu])
          (hInvStep hInv (by omega) (by omega) hqLv (by rw [hTcLv]; exact Finset.subset_union_left) (fun rg _ hEmb => hFrv rg hEmb) (fun _ _ => by rw [hMemv]))
      · have hQB : qBufOK (c₀.data.regs len) (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) := by rw [hp₀] at hCanonHere; exact hCanonHere hPreT
        obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hALQ, hAP_lo, hAP_hi, hUnpQ, hAOQ, hRIQ, hFrQ⟩ := hStubL (by unfold Fits at *; omega) (by omega)
        let c₀_after : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } → RAMCfg r₀ := fun ans =>
          let bits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q', Prim.Range q'); let ws := packBits w bits
          { pc := c₀.pc + 1, data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem (c₀.data.regs outR) ws⟩,
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length, queries := c₀.queries + 1,
            touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
        have hStepQ₀ : simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramStepWithin (spec := Prim) w RAMMacros.none T₀ p₀ c₀) =
            ((OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inr pq) : OracleComp (unifSpec + specAnsAt Prim bPrim) _) >>= fun ans => pure (.next (c₀_after ans))) := by
          unfold ramStepWithin ramStep; simp only [hp₀, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega, ↓reduceIte, hFitIn₀, hDec, bind_assoc, simulateQ_bind]
          change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inr pq) : OracleComp (unifSpec + specAnsAt Prim bPrim) _)) >>= _ = _
          rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
          exact bind_congr fun ans => by obtain ⟨hFBAns, hFOAns, hTAns, _, _⟩ := hAns₀ ans.1 ans.2; simp [hFBAns, hFOAns, hTAns, c₀_after]
        have hSimExec₀ : simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramExec (spec := Prim) w p₀ T₀ c₀) =
            ((OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inr pq) : OracleComp (unifSpec + specAnsAt Prim bPrim) _) >>= fun ans =>
              simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramExec (spec := Prim) w p₀ T₀ (c₀_after ans))) := by
          rw [ramExec_step w p₀ T₀ c₀ (by omega), simulateQ_bind, hStepQ₀, bind_assoc]; simp only [pure_bind]
        rw [hSimExec₀] at hQSp ⊢; obtain ⟨hqP1, hcwLe, hQSpAfter⟩ := coinQWithin_query_inr pq _ hQSp
        rw [simulateQ_bind, simulateQ_spec_query, bind_assoc]; dsimp only [simP_top]; rw [hExQ]
        refine hQuery qP wEx cap0 c₀ c_q ptr len outR outLen k hk pq rem
          (fun ans => simulateQ simP_top (simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramExec (spec := Prim) w p₀ T₀ (c₀_after ans))) >>=
            fun o₀ => match o₀ with | some (out₀, c₀_end) => K_cont out₀ c₀_end | none => K_none)
          hFits₀ hqP1 hcwLe hPreT hQB hDec (fun ans => let ⟨hFB, _, hT1, hIco1, _⟩ := hAns₀ ans.1 ans.2; ⟨hT1, hFB, hIco1⟩)
          hpcQ ((hFrQ regZero (by linker_not_mem)).trans hZero) hALQ hAP_lo hAP_hi hUnpQ hAOQ hRIQ
          (fun i => (hFrQ (fR (emb i)) (by linker_not_mem)).trans (hRegs i)) (fun u hu => by rw [hmemQ]; exact hMem u hu)
          ⟨c_L, hInv, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ (fun ans c_d hpcD hZD hOLD hRID hRegsD hMemD hTimeD hInvAfter => ?_)
        obtain ⟨_, _, _, _, hHNext₀⟩ := hAns₀ ans.1 ans.2
        have hStepSuppAns : RAMStep.next (c₀_after ans) ∈ supportAnsAt bPrim (ramStepWithin (spec := Prim) w RAMMacros.none T₀ p₀ c₀) := by
          rw [supportAnsAt, hStepQ₀, mem_support_bind_iff]; exact ⟨ans, by change ans ∈ support (liftM _); simp, by simp⟩
        have hDispLe := le_trans (advDispFuel_le_of_lt_pow hw hSitesLt) (Nat.le_succ w)
        obtain ⟨c_L', hExDisp, hpcL', hMemDisp, hqDisp, hTcDisp, htDisp, hOL_set, hFrDisp⟩ :=
          relocCallDisp_exec (spec := S₀) (maxTime := maxTime) emb bankBase bankSize basePC qCallPC exitPC faultPC p₀ hProg hk hSite (by unfold Fits; exact hSitesLt) c_d hpcD hRID (by omega)
        rw [hExDisp]
        exact ih (ramDataFits_of_stepWithin_gen hFits₀ (supportAnsAt_subset_support bPrim _ hStepSuppAns)) hHNext₀ (hCanonNext _ hStepSuppAns) (hQSpAfter ans) hpcL'
          ((hFrDisp regZero (by linker_ne) (sysReg_ne_fR 0 (by decide) _)).trans hZD)
          (fun i => by
            by_cases hi : i = outLen
            · subst hi; rw [hOL_set, hOLD]; simp [c₀_after]
            · rw [hFrDisp (fR (emb i)) (sysReg_ne_fR 16 (by decide) _).symm (fun h => hi (hInj (fR_injective h))), hRegsD i]; simp [c₀_after, Function.update_of_ne hi])
          (fun u hu => by rw [hMemDisp]; exact hMemD u hu) (hInvAfter c_L' (by omega) hqDisp hTcDisp hMemDisp hFrDisp)
      · obtain ⟨c_ex, hExH, hpcEx, hmemEx, hqEx, htcEx, htEx, hALEx, hAPEx_lo, hAPEx_hi, hUnpEx, hFrEx⟩ := hStubL (by omega)
        have hSimH : simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramExec (spec := Prim) w p₀ T₀ c₀) = pure (some (outBits, c₀')) := by
          rw [ramExec_step w p₀ T₀ c₀ (by omega), hSW]; simp
        rw [hExH, hSimH, simulateQ_pure, pure_bind]
        have hOutLen : c_ex.data.regs regALen = outBits.length := by rw [hALEx, hts, unpackWords_length (by omega)]
        have hc₀'_eq : c₀' = RAMCfg.mk c₀.pc c₀.data (c₀.time + 1 + wordsFor w (c₀.data.regs len)) c₀.queries
            (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))) := by
          unfold ramStepWithin ramStep at hSW; simp only [hp₀, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega, ↓reduceIte, hFitH, pure_bind, hPreT] at hSW
          injection hSW with hStepEq; cases hStepEq; rfl
        have hc₀_data : c₀'.data = c₀.data := by rw [hc₀'_eq]
        exact hExit qP wEx cap0 outBits c₀' c_L c_ex (hc₀_data ▸ hFits₀) ⟨by rw [hc₀'_eq]; dsimp only; omega, by rw [hc₀'_eq]; exact hc₀Q⟩
          ⟨by rw [← hOutLen, hALEx]; exact hFits₀.1 len, hPost⟩ ⟨T₀ - c₀.time, hInv, by omega⟩ hpcEx ((hFrEx regZero (by linker_not_mem)).trans hZero)
          hOutLen hAPEx_lo hAPEx_hi hUnpEx (fun i => by rw [hc₀_data, hFrEx (fR (emb i)) (by linker_not_mem)]; exact hRegs i)
          (fun u hu => by rw [hc₀_data, hmemEx]; exact hMem u hu) htEx hqEx htcEx hmemEx hFrEx

/-- `2`-instruction `.query` call stub for a `Prim`-only coin phase at stage `j`: sets
`regHubCaller := callerID` and jumps to `rawPrimPC` (`hubPassEntryPC 14` or `hubLiftInrRawEntryPC 14`),
returning directly to `relocCallDispPC unitPC p₀`! -/
@[expose] def coinQCallCode {r_A : ℕ} (callerID rawPrimPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .const (regHubCaller hrChain) callerID,
    .jump rawPrimPC ]

@[simp] theorem coinQCallCode_length {r_A : ℕ} (callerID rawPrimPC : ℕ) :
    (coinQCallCode (r_A := r_A) callerID rawPrimPC).length = 2 := rfl

theorem coinQCallCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (callerID rawPrimPC : ℕ) (hHub : tgtOK rawPrimPC) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (coinQCallCode callerID rawPrimPC) := by
  have pHC : isProtectedCapReg (regHubCaller (r_A := r_A) hrChain) = false :=
    not_isProtectedCapReg_fR _
  simp [coinQCallCode, ProgAllowed, InstrAllowed, pHC, hHub]

theorem coinQCallCode_progSmallC {r_A callerID rawPrimPC : ℕ}
    (hID : callerID < immCapC) (hHub : rawPrimPC < immCapC) :
    ProgSmallC (coinQCallCode (r_A := r_A) callerID rawPrimPC) := by
  have rsHC : RegSmall (regHubCaller (r_A := r_A) hrChain) = true := regSmall_fR_chain _
  simp [coinQCallCode, ProgSmallC, InstrSmallC, rsHC, hID, hHub]

/-- High-level `Prim`-only phase execution theorem (`coinPhase_exec`) at stage `j : Fin 8`
(`dPC = 8, afterDPC = 14`, `CapMode.one`): couples `ramExec` on `relocCallUnit` + `coinQCallCode`
against `CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs) >>= K_exit`,
preserving `localInv` (`IsSavedBelow j.val`, `IsSavedMemBelow w slotWords j.val`, `sFuel1..sBit j`). -/
theorem coinPhase_exec {ιP ι₀ : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (hLawPrim : LawfulBitCodec Prim.Domain)
    {r₀ r_A w slotWords maxTime abortPC faultPC unitPC qCallPC exitPC callerID : ℕ}
    {retTargets : List ℕ} {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {p : RAMProgram (linkRegs rChain r_A)} {β : Type}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀) {T₀ Q₀ : ℕ} (qs : CoinPhaseQSpec)
    (G_geom : BankGeom w slotWords)
    (hMode : ModeSpec .one S₀ w clsPredOne)
    (hCaller : callerID < retTargets.length)
    (hRetEq : retTargets[callerID]'hCaller = relocCallDispPC unitPC p₀)
    (H : HubCtx hrChain w maxTime abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (hCallerFit : Fits w callerID)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hT0Bank : T₀ ≤ bankSz w)
    (hwT0 : w * T₀ < 2 ^ w)
    (hProgUnit : ProgAt p unitPC
      (relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
        unitPC qCallPC exitPC faultPC p₀))
    (hProgCall : ProgAt p qCallPC (coinQCallCode callerID (CE.rawPrimHubPC 14)))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (localInv : RAMCfg (linkRegs rChain r_A) → Prop)
    (hLocalPres : ∀ {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      localInv c₁ →
      (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) →
      c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) →
      c₂.data.regs (sBit j) = c₁.data.regs (sBit j) →
      localInv c₂)
    (postReserve : ℕ)
    {snap : RAMSnapshot r₀} {bs : List Bool} {cap0 : ℕ}
    {c_start : RAMCfg (linkRegs rChain r_A)}
    (K_exit : (List Bool × RAMSnapshot r₀) → OracleComp (unifSpec + specAnsAt S₀ bS₀) β)
    (hExit : ∀ (out₀ : List Bool) (snap' : RAMSnapshot r₀) (cap0' : ℕ)
        (c_ex : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w snap'.data →
      post₀ out₀ snap' →
      GlobalStateInv w c_ex →
      localInv c_ex →
      c_ex.data.regs (capReg 0) = cap0' →
      c_ex.data.regs (capReg 1) = c_start.data.regs (capReg 1) →
      c_start.queries ≤ c_ex.queries →
      c_ex.pc = exitPC →
      (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
      stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
      (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ i)) = snap'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
      c_ex.time + postReserve ≤ maxTime →
      CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) Rel_final cap0' 0
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ramExec (spec := S₀) w p maxTime c_ex))
        (K_exit (out₀, snap')))
    (hSnapFits : RAMDataFits w snap.data)
    (hHalts : RAMPhaseHaltsStepAt Prim w p₀ T₀ Q₀ (bankSz w) bPrim
      (fun s => ∀ x ∈ s, x < bankSz w) post₀ snap bs)
    (hCanon : RAMPhaseCanonQueriesWhere Prim w
      (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
      p₀ T₀ bPrim snap bs)
    (hQBound : CoinPhaseQBound Prim w bPrim p₀ T₀ qs snap bs)
    (hGStart : GlobalStateInv w c_start)
    (hLStart : localInv c_start)
    (hC0Start : c_start.data.regs (capReg 0) = cap0)
    (hpcStart : c_start.pc = unitPC)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w,
      c_start.data.mem (stageBank w j + u) =
        (writeWords snap.data.mem 0 (bs.length :: packBits w bs)) u)
    (hTimeStart : c_start.time + coinPhaseCost w (retTargets.length - 1) T₀ qs + postReserve ≤
      maxTime) :
    CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) Rel_final cap0 0
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ramExec (spec := S₀) w p maxTime c_start))
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs)) >>= K_exit) := by
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hw0 : 0 < w := by omega
  have hj8 := j.isLt; have hPow := G_geom.pow_eq; let bankBase := stageBank w j
  have hBankEnd12 : bankBase + bankSz w ≤ 12 * bankSz w := stageBank_end j
  have hEndBank : bankBase + bankSz w ≤ 2 ^ w := by omega
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts; have hC₀ := hCanon c₀ hLoad; have hFits₀ := ramDataFits_ramLoad hSnapFits hLoad
  have hc₀Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧ c₀.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hc₀pc, hc₀t, hc₀q, hc₀regs, hc₀mem⟩ := hc₀Props
  have hEvalEq : evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs =
      (ramExec (spec := Prim) w p₀ T₀ c₀ >>= fun o => match o with | some (out, c_end) => pure (out, ⟨c_end.data, c_end.touched⟩) | none => pure ([], RAMSnapshot.empty r₀)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only; exact bind_congr fun o => by cases o <;> rfl
  have hQSp₀ : CoinQWithin w bPrim qs.bPrimWords (simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramExec (spec := Prim) w p₀ T₀ c₀)) qs.qPrim qs.wPrimExtra := by
    unfold CoinPhaseQBound at hQBound; rw [hEvalEq, simulateQ_bind] at hQBound
    rw [show (fun x : Option (List Bool × RAMCfg r₀) => simulateQ (restrictAnsAt (spec := Prim) bPrim) (match x with | some (out, c_end) => pure (out, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot r₀)) | none => pure ([], RAMSnapshot.empty r₀))) = (fun x => pure (match x with | some (out, c_end) => (out, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot r₀)) | none => ([], RAMSnapshot.empty r₀))) from funext fun x => by cases x <;> rfl] at hQBound
    exact coinQWithin_of_bind_pure hQBound
  have hRhsEq : (simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs)) >>= K_exit) =
      (simulateQ (fun q : (unifSpec + specAnsAt Prim bPrim).Domain => match q with | .inl u => (OracleSpec.query (spec := unifSpec + specAnsAt S₀ bS₀) (.inl u) : OracleComp (unifSpec + specAnsAt S₀ bS₀) _) | .inr pq => CE.AE.PE.simPrim pq)
        (simulateQ (restrictAnsAt (spec := Prim) bPrim) (ramExec (spec := Prim) w p₀ T₀ c₀)) >>=
        fun o₀ => match o₀ with | some (out₀, c₀_end) => K_exit (out₀, ⟨c₀_end.data, c₀_end.touched⟩) | none => K_exit ([], RAMSnapshot.empty r₀)) := by
    rw [CE.restrict_liftCoin_eq, hEvalEq, simulateQ_bind, simulateQ_bind, bind_assoc]
    exact OracleComp.bind_congr' (congrArg (fun so => simulateQ so _) (funext fun q => by cases q <;> rfl))
      fun o₀ => by rcases o₀ with _ | ⟨_, _⟩ <;> simp only [simulateQ_pure, pure_bind]
  rw [hRhsEq]
  let primGlue := 36 * qs.bPrimWords + 2 * w + 2 * (retTargets.length - 1 + 1) + 200
  let Inv_ext : ℕ → ℕ → ℕ → ℕ → RAMCfg (linkRegs rChain r_A) → Prop := fun tRem qP wEx c0 c_L =>
    c_L.data.regs regZero = 0 ∧ c_L.data.regs regOne = 1 ∧ c_L.data.regs regW = w ∧
    (∀ addr, (addr < bankBase ∨ bankBase + bankSz w ≤ addr) → c_L.data.mem addr < 2 ^ w) ∧
    (∀ addr ∈ c_L.touched, addr < 15 * bankSz w) ∧ (∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))) ∧
    localInv c_L ∧ c_L.data.regs (capReg 0) = c0 ∧ c_L.data.regs (capReg 1) = c_start.data.regs (capReg 1) ∧
    c_start.queries ≤ c_L.queries ∧ c_L.time + (3 * tRem + qP * primGlue + 36 * wEx + 20) + postReserve ≤ maxTime
  have mkGInv : ∀ {c_m : RAMCfg r₀} {c_L : RAMCfg (linkRegs rChain r_A)}, RAMDataFits w c_m.data →
      (∀ u < bankSz w, c_L.data.mem (bankBase + u) = c_m.data.mem u) →
      c_L.data.regs regZero = 0 → c_L.data.regs regOne = 1 → c_L.data.regs regW = w →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSz w ≤ addr) → c_L.data.mem addr < 2 ^ w) →
      (∀ addr ∈ c_L.touched, addr < 15 * bankSz w) → (∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))) → GlobalStateInv w c_L :=
    fun hFm hBm hZ hO hW hMO hTc hCF => ⟨hZ, hO, hW, fun addr => by
      by_cases hIn : bankBase ≤ addr ∧ addr < bankBase + bankSz w
      · rw [show addr = bankBase + (addr - bankBase) by omega, hBm _ (by omega)]; exact hFm.2 _
      · exact hMO addr (by omega), hTc, hCF⟩
  refine (relocCoin_exec_qb (embStage j hr₀) (embStage_injective j hr₀) bankBase (bankSz w) unitPC qCallPC exitPC faultPC p₀
    (w := w) (bPrimWords := qs.bPrimWords) (T₀ := T₀) (Q₀ := Q₀) (Sp₀ := bankSz w) (maxTime := maxTime)
    (qBufOK := fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length) (post₀ := post₀)
    CE.AE.PE.simPrim Inv_ext Rel_final (fun out₀ c₀_end => K_exit (out₀, ⟨c₀_end.data, c₀_end.touched⟩)) (K_exit ([], RAMSnapshot.empty r₀))
    hw1 hEndBank (by unfold Fits; omega) (by unfold Fits; omega) hSitesLt hProgUnit
    (fun {tRem₁ tRem₂ qP wEx c0 c₁ c₂} ⟨hZ, hO, hW, hMO, hTc, hCF, hL, hC0, hC1, hQLe, hT⟩ htRem ht hq htcSub hFr hMemO =>
      ⟨(hFr regZero (by linker_ne) fun _ => sysReg_ne_fR 0 (by decide) _).trans hZ,
       (hFr regOne (by linker_ne) fun _ => sysReg_ne_fR 1 (by decide) _).trans hO,
       (hFr regW (by linker_ne) fun _ => sysReg_ne_fR 2 (by decide) _).trans hW,
       fun addr hOut => by rw [hMemO addr hOut]; exact hMO addr hOut,
       fun addr ha => by rcases Finset.mem_union.1 (htcSub ha) with ha1 | ha2; exact hTc addr ha1; simp only [Finset.mem_Ico] at ha2; omega,
       fun cls => by rw [hFr (capReg cls) (by linker_ne) fun _ => capReg_ne_fR cls _]; exact hCF cls,
       hLocalPres hL (fun rg hB => hFr rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_embStage hB j le_rfl hr₀))
         (fun addr hM => hMemO addr (isSavedMemBelow_not_stageBank j le_rfl hM))
         (hFr (sFuel1 j) (by linker_ne) fun _ h => by have := congrArg Fin.val (fR_injective h); dsimp [sFuel1, embStage] at this; omega)
         (hFr (sFuel2 j) (by linker_ne) fun _ h => by have := congrArg Fin.val (fR_injective h); dsimp [sFuel2, embStage] at this; omega)
         (hFr (sMode j) (by linker_ne) fun _ h => by have := congrArg Fin.val (fR_injective h); dsimp [sMode, embStage] at this; omega)
         (hFr (sBit j) (by linker_ne) fun _ h => by have := congrArg Fin.val (fR_injective h); dsimp [sBit, embStage] at this; omega),
       (hFr (capReg 0) (by linker_ne) fun _ => capReg_ne_fR 0 _).trans hC0,
       (hFr (capReg 1) (by linker_ne) fun _ => capReg_ne_fR 1 _).trans hC1,
       by rw [hq]; exact hQLe, by omega⟩)
    (fun ⟨_, _, _, _, _, _, _, _, _, _, hT⟩ => by omega)
    (fun qP wEx c0 c₀_q c_q ptr len outR outLen k hk pq rem K_after
        hFitsQ hqP1 hcwLe hPreTQ hQBQ hDecQ hAnsQ hpcQ hZQ hALQ hAPLoQ hAPHiQ hUnpQ hAOQ hRIQ
        hRegsQ hMemBankQ ⟨c_pre, ⟨hZPre, hOPre, hWPre, hMOPre, hTcPre, hCFPre, hLPre, hC0Pre, hC1Pre, hQLePre, hTPre⟩, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hCont => by
      intro hB0 hB1; obtain ⟨pq', hUnpEq, _⟩ := hQBQ
      have hDecPq' : BitCodec.decode (α := Prim.Domain) (BitCodec.encode pq') = some (pq', []) := by simpa using hLawPrim pq' []
      rw [hUnpEq, hDecPq'] at hDecQ; injection hDecQ with hPairEq
      have hpqEq := (Prod.mk.inj hPairEq).1; subst pq'; have hRemNil := (Prod.mk.inj hPairEq).2.symm; subst rem
      obtain ⟨hPos0, hNext0⟩ := CE.AE.hPE_QB.hSimQB pq K_after c0 0 hB0 hB1
      have hGQ := mkGInv hFitsQ hMemBankQ hZQ ((hFrQ regOne (by linker_not_mem)).trans hOPre) ((hFrQ regW (by linker_not_mem)).trans hWPre)
        (fun addr hOut => by rw [hmemQ]; exact hMOPre addr hOut) (fun addr ha => by rw [htcQ] at ha; exact hTcPre addr ha)
        (fun cls => by rw [hFrQ (capReg cls) (by linker_not_mem)]; exact hCFPre cls)
      have hC0Q : c_q.data.regs (capReg 0) = c0 := (hFrQ (capReg 0) (by linker_not_mem)).trans hC0Pre
      have hLenP : c₀_q.data.regs len = (BitCodec.encode pq).length := by have hUL := unpackWords_length hw0 c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len); rw [hUnpEq] at hUL; omega
      have hPMul : qP * primGlue = (qP - 1) * primGlue + primGlue := by conv_lhs => rw [← Nat.sub_add_cancel hqP1]; rw [Nat.add_mul, Nat.one_mul]
      have hCWLe : wordsFor w (c₀_q.data.regs len + 1) ≤ primCallWords w bPrim pq := by rw [hLenP]; exact Nat.le_add_right _ _
      have hCWReq : wordsFor w (c₀_q.data.regs len) ≤ wordsFor w (c₀_q.data.regs len + 1) := wordsFor_mono w (Nat.le_succ _)
      let c_q1 := RAMCfg.mk (qCallPC + 1) (c_q.data.set (regHubCaller hrChain) callerID) (c_q.time + 1) c_q.queries c_q.touched
      let c_hub := RAMCfg.mk (CE.rawPrimHubPC 14) c_q1.data (c_q1.time + 1) c_q1.queries c_q1.touched
      have hs0 : ramExec (spec := S₀) w p maxTime c_q = ramExec (spec := S₀) w p maxTime c_q1 := by
        simpa [c_q1, hpcQ] using exec_const (spec := S₀) c_q (by rw [hpcQ]; exact hProgCall 0 (by simp)) hCallerFit (by rw [hPMul] at hTPre; dsimp [primGlue] at hTPre; omega)
      have hs1 : ramExec (spec := S₀) w p maxTime c_q1 = ramExec (spec := S₀) w p maxTime c_hub :=
        exec_jump c_q1 (hProgCall 1 (by simp)) (by dsimp [c_q1]; rw [hPMul] at hTPre; dsimp [primGlue] at hTPre; omega)
      have hGHub : GlobalStateInv w c_hub := globalStateInv_of_single_fR hGQ rfl rfl (Finset.Subset.refl _)
      have hHubAP : c_hub.data.regs regAPtr = c_q.data.regs regAPtr := by dsimp only [c_hub, c_q1]; linker_upd
      have hHubAL : c_hub.data.regs regALen = c₀_q.data.regs len := by dsimp only [c_hub, c_q1]; linker_upd; exact hALQ
      have hHubAO : c_hub.data.regs regAOut = c_q.data.regs regAOut := by dsimp only [c_hub, c_q1]; linker_upd
      have hHubRI : c_hub.data.regs regRetIdx = k := by dsimp only [c_hub, c_q1]; linker_upd; exact hRIQ
      have hHubC0 : c_hub.data.regs (capReg 0) = c0 := by dsimp only [c_hub, c_q1]; linker_upd; exact hC0Q
      have hCallerLe : callerID ≤ retTargets.length - 1 := by omega
      have hMulCal : 2 * (callerID + 1) ≤ 2 * (retTargets.length - 1 + 1) := by omega
      obtain ⟨hLen1Fit, hLen1Buf⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := c₀_q.data.regs len) hw2 hT0Bank hwT0 (by omega)
      obtain ⟨nextP, hSimP, hPropsP⟩ :=
        CE.exec_rawPrim G_geom hMode hCaller H pq [] c_hub hGHub rfl (by simp [c_hub, c_q1, RAMData.set])
          (by rw [hHubC0]; exact hPos0) (by rw [hHubAP, hHubAL, ← hALQ]; omega) (by rwa [hHubAL]) (by rwa [hHubAL])
          (by change BitCodec.decode (unpackWords w c_q.data.mem _ _) = _; rw [hHubAP, hHubAL, ← hALQ, hUnpQ, hUnpEq]; exact hDecPq')
          (fun a => by
            obtain ⟨hTA, hFA, hIcoA⟩ := hAnsQ a; dsimp only at hTA hFA hIcoA ⊢
            obtain ⟨hAns1Fit, hAns1Buf⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')).length) hw2 hT0Bank hwT0 (by rw [← packBits_length hw0]; omega)
            have hOutBankAns : c_hub.data.regs regAOut + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length ≤ bankBase + bankSz w := by rw [hHubAO, hAOQ]; exact outBank_bound_of_ico hIcoA
            have hCW_tot : wordsFor w (c₀_q.data.regs len) + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length ≤ primCallWords w bPrim pq := by
              have hSh := a.2; unfold ShortAnsAt at hSh; rw [packBits_length hw0, hLenP]; unfold primCallWords
              exact Nat.add_le_add (wordsFor_mono w (Nat.le_succ _)) (wordsFor_mono w (by omega))
            exact ⟨hAns1Fit, hAns1Buf, le_trans hOutBankAns hBankEnd12, by rw [hHubAL]; dsimp only [c_hub, c_q1]; rw [hPMul] at hTPre; dsimp only [primGlue] at hTPre; omega⟩)
          (by rw [hHubAL]; dsimp only [c_hub, c_q1]; rw [hPMul] at hTPre; dsimp only [primGlue] at hTPre; omega)
      rw [hs0, hs1, hSimP]
      refine CoupPure.bind (CoupPure.refl (CE.AE.PE.simPrim pq)) fun a a' haEq => by
        subst a'; obtain ⟨hGN, hpcN, hOLN, _, hCapN, hSavedN, hInN, hOutN, hqN, htN⟩ := hPropsP a
        rw [hRetEq] at hpcN; obtain ⟨hTA, _, hIcoA⟩ := hAnsQ a
        have hOutBankAns : c_hub.data.regs regAOut + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length ≤ bankBase + bankSz w := by rw [hHubAO, hAOQ]; exact outBank_bound_of_ico hIcoA
        have hCW_tot : wordsFor w (c₀_q.data.regs len) + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length ≤ primCallWords w bPrim pq := by
          have hSh := a.2; unfold ShortAnsAt at hSh; rw [packBits_length hw0, hLenP]; unfold primCallWords
          exact Nat.add_le_add (wordsFor_mono w (Nat.le_succ _)) (wordsFor_mono w (by omega))
        have hTSubLe := Nat.mul_le_mul_left 3 (Nat.sub_le_sub_left (by clear * -; omega : c₀_q.time ≤ c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length) T₀)
        have hBankEq := writeWords_bank_eq (bankBase := bankBase) (bankSize := bankSz w) (outR := c₀_q.data.regs outR) (mem_R := c₀_q.data.mem) (mem_L := c_hub.data.mem) (ws := packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))) hMemBankQ hIcoA
        dsimp only at hBankEq; rw [← hAOQ, ← hHubAO] at hBankEq
        have hMemBankN : ∀ u < bankSz w, (nextP a).data.mem (bankBase + u) = (writeWords c₀_q.data.mem (c₀_q.data.regs outR) (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q')))) u := fun u hu => by
          rw [← hBankEq.1 u hu]
          by_cases hInW : c_hub.data.regs regAOut ≤ bankBase + u ∧ bankBase + u < c_hub.data.regs regAOut + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length
          · rw [show bankBase + u = c_hub.data.regs regAOut + (bankBase + u - c_hub.data.regs regAOut) by omega, writeWords_in _ _ _ _ (by omega)]; exact hInN _ (by omega)
          · rw [writeWords_out _ _ _ _ (by omega)]; exact hOutN _ (Or.inl (by unfold hubBuf1Addr; omega)) (by omega)
        have hTimeNext2W : (nextP a).time + (2 * w + 4) + (3 * (T₀ - (c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w (BitCodec.encode (⟨pq, a.1⟩ : Σ q', Prim.Range q'))).length)) +
            (qP - 1) * primGlue + 36 * (wEx - (primCallWords w bPrim pq - qs.bPrimWords)) + 20) + postReserve ≤ maxTime := by
          rw [hHubAL] at htN; dsimp only [c_hub, c_q1] at htN; rw [hPMul] at hTPre; dsimp only [primGlue] at hTPre
          have hcwLe' : primCallWords w bPrim pq - qs.bPrimWords ≤ wEx := by omega
          omega
        exact hCont a (nextP a) hpcN hGN.hZero hOLN ((hSavedN regRetIdx (isHubSavedReg_regRetIdx hrChain 0)).trans hHubRI)
          (fun idx => by
            rw [hSavedN _ (isHubSavedReg_fR hrChain 0 _ (by dsimp [embStage]; omega) (by dsimp [embStage]; omega))]
            exact (set_regs_ne c_q.data (by dsimp [embStage, regHubCaller]; intro h; have := congrArg Fin.val (fR_injective h); dsimp at this; omega)).trans (hRegsQ idx))
          hMemBankN (by clear * - hTimeNext2W; omega)
          (fun c_L' htL' hqL' htcL' hmemL' hFrL' =>
            ⟨(hFrL' regZero (by linker_ne) (sysReg_ne_fR 0 (by decide) _)).trans hGN.hZero,
             (hFrL' regOne (by linker_ne) (sysReg_ne_fR 1 (by decide) _)).trans hGN.hOne,
             (hFrL' regW (by linker_ne) (sysReg_ne_fR 2 (by decide) _)).trans hGN.hW,
             fun addr _ => by rw [hmemL']; exact hGN.hMemFits addr,
             fun addr ha => by rw [htcL'] at ha; exact hGN.hTouched addr ha,
             fun cls => by rw [hFrL' (capReg cls) (by linker_ne) (capReg_ne_fR cls _)]; exact hGN.hCapsFit cls,
             hLocalPres hLPre
               (fun rg hB => by
                 rw [hFrL' rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_embStage hB j le_rfl hr₀ outLen), hSavedN rg (isHubSavedReg_of_isSavedBelow 0 hB)]
                 have hNeHC : rg ≠ regHubCaller hrChain := by
                   rcases hB with ⟨k0, rfl⟩ | ⟨i0, hi0, rfl⟩; exact (fR_ne_fA _ k0).symm
                   dsimp [regHubCaller]; intro h; have := congrArg Fin.val (fR_injective h); dsimp at this; omega
                 exact (set_regs_ne c_q.data hNeHC).trans (hFrQ rg (by linker_savedB_not_mem (by omega), hB)))
               (fun addr hM => by
                 have hNotB := isSavedMemBelow_not_stageBank j le_rfl hM; have hNotH := isSavedMemBelow_not_hub (by omega) hM
                 have hAOGe : bankBase ≤ c_hub.data.regs regAOut := by rw [hHubAO, hAOQ]; split_ifs <;> omega
                 rw [hmemL', hOutN addr (by rcases hNotH with h1 | h2; exact Or.inl h1; exact Or.inr h2) (by dsimp only [bankBase] at hAOGe hOutBankAns; omega)]
                 exact congrFun hmemQ addr)
               (by rw [hFrL' _ (by linker_ne) (by linker_ne)]; dsimp only [sFuel1]; rw [hSavedN _ (isHubSavedReg_fR hrChain 0 _ (by dsimp; omega) (by dsimp; omega))]; dsimp only [c_hub, c_q1]; linker_upd; exact hFrQ _ (by linker_not_mem))
               (by rw [hFrL' _ (by linker_ne) (by linker_ne)]; dsimp only [sFuel2]; rw [hSavedN _ (isHubSavedReg_fR hrChain 0 _ (by dsimp; omega) (by dsimp; omega))]; dsimp only [c_hub, c_q1]; linker_upd; exact hFrQ _ (by linker_not_mem))
               (by rw [hFrL' _ (by linker_ne) (by linker_ne)]; dsimp only [sMode]; rw [hSavedN _ (isHubSavedReg_fR hrChain 0 _ (by dsimp; omega) (by dsimp; omega))]; dsimp only [c_hub, c_q1]; linker_upd; exact hFrQ _ (by linker_not_mem))
               (by rw [hFrL' _ (by linker_ne) (by linker_ne)]; dsimp only [sBit]; rw [hSavedN _ (isHubSavedReg_fR hrChain 0 _ (by dsimp; omega) (by dsimp; omega))]; dsimp only [c_hub, c_q1]; linker_upd; exact hFrQ _ (by linker_not_mem)),
             (hFrL' (capReg 0) (by linker_ne) (capReg_ne_fR 0 _)).trans (hCapN.trans (by rw [hHubC0])),
             by rw [hFrL' (capReg 1) (by linker_ne) (capReg_ne_fR 1 _), hSavedN (capReg 1) (isHubSavedReg_otherCap hrChain (by decide))]
                exact (set_regs_ne c_q.data (capReg_ne_fR 1 _)).trans ((hFrQ (capReg 1) (by linker_not_mem)).trans hC1Pre),
             by rw [hqL', hqN]; dsimp only [c_hub, c_q1]; omega, by clear * - hTimeNext2W htL'; omega⟩)
          (hNext0 a).1 (hNext0 a).2)
    (fun qP wEx c0 out₀ c₀_end c_pre c_ex hFitsEnd _ ⟨hFitOut, hPost⟩ ⟨tRem, ⟨hZPre, hOPre, hWPre, hMOPre, hTcPre, hCFPre, hLPre, hC0Pre, hC1Pre, hQLePre, hTPre⟩, htRem1⟩
        hpcEx _ hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemBankEx htEx hqEx htcEx hmemEx hFrEx => by
      have hGEx := mkGInv hFitsEnd hMemBankEx ((hFrEx regZero (by linker_not_mem)).trans hZPre) ((hFrEx regOne (by linker_not_mem)).trans hOPre)
        ((hFrEx regW (by linker_not_mem)).trans hWPre) (fun addr hOut => by rw [hmemEx]; exact hMOPre addr hOut)
        (fun addr ha => by rw [htcEx] at ha; exact hTcPre addr ha) (fun cls => by rw [hFrEx (capReg cls) (by linker_not_mem)]; exact hCFPre cls)
      have hLEx := hLocalPres hLPre (fun rg hB => hFrEx rg (by linker_savedB_not_mem (by omega), hB)) (fun addr _ => congrFun hmemEx addr)
        (hFrEx (sFuel1 j) (by linker_not_mem)) (hFrEx (sFuel2 j) (by linker_not_mem)) (hFrEx (sMode j) (by linker_not_mem)) (hFrEx (sBit j) (by linker_not_mem))
      rw [hALEx] at hAPHiEx hUnpEx
      exact hExit out₀ ⟨c₀_end.data, c₀_end.touched⟩ c0 c_ex hFitsEnd hPost hGEx hLEx
        ((hFrEx (capReg 0) (by linker_not_mem)).trans hC0Pre) ((hFrEx (capReg 1) (by linker_not_mem)).trans hC1Pre)
        (by rw [hqEx]; exact hQLePre) hpcEx ⟨hALEx, hFitOut⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemBankEx (by omega))
    hFits₀ hH₀ hC₀ hQSp₀ (by rw [hc₀pc, callOff_zero, Nat.add_zero]; exact hpcStart) hGStart.hZero
    (fun i => by rw [hc₀regs]; exact hRegsStart i) (fun u hu => by rw [hc₀mem]; exact hMemStart u hu)
    ⟨hGStart.hZero, hGStart.hOne, hGStart.hW, fun addr _ => hGStart.hMemFits addr, hGStart.hTouched, hGStart.hCapsFit, hLStart, hC0Start, rfl, le_rfl,
     by rw [hc₀t, Nat.sub_zero]; dsimp [coinPhaseCost, primGlue] at hTimeStart ⊢; omega⟩)

/-! ### `ambCoinEval1`, `coinFinAndHalt_exec`, `Coin1Spec`, `closeCoin1`, & `closeCoin1_single` -/

/-- Ambient-primitive 1-stage `Coin` handle loop over `unifSpec + S₀` (`rfl` with
`liftCoinHandleLoop` when `S₀ = Prim` and `liftCoin = fun X => X`). -/
@[expose] def ambCoinHandleLoop {ιP ι₀ ιG : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG}
    {aOut : Type} [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r : ℕ}
    (liftCoin : OracleComp (unifSpec + Prim) (List Bool × RAMSnapshot r) →
      OracleComp (unifSpec + S₀) (List Bool × RAMSnapshot r))
    (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (S₀ + G)) aOut) :
    ℕ → RAMSnapshot r → OracleComp (unifSpec + S₀) (aOut × RAMSnapshot r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OracleComp (unifSpec + S₀) (aOut × RAMSnapshot r))
    (fun b _ snap => pure (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => do
          let v ← (OracleSpec.query (spec := unifSpec + S₀) (.inl u) :
            OracleComp (unifSpec + S₀) (unifSpec.Range u))
          rec v fuel snap
      | .inr (.inl spq) => do
          let v ← (OracleSpec.query (spec := unifSpec + S₀) (.inr spq) :
            OracleComp (unifSpec + S₀) (S₀.Range spq))
          rec v fuel snap
      | .inr (.inr t) =>
          match fuel with
          | 0 => pure (cAOut.defaultVal, snap)
          | fuel' + 1 => do
              let (outBits, snap') ←
                liftCoin (evalRAMPhase (spec := Prim) w M handleP (tStep t) snap (game.encQ t))
              rec (game.decR t outBits) fuel' snap')
    oa

/-- Ambient-primitive 1-stage `Coin` transducer evaluation over `unifSpec + S₀`. -/
@[expose] def ambCoinEval1 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (liftCoin : ∀ {α : Type}, OracleComp (unifSpec + Prim) α → OracleComp (unifSpec + S₀) α)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G Prim T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (S₀ + G)) aOut) (x : In) (qFuel : ℕ) :
    OracleComp (unifSpec + S₀) Out := do
  let (aBits, snap₀) ←
    liftCoin (evalRAMPhase (spec := Prim) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
      (ws.cIn.encode x))
  let (b, snap₁) ←
    ambCoinHandleLoop liftCoin wd M R.handleP (stepFuel wd R.tStep R.tStepK ws.game) ws.game
      ws.cAOut (A (ws.cAIn.decodeOut aBits)) qFuel snap₀
  let (outBits, _) ←
    liftCoin (evalRAMPhase (spec := Prim) wd M R.finishP R.tFin snap₁ (ws.cAOut.encode b))
  pure (ws.cOut.decodeOut outBits)

@[simp] theorem ambCoinEval1_id_eq_liftCoin1 {ιP ιG ιT : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G Prim T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel : ℕ) :
    ambCoinEval1 (S₀ := Prim) (fun X => X) R wd M ws A x qFuel =
      liftCoin1 R wd M ws A x qFuel := rfl

private theorem simPrimCoin_liftPrimInrCoin_comm {ιB ιP : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {α : Type}
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (X : OracleComp (unifSpec + Prim) α) :
    simulateQ (simPrimCoin (fun q : (Base + Prim).Domain => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p))
      (simulateQ (liftPrimInrCoin Base Prim) X) = simulateQ (simPrimCoin primImpl) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q' mx' ih' =>
      rcases q' with u | p <;> simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrCoin, simPrimCoin] <;>
        exact bind_congr fun r => ih' r

private theorem simPrimCoin_liftM_probComp {ιP : Type} {Prim : OracleSpec ιP} {α : Type}
    (primImpl : QueryImpl Prim ProbComp) (m : ProbComp α) :
    simulateQ (simPrimCoin primImpl) (liftM m : OracleComp (unifSpec + Prim) α) = m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change simulateQ (simPrimCoin primImpl) ((OracleSpec.query (spec := unifSpec + Prim) (.inl u) :
        OracleComp (unifSpec + Prim) (unifSpec.Range u)) >>= fun v => (liftM (mx v) : OracleComp (unifSpec + Prim) α)) = _
      simp only [simulateQ_bind, simulateQ_spec_query, simPrimCoin]; exact bind_congr fun v => ih v

theorem simulateQ_simPrimCoin_ambCoinHandleLoop_l3 {ιB ιP ιG : Type}
    {Base : OracleSpec ιB} {Prim : OracleSpec ιP} {G : OracleSpec ιG} {aOut : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + ((Base + Prim) + G)) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    let sumImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p
    simulateQ (simPrimCoin sumImpl)
      (ambCoinHandleLoop (fun X => simulateQ (liftPrimInrCoin Base Prim) X)
        w M handleP tStep game cAOut oa fuel snap) =
    simulateQ (simPrimCoin primImpl)
      (runRAMHandleLoop (W_chal := Prim) w M handleP tStep game cAOut
        (simulateQ (simPrimAdv sumImpl G) oa) fuel snap) := by
  intro sumImpl
  have hLiftM : ∀ {α : Type} (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (f₀ : ℕ) (sn : RAMSnapshot r),
      runRAMHandleLoop (W_chal := Prim) w M handleP tStep game cAOut ((liftM m : OracleComp (unifSpec + G) α) >>= k) f₀ sn =
        (liftM m : OracleComp (unifSpec + Prim) α) >>= fun a =>
          runRAMHandleLoop (W_chal := Prim) w M handleP tStep game cAOut (k a) f₀ sn := by
    intro α m k f₀ sn; induction m using OracleComp.inductionOn with
    | pure a => simp
    | query_bind u mx ih =>
        change runRAMHandleLoop w M handleP tStep game cAOut
            ((OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _) >>= fun v => (liftM (mx v) : OracleComp (unifSpec + G) α) >>= k) f₀ sn =
          ((OracleSpec.query (spec := unifSpec + Prim) (.inl u) : OracleComp (unifSpec + Prim) _) >>= fun v => (liftM (mx v) : OracleComp (unifSpec + Prim) α) >>= fun a => runRAMHandleLoop w M handleP tStep game cAOut (k a) f₀ sn)
        dsimp only [runRAMHandleLoop]; simp only [OracleComp.construct_query_bind]; exact bind_congr fun v => ih v
  induction oa using OracleComp.inductionOn generalizing fuel snap with
  | pure b => rfl
  | query_bind q mx ih =>
      rcases q with u | (bp | gq)
      · change simulateQ (simPrimCoin sumImpl) ((liftM (OracleSpec.query (spec := unifSpec + (Base + Prim)) (.inl u)) : OracleComp _ _) >>= fun v => ambCoinHandleLoop _ w M handleP tStep game cAOut (mx v) fuel snap) =
          simulateQ (simPrimCoin primImpl) ((liftM (OracleSpec.query (spec := unifSpec + Prim) (.inl u)) : OracleComp _ _) >>= fun v => runRAMHandleLoop w M handleP tStep game cAOut (simulateQ (simPrimAdv sumImpl G) (mx v)) fuel snap)
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimCoin]; exact bind_congr fun v => ih v fuel snap
      · change simulateQ (simPrimCoin sumImpl) ((liftM (OracleSpec.query (spec := unifSpec + (Base + Prim)) (.inr bp)) : OracleComp _ _) >>= fun v => ambCoinHandleLoop _ w M handleP tStep game cAOut (mx v) fuel snap) =
          simulateQ (simPrimCoin primImpl) (runRAMHandleLoop w M handleP tStep game cAOut ((liftM (sumImpl bp) : OracleComp (unifSpec + G) _) >>= fun v => simulateQ (simPrimAdv sumImpl G) (mx v)) fuel snap)
        rw [hLiftM, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simPrimCoin, simPrimCoin_liftM_probComp]
        exact bind_congr fun v => ih v fuel snap
      · cases fuel with
        | zero => rfl
        | succ fuel' =>
            change simulateQ (simPrimCoin sumImpl) (simulateQ (liftPrimInrCoin Base Prim) (evalRAMPhase (spec := Prim) w M handleP (tStep gq) snap (game.encQ gq)) >>= fun p => ambCoinHandleLoop _ w M handleP tStep game cAOut (mx (game.decR gq p.1)) fuel' p.2) =
              simulateQ (simPrimCoin primImpl) (evalRAMPhase (spec := Prim) w M handleP (tStep gq) snap (game.encQ gq) >>= fun p => runRAMHandleLoop w M handleP tStep game cAOut (simulateQ (simPrimAdv sumImpl G) (mx (game.decR gq p.1))) fuel' p.2)
            have hComm : simulateQ (simPrimCoin sumImpl) (simulateQ (liftPrimInrCoin Base Prim) (evalRAMPhase (spec := Prim) w M handleP (tStep gq) snap (game.encQ gq))) =
              simulateQ (simPrimCoin primImpl) (evalRAMPhase (spec := Prim) w M handleP (tStep gq) snap (game.encQ gq)) :=
              simPrimCoin_liftPrimInrCoin_comm baseImpl primImpl _
            rw [simulateQ_bind, simulateQ_bind, hComm]
            exact bind_congr fun (p : List Bool × RAMSnapshot r) => ih (game.decR gq p.1) fuel' p.2

theorem simulateQ_simPrimCoin_ambCoinEval1_l3 {ιB ιP ιG ιT : Type}
    {Base : OracleSpec.{0, 0} ιB} {Prim : OracleSpec.{0, 0} ιP}
    {G : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G Prim T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + ((Base + Prim) + G)) aOut) (x : In) (qFuel : ℕ) :
    let sumImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p
    simulateQ (simPrimCoin sumImpl)
      (ambCoinEval1 (fun X => simulateQ (liftPrimInrCoin Base Prim) X) R wd M ws A x qFuel) =
    simulateQ (simPrimCoin primImpl)
      (R.evalKernel wd M ws (fun a => simulateQ (simPrimAdv sumImpl G) (A a)) x qFuel) := by
  intro sumImpl
  have hComm : ∀ {α : Type} (X : OracleComp (unifSpec + Prim) α),
      simulateQ (simPrimCoin sumImpl) (simulateQ (liftPrimInrCoin Base Prim) X) = simulateQ (simPrimCoin primImpl) X :=
    fun X => simPrimCoin_liftPrimInrCoin_comm baseImpl primImpl X
  unfold ambCoinEval1 OracleRAMTransducer.evalKernel
  rw [simulateQ_bind, simulateQ_bind, hComm]
  refine bind_congr fun ⟨aBits, snap₀⟩ => ?_
  have hLoop : simulateQ (simPrimCoin sumImpl)
      (ambCoinHandleLoop (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M R.handleP
        (stepFuel wd R.tStep R.tStepK ws.game) ws.game ws.cAOut (A (ws.cAIn.decodeOut aBits)) qFuel snap₀) =
      simulateQ (simPrimCoin primImpl)
      (runRAMHandleLoop (W_chal := Prim) wd M R.handleP (stepFuel wd R.tStep R.tStepK ws.game) ws.game ws.cAOut
        (simulateQ (simPrimAdv sumImpl G) (A (ws.cAIn.decodeOut aBits))) qFuel snap₀) :=
    simulateQ_simPrimCoin_ambCoinHandleLoop_l3 baseImpl primImpl wd M R.handleP _ ws.game ws.cAOut _ qFuel snap₀
  rw [simulateQ_bind, simulateQ_bind, hLoop]
  refine bind_congr fun ⟨b, snap₁⟩ => ?_
  rw [simulateQ_bind, simulateQ_bind, hComm]
  exact bind_congr fun _ => by simp only [simulateQ_pure]

/-- Shared finish + `canonBoolHaltCode` tail for `closeCoin1` and `closeCoin2`: from `loadFinPC`,
loads `[b]` (`sBit j`) into `stageBank w j`, executes `finishP`, and halts cleanly with `[b_out]`. -/
private theorem coinFinAndHalt_exec_at15 {ιP ι₀ : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (hLawPrim : LawfulBitCodec Prim.Domain)
    {r₀ r_A w slotWords maxTime abortPC faultPC loadFinPC finCallPC topHDonePC finCallerID : ℕ}
    {retTargets : List ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (finishP : RAMProgram r₀) {tFin QFin : ℕ} (Q_fin : CoinPhaseQSpec)
    (decodeOut : List Bool → Bool)
    (hOutDec : ∀ bs : List Bool, decodeOut bs = decodeOrDefault false bs)
    (G_geom : BankGeom w slotWords)
    (hMode : ModeSpec .one S₀ w clsPredOne)
    (hCaller : finCallerID < retTargets.length)
    (hRetEq : retTargets[finCallerID]'hCaller = relocCallDispPC (loadFinPC + 4) finishP)
    (H : HubCtx hrChain w maxTime abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (hCallerFit : Fits w finCallerID)
    (hSitesFin : (advQuerySitesAux 0 finishP).length < 2 ^ w)
    (hTFinBank : tFin ≤ bankSz w)
    (hwTFin : w * tFin < 2 ^ w)
    (hProgLoad : ProgAt p loadFinPC (loadBoolForStageCode w j))
    (hProgFin : ProgAt p (loadFinPC + 4)
      (relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
        (loadFinPC + 4) finCallPC topHDonePC faultPC finishP))
    (hProgFinCall : ProgAt p finCallPC (coinQCallCode finCallerID (CE.rawPrimHubPC 14)))
    (hProgHalt : ProgAt p topHDonePC (canonBoolHaltCode w slotWords topHDonePC))
    {snap : RAMSnapshot r₀} (b : Bool) {cap0 : ℕ} (c_lf : RAMCfg (linkRegs rChain r_A))
    (hFitsSnap : RAMDataFits w snap.data)
    (hHaltsFin : RAMPhaseHaltsStepAt Prim w finishP tFin QFin (bankSz w) bPrim
      (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b])
    (hCanonFin : RAMPhaseCanonQueriesWhere Prim w
      (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
      finishP tFin bPrim snap [b])
    (hQBFin : CoinPhaseQBound Prim w bPrim finishP tFin Q_fin snap [b])
    (hGLf : GlobalStateInv w c_lf)
    (hpcLf : c_lf.pc = loadFinPC)
    (hC0Lf : c_lf.data.regs (capReg 0) = cap0)
    (hBitLf : c_lf.data.regs (sBit j) = (if b then 1 else 0))
    (hRegsLf : ∀ idx : Fin r₀, c_lf.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx)
    (hMemLf : ∀ u < bankSz w, c_lf.data.mem (stageBank w j + u) = snap.data.mem u)
    (hTimeLf : c_lf.time + 4 + coinPhaseCost w (retTargets.length - 1) tFin Q_fin + 10 ≤ maxTime) :
    CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1))
      (fun o_L y =>
        ∃ (out : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (y' : Bool) (rem : List Bool),
          o_L = some (out, c_end) ∧
          c_end.time ≤ maxTime ∧
          (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
          BitCodec.decode (α := Bool) out = some (y', rem) ∧
          y' = y)
      cap0 0
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w p maxTime c_lf))
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none finishP tFin snap [b]) >>=
          fun (outBits, _) => pure (decodeOut outBits))) := by
  have hj8 := j.isLt; have hPow := G_geom.pow_eq
  obtain ⟨c_fu, hExLF, hGFu, hpcFu, hMemInFu, _, _, htFu, hFrFu⟩ :=
    loadBoolForStageCode_exec (spec := S₀) (maxTime := maxTime) j G_geom hProgLoad snap b c_lf hpcLf hGLf hBitLf hMemLf (by omega)
  rw [hExLF, simulateQ_bind, show (fun x : List Bool × RAMSnapshot r₀ => simulateQ (restrictAnsAt (spec := S₀) bS₀) (pure (decodeOut x.1))) = (fun x => pure (decodeOut x.1)) from funext fun _ => rfl]
  exact coinPhase_exec CE hLawPrim j hr₀ finishP Q_fin G_geom hMode hCaller hRetEq H hCallerFit
    hSitesFin hTFinBank hwTFin hProgFin hProgFinCall _ (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) 10
    (fun x => pure (decodeOut x.1))
    (fun out₀ _ _ c_ex _ _ hGEx _ _ _ _ hpcEx ⟨hALEx, _⟩ _ hAPHiEx hUnpEx _ _ hTimeEx => by
      have hBankEnd : stageBank w j + bankSz w ≤ 12 * bankSz w := stageBank_end j
      obtain ⟨c_end, hsEnd, htEnd, _, hTcEnd, hDecEnd⟩ :=
        canonBoolHaltCode_exec_at15 (spec := S₀) (maxTime := maxTime) G_geom hProgHalt (decodeOut out₀) c_ex hpcEx hGEx
          (by rw [hALEx]; unfold Fits; omega) (fun x hx => by rw [hALEx] at hx; have := (Finset.mem_Ico.1 hx).2; omega)
          (by rw [hALEx, hUnpEx, hOutDec]) (by omega)
      rw [hsEnd, simulateQ_pure]; exact CoupPureQB.pure ⟨[decodeOut out₀], c_end, decodeOut out₀, [], rfl, by omega, hTcEnd, hDecEnd, rfl⟩)
    hFitsSnap hHaltsFin hCanonFin hQBFin hGFu trivial ((hFrFu (capReg 0) (by linker_ne) (by linker_ne)).trans hC0Lf) hpcFu
    (fun idx => (hFrFu _ (by linker_ne) (by linker_ne)).trans (hRegsLf idx)) hMemInFu (by omega)



/-- Validated specification for closing an outer 1-stage `Prim`-only distinguisher `R` around a
`Ctx`-indexed `AdvSub` family `sub` at stage `j : Fin 8` (`aIn = Unit`, covering `hop2PrgRedK`,
`epoch0Red`, and `uniformStartRed` across both L2 and L3/Main). -/
structure Coin1Spec {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type}
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    (Inv : Ctx → ℕ → RAMSnapshot R.r → Prop) : Prop where
  hLawPrim : LawfulBitCodec Prim.Domain
  hAOutEnc : ∀ b : Bool, ws.cAOut.encode b = [b]
  hAOutDef : ws.cAOut.defaultVal = false
  hOutDec : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault false bs
  hGameEnc : ∀ gq : G_in.Domain, ws.game.encQ gq = BitCodec.encode gq
  hSlotIn : wordsFor w n_in ≤ slotWords
  hFitIn : Fits w n_in
  hInFits : StageInFits w slotWords j.val inMode
  hInSmall : StageInSmall w slotWords inMode
  hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain r_A)),
    InitBelow w (initP0 o) j.val c →
    unpackWords w c.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
    stageInBits w slotWords c.data.mem inMode = ws.cIn.encode (toIn o rc)
  hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
    initP0 o m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) →
    initP0 o m₂ r₂
  hSitesInit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesHandle : (advQuerySitesAux 0 R.handleP).length < 2 ^ w
  hSitesFin : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hTInitBank : R.tInit ≤ bankSz w
  hwTInit : w * R.tInit < 2 ^ w
  hTStepBank : R.tStep ≤ bankSz w
  hwTStep : w * R.tStep < 2 ^ w
  hTFinBank : R.tFin ≤ bankSz w
  hwTFin : w * R.tFin < 2 ^ w
  hQFuelFit : Fits w qFuel
  hQFuelSmall : qFuel < immCapC
  hInit : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256),
    RAMPhaseHaltsStepAt Prim w R.initP R.tInit Q_init.qPrim (bankSz w)
      bPrim (fun s => ∀ a ∈ s, a < bankSz w)
      (fun _ snap₀ => Inv o qFuel snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn.encode (toIn o rc)) ∧
    RAMPhaseCanonQueriesWhere Prim w
      (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
      R.initP R.tInit bPrim (RAMSnapshot.empty R.r) (ws.cIn.encode (toIn o rc)) ∧
    CoinPhaseQBound Prim w bPrim R.initP R.tInit Q_init
      (RAMSnapshot.empty R.r) (ws.cIn.encode (toIn o rc))
  hStep : ∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R.r),
    Inv o (fuel + 1) snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      let T_g := stepFuel w R.tStep R.tStepK ws.game gq
      RAMPhaseHaltsStepAt Prim w R.handleP T_g Q_step.qPrim (bankSz w)
        bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun outBits snap' =>
          outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧
          Inv o fuel snap')
        snap (ws.game.encQ gq) ∧
      RAMPhaseCanonQueriesWhere Prim w
        (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        R.handleP T_g bPrim snap (ws.game.encQ gq) ∧
      CoinPhaseQBound Prim w bPrim R.handleP T_g Q_step snap (ws.game.encQ gq)
  hFin : ∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R.r),
    Inv o fuel snap →
    ∀ b : Bool,
      RAMPhaseHaltsStepAt Prim w R.finishP R.tFin Q_fin.qPrim (bankSz w)
        bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ _ => True) snap [b] ∧
      RAMPhaseCanonQueriesWhere Prim w
        (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        R.finishP R.tFin bPrim snap [b] ∧
      CoinPhaseQBound Prim w bPrim R.finishP R.tFin Q_fin snap [b]

private theorem support_simulateQ_subset_univ {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {α : Type}
    (impl : QueryImpl spec₁ (OracleComp spec₂))
    (Y : OracleComp spec₁ α) :
    support (simulateQ impl Y) ⊆ support Y := by
  induction Y using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      intro x hx
      rw [simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨a, _, hx'⟩ := hx
      rw [mem_support_bind_iff]
      exact ⟨a, by simp, ih a hx'⟩

/-- Generic CPS folding identity for `ambCoinHandleLoop` over `primEnv_l2Coin S₀ bS₀`
(instantiated by both `foldSub_coin1_eq` and Stage-2 of `foldSub_coin2_eq`). -/
private theorem foldSub_coinHandleLoop_eq {ιP ι₀ ιG : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in w r Q_step S_sp : ℕ} {qPredIn : G_in.Domain → Prop}
    (handleP : RAMProgram r) (tStep : G_in.Domain → ℕ)
    (game : GameWireCodec G_in) (cAOut : WireCodec Bool)
    (finCont : Bool × RAMSnapshot r → OracleComp (unifSpec + S₀) Bool)
    {St : Type} (mkSt : ℕ → RAMSnapshot r → St)
    (stepG : (gq : G_in.Domain) → St →
      (({ a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } → St →
          OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool) →
        OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool))
    (kh : Bool → St → OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool)
    (Inv : ℕ → RAMSnapshot r → Prop)
    (hKh : ∀ b f sn, kh b (mkSt f sn) = simulateQ (restrictAnsAt (spec := S₀) bS₀) (finCont (b, sn)))
    (hZero : ∀ gq sn K, stepG gq (mkSt 0 sn) K =
      simulateQ (restrictAnsAt (spec := S₀) bS₀) (finCont (cAOut.defaultVal, sn)))
    (hSucc : ∀ gq f' sn K, stepG gq (mkSt (f' + 1) sn) K =
      simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none handleP (tStep gq) sn (game.encQ gq))) >>=
        fun (outBits, snap') =>
          if hSh : ShortAnsAt G_in ansG_in gq (game.decR gq outBits) then
            K ⟨game.decR gq outBits, hSh⟩ (mkSt f' snap')
          else pure false)
    (hStep : ∀ f' sn, Inv (f' + 1) sn → ∀ gq, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      RAMPhaseHaltsStepAt Prim w handleP (tStep gq) Q_step S_sp bPrim (fun s => ∀ a ∈ s, a < S_sp)
        (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧ Inv f' snap') sn (game.encQ gq))
    (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool)
    (hShortOA : AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa)
    (fuel : ℕ) (snap : RAMSnapshot r) (hInv : Inv fuel snap) :
    foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
      (mkSt fuel snap) =
    simulateQ (restrictAnsAt (spec := S₀) bS₀)
      (ambCoinHandleLoop CE.liftCoin w RAMMacros.none handleP tStep game cAOut oa fuel snap >>= finCont) := by
  induction oa using OracleComp.inductionOn generalizing fuel snap with
  | pure b =>
      dsimp only [ambCoinHandleLoop]
      simp only [simulateQ_pure, foldSub_pure, OracleComp.construct_pure, pure_bind, hKh]
  | query_bind q mx ih =>
      rcases q with u | (spq | gq)
      · change ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt S₀ bS₀) (.inl u)) : OracleComp _ _) >>= fun v =>
            foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
              (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) (mx v)) (mkSt fuel snap)) =
          simulateQ (restrictAnsAt (spec := S₀) bS₀) (((liftM (OracleSpec.query (spec := unifSpec + S₀) (.inl u)) : OracleComp _ _) >>= fun v =>
            ambCoinHandleLoop CE.liftCoin w RAMMacros.none handleP tStep game cAOut (mx v) fuel snap) >>= finCont)
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        exact bind_congr fun v => ih v (hShortOA v) fuel snap hInv
      · change foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
            (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in))
              ((liftM (OracleSpec.query (spec := unifSpec + (S₀ + G_in)) (.inr (.inl spq))) : OracleComp _ _) >>= mx)) (mkSt fuel snap) =
          simulateQ (restrictAnsAt (spec := S₀) bS₀) (((liftM (OracleSpec.query (spec := unifSpec + S₀) (.inr spq)) : OracleComp _ _) >>= fun v =>
            ambCoinHandleLoop CE.liftCoin w RAMMacros.none handleP tStep game cAOut (mx v) fuel snap) >>= finCont)
        rw [simulateQ_bind, simulateQ_spec_query, bind_assoc, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictAnsAt]; simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        change ((primEnv_l2Coin S₀ bS₀).simPrim spq >>= fun ans =>
          foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
            (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) (mx ans.1)) (mkSt fuel snap)) = _
        dsimp only [primEnv_l2Coin]; exact bind_congr fun ans => ih ans.1 (hShortOA ans.1 ans.2) fuel snap hInv
      · obtain ⟨hGQPred, hGQLen, hNextShort⟩ := hShortOA
        change foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
            (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in))
              ((liftM (OracleSpec.query (spec := unifSpec + (S₀ + G_in)) (.inr (.inr gq))) : OracleComp _ _) >>= mx)) (mkSt fuel snap) = _
        rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        change stepG gq (mkSt fuel snap) (fun ans st' =>
          foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
            (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) (mx ans.1)) st') = _
        cases fuel with
        | zero => dsimp only [ambCoinHandleLoop]; simp only [OracleComp.construct_query_bind, pure_bind, hZero]
        | succ fuel' =>
            rw [hSucc]
            change _ = simulateQ (restrictAnsAt (spec := S₀) bS₀)
              ((CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none handleP (tStep gq) snap (game.encQ gq)) >>=
                fun p => ambCoinHandleLoop CE.liftCoin w RAMMacros.none handleP tStep game cAOut
                  (mx (game.decR gq p.1)) fuel' p.2) >>= finCont)
            rw [bind_assoc, simulateQ_bind]
            refine bind_congr_of_mem_support _ fun ⟨outBits, snap'⟩ hSupp => ?_
            have hSupp0 : (outBits, snap') ∈ support (simulateQ (restrictAnsAt (spec := Prim) bPrim)
                (evalRAMPhase (spec := Prim) w RAMMacros.none handleP (tStep gq) snap (game.encQ gq))) := by
              rw [CE.restrict_liftCoin_eq] at hSupp; exact support_simulateQ_subset_univ _ _ hSupp
            obtain ⟨hOutLen, hPairEnc, hInvNext⟩ :=
              support_restrictAnsAt_evalRAMPhase_of_halts (hStep fuel' snap hInv gq hGQLen hGQPred) (outBits, snap') hSupp0
            have hSh : ShortAnsAt G_in ansG_in gq (game.decR gq outBits) :=
              shortAnsAt_of_pair_encode_append hOutLen hPairEnc
            simp only [hSh, ↓reduceDIte]
            exact ih (game.decR gq outBits) (hNextShort _ hSh) fuel' snap' hInvNext

/-- CPS folding identity for `ambCoinHandleLoop` over `primEnv_l2Coin S₀ bS₀`. -/
private theorem foldSub_coin1_eq {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in Prim T In Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : CoinPhaseQSpec}
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R
      hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (o : Ctx) (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool)
    (hShortOA : AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa)
    (fuel : ℕ) (snap : RAMSnapshot R.r) (hInv : Inv o fuel snap) :
    let stepG : (gq : G_in.Domain) → (ℕ × RAMSnapshot R.r) →
        (({ a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } → (ℕ × RAMSnapshot R.r) →
            OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool) →
          OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool) :=
      fun gq fs K_after =>
        match fs.1 with
        | 0 => simulateQ (restrictAnsAt (spec := S₀) bS₀)
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin fs.2 [false]) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
        | fuel' + 1 => simulateQ (restrictAnsAt (spec := S₀) bS₀)
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.handleP
              (stepFuel w R.tStep R.tStepK ws.game gq) fs.2 (ws.game.encQ gq))) >>=
            fun (outBits, snap') =>
              if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq outBits) then
                K_after ⟨ws.game.decR gq outBits, hSh⟩ (fuel', snap')
              else pure false
    let kh : Bool → (ℕ × RAMSnapshot R.r) → OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool :=
      fun b fs => simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin fs.2 [b]) >>=
          fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa) (fuel, snap) =
    simulateQ (restrictAnsAt (spec := S₀) bS₀)
      (ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handleP
        (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa fuel snap >>=
        fun (b, snap₁) => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₁
          (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)) :=
  foldSub_coinHandleLoop_eq CE (w := w) (Q_step := Q_step.qPrim) (S_sp := bankSz w)
    R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
    (fun (b, snap₁) => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₁
      (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    Prod.mk _ _ (Inv o)
    (fun b _ _ => by simp only [S.hAOutEnc])
    (fun _ _ _ => by simp only [S.hAOutDef, S.hAOutEnc])
    (fun _ _ _ _ => rfl)
    (fun f' sn hI gq hL hP => (S.hStep o f' sn hI gq hL hP).1) oa hShortOA fuel snap hInv

/-- Assembled single-hub `CapMode.one` program for `closeCoin1` (`dPC = 8, afterDPC = 14`). -/
@[expose] def closeCoin1ProgBody {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel q_prim : ℕ)
    (cBase prolPC entryPC initUnitPC subBasePC handleEntryPC handleUnitPC childHaltPC
     fuelZeroPC loadFinPC finUnitPC initCallPC handleCallPC finCallPC topHDonePC abortPC : ℕ)
    (retTargets : List ℕ) : RAMProgram (linkRegs rChain r_A) :=
  constBootHeader w q_prim 0 0 0 ++
  bootPreBody w prolPC ++
  queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
  primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
  prol.mkCode prolPC entryPC 14 abortPC ++
  ([ .const (sFuel1 j) qFuel ] ++
    stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
  skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
  ([ .branch (.eq (sFuel1 j) regZero) fuelZeroPC,
     .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
    loadGQAtStageBankCode w j (handleEntryPC + 2)) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP ++
  (extractBoolBitCode (sBit j) childHaltPC ++
    [ .jump loadFinPC,
      .const (sBit j) 0 ]) ++
  loadBoolForStageCode w j ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    finUnitPC finCallPC topHDonePC abortPC R.finishP ++
  (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) ++
  canonBoolHaltCode w slotWords topHDonePC ++
  abortHaltCode w slotWords

private theorem coin1_reassoc_right {α : Type}
    (a0 a1 a2 a3 a4 b5 c5 a6 a7 b8 c8 a9 b10 c10 a11 a12 c0 c1 c2 a13 a14 : List α) :
    a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ (b5 ++ c5) ++ a6 ++ a7 ++ (b8 ++ c8) ++ a9 ++
      (b10 ++ c10) ++ a11 ++ a12 ++ (c0 ++ c1 ++ c2) ++ a13 ++ a14 =
    a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (b5 ++ (c5 ++ (a6 ++ (a7 ++ (b8 ++ (c8 ++ (a9 ++
      (b10 ++ (c10 ++ (a11 ++ (a12 ++ (c0 ++ (c1 ++ (c2 ++ (a13 ++ a14))))))))))))))))))) := by
  simp only [List.append_assoc]

private theorem coinTopPrefix_sum_le {ι₀ : Type} {S₀ : OracleSpec ι₀} {bS₀ : S₀.Domain → ℕ}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {Ctx : Type} {r_A w slotWords depth : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords depth initP0 true)
    {q_prim prolPC entryPC abortPC : ℕ} {retTargets : List ℕ}
    (hProlSm : prolPC < immCapC) (hAbSm : abortPC < immCapC)
    (hRetFit : retTargets.length < 2 ^ 64) (hRetSm : ∀ t ∈ retTargets, t < immCapC)
    (hProlEndSm : prolPC + prol.codeLen + 10 < immCapC) (hEntSm : entryPC < immCapC) :
    ((constBootHeader (r_R := rChain) (r_A := r_A) w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
      prol.mkCode prolPC entryPC 14 abortPC).map ramInstrBits).sum ≤
      500 * (462 + 2 * retTargets.length) + prol.instrBitsBound := by
  have hB1C : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hB2C : hubBuf2Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hDispLen : queryDispatchLen .one = 6 := rfl
  have s0 := ramInstrBits_sum_le_of_progSmallC (constBootHeader_progSmallC (r_R := rChain) (r_A := r_A) (w := w) (cap0 := q_prim) (cap1 := 0) (cap2 := 0) (cap3 := 0) G_geom.hw_hi)
  have s1 := ramInstrBits_sum_le_of_progSmallC (bootPreBody_progSmallC (r_A := r_A) G_geom.hw_hi hProlSm)
  have s2 := ramInstrBits_sum_le_of_progSmallC (queryDispatchCode_progSmallC (n_q := 2 ^ w - 1) .one (regALen (r_R := rChain) (r_A := r_A)) regOutLen abortPC 8 G_geom.hw_hi (regSmall_sys _) (regSmall_sys _) hAbSm (by unfold immCapC; decide))
  have s3 := ramInstrBits_sum_le_of_progSmallC (primHubTailCode_progSmallC (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC hB1C hB2C (by unfold immCapC; decide) (by unfold immCapC; decide) hAbSm hRetFit hRetSm)
  have s4 := prol.hInstrBits prolPC entryPC 14 abortPC hProlEndSm hEntSm (by unfold immCapC; decide) hAbSm
  simp only [constBootHeader_length, bootPreBody_length, queryDispatchCode_length, hDispLen, primHubTailCode_length] at s0 s1 s2 s3
  simp only [List.map_append, List.sum_append]; omega

private theorem relocCallUnit_stage_bits_le {r₀ r_A w slotWords : ℕ}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (G_geom : BankGeom w slotWords)
    {unitPC callPC exitPC abortPC : ℕ} (p₀ : RAMProgram r₀)
    (hEnd : unitPC + stageUnitLen r_A j hr₀ p₀ < immCapC)
    (hCall : callPC < immCapC) (hExit : exitPC < immCapC) (hAb : abortPC < immCapC) :
    ((relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      unitPC callPC exitPC abortPC p₀).map ramInstrBits).sum ≤
      ramProgramBits p₀ + 10000 * p₀.length + 1000 := by
  have hj8 := j.isLt
  have hB1C : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  exact relocCallUnit_instrSum_le_len_immCapC (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
    unitPC callPC exitPC abortPC p₀ (G_geom.bank_lt_immCap (by omega))
    (lt_of_le_of_lt (by unfold hubBuf1Addr; omega) hB1C)
    (by rwa [relocCallUnit_stage_length]) hCall hExit hAb

@[expose] def closeCoin1Prog {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel q_prim : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let cBase := skel.numCallers + prol.numCallers
  let hubTailLen := 448 + 2 * (cBase + 3)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  let uInit := stageUnitLen r_A j hr₀ R.initP
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let handleUnitPC := handleEntryPC + 30
  let uHandle := stageUnitLen r_A j hr₀ R.handleP
  let childHaltPC := handleUnitPC + uHandle
  let fuelZeroPC := childHaltPC + 6
  let loadFinPC := childHaltPC + 7
  let finUnitPC := loadFinPC + 4
  let uFin := stageUnitLen r_A j hr₀ R.finishP
  let initCallPC := finUnitPC + uFin
  let handleCallPC := initCallPC + 2
  let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2
  let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC handleUnitPC R.handleP,
      relocCallDispPC finUnitPC R.finishP ]
  closeCoin1ProgBody CE j prol skel R hr₀ inMode qFuel q_prim
    cBase prolPC entryPC initUnitPC subBasePC handleEntryPC handleUnitPC childHaltPC
    fuelZeroPC loadFinPC finUnitPC initCallPC handleCallPC finCallPC topHDonePC abortPC retTargets

private theorem closeCoin1Prog_queryBound {ιP ι₀ : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) {Ctx : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (inMode : StageInMode) (qFuel q_prim T_linked : ℕ) :
    ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP (evalOracleRAM (spec := S₀) w RAMMacros.none
        (closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim) false T_linked rc)
        (fun q => q.isRight = true) q_prim := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  let cBase := skel.numCallers + prol.numCallers; let hubTailLen := 448 + 2 * (cBase + 3)
  let prolPC := 14 + hubTailLen; let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  let uInit := stageUnitLen r_A j hr₀ R.initP; let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen; let handleUnitPC := handleEntryPC + 30
  let uHandle := stageUnitLen r_A j hr₀ R.handleP; let childHaltPC := handleUnitPC + uHandle
  let fuelZeroPC := childHaltPC + 6; let loadFinPC := childHaltPC + 7; let finUnitPC := loadFinPC + 4
  let uFin := stageUnitLen r_A j hr₀ R.finishP; let initCallPC := finUnitPC + uFin
  let handleCallPC := initCallPC + 2; let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2; let abortPC := topHDonePC + 8
  have hDispLen : queryDispatchLen .one = 6 := rfl
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe14 : ∀ t, 14 ≤ t → tgtOK t := fun _ ht => validCapTarget_ge .one ht
  have hGeProl : 14 ≤ prolPC := Nat.le_add_right _ _
  have hGeEnt : 14 ≤ entryPC := le_trans hGeProl (Nat.le_add_right _ _)
  have hGeIU : 14 ≤ initUnitPC := le_trans hGeEnt (by omega)
  have hGeSub : 14 ≤ subBasePC := le_trans hGeIU (Nat.le_add_right _ _)
  have hGeHE : 14 ≤ handleEntryPC := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeHU : 14 ≤ handleUnitPC := le_trans hGeHE (Nat.le_add_right _ _)
  have hGeCH : 14 ≤ childHaltPC := le_trans hGeHU (Nat.le_add_right _ _)
  have hGeLF : 14 ≤ loadFinPC := le_trans hGeCH (Nat.le_add_right _ _)
  have hGeFU : 14 ≤ finUnitPC := le_trans hGeLF (Nat.le_add_right _ _)
  have hGeIC : 14 ≤ initCallPC := le_trans hGeFU (Nat.le_add_right _ _)
  have hGeHC : 14 ≤ handleCallPC := le_trans hGeIC (Nat.le_add_right _ _)
  have hGeFC : 14 ≤ finCallPC := le_trans hGeHC (Nat.le_add_right _ _)
  have hGeHD : 14 ≤ topHDonePC := le_trans hGeFC (Nat.le_add_right _ _)
  have hGeAb : 14 ≤ abortPC := le_trans hGeHD (Nat.le_add_right _ _)
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP, relocCallDispPC handleUnitPC R.handleP, relocCallDispPC finUnitPC R.finishP ]
  let postBody :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
    prol.mkCode prolPC entryPC 14 abortPC ++
    ([ .const (sFuel1 j) qFuel ] ++ stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
    skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
    ([ .branch (.eq (sFuel1 j) regZero) fuelZeroPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++ loadGQAtStageBankCode w j (handleEntryPC + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP ++
    (extractBoolBitCode (sBit j) childHaltPC ++ [ .jump loadFinPC, .const (sBit j) 0 ]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) finUnitPC finCallPC topHDonePC abortPC R.finishP ++
    (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) ++
    canonBoolHaltCode w slotWords topHDonePC ++ abortHaltCode w slotWords
  have hpEq : closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++ postBody := by
    dsimp only [closeCoin1Prog, closeCoin1ProgBody, postBody, cBase, hubTailLen, prolPC, entryPC,
      initUnitPC, uInit, subBasePC, handleEntryPC, handleUnitPC, uHandle, childHaltPC, fuelZeroPC,
      loadFinPC, finUnitPC, uFin, initCallPC, handleCallPC, finCallPC, topHDonePC, abortPC, retTargets]
    simp only [List.append_assoc]
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK postBody := by
    have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have rBit : (!isProtectedCapReg (sBit (r_A := r_A) j)) = true := by rw [pBit]; rfl
    dsimp only [postBody]; repeat' (with_reducible apply progAllowed_append)
    · exact primHubTailCode_progAllowed hrChain _ _ 8 14 retTargets abortPC (validCapTarget_8 .one)
        (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t ht) fun t ht => by
          dsimp [retTargets] at ht; simp only [List.mem_append] at ht; rcases ht with (ht1 | ht2) | ht3
          · exact hTgtGe14 t (le_trans hGeSub (skel.hRetBounds subBasePC t ht1).1)
          · exact hTgtGe14 t (le_trans hGeProl (prol.hRetBounds prolPC t ht2).1)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
            rcases ht3 with rfl | rfl | rfl
            · exact hTgtGe14 _ (le_trans hGeIU (relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP).1)
            · exact hTgtGe14 _ (le_trans hGeHU (relocCallDispPC_bounds (r_A := r_A) j hr₀ handleUnitPC R.handleP).1)
            · exact hTgtGe14 _ (le_trans hGeFU (relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP).1)
    · exact prol.hProgAllowed prolPC entryPC 14 abortPC (hTgtGe14 _ hGeEnt) (fun _ _ => hTgtGe14 _ (Nat.le_add_right 14 _)) (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t (le_trans hGeProl ht))
    · simp [ProgAllowed, InstrAllowed, pF1]
    · exact stageInCode_progAllowed w slotWords j.val (stageBank w j) (entryPC + 1) inMode (fun t ht _ => hTgtGe14 t (le_trans hGeEnt (le_trans (Nat.le_succ _) ht)))
    · exact relocCallUnit_progAllowed _ _ _ initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP (hTgtGe14 _ hGeIC) (hTgtGe14 _ (le_trans hGeSub (Nat.le_add_right _ _))) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeIU ht))
    · exact skel.hProgAllowed subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC (hTgtGe14 _ hGeHE) (hTgtGe14 _ hGeCH) (hTgtGe14 _ (CE.AE.PE.hMidHubOff 14).1) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeSub ht)) (fun t ht => hTgtGe14 t (le_trans (by decide : 14 ≤ 21) ht))
    · have hFZ := hTgtGe14 fuelZeroPC (le_trans hGeCH (Nat.le_add_right _ _)); simp [ProgAllowed, InstrAllowed, pF1, hFZ]
    · exact loadGQAtStageBankCode_progAllowed w j (handleEntryPC + 2) (fun t ht _ => hTgtGe14 t (le_trans hGeHE (le_trans (Nat.le_add_right _ 2) ht)))
    · exact relocCallUnit_progAllowed _ _ _ handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP (hTgtGe14 _ hGeHC) (hTgtGe14 _ (le_trans hGeSub (Nat.le_add_right _ _))) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeHU ht))
    · exact extractBoolBitCode_progAllowed (sBit j) childHaltPC rBit (hTgtGe14 _ (le_trans hGeCH (Nat.le_add_right _ _)))
    · have hLF := hTgtGe14 loadFinPC hGeLF; simp [ProgAllowed, InstrAllowed, pBit, hLF]
    · exact loadBoolForStageCode_progAllowed w j
    · exact relocCallUnit_progAllowed _ _ _ finUnitPC finCallPC topHDonePC abortPC R.finishP (hTgtGe14 _ hGeFC) (hTgtGe14 _ hGeHD) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeFU ht))
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ (CE.hRawHubOff 14).1)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ (CE.hRawHubOff 14).1)
    · exact coinQCallCode_progAllowed _ _ (hTgtGe14 _ (CE.hRawHubOff 14).1)
    · exact canonBoolHaltCode_progAllowed w slotWords topHDonePC (hTgtGe14 _ (le_trans hGeHD (Nat.le_add_right _ _)))
    · exact abortHaltCode_progAllowed w slotWords
  intro rc; rw [hpEq]
  exact singleHub_isQueryBoundP_one S₀ hw1 (by rw [bootPreBody_length, hDispLen]; exact hGeAb) (bootPreBody_progAllowed w prolPC hGeProl) hPostAllow false rc

private theorem closeCoin1Prog_instrBits {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec) {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (525 + 2 * (skel.numCallers + prol.numCallers)) + 30000
    ramProgramBits (closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim) + (BitCodec.encode false).length ≤ D_linked := by
  intro D_linked; have hj8 := j.isLt
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  obtain ⟨uHandle, huHandle⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handleP := ⟨_, rfl⟩
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  rw [← huInit, ← huHandle, ← huFin] at hProgLenSmall
  let cBase := skel.numCallers + prol.numCallers
  let prolPC := 14 + (448 + 2 * (cBase + 3)); let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen; let handleUnitPC := handleEntryPC + 30
  let childHaltPC := handleUnitPC + uHandle
  let fuelZeroPC := childHaltPC + 6; let loadFinPC := childHaltPC + 7; let finUnitPC := loadFinPC + 4
  let initCallPC := finUnitPC + uFin
  let handleCallPC := initCallPC + 2; let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2; let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP, relocCallDispPC handleUnitPC R.handleP, relocCallDispPC finUnitPC R.finishP ]
  have hAllPC : abortPC + 15 < immCapC := by
    dsimp only [abortPC, topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC, loadFinPC, childHaltPC,
      handleUnitPC, handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC, cBase]; omega
  have hEO := skel.hEntryOff; have hQO := skel.hQRetOff
  have h2_64_imm : 2 ^ 64 ≤ immCapC := by unfold immCapC; decide
  have hMidSm : CE.AE.PE.midPrimHubPC 14 < immCapC := lt_of_lt_of_le (by have := CE.AE.PE.hMidHubOff 14; omega) h2_64_imm
  have hRawSm : CE.rawPrimHubPC 14 < immCapC := lt_of_lt_of_le (by have := CE.hRawHubOff 14; omega) h2_64_imm
  have hRetLen : retTargets.length = cBase + 3 := by simp [retTargets, skel.hRetLen, prol.hRetLen, cBase]; omega
  have hRetAllSm : ∀ t ∈ retTargets, t < immCapC := fun t ht => by
    have b0 := relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP
    have b1 := relocCallDispPC_bounds (r_A := r_A) j hr₀ handleUnitPC R.handleP
    have b2 := relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP
    dsimp [retTargets] at ht; simp only [List.mem_append] at ht; rcases ht with (ht1 | ht2) | ht3
    · have := (skel.hRetBounds subBasePC t ht1).2; omega
    · have := (prol.hRetBounds prolPC t ht2).2; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3; rcases ht3 with rfl | rfl | rfl <;> omega
  obtain ⟨p, hpDef⟩ : ∃ p, p = closeCoin1ProgBody CE j prol skel R hr₀ inMode qFuel q_prim
      cBase prolPC entryPC initUnitPC subBasePC handleEntryPC handleUnitPC childHaltPC
      fuelZeroPC loadFinPC finUnitPC initCallPC handleCallPC finCallPC topHDonePC abortPC retTargets := ⟨_, rfl⟩
  have hDispLen : queryDispatchLen .one = 6 := rfl
  have hpLen : p.length = abortPC + 3 := by
    rw [hpDef]; unfold closeCoin1ProgBody
    simp only [List.length_append, constBootHeader_length, bootPreBody_length, queryDispatchCode_length, hDispLen,
      primHubTailCode_length, hRetLen, prol.hCodeLen, stageInCode_length, relocCallUnit_stage_length, ← huInit, ← huHandle, ← huFin, skel.hCodeLen,
      loadGQAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length, coinQCallCode_length,
      canonBoolHaltCode_length, abortHaltCode_length, List.length_cons, List.length_nil]
    dsimp only [abortPC, topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC, loadFinPC, childHaltPC,
      handleUnitPC, handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC, cBase]; omega
  have hNfbReg := natFieldBits_linkRegs_rChain_le r_A
  have hNfbLen : natFieldBits p.length ≤ 392 := le_trans (natFieldBits_le_of_lt_pow (by omega : p.length < immCapC)) (by decide)
  have hStgBkEndC : stageBank w j + bankSz w < immCapC := by
    unfold stageBank; have h1 := G_geom.bank_lt_immCap (by omega : 4 + j.val + 1 ≤ 15); rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have rsF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit (r_A := r_A) j) = true := regSmall_fR_chain _
  have sPfx := coinTopPrefix_sum_le (q_prim := q_prim) (prolPC := prolPC) (entryPC := entryPC)
    (abortPC := abortPC) (retTargets := retTargets) G_geom prol (by omega) (by omega) (by omega) hRetAllSm (by omega) (by omega)
  have sIn := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .const (sFuel1 (r_A := r_A) j) qFuel ]) (p₂ := stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode)
    (by simp [ProgSmallC, InstrSmallC, rsF1, S.hQFuelSmall])
    (stageInCode_progSmallC (r_A := r_A) (basePC := entryPC + 1) G_geom (le_of_lt hj8) inMode hStgBkEndC (by rw [stageInCode_length]; omega) (by cases inMode <;> exact S.hInSmall)))
  have sUInit := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.initP (unitPC := initUnitPC) (callPC := initCallPC) (exitPC := subBasePC + skel.entryOff) (abortPC := abortPC) (by omega) (by omega) (by omega) (by omega)
  have sSkel := skel.hInstrBits subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC (by omega) (by omega) (by omega) hMidSm (by omega)
  have sHE := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .branch (.eq (sFuel1 (r_A := r_A) j) regZero) fuelZeroPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ])
    (p₂ := loadGQAtStageBankCode w j (handleEntryPC + 2))
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsF1, show fuelZeroPC < immCapC by omega])
    (loadGQAtStageBankCode_progSmallC j (handleEntryPC + 2) G_geom (by omega)))
  have sUHandle := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.handleP (unitPC := handleUnitPC) (callPC := handleCallPC) (exitPC := subBasePC + skel.qRetOff) (abortPC := abortPC) (by omega) (by omega) (by omega) (by omega)
  have sCH := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := extractBoolBitCode (sBit (r_A := r_A) j) childHaltPC) (p₂ := [ .jump loadFinPC, .const (sBit j) 0 ])
    (extractBoolBitCode_progSmallC (sBit j) childHaltPC rsBit (by omega))
    (by simp [ProgSmallC, InstrSmallC, rsBit, show loadFinPC < immCapC by omega, c0]))
  have sLB := ramInstrBits_sum_le_of_progSmallC (loadBoolForStageCode_progSmallC (r_A := r_A) j G_geom)
  have sUFin := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.finishP (unitPC := finUnitPC) (callPC := finCallPC) (exitPC := topHDonePC) (abortPC := abortPC) (by omega) (by omega) (by omega) (by omega)
  have sCalls : ((coinQCallCode (r_A := r_A) (cBase + 0) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)).map ramInstrBits).sum ≤ 500 * 6 := by
    have mk := fun (k : ℕ) (hk : k < 3) => ramInstrBits_sum_le_of_progSmallC (coinQCallCode_progSmallC (r_A := r_A) (callerID := cBase + k) (lt_of_lt_of_le (by omega) h2_64_imm) hRawSm)
    have h0 := mk 0 (by decide); have h1 := mk 1 (by decide); have h2 := mk 2 (by decide)
    simp only [List.map_append, List.sum_append, coinQCallCode_length] at h0 h1 h2 ⊢; omega
  have sHalt := ramInstrBits_sum_le_of_progSmallC (canonBoolHaltCode_progSmallC (r_A := r_A) (basePC := topHDonePC) G_geom (by omega))
  have sAb := ramInstrBits_sum_le_of_progSmallC (abortHaltCode_progSmallC (r_A := r_A) G_geom)
  simp only [List.length_append, stageInCode_length, loadGQAtStageBankCode_length, extractBoolBitCode_length,
    loadBoolForStageCode_length, canonBoolHaltCode_length, abortHaltCode_length, List.length_cons, List.length_nil] at sIn sHE sCH sLB sHalt sAb
  have hMapSum : (p.map ramInstrBits).sum ≤
      500 * (462 + 2 * (cBase + 3)) + prol.instrBitsBound + 500 * (1 + stageInCodeLen w inMode) +
      (ramProgramBits R.initP + 10000 * R.initP.length + 1000) + skel.instrBitsBound +
      500 * 30 + (ramProgramBits R.handleP + 10000 * R.handleP.length + 1000) + 500 * 7 + 500 * 4 +
      (ramProgramBits R.finishP + 10000 * R.finishP.length + 1000) + 500 * 6 + 500 * 8 + 500 * 3 := by
    rw [hpDef]; unfold closeCoin1ProgBody
    have hSum := map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits
      (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits
      (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits
      (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits sPfx sIn) sUInit) sSkel) sHE)
      sUHandle) sCH) sLB) sUFin) sCalls) sHalt) sAb
    rw [hRetLen] at hSum; omega
  have hpEqC1 : closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim = p := by
    rw [hpDef]; dsimp only [closeCoin1Prog, cBase, prolPC, entryPC, initUnitPC, subBasePC, handleEntryPC,
      handleUnitPC, childHaltPC, fuelZeroPC, loadFinPC, finUnitPC, initCallPC, handleCallPC, finCallPC,
      topHDonePC, abortPC, retTargets]
    rw [← huInit, ← huHandle, ← huFin]
  rw [hpEqC1]; unfold ramProgramBits; dsimp only [D_linked]
  have hEncFalse : (BitCodec.encode false).length = 1 := rfl; rw [hEncFalse]
  clear * - hNfbReg hNfbLen hMapSum; dsimp only [cBase] at hMapSum; omega

/-- **`closeCoin1`:** links any `TopPrologue` + outer 1-stage `Prim`-only distinguisher `R` +
`depth ≤ 7` `AdvSub` family (`coinTopEnv_l2` or `coinTopEnv_l3`) into a single-hub `CapMode.one`
`OracleWordRAM` distinguisher `g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool`
with **unconditional syntactic `IsQueryBoundP`** (`q_prim`), `TargetRAMWithin S₀ w sessionWireMin`,
and `eqOnAnsAt` equivalence! -/
theorem closeCoin1_prog_at15 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R
      hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (525 + 2 * cBase) + 30000
    let p := closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim
    let g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool :=
      fun rc => evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc
    (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
    ramProgramBits p + (BitCodec.encode false).length ≤ D_linked ∧
    (∀ rc : BitVec 256 × BitVec 256,
      RAMPhaseHaltsStepAt S₀ w p T_linked q_prim (15 * bankSz w) bS₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := S₀) bS₀ (g rc)
        (prol.comp rc >>= fun o =>
          ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)) := by
  intro cBase cInit cStep cFin T_linked D_linked p₀ g₀
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hj8 := j.isLt; have hSF := G_geom.hSlot_fit; have hBank4 := G_geom.bank_ge_four
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  let hubTailLen := 448 + 2 * (cBase + 3); let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen; let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  let uInit := stageUnitLen r_A j hr₀ R.initP; let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen; let handleUnitPC := handleEntryPC + 30
  let uHandle := stageUnitLen r_A j hr₀ R.handleP; let childHaltPC := handleUnitPC + uHandle
  let fuelZeroPC := childHaltPC + 6; let loadFinPC := childHaltPC + 7; let finUnitPC := loadFinPC + 4
  let uFin := stageUnitLen r_A j hr₀ R.finishP; let initCallPC := finUnitPC + uFin
  let handleCallPC := initCallPC + 2; let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2; let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP, relocCallDispPC handleUnitPC R.handleP, relocCallDispPC finUnitPC R.finishP ]
  have hSyn0 := closeCoin1Prog_queryBound CE j G_geom prol skel R hr₀ inMode qFuel q_prim T_linked
  have hDesc0 := closeCoin1Prog_instrBits CE j G_geom prol skel R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim hCallersFit hProgLenSmall
  obtain ⟨p, hpDef⟩ : ∃ p, p = closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim := ⟨_, rfl⟩
  let g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool :=
    fun rc => evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc
  have hSynOne : ∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim := fun rc => by dsimp only [g]; rw [hpDef]; exact hSyn0 rc
  have hDescLe : ramProgramBits p + (BitCodec.encode false).length ≤ D_linked := by rw [hpDef]; exact hDesc0
  have hDispLen : queryDispatchLen .one = 6 := rfl
  have hRetLen : retTargets.length = cBase + 3 := by simp [retTargets, skel.hRetLen, prol.hRetLen, cBase]; omega
  have hpBody : p = closeCoin1ProgBody CE j prol skel R hr₀ inMode qFuel q_prim
      cBase prolPC entryPC initUnitPC subBasePC handleEntryPC handleUnitPC childHaltPC
      fuelZeroPC loadFinPC finUnitPC initCallPC handleCallPC finCallPC topHDonePC abortPC retTargets := hpDef
  have hProgR := progAt_of_eq_zero (hpBody.trans (coin1_reassoc_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  obtain ⟨hPBoot, hR1⟩ := progAt_split_off 6 hProgR (by simp only [constBootHeader_length])
  obtain ⟨hPPre, hR2⟩ := progAt_split_off 8 hR1 (by simp only [bootPreBody_length])
  obtain ⟨hPDisp, hR3⟩ := progAt_split_off 14 hR2 (by simp only [queryDispatchCode_length, hDispLen])
  obtain ⟨hPTail, hR4⟩ := progAt_split_off prolPC hR3 (by simp only [primHubTailCode_length, hRetLen]; rfl)
  obtain ⟨hPProl, hR5⟩ := progAt_split_off entryPC hR4 (by simp only [prol.hCodeLen]; rfl)
  obtain ⟨hPFuelC, hR6⟩ := progAt_split_off (entryPC + 1) hR5 rfl
  obtain ⟨hPStgIn, hR7⟩ := progAt_split_off initUnitPC hR6 (by simp only [stageInCode_length]; rfl)
  obtain ⟨hPUInit, hR8⟩ := progAt_split_off subBasePC hR7 (by simp only [relocCallUnit_stage_length]; rfl)
  obtain ⟨hPSkel, hR9⟩ := progAt_split_off handleEntryPC hR8 (by simp only [skel.hCodeLen]; rfl)
  obtain ⟨hPHEHdr, hR10⟩ := progAt_split_off (handleEntryPC + 2) hR9 rfl
  obtain ⟨hPHELoad, hR11⟩ := progAt_split_off handleUnitPC hR10 (by simp only [loadGQAtStageBankCode_length]; rfl)
  obtain ⟨hPUHandle, hR12⟩ := progAt_split_off childHaltPC hR11 (by simp only [relocCallUnit_stage_length]; rfl)
  obtain ⟨hPCHExt, hR13⟩ := progAt_split_off (childHaltPC + 5) hR12 (by simp only [extractBoolBitCode_length])
  obtain ⟨hPCHTail, hR14⟩ := progAt_split_off loadFinPC hR13 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hPLB, hR15⟩ := progAt_split_off finUnitPC hR14 (by simp only [loadBoolForStageCode_length]; rfl)
  obtain ⟨hPUFin, hR16⟩ := progAt_split_off initCallPC hR15 (by simp only [relocCallUnit_stage_length]; rfl)
  obtain ⟨hPCall0, hR17⟩ := progAt_split_off handleCallPC hR16 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall1, hR18⟩ := progAt_split_off finCallPC hR17 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall2, hR19⟩ := progAt_split_off topHDonePC hR18 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPHalt, _⟩ := progAt_split_off abortPC hR19 (by simp only [canonBoolHaltCode_length]; rfl)
  have hMode : ModeSpec .one S₀ w clsPredOne := modeSpec_one S₀ hw1
  have H_hub := mkTopHubCtx (T_linked := T_linked) G_geom (by decide) hPDisp hPTail
    (by rw [hRetLen]; dsimp only [cBase]; exact lt_of_lt_of_le hCallersFit hPow64)
  have hL12Len : (skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC).length = cBase := by simp [skel.hRetLen, prol.hRetLen, cBase]
  have hCal0Lt : cBase + 0 < retTargets.length := by rw [hRetLen]; omega
  have hCal1Lt : cBase + 1 < retTargets.length := by rw [hRetLen]; omega
  have hCal2Lt : cBase + 2 < retTargets.length := by rw [hRetLen]; omega
  have hRet0 : retTargets[cBase + 0]'hCal0Lt = relocCallDispPC initUnitPC R.initP := getElem_append_tail hL12Len (by simp)
  have hRet1 : retTargets[cBase + 1]'hCal1Lt = relocCallDispPC handleUnitPC R.handleP := getElem_append_tail hL12Len (by simp)
  have hRet2 : retTargets[cBase + 2]'hCal2Lt = relocCallDispPC finUnitPC R.finishP := getElem_append_tail hL12Len (by simp)
  let f : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool :=
    fun rc => prol.comp rc >>= fun o => ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel
  have hMain : ∀ rc : BitVec 256 × BitVec 256,
      RAMPhaseHaltsStepAt S₀ w p T_linked q_prim (15 * bankSz w) bS₀ (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := S₀) bS₀ (g rc) (f rc) := fun rc => by
    have hEncRC : (BitCodec.encode rc).length = 512 := by rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
    have hB60 : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega)
    let postRes := 1 + stageInStepBound w inMode + cInit + qFuel * (21 * n_in + cStep + 20) + cFin + 35
    obtain ⟨c₀, c_prol, hLoad0, hsBoot, hGProl, hpcProl, hC0P, hC1P, hFRP, hFAP, hM0P, hMInP, hMAftP, hQP, hTP⟩ :=
      bootHeaderAndPre_exec (spec := S₀) (maxTime := T_linked) G_geom hPBoot hPPre hFitQPrim (Nat.two_pow_pos w)
        (BitCodec.encode rc) (by rw [hEncRC]; unfold Fits; exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) hPow64)
        (by rw [hEncRC]; have := wordsFor_le_self w 512; omega) (by dsimp [T_linked, postRes]; omega)
    let Rel_noQ : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → Bool → Prop := fun o_L y =>
      ∃ (out : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (y' : Bool) (rem : List Bool),
        o_L = some (out, c_end) ∧ c_end.time ≤ T_linked ∧ (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
        BitCodec.decode (α := Bool) out = some (y', rem) ∧ y' = y
    have hCoupQB : CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) Rel_noQ q_prim 0
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w p T_linked c_prol))
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (prol.comp rc) >>= fun o =>
          simulateQ (restrictAnsAt (spec := S₀) bS₀) (ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)) := by
      refine prol.exec hMode H_hub (by rw [skel.hRetLen]; exact hProlCaller.symm)
        (by rw [skel.hRetLen]; simp only [List.length_cons, List.length_nil]; unfold Fits; exact lt_of_lt_of_le hCallersFit hPow64)
        hPProl Rel_noQ postRes
        (fun o => simulateQ (restrictAnsAt (spec := S₀) bS₀) (ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
        rc hEncRC q_prim 0 c_prol hGProl hpcProl hC0P hC1P hFRP hFAP (by rwa [hEncRC] at hM0P) hMInP (by rwa [hEncRC] at hMAftP) hQP
        (by dsimp [T_linked, postRes]; omega)
        fun o cap0' cap1' c_ent hGEnt hInitB hpcEnt hC0Ent hC1Ent hC1Le hSlot28 hTimeEnt _ => ?_
      subst hC1Le
      obtain ⟨hNumEq, hRetEq, _, hEntEq, hQREq, hMkEq⟩ := hSkelMatch o
      let c_ent1 := RAMCfg.mk (entryPC + 1) (c_ent.data.set (sFuel1 j) qFuel) (c_ent.time + 1) c_ent.queries c_ent.touched
      have hsF1 : ramExec (spec := S₀) w p T_linked c_ent = ramExec (spec := S₀) w p T_linked c_ent1 := by
        simpa [c_ent1, hpcEnt] using exec_const (spec := S₀) c_ent (by rw [hpcEnt]; exact hPFuelC 0 (by simp)) S.hQFuelFit
          (by dsimp [postRes] at hTimeEnt; omega)
      have hGEnt1 : GlobalStateInv w c_ent1 := globalStateInv_of_single_fR hGEnt rfl rfl (Finset.Subset.refl _)
      have hInitBJ : InitBelow w (initP0 o) j.val c_ent :=
        ⟨hInitB.1, fun a ha1 ha2 => hInitB.2.1 a ha1 (lt_of_lt_of_le ha2 (Nat.mul_le_mul_right _ (by omega))),
         fun i hi1 hi2 => hInitB.2.2 i hi1 (by omega)⟩
      obtain ⟨c_si, hsSi, hGSi, hpcSi, _, _, _, hMemBankSi0, hMemOutSi, _, htSi, hFrSi⟩ :=
        stageInCode_exec (spec := S₀) (maxTime := T_linked) (depth := j.val) j inMode G_geom
          S.hInFits (by simpa using hPStgIn) c_ent1 rfl hGEnt1 (by dsimp [c_ent1]; dsimp [postRes] at hTimeEnt; omega)
      dsimp only [c_ent1, RAMData.set] at hMemBankSi0
      rw [S.hInSpec o rc c_ent hInitBJ (hSlot28 rfl)] at hMemBankSi0
      have hSnap0Mem : ∀ k < bankSz w, c_ent1.data.mem (stageBank w j + k) = 0 := fun k hk =>
        hInitB.2.1 _ (by unfold stageBank; have : 4 * bankSz w ≤ (4 + j.val) * bankSz w := Nat.mul_le_mul_right _ (by omega); omega)
          (by unfold stageBank; have : (4 + j.val + 1) * bankSz w ≤ (4 + (j.val + 1)) * bankSz w := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega)
      have hC0Si : c_si.data.regs (capReg 0) = cap0' :=
        (hFrSi _ (by linker_not_mem)).trans ((set_regs_ne c_ent.data (by linker_ne)).trans hC0Ent)
      have hC1Si : c_si.data.regs (capReg 1) = 0 :=
        (hFrSi _ (by linker_not_mem)).trans ((set_regs_ne c_ent.data (by linker_ne)).trans hC1Ent)
      have hRegsSi : ∀ idx : Fin R.r, c_si.data.regs (fR (embStage j hr₀ idx)) = (RAMSnapshot.empty R.r).data.regs idx := fun idx =>
        (hFrSi _ (by linker_not_mem)).trans ((set_regs_ne c_ent.data (by linker_ne)).trans
          (hInitB.2.2 (embStage j hr₀ idx) (by dsimp [embStage]; omega) (by have := idx.isLt; dsimp [embStage]; omega)))
      let localInitInv : RAMCfg (linkRegs rChain r_A) → Prop := fun c =>
        (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_ent.data.regs rg) ∧
        (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_ent.data.mem addr) ∧
        c.data.regs (sFuel1 j) = qFuel
      have hLSi : localInitInv c_si :=
        ⟨fun rg hB => (hFrSi rg (by linker_savedB_not_mem (by omega), hB)).trans
           (set_regs_ne c_ent.data (isSavedBelow_ne_high_fR hB _ (by dsimp [sFuel1]; omega) (by dsimp [sFuel1]; omega))),
         fun addr hM => hMemOutSi addr (isSavedMemBelow_not_stageBank j le_rfl hM) (Or.inl (by
           have hLt := isSavedMemBelow_not_highSlot (by omega) hM; unfold stageScratchSlot slotBase at hLt ⊢
           have : (3 + 3 * j.val) * slotWords ≤ (4 + 3 * j.val) * slotWords := Nat.mul_le_mul_right _ (by omega); omega)),
         (hFrSi _ (by linker_not_mem)).trans (set_regs_self c_ent.data (sFuel1 j) qFuel)⟩
      obtain ⟨hIH, hIC, hIQ⟩ := S.hInit o rc; have hSubTB := hSubTime o
      rw [hsF1, hsSi]; unfold ambCoinEval1; rw [simulateQ_bind]
      refine coinPhase_exec CE S.hLawPrim j hr₀ R.initP Q_init G_geom hMode hCal0Lt hRet0 H_hub
        (lt_of_lt_of_le (by omega : cBase + 0 < 2 ^ 64) hPow64) S.hSitesInit S.hTInitBank S.hwTInit
        hPUInit hPCall0 Rel_noQ localInitInv (coinPhase_localPres_3 j)
        ((sub o).timeBudget + qFuel * (21 * n_in + cStep + 20) + cFin + 30)
        (fun x => simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
            ((sub o).comp (ws.cAIn.decodeOut x.1)) qFuel x.2 >>= fun (b, snap₁) =>
            CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₁ (ws.cAOut.encode b)) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (fun aBits snap₀ cap0_0 c_sub hFits₀ hInv₀ hGSub ⟨hRSub, hMSub, hQFSub⟩ hC0Sub hC1Sub0 _ hpcSub _ _ _ _ hRegsSub hMemSub hTimeSub => ?_)
        (ramDataFits_empty w R.r) hIH hIC hIQ hGSi hLSi hC0Si (by rw [hpcSi, stageInCode_length]) hRegsSi
        (fun u hu => (hMemBankSi0 u hu).trans (writeWords_zero_congr (hSnap0Mem u hu)))
        (by rw [hRetLen]; dsimp [c_ent1] at htSi; dsimp [postRes, cInit] at hTimeEnt ⊢; omega)
      rw [Subsingleton.elim (ws.cAIn.decodeOut aBits) (),
        ← foldSub_coin1_eq CE S o ((sub o).comp ()) ((sub o).hShort ()) qFuel snap₀ hInv₀, ← CE.hSimAmbEq]
      let parentInv : (ℕ × RAMSnapshot R.r) → RAMCfg (linkRegs rChain r_A) → Prop := fun fs c =>
        fs.1 ≤ qFuel ∧ RAMDataFits w fs.2.data ∧ Inv o fs.1 fs.2 ∧ c.data.regs (sFuel1 j) = fs.1 ∧
        (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr₀ idx)) = fs.2.data.regs idx) ∧
        (∀ u < bankSz w, c.data.mem (stageBank w j + u) = fs.2.data.mem u)
      let parentReserve : (ℕ × RAMSnapshot R.r) → ℕ := fun fs => fs.1 * (21 * n_in + cStep + 20) + cFin + 30
      have H_sub : HubCtx hrChain w T_linked abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
          ((sub o).mkRetTargets subBasePC ++ (prol.mkRetTargets prolPC ++
            [ relocCallDispPC initUnitPC R.initP, relocCallDispPC handleUnitPC R.handleP, relocCallDispPC finUnitPC R.finishP ])) abortPC p := by
        rw [hRetEq, ← List.append_assoc]; exact H_hub
      refine (sub o).exec hMode H_sub
        (by rw [hNumEq, List.length_append, prol.hRetLen]; simp only [List.length_cons, List.length_nil]; exact lt_of_lt_of_le hCallersFit hPow64)
        (hMkEq.symm ▸ hPSkel) Rel_noQ parentReserve parentInv
        (fun ⟨hFL, hFD, hIv, hQF1, hRg1, hBm1⟩ hAbv hMemAbv =>
          ⟨hFL, hFD, hIv, (hAbv (sFuel1 j) (isSavedAbove_sReg j (by omega) (by omega))).trans hQF1,
           fun idx => (hAbv _ (isSavedAbove_embStage j hr₀ idx)).trans (hRg1 idx),
           fun u hu => (hMemAbv _ (isSavedMemAbove_stageBank j hu)).trans (hBm1 u hu)⟩)
        _ _
        (fun gq ⟨fuel, snap⟩ cap0_u cap1_u bRem _ c_up K_after hGQPred hGQLen hGUp
            ⟨hFL, hFitsSn, hInvSn, hQFUp, hRgUp, hBmUp⟩ hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp _ hResume => ?_)
        (fun b ⟨fuel, snap⟩ cap0_d cap1_d _ c_done hGDone ⟨_, hFitsSn, hInvSn, _, hRgD, hBmD⟩
            hC0D _ hpcD _ hIcoD hDecD hTimeD _ => ?_)
        () (qFuel, snap₀) cap0_0 0 c_sub hGSub (initBelow_of_saved j (S.hInitP0Pres o) hInitB hRSub hMSub)
        ⟨le_rfl, hFits₀, hInv₀, hQFSub, hRegsSub, hMemSub⟩ hC0Sub (hC1Sub0.trans hC1Si)
        (by rw [hpcSub, hEntEq]) (by rw [hSubAIn0 o]; rfl) (by dsimp [parentReserve]; omega)
      · dsimp only at hFL hFitsSn hInvSn hQFUp hRgUp hBmUp hTimeUp ⊢
        cases fuel with
        | zero =>
            let c_fz := RAMCfg.mk fuelZeroPC c_up.data (c_up.time + 1) c_up.queries c_up.touched
            let c_lf := RAMCfg.mk loadFinPC (c_fz.data.set (sBit j) 0) (c_fz.time + 1) c_fz.queries c_fz.touched
            have hsBrZ : ramExec (spec := S₀) w p T_linked c_up = ramExec (spec := S₀) w p T_linked c_fz := by
              simpa [c_fz, hpcUp] using exec_branch_eq_true (spec := S₀) c_up (by rw [hpcUp]; exact hPHEHdr 0 (by simp))
                (by rw [hQFUp, hGUp.hZero]) (by dsimp [parentReserve] at hTimeUp; omega)
            have hsSetZ : ramExec (spec := S₀) w p T_linked c_fz = ramExec (spec := S₀) w p T_linked c_lf :=
              exec_const c_fz (hPCHTail 1 (by simp)) (Nat.two_pow_pos w) (by dsimp [c_fz, parentReserve] at hTimeUp ⊢; omega)
            obtain ⟨hFH, hFC, hFQ⟩ := S.hFin o 0 snap hInvSn false
            rw [hsBrZ, hsSetZ]; intro hB0 _
            exact coinFinAndHalt_exec_at15 CE S.hLawPrim j hr₀ R.finishP Q_fin ws.cOut.decodeOut S.hOutDec G_geom hMode
              hCal2Lt hRet2 H_hub (lt_of_lt_of_le (by omega : cBase + 2 < 2 ^ 64) hPow64) S.hSitesFin S.hTFinBank S.hwTFin
              hPLB hPUFin hPCall2 hPHalt false c_lf hFitsSn hFH hFC hFQ (globalStateInv_of_single_fR hGUp rfl rfl (Finset.Subset.refl _))
              rfl ((set_regs_ne c_up.data (by linker_ne)).trans hC0Up) (set_regs_self c_up.data (sBit j) 0)
              (fun idx => (set_regs_ne c_up.data (by linker_ne)).trans (hRgUp idx)) hBmUp
              (by rw [hRetLen]; dsimp [c_lf, c_fz, parentReserve, cFin] at hTimeUp ⊢; omega) hB0 (isQueryBoundP_false_cls1 _)
        | succ fuel' =>
            have hFMul : (fuel' + 1) * (21 * n_in + cStep + 20) = fuel' * (21 * n_in + cStep + 20) + (21 * n_in + cStep + 20) := by ring
            obtain ⟨c_hl, hsLGQ, hGHl, hpcHl, hMemBankHl, hMemSavedHl, hqHl, htHl, hFuelHl, hRegSavedHl, hFrHl⟩ :=
              coin_decFuel_loadGQ (spec := S₀) (maxTime := T_linked) j ⟨16 + 12 * j.val, by unfold rChain; omega⟩ (by dsimp; omega) (by dsimp; omega)
                fuel' (by have := S.hQFuelFit; unfold Fits at *; omega) (BitCodec.encode gq) G_geom hPHEHdr hPHELoad
                c_up hpcUp hGUp hQFUp hOPUp hOLUp hUnpUp (by have := S.hFitIn; unfold Fits at *; omega)
                (le_trans (wordsFor_mono w hGQLen) S.hSlotIn) (by dsimp [parentReserve] at hTimeUp; omega)
            obtain ⟨hSH, hSC, hSQ⟩ := S.hStep o fuel' snap hInvSn gq hGQLen hGQPred; rw [S.hGameEnc gq] at hSH hSC hSQ
            have hTStepLe := stepFuel_le_tStep w R.tStep R.tStepK ws.game gq
            have hC1Hl : c_hl.data.regs (capReg 1) = cap1_u := (hFrHl _ (by linker_ne) (by linker_not_mem)).trans hC1Up
            rw [hsLGQ]; intro hB0 _; rw [S.hGameEnc gq] at hB0 ⊢
            refine (coinPhase_exec CE S.hLawPrim j hr₀ R.handleP Q_step G_geom hMode hCal1Lt hRet1 H_hub
              (lt_of_lt_of_le (by omega : cBase + 1 < 2 ^ 64) hPow64) S.hSitesHandle (le_trans hTStepLe S.hTStepBank)
              (lt_of_le_of_lt (Nat.mul_le_mul_left w hTStepLe) S.hwTStep) hPUHandle hPCall1 Rel_noQ
              (fun c => (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_up.data.regs rg) ∧
                (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_up.data.mem addr) ∧ c.data.regs (sFuel1 j) = fuel')
              (coinPhase_localPres_3 j) (bRem + (fuel' * (21 * n_in + cStep + 20) + cFin + 30)) _
              (fun outBits snap' cap0_r c_ex hFits' ⟨hOutLen, hPairEnc, hInv'⟩ hGEx ⟨hREx, hMEx, hQFEx⟩ hC0Ex hC1Ex0 hQLeEx0 hpcEx
                  ⟨hALEx, _⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx => by
                have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
                simp only [hSh, ↓reduceDIte]; intro hB0' _
                exact hResume ⟨ws.game.decR gq outBits, hSh⟩ outBits (fuel', snap') cap0_r cap1_u (c_ex.queries - c_up.queries) c_ex
                  hPairEnc hOutLen hGEx ⟨by omega, hFits', hInv', hQFEx, hRegsEx, hMemEx⟩ hC0Ex (hC1Ex0.trans hC1Hl)
                  (by rw [hpcEx, hQREq]) hALEx hUnpEx hAPLoEx (Or.inl (le_trans hAPHiEx (stageBank_end j))) hREx hMEx
                  (by dsimp [parentReserve]; omega) (by omega) hB0' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u)))
              hFitsSn hSH hSC hSQ hGHl ⟨hRegSavedHl, hMemSavedHl, hFuelHl⟩
              ((hFrHl _ (by linker_ne) (by linker_not_mem)).trans hC0Up) hpcHl
              (fun idx => (hFrHl _ (by linker_ne) (by linker_not_mem)).trans (hRgUp idx))
              (fun u hu => (hMemBankHl u hu).trans (writeWords_zero_congr (hBmUp u hu)))
              (by have hCP : coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tStep R.tStepK ws.game gq) Q_step ≤ cStep := by
                    rw [hRetLen]; dsimp [cStep, coinPhaseCost]; omega
                  dsimp [parentReserve] at hTimeUp; omega)) hB0 (isQueryBoundP_false_cls1 _)
      · dsimp only at hFitsSn hInvSn hRgD hBmD hTimeD ⊢
        obtain ⟨c_ext, hsExt, hpcExt, hBitExt, hFrExt, hMemExt, _, hTcZ, hTcSub, htExt⟩ :=
          extractBoolBitCode_exec (spec := S₀) (maxTime := T_linked) (regBit := sBit j) hw1
            (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 11 (by decide) _)
            hPCHExt c_done hpcD hGDone.hZero hGDone.hOne (by dsimp [parentReserve] at hTimeD; omega)
        rw [hDecD] at hBitExt
        let c_lf := RAMCfg.mk loadFinPC c_ext.data (c_ext.time + 1) c_ext.queries c_ext.touched
        have hsJmp : ramExec (spec := S₀) w p T_linked c_ext = ramExec (spec := S₀) w p T_linked c_lf := by
          simpa [c_lf, hpcExt] using exec_jump (spec := S₀) c_ext (by rw [hpcExt]; exact hPCHTail 0 (by simp)) (by dsimp [parentReserve] at hTimeD; omega)
        obtain ⟨hFH, hFC, hFQ⟩ := S.hFin o fuel snap hInvSn b
        rw [hsExt, hsJmp]; intro hB0 _
        exact coinFinAndHalt_exec_at15 CE S.hLawPrim j hr₀ R.finishP Q_fin ws.cOut.decodeOut S.hOutDec G_geom hMode hCal2Lt hRet2 H_hub
          (lt_of_lt_of_le (by omega : cBase + 2 < 2 ^ 64) hPow64) S.hSitesFin S.hTFinBank S.hwTFin hPLB hPUFin hPCall2 hPHalt b c_lf
          hFitsSn hFH hFC hFQ (globalStateInv_of_extractBool j G_geom hGDone hFrExt hMemExt hTcZ hTcSub hIcoD) rfl
          ((hFrExt (capReg 0) (by linker_ne)).trans hC0D) hBitExt
          (fun idx => (hFrExt _ (by linker_ne)).trans (hRgD idx)) (fun u hu => by change c_ext.data.mem _ = _; rw [hMemExt]; exact hBmD u hu)
          (by rw [hRetLen]; dsimp [c_lf, parentReserve, cFin] at hTimeD ⊢; omega) hB0 (isQueryBoundP_false_cls1 _)
    have hSem0 := hQBPrim rc; have hSem1 := isQueryBoundP_false_cls1 (simulateQ (restrictAnsAt (spec := S₀) bS₀) (f rc))
    rw [simulateQ_bind] at hSem0 hSem1
    exact halts_and_eqOnAnsAt_of_coup_noQ_at15 S₀ hNE p false f rc hLoad0 (hSynOne rc)
      (by rw [hsBoot]; dsimp only [f]; rw [simulateQ_bind]; exact hCoupQB hSem0 hSem1)
  have hpEq0 : p₀ = p := hpDef.symm
  have hgEq0 : g₀ = g := by funext rc; dsimp only [g₀, g]; rw [hpEq0]
  rw [hpEq0, hgEq0]; exact ⟨hSynOne, hDescLe, hMain⟩




theorem closeCoin1 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R
      hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (525 + 2 * cBase) + 30000
    ∃ g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool,
      (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin S₀ w sessionWireMin bS₀ T_linked q_prim D_linked g ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := S₀) bS₀ (g rc)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel) := by
  intro cBase cInit cStep cFin T_linked D_linked
  obtain ⟨hSynOne, hDesc, hMain⟩ :=
    closeCoin1_prog_at15 CE j G_geom hNE prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim hFitQPrim hCallersFit hProgLenSmall
      hQBPrim
  refine ⟨_, hSynOne,
    ⟨15 * bankSz w, linkRegs rChain r_A, closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim,
      false, hDesc, fun rc _ =>
        ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) (hMain rc).1, rfl⟩⟩,
    fun rc _ => (hMain rc).2⟩

/-! ### `ambCoinStage1Loop`, `ambCoinEval2`, `Coin2Spec`, `closeCoin2`, & `closeCoin2_single` -/

/-- Ambient-primitive Stage-1 loop for a 2-stage `Coin` transducer (`rfl` with
`liftCoinStage1Loop` when `S₀ = Prim` and `liftCoin = fun X => X`). -/
@[expose] def ambCoinStage1Loop {ιP ι₀ ιG : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG}
    {Ch aOut : Type} [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r : ℕ}
    (liftCoin : OracleComp (unifSpec + Prim) (List Bool × RAMSnapshot r) →
      OracleComp (unifSpec + S₀) (List Bool × RAMSnapshot r))
    (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (S₀ + G)) aOut) :
    ℕ → RAMSnapshot r →
      OracleComp (unifSpec + S₀) (Ch × RAMTransducerMid (S₀ + G) aOut r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r →
      OracleComp (unifSpec + S₀) (Ch × RAMTransducerMid (S₀ + G) aOut r))
    (fun b _ snap => do
      let (chBits, snap') ← liftCoin (evalRAMPhase (spec := Prim) w M chDoneP tCD snap (cAOut.encode b))
      pure (cCh.decodeOut chBits, .done b snap'))
    (fun q cont rec fuel snap =>
      match q with
      | .inl u => do
          let v ← (OracleSpec.query (spec := unifSpec + S₀) (.inl u) :
            OracleComp (unifSpec + S₀) (unifSpec.Range u))
          rec v fuel snap
      | .inr (.inl spq) => do
          let v ← (OracleSpec.query (spec := unifSpec + S₀) (.inr spq) :
            OracleComp (unifSpec + S₀) (S₀.Range spq))
          rec v fuel snap
      | .inr (.inr t) =>
          match fuel with
          | 0 => do
              let (chBits, snap') ←
                liftCoin (evalRAMPhase (spec := Prim) w M chDoneP tCD snap (cAOut.encode cAOut.defaultVal))
              pure (cCh.decodeOut chBits, .done cAOut.defaultVal snap')
          | fuel' + 1 => do
              let (outBits, snap') ←
                liftCoin (evalRAMPhase (spec := Prim) w M handlePreP (tPre t) snap (game.encQ t))
              match outBits with
              | true :: chBits => pure (cCh.decodeOut chBits, .paused (.inr t) snap' cont)
              | false :: respBits => rec (game.decR t respBits) fuel' snap'
              | [] => rec (game.decR t []) fuel' snap')
    oa

/-- Post-Stage-1 continuation of `ambCoinEval2` (`Ch = Unit, In₂ = Unit`). -/
@[expose] def ambCoinEval2Cont {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (R : TwoStageRAMTransducer)
    (liftCoin : OracleComp (unifSpec + Prim) (List Bool × RAMSnapshot R.r) →
      OracleComp (unifSpec + S₀) (List Bool × RAMSnapshot R.r))
    (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (qFuel₂ : ℕ) (x : Unit × RAMTransducerMid (S₀ + G) aOut R.r) :
    OracleComp (unifSpec + S₀) Out :=
  match x.2 with
  | .done b snap =>
      liftCoin (evalRAMPhase (spec := Prim) wd M R.finishP R.tFin snap
        (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
        fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  | .paused (.inr t) snap cont =>
      liftCoin (evalRAMPhase (spec := Prim) wd M R.resumeP R.tRes snap (ws.cIn₂.encode ())) >>=
        fun (respBits, snap₁) =>
          ambCoinHandleLoop liftCoin wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game)
            ws.game ws.cAOut (cont (ws.game.decR t respBits)) qFuel₂ snap₁ >>=
            fun (b, snap₂) =>
              liftCoin (evalRAMPhase (spec := Prim) wd M R.finishP R.tFin snap₂
                (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
                fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  | .paused (.inl _) _ _ => pure ws.cOut.defaultVal

/-- Ambient-primitive 2-stage `Coin` evaluation (`Ch = Unit, In₂ = Unit`) over `unifSpec + S₀`. -/
@[expose] def ambCoinEval2 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (liftCoin : ∀ {α : Type}, OracleComp (unifSpec + Prim) α → OracleComp (unifSpec + S₀) α)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (S₀ + G)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    OracleComp (unifSpec + S₀) Out :=
  liftCoin (evalRAMPhase (spec := Prim) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
    (ws.cIn₁.encode x)) >>= fun p₀ =>
    ambCoinStage1Loop liftCoin wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game)
      R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (A (ws.cAIn.decodeOut p₀.1)) qFuel₁ p₀.2 >>=
      ambCoinEval2Cont R liftCoin wd M ws qFuel₂

@[simp] theorem ambCoinEval2_id_eq_liftCoin2 {ιP ιG ιT : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    ambCoinEval2 (S₀ := Prim) (fun X => X) R wd M ws A x qFuel₁ qFuel₂ =
      liftCoin2 R wd M ws A x qFuel₁ qFuel₂ := by
  unfold ambCoinEval2 ambCoinEval2Cont liftCoin2
  refine congrArg (Bind.bind _) (funext fun ⟨_, _⟩ => congrArg (Bind.bind _) (funext fun ⟨_, mid⟩ => ?_))
  cases mid with
  | done _ _ => rfl
  | paused q _ _ => cases q <;> rfl

private theorem simulateQ_simPrimCoin_ambCoinStage1Loop_eval2_l3 {ιB ιP ιG ιT : Type}
    {Base : OracleSpec.{0, 0} ιB} {Prim : OracleSpec.{0, 0} ιP}
    {G : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (qFuel₂ : ℕ) (oa : OracleComp (unifSpec + ((Base + Prim) + G)) aOut) :
    let sumImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p
    ∀ (qFuel₁ : ℕ) (snap₀ : RAMSnapshot R.r),
      simulateQ (simPrimCoin sumImpl)
        (ambCoinStage1Loop (S₀ := Base + Prim)
          (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M R.handlePreP
          (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa
          qFuel₁ snap₀ >>=
          ambCoinEval2Cont R (S₀ := Base + Prim)
            (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M ws qFuel₂) =
      simulateQ (simPrimCoin primImpl)
        (runRAMStage1Loop (W_chal₁ := Prim) wd M R.handlePreP
          (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
          (simulateQ (simPrimAdv sumImpl G) oa) qFuel₁ snap₀ >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  intro sumImpl
  have hComm : ∀ {α : Type} (X : OracleComp (unifSpec + Prim) α),
      simulateQ (simPrimCoin sumImpl) (simulateQ (liftPrimInrCoin Base Prim) X) = simulateQ (simPrimCoin primImpl) X :=
    fun X => simPrimCoin_liftPrimInrCoin_comm baseImpl primImpl X
  have hLiftM0 := fun {α : Type} (m : ProbComp α) => simPrimCoin_liftM_probComp primImpl m
  have hLiftStage1 : ∀ {α : Type} (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (f₀ : ℕ) (sn : RAMSnapshot R.r),
      runRAMStage1Loop (W_chal₁ := Prim) wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) f₀ sn =
      (liftM m : OracleComp (unifSpec + Prim) α) >>= fun a =>
        runRAMStage1Loop (W_chal₁ := Prim) wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (k a) f₀ sn := by
    intro α m k f₀ sn; induction m using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx ih =>
        change runRAMStage1Loop wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
            ((liftM (OracleSpec.query (spec := unifSpec + G) (.inl u)) : OracleComp (unifSpec + G) _) >>= fun v => (liftM (mx v) : OracleComp (unifSpec + G) α) >>= k) f₀ sn =
          ((liftM (OracleSpec.query (spec := unifSpec + Prim) (.inl u)) : OracleComp (unifSpec + Prim) _) >>= fun v => (liftM (mx v) : OracleComp (unifSpec + Prim) α) >>= fun a =>
            runRAMStage1Loop wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (k a) f₀ sn)
        dsimp only [runRAMStage1Loop]; simp only [OracleComp.construct_query_bind]; exact bind_congr fun v => ih v
  have hDoneTail : ∀ (b : aOut) (snap₀ : RAMSnapshot R.r),
      simulateQ (simPrimCoin sumImpl) ((simulateQ (liftPrimInrCoin Base Prim) (evalRAMPhase (spec := Prim) wd M R.chDoneP R.tCD snap₀ (ws.cAOut.encode b)) >>=
          fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>= ambCoinEval2Cont R (S₀ := Base + Prim) (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M ws qFuel₂) =
      simulateQ (simPrimCoin primImpl) ((evalRAMPhase (spec := Prim) wd M R.chDoneP R.tCD snap₀ (ws.cAOut.encode b) >>=
          fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>= fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := fun b snap₀ => by
    rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, hComm]
    refine congrArg (Bind.bind _) (funext fun ⟨_, _⟩ => ?_)
    rw [pure_bind, pure_bind]; dsimp only [ambCoinEval2Cont, TwoStageRAMTransducer.eval2Kernel]
    rw [simulateQ_bind, simulateQ_bind, hComm]; exact congrArg (Bind.bind _) (funext fun _ => by simp only [simulateQ_pure])
  induction oa using OracleComp.inductionOn with
  | pure b => intro _ snap₀; dsimp only [ambCoinStage1Loop, runRAMStage1Loop]; simp only [simulateQ_pure, OracleComp.construct_pure]; exact hDoneTail b snap₀
  | query_bind q mx ih =>
      intro qFuel₁ snap₀; rcases q with u | (bp | t)
      · change simulateQ (simPrimCoin sumImpl) (((liftM (OracleSpec.query (spec := unifSpec + (Base + Prim)) (.inl u)) : OracleComp _ _) >>= fun v =>
              ambCoinStage1Loop (S₀ := Base + Prim) (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (mx v) qFuel₁ snap₀) >>= _) =
            simulateQ (simPrimCoin primImpl) (((liftM (OracleSpec.query (spec := unifSpec + Prim) (.inl u)) : OracleComp _ _) >>= fun v =>
              runRAMStage1Loop wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (simulateQ (simPrimAdv sumImpl G) (mx v)) qFuel₁ snap₀) >>= _)
        rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]; simp only [simulateQ_spec_query, simPrimCoin]
        exact bind_congr fun v => ih v qFuel₁ snap₀
      · change simulateQ (simPrimCoin sumImpl) (((liftM (OracleSpec.query (spec := unifSpec + (Base + Prim)) (.inr bp)) : OracleComp _ _) >>= fun v =>
              ambCoinStage1Loop (S₀ := Base + Prim) (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (mx v) qFuel₁ snap₀) >>= _) =
            simulateQ (simPrimCoin primImpl) (runRAMStage1Loop wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
              ((liftM (sumImpl bp) : OracleComp (unifSpec + G) _) >>= fun v => simulateQ (simPrimAdv sumImpl G) (mx v)) qFuel₁ snap₀ >>= _)
        rw [hLiftStage1, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simPrimCoin, hLiftM0]
        exact bind_congr fun v => ih v qFuel₁ snap₀
      · cases qFuel₁ with
        | zero => exact hDoneTail ws.cAOut.defaultVal snap₀
        | succ fuel' =>
            change simulateQ (simPrimCoin sumImpl) ((simulateQ (liftPrimInrCoin Base Prim) (evalRAMPhase (spec := Prim) wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game t) snap₀ (ws.game.encQ t)) >>= fun (outBits, snap') =>
                match outBits with
                | true :: chBits => pure (ws.cCh.decodeOut chBits, .paused (.inr t) snap' mx)
                | false :: respBits => ambCoinStage1Loop (S₀ := Base + Prim) (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (mx (ws.game.decR t respBits)) fuel' snap'
                | [] => ambCoinStage1Loop (S₀ := Base + Prim) (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (mx (ws.game.decR t [])) fuel' snap') >>= _) =
              simulateQ (simPrimCoin primImpl) ((evalRAMPhase (spec := Prim) wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game t) snap₀ (ws.game.encQ t) >>= fun (outBits, snap') =>
                match outBits with
                | true :: chBits => pure (ws.cCh.decodeOut chBits, .paused t snap' (fun r => simulateQ (simPrimAdv sumImpl G) (mx r)))
                | false :: respBits => runRAMStage1Loop wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (simulateQ (simPrimAdv sumImpl G) (mx (ws.game.decR t respBits))) fuel' snap'
                | [] => runRAMStage1Loop wd M R.handlePreP _ R.chDoneP R.tCD ws.game ws.cCh ws.cAOut (simulateQ (simPrimAdv sumImpl G) (mx (ws.game.decR t []))) fuel' snap') >>= _)
            rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, hComm]
            refine congrArg (Bind.bind _) (funext fun ⟨outBits, snap'⟩ => ?_)
            rcases outBits with _ | ⟨hd, tl⟩
            · exact ih (ws.game.decR t []) fuel' snap'
            · cases hd
              · exact ih (ws.game.decR t tl) fuel' snap'
              · rw [pure_bind, pure_bind]; dsimp only [ambCoinEval2Cont, TwoStageRAMTransducer.eval2Kernel]
                rw [simulateQ_bind, simulateQ_bind, hComm]
                refine congrArg (Bind.bind _) (funext fun ⟨respBits, snap₁⟩ => ?_)
                dsimp only
                have hPostL : simulateQ (simPrimCoin sumImpl)
                    (ambCoinHandleLoop (fun X => simulateQ (liftPrimInrCoin Base Prim) X) wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game) ws.game ws.cAOut (mx (ws.game.decR t respBits)) qFuel₂ snap₁) =
                    simulateQ (simPrimCoin primImpl)
                    (runRAMHandleLoop (W_chal := Prim) wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game) ws.game ws.cAOut (simulateQ (simPrimAdv sumImpl G) (mx (ws.game.decR t respBits))) qFuel₂ snap₁) :=
                  simulateQ_simPrimCoin_ambCoinHandleLoop_l3 baseImpl primImpl wd M R.handlePostP _ ws.game ws.cAOut _ qFuel₂ snap₁
                rw [simulateQ_bind, simulateQ_bind, hPostL]
                refine congrArg (Bind.bind _) (funext fun ⟨_, _⟩ => ?_)
                rw [simulateQ_bind, simulateQ_bind, hComm]; exact congrArg (Bind.bind _) (funext fun _ => by simp only [simulateQ_pure])

/-- **Exact `=` L3 commutation for 2-stage `ambCoinEval2`** (`S₀ = Base + Prim`). -/
theorem simulateQ_simPrimCoin_ambCoinEval2_l3 {ιB ιP ιG ιT : Type}
    {Base : OracleSpec.{0, 0} ιB} {Prim : OracleSpec.{0, 0} ιP}
    {G : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + ((Base + Prim) + G)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    let sumImpl : QueryImpl (Base + Prim) ProbComp :=
      fun q => match q with | .inl p₀ => baseImpl p₀ | .inr p => primImpl p
    simulateQ (simPrimCoin sumImpl)
      (ambCoinEval2 (S₀ := Base + Prim)
        (fun X => simulateQ (liftPrimInrCoin Base Prim) X) R wd M ws A x qFuel₁ qFuel₂) =
    simulateQ (simPrimCoin primImpl)
      (R.eval1Kernel wd M ws (fun a => simulateQ (simPrimAdv sumImpl G) (A a)) x qFuel₁ >>=
        fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  intro sumImpl
  have hComm : ∀ {α : Type} (X : OracleComp (unifSpec + Prim) α),
      simulateQ (simPrimCoin sumImpl) (simulateQ (liftPrimInrCoin Base Prim) X) = simulateQ (simPrimCoin primImpl) X :=
    fun X => simPrimCoin_liftPrimInrCoin_comm baseImpl primImpl X
  unfold ambCoinEval2 TwoStageRAMTransducer.eval1Kernel
  rw [bind_assoc, simulateQ_bind, simulateQ_bind, hComm]
  congr 1; funext ⟨aBits, snap₀⟩
  exact simulateQ_simPrimCoin_ambCoinStage1Loop_eval2_l3 baseImpl primImpl R wd M ws qFuel₂
    (A (ws.cAIn.decodeOut aBits)) qFuel₁ snap₀

/-- Validated specification for closing an outer 2-stage `Prim`-only distinguisher `R`
(`Ch = Unit, In₂ = Unit, aIn = Unit`, covering `FsRAMReds.prgRedZero` and `FsRAMReds.prgRedAuth`)
around a `Ctx`-indexed `AdvSub` family `sub` at stage `j : Fin 8`. -/
structure Coin2Spec {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (ansG_in : G_in.Domain → ℕ) (n_in nAns_in : ℕ)
    {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type}
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    (InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop)
    (InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop)
    (InvFin : Ctx → RAMSnapshot R.r → Prop) : Prop where
  hLawPrim : LawfulBitCodec Prim.Domain
  hAOutEnc : ∀ b : Bool, ws.cAOut.encode b = [b]
  hAOutDef : ws.cAOut.defaultVal = false
  hIn2Enc : ws.cIn₂.encode () = []
  hOutDec : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault false bs
  hGameEnc : ∀ gq : G_in.Domain, ws.game.encQ gq = BitCodec.encode gq
  hSlotIn : wordsFor w n_in ≤ slotWords
  hFitIn : Fits w n_in
  hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in
  hSlotAnsIn : wordsFor w nAns_in ≤ slotWords
  hFitAnsIn1 : Fits w (nAns_in + 1)
  hInFits : StageInFits w slotWords j.val inMode
  hInSmall : StageInSmall w slotWords inMode
  hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain r_A)),
    InitBelow w (initP0 o) j.val c →
    unpackWords w c.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
    stageInBits w slotWords c.data.mem inMode = ws.cIn₁.encode (toIn o rc)
  hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
    initP0 o m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) →
    initP0 o m₂ r₂
  hSitesInit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesPre  : (advQuerySitesAux 0 R.handlePreP).length < 2 ^ w
  hSitesRes  : (advQuerySitesAux 0 R.resumeP).length < 2 ^ w
  hSitesPost : (advQuerySitesAux 0 R.handlePostP).length < 2 ^ w
  hSitesCD   : (advQuerySitesAux 0 R.chDoneP).length < 2 ^ w
  hSitesFin  : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hTInitBank : R.tInit ≤ bankSz w
  hwTInit    : w * R.tInit < 2 ^ w
  hTPreBank  : R.tPre ≤ bankSz w
  hwTPre     : w * R.tPre < 2 ^ w
  hTResBank  : R.tRes ≤ bankSz w
  hwTRes     : w * R.tRes < 2 ^ w
  hTPostBank : R.tPost ≤ bankSz w
  hwTPost    : w * R.tPost < 2 ^ w
  hTCDBank   : R.tCD ≤ bankSz w
  hwTCD      : w * R.tCD < 2 ^ w
  hTFinBank  : R.tFin ≤ bankSz w
  hwTFin     : w * R.tFin < 2 ^ w
  hQFuel1Fit : Fits w qFuel₁
  hQFuel1Small : qFuel₁ < immCapC
  hQFuel2Fit : Fits w qFuel₂
  hQFuel2Small : qFuel₂ < immCapC
  hInit : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256),
    RAMPhaseHaltsStepAt Prim w R.initP R.tInit Q_init.qPrim (bankSz w)
      bPrim (fun s => ∀ a ∈ s, a < bankSz w)
      (fun _ snap₀ => InvPre o qFuel₁ snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn₁.encode (toIn o rc)) ∧
    RAMPhaseCanonQueriesWhere Prim w
      (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
      R.initP R.tInit bPrim (RAMSnapshot.empty R.r) (ws.cIn₁.encode (toIn o rc)) ∧
    CoinPhaseQBound Prim w bPrim R.initP R.tInit Q_init
      (RAMSnapshot.empty R.r) (ws.cIn₁.encode (toIn o rc))
  hPre : ∀ (o : Ctx) (fuel₁' : ℕ) (snap : RAMSnapshot R.r),
    InvPre o (fuel₁' + 1) snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      let T_g := stepFuel w R.tPre R.tPreK ws.game gq
      RAMPhaseHaltsStepAt Prim w R.handlePreP T_g Q_pre.qPrim (bankSz w)
        bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun outBits snap' =>
          match outBits with
          | true :: _ =>
              RAMPhaseHaltsStepAt Prim w R.resumeP R.tRes Q_res.qPrim (bankSz w)
                bPrim (fun s => ∀ a ∈ s, a < bankSz w)
                (fun respBits snap₁ =>
                  respBits.length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                    BitCodec.encode gq ++ respBits ∧
                  InvPost o qFuel₂ snap₁)
                snap' (ws.cIn₂.encode ()) ∧
              RAMPhaseCanonQueriesWhere Prim w
                (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
                R.resumeP R.tRes bPrim snap' (ws.cIn₂.encode ()) ∧
              CoinPhaseQBound Prim w bPrim R.resumeP R.tRes Q_res snap' (ws.cIn₂.encode ())
          | false :: respBits =>
              respBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ++ respBits ∧
              InvPre o fuel₁' snap'
          | [] =>
              ([] : List Bool).length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ∧
              InvPre o fuel₁' snap')
        snap (ws.game.encQ gq) ∧
      RAMPhaseCanonQueriesWhere Prim w
        (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        R.handlePreP T_g bPrim snap (ws.game.encQ gq) ∧
      CoinPhaseQBound Prim w bPrim R.handlePreP T_g Q_pre snap (ws.game.encQ gq)
  hPost : ∀ (o : Ctx) (fuel₂' : ℕ) (snap : RAMSnapshot R.r),
    InvPost o (fuel₂' + 1) snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      let T_g := stepFuel w R.tPost R.tPostK ws.game gq
      RAMPhaseHaltsStepAt Prim w R.handlePostP T_g Q_post.qPrim (bankSz w)
        bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun outBits snap' =>
          outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧
          InvPost o fuel₂' snap')
        snap (ws.game.encQ gq) ∧
      RAMPhaseCanonQueriesWhere Prim w
        (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        R.handlePostP T_g bPrim snap (ws.game.encQ gq) ∧
      CoinPhaseQBound Prim w bPrim R.handlePostP T_g Q_post snap (ws.game.encQ gq)
  hCD : ∀ (o : Ctx) (fuel₁ : ℕ) (snap : RAMSnapshot R.r),
    InvPre o fuel₁ snap →
    ∀ b : Bool,
      RAMPhaseHaltsStepAt Prim w R.chDoneP R.tCD Q_cd.qPrim (bankSz w)
        bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap' => InvFin o snap') snap [b] ∧
      RAMPhaseCanonQueriesWhere Prim w
        (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        R.chDoneP R.tCD bPrim snap [b] ∧
      CoinPhaseQBound Prim w bPrim R.chDoneP R.tCD Q_cd snap [b]
  hPostFin : ∀ (o : Ctx) (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost o fuel₂ snap → InvFin o snap
  hFin : ∀ (o : Ctx) (snap : RAMSnapshot R.r),
    InvFin o snap →
    ∀ b : Bool,
      RAMPhaseHaltsStepAt Prim w R.finishP R.tFin Q_fin.qPrim (bankSz w)
        bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ _ => True) snap [b] ∧
      RAMPhaseCanonQueriesWhere Prim w
        (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        R.finishP R.tFin bPrim snap [b] ∧
      CoinPhaseQBound Prim w bPrim R.finishP R.tFin Q_fin snap [b]

/-- Shared `chDoneP` + `coinFinAndHalt_exec` tail from `loadCDPC` (`sBit j` holds `[b]`). -/
private theorem coinCDAndFin_exec_at15 {ιP ι₀ : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (hLawPrim : LawfulBitCodec Prim.Domain)
    {r₀ r_A w slotWords maxTime abortPC faultPC loadCDPC cdCallPC loadFinPC finCallPC
      topHDonePC cdCallerID finCallerID : ℕ}
    {retTargets : List ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (chDoneP finishP : RAMProgram r₀) {tCD QCD tFin QFin : ℕ}
    (Q_cd Q_fin : CoinPhaseQSpec)
    (InvFin : RAMSnapshot r₀ → Prop)
    (decodeOut : List Bool → Bool)
    (hOutDec : ∀ bs : List Bool, decodeOut bs = decodeOrDefault false bs)
    (G_geom : BankGeom w slotWords)
    (hMode : ModeSpec .one S₀ w clsPredOne)
    (hCalCD : cdCallerID < retTargets.length)
    (hRetCD : retTargets[cdCallerID]'hCalCD = relocCallDispPC (loadCDPC + 4) chDoneP)
    (hCalFin : finCallerID < retTargets.length)
    (hRetFin : retTargets[finCallerID]'hCalFin = relocCallDispPC (loadFinPC + 4) finishP)
    (H : HubCtx hrChain w maxTime abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (hCalCDFit : Fits w cdCallerID) (hCalFinFit : Fits w finCallerID)
    (hSitesCD : (advQuerySitesAux 0 chDoneP).length < 2 ^ w)
    (hTCDBank : tCD ≤ bankSz w) (hwTCD : w * tCD < 2 ^ w)
    (hSitesFin : (advQuerySitesAux 0 finishP).length < 2 ^ w)
    (hTFinBank : tFin ≤ bankSz w) (hwTFin : w * tFin < 2 ^ w)
    (hProgLoadCD : ProgAt p loadCDPC (loadBoolForStageCode w j))
    (hProgCD : ProgAt p (loadCDPC + 4)
      (relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
        (loadCDPC + 4) cdCallPC loadFinPC faultPC chDoneP))
    (hProgCDCall : ProgAt p cdCallPC (coinQCallCode cdCallerID (CE.rawPrimHubPC 14)))
    (hProgLoadFin : ProgAt p loadFinPC (loadBoolForStageCode w j))
    (hProgFin : ProgAt p (loadFinPC + 4)
      (relocCallUnit (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
        (loadFinPC + 4) finCallPC topHDonePC faultPC finishP))
    (hProgFinCall : ProgAt p finCallPC (coinQCallCode finCallerID (CE.rawPrimHubPC 14)))
    (hProgHalt : ProgAt p topHDonePC (canonBoolHaltCode w slotWords topHDonePC))
    {snap : RAMSnapshot r₀} (b : Bool) {cap0 : ℕ} (c_cd : RAMCfg (linkRegs rChain r_A))
    (hFitsSnap : RAMDataFits w snap.data)
    (hHaltsCD : RAMPhaseHaltsStepAt Prim w chDoneP tCD QCD (bankSz w) bPrim
      (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap' => InvFin snap') snap [b])
    (hCanonCD : RAMPhaseCanonQueriesWhere Prim w
      (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
      chDoneP tCD bPrim snap [b])
    (hQBCD : CoinPhaseQBound Prim w bPrim chDoneP tCD Q_cd snap [b])
    (hFinAll : ∀ snap', InvFin snap' →
      RAMPhaseHaltsStepAt Prim w finishP tFin QFin (bankSz w) bPrim
        (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap' [b] ∧
      RAMPhaseCanonQueriesWhere Prim w
        (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        finishP tFin bPrim snap' [b] ∧
      CoinPhaseQBound Prim w bPrim finishP tFin Q_fin snap' [b])
    (hGCd : GlobalStateInv w c_cd)
    (hpcCd : c_cd.pc = loadCDPC)
    (hC0Cd : c_cd.data.regs (capReg 0) = cap0)
    (hBitCd : c_cd.data.regs (sBit j) = (if b then 1 else 0))
    (hRegsCd : ∀ idx : Fin r₀, c_cd.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx)
    (hMemCd : ∀ u < bankSz w, c_cd.data.mem (stageBank w j + u) = snap.data.mem u)
    (hTimeCd : c_cd.time + 4 + coinPhaseCost w (retTargets.length - 1) tCD Q_cd +
      4 + coinPhaseCost w (retTargets.length - 1) tFin Q_fin + 10 ≤ maxTime) :
    CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1))
      (fun o_L y =>
        ∃ (out : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (y' : Bool) (rem : List Bool),
          o_L = some (out, c_end) ∧ c_end.time ≤ maxTime ∧
          (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
          BitCodec.decode (α := Bool) out = some (y', rem) ∧ y' = y)
      cap0 0
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w p maxTime c_cd))
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none chDoneP tCD snap [b]) >>=
          fun (_, snap') =>
            CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none finishP tFin snap' [b]) >>=
              fun (outBits, _) => pure (decodeOut outBits))) := by
  obtain ⟨c_cu, hExLC, hGCu, hpcCu, hMemInCu, _, _, htCu, hFrCu⟩ :=
    loadBoolForStageCode_exec (spec := S₀) (maxTime := maxTime) j G_geom hProgLoadCD snap b c_cd hpcCd hGCd hBitCd hMemCd (by omega)
  rw [hExLC, simulateQ_bind]
  exact coinPhase_exec CE hLawPrim j hr₀ chDoneP Q_cd G_geom hMode hCalCD hRetCD H hCalCDFit
    hSitesCD hTCDBank hwTCD hProgCD hProgCDCall _ (fun c => c.data.regs (sBit j) = if b then 1 else 0) (fun hB _ _ _ _ _ hBitEq => hBitEq.trans hB)
    (4 + coinPhaseCost w (retTargets.length - 1) tFin Q_fin + 10)
    (fun x => simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none finishP tFin x.2 [b]) >>= fun (outBits, _) => pure (decodeOut outBits)))
    (fun _ snap' cap0' c_lf hFitsSn' hInvF hGLf hBitLf hC0Lf _ _ hpcLf _ _ _ _ hRegsLf hMemLf hTimeLf =>
      let ⟨hFH, hFC, hFQ⟩ := hFinAll snap' hInvF
      coinFinAndHalt_exec_at15 CE hLawPrim j hr₀ finishP Q_fin decodeOut hOutDec G_geom hMode hCalFin hRetFin H hCalFinFit hSitesFin hTFinBank hwTFin hProgLoadFin hProgFin hProgFinCall hProgHalt b c_lf hFitsSn' hFH hFC hFQ hGLf hpcLf hC0Lf hBitLf hRegsLf hMemLf (by omega))
    hFitsSnap hHaltsCD hCanonCD hQBCD hGCu ((hFrCu (sBit j) (by linker_ne) (by linker_ne)).trans hBitCd)
    ((hFrCu (capReg 0) (by linker_ne) (by linker_ne)).trans hC0Cd) hpcCu (fun idx => (hFrCu _ (by linker_ne) (by linker_ne)).trans (hRegsCd idx)) hMemInCu (by omega)



private def coin2StepG {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (ansG_in : G_in.Domain → ℕ) (w : ℕ)
    (R : TwoStageRAMTransducer) {In : Type}
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (gq : G_in.Domain) (st : Bool × ℕ × ℕ × RAMSnapshot R.r)
    (K_after : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      Bool × ℕ × ℕ × RAMSnapshot R.r → OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool) :
    OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool :=
  match st.1 with
  | false =>
      match st.2.1 with
      | 0 =>
          simulateQ (restrictAnsAt (spec := S₀) bS₀)
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.chDoneP R.tCD st.2.2.2 [false]) >>=
              fun (_, snap') =>
                CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap' [false]) >>=
                  fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
      | fuel₁' + 1 =>
          simulateQ (restrictAnsAt (spec := S₀) bS₀)
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK ws.game gq) st.2.2.2 (ws.game.encQ gq))) >>=
            fun (outBits, snap') =>
              match outBits with
              | true :: _ =>
                  simulateQ (restrictAnsAt (spec := S₀) bS₀)
                    (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.resumeP R.tRes
                      snap' [])) >>=
                    fun (respBits, snap₁) =>
                      if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
                        K_after ⟨ws.game.decR gq respBits, hSh⟩ (true, fuel₁', st.2.2.1, snap₁)
                      else
                        pure false
              | false :: respBits =>
                  if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
                    K_after ⟨ws.game.decR gq respBits, hSh⟩ (false, fuel₁', st.2.2.1, snap')
                  else
                    pure false
              | [] =>
                  if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq []) then
                    K_after ⟨ws.game.decR gq [], hSh⟩ (false, fuel₁', st.2.2.1, snap')
                  else
                    pure false
  | true =>
      match st.2.2.1 with
      | 0 =>
          simulateQ (restrictAnsAt (spec := S₀) bS₀)
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin st.2.2.2 [false]) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
      | fuel₂' + 1 =>
          simulateQ (restrictAnsAt (spec := S₀) bS₀)
            (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK ws.game gq) st.2.2.2 (ws.game.encQ gq))) >>=
            fun (outBits, snap') =>
              if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq outBits) then
                K_after ⟨ws.game.decR gq outBits, hSh⟩ (true, st.2.1, fuel₂', snap')
              else
                pure false

private def coin2KH {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) (w : ℕ)
    (R : TwoStageRAMTransducer) {In : Type}
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (b : Bool) (st : Bool × ℕ × ℕ × RAMSnapshot R.r) :
    OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool :=
  match st.1 with
  | false =>
      simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.chDoneP R.tCD st.2.2.2 [b]) >>=
          fun (_, snap') =>
            CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap' [b]) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
  | true =>
      simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin st.2.2.2 [b]) >>=
          fun (outBits, _) => pure (ws.cOut.decodeOut outBits))

/-- CPS folding identity for `ambCoinStage1Loop` + Stage-2 continuation over `primEnv_l2Coin S₀ bS₀`. -/
private theorem foldSub_coin2_eq {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (o : Ctx)
    (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool)
    (hShortOA : AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa)
    (fuel₁ : ℕ) (snap₀ : RAMSnapshot R.r) (hInv₀ : InvPre o fuel₁ snap₀) :
    foldSub (primEnv_l2Coin S₀ bS₀).simPrim (coin2StepG CE ansG_in w R ws) (coin2KH CE w R ws)
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
      (false, fuel₁, qFuel₂, snap₀) =
    simulateQ (restrictAnsAt (spec := S₀) bS₀)
      (ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa
        fuel₁ snap₀ >>=
        ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂) := by
  let stepG := coin2StepG CE ansG_in w R ws; let kh := coin2KH CE w R ws
  change foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa) (false, fuel₁, qFuel₂, snap₀) = _
  have hFinIn : ∀ b : Bool, ws.cAOut.encode b ++ ws.cIn₂.encode () = [b] := fun b => by rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
  have hPost : ∀ (oa₂ : OracleComp (unifSpec + (S₀ + G_in)) Bool) (_hShort₂ : AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa₂)
      (f₁ fuel₂ : ℕ) (snap : RAMSnapshot R.r) (_hInv₂ : InvPost o fuel₂ snap),
      foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa₂) (true, f₁, fuel₂, snap) =
      simulateQ (restrictAnsAt (spec := S₀) bS₀) (ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa₂ fuel₂ snap >>=
        fun (b, snap₂) => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₂ (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)) :=
    fun oa₂ hShort₂ f₁ fuel₂ snap hInv₂ =>
      foldSub_coinHandleLoop_eq CE (w := w) (Q_step := Q_post.qPrim) (S_sp := bankSz w) R.handlePostP (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
        (fun (b, snap₂) => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₂ (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
        (fun f₂ sn => (true, f₁, f₂, sn)) stepG kh (InvPost o) (fun b _ _ => by simp only [kh, coin2KH, hFinIn]) (fun _ _ _ => by simp only [stepG, coin2StepG, S.hAOutDef, hFinIn])
        (fun _ _ _ _ => rfl) (fun f' sn hI gq hL hP => (S.hPost o f' sn hI gq hL hP).1) oa₂ hShort₂ fuel₂ snap hInv₂
  induction oa using OracleComp.inductionOn generalizing fuel₁ snap₀ with
  | pure b => dsimp only [ambCoinStage1Loop, kh]; simp only [simulateQ_pure, foldSub_pure, coin2KH, OracleComp.construct_pure, bind_assoc, pure_bind]; dsimp only [ambCoinEval2Cont]; simp only [S.hAOutEnc, S.hIn2Enc, List.append_nil]
  | query_bind q mx ih =>
      rcases q with u | (spq | gq)
      · change ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt S₀ bS₀) (.inl u)) : OracleComp _ _) >>= _) =
            simulateQ (restrictAnsAt (spec := S₀) bS₀) (((liftM (OracleSpec.query (spec := unifSpec + S₀) (.inl u)) : OracleComp _ _) >>= _) >>= _)
        rw [bind_assoc, simulateQ_bind]; simp only [simulateQ_spec_query, restrictAnsAt]; exact bind_congr fun v => ih v (hShortOA v) fuel₁ snap₀ hInv₀
      · change foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) ((liftM (OracleSpec.query (spec := unifSpec + (S₀ + G_in)) (.inr (.inl spq))) : OracleComp _ _) >>= mx)) (false, fuel₁, qFuel₂, snap₀) =
            simulateQ (restrictAnsAt (spec := S₀) bS₀) (((liftM (OracleSpec.query (spec := unifSpec + S₀) (.inr spq)) : OracleComp _ _) >>= _) >>= _)
        rw [simulateQ_bind, simulateQ_spec_query, bind_assoc, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
        change ((primEnv_l2Coin S₀ bS₀).simPrim spq >>= _) = _; dsimp only [primEnv_l2Coin]
        exact bind_congr fun ans => ih ans.1 (hShortOA ans.1 ans.2) fuel₁ snap₀ hInv₀
      · obtain ⟨hGQPred, hGQLen, hNextShort⟩ := hShortOA
        change stepG gq (false, fuel₁, qFuel₂, snap₀) (fun ans st' => foldSub (primEnv_l2Coin S₀ bS₀).simPrim stepG kh (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) (mx ans.1)) st') = _
        cases fuel₁ with
        | zero => dsimp only [stepG, coin2StepG, ambCoinStage1Loop]; simp only [OracleComp.construct_query_bind, bind_assoc, pure_bind]; dsimp only [ambCoinEval2Cont]; simp only [S.hAOutDef, S.hAOutEnc, S.hIn2Enc, List.append_nil]
        | succ fuel₁' =>
            obtain ⟨hPrH, _, _⟩ := S.hPre o fuel₁' snap₀ hInv₀ gq hGQLen hGQPred; dsimp only [stepG, coin2StepG]
            change _ = simulateQ (restrictAnsAt (spec := S₀) bS₀) ((CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) snap₀ (ws.game.encQ gq)) >>= _) >>= _)
            rw [bind_assoc, simulateQ_bind]
            refine bind_congr_of_mem_support _ fun ⟨outBits, snap'⟩ hSupp => ?_
            have hPrPost := support_restrictAnsAt_evalRAMPhase_of_halts hPrH (outBits, snap') (by rw [CE.restrict_liftCoin_eq] at hSupp; exact support_simulateQ_subset_univ _ _ hSupp)
            rcases outBits with _ | ⟨hd, tl⟩
            · obtain ⟨hOutLen, hPairEnc, hInvNext⟩ := hPrPost; have hSh := shortAnsAt_of_pair_encode_append hOutLen (by simpa using hPairEnc)
              simp only [hSh, ↓reduceDIte]; exact ih (ws.game.decR gq []) (hNextShort _ hSh) fuel₁' snap' hInvNext
            · cases hd
              · obtain ⟨hOutLen, hPairEnc, hInvNext⟩ := hPrPost; have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
                simp only [hSh, ↓reduceDIte]; exact ih (ws.game.decR gq tl) (hNextShort _ hSh) fuel₁' snap' hInvNext
              · obtain ⟨hResH, _, _⟩ := hPrPost; rw [pure_bind]; dsimp only [ambCoinEval2Cont]; rw [simulateQ_bind]
                conv in (evalRAMPhase _ _ R.resumeP _ _ (ws.cIn₂.encode ())) => rw [S.hIn2Enc]
                refine bind_congr_of_mem_support _ fun ⟨respBits, snap₁⟩ hSuppR => ?_
                have hResH' : RAMPhaseHaltsStepAt Prim w R.resumeP R.tRes Q_res.qPrim (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
                    (fun respBits snap₁ => respBits.length ≤ ansG_in gq ∧ BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ respBits ∧ InvPost o qFuel₂ snap₁)
                    snap' [] := by rwa [S.hIn2Enc] at hResH
                obtain ⟨hOutLen, hPairEnc, hInvPost₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hResH' (respBits, snap₁) (by rw [CE.restrict_liftCoin_eq] at hSuppR; exact support_simulateQ_subset_univ _ _ hSuppR)
                have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
                simp only [hSh, ↓reduceDIte]; exact hPost (mx (ws.game.decR gq respBits)) (hNextShort _ hSh) fuel₁' qFuel₂ snap₁ hInvPost₀

/-- Post-dispatch body of `closeCoin2ProgBody` without nested `let`-bindings so `unfold` is `O(1)`. -/
@[expose] def closeCoin2PostBody {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel₁ qFuel₂ : ℕ)
    (cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
     resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
     loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
     cdCallPC finCallPC topHDonePC abortPC : ℕ)
    (retTargets : List ℕ) : RAMProgram (linkRegs rChain r_A) :=
  primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
  prol.mkCode prolPC entryPC 14 abortPC ++
  ([ .const (sFuel1 j) qFuel₁,
     .const (sFuel2 j) qFuel₂,
     .const (sMode j) 0 ] ++
    stageInCode w slotWords j.val (stageBank w j) (entryPC + 3) inMode) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
  skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
  ([ .branch (.eq (sMode j) regOne) postCheckPC,
     .branch (.eq (sFuel1 j) regZero) preZeroPC,
     .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
    loadGQAtStageBankCode w j (handleEntryPC + 3)) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    preUnitPC preCallPC preExitPC abortPC R.handlePreP ++
  preExitCode w slotWords j preExitPC (subBasePC + skel.qRetOff) resEntryPC ++
  ([ .const (sMode j) 1 ] ++ loadEmptyAtStageBankCode w j) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    resUnitPC resCallPC (subBasePC + skel.qRetOff) abortPC R.resumeP ++
  ([ .branch (.eq (sFuel2 j) regZero) postZeroPC,
     .bin .sub (sFuel2 j) (sFuel2 j) regOne ] ++
    loadGQAtStageBankCode w j (postCheckPC + 2)) ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    postUnitPC postCallPC (subBasePC + skel.qRetOff) abortPC R.handlePostP ++
  (extractBoolBitCode (sBit j) childHaltPC ++
    [ .branch (.eq (sMode j) regOne) loadFinPC,
      .jump loadCDPC,
      .const (sBit j) 0,
      .jump loadFinPC,
      .const (sBit j) 0 ]) ++
  loadBoolForStageCode w j ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    cdUnitPC cdCallPC loadFinPC abortPC R.chDoneP ++
  loadBoolForStageCode w j ++
  relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
    finUnitPC finCallPC topHDonePC abortPC R.finishP ++
  (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 3) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 4) (CE.rawPrimHubPC 14) ++
   coinQCallCode (cBase + 5) (CE.rawPrimHubPC 14)) ++
  canonBoolHaltCode w slotWords topHDonePC ++
  abortHaltCode w slotWords

/-- Flat body of `closeCoin2` without nested `let`-bindings so `unfold` is `O(1)`. -/
@[expose] def closeCoin2ProgBody {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel₁ qFuel₂ q_prim : ℕ)
    (cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
     resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
     loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
     cdCallPC finCallPC topHDonePC abortPC : ℕ)
    (retTargets : List ℕ) : RAMProgram (linkRegs rChain r_A) :=
  constBootHeader w q_prim 0 0 0 ++
  bootPreBody w prolPC ++
  queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
  closeCoin2PostBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂
    cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
    resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
    loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
    cdCallPC finCallPC topHDonePC abortPC retTargets

private theorem coin2_reassoc_right {α : Type}
    (a0 a1 a2 a3 a4 b5 c5 a6 a7 b8 c8 a9 a10 b11 c11 a12 b13 c13 a14 b15 c15
     a16 a17 a16' a18 c0 c1 c2 c3 c4 c5' a19 a20 : List α) :
    a0 ++ a1 ++ a2 ++
      (a3 ++ a4 ++ (b5 ++ c5) ++ a6 ++ a7 ++ (b8 ++ c8) ++ a9 ++ a10 ++
        (b11 ++ c11) ++ a12 ++ (b13 ++ c13) ++ a14 ++ (b15 ++ c15) ++ a16 ++ a17 ++ a16' ++
        a18 ++ (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5') ++ a19 ++ a20) =
    a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (b5 ++ (c5 ++ (a6 ++ (a7 ++ (b8 ++ (c8 ++ (a9 ++
      (a10 ++ (b11 ++ (c11 ++ (a12 ++ (b13 ++ (c13 ++ (a14 ++ (b15 ++ (c15 ++ (a16 ++
        (a17 ++ (a16' ++ (a18 ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5' ++
          (a19 ++ a20))))))))))))))))))))))))))))))) := by
  simp only [List.append_assoc]

private theorem coin2_abortPC_lt {cBase pLen sLen sInL u0 u1 u2 u3 u4 u5 cap : ℕ}
    (h : 650 + 2 * (cBase + 6) + pLen + sLen + sInL + u0 + u1 + u2 + u3 + u4 + u5 < cap) :
    (((((((((((((((((((((((14 + (448 + 2 * (cBase + 6)) + pLen) + 3 + sInL) + u0) + sLen) + 31) +
      u1) + 34) + 3) + u2) + 30) + u3) + 10) + 4) + u4) + 4) + u5) + 2) + 2) + 2) + 2) + 2) +
      2) + 8) + 15 < cap := by
  have hEq :
      (((((((((((((((((((((((14 + (448 + 2 * (cBase + 6)) + pLen) + 3 + sInL) + u0) + sLen) + 31) +
        u1) + 34) + 3) + u2) + 30) + u3) + 10) + 4) + u4) + 4) + u5) + 2) + 2) + 2) + 2) + 2) +
        2) + 8) + 15 + 34 =
      650 + 2 * (cBase + 6) + pLen + sLen + sInL + u0 + u1 + u2 + u3 + u4 + u5 := by ring
  exact Nat.lt_of_le_of_lt (Nat.le.intro hEq) h

private theorem coin2_len_eq (cBase pLen sLen sInL u0 u1 u2 u3 u4 u5 : ℕ) :
    6 + 2 + 6 +
      ((448 + 2 * (cBase + 6)) + pLen + ((1 + (1 + (1 + 0))) + sInL) + u0 + sLen +
        ((1 + (1 + (1 + 0))) + 28) + u1 + 34 + ((1 + 0) + 2) + u2 + ((1 + (1 + 0)) + 28) + u3 +
        (5 + (1 + (1 + (1 + (1 + (1 + 0)))))) + 4 + u4 + 4 + u5 +
        (2 + 2 + 2 + 2 + 2 + 2) + 8 + 3) =
    (((((((((((((((((((((((14 + (448 + 2 * (cBase + 6)) + pLen) + 3 + sInL) + u0) + sLen) + 31) +
      u1) + 34) + 3) + u2) + 30) + u3) + 10) + 4) + u4) + 4) + u5) + 2) + 2) + 2) + 2) + 2) +
      2) + 8) + 3 := by
  ring

private theorem closeCoin2ProgBody_queryBound {ιP ι₀ : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) {Ctx : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel₁ qFuel₂ q_prim T_linked : ℕ)
    (cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
     resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
     loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
     cdCallPC finCallPC topHDonePC abortPC : ℕ) (retTargets : List ℕ)
    (hprolPC : prolPC = 14 + (448 + 2 * (cBase + 6))) (hentryPC : entryPC = prolPC + prol.codeLen)
    (hinitUnitPC : initUnitPC = entryPC + 3 + stageInCodeLen w inMode)
    (hsubBasePC : subBasePC = initUnitPC + stageUnitLen r_A j hr₀ R.initP)
    (hhandleEntryPC : handleEntryPC = subBasePC + skel.codeLen) (hpreUnitPC : preUnitPC = handleEntryPC + 31)
    (hpreExitPC : preExitPC = preUnitPC + stageUnitLen r_A j hr₀ R.handlePreP) (hresEntryPC : resEntryPC = preExitPC + 34)
    (hresUnitPC : resUnitPC = resEntryPC + 3) (hpostCheckPC : postCheckPC = resUnitPC + stageUnitLen r_A j hr₀ R.resumeP)
    (hpostUnitPC : postUnitPC = postCheckPC + 30) (hchildHaltPC : childHaltPC = postUnitPC + stageUnitLen r_A j hr₀ R.handlePostP)
    (hpostZeroPC : postZeroPC = childHaltPC + 7) (hpreZeroPC : preZeroPC = childHaltPC + 9)
    (hloadCDPC : loadCDPC = childHaltPC + 10) (hcdUnitPC : cdUnitPC = loadCDPC + 4)
    (hloadFinPC : loadFinPC = cdUnitPC + stageUnitLen r_A j hr₀ R.chDoneP) (hfinUnitPC : finUnitPC = loadFinPC + 4)
    (hinitCallPC : initCallPC = finUnitPC + stageUnitLen r_A j hr₀ R.finishP)
    (hpreCallPC : preCallPC = initCallPC + 2) (hresCallPC : resCallPC = preCallPC + 2)
    (hpostCallPC : postCallPC = resCallPC + 2) (hcdCallPC : cdCallPC = postCallPC + 2)
    (hfinCallPC : finCallPC = cdCallPC + 2) (htopHDonePC : topHDonePC = finCallPC + 2) (habortPC : abortPC = topHDonePC + 8)
    (hretTargets : retTargets = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
      [ relocCallDispPC initUnitPC R.initP, relocCallDispPC preUnitPC R.handlePreP,
        relocCallDispPC resUnitPC R.resumeP, relocCallDispPC postUnitPC R.handlePostP,
        relocCallDispPC cdUnitPC R.chDoneP, relocCallDispPC finUnitPC R.finishP ]) :
    ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP (evalOracleRAM (spec := S₀) w RAMMacros.none
        (closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
          cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
          resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
          loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
          cdCallPC finCallPC topHDonePC abortPC retTargets) false T_linked rc)
        (fun q => q.isRight = true) q_prim := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hLe : ∀ {a b : ℕ}, 14 ≤ a → 14 ≤ a + b := fun h => le_trans h (Nat.le_add_right _ _)
  have hGeProl : 14 ≤ prolPC := hprolPC ▸ Nat.le_add_right _ _
  have hGeEnt : 14 ≤ entryPC := hentryPC ▸ hLe hGeProl
  have hGeIU : 14 ≤ initUnitPC := hinitUnitPC ▸ hLe (hLe hGeEnt)
  have hGeSub : 14 ≤ subBasePC := hsubBasePC ▸ hLe hGeIU
  have hGeHE : 14 ≤ handleEntryPC := hhandleEntryPC ▸ hLe hGeSub
  have hGePrU : 14 ≤ preUnitPC := hpreUnitPC ▸ hLe hGeHE
  have hGePrE : 14 ≤ preExitPC := hpreExitPC ▸ hLe hGePrU
  have hGeRsE : 14 ≤ resEntryPC := hresEntryPC ▸ hLe hGePrE
  have hGeRsU : 14 ≤ resUnitPC := hresUnitPC ▸ hLe hGeRsE
  have hGePoC : 14 ≤ postCheckPC := hpostCheckPC ▸ hLe hGeRsU
  have hGePoU : 14 ≤ postUnitPC := hpostUnitPC ▸ hLe hGePoC
  have hGeCH : 14 ≤ childHaltPC := hchildHaltPC ▸ hLe hGePoU
  have hGeLCD : 14 ≤ loadCDPC := hloadCDPC ▸ hLe hGeCH
  have hGeCDU : 14 ≤ cdUnitPC := hcdUnitPC ▸ hLe hGeLCD
  have hGeLF : 14 ≤ loadFinPC := hloadFinPC ▸ hLe hGeCDU
  have hGeFU : 14 ≤ finUnitPC := hfinUnitPC ▸ hLe hGeLF
  have hGeIC : 14 ≤ initCallPC := hinitCallPC ▸ hLe hGeFU
  have hGePrC : 14 ≤ preCallPC := hpreCallPC ▸ hLe hGeIC
  have hGeRsC : 14 ≤ resCallPC := hresCallPC ▸ hLe hGePrC
  have hGePoK : 14 ≤ postCallPC := hpostCallPC ▸ hLe hGeRsC
  have hGeCDC : 14 ≤ cdCallPC := hcdCallPC ▸ hLe hGePoK
  have hGeFC : 14 ≤ finCallPC := hfinCallPC ▸ hLe hGeCDC
  have hGeHD : 14 ≤ topHDonePC := htopHDonePC ▸ hLe hGeFC
  have hGeAb : 14 ≤ abortPC := habortPC ▸ hLe hGeHD
  have hDispLen : queryDispatchLen .one = 6 := rfl
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe14 : ∀ t, 14 ≤ t → tgtOK t := fun _ ht => validCapTarget_ge .one ht
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (closeCoin2PostBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂
        cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
        resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
        loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
        cdCallPC finCallPC topHDonePC abortPC retTargets) := by
    have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pF2 : isProtectedCapReg (sFuel2 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pMd : isProtectedCapReg (sMode (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have rBit : (!isProtectedCapReg (sBit (r_A := r_A) j)) = true := by rw [pBit]; rfl
    have hRawTgt := hTgtGe14 _ (CE.hRawHubOff 14).1
    unfold closeCoin2PostBody; repeat' (with_reducible apply progAllowed_append)
    · exact primHubTailCode_progAllowed (r_A := r_A) hrChain _ _ 8 14 retTargets abortPC (validCapTarget_8 .one)
        (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t ht) fun t ht => by
          rw [hretTargets] at ht; simp only [List.mem_append] at ht; rcases ht with (ht1 | ht2) | ht3
          · exact hTgtGe14 t (le_trans hGeSub (skel.hRetBounds subBasePC t ht1).1)
          · exact hTgtGe14 t (le_trans hGeProl (prol.hRetBounds prolPC t ht2).1)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
            rcases ht3 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hTgtGe14 _ (le_trans hGeIU (relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP).1)
            · exact hTgtGe14 _ (le_trans hGePrU (relocCallDispPC_bounds (r_A := r_A) j hr₀ preUnitPC R.handlePreP).1)
            · exact hTgtGe14 _ (le_trans hGeRsU (relocCallDispPC_bounds (r_A := r_A) j hr₀ resUnitPC R.resumeP).1)
            · exact hTgtGe14 _ (le_trans hGePoU (relocCallDispPC_bounds (r_A := r_A) j hr₀ postUnitPC R.handlePostP).1)
            · exact hTgtGe14 _ (le_trans hGeCDU (relocCallDispPC_bounds (r_A := r_A) j hr₀ cdUnitPC R.chDoneP).1)
            · exact hTgtGe14 _ (le_trans hGeFU (relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP).1)
    · exact prol.hProgAllowed prolPC entryPC 14 abortPC (hTgtGe14 _ hGeEnt) (fun _ _ => hTgtGe14 _ (Nat.le_add_right 14 _)) (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t (le_trans hGeProl ht))
    · simp [ProgAllowed, InstrAllowed, pF1, pF2, pMd]
    · exact stageInCode_progAllowed w slotWords j.val (stageBank w j) (entryPC + 3) inMode (fun t ht _ => hTgtGe14 t (le_trans (hLe hGeEnt) ht))
    · exact relocCallUnit_progAllowed (r_A := r_A) _ _ _ initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP (hTgtGe14 _ hGeIC) (hTgtGe14 _ (hLe hGeSub)) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeIU ht))
    · exact skel.hProgAllowed subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC (hTgtGe14 _ hGeHE) (hTgtGe14 _ hGeCH) (hTgtGe14 _ (CE.AE.PE.hMidHubOff 14).1) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeSub ht)) (fun t ht => hTgtGe14 t (le_trans (by decide : 14 ≤ 21) ht))
    · have t1 := hTgtGe14 postCheckPC hGePoC; have t2 := hTgtGe14 preZeroPC (hpreZeroPC ▸ hLe hGeCH); simp [ProgAllowed, InstrAllowed, pF1, t1, t2]
    · exact loadGQAtStageBankCode_progAllowed w j (handleEntryPC + 3) (fun t ht _ => hTgtGe14 t (le_trans (hLe hGeHE) ht))
    · exact relocCallUnit_progAllowed (r_A := r_A) _ _ _ preUnitPC preCallPC preExitPC abortPC R.handlePreP (hTgtGe14 _ hGePrC) (hTgtGe14 _ hGePrE) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGePrU ht))
    · exact preExitCode_progAllowed (r_A := r_A) w slotWords j preExitPC (subBasePC + skel.qRetOff) resEntryPC (hTgtGe14 _ (hLe hGeSub)) (hTgtGe14 _ hGeRsE) (fun t ht _ => hTgtGe14 t (le_trans hGePrE ht))
    · simp [ProgAllowed, InstrAllowed, pMd]
    · exact loadEmptyAtStageBankCode_progAllowed w j
    · exact relocCallUnit_progAllowed (r_A := r_A) _ _ _ resUnitPC resCallPC (subBasePC + skel.qRetOff) abortPC R.resumeP (hTgtGe14 _ hGeRsC) (hTgtGe14 _ (hLe hGeSub)) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeRsU ht))
    · have t1 := hTgtGe14 postZeroPC (hpostZeroPC ▸ hLe hGeCH); simp [ProgAllowed, InstrAllowed, pF2, t1]
    · exact loadGQAtStageBankCode_progAllowed w j (postCheckPC + 2) (fun t ht _ => hTgtGe14 t (le_trans (hLe hGePoC) ht))
    · exact relocCallUnit_progAllowed (r_A := r_A) _ _ _ postUnitPC postCallPC (subBasePC + skel.qRetOff) abortPC R.handlePostP (hTgtGe14 _ hGePoK) (hTgtGe14 _ (hLe hGeSub)) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGePoU ht))
    · exact extractBoolBitCode_progAllowed (sBit j) childHaltPC rBit (hTgtGe14 _ (hLe hGeCH))
    · have t1 := hTgtGe14 loadFinPC hGeLF; have t2 := hTgtGe14 loadCDPC hGeLCD; simp [ProgAllowed, InstrAllowed, pBit, t1, t2]
    · exact loadBoolForStageCode_progAllowed w j
    · exact relocCallUnit_progAllowed (r_A := r_A) _ _ _ cdUnitPC cdCallPC loadFinPC abortPC R.chDoneP (hTgtGe14 _ hGeCDC) (hTgtGe14 _ hGeLF) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeCDU ht))
    · exact loadBoolForStageCode_progAllowed w j
    · exact relocCallUnit_progAllowed (r_A := r_A) _ _ _ finUnitPC finCallPC topHDonePC abortPC R.finishP (hTgtGe14 _ hGeFC) (hTgtGe14 _ hGeHD) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeFU ht))
    · exact coinQCallCode_progAllowed _ _ hRawTgt
    · exact coinQCallCode_progAllowed _ _ hRawTgt
    · exact coinQCallCode_progAllowed _ _ hRawTgt
    · exact coinQCallCode_progAllowed _ _ hRawTgt
    · exact coinQCallCode_progAllowed _ _ hRawTgt
    · exact coinQCallCode_progAllowed _ _ hRawTgt
    · exact canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords topHDonePC (hTgtGe14 _ (hLe hGeHD))
    · exact abortHaltCode_progAllowed w slotWords
  intro rc; unfold closeCoin2ProgBody
  exact singleHub_isQueryBoundP_one S₀ hw1 (by rw [bootPreBody_length, hDispLen]; exact hGeAb) (bootPreBody_progAllowed w prolPC hGeProl) hPostAllow false rc

private theorem closeCoin2ProgBody_instrBits {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (q_prim : ℕ) (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hProgLenSmall : 650 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
     resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
     loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
     cdCallPC finCallPC topHDonePC abortPC : ℕ) (retTargets : List ℕ)
    (hcBase : cBase = skel.numCallers + prol.numCallers)
    (hprolPC : prolPC = 14 + (448 + 2 * (cBase + 6))) (hentryPC : entryPC = prolPC + prol.codeLen)
    (hinitUnitPC : initUnitPC = entryPC + 3 + stageInCodeLen w inMode)
    (hsubBasePC : subBasePC = initUnitPC + stageUnitLen r_A j hr₀ R.initP)
    (hhandleEntryPC : handleEntryPC = subBasePC + skel.codeLen) (hpreUnitPC : preUnitPC = handleEntryPC + 31)
    (hpreExitPC : preExitPC = preUnitPC + stageUnitLen r_A j hr₀ R.handlePreP) (hresEntryPC : resEntryPC = preExitPC + 34)
    (hresUnitPC : resUnitPC = resEntryPC + 3) (hpostCheckPC : postCheckPC = resUnitPC + stageUnitLen r_A j hr₀ R.resumeP)
    (hpostUnitPC : postUnitPC = postCheckPC + 30) (hchildHaltPC : childHaltPC = postUnitPC + stageUnitLen r_A j hr₀ R.handlePostP)
    (hpostZeroPC : postZeroPC = childHaltPC + 7) (hpreZeroPC : preZeroPC = childHaltPC + 9)
    (hloadCDPC : loadCDPC = childHaltPC + 10) (hcdUnitPC : cdUnitPC = loadCDPC + 4)
    (hloadFinPC : loadFinPC = cdUnitPC + stageUnitLen r_A j hr₀ R.chDoneP) (hfinUnitPC : finUnitPC = loadFinPC + 4)
    (hinitCallPC : initCallPC = finUnitPC + stageUnitLen r_A j hr₀ R.finishP)
    (hpreCallPC : preCallPC = initCallPC + 2) (hresCallPC : resCallPC = preCallPC + 2)
    (hpostCallPC : postCallPC = resCallPC + 2) (hcdCallPC : cdCallPC = postCallPC + 2)
    (hfinCallPC : cdCallPC + 2 = finCallPC) (htopHDonePC : topHDonePC = finCallPC + 2) (habortPC : abortPC = topHDonePC + 8)
    (hretTargets : retTargets = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
      [ relocCallDispPC initUnitPC R.initP, relocCallDispPC preUnitPC R.handlePreP,
        relocCallDispPC resUnitPC R.resumeP, relocCallDispPC postUnitPC R.handlePostP,
        relocCallDispPC cdUnitPC R.chDoneP, relocCallDispPC finUnitPC R.finishP ]) :
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * (skel.numCallers + prol.numCallers)) + 60000
    ramProgramBits
      (closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
        cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
        resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
        loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
        cdCallPC finCallPC topHDonePC abortPC retTargets) + (BitCodec.encode false).length ≤ D_linked := by
  intro D_linked; have hj8 := j.isLt
  have hAllPC : abortPC + 15 < immCapC := by
    have hfinCallPC' : finCallPC = cdCallPC + 2 := hfinCallPC.symm
    clear * - hProgLenSmall hcBase hprolPC hentryPC hinitUnitPC hsubBasePC hhandleEntryPC hpreUnitPC hpreExitPC hresEntryPC
      hresUnitPC hpostCheckPC hpostUnitPC hchildHaltPC hloadCDPC hcdUnitPC hloadFinPC hfinUnitPC hinitCallPC hpreCallPC
      hresCallPC hpostCallPC hcdCallPC hfinCallPC' htopHDonePC habortPC
    subst habortPC htopHDonePC hfinCallPC' hcdCallPC hpostCallPC hresCallPC hpreCallPC hinitCallPC hfinUnitPC hloadFinPC
      hcdUnitPC hloadCDPC hchildHaltPC hpostUnitPC hpostCheckPC hresUnitPC hresEntryPC hpreExitPC hpreUnitPC hhandleEntryPC
      hsubBasePC hinitUnitPC hentryPC hprolPC hcBase
    exact coin2_abortPC_lt hProgLenSmall
  have hEO := skel.hEntryOff; have hQO := skel.hQRetOff
  have h2_64_imm : 2 ^ 64 ≤ immCapC := by unfold immCapC; decide
  have hMidSm : CE.AE.PE.midPrimHubPC 14 < immCapC := lt_of_lt_of_le (by have := CE.AE.PE.hMidHubOff 14; omega) h2_64_imm
  have hRawSm : CE.rawPrimHubPC 14 < immCapC := lt_of_lt_of_le (by have := CE.hRawHubOff 14; omega) h2_64_imm
  have hRetLen : retTargets.length = cBase + 6 := by rw [hretTargets]; simp [skel.hRetLen, prol.hRetLen, hcBase]; omega
  have hRetAllSm : ∀ t ∈ retTargets, t < immCapC := fun t ht => by
    have b0 := relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP
    have b1 := relocCallDispPC_bounds (r_A := r_A) j hr₀ preUnitPC R.handlePreP
    have b2 := relocCallDispPC_bounds (r_A := r_A) j hr₀ resUnitPC R.resumeP
    have b3 := relocCallDispPC_bounds (r_A := r_A) j hr₀ postUnitPC R.handlePostP
    have b4 := relocCallDispPC_bounds (r_A := r_A) j hr₀ cdUnitPC R.chDoneP
    have b5 := relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP
    rw [hretTargets] at ht; simp only [List.mem_append] at ht; rcases ht with (ht1 | ht2) | ht3
    · have := (skel.hRetBounds subBasePC t ht1).2; omega
    · have := (prol.hRetBounds prolPC t ht2).2; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3; rcases ht3 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨p, hpDef⟩ : ∃ p, p = closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
      cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
      resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
      loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
      cdCallPC finCallPC topHDonePC abortPC retTargets := ⟨_, rfl⟩
  have hDispLen : queryDispatchLen .one = 6 := rfl
  have hpLen : p.length = abortPC + 3 := by
    rw [hpDef]; unfold closeCoin2ProgBody closeCoin2PostBody
    simp only [List.length_append, constBootHeader_length, bootPreBody_length, queryDispatchCode_length, hDispLen,
      primHubTailCode_length, hRetLen, prol.hCodeLen, stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen,
      loadGQAtStageBankCode_length, preExitCode_length, loadEmptyAtStageBankCode_length, extractBoolBitCode_length,
      loadBoolForStageCode_length, coinQCallCode_length, canonBoolHaltCode_length, abortHaltCode_length,
      List.length_cons, List.length_nil, Nat.add_zero]
    have hfinCallPC' : finCallPC = cdCallPC + 2 := hfinCallPC.symm
    clear * - hcBase hprolPC hentryPC hinitUnitPC hsubBasePC hhandleEntryPC hpreUnitPC hpreExitPC hresEntryPC
      hresUnitPC hpostCheckPC hpostUnitPC hchildHaltPC hloadCDPC hcdUnitPC hloadFinPC hfinUnitPC hinitCallPC
      hpreCallPC hresCallPC hpostCallPC hcdCallPC hfinCallPC' htopHDonePC habortPC
    subst habortPC htopHDonePC hfinCallPC' hcdCallPC hpostCallPC hresCallPC hpreCallPC hinitCallPC hfinUnitPC
      hloadFinPC hcdUnitPC hloadCDPC hchildHaltPC hpostUnitPC hpostCheckPC hresUnitPC hresEntryPC hpreExitPC
      hpreUnitPC hhandleEntryPC hsubBasePC hinitUnitPC hentryPC hprolPC hcBase
    exact coin2_len_eq _ _ _ _ _ _ _ _ _ _
  have hNfbReg := natFieldBits_linkRegs_rChain_le r_A
  have hNfbLen : natFieldBits p.length ≤ 392 := le_trans (natFieldBits_le_of_lt_pow (by omega : p.length < immCapC)) (by decide)
  have hStgBkEndC : stageBank w j + bankSz w < immCapC := by
    unfold stageBank; have h1 := G_geom.bank_lt_immCap (by omega : 4 + j.val + 1 ≤ 15); rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have rsF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsF2 : RegSmall (sFuel2 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsMd : RegSmall (sMode (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit (r_A := r_A) j) = true := regSmall_fR_chain _
  have sPfx := coinTopPrefix_sum_le (q_prim := q_prim) (prolPC := prolPC) (entryPC := entryPC)
    (abortPC := abortPC) (retTargets := retTargets) G_geom prol (by omega) (by omega) (by omega) hRetAllSm (by omega) (by omega)
  have sIn := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .const (sFuel1 (r_A := r_A) j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0 ])
    (p₂ := stageInCode w slotWords j.val (stageBank w j) (entryPC + 3) inMode)
    (by simp [ProgSmallC, InstrSmallC, rsF1, rsF2, rsMd, S.hQFuel1Small, S.hQFuel2Small, c0])
    (stageInCode_progSmallC (r_A := r_A) (basePC := entryPC + 3) G_geom (le_of_lt hj8) inMode hStgBkEndC (by rw [stageInCode_length]; omega) (by cases inMode <;> exact S.hInSmall)))
  have sUInit := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.initP (unitPC := initUnitPC) (callPC := initCallPC) (exitPC := subBasePC + skel.entryOff) (abortPC := abortPC) (by omega) (by omega) (by omega) (by omega)
  have sSkel := skel.hInstrBits subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC (by omega) (by omega) (by omega) hMidSm (by omega)
  have sHE := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .branch (.eq (sMode (r_A := r_A) j) regOne) postCheckPC, .branch (.eq (sFuel1 j) regZero) preZeroPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ])
    (p₂ := loadGQAtStageBankCode w j (handleEntryPC + 3))
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsF1, rsMd, show postCheckPC < immCapC by omega, show preZeroPC < immCapC by omega])
    (loadGQAtStageBankCode_progSmallC j (handleEntryPC + 3) G_geom (by omega)))
  have sUPre := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.handlePreP (unitPC := preUnitPC) (callPC := preCallPC) (exitPC := preExitPC) (abortPC := abortPC) (by omega) (by omega) (by omega) (by omega)
  have sPEx := ramInstrBits_sum_le_of_progSmallC (preExitCode_progSmallC (r_A := r_A) j preExitPC (subBasePC + skel.qRetOff) resEntryPC G_geom (by omega) (by omega) (by omega))
  have sRsE := ramInstrBits_sum_le_of_progSmallC (progSmallC_append (p₁ := [ .const (sMode (r_A := r_A) j) 1 ]) (p₂ := loadEmptyAtStageBankCode w j) (by simp [ProgSmallC, InstrSmallC, rsMd, c1]) (loadEmptyAtStageBankCode_progSmallC j G_geom))
  have sURes := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.resumeP (unitPC := resUnitPC) (callPC := resCallPC) (exitPC := subBasePC + skel.qRetOff) (abortPC := abortPC) (by omega) (by omega) (by omega) (by omega)
  have sPoC := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [ .branch (.eq (sFuel2 (r_A := r_A) j) regZero) postZeroPC, .bin .sub (sFuel2 j) (sFuel2 j) regOne ])
    (p₂ := loadGQAtStageBankCode w j (postCheckPC + 2))
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsF2, show postZeroPC < immCapC by omega])
    (loadGQAtStageBankCode_progSmallC j (postCheckPC + 2) G_geom (by omega)))
  have sUPost := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.handlePostP (unitPC := postUnitPC) (callPC := postCallPC) (exitPC := subBasePC + skel.qRetOff) (abortPC := abortPC) (by omega) (by omega) (by omega) (by omega)
  have sCH := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := extractBoolBitCode (sBit (r_A := r_A) j) childHaltPC)
    (p₂ := [ .branch (.eq (sMode j) regOne) loadFinPC, .jump loadCDPC, .const (sBit j) 0, .jump loadFinPC, .const (sBit j) 0 ])
    (extractBoolBitCode_progSmallC (sBit j) childHaltPC rsBit (by omega))
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsMd, rsBit, show loadFinPC < immCapC by omega, show loadCDPC < immCapC by omega, c0]))
  have sLB := ramInstrBits_sum_le_of_progSmallC (loadBoolForStageCode_progSmallC (r_A := r_A) j G_geom)
  have sUCD := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.chDoneP (unitPC := cdUnitPC) (callPC := cdCallPC) (exitPC := loadFinPC) (abortPC := abortPC) (by omega) (by omega) (by omega) (by omega)
  have sUFin := relocCallUnit_stage_bits_le (r_A := r_A) j hr₀ G_geom R.finishP (unitPC := finUnitPC) (callPC := finCallPC) (exitPC := topHDonePC) (abortPC := abortPC) (by omega) (by omega) (by omega) (by omega)
  have sCalls : ((coinQCallCode (r_A := r_A) (cBase + 0) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 3) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 4) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 5) (CE.rawPrimHubPC 14)).map ramInstrBits).sum ≤ 500 * 12 := by
    have mk := fun (k : ℕ) (hk : k < 6) => ramInstrBits_sum_le_of_progSmallC (coinQCallCode_progSmallC (r_A := r_A) (callerID := cBase + k) (lt_of_lt_of_le (by omega) h2_64_imm) hRawSm)
    have h0 := mk 0 (by decide); have h1 := mk 1 (by decide); have h2 := mk 2 (by decide)
    have h3 := mk 3 (by decide); have h4 := mk 4 (by decide); have h5 := mk 5 (by decide)
    simp only [List.map_append, List.sum_append, coinQCallCode_length] at h0 h1 h2 h3 h4 h5 ⊢; omega
  have sHalt := ramInstrBits_sum_le_of_progSmallC (canonBoolHaltCode_progSmallC (r_A := r_A) (basePC := topHDonePC) G_geom (by omega))
  have sAb := ramInstrBits_sum_le_of_progSmallC (abortHaltCode_progSmallC (r_A := r_A) G_geom)
  simp only [List.length_append, stageInCode_length, loadGQAtStageBankCode_length, preExitCode_length,
    loadEmptyAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length,
    canonBoolHaltCode_length, abortHaltCode_length, List.length_cons, List.length_nil] at sIn sHE sPEx sRsE sPoC sCH sLB sHalt sAb
  have hMapSum : (p.map ramInstrBits).sum ≤
      500 * (462 + 2 * (cBase + 6)) + prol.instrBitsBound + 500 * (3 + stageInCodeLen w inMode) +
      (ramProgramBits R.initP + 10000 * R.initP.length + 1000) + skel.instrBitsBound +
      500 * 31 + (ramProgramBits R.handlePreP + 10000 * R.handlePreP.length + 1000) +
      500 * 34 + 500 * 3 + (ramProgramBits R.resumeP + 10000 * R.resumeP.length + 1000) +
      500 * 30 + (ramProgramBits R.handlePostP + 10000 * R.handlePostP.length + 1000) +
      500 * 10 + 500 * 4 + (ramProgramBits R.chDoneP + 10000 * R.chDoneP.length + 1000) +
      500 * 4 + (ramProgramBits R.finishP + 10000 * R.finishP.length + 1000) + 500 * 12 + 500 * 8 + 500 * 3 := by
    rw [hpDef]; unfold closeCoin2ProgBody closeCoin2PostBody
    have hA : ((constBootHeader (r_R := rChain) (r_A := r_A) w q_prim 0 0 0 ++ bootPreBody w prolPC ++
        queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
        (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
          prol.mkCode prolPC entryPC 14 abortPC)).map ramInstrBits).sum ≤ 500 * (462 + 2 * (cBase + 6)) + prol.instrBitsBound := by
      simp only [List.map_append, List.sum_append] at sPfx ⊢; rw [hRetLen] at sPfx; omega
    have hB := map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits
      (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits
      (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits
      (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits
      (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits
      (map_sum_append_le ramInstrBits (map_sum_append_le ramInstrBits sIn sUInit) sSkel) sHE) sUPre) sPEx)
      sRsE) sURes) sPoC) sUPost) sCH) sLB) sUCD) sLB) sUFin) sCalls) sHalt) sAb
    simp only [List.map_append, List.sum_append] at hA hB ⊢; omega
  rw [← hpDef]; unfold ramProgramBits; dsimp only [D_linked]
  have hEncFalse : (BitCodec.encode false).length = 1 := rfl; rw [hEncFalse]
  clear * - hNfbReg hNfbLen hMapSum hcBase; subst hcBase; omega

@[expose] def closeCoin2Prog {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} {Ctx : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (qFuel₁ qFuel₂ q_prim : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let cBase := skel.numCallers + prol.numCallers
  let hubTailLen := 448 + 2 * (cBase + 6)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 3 + stageInCodeLen w inMode
  let uInit := stageUnitLen r_A j hr₀ R.initP
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let preUnitPC := handleEntryPC + 31
  let uPre := stageUnitLen r_A j hr₀ R.handlePreP
  let preExitPC := preUnitPC + uPre
  let resEntryPC := preExitPC + 34
  let resUnitPC := resEntryPC + 3
  let uRes := stageUnitLen r_A j hr₀ R.resumeP
  let postCheckPC := resUnitPC + uRes
  let postUnitPC := postCheckPC + 30
  let uPost := stageUnitLen r_A j hr₀ R.handlePostP
  let childHaltPC := postUnitPC + uPost
  let postZeroPC := childHaltPC + 7
  let preZeroPC := childHaltPC + 9
  let loadCDPC := childHaltPC + 10
  let cdUnitPC := loadCDPC + 4
  let uCD := stageUnitLen r_A j hr₀ R.chDoneP
  let loadFinPC := cdUnitPC + uCD
  let finUnitPC := loadFinPC + 4
  let uFin := stageUnitLen r_A j hr₀ R.finishP
  let initCallPC := finUnitPC + uFin
  let preCallPC := initCallPC + 2
  let resCallPC := preCallPC + 2
  let postCallPC := resCallPC + 2
  let cdCallPC := postCallPC + 2
  let finCallPC := cdCallPC + 2
  let topHDonePC := finCallPC + 2
  let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC preUnitPC R.handlePreP,
      relocCallDispPC resUnitPC R.resumeP,
      relocCallDispPC postUnitPC R.handlePostP,
      relocCallDispPC cdUnitPC R.chDoneP,
      relocCallDispPC finUnitPC R.finishP ]
  closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
    cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC
    resEntryPC resUnitPC postCheckPC postUnitPC childHaltPC postZeroPC preZeroPC
    loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
    cdCallPC finCallPC topHDonePC abortPC retTargets

private def coin2RelNoQ_at15 (w r_A T_linked : ℕ)
    (o_L : Option (List Bool × RAMCfg (linkRegs rChain r_A))) (y : Bool) : Prop :=
  ∃ (out : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (y' : Bool) (rem : List Bool),
    o_L = some (out, c_end) ∧ c_end.time ≤ T_linked ∧
    (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
    BitCodec.decode (α := Bool) out = some (y', rem) ∧ y' = y

private def coin2ParentInv {Ctx : Type} {r_A : ℕ}
    (w : ℕ) (j : Fin 8) {R : TwoStageRAMTransducer} (hr₀ : R.r ≤ 256)
    (qFuel₁ qFuel₂ : ℕ)
    (InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop)
    (InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop)
    (o : Ctx)
    (st : Bool × ℕ × ℕ × RAMSnapshot R.r)
    (c : RAMCfg (linkRegs rChain r_A)) : Prop :=
  RAMDataFits w st.2.2.2.data ∧
  (if st.1 = false then
     st.2.1 ≤ qFuel₁ ∧ st.2.2.1 = qFuel₂ ∧ InvPre o st.2.1 st.2.2.2 ∧
     c.data.regs (sMode j) = 0
   else
     st.2.2.1 ≤ qFuel₂ ∧ InvPost o st.2.2.1 st.2.2.2 ∧
     c.data.regs (sMode j) = 1) ∧
  c.data.regs (sFuel1 j) = st.2.1 ∧
  c.data.regs (sFuel2 j) = st.2.2.1 ∧
  (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr₀ idx)) = st.2.2.2.data.regs idx) ∧
  (∀ u < bankSz w, c.data.mem (stageBank w j + u) = st.2.2.2.data.mem u)

private def coin2ParentReserve {α : Type}
    (qFuel₂ preStepBudget pauseTransBudget postStepBudget tailCDBudget : ℕ)
    (st : Bool × ℕ × ℕ × α) : ℕ :=
  if st.1 = false then
    st.2.1 * preStepBudget + pauseTransBudget + qFuel₂ * postStepBudget + tailCDBudget
  else
    st.2.2.1 * postStepBudget + tailCDBudget

private theorem coin2ParentInv_pres {Ctx : Type} {r_A slotWords : ℕ}
    (w : ℕ) (j : Fin 8) {R : TwoStageRAMTransducer} (hr₀ : R.r ≤ 256) (qFuel₁ qFuel₂ : ℕ)
    (InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop) (o : Ctx) {primCls : Fin 4}
    {st : Bool × ℕ × ℕ × RAMSnapshot R.r} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}
    (hInv : coin2ParentInv w j hr₀ qFuel₁ qFuel₂ InvPre InvPost o st c₁)
    (hAbv : ∀ rg, IsSavedAbove primCls j.val rg → c₂.data.regs rg = c₁.data.regs rg)
    (hMemAbv : ∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) :
    coin2ParentInv w j hr₀ qFuel₁ qFuel₂ InvPre InvPost o st c₂ := by
  have hj8 := j.isLt; rcases hInv with ⟨hF, hMdI, hSF1, hSF2, hRg, hBm⟩
  refine ⟨hF, ?_, (hAbv (sFuel1 j) (isSavedAbove_sReg j (by omega) (by omega))).trans hSF1,
    (hAbv (sFuel2 j) (isSavedAbove_sReg j (by omega) (by omega))).trans hSF2,
    fun idx => (hAbv _ (isSavedAbove_embStage j hr₀ idx)).trans (hRg idx),
    fun u hu => (hMemAbv _ (isSavedMemAbove_stageBank j hu)).trans (hBm u hu)⟩
  have hMdEq : c₂.data.regs (sMode j) = c₁.data.regs (sMode j) :=
    hAbv (sMode j) (isSavedAbove_sReg j (by omega) (by omega))
  cases hst : st.1 <;> simp only [hst, ↓reduceIte] at hMdI ⊢
  · exact ⟨hMdI.1, hMdI.2.1, hMdI.2.2.1, hMdEq.trans hMdI.2.2.2⟩
  · exact ⟨hMdI.1, hMdI.2.1, hMdEq.trans hMdI.2.2⟩

private structure Coin2ExecCtx {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    {In : Type} {r_A w slotWords : ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) (j : Fin 8)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (inMode : StageInMode) (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec) (n_in nAns_in : ℕ) where
  T_linked : ℕ
  abortPC : ℕ
  cBase : ℕ
  entryPC : ℕ
  initUnitPC : ℕ
  handleEntryPC : ℕ
  preExitPC : ℕ
  resEntryPC : ℕ
  postCheckPC : ℕ
  childHaltPC : ℕ
  loadFinPC : ℕ
  initCallPC : ℕ
  preCallPC : ℕ
  resCallPC : ℕ
  postCallPC : ℕ
  cdCallPC : ℕ
  finCallPC : ℕ
  topHDonePC : ℕ
  subEntryPC : ℕ
  qRetPC : ℕ
  retTargets : List ℕ
  p : RAMProgram (linkRegs rChain r_A)
  hMode : ModeSpec .one S₀ w clsPredOne
  H_hub : HubCtx hrChain w T_linked abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) retTargets abortPC p
  hRetLen : retTargets.length = cBase + 6
  hCallersFit : cBase + 6 < 2 ^ 64
  hInitUnitPC : entryPC + 3 + stageInCodeLen w inMode = initUnitPC
  hRet0 : retTargets[cBase + 0]'(by rw [hRetLen]; omega) = relocCallDispPC initUnitPC R.initP
  hRet1 : retTargets[cBase + 1]'(by rw [hRetLen]; omega) = relocCallDispPC (handleEntryPC + 31) R.handlePreP
  hRet2 : retTargets[cBase + 2]'(by rw [hRetLen]; omega) = relocCallDispPC (resEntryPC + 3) R.resumeP
  hRet3 : retTargets[cBase + 3]'(by rw [hRetLen]; omega) = relocCallDispPC (postCheckPC + 30) R.handlePostP
  hRet4 : retTargets[cBase + 4]'(by rw [hRetLen]; omega) = relocCallDispPC (childHaltPC + 10 + 4) R.chDoneP
  hRet5 : retTargets[cBase + 5]'(by rw [hRetLen]; omega) = relocCallDispPC (loadFinPC + 4) R.finishP
  hPFuelC : ProgAt p entryPC [ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0 ]
  hPStgIn : ProgAt p (entryPC + 3) (stageInCode w slotWords j.val (stageBank w j) (entryPC + 3) inMode)
  hPUInit : ProgAt p initUnitPC (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) initUnitPC initCallPC subEntryPC abortPC R.initP)
  hPHEHdr : ProgAt p handleEntryPC [ .branch (.eq (sMode j) regOne) postCheckPC, .branch (.eq (sFuel1 j) regZero) (childHaltPC + 9), .bin .sub (sFuel1 j) (sFuel1 j) regOne ]
  hPHELoad : ProgAt p (handleEntryPC + 3) (loadGQAtStageBankCode w j (handleEntryPC + 3))
  hPUPre : ProgAt p (handleEntryPC + 31) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (handleEntryPC + 31) preCallPC preExitPC abortPC R.handlePreP)
  hPPEx : ProgAt p preExitPC (preExitCode w slotWords j preExitPC qRetPC resEntryPC)
  hPRsHdr : ProgAt p resEntryPC [ .const (sMode j) 1 ]
  hPLoadE : ProgAt p (resEntryPC + 1) (loadEmptyAtStageBankCode w j)
  hPURes : ProgAt p (resEntryPC + 3) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (resEntryPC + 3) resCallPC qRetPC abortPC R.resumeP)
  hPPoHdr : ProgAt p postCheckPC [ .branch (.eq (sFuel2 j) regZero) (childHaltPC + 7), .bin .sub (sFuel2 j) (sFuel2 j) regOne ]
  hPPoLoad : ProgAt p (postCheckPC + 2) (loadGQAtStageBankCode w j (postCheckPC + 2))
  hPUPost : ProgAt p (postCheckPC + 30) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (postCheckPC + 30) postCallPC qRetPC abortPC R.handlePostP)
  hPCHExt : ProgAt p childHaltPC (extractBoolBitCode (sBit j) childHaltPC)
  hPCHTail : ProgAt p (childHaltPC + 5) [ .branch (.eq (sMode j) regOne) loadFinPC, .jump (childHaltPC + 10), .const (sBit j) 0, .jump loadFinPC, .const (sBit j) 0 ]
  hPLBCD : ProgAt p (childHaltPC + 10) (loadBoolForStageCode w j)
  hPUCD : ProgAt p (childHaltPC + 10 + 4) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (childHaltPC + 10 + 4) cdCallPC loadFinPC abortPC R.chDoneP)
  hPLBFin : ProgAt p loadFinPC (loadBoolForStageCode w j)
  hPUFin : ProgAt p (loadFinPC + 4) (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) (loadFinPC + 4) finCallPC topHDonePC abortPC R.finishP)
  hPCall0 : ProgAt p initCallPC (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14))
  hPCall1 : ProgAt p preCallPC (coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14))
  hPCall2 : ProgAt p resCallPC (coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14))
  hPCall3 : ProgAt p postCallPC (coinQCallCode (cBase + 3) (CE.rawPrimHubPC 14))
  hPCall4 : ProgAt p cdCallPC (coinQCallCode (cBase + 4) (CE.rawPrimHubPC 14))
  hPCall5 : ProgAt p finCallPC (coinQCallCode (cBase + 5) (CE.rawPrimHubPC 14))
  hPHalt : ProgAt p topHDonePC (canonBoolHaltCode w slotWords topHDonePC)
  cInit : ℕ
  cPre : ℕ
  cRes : ℕ
  cPost : ℕ
  cCD : ℕ
  cFin : ℕ
  preStepBudget : ℕ
  postStepBudget : ℕ
  hPreSB_eq : preStepBudget = 21 * n_in + cPre + 11 * nAns_in + 45
  hPostSB_eq : postStepBudget = 21 * n_in + cPost + 20
  hcInit_eq : coinPhaseCost w (cBase + 5) R.tInit Q_init = cInit
  hcRes_eq : coinPhaseCost w (cBase + 5) R.tRes Q_res = cRes
  hcCD_eq : coinPhaseCost w (cBase + 5) R.tCD Q_cd = cCD
  hcFin_eq : coinPhaseCost w (cBase + 5) R.tFin Q_fin = cFin
  hCP_pre : ∀ gq, coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tPre R.tPreK ws.game gq) Q_pre ≤ cPre
  hCP_post : ∀ gq, coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tPost R.tPostK ws.game gq) Q_post ≤ cPost

section Coin2StepHelpers

variable {ιP ι₀ ιG ιT : Type}
  {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
  (CE : CoinTopEnv Prim bPrim S₀ bS₀)
  {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {Ctx In : Type} {r_A w slotWords : ℕ}
  {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
  (j : Fin 8) (G_geom : BankGeom w slotWords)
  (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
  (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
  (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
  (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
  {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
  {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
  {InvFin : Ctx → RAMSnapshot R.r → Prop}

private abbrev Coin2Resume
    (X : Coin2ExecCtx (r_A := r_A) (w := w) (slotWords := slotWords) CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin n_in nAns_in)
    (ansG_in : G_in.Domain → ℕ)
    (InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop)
    (o : Ctx) (gq : G_in.Domain) (bRem : ℕ) (c_up : RAMCfg (linkRegs rChain r_A))
    (K_after : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      Bool × ℕ × ℕ × RAMSnapshot R.r → OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool) : Prop :=
  ∀ (ans : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a })
    (ansBits : List Bool) (st' : Bool × ℕ × ℕ × RAMSnapshot R.r) (cap0' cap1' qParent : ℕ)
    (cRet : RAMCfg (linkRegs rChain r_A)),
    BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ ansBits →
    ansBits.length ≤ ansG_in gq → GlobalStateInv w cRet →
    coin2ParentInv w j hr₀ qFuel₁ qFuel₂ InvPre InvPost o st' cRet →
    cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' → cRet.pc = X.qRetPC →
    cRet.data.regs regALen = ansBits.length →
    unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
    (4 + j.val) * bankSz w ≤ cRet.data.regs regAPtr →
    (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * j.val) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
    (∀ rg, IsSavedBelow j.val rg → cRet.data.regs rg = c_up.data.regs rg) →
    (∀ addr, IsSavedMemBelow w slotWords j.val addr → cRet.data.mem addr = c_up.data.mem addr) →
    cRet.time + bRem + coin2ParentReserve qFuel₂ X.preStepBudget (10 + X.cRes) X.postStepBudget (25 + X.cCD + X.cFin) st' ≤ X.T_linked →
    cRet.queries = c_up.queries + qParent →
    CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) (coin2RelNoQ_at15 w r_A X.T_linked)
      cap0' cap1' (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w X.p X.T_linked cRet)) (K_after ans st')

private theorem closeCoin2_stepStage1_resume_at15
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (X : Coin2ExecCtx (r_A := r_A) (w := w) (slotWords := slotWords) CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin n_in nAns_in)
    (o : Ctx) (gq : G_in.Domain) (fuel₁' cap0_p cap1_u bRem : ℕ) (c_up c_pex : RAMCfg (linkRegs rChain r_A))
    (K_after : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      Bool × ℕ × ℕ × RAMSnapshot R.r → OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool)
    (tailB : List Bool) (snap' : RAMSnapshot R.r) (hFits' : RAMDataFits w snap'.data)
    (hPostTrue :
      RAMPhaseHaltsStepAt Prim w R.resumeP R.tRes Q_res.qPrim (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun respBits snap₁ => respBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ respBits ∧
          InvPost o qFuel₂ snap₁) snap' (ws.cIn₂.encode ()) ∧
      RAMPhaseCanonQueriesWhere Prim w (fun rawLen qbs => ∃ pq : Prim.Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        R.resumeP R.tRes bPrim snap' (ws.cIn₂.encode ()) ∧
      CoinPhaseQBound Prim w bPrim R.resumeP R.tRes Q_res snap' (ws.cIn₂.encode ()))
    (hGPex : GlobalStateInv w c_pex)
    (hRPex : ∀ rg, IsSavedBelow j.val rg → c_pex.data.regs rg = c_up.data.regs rg)
    (hMPex : ∀ addr, IsSavedMemBelow w slotWords j.val addr → c_pex.data.mem addr = c_up.data.mem addr)
    (hF1Pex : c_pex.data.regs (sFuel1 j) = fuel₁') (hF2Pex : c_pex.data.regs (sFuel2 j) = qFuel₂)
    (hC0Pex : c_pex.data.regs (capReg 0) = cap0_p) (hC1Pex : c_pex.data.regs (capReg 1) = cap1_u)
    (hQLePex : c_up.queries ≤ c_pex.queries) (hpcPex : c_pex.pc = X.preExitPC)
    (hALPex : c_pex.data.regs regALen = (true :: tailB).length)
    (hAPHiPex : c_pex.data.regs regAPtr + wordsFor w (true :: tailB).length ≤ stageBank w j + bankSz w)
    (hUnpPex : unpackWords w c_pex.data.mem (c_pex.data.regs regAPtr) (true :: tailB).length = true :: tailB)
    (hRegsPex : ∀ i : Fin R.r, c_pex.data.regs (fR (embStage j hr₀ i)) = snap'.data.regs i)
    (hMemPex : ∀ u < bankSz w, c_pex.data.mem (stageBank w j + u) = snap'.data.mem u)
    (hTimePex : c_pex.time + (bRem + (11 * nAns_in + 25 +
      (fuel₁' * X.preStepBudget + (10 + X.cRes) + qFuel₂ * X.postStepBudget + (25 + X.cCD + X.cFin)))) ≤ X.T_linked)
    (hResume : Coin2Resume CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin X ansG_in InvPre InvPost o gq bRem c_up K_after) :
    CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) (coin2RelNoQ_at15 w r_A X.T_linked) cap0_p 0
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w X.p X.T_linked c_pex))
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.resumeP R.tRes snap' [])) >>=
        fun (respBits, snap₁) =>
          if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
            K_after ⟨ws.game.decR gq respBits, hSh⟩ (true, fuel₁', qFuel₂, snap₁)
          else pure false) := by
  have hj8 := j.isLt; have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  obtain ⟨hResH, hResC, hResQ⟩ := hPostTrue; rw [S.hIn2Enc] at hResH hResC hResQ
  obtain ⟨c_re0, hsTrue, hGRe0, hpcRe0, hMemRe0, hqRe0, htRe0, hFrRe0⟩ :=
    preExitCode_exec_true (spec := S₀) (maxTime := X.T_linked) j tailB G_geom X.hPPEx c_pex hpcPex hGPex hALPex hAPHiPex hUnpPex (by omega)
  let c_re1 := RAMCfg.mk (X.resEntryPC + 1) (c_re0.data.set (sMode j) 1) (c_re0.time + 1) c_re0.queries c_re0.touched
  have hsMd1 : ramExec (spec := S₀) w X.p X.T_linked c_re0 = ramExec (spec := S₀) w X.p X.T_linked c_re1 := by
    simpa [c_re1, hpcRe0] using exec_const (spec := S₀) c_re0 (by rw [hpcRe0]; exact X.hPRsHdr 0 (by simp))
      (by unfold Fits; have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 64) hPow64; omega) (by omega)
  obtain ⟨c_ru, hsLE, hGRu, hpcRu, hMemBankRu, hMemOutRu, hqRu, htRu, hFrRu⟩ :=
    loadEmptyAtStageBankCode_exec (spec := S₀) (maxTime := X.T_linked) j G_geom X.hPLoadE snap' c_re1 rfl
      (globalStateInv_of_single_fR hGRe0 rfl rfl (Finset.Subset.refl _))
      (fun u hu => by change c_re0.data.mem _ = _; rw [hMemRe0]; exact hMemPex u hu) (by dsimp [c_re1]; omega)
  have hFrStep : ∀ rg : Fin (linkRegs rChain r_A), rg ≠ regBank → rg ≠ sMode j → rg ≠ regTmp1 →
      c_ru.data.regs rg = c_pex.data.regs rg := fun rg h1 h2 h3 =>
    (hFrRu rg h1).trans ((set_regs_ne c_re0.data h2).trans (hFrRe0 rg h3))
  have hC1Ru : c_ru.data.regs (capReg 1) = cap1_u := (hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans hC1Pex
  rw [hsTrue, hsMd1, hsLE]; intro hB0R _
  refine (coinPhase_exec CE S.hLawPrim j hr₀ R.resumeP Q_res G_geom X.hMode (by rw [X.hRetLen]; omega) X.hRet2 X.H_hub
    (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 2 < 2 ^ 64) hPow64) S.hSitesRes S.hTResBank S.hwTRes
    X.hPURes X.hPCall2 (coin2RelNoQ_at15 w r_A X.T_linked)
    (fun c => (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_up.data.regs rg) ∧
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_up.data.mem addr) ∧
      c.data.regs (sFuel1 j) = fuel₁' ∧ c.data.regs (sFuel2 j) = qFuel₂ ∧ c.data.regs (sMode j) = 1)
    (coinPhase_localPres_5 j) (bRem + (qFuel₂ * X.postStepBudget + (25 + X.cCD + X.cFin)))
    (fun (respBits, snap₁) => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
        K_after ⟨ws.game.decR gq respBits, hSh⟩ (true, fuel₁', qFuel₂, snap₁) else pure false)
    (fun respBits snap₁ cap0_r c_rex hFits₁ ⟨hRespLen, hPairRes, hInv₁⟩ hGRex ⟨hRRex, hMRex, hF1Rex, hF2Rex, hMdRex⟩
        hC0Rex hC1Rex0 hQLeRex0 hpcRex ⟨hALRex, _⟩ hAPLoRex hAPHiRex hUnpRex hRegsRex hMemRex hTimeRex => by
      have hSh := shortAnsAt_of_pair_encode_append hRespLen hPairRes
      simp only [hSh, ↓reduceDIte]; intro hB0'' _
      exact hResume ⟨ws.game.decR gq respBits, hSh⟩ respBits (true, fuel₁', qFuel₂, snap₁) cap0_r cap1_u (c_rex.queries - c_up.queries) c_rex
        hPairRes hRespLen hGRex ⟨hFits₁, by simp only [Bool.true_eq_false, ↓reduceIte]; exact ⟨le_rfl, hInv₁, hMdRex⟩,
          hF1Rex, hF2Rex, hRegsRex, hMemRex⟩ hC0Rex (hC1Rex0.trans hC1Ru) hpcRex hALRex hUnpRex hAPLoRex
        (Or.inl (le_trans hAPHiRex (stageBank_end j))) hRRex hMRex
        (by dsimp only [coin2ParentReserve]; simp only [Bool.true_eq_false, ↓reduceIte]; clear * - hTimeRex; omega)
        (by dsimp only [c_re1] at hqRu; clear * - hQLePex hqRe0 hqRu hQLeRex0; omega)
        hB0'' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u)))
    hFits' hResH hResC hResQ hGRu
    ⟨fun rg hB => (hFrStep rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_high_fR hB _ (by dsimp [sMode]; omega) (by dsimp [sMode]; omega))
        (isSavedBelow_ne_sys hB (by decide))).trans (hRPex rg hB),
     fun addr hM => (hMemOutRu addr (isSavedMemBelow_not_stageBank j le_rfl hM)).trans (by change c_re0.data.mem addr = _; rw [hMemRe0]; exact hMPex addr hM),
     (hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans hF1Pex,
     (hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans hF2Pex,
     (hFrRu _ (by linker_ne)).trans (set_regs_self c_re0.data (sMode j) 1)⟩
    ((hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans hC0Pex) hpcRu
    (fun idx => (hFrStep _ (by linker_ne) (by linker_ne) (by linker_ne)).trans (hRegsPex idx)) hMemBankRu
    (by rw [X.hRetLen, show X.cBase + 6 - 1 = X.cBase + 5 by omega, X.hcRes_eq]; dsimp [c_re1] at htRu; omega))
    hB0R (isQueryBoundP_false_cls1 _)

private theorem closeCoin2_stepStage1_at15
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (X : Coin2ExecCtx (r_A := r_A) (w := w) (slotWords := slotWords) CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin n_in nAns_in)
    (o : Ctx) (gq : G_in.Domain) (f₁ f₂ : ℕ) (snap : RAMSnapshot R.r) (cap0_u cap1_u bRem : ℕ) (c_up : RAMCfg (linkRegs rChain r_A))
    (K_after : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      Bool × ℕ × ℕ × RAMSnapshot R.r → OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool)
    (hGQPred : qPredIn gq) (hGQLen : (BitCodec.encode gq).length ≤ n_in) (hGUp : GlobalStateInv w c_up)
    (hPInv : coin2ParentInv w j hr₀ qFuel₁ qFuel₂ InvPre InvPost o (false, f₁, f₂, snap) c_up)
    (hC0Up : c_up.data.regs (capReg 0) = cap0_u) (hC1Up : c_up.data.regs (capReg 1) = cap1_u)
    (hpcUp : c_up.pc = X.handleEntryPC) (hOPUp : c_up.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOLUp : c_up.data.regs regOutLen = (BitCodec.encode gq).length)
    (hUnpUp : unpackWords w c_up.data.mem (upGQSlot w slotWords j.val) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hTimeUp : c_up.time + bRem + coin2ParentReserve qFuel₂ X.preStepBudget (10 + X.cRes) X.postStepBudget (25 + X.cCD + X.cFin) (false, f₁, f₂, snap) ≤ X.T_linked)
    (hResume : Coin2Resume CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin X ansG_in InvPre InvPost o gq bRem c_up K_after) :
    CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) (coin2RelNoQ_at15 w r_A X.T_linked) cap0_u cap1_u
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w X.p X.T_linked c_up))
      (coin2StepG CE ansG_in w R ws gq (false, f₁, f₂, snap) K_after) := by
  have hj8 := j.isLt; have hSF := G_geom.hSlot_fit; have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hCB6 : X.cBase + 6 - 1 = X.cBase + 5 := by omega
  rcases hPInv with ⟨hFitsSn, hMdI, hSF1Up, hSF2Up, hRgUp, hBmUp⟩
  dsimp only [coin2ParentReserve] at hMdI hSF1Up hSF2Up hRgUp hBmUp hTimeUp; simp only [↓reduceIte] at hMdI hTimeUp
  rcases hMdI with ⟨hf1Le, hf2Eq, hInvSn, hMd0Up⟩; rw [hf2Eq] at hSF2Up ⊢
  let c_he0 := RAMCfg.mk (X.handleEntryPC + 1) c_up.data (c_up.time + 1) c_up.queries c_up.touched
  have hsM0 : ramExec (spec := S₀) w X.p X.T_linked c_up = ramExec (spec := S₀) w X.p X.T_linked c_he0 := by
    simpa [c_he0, hpcUp] using exec_branch_eq_false (spec := S₀) c_up (by rw [hpcUp]; exact X.hPHEHdr 0 (by simp))
      (by rw [hMd0Up, hGUp.hOne]; decide) (by omega)
  cases f₁ with
  | zero =>
      let c_pz := RAMCfg.mk (X.childHaltPC + 9) c_up.data (c_up.time + 2) c_up.queries c_up.touched
      let c_lcd := RAMCfg.mk (X.childHaltPC + 10) (c_pz.data.set (sBit j) 0) (c_pz.time + 1) c_pz.queries c_pz.touched
      have hsZ : ramExec (spec := S₀) w X.p X.T_linked c_he0 = ramExec (spec := S₀) w X.p X.T_linked c_pz :=
        exec_branch_eq_true c_he0 (X.hPHEHdr 1 (by simp)) (by change c_up.data.regs (sFuel1 j) = c_up.data.regs regZero; rw [hSF1Up, hGUp.hZero]) (by dsimp [c_he0]; omega)
      have hsB0 : ramExec (spec := S₀) w X.p X.T_linked c_pz = ramExec (spec := S₀) w X.p X.T_linked c_lcd :=
        exec_const c_pz (by dsimp only [c_pz]; exact X.hPCHTail 4 (by simp)) (Nat.two_pow_pos w) (by dsimp [c_pz]; omega)
      obtain ⟨hCDH, hCDC, hCDQ⟩ := S.hCD o 0 snap hInvSn false
      dsimp only [coin2StepG]; rw [hsM0, hsZ, hsB0]; intro hB0 _
      exact coinCDAndFin_exec_at15 CE S.hLawPrim j hr₀ R.chDoneP R.finishP Q_cd Q_fin (InvFin o) ws.cOut.decodeOut S.hOutDec G_geom X.hMode
        (by rw [X.hRetLen]; omega) X.hRet4 (by rw [X.hRetLen]; omega) X.hRet5 X.H_hub
        (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 4 < 2 ^ 64) hPow64)
        (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 5 < 2 ^ 64) hPow64)
        S.hSitesCD S.hTCDBank S.hwTCD S.hSitesFin S.hTFinBank S.hwTFin X.hPLBCD X.hPUCD X.hPCall4 X.hPLBFin X.hPUFin X.hPCall5 X.hPHalt
        false c_lcd hFitsSn hCDH hCDC hCDQ (fun sn hIF => S.hFin o sn hIF false) (globalStateInv_of_single_fR hGUp rfl rfl (Finset.Subset.refl _))
        rfl ((set_regs_ne c_up.data (by linker_ne)).trans hC0Up) (set_regs_self c_up.data (sBit j) 0)
        (fun idx => (set_regs_ne c_up.data (by linker_ne)).trans (hRgUp idx)) hBmUp
        (by rw [X.hRetLen, hCB6, X.hcCD_eq, X.hcFin_eq]; dsimp [c_lcd, c_pz]; omega) hB0 (isQueryBoundP_false_cls1 _)
  | succ fuel₁' =>
      rw [Nat.succ_mul] at hTimeUp
      obtain ⟨c_hl, hsLoad, hGHl, hpcHl, hMemBankHl, hMemSavedHl, hqHl, htHl, hFuelHl, hRegSavedHl, hFrHl⟩ :=
        coin_decFuel_loadGQ (spec := S₀) (maxTime := X.T_linked) (zeroPC := X.childHaltPC + 9) j ⟨16 + 12 * j.val, by unfold rChain; omega⟩ (by dsimp; omega) (by dsimp; omega)
          fuel₁' (by have := S.hQFuel1Fit; unfold Fits at *; omega) (BitCodec.encode gq) G_geom
          (fun k hk => by simpa [c_he0, sFuel1, Nat.add_assoc, Nat.add_comm 1 k] using X.hPHEHdr (k + 1) (by simp only [List.length_cons, List.length_nil] at hk ⊢; omega))
          (by simpa [c_he0, Nat.add_assoc] using X.hPHELoad) c_he0 rfl
          ⟨hGUp.hZero, hGUp.hOne, hGUp.hW, hGUp.hMemFits, hGUp.hTouched, hGUp.hCapsFit⟩ hSF1Up hOPUp hOLUp hUnpUp
          (by have := S.hFitIn; unfold Fits at *; omega) (le_trans (wordsFor_mono w hGQLen) S.hSlotIn) (by dsimp [c_he0]; have := X.hPreSB_eq; omega)
      have hC1Hl : c_hl.data.regs (capReg 1) = cap1_u := (hFrHl _ (by linker_ne) (by linker_not_mem)).trans hC1Up
      obtain ⟨hPrH, hPrC, hPrQ⟩ := S.hPre o fuel₁' snap hInvSn gq hGQLen hGQPred; rw [S.hGameEnc gq] at hPrH hPrC hPrQ
      have hTStepLe := stepFuel_le_tStep w R.tPre R.tPreK ws.game gq
      dsimp only [coin2StepG]; rw [hsM0, hsLoad]; intro hB0 _; rw [S.hGameEnc gq] at hB0 ⊢
      refine (coinPhase_exec CE S.hLawPrim j hr₀ R.handlePreP Q_pre G_geom X.hMode (by rw [X.hRetLen]; omega) X.hRet1 X.H_hub
        (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 1 < 2 ^ 64) hPow64) S.hSitesPre (le_trans hTStepLe S.hTPreBank)
        (lt_of_le_of_lt (Nat.mul_le_mul_left w hTStepLe) S.hwTPre) X.hPUPre X.hPCall1 (coin2RelNoQ_at15 w r_A X.T_linked)
        (fun c => (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_up.data.regs rg) ∧
          (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_up.data.mem addr) ∧
          c.data.regs (sFuel1 j) = fuel₁' ∧ c.data.regs (sFuel2 j) = qFuel₂ ∧ c.data.regs (sMode j) = 0)
        (coinPhase_localPres_5 j)
        (bRem + (11 * nAns_in + 25 + (fuel₁' * X.preStepBudget + (10 + X.cRes) + qFuel₂ * X.postStepBudget + (25 + X.cCD + X.cFin))))
        (fun (outBits, snap') => match outBits with
          | true :: _ => simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.resumeP R.tRes snap' [])) >>=
              fun (respBits, snap₁) => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
                K_after ⟨ws.game.decR gq respBits, hSh⟩ (true, fuel₁', qFuel₂, snap₁) else pure false
          | false :: respBits => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq respBits) then
              K_after ⟨ws.game.decR gq respBits, hSh⟩ (false, fuel₁', qFuel₂, snap') else pure false
          | [] => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq []) then
              K_after ⟨ws.game.decR gq [], hSh⟩ (false, fuel₁', qFuel₂, snap') else pure false)
        (fun outBits snap' cap0_p c_pex hFits' hPostPre hGPex ⟨hRPex, hMPex, hF1Pex, hF2Pex, hMdPex⟩ hC0Pex hC1Pex0 hQLePex0 hpcPex
            ⟨hALPex, _⟩ hAPLoPex hAPHiPex hUnpPex hRegsPex hMemPex hTimePex => ?_)
        hFitsSn hPrH hPrC hPrQ hGHl
        ⟨hRegSavedHl, hMemSavedHl, hFuelHl, (hFrHl _ (by linker_ne) (by linker_not_mem)).trans hSF2Up,
         (hFrHl _ (by linker_ne) (by linker_not_mem)).trans hMd0Up⟩
        ((hFrHl _ (by linker_ne) (by linker_not_mem)).trans hC0Up) (by omega)
        (fun idx => (hFrHl _ (by linker_ne) (by linker_not_mem)).trans (hRgUp idx))
        (fun u hu => (hMemBankHl u hu).trans (writeWords_zero_congr (hBmUp u hu)))
        (by have hCP := X.hCP_pre gq; have := X.hPreSB_eq; dsimp [c_he0] at htHl; omega)) hB0 (isQueryBoundP_false_cls1 _)
      have hC1Pex : c_pex.data.regs (capReg 1) = cap1_u := hC1Pex0.trans hC1Hl
      have hQLePex : c_up.queries ≤ c_pex.queries := by dsimp [c_he0] at hqHl; omega
      rcases outBits with _ | ⟨hd, tailB⟩
      · obtain ⟨hNilLen, hPairNil, hInv'⟩ := hPostPre
        have hPairNil' : BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ [] := by rw [List.append_nil]; exact hPairNil
        have hSh := shortAnsAt_of_pair_encode_append hNilLen hPairNil'
        let c_r0 := RAMCfg.mk X.qRetPC c_pex.data (c_pex.time + 1) c_pex.queries c_pex.touched
        have hsNil := preExitCode_exec_nil (spec := S₀) (maxTime := X.T_linked) j X.hPPEx c_pex hpcPex hGPex hALPex (by clear * - hTimePex; omega)
        simp only [hSh, ↓reduceDIte]; rw [hsNil]; intro hB0' _
        exact hResume ⟨ws.game.decR gq [], hSh⟩ [] (false, fuel₁', qFuel₂, snap') cap0_p cap1_u (c_pex.queries - c_up.queries) c_r0
          hPairNil' hNilLen ⟨hGPex.hZero, hGPex.hOne, hGPex.hW, hGPex.hMemFits, hGPex.hTouched, hGPex.hCapsFit⟩
          ⟨hFits', ⟨by clear * - hf1Le; dsimp only; omega, rfl, hInv', hMdPex⟩, hF1Pex, hF2Pex, hRegsPex, hMemPex⟩
          hC0Pex hC1Pex rfl hALPex (by simp [c_r0, unpackWords]) hAPLoPex
          (Or.inl (by change c_pex.data.regs regAPtr + wordsFor w ([] : List Bool).length ≤ 12 * bankSz w; rw [List.length_nil, wordsFor_zero]; have := stageBank_end (w := w) j; clear * - hAPHiPex this; omega))
          hRPex hMPex (by dsimp only [c_r0, coin2ParentReserve]; simp only [↓reduceIte]; clear * - hTimePex; omega)
          (by dsimp only [c_r0]; clear * - hQLePex; omega) hB0' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u))
      · cases hd
        · obtain ⟨hRespLen, hPairF, hInv'⟩ := hPostPre
          have hRespN := le_trans hRespLen (S.hAnsInLe gq hGQLen)
          have hSh := shortAnsAt_of_pair_encode_append hRespLen hPairF
          obtain ⟨cRetF, hsFalse, hGRet, hpcRet, hAPRet, hALRet, hUnpRet, hMemRet, hqRet, htRet, hFrRet⟩ :=
            preExitCode_exec_false (spec := S₀) (maxTime := X.T_linked) j tailB G_geom X.hPPEx c_pex hpcPex hGPex hALPex
              (by have := S.hFitAnsIn1; unfold Fits at this ⊢; clear * - this hRespN; omega)
              (le_trans (wordsFor_mono w hRespN) S.hSlotAnsIn) hAPHiPex hUnpPex
              (by have := wordsFor_le_self w tailB.length; clear * - hTimePex hRespN this; omega)
          have hRawGe14 : 14 * bankSz w ≤ sRawQSlot w slotWords j := by unfold sRawQSlot slotBase; omega
          simp only [hSh, ↓reduceDIte]; rw [hsFalse]; intro hB0' _
          exact hResume ⟨ws.game.decR gq tailB, hSh⟩ tailB (false, fuel₁', qFuel₂, snap') cap0_p cap1_u (cRetF.queries - c_up.queries) cRetF
            hPairF hRespLen hGRet
            ⟨hFits', ⟨by clear * - hf1Le; dsimp only; omega, rfl, hInv', (hFrRet _ (by linker_not_mem)).trans hMdPex⟩,
             (hFrRet _ (by linker_not_mem)).trans hF1Pex, (hFrRet _ (by linker_not_mem)).trans hF2Pex,
             fun idx => (hFrRet _ (by linker_not_mem)).trans (hRegsPex idx),
             fun u hu => (hMemRet _ (Or.inl (by have := stageBank_add_lt_12 (w := w) j hu; clear * - this hRawGe14; omega))).trans (hMemPex u hu)⟩
            ((hFrRet _ (by linker_not_mem)).trans hC0Pex) ((hFrRet _ (by linker_not_mem)).trans hC1Pex) hpcRet hALRet (by rwa [hAPRet])
            (by rw [hAPRet]; have : (4 + j.val) * bankSz w ≤ 14 * bankSz w := Nat.mul_le_mul_right _ (by omega); clear * - this hRawGe14; omega)
            (Or.inr ⟨by rw [hAPRet]; rfl, by
              rw [hAPRet]; have hWS := le_trans (wordsFor_mono w hRespN) S.hSlotAnsIn
              have h32 : (4 + 3 * j.val + 1) * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right _ (by omega)
              unfold sRawQSlot slotBase; rw [Nat.add_mul, Nat.one_mul] at h32; clear * - hWS h32 hSF; omega⟩)
            (fun rg hB => (hFrRet rg (by linker_savedB_not_mem (by omega), hB)).trans (hRPex rg hB))
            (fun addr hM => (hMemRet addr (Or.inl (by
              have hLt := isSavedMemBelow_not_highSlot (by clear * - hj8; omega) hM; unfold sRawQSlot slotBase at hLt ⊢
              have : (3 + 3 * j.val) * slotWords ≤ (4 + 3 * j.val) * slotWords := Nat.mul_le_mul_right _ (by omega)
              clear * - hLt this; omega))).trans (hMPex addr hM))
            (by dsimp only [coin2ParentReserve]; simp only [↓reduceIte]; have := wordsFor_le_self w tailB.length; clear * - htRet hTimePex hRespN this; omega)
            (by clear * - hqRet hQLePex; omega) hB0' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u))
        · exact closeCoin2_stepStage1_resume_at15 CE j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S X
            o gq fuel₁' cap0_p cap1_u bRem c_up c_pex K_after tailB snap' hFits' hPostPre hGPex hRPex hMPex hF1Pex hF2Pex hC0Pex hC1Pex hQLePex
            hpcPex hALPex hAPHiPex hUnpPex hRegsPex hMemPex hTimePex hResume

private theorem closeCoin2_stepStage2_at15
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (X : Coin2ExecCtx (r_A := r_A) (w := w) (slotWords := slotWords) CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin n_in nAns_in)
    (o : Ctx) (gq : G_in.Domain) (f₁ f₂ : ℕ) (snap : RAMSnapshot R.r) (cap0_u cap1_u bRem : ℕ) (c_up : RAMCfg (linkRegs rChain r_A))
    (K_after : { a : G_in.Range gq // ShortAnsAt G_in ansG_in gq a } →
      Bool × ℕ × ℕ × RAMSnapshot R.r → OracleComp (unifSpec + specAnsAt S₀ bS₀) Bool)
    (hGQPred : qPredIn gq) (hGQLen : (BitCodec.encode gq).length ≤ n_in) (hGUp : GlobalStateInv w c_up)
    (hPInv : coin2ParentInv w j hr₀ qFuel₁ qFuel₂ InvPre InvPost o (true, f₁, f₂, snap) c_up)
    (hC0Up : c_up.data.regs (capReg 0) = cap0_u) (hC1Up : c_up.data.regs (capReg 1) = cap1_u)
    (hpcUp : c_up.pc = X.handleEntryPC) (hOPUp : c_up.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOLUp : c_up.data.regs regOutLen = (BitCodec.encode gq).length)
    (hUnpUp : unpackWords w c_up.data.mem (upGQSlot w slotWords j.val) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hTimeUp : c_up.time + bRem + coin2ParentReserve qFuel₂ X.preStepBudget (10 + X.cRes) X.postStepBudget (25 + X.cCD + X.cFin) (true, f₁, f₂, snap) ≤ X.T_linked)
    (hResume : Coin2Resume CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin X ansG_in InvPre InvPost o gq bRem c_up K_after) :
    CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) (coin2RelNoQ_at15 w r_A X.T_linked) cap0_u cap1_u
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w X.p X.T_linked c_up))
      (coin2StepG CE ansG_in w R ws gq (true, f₁, f₂, snap) K_after) := by
  have hj8 := j.isLt; have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hCB6 : X.cBase + 6 - 1 = X.cBase + 5 := by omega
  rcases hPInv with ⟨hFitsSn, hMdI, hSF1Up, hSF2Up, hRgUp, hBmUp⟩
  dsimp only [coin2ParentReserve] at hMdI hSF1Up hSF2Up hRgUp hBmUp hTimeUp; simp only [Bool.true_eq_false, ↓reduceIte] at hMdI hTimeUp
  rcases hMdI with ⟨hf2Le, hInvSn, hMd1Up⟩
  let c_pc0 := RAMCfg.mk X.postCheckPC c_up.data (c_up.time + 1) c_up.queries c_up.touched
  have hsM1 : ramExec (spec := S₀) w X.p X.T_linked c_up = ramExec (spec := S₀) w X.p X.T_linked c_pc0 := by
    simpa [c_pc0, hpcUp] using exec_branch_eq_true (spec := S₀) c_up (by rw [hpcUp]; exact X.hPHEHdr 0 (by simp))
      (by rw [hMd1Up, hGUp.hOne]) (by omega)
  cases f₂ with
  | zero =>
      let c_pz2 := RAMCfg.mk (X.childHaltPC + 7) c_up.data (c_up.time + 2) c_up.queries c_up.touched
      let c_pz3 := RAMCfg.mk (X.childHaltPC + 7 + 1) (c_pz2.data.set (sBit j) 0) (c_pz2.time + 1) c_pz2.queries c_pz2.touched
      let c_lf := RAMCfg.mk X.loadFinPC c_pz3.data (c_pz3.time + 1) c_pz3.queries c_pz3.touched
      have hsZ2 : ramExec (spec := S₀) w X.p X.T_linked c_pc0 = ramExec (spec := S₀) w X.p X.T_linked c_pz2 :=
        exec_branch_eq_true c_pc0 (X.hPPoHdr 0 (by simp)) (by change c_up.data.regs (sFuel2 j) = c_up.data.regs regZero; rw [hSF2Up, hGUp.hZero]) (by dsimp [c_pc0]; omega)
      have hsB2 : ramExec (spec := S₀) w X.p X.T_linked c_pz2 = ramExec (spec := S₀) w X.p X.T_linked c_pz3 :=
        exec_const c_pz2 (by dsimp only [c_pz2]; exact X.hPCHTail 2 (by simp)) (Nat.two_pow_pos w) (by dsimp [c_pz2]; omega)
      have hsJ2 : ramExec (spec := S₀) w X.p X.T_linked c_pz3 = ramExec (spec := S₀) w X.p X.T_linked c_lf :=
        exec_jump c_pz3 (by dsimp only [c_pz3]; exact X.hPCHTail 3 (by simp)) (by dsimp [c_pz3, c_pz2]; omega)
      obtain ⟨hFH, hFC, hFQ⟩ := S.hFin o snap (S.hPostFin o 0 snap hInvSn) false
      dsimp only [coin2StepG]; rw [hsM1, hsZ2, hsB2, hsJ2]; intro hB0 _
      exact coinFinAndHalt_exec_at15 CE S.hLawPrim j hr₀ R.finishP Q_fin ws.cOut.decodeOut S.hOutDec G_geom X.hMode
        (by rw [X.hRetLen]; omega) X.hRet5 X.H_hub (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 5 < 2 ^ 64) hPow64)
        S.hSitesFin S.hTFinBank S.hwTFin X.hPLBFin X.hPUFin X.hPCall5 X.hPHalt false c_lf hFitsSn hFH hFC hFQ
        (globalStateInv_of_single_fR hGUp rfl rfl (Finset.Subset.refl _)) rfl
        ((set_regs_ne c_up.data (by linker_ne)).trans hC0Up) (set_regs_self c_up.data (sBit j) 0)
        (fun idx => (set_regs_ne c_up.data (by linker_ne)).trans (hRgUp idx)) hBmUp
        (by rw [X.hRetLen, hCB6, X.hcFin_eq]; dsimp [c_lf, c_pz3, c_pz2]; omega) hB0 (isQueryBoundP_false_cls1 _)
  | succ fuel₂' =>
      rw [Nat.succ_mul] at hTimeUp
      obtain ⟨c_pl, hsLoad2, hGPl, hpcPl, hMemBankPl, hMemSavedPl, hqPl, htPl, hFuelPl, hRegSavedPl, hFrPl⟩ :=
        coin_decFuel_loadGQ (spec := S₀) (maxTime := X.T_linked) j ⟨16 + 12 * j.val + 1, by unfold rChain; omega⟩ (by dsimp; omega) (by dsimp; omega)
          fuel₂' (by have := S.hQFuel2Fit; unfold Fits at *; omega) (BitCodec.encode gq) G_geom X.hPPoHdr X.hPPoLoad c_pc0 rfl
          ⟨hGUp.hZero, hGUp.hOne, hGUp.hW, hGUp.hMemFits, hGUp.hTouched, hGUp.hCapsFit⟩ hSF2Up hOPUp hOLUp hUnpUp
          (by have := S.hFitIn; unfold Fits at *; omega) (le_trans (wordsFor_mono w hGQLen) S.hSlotIn) (by dsimp [c_pc0]; have := X.hPostSB_eq; omega)
      have hC1Pl : c_pl.data.regs (capReg 1) = cap1_u := (hFrPl _ (by linker_ne) (by linker_not_mem)).trans hC1Up
      obtain ⟨hPoH, hPoC, hPoQ⟩ := S.hPost o fuel₂' snap hInvSn gq hGQLen hGQPred; rw [S.hGameEnc gq] at hPoH hPoC hPoQ
      have hTStep2Le := stepFuel_le_tStep w R.tPost R.tPostK ws.game gq
      dsimp only [coin2StepG]; rw [hsM1, hsLoad2]; intro hB0 _; rw [S.hGameEnc gq] at hB0 ⊢
      refine (coinPhase_exec CE S.hLawPrim j hr₀ R.handlePostP Q_post G_geom X.hMode (by rw [X.hRetLen]; omega) X.hRet3 X.H_hub
        (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 3 < 2 ^ 64) hPow64) S.hSitesPost (le_trans hTStep2Le S.hTPostBank)
        (lt_of_le_of_lt (Nat.mul_le_mul_left w hTStep2Le) S.hwTPost) X.hPUPost X.hPCall3 (coin2RelNoQ_at15 w r_A X.T_linked)
        (fun c => (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_up.data.regs rg) ∧
          (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_up.data.mem addr) ∧
          c.data.regs (sFuel1 j) = f₁ ∧ c.data.regs (sFuel2 j) = fuel₂' ∧ c.data.regs (sMode j) = 1)
        (coinPhase_localPres_5 j) (bRem + (fuel₂' * X.postStepBudget + (25 + X.cCD + X.cFin)))
        (fun (outBits, snap') => if hSh : ShortAnsAt G_in ansG_in gq (ws.game.decR gq outBits) then
            K_after ⟨ws.game.decR gq outBits, hSh⟩ (true, f₁, fuel₂', snap') else pure false)
        (fun outBits snap' cap0_r c_ex hFits' ⟨hOutLen, hPairEnc, hInv'⟩ hGEx ⟨hREx, hMEx, hF1Ex, hF2Ex, hMdEx⟩ hC0Ex hC1Ex0 hQLeEx0
            hpcEx ⟨hALEx, _⟩ hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx => by
          have hSh := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
          simp only [hSh, ↓reduceDIte]; intro hB0' _
          exact hResume ⟨ws.game.decR gq outBits, hSh⟩ outBits (true, f₁, fuel₂', snap') cap0_r cap1_u (c_ex.queries - c_up.queries) c_ex
            hPairEnc hOutLen hGEx ⟨hFits', by simp only [Bool.true_eq_false, ↓reduceIte]; exact ⟨by omega, hInv', hMdEx⟩,
              hF1Ex, hF2Ex, hRegsEx, hMemEx⟩ hC0Ex (hC1Ex0.trans hC1Pl) hpcEx hALEx hUnpEx hAPLoEx
            (Or.inl (le_trans hAPHiEx (stageBank_end j))) hREx hMEx
            (by dsimp only [coin2ParentReserve]; simp only [Bool.true_eq_false, ↓reduceIte]; clear * - hTimeEx; omega)
            (by dsimp only [c_pc0] at hqPl; clear * - hqPl hQLeEx0; omega)
            hB0' (isQueryBoundP_mono_nat (isQueryBoundP_false_cls1 _) (Nat.zero_le cap1_u)))
        hFitsSn hPoH hPoC hPoQ hGPl
        ⟨hRegSavedPl, hMemSavedPl, (hFrPl _ (by linker_ne) (by linker_not_mem)).trans hSF1Up, hFuelPl,
         (hFrPl _ (by linker_ne) (by linker_not_mem)).trans hMd1Up⟩
        ((hFrPl _ (by linker_ne) (by linker_not_mem)).trans hC0Up) hpcPl
        (fun idx => (hFrPl _ (by linker_ne) (by linker_not_mem)).trans (hRgUp idx))
        (fun u hu => (hMemBankPl u hu).trans (writeWords_zero_congr (hBmUp u hu)))
        (by have hCP := X.hCP_post gq; have := X.hPostSB_eq; dsimp [c_pc0] at htPl; omega)) hB0 (isQueryBoundP_false_cls1 _)

private theorem closeCoin2_halt_at15
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (X : Coin2ExecCtx (r_A := r_A) (w := w) (slotWords := slotWords) CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin n_in nAns_in)
    (o : Ctx) (b : Bool) (st : Bool × ℕ × ℕ × RAMSnapshot R.r) (cap0_d cap1_d : ℕ) (c_done : RAMCfg (linkRegs rChain r_A))
    (hGDone : GlobalStateInv w c_done) (hPInv : coin2ParentInv w j hr₀ qFuel₁ qFuel₂ InvPre InvPost o st c_done)
    (hC0D : c_done.data.regs (capReg 0) = cap0_d) (hpcD : c_done.pc = X.childHaltPC)
    (hIcoD : ∀ x ∈ Finset.Ico (c_done.data.regs regAPtr) (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < (4 + j.val) * bankSz w)
    (hDecD : decodeOrDefault false (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b)
    (hTimeD : c_done.time + coin2ParentReserve qFuel₂ X.preStepBudget (10 + X.cRes) X.postStepBudget (25 + X.cCD + X.cFin) st ≤ X.T_linked) :
    CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) (coin2RelNoQ_at15 w r_A X.T_linked) cap0_d cap1_d
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w X.p X.T_linked c_done)) (coin2KH CE w R ws b st) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have hCB6 : X.cBase + 6 - 1 = X.cBase + 5 := by omega
  rcases st with ⟨inStage2, f₁, f₂, snap⟩; rcases hPInv with ⟨hFitsSn, hMdI, _, _, hRgD, hBmD⟩
  dsimp only at hFitsSn hMdI hRgD hBmD hTimeD ⊢
  obtain ⟨c_ext, hsExt, hpcExt, hBitExt, hFrExt, hMemExt, _, hTcZ, hTcSub, htExt⟩ :=
    extractBoolBitCode_exec (spec := S₀) (maxTime := X.T_linked) (regBit := sBit j) hw1
      (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 11 (by decide) _)
      X.hPCHExt c_done hpcD hGDone.hZero hGDone.hOne (by cases inStage2 <;> dsimp [coin2ParentReserve] at hTimeD <;> omega)
  rw [hDecD] at hBitExt
  have hGExt : GlobalStateInv w c_ext := globalStateInv_of_extractBool j G_geom hGDone hFrExt hMemExt hTcZ hTcSub hIcoD
  have hC0Ext : c_ext.data.regs (capReg 0) = cap0_d := (hFrExt _ (by linker_ne)).trans hC0D
  have hRgExt : ∀ idx : Fin R.r, c_ext.data.regs (fR (embStage j hr₀ idx)) = snap.data.regs idx := fun idx => (hFrExt _ (by linker_ne)).trans (hRgD idx)
  have hBmExt : ∀ u < bankSz w, c_ext.data.mem (stageBank w j + u) = snap.data.mem u := fun u hu => by rw [hMemExt]; exact hBmD u hu
  cases inStage2
  · simp only [coin2ParentReserve, ↓reduceIte] at hMdI hTimeD; rcases hMdI with ⟨_, _, hInvSn, hMd0D⟩
    let c_ch6 := RAMCfg.mk (X.childHaltPC + 6) c_ext.data (c_ext.time + 1) c_ext.queries c_ext.touched
    let c_lcd := RAMCfg.mk (X.childHaltPC + 10) c_ch6.data (c_ch6.time + 1) c_ch6.queries c_ch6.touched
    have hsBrF : ramExec (spec := S₀) w X.p X.T_linked c_ext = ramExec (spec := S₀) w X.p X.T_linked c_ch6 := by
      simpa [c_ch6, hpcExt] using exec_branch_eq_false (spec := S₀) c_ext (by rw [hpcExt]; exact X.hPCHTail 0 (by simp))
        (by rw [hFrExt (sMode j) (by linker_ne), hMd0D, hGExt.hOne]; decide) (by omega)
    have hsJmpCD : ramExec (spec := S₀) w X.p X.T_linked c_ch6 = ramExec (spec := S₀) w X.p X.T_linked c_lcd :=
      exec_jump c_ch6 (X.hPCHTail 1 (by simp)) (by dsimp [c_ch6]; omega)
    obtain ⟨hCDH, hCDC, hCDQ⟩ := S.hCD o f₁ snap hInvSn b
    dsimp only [coin2KH]; rw [hsExt, hsBrF, hsJmpCD]; intro hB0 _
    exact coinCDAndFin_exec_at15 CE S.hLawPrim j hr₀ R.chDoneP R.finishP Q_cd Q_fin (InvFin o) ws.cOut.decodeOut S.hOutDec G_geom X.hMode
      (by rw [X.hRetLen]; omega) X.hRet4 (by rw [X.hRetLen]; omega) X.hRet5 X.H_hub
      (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 4 < 2 ^ 64) hPow64)
      (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 5 < 2 ^ 64) hPow64)
      S.hSitesCD S.hTCDBank S.hwTCD S.hSitesFin S.hTFinBank S.hwTFin X.hPLBCD X.hPUCD X.hPCall4 X.hPLBFin X.hPUFin X.hPCall5 X.hPHalt
      b c_lcd hFitsSn hCDH hCDC hCDQ (fun sn hIF => S.hFin o sn hIF b)
      ⟨hGExt.hZero, hGExt.hOne, hGExt.hW, hGExt.hMemFits, hGExt.hTouched, hGExt.hCapsFit⟩ rfl hC0Ext hBitExt hRgExt hBmExt
      (by rw [X.hRetLen, hCB6, X.hcCD_eq, X.hcFin_eq]; dsimp [c_lcd, c_ch6]; omega) hB0 (isQueryBoundP_false_cls1 _)
  · simp only [coin2ParentReserve, Bool.true_eq_false, ↓reduceIte] at hMdI hTimeD; rcases hMdI with ⟨_, hInvSn, hMd1D⟩
    let c_lf := RAMCfg.mk X.loadFinPC c_ext.data (c_ext.time + 1) c_ext.queries c_ext.touched
    have hsBrT : ramExec (spec := S₀) w X.p X.T_linked c_ext = ramExec (spec := S₀) w X.p X.T_linked c_lf := by
      simpa [c_lf, hpcExt] using exec_branch_eq_true (spec := S₀) c_ext (by rw [hpcExt]; exact X.hPCHTail 0 (by simp))
        (by rw [hFrExt (sMode j) (by linker_ne), hMd1D, hGExt.hOne]) (by omega)
    obtain ⟨hFH, hFC, hFQ⟩ := S.hFin o snap (S.hPostFin o f₂ snap hInvSn) b
    dsimp only [coin2KH]; rw [hsExt, hsBrT]; intro hB0 _
    exact coinFinAndHalt_exec_at15 CE S.hLawPrim j hr₀ R.finishP Q_fin ws.cOut.decodeOut S.hOutDec G_geom X.hMode
      (by rw [X.hRetLen]; omega) X.hRet5 X.H_hub (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 5 < 2 ^ 64) hPow64)
      S.hSitesFin S.hTFinBank S.hwTFin X.hPLBFin X.hPUFin X.hPCall5 X.hPHalt b c_lf hFitsSn hFH hFC hFQ
      ⟨hGExt.hZero, hGExt.hOne, hGExt.hW, hGExt.hMemFits, hGExt.hTouched, hGExt.hCapsFit⟩ rfl hC0Ext hBitExt hRgExt hBmExt
      (by rw [X.hRetLen, hCB6, X.hcFin_eq]; dsimp [c_lf]; omega) hB0 (isQueryBoundP_false_cls1 _)

private theorem closeCoin2_entryAndInit_at15
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (X : Coin2ExecCtx (r_A := r_A) (w := w) (slotWords := slotWords) CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin n_in nAns_in)
    (subComp : Unit → OracleComp (unifSpec + (S₀ + G_in)) Bool) (subTimeBudget afterInitBudget : ℕ)
    (o : Ctx) (rc : BitVec 256 × BitVec 256) (cap0' : ℕ) (c_ent : RAMCfg (linkRegs rChain r_A))
    (hGEnt : GlobalStateInv w c_ent) (hInitB : InitBelow w (initP0 o) (j.val + 1) c_ent)
    (hpcEnt : c_ent.pc = X.entryPC) (hC0Ent : c_ent.data.regs (capReg 0) = cap0') (hC1Ent : c_ent.data.regs (capReg 1) = 0)
    (hSlot28 : unpackWords w c_ent.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc)
    (hTimeEnt : c_ent.time + subTimeBudget + (3 + stageInStepBound w inMode + X.cInit + afterInitBudget + 20) ≤ X.T_linked)
    (hCont : ∀ (aBits : List Bool) (snap₀ : RAMSnapshot R.r) (cap0_0 : ℕ) (c_sub : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w snap₀.data → InvPre o qFuel₁ snap₀ → GlobalStateInv w c_sub → InitBelow w (initP0 o) j.val c_sub →
      c_sub.data.regs (sFuel1 j) = qFuel₁ → c_sub.data.regs (sFuel2 j) = qFuel₂ → c_sub.data.regs (sMode j) = 0 →
      c_sub.data.regs (capReg 0) = cap0_0 → c_sub.data.regs (capReg 1) = 0 → c_sub.pc = X.subEntryPC →
      (∀ idx : Fin R.r, c_sub.data.regs (fR (embStage j hr₀ idx)) = snap₀.data.regs idx) →
      (∀ u < bankSz w, c_sub.data.mem (stageBank w j + u) = snap₀.data.mem u) →
      c_sub.time + (subTimeBudget + afterInitBudget) ≤ X.T_linked →
      CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) (coin2RelNoQ_at15 w r_A X.T_linked) cap0_0 0
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w X.p X.T_linked c_sub))
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD
            ws.game ws.cCh ws.cAOut (subComp (ws.cAIn.decodeOut aBits)) qFuel₁ snap₀ >>=
            ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))) :
    CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) (coin2RelNoQ_at15 w r_A X.T_linked) cap0' 0
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w X.p X.T_linked c_ent))
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinEval2 CE.liftCoin R w RAMMacros.none ws subComp (toIn o rc) qFuel₁ qFuel₂)) := by
  have hj8 := j.isLt; have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  let bE3 : RAMProgram (linkRegs rChain r_A) := [ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0 ]
  have hsE := ramExec_straight (spec := S₀) (w := w) (maxTime := X.T_linked) (is := bE3) X.hPFuelC hpcEnt
    ⟨S.hQFuel1Fit, S.hQFuel2Fit, Nat.two_pow_pos w, trivial⟩ (by dsimp [bE3]; omega)
  let c_e3 : RAMCfg (linkRegs rChain r_A) := ⟨X.entryPC + 3, straightData bE3 c_ent.data, c_ent.time + 3, c_ent.queries, c_ent.touched⟩
  have hsE' : ramExec (spec := S₀) w X.p X.T_linked c_ent = ramExec (spec := S₀) w X.p X.T_linked c_e3 := by simpa [c_e3, bE3, straightTouched] using hsE
  have hFrE3 : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([sFuel1 j, sFuel2 j, sMode j] : List _) → c_e3.data.regs rg = c_ent.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem bE3 c_ent.data rg hrg
  have hMemE3 : c_e3.data.mem = c_ent.data.mem := straightData_mem_of_no_store bE3 c_ent.data rfl
  have hInitBJ : InitBelow w (initP0 o) j.val c_ent :=
    ⟨hInitB.1, fun a h4 ha => hInitB.2.1 a h4 (lt_of_lt_of_le ha (Nat.mul_le_mul_right _ (by omega))),
     fun i hi1 hi2 => hInitB.2.2 i hi1 (by omega)⟩
  obtain ⟨c_si, hsSi, hGSi, hpcSi, _, _, _, hMemBankSi0, hMemOutSi, _, htSi, hFrSi⟩ :=
    stageInCode_exec (spec := S₀) (maxTime := X.T_linked) (depth := j.val) j inMode G_geom S.hInFits X.hPStgIn c_e3 rfl
      (globalStateInv_of_mem_eq hGEnt hFrE3 (by linker_not_mem) (by linker_not_mem) (by linker_not_mem) (fun _ => by linker_not_mem) hMemE3 (Finset.Subset.refl _))
      (by dsimp [c_e3]; omega)
  rw [hMemE3, S.hInSpec o rc c_ent hInitBJ hSlot28] at hMemBankSi0
  have hSnap0Mem : ∀ u < bankSz w, c_ent.data.mem (stageBank w j + u) = 0 := fun u hu =>
    hInitB.2.1 _ (by unfold stageBank; have : 4 * bankSz w ≤ (4 + j.val) * bankSz w := Nat.mul_le_mul_right _ (by omega); omega)
      (by unfold stageBank; have : (4 + j.val + 1) * bankSz w ≤ (4 + (j.val + 1)) * bankSz w := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega)
  have hC1Si : c_si.data.regs (capReg 1) = 0 := (hFrSi _ (by linker_not_mem)).trans ((hFrE3 _ (by linker_not_mem)).trans hC1Ent)
  obtain ⟨hIH, hIC, hIQ⟩ := S.hInit o rc
  rw [hsE', hsSi]; unfold ambCoinEval2; rw [simulateQ_bind]
  refine coinPhase_exec CE S.hLawPrim j hr₀ R.initP Q_init G_geom X.hMode (by rw [X.hRetLen]; omega) X.hRet0 X.H_hub
    (lt_of_lt_of_le (by have := X.hCallersFit; omega : X.cBase + 0 < 2 ^ 64) hPow64) S.hSitesInit S.hTInitBank S.hwTInit
    X.hPUInit X.hPCall0 (coin2RelNoQ_at15 w r_A X.T_linked)
    (fun c => (∀ rg, IsSavedBelow j.val rg → c.data.regs rg = c_ent.data.regs rg) ∧
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c.data.mem addr = c_ent.data.mem addr) ∧
      c.data.regs (sFuel1 j) = qFuel₁ ∧ c.data.regs (sFuel2 j) = qFuel₂ ∧ c.data.regs (sMode j) = 0)
    (coinPhase_localPres_5 j) (subTimeBudget + afterInitBudget)
    (fun x => simulateQ (restrictAnsAt (spec := S₀) bS₀)
      (ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD
        ws.game ws.cCh ws.cAOut (subComp (ws.cAIn.decodeOut x.1)) qFuel₁ x.2 >>=
        ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
    (fun aBits snap₀ cap0_0 c_sub hFits₀ hInv₀ hGSub ⟨hRSub, hMSub, hQF1Sub, hQF2Sub, hMdSub⟩ hC0Sub hC1Sub0 _ hpcSub _ _ _ _ hRegsSub hMemSub hTimeSub =>
      hCont aBits snap₀ cap0_0 c_sub hFits₀ hInv₀ hGSub (initBelow_of_saved j (S.hInitP0Pres o) hInitB hRSub hMSub)
        hQF1Sub hQF2Sub hMdSub hC0Sub (hC1Sub0.trans hC1Si) hpcSub hRegsSub hMemSub hTimeSub)
    (ramDataFits_empty w R.r) hIH hIC hIQ hGSi
    ⟨fun rg hB => (hFrSi rg (by linker_savedB_not_mem (by omega), hB)).trans (hFrE3 rg (by linker_savedB_not_mem (by omega), hB)),
     fun addr hM => (hMemOutSi addr (isSavedMemBelow_not_stageBank j le_rfl hM) (Or.inl (by
       have hLt := isSavedMemBelow_not_highSlot (by omega) hM; unfold stageScratchSlot slotBase at hLt ⊢
       have : (3 + 3 * j.val) * slotWords ≤ (4 + 3 * j.val) * slotWords := Nat.mul_le_mul_right _ (by omega); omega))).trans (congrFun hMemE3 addr),
     (hFrSi _ (by linker_not_mem)).trans (by dsimp only [c_e3, bE3, straightData]; linker_upd),
     (hFrSi _ (by linker_not_mem)).trans (by dsimp only [c_e3, bE3, straightData]; linker_upd),
     (hFrSi _ (by linker_not_mem)).trans (by dsimp only [c_e3, bE3, straightData]; linker_upd)⟩
    ((hFrSi _ (by linker_not_mem)).trans ((hFrE3 _ (by linker_not_mem)).trans hC0Ent))
    (by rw [hpcSi, stageInCode_length, X.hInitUnitPC])
    (fun idx => (hFrSi _ (by linker_not_mem)).trans ((hFrE3 _ (by linker_not_mem)).trans
      (hInitB.2.2 (embStage j hr₀ idx) (by dsimp [embStage]; omega) (by have := idx.isLt; dsimp [embStage]; omega))))
    (fun u hu => (hMemBankSi0 u hu).trans (writeWords_zero_congr ((congrFun hMemE3 _).trans (hSnap0Mem u hu))))
    (by rw [X.hRetLen, show X.cBase + 6 - 1 = X.cBase + 5 by omega, X.hcInit_eq]; dsimp [c_e3] at htSi; omega)

end Coin2StepHelpers

theorem closeCoin2_prog_at15 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) →
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o, (sub o).aInLen = 0)
    (hSubTime : ∀ o, (sub o).timeBudget ≤ prol.subTime o)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hProgLenSmall : 650 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 5) R.tInit Q_init
    let cPre := coinPhaseCost w (cBase + 5) R.tPre Q_pre
    let cRes := coinPhaseCost w (cBase + 5) R.tRes Q_res
    let cPost := coinPhaseCost w (cBase + 5) R.tPost Q_post
    let cCD := coinPhaseCost w (cBase + 5) R.tCD Q_cd
    let cFin := coinPhaseCost w (cBase + 5) R.tFin Q_fin
    let preStepBudget := 21 * n_in + cPre + 11 * nAns_in + 45
    let postStepBudget := 21 * n_in + cPost + 20
    let T_linked := 8 + prol.totalBudget +
      (3 + stageInStepBound w inMode + cInit +
        qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget +
        25 + cCD + cFin + 20)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * cBase) + 60000
    let p := closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
    let g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool :=
      fun rc => evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc
    (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
    ramProgramBits p + (BitCodec.encode false).length ≤ D_linked ∧
    (∀ rc : BitVec 256 × BitVec 256,
      RAMPhaseHaltsStepAt S₀ w p T_linked q_prim (15 * bankSz w) bS₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := S₀) bS₀ (g rc)
        (prol.comp rc >>= fun o =>
          ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc)
            qFuel₁ qFuel₂)) := by
  intro cBase cInit cPre cRes cPost cCD cFin preStepBudget postStepBudget T_linked D_linked p₀ g₀
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  let hubTailLen := 448 + 2 * (cBase + 6); let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen; let initUnitPC := entryPC + 3 + stageInCodeLen w inMode
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  let subBasePC := initUnitPC + uInit; let handleEntryPC := subBasePC + skel.codeLen; let preUnitPC := handleEntryPC + 31
  obtain ⟨uPre, huPre⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePreP := ⟨_, rfl⟩
  let preExitPC := preUnitPC + uPre; let resEntryPC := preExitPC + 34; let resUnitPC := resEntryPC + 3
  obtain ⟨uRes, huRes⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.resumeP := ⟨_, rfl⟩
  let postCheckPC := resUnitPC + uRes; let postUnitPC := postCheckPC + 30
  obtain ⟨uPost, huPost⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePostP := ⟨_, rfl⟩
  let childHaltPC := postUnitPC + uPost; let postZeroPC := childHaltPC + 7; let preZeroPC := childHaltPC + 9
  let loadCDPC := childHaltPC + 10; let cdUnitPC := loadCDPC + 4
  obtain ⟨uCD, huCD⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.chDoneP := ⟨_, rfl⟩
  let loadFinPC := cdUnitPC + uCD; let finUnitPC := loadFinPC + 4
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  let initCallPC := finUnitPC + uFin; let preCallPC := initCallPC + 2; let resCallPC := preCallPC + 2
  let postCallPC := resCallPC + 2; let cdCallPC := postCallPC + 2; let finCallPC := cdCallPC + 2
  let topHDonePC := finCallPC + 2; let abortPC := topHDonePC + 8
  obtain ⟨retTargets, hretTargets⟩ : ∃ rt, rt = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP, relocCallDispPC preUnitPC R.handlePreP, relocCallDispPC resUnitPC R.resumeP,
      relocCallDispPC postUnitPC R.handlePostP, relocCallDispPC cdUnitPC R.chDoneP, relocCallDispPC finUnitPC R.finishP ] := ⟨_, rfl⟩
  obtain ⟨p, hpDef⟩ : ∃ p, p = closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim
      cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC resEntryPC resUnitPC postCheckPC postUnitPC
      childHaltPC postZeroPC preZeroPC loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
      cdCallPC finCallPC topHDonePC abortPC retTargets := ⟨_, rfl⟩
  have hSyn0 := closeCoin2ProgBody_queryBound CE j G_geom prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim T_linked
    cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC resEntryPC resUnitPC postCheckPC postUnitPC
    childHaltPC postZeroPC preZeroPC loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
    cdCallPC finCallPC topHDonePC abortPC retTargets
    rfl rfl rfl (by dsimp [subBasePC]; rw [huInit]) rfl rfl (by dsimp [preExitPC]; rw [huPre]) rfl rfl
    (by dsimp [postCheckPC]; rw [huRes]) rfl (by dsimp [childHaltPC]; rw [huPost]) rfl rfl rfl rfl
    (by dsimp [loadFinPC]; rw [huCD]) rfl (by dsimp [initCallPC]; rw [huFin]) rfl rfl rfl rfl rfl rfl rfl hretTargets
  have hDesc0 := closeCoin2ProgBody_instrBits CE j G_geom prol skel R hr₀ ws toIn inMode
    qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S q_prim hCallersFit hProgLenSmall
    cBase prolPC entryPC initUnitPC subBasePC handleEntryPC preUnitPC preExitPC resEntryPC resUnitPC postCheckPC postUnitPC
    childHaltPC postZeroPC preZeroPC loadCDPC cdUnitPC loadFinPC finUnitPC initCallPC preCallPC resCallPC postCallPC
    cdCallPC finCallPC topHDonePC abortPC retTargets
    rfl rfl rfl rfl (by dsimp [subBasePC]; rw [huInit]) rfl rfl (by dsimp [preExitPC]; rw [huPre]) rfl rfl
    (by dsimp [postCheckPC]; rw [huRes]) rfl (by dsimp [childHaltPC]; rw [huPost]) rfl rfl rfl rfl
    (by dsimp [loadFinPC]; rw [huCD]) rfl (by dsimp [initCallPC]; rw [huFin]) rfl rfl rfl rfl rfl rfl rfl hretTargets
  let g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool := fun rc => evalOracleRAM (spec := S₀) w RAMMacros.none p false T_linked rc
  have hSynOne : ∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim := fun rc => by dsimp only [g]; rw [hpDef]; exact hSyn0 rc
  have hDescLe : ramProgramBits p + (BitCodec.encode false).length ≤ D_linked := by rw [hpDef]; exact hDesc0
  have hDispLen : queryDispatchLen .one = 6 := rfl
  have hRetLen : retTargets.length = cBase + 6 := by rw [hretTargets]; simp [skel.hRetLen, prol.hRetLen, cBase]; omega
  have hProgR := progAt_of_eq_zero (hpDef.trans (coin2_reassoc_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  obtain ⟨hPBoot, hR1⟩ := progAt_split_off 6 hProgR (by simp only [constBootHeader_length])
  obtain ⟨hPPre, hR2⟩ := progAt_split_off 8 hR1 (by simp only [bootPreBody_length])
  obtain ⟨hPDisp, hR3⟩ := progAt_split_off 14 hR2 (by simp only [queryDispatchCode_length, hDispLen])
  obtain ⟨hPTail, hR4⟩ := progAt_split_off prolPC hR3 (by simp only [primHubTailCode_length, hRetLen]; rfl)
  obtain ⟨hPProl, hR5⟩ := progAt_split_off entryPC hR4 (by simp only [prol.hCodeLen]; rfl)
  obtain ⟨hPFuelC, hR6⟩ := progAt_split_off (entryPC + 3) hR5 rfl
  obtain ⟨hPStgIn, hR7⟩ := progAt_split_off initUnitPC hR6 (by simp only [stageInCode_length]; rfl)
  obtain ⟨hPUInit, hR8⟩ := progAt_split_off subBasePC hR7 (by simp only [relocCallUnit_stage_length, ← huInit]; rfl)
  obtain ⟨hPSkel, hR9⟩ := progAt_split_off handleEntryPC hR8 (by simp only [skel.hCodeLen]; rfl)
  obtain ⟨hPHEHdr, hR10⟩ := progAt_split_off (handleEntryPC + 3) hR9 rfl
  obtain ⟨hPHELoad, hR11⟩ := progAt_split_off preUnitPC hR10 (by simp only [loadGQAtStageBankCode_length]; rfl)
  obtain ⟨hPUPre, hR12⟩ := progAt_split_off preExitPC hR11 (by simp only [relocCallUnit_stage_length, ← huPre]; rfl)
  obtain ⟨hPPEx, hR13⟩ := progAt_split_off resEntryPC hR12 (by simp only [preExitCode_length]; rfl)
  obtain ⟨hPRsHdr, hR14⟩ := progAt_split_off (resEntryPC + 1) hR13 rfl
  obtain ⟨hPLoadE, hR15⟩ := progAt_split_off resUnitPC hR14 (by simp only [loadEmptyAtStageBankCode_length]; rfl)
  obtain ⟨hPURes, hR16⟩ := progAt_split_off postCheckPC hR15 (by simp only [relocCallUnit_stage_length, ← huRes]; rfl)
  obtain ⟨hPPoHdr, hR17⟩ := progAt_split_off (postCheckPC + 2) hR16 rfl
  obtain ⟨hPPoLoad, hR18⟩ := progAt_split_off postUnitPC hR17 (by simp only [loadGQAtStageBankCode_length]; rfl)
  obtain ⟨hPUPost, hR19⟩ := progAt_split_off childHaltPC hR18 (by simp only [relocCallUnit_stage_length, ← huPost]; rfl)
  obtain ⟨hPCHExt, hR20⟩ := progAt_split_off (childHaltPC + 5) hR19 (by simp only [extractBoolBitCode_length])
  obtain ⟨hPCHTail, hR21⟩ := progAt_split_off loadCDPC hR20 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hPLBCD, hR22⟩ := progAt_split_off cdUnitPC hR21 (by simp only [loadBoolForStageCode_length]; rfl)
  obtain ⟨hPUCD, hR23⟩ := progAt_split_off loadFinPC hR22 (by simp only [relocCallUnit_stage_length, ← huCD]; rfl)
  obtain ⟨hPLBFin, hR24⟩ := progAt_split_off finUnitPC hR23 (by simp only [loadBoolForStageCode_length]; rfl)
  obtain ⟨hPUFin, hR25⟩ := progAt_split_off initCallPC hR24 (by simp only [relocCallUnit_stage_length, ← huFin]; rfl)
  obtain ⟨hPCall0, hR26⟩ := progAt_split_off preCallPC hR25 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall1, hR27⟩ := progAt_split_off resCallPC hR26 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall2, hR28⟩ := progAt_split_off postCallPC hR27 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall3, hR29⟩ := progAt_split_off cdCallPC hR28 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall4, hR30⟩ := progAt_split_off finCallPC hR29 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPCall5, hR31⟩ := progAt_split_off topHDonePC hR30 (by simp only [coinQCallCode_length]; rfl)
  obtain ⟨hPHalt, _⟩ := progAt_split_off abortPC hR31 (by simp only [canonBoolHaltCode_length]; rfl)
  have hMode : ModeSpec .one S₀ w clsPredOne := modeSpec_one S₀ hw1
  have H_hub := mkTopHubCtx (T_linked := T_linked) G_geom (by decide) hPDisp hPTail
    (by rw [hRetLen]; dsimp only [cBase]; exact lt_of_lt_of_le hCallersFit hPow64)
  have hL12Len : (skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC).length = cBase := by simp [skel.hRetLen, prol.hRetLen, cBase]
  have hRet0 : retTargets[cBase + 0]'(by rw [hRetLen]; omega) = relocCallDispPC initUnitPC R.initP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet1 : retTargets[cBase + 1]'(by rw [hRetLen]; omega) = relocCallDispPC preUnitPC R.handlePreP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet2 : retTargets[cBase + 2]'(by rw [hRetLen]; omega) = relocCallDispPC resUnitPC R.resumeP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet3 : retTargets[cBase + 3]'(by rw [hRetLen]; omega) = relocCallDispPC postUnitPC R.handlePostP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet4 : retTargets[cBase + 4]'(by rw [hRetLen]; omega) = relocCallDispPC cdUnitPC R.chDoneP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  have hRet5 : retTargets[cBase + 5]'(by rw [hRetLen]; omega) = relocCallDispPC finUnitPC R.finishP := by simp only [hretTargets]; exact getElem_append_tail hL12Len (by simp)
  let f : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool :=
    fun rc => prol.comp rc >>= fun o => ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂
  have hCB6 : cBase + 6 - 1 = cBase + 5 := by omega
  have hTL_eq : T_linked = 8 + prol.totalBudget + (3 + stageInStepBound w inMode + cInit + qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget + 25 + cCD + cFin + 20) := rfl
  have hPreSB_eq : preStepBudget = 21 * n_in + cPre + 11 * nAns_in + 45 := rfl
  have hPostSB_eq : postStepBudget = 21 * n_in + cPost + 20 := rfl
  have hcInit_eq : coinPhaseCost w (cBase + 5) R.tInit Q_init = cInit := rfl
  have hcRes_eq : coinPhaseCost w (cBase + 5) R.tRes Q_res = cRes := rfl
  have hcCD_eq : coinPhaseCost w (cBase + 5) R.tCD Q_cd = cCD := rfl
  have hcFin_eq : coinPhaseCost w (cBase + 5) R.tFin Q_fin = cFin := rfl
  have hCP_pre : ∀ gq, coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tPre R.tPreK ws.game gq) Q_pre ≤ cPre := fun gq => by
    have := stepFuel_le_tStep w R.tPre R.tPreK ws.game gq; rw [hRetLen, hCB6]; dsimp [cPre, coinPhaseCost]; omega
  have hCP_post : ∀ gq, coinPhaseCost w (retTargets.length - 1) (stepFuel w R.tPost R.tPostK ws.game gq) Q_post ≤ cPost := fun gq => by
    have := stepFuel_le_tStep w R.tPost R.tPostK ws.game gq; rw [hRetLen, hCB6]; dsimp [cPost, coinPhaseCost]; omega
  have hMain : ∀ rc : BitVec 256 × BitVec 256,
      RAMPhaseHaltsStepAt S₀ w p T_linked q_prim (15 * bankSz w) bS₀ (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := S₀) bS₀ (g rc) (f rc) := by
    clear_value cInit cPre cRes cPost cCD cFin preStepBudget postStepBudget T_linked; clear D_linked hDescLe hDesc0
    intro rc
    have hEncRC : (BitCodec.encode rc).length = 512 := by rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
    have hB60 : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega)
    let postRes := 3 + stageInStepBound w inMode + cInit + qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget + 25 + cCD + cFin + 20
    obtain ⟨c₀, c_prol, hLoad0, hsBoot, hGProl, hpcProl, hC0P, hC1P, hFRP, hFAP, hM0P, hMInP, hMAftP, hQP, hTP⟩ :=
      bootHeaderAndPre_exec (spec := S₀) (maxTime := T_linked) G_geom hPBoot hPPre hFitQPrim (Nat.two_pow_pos w)
        (BitCodec.encode rc) (by rw [hEncRC]; unfold Fits; exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) hPow64)
        (by rw [hEncRC]; have := wordsFor_le_self w 512; omega) (by rw [hTL_eq]; omega)
    have hCoupQB : CoupPureQB (liftPred (clsPredOne 0)) (liftPred (clsPredOne 1)) (coin2RelNoQ_at15 w r_A T_linked) q_prim 0
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (ramExec (spec := S₀) w p T_linked c_prol))
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (prol.comp rc) >>= fun o =>
          simulateQ (restrictAnsAt (spec := S₀) bS₀) (ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂)) := by
      refine prol.exec hMode (hretTargets ▸ H_hub) (by rw [skel.hRetLen]; exact hProlCaller.symm)
        (by rw [skel.hRetLen]; simp only [List.length_cons, List.length_nil]; unfold Fits; exact lt_of_lt_of_le hCallersFit hPow64)
        hPProl (coin2RelNoQ_at15 w r_A T_linked) postRes
        (fun o => simulateQ (restrictAnsAt (spec := S₀) bS₀) (ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
        rc hEncRC q_prim 0 c_prol hGProl hpcProl hC0P hC1P hFRP hFAP (by rwa [hEncRC] at hM0P) hMInP (by rwa [hEncRC] at hMAftP) hQP
        (by rw [hTL_eq]; dsimp [postRes]; omega)
        fun o cap0' cap1' c_ent hGEnt hInitB hpcEnt hC0Ent hC1Ent hC1Le hSlot28 hTimeEnt _ => ?_
      subst hC1Le; obtain ⟨hNumEq, hRetEq, _, hEntEq, hQREq, hMkEq⟩ := hSkelMatch o; have hSubTB := hSubTime o
      let X : Coin2ExecCtx (r_A := r_A) (w := w) (slotWords := slotWords) CE j R hr₀ ws inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin n_in nAns_in :=
        { T_linked := T_linked, abortPC := abortPC, cBase := cBase, entryPC := entryPC, initUnitPC := initUnitPC,
          handleEntryPC := handleEntryPC, preExitPC := preExitPC, resEntryPC := resEntryPC, postCheckPC := postCheckPC,
          childHaltPC := childHaltPC, loadFinPC := loadFinPC, initCallPC := initCallPC, preCallPC := preCallPC,
          resCallPC := resCallPC, postCallPC := postCallPC, cdCallPC := cdCallPC, finCallPC := finCallPC,
          topHDonePC := topHDonePC, subEntryPC := subBasePC + (sub o).entryOff, qRetPC := subBasePC + (sub o).qRetOff,
          retTargets := retTargets, p := p, hMode := hMode, H_hub := H_hub, hRetLen := hRetLen, hCallersFit := hCallersFit,
          hInitUnitPC := rfl, hRet0 := hRet0, hRet1 := hRet1, hRet2 := hRet2, hRet3 := hRet3, hRet4 := hRet4, hRet5 := hRet5,
          hPFuelC := hPFuelC, hPStgIn := hPStgIn, hPUInit := hEntEq ▸ hPUInit, hPHEHdr := hPHEHdr, hPHELoad := hPHELoad,
          hPUPre := hPUPre, hPPEx := hQREq ▸ hPPEx, hPRsHdr := hPRsHdr, hPLoadE := hPLoadE, hPURes := hQREq ▸ hPURes,
          hPPoHdr := hPPoHdr, hPPoLoad := hPPoLoad, hPUPost := hQREq ▸ hPUPost, hPCHExt := hPCHExt, hPCHTail := hPCHTail,
          hPLBCD := hPLBCD, hPUCD := hPUCD, hPLBFin := hPLBFin, hPUFin := hPUFin, hPCall0 := hPCall0, hPCall1 := hPCall1,
          hPCall2 := hPCall2, hPCall3 := hPCall3, hPCall4 := hPCall4, hPCall5 := hPCall5, hPHalt := hPHalt,
          cInit := cInit, cPre := cPre, cRes := cRes, cPost := cPost, cCD := cCD, cFin := cFin,
          preStepBudget := preStepBudget, postStepBudget := postStepBudget, hPreSB_eq := hPreSB_eq, hPostSB_eq := hPostSB_eq,
          hcInit_eq := hcInit_eq, hcRes_eq := hcRes_eq, hcCD_eq := hcCD_eq, hcFin_eq := hcFin_eq, hCP_pre := hCP_pre, hCP_post := hCP_post }
      refine closeCoin2_entryAndInit_at15 CE j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S X
        (sub o).comp (sub o).timeBudget (qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget + (25 + cCD + cFin))
        o rc cap0' c_ent hGEnt hInitB hpcEnt hC0Ent hC1Ent (hSlot28 rfl) (by dsimp [X, postRes] at hTimeEnt ⊢; omega)
        fun aBits snap₀ cap0_0 c_sub hFits₀ hInv₀ hGSub hInitBelowSub hQF1Sub hQF2Sub hMdSub hC0Sub hC1Sub hpcSub hRegsSub hMemSub hTimeSub => ?_
      rw [Subsingleton.elim (ws.cAIn.decodeOut aBits) (),
        ← foldSub_coin2_eq CE S o ((sub o).comp ()) ((sub o).hShort ()) qFuel₁ snap₀ hInv₀, ← CE.hSimAmbEq]
      have H_sub : HubCtx hrChain w T_linked abortPC 8 .one (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
          ((sub o).mkRetTargets subBasePC ++ (prol.mkRetTargets prolPC ++
            [ relocCallDispPC initUnitPC R.initP, relocCallDispPC preUnitPC R.handlePreP, relocCallDispPC resUnitPC R.resumeP,
              relocCallDispPC postUnitPC R.handlePostP, relocCallDispPC cdUnitPC R.chDoneP, relocCallDispPC finUnitPC R.finishP ])) abortPC p := by
        rw [hRetEq, ← List.append_assoc]; exact hretTargets ▸ H_hub
      refine (sub o).exec hMode H_sub
        (by rw [hNumEq, List.length_append, prol.hRetLen]; simp only [List.length_cons, List.length_nil]; exact lt_of_lt_of_le hCallersFit hPow64)
        (hMkEq.symm ▸ hPSkel) (coin2RelNoQ_at15 w r_A T_linked)
        (coin2ParentReserve qFuel₂ preStepBudget (10 + cRes) postStepBudget (25 + cCD + cFin))
        (coin2ParentInv w j hr₀ qFuel₁ qFuel₂ InvPre InvPost o) (coin2ParentInv_pres w j hr₀ qFuel₁ qFuel₂ InvPre InvPost o)
        (coin2StepG CE ansG_in w R ws) (coin2KH CE w R ws)
        (fun gq st cap0_u cap1_u bRem _ c_up K_after hGQPred hGQLen hGUp hPInv hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp _ hResume => by
          rcases st with ⟨_ | _, f₁, f₂, snap⟩
          · exact closeCoin2_stepStage1_at15 CE j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S X
              o gq f₁ f₂ snap cap0_u cap1_u bRem c_up K_after hGQPred hGQLen hGUp hPInv hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp hResume
          · exact closeCoin2_stepStage2_at15 CE j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S X
              o gq f₁ f₂ snap cap0_u cap1_u bRem c_up K_after hGQPred hGQLen hGUp hPInv hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp hTimeUp hResume)
        (fun b st cap0_d cap1_d _ c_done hGDone hPInv hC0D _ hpcD _ hIcoD hDecD hTimeD _ =>
          closeCoin2_halt_at15 CE j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S X
            o b st cap0_d cap1_d c_done hGDone hPInv hC0D hpcD hIcoD hDecD hTimeD)
        () (false, qFuel₁, qFuel₂, snap₀) cap0_0 0 c_sub hGSub hInitBelowSub
        ⟨hFits₀, ⟨le_rfl, rfl, hInv₀, hMdSub⟩, hQF1Sub, hQF2Sub, hRegsSub, hMemSub⟩
        hC0Sub hC1Sub hpcSub (by rw [hSubAIn0 o]; rfl) (by dsimp [X, coin2ParentReserve] at hTimeSub ⊢; omega)
    have hSem0 := hQBPrim rc; have hSem1 := isQueryBoundP_false_cls1 (simulateQ (restrictAnsAt (spec := S₀) bS₀) (f rc))
    rw [simulateQ_bind] at hSem0 hSem1
    exact halts_and_eqOnAnsAt_of_coup_noQ_at15 S₀ hNE p false f rc hLoad0 (hSynOne rc)
      (by rw [hsBoot]; dsimp only [f]; rw [simulateQ_bind]; exact hCoupQB hSem0 hSem1)
  have hpEq0 : p₀ = p := by
    rw [hpDef]
    dsimp only [p₀, closeCoin2Prog, cBase, hubTailLen, prolPC, entryPC, initUnitPC, subBasePC, handleEntryPC, preUnitPC,
      preExitPC, resEntryPC, resUnitPC, postCheckPC, postUnitPC, childHaltPC, postZeroPC, preZeroPC, loadCDPC, cdUnitPC,
      loadFinPC, finUnitPC, initCallPC, preCallPC, resCallPC, postCallPC, cdCallPC, finCallPC, topHDonePC, abortPC]
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin, ← hretTargets]
  have hgEq0 : g₀ = g := by funext rc; dsimp only [g₀, g]; rw [hpEq0]
  rw [hpEq0, hgEq0]; exact ⟨hSynOne, hDescLe, hMain⟩




theorem closeCoin2 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) →
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o, (sub o).aInLen = 0)
    (hSubTime : ∀ o, (sub o).timeBudget ≤ prol.subTime o)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hProgLenSmall : 650 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 5) R.tInit Q_init
    let cPre := coinPhaseCost w (cBase + 5) R.tPre Q_pre
    let cRes := coinPhaseCost w (cBase + 5) R.tRes Q_res
    let cPost := coinPhaseCost w (cBase + 5) R.tPost Q_post
    let cCD := coinPhaseCost w (cBase + 5) R.tCD Q_cd
    let cFin := coinPhaseCost w (cBase + 5) R.tFin Q_fin
    let preStepBudget := 21 * n_in + cPre + 11 * nAns_in + 45
    let postStepBudget := 21 * n_in + cPost + 20
    let T_linked := 8 + prol.totalBudget +
      (3 + stageInStepBound w inMode + cInit +
        qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget +
        25 + cCD + cFin + 20)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * cBase) + 60000
    ∃ g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool,
      (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin S₀ w sessionWireMin bS₀ T_linked q_prim D_linked g ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := S₀) bS₀ (g rc)
          (prol.comp rc >>= fun o =>
            ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc)
              qFuel₁ qFuel₂) := by
  intro cBase cInit cPre cRes cPost cCD cFin preStepBudget postStepBudget T_linked D_linked
  obtain ⟨hSynOne, hDesc, hMain⟩ :=
    closeCoin2_prog_at15 CE j G_geom hNE prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S q_prim
      hFitQPrim hCallersFit hProgLenSmall hQBPrim
  refine ⟨_, hSynOne,
    ⟨15 * bankSz w, linkRegs rChain r_A,
      closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim,
      false, hDesc, fun rc _ =>
        ⟨ramPhaseHaltsStepAt_mono_memOK (fun _ _ => trivial) (hMain rc).1, rfl⟩⟩,
    fun rc _ => (hMain rc).2⟩

end CoinDistinguisherCloser

/-! ## §5. Fuel / Budget Monotonicity, `ShortAnsNonemptyAt` Combinators, & Session Regime A/B Witnesses -/

/-- Weaken the `initP0` entry precondition of an `AdvSubWhere` (`initP' → initP`), keeping all code,
caller, and budget fields definitionally identical (`SubMatchesSkel` preserved!). -/
@[expose] def advSubWeakenInit {ιP ιA ιG ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG : G.Domain → ℕ} {n : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords depth : ℕ}
    {initP initP' : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hImp : ∀ {m r}, initP' m r → initP m r)
    (sub : AdvSubWhere (G := G) AE ansG n qPred aIn r_A w slotWords initP depth) :
    AdvSubWhere (G := G) AE ansG n qPred aIn r_A w slotWords initP' depth :=
  { sub with
    exec := fun hMode H hCF hP Rel pRes pInv hPP sG Kh hSG hEx a st c0 c1 c hG hInitB =>
      sub.exec hMode H hCF hP Rel pRes pInv hPP sG Kh hSG hEx a st c0 c1 c hG
        ⟨hImp hInitB.1, hInitB.2⟩ }

/-- Under `ramRunHaltsAt W w p T ... (fuel + 1) c` and `T ≤ T'`, `ramStepWithin` at `T'` agrees
identically with `ramStepWithin` at `T` under `simulateQ (restrictAnsAt ansB)` (no `ShortAnsNonemptyAt`
needed!). -/
theorem restrictAnsAt_ramStepWithin_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S fuel : ℕ} {p : RAMProgram r}
    {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (hH : ramRunHaltsAt W w p T Q S ansB memOK post (fuel + 1) c)
    (hT : T ≤ T') :
    simulateQ (restrictAnsAt (spec := W) ansB)
      (ramStepWithin (spec := W) w RAMMacros.none T' p c) =
    simulateQ (restrictAnsAt (spec := W) ansB)
      (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
  have hNoFault : .fault ∉ supportAnsAt (spec := W) ansB (ramStepWithin (spec := W) w RAMMacros.none T p c) :=
    fun hf => hH.2.2.2.2.2 .fault hf
  unfold ramStepWithin; rcases hp : p[c.pc]? with _ | instr
  · exact absurd (by simp [supportAnsAt, ramStepWithin, hp]) hNoFault
  · dsimp only; by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
    · have hPre' : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T' := le_trans hPre hT
      simp only [hPre, hPre', ↓reduceIte, simulateQ_bind]
      refine bind_congr_of_mem_support _ fun st hst => ?_
      cases st with
      | fault => simp
      | next c' | halt _ c' =>
          dsimp only; by_cases hPost : c'.time ≤ T
          · simp [hPost, le_trans hPost hT]
          · exfalso; apply hNoFault; unfold supportAnsAt
            simp only [ramStepWithin, hp, hPre, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]
            exact ⟨_, hst, by simp [hPost]⟩
    · exact absurd (by unfold supportAnsAt; simp [ramStepWithin, hp, hPre]) hNoFault

private theorem ramRunHaltsAt_mono_aux {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q Q' S S' : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK memOK' : Finset ℕ → Prop}
    {post post' : List Bool → RAMSnapshot r → Prop} (hT : T ≤ T') (hQ : Q ≤ Q') (hS : S ≤ S')
    (hMem : ∀ s, memOK s → memOK' s) (hPost : ∀ out sn, post out sn → post' out sn) :
    ∀ {fuel fuel' : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansB memOK post fuel c → fuel ≤ fuel' →
      ramRunHaltsAt W w p T' Q' S' ansB memOK' post' fuel' c
  | 0, _, _, hH, _ => False.elim hH
  | _ + 1, 0, _, _, hF => by omega
  | fuel + 1, fuel' + 1, c, hH, hF => by
      have hStepEq := restrictAnsAt_ramStepWithin_eq_of_halts_le hH hT
      obtain ⟨ht, hq, hs, hm, hPre, hNext⟩ := hH
      refine ⟨le_trans ht hT, le_trans hq hQ, le_trans hs hS, hMem _ hm, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK at hPre ⊢; rcases hp : p[c.pc]? with _ | instr
        · simp
        · simp only [hp] at hPre ⊢; cases instr <;> try trivial
          exact ⟨le_trans hPre.1 hQ, le_trans hPre.2.1 hS, hMem _ hPre.2.2⟩
      · have hBranch := hNext st (by unfold supportAnsAt at hst ⊢; rwa [← hStepEq])
        cases st with
        | fault => exact hBranch
        | next c' => exact ramRunHaltsAt_mono_aux hT hQ hS hMem hPost hBranch (by omega)
        | halt _ _ => exact ⟨le_trans hBranch.1 hT, le_trans hBranch.2.1 hQ, le_trans hBranch.2.2.1 hS, hMem _ hBranch.2.2.2.1, hPost _ _ hBranch.2.2.2.2⟩

/-- Monotonicity of `RAMPhaseHaltsStepAt` in `(T, Q, S)`, `memOK`, and `post`. -/
theorem ramPhaseHaltsStepAt_mono {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q Q' S S' : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK memOK' : Finset ℕ → Prop}
    {post post' : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsStepAt W w p T Q S ansB memOK post snap bs)
    (hT : T ≤ T') (hQ : Q ≤ Q') (hS : S ≤ S') (hMem : ∀ s, memOK s → memOK' s)
    (hPost : ∀ out sn, post out sn → post' out sn) :
    RAMPhaseHaltsStepAt W w p T' Q' S' ansB memOK' post' snap bs :=
  let ⟨c₀, hLoad, hRun⟩ := hH; ⟨c₀, hLoad, ramRunHaltsAt_mono_aux hT hQ hS hMem hPost hRun hT⟩

private theorem ramRunWithin_restrictAnsAt_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} (hT : T ≤ T') :
    ∀ {fuel f₁ f₂ : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansB memOK post fuel c → fuel ≤ f₁ → fuel ≤ f₂ →
      simulateQ (restrictAnsAt (spec := W) ansB) (ramRunWithin (spec := W) w RAMMacros.none p T' f₂ c) =
      simulateQ (restrictAnsAt (spec := W) ansB) (ramRunWithin (spec := W) w RAMMacros.none p T f₁ c)
  | 0, _, _, _, hH, _, _ => False.elim hH
  | _ + 1, 0, _, _, _, h1, _ => by omega
  | _ + 1, _, 0, _, _, _, h2 => by omega
  | fuel + 1, f₁' + 1, f₂' + 1, c, hH, h1, h2 => by
      dsimp only [ramRunWithin]; rw [simulateQ_bind, simulateQ_bind, restrictAnsAt_ramStepWithin_eq_of_halts_le hH hT]
      refine bind_congr_of_mem_support _ fun st hst => ?_
      have hBranch := hH.2.2.2.2.2 st hst
      cases st with
      | fault => exact False.elim hBranch
      | halt _ _ => rfl
      | next c' => exact ramRunWithin_restrictAnsAt_eq_of_halts_le hT hBranch (by omega) (by omega)

private theorem ramRunPhase_restrictAnsAt_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsStepAt W w p T Q S ansB memOK post snap bs) (hT : T ≤ T') :
    simulateQ (restrictAnsAt (spec := W) ansB) (ramRunPhase (spec := W) w RAMMacros.none p T' snap bs) =
    simulateQ (restrictAnsAt (spec := W) ansB) (ramRunPhase (spec := W) w RAMMacros.none p T snap bs) := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH; unfold ramRunPhase; rw [hLoad]
  exact ramRunWithin_restrictAnsAt_eq_of_halts_le hT hRun le_rfl hT

/-- **Fuel monotonicity of `evalRAMPhase` on halting runs:** when `p` halts within
`T` steps under `ansB` and `T ≤ T'`, `evalRAMPhase` at `T'` agrees **identically** with `evalRAMPhase`
at `T` under `simulateQ (restrictAnsAt ansB)`. -/
theorem evalRAMPhase_restrictAnsAt_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S : ℕ} {p : RAMProgram r}
    {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsStepAt W w p T Q S ansB memOK post snap bs)
    (hT : T ≤ T') :
    simulateQ (restrictAnsAt (spec := W) ansB)
      (evalRAMPhase (spec := W) w RAMMacros.none p T' snap bs) =
    simulateQ (restrictAnsAt (spec := W) ansB)
      (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) := by
  unfold evalRAMPhase
  rw [simulateQ_bind, simulateQ_bind, ramRunPhase_restrictAnsAt_eq_of_halts_le hH hT]

/-- `eqOnAnsAt` wrapper for `evalRAMPhase_restrictAnsAt_eq_of_halts_le`. -/
theorem evalRAMPhase_eqOnAnsAt_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S : ℕ} {p : RAMProgram r}
    {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsStepAt W w p T Q S ansB memOK post snap bs)
    (hT : T ≤ T') :
    eqOnAnsAt (spec := W) ansB
      (evalRAMPhase (spec := W) w RAMMacros.none p T' snap bs)
      (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) :=
  evalRAMPhase_restrictAnsAt_eq_of_halts_le hH hT

/-- Budget monotonicity of `TargetRAMWithin` in `(T, Q, D)` (no `ShortAnsNonemptyAt` needed!). -/
theorem targetRAMWithin_mono {ι : Type} {W : OracleSpec ι} {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w n_in T T' Q Q' D D' : ℕ} {ansB : W.Domain → ℕ}
    {f : In → OracleComp (unifSpec + W) Out}
    (hTgt : TargetRAMWithin W w n_in ansB T Q D f)
    (hT : T ≤ T') (hQ : Q ≤ Q') (hD : D ≤ D') :
    TargetRAMWithin W w n_in ansB T' Q' D' f := by
  obtain ⟨Sp, r, p, dOut, hBits, hInputs⟩ := hTgt
  refine ⟨Sp, r, p, dOut, le_trans hBits hD, fun x hx => ?_⟩
  obtain ⟨hH, hEq⟩ := hInputs x hx
  refine ⟨ramPhaseHaltsStepAt_mono hH hT hQ le_rfl (fun _ h => h) (fun _ _ h => h), ?_⟩
  unfold eqOnAnsAt evalOracleRAM at hEq ⊢
  rw [simulateQ_bind, ramRunPhase_restrictAnsAt_eq_of_halts_le hH hT, ← simulateQ_bind]
  exact hEq

private theorem probComp_support_nonempty {α : Type} (m : ProbComp α) :
    (support m).Nonempty := by
  induction m using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind u mx ih =>
      obtain ⟨a, ha⟩ := ih ⟨0, Nat.zero_lt_succ u⟩
      exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨⟨0, Nat.zero_lt_succ u⟩, by simp, ha⟩⟩

/-- Any oracle with a `ProbComp` implementation whose supported answers satisfy `ShortAnsAt W ansB`
satisfies `ShortAnsNonemptyAt`. -/
theorem shortAnsNonemptyAt_of_answersFitAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansB : W.Domain → ℕ} (impl : QueryImpl W ProbComp)
    (hFit : ∀ q (a : W.Range q), a ∈ support (impl q) → ShortAnsAt W ansB q a) :
    ShortAnsNonemptyAt W ansB := by
  intro q
  obtain ⟨a, ha⟩ := probComp_support_nonempty (impl q)
  exact ⟨a, hFit q a ha⟩

/-- `ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ)` holds for any `Pt` with
`(BitCodec.encode p).length ≤ 512` (and any `SessPrimBundle ℓ Pt`). -/
theorem shortAnsNonemptyAt_sessPrim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) :=
  shortAnsNonemptyAt_of_answersFitAt
    (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)
    (sessPrimImpl_shortAnsAt ℓ Pt hPt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)

/-- `ShortAnsNonemptyAt` lifts across `W₁ + W₂` under `ansBudgetSum b₁ b₂`. -/
theorem shortAnsNonemptyAt_sum {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    {b₁ : W₁.Domain → ℕ} {b₂ : W₂.Domain → ℕ}
    (h₁ : ShortAnsNonemptyAt W₁ b₁) (h₂ : ShortAnsNonemptyAt W₂ b₂) :
    ShortAnsNonemptyAt (W₁ + W₂) (ansBudgetSum b₁ b₂)
  | .inl q₁ =>
      let ⟨a₁, ha₁⟩ := h₁ q₁
      ⟨a₁, (shortAnsAt_sum_inl_iff b₁ b₂ q₁ a₁).2 ha₁⟩
  | .inr q₂ =>
      let ⟨a₂, ha₂⟩ := h₂ q₂
      ⟨a₂, (shortAnsAt_sum_inr_iff b₁ b₂ q₂ a₂).2 ha₂⟩

/-- Predicate + budget monotonicity for `IsQueryBoundP` (`P₂ → P₁` and `n₁ ≤ n₂`). -/
theorem isQueryBoundP_mono_pred {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {P₁ P₂ : ι → Prop} [DecidablePred P₁] [DecidablePred P₂]
    {n₁ n₂ : ℕ}
    (h : IsQueryBoundP X P₁ n₁) (hP : ∀ i, P₂ i → P₁ i) (hn : n₁ ≤ n₂) :
    IsQueryBoundP X P₂ n₂ := by
  induction X using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => simp
  | query_bind i mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨?_, fun u => ih u (h.2 u) ?_⟩
      · rcases h.1 with hnp | hpos
        · exact Or.inl (fun hp2 => hnp (hP i hp2))
        · exact Or.inr (by omega)
      · by_cases hp2 : P₂ i
        · have hp1 : P₁ i := hP i hp2
          simp only [hp2, hp1, ↓reduceIte]; omega
        · simp only [hp2, ↓reduceIte]; split_ifs <;> omega

/-- `ShortAnsNonemptyAt (WireGA ℓ) (wireAnsBudget ℓ)` witnessed directly by `none` (`1` bit). -/
theorem shortAnsNonemptyAt_wireGA (ℓ : ℕ) :
    ShortAnsNonemptyAt (WireGA ℓ) (wireAnsBudget ℓ)
  | .inl q =>
      ⟨(none : Option (List (BitVec 8) × BitVec 64)), by
        change (false :: (BitCodec.encode q ++ [false])).length ≤
          (false :: BitCodec.encode q).length +
            ((false :: BitCodec.encode q).length + 9 * ℓ + 2 ^ 18)
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega⟩
  | .inr q =>
      ⟨(none : Option _), by
        change (true :: (BitCodec.encode q ++ [false])).length ≤
          (true :: BitCodec.encode q).length +
            ((true :: BitCodec.encode q).length + 9 * ℓ + 2 ^ 18)
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega⟩

/-- Sigma-append decomposition for any single-oracle spec `Q →ₒ R`. -/
theorem sigma_singleOracle_append {Q R : Type} [BitCodec Q] [BitCodec R]
    (q : (Q →ₒ R).Domain) (a : (Q →ₒ R).Range q) :
    ∃ ansBits : List Bool,
      BitCodec.encode (⟨q, a⟩ : Σ q', (Q →ₒ R).Range q') = BitCodec.encode q ++ ansBits :=
  ⟨BitCodec.encode a, rfl⟩

/-- Sigma-append decomposition lifts across `W₁ + W₂`. -/
theorem sigma_sum_append {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    (h₁ : ∀ (q : W₁.Domain) (a : W₁.Range q),
      ∃ bs, BitCodec.encode (⟨q, a⟩ : Σ q', W₁.Range q') = BitCodec.encode q ++ bs)
    (h₂ : ∀ (q : W₂.Domain) (a : W₂.Range q),
      ∃ bs, BitCodec.encode (⟨q, a⟩ : Σ q', W₂.Range q') = BitCodec.encode q ++ bs) :
    ∀ (wq : (W₁ + W₂).Domain) (a : (W₁ + W₂).Range wq),
      ∃ bs, BitCodec.encode (⟨wq, a⟩ : Σ q', (W₁ + W₂).Range q') = BitCodec.encode wq ++ bs
  | .inl q₁, a₁ => by
      obtain ⟨bs, hbs⟩ := h₁ q₁ a₁
      refine ⟨bs, ?_⟩
      change false :: BitCodec.encode (⟨q₁, a₁⟩ : Σ q', W₁.Range q') =
        (false :: BitCodec.encode q₁) ++ bs
      rw [hbs]; rfl
  | .inr q₂, a₂ => by
      obtain ⟨bs, hbs⟩ := h₂ q₂ a₂
      refine ⟨bs, ?_⟩
      change true :: BitCodec.encode (⟨q₂, a₂⟩ : Σ q', W₂.Range q') =
        (true :: BitCodec.encode q₂) ++ bs
      rw [hbs]; rfl

/-- `LawfulBitCodec X25519Pt` (via `lawful_bitCodecPt` + `x25519DecT (x25519EncT p) = some p`). -/
theorem lawful_x25519Pt : LawfulBitCodec X25519Pt :=
  lawful_bitCodecPt x25519EncT x25519DecT lawful_publicKey
    (fun ⟨pk, h⟩ => by simp [x25519DecT, x25519EncT, h])

/-! ### Concrete Session Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section SessionWitnesses

/-- Session Regime A geometry (`w = 64`, `slotWords = 2 ^ 30`, `32 * 2 ^ 30 = 2 ^ 35 ≤ 2 ^ 60 = bankSz 64`,
giving `64 * 2 ^ 30 = 2 ^ 36` bits per slot `≫ n + sessionIOBound 1024 64 (2 ^ 20)`). -/
theorem bankGeom_session_regimeA : BankGeom 64 (2 ^ 30) where
  hw_lo := le_refl 64
  hw_hi := by decide
  hSlot_lo := by norm_num
  hSlot_fit := by unfold bankSz; norm_num

end SessionWitnesses


end Computational.Proofs.WordRAM.Link.BankedChainLinkers
