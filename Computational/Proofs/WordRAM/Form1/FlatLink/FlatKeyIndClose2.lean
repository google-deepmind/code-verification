/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting -- proof-setup: allow-public-import MPrimAnsHonest, mprimStage1, mprimStage2, restrictAnsToHonest appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose -- proof-setup: allow-public-import kiCloseBoot1Code, kiCloseHandleEntry appear in exposed kiClose2Tail1, kiClose2Tail2
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon -- proof-setup: allow-public-import evalPhaseAbort, fastShiftLeft1Code, fastShiftRight1Code, shr1FromRegCode, kiAbortCode, regKi* appear in exposed defs and public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiProg, KiReg, KiOutComp, kiFold, kiPrimEnv_shcr appear in exposed defs and public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer2BitsTight appears in public description bounds
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import AdvGameBounded, RAMPhaseHaltsAt, RAMStage1ChainHaltsByKind, RAMStage1ChainHonestResp, keyIndNIO appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, rChain, stageBank, hubBuf1Addr, hubBuf2Addr, sBit appear in exposed defs and public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import stageUnitLen2, loadBoolForStageCode appear in exposed defs and public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import linkRegs, CapMode, clsPredTwoSum, constBootHeader, queryDispatchCode, queryDispatchLen appear in exposed defs and public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Link.RelocCallUnit2 -- proof-setup: allow-public-import relocCallUnit2, relocCallDispPC2 appear in exposed defs and public signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import primHubTailCode, hubStripFalseEntryPC, extractBoolBitCode appear in exposed defs and public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import restrictHonest, specHonest appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import CoupPure, zeroWordsCode appear in exposed defs and public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Mathlib.Tactic.Linarith

/-!
# Flat Multi-Stage 2-Stage KeyInd Closer (`FlatKeyIndClose2`: `KemShCr` Layout & Semantics)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Defines the paired Stage-1 / Stage-2 banked word-RAM programs `(kiClose2Prog1, kiClose2Prog2)`,
syntactic 2-class query bounds, tight additive description bounds, segment extraction, and
semantic abort models `(mprimStage1Abort, mprimStage2Abort)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMCfg RAMMacros RAMProgram RAMSnapshot RAMTransducerMid
  ShortAnsAt TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt
  evalRAMPhase natFieldBits ramInstrBits ramProgramBits ramRunPhase restrictAnsAt
  runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel wordsFor)
open _root_.SignalPqxdh (Bytes CryptoWellFormedPrimitivesδ PrimBaseSpec Setup keyIndSpec primSpec)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded primAnsBudget ramWireMin)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget
  sessPrimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ValidCapTarget clsPredTwoSum
  constBootHeader constBootHeader_length copyWordsCode isProtectedCapReg linkRegs
  not_isProtectedCapReg_fR not_isProtectedCapReg_sys queryDispatchCode queryDispatchCode_length
  queryDispatchLen regALen regAPtr regBank regCur regOne regOutLen regOutPtr regSrcB regTmp1
  regTmp2 regTmp3 regW regZero)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_length extractBoolBitCode_progAllowed hubStripFalseEntryPC primHubTailCode
  primHubTailCode_length primHubTailCode_progAllowed shortAnsAt_sum_inl_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InstrSmallC ProgSmallC bankSz
  constBootHeader_progSmallC embStage extractBoolBitCode_progSmallC hrChain hubBuf1Addr
  hubBuf2Addr immCapC primHubTailCode_progSmallC queryDispatchCode_progSmallC rChain
  ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit slotBase stageBank)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (loadBoolForStageCode
  loadBoolForStageCode_length loadBoolForStageCode_progAllowed loadBoolForStageCode_progSmallC
  relocCallDispPC2_stage_bounds stageUnitLen2)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (natFieldBits_linkRegs_rChain_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded PrimAnsHonest
  RAMPhaseHaltsAt RAMStage1ChainHaltsByKind RAMStage1ChainHonestResp RAMStage1LoopHaltsByKind
  RAMStage1LoopHonestResp RAMStage2DoneHaltsByKind RAMStage2PausedHaltsByKind
  RAMStage2PausedHonestResp RAMStage2PostLoopHaltsByKind RAMStage2PostLoopHonestResp keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (MPrimAnsHonest
  embedPrimOnly mprimAnsHonest_shortAnsAt mprimCoinHandleLoop mprimCoinStage1Loop mprimProbImpl
  mprimStage1 mprimStage2)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_liftM_prob_mem
  aflSimulateQ_restrictAnsAt_liftM_probComp)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (runRAMHandleLoop_liftComp_bind
  runRAMHandleLoop_query_succ runRAMHandleLoop_query_zero runRAMHandleLoop_rand
  runRAMStage1Loop_liftComp_bind runRAMStage1Loop_query_succ runRAMStage1Loop_query_zero
  runRAMStage1Loop_rand simMPrimAdv_inl_bind)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (KiOutComp KiProg KiReg kiFold
  kiPrimEnv_shcr)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (evalPhaseAbort
  fastShiftLeft1Code fastShiftLeft1Code_length fastShiftLeft1Code_progAllowed
  fastShiftLeft1Code_progSmallC fastShiftRight1Code fastShiftRight1Code_length
  fastShiftRight1Code_progAllowed fastShiftRight1Code_progSmallC isQueryBoundP_evalPhaseAbort
  kiAbortCode kiAbortCode_length kiAbortCode_progAllowed kiAbortCode_progSmallC kiBank0BakSlot
  kiInSlot ki_geom_immCapC regKiFuel regKiMode regKiPrimRem regKiRem0 regKiRem1 regKiSavePh
  relocCallUnit2_regBank_length shortAnsAt_keyInd_of_enc shr1FromRegCode shr1FromRegCode_length
  shr1FromRegCode_progAllowed shr1FromRegCode_progSmallC twoBlock_isQueryBoundP_twoSum_anySnap)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose (advGameBounded_keyInd_step
  advGameBounded_mprim_step advGameBounded_unif_step evalPhaseAbort_honest_step
  isQueryBoundP_kiFold_gen isQueryBoundP_kiPrimEnv_shcr_step kiCloseBoot1Code
  kiCloseBoot1Code_length kiCloseBoot1Code_progAllowed kiCloseBoot1Code_progSmallC
  kiCloseHandleEntry kiCloseHandleEntry_bits kiCloseHandleEntry_length
  kiCloseHandleEntry_progAllowed kiClose_bits_append kiClose_copyWords_allow
  kiClose_copyWords_small kiClose_immCapC_lt_small kiClose_reloc_allow kiClose_reloc_bits
  kiClose_simMPrimAdv_keyInd_eq kiClose_simMPrimAdv_mprim_eq kiFold_congr_eqOnAnsAt
  progAllowed_append_iff progAt_step progSmallC_append_iff)

/-! ## §1. Shared 2-Stage Gadgets -/

section Gadgets

/-- `2`-instruction software `primSpec` cap guard for `R_shcr`. -/
@[expose] def ki2RouterCode {r_A : ℕ} (abortPC : ℕ) : KiProg r_A :=
  [.branch (.eq regKiPrimRem regZero) abortPC, .bin .sub regKiPrimRem regKiPrimRem regOne]

@[simp] private theorem ki2RouterCode_length {r_A : ℕ} (abortPC : ℕ) :
    (ki2RouterCode (r_A := r_A) abortPC).length = 2 := rfl

private theorem ki2RouterCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (abortPC : ℕ)
    (hAb : tgtOK abortPC) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (ki2RouterCode abortPC) := by
  simp [ki2RouterCode, ProgAllowed, InstrAllowed, regKiPrimRem, not_isProtectedCapReg_fR, hAb]

private theorem ki2RouterCode_progSmallC {r_A abortPC : ℕ} (hAb : abortPC < immCapC) :
    ProgSmallC (ki2RouterCode (r_A := r_A) abortPC) := by
  simp [ki2RouterCode, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiPrimRem, hAb]

/-- `5`-register Stage-1 closer-specific initialization pairs (`kiCloseBoot1Code` length `25`). -/
@[expose] def ki2Boot1Pairs {r_A : ℕ} (qFuel₁ cnt0 cnt1 qPrimR : ℕ) : List (KiReg r_A × ℕ) :=
  [(regKiFuel, qFuel₁), (regKiRem0, cnt0), (regKiRem1, cnt1), (regKiPrimRem, qPrimR),
   (regKiMode, 2)]

@[simp] private theorem ki2Boot1Pairs_length {r_A : ℕ} (qFuel₁ cnt0 cnt1 qPrimR : ℕ) :
    (ki2Boot1Pairs (r_A := r_A) qFuel₁ cnt0 cnt1 qPrimR).length = 5 := rfl

/-- `83`-instruction Stage-1 `handlePreP` exit handler (`true` → backup Bank 0 & halt;
`false` → strip & continue). -/
@[expose] def ki2PreExitCode {r_A : ℕ} (w slotWords n abortPC subQRetPC basePC : ℕ) : KiProg r_A :=
  let falsePC := basePC + 48
  [.branch (.eq regALen regZero) abortPC, .load regTmp1 regAPtr,
   .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) falsePC] ++
  [.const regKiMode 1, .const regSrcB 0, .const regOutPtr (kiBank0BakSlot w slotWords),
   .const regTmp3 (1 + wordsFor w ramWireMin)] ++
  copyWordsCode regSrcB regOutPtr regTmp3 regOne regCur regTmp1 regTmp2 (basePC + 8) ++
  [.const regOutPtr (hubBuf1Addr w)] ++ shr1FromRegCode (basePC + 17) ++
  [.const regAPtr (hubBuf1Addr w), .copy regALen regOutLen, .halt regAPtr regALen] ++
  [.bin .sub regTmp2 regALen regOne, .const regTmp1 n, .branch (.lt regTmp1 regTmp2) abortPC,
   .const regOutPtr (kiInSlot w slotWords)] ++
  shr1FromRegCode (basePC + 52) ++
  [.const regAPtr (kiInSlot w slotWords), .copy regALen regOutLen, .jump subQRetPC]

@[simp] private theorem ki2PreExitCode_length {r_A : ℕ}
    (w slotWords n abortPC subQRetPC basePC : ℕ) :
    (ki2PreExitCode (r_A := r_A) w slotWords n abortPC subQRetPC basePC).length = 83 := by
  simp [ki2PreExitCode]

private theorem ki2PreExitCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords n abortPC subQRetPC basePC : ℕ) (hAb : tgtOK abortPC) (hRet : tgtOK subQRetPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 83 → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (ki2PreExitCode w slotWords n abortPC subQRetPC basePC) := by
  simp only [ki2PreExitCode, progAllowed_append_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨by simp [ProgAllowed, InstrAllowed, regTmp1, not_isProtectedCapReg_sys, hAb,
      hIn (basePC + 48) (by omega) (by omega)],
    by simp [ProgAllowed, InstrAllowed, regKiMode, regSrcB, regOutPtr, regTmp3,
      not_isProtectedCapReg_fR, not_isProtectedCapReg_sys]⟩,
    kiClose_copyWords_allow regTmp3 (basePC + 8) (fun t h1 h2 => hIn t (by omega) (by omega))⟩,
    by simp [ProgAllowed, InstrAllowed, regOutPtr, not_isProtectedCapReg_sys]⟩,
    shr1FromRegCode_progAllowed (basePC + 17) (fun t h1 h2 => hIn t (by omega) (by omega))⟩,
    by simp [ProgAllowed, InstrAllowed, regAPtr, regALen, not_isProtectedCapReg_sys]⟩,
    by simp [ProgAllowed, InstrAllowed, regTmp1, regTmp2, regOutPtr,
      not_isProtectedCapReg_sys, hAb]⟩,
    shr1FromRegCode_progAllowed (basePC + 52) (fun t h1 h2 => hIn t (by omega) (by omega))⟩,
    by simp [ProgAllowed, InstrAllowed, regAPtr, regALen, not_isProtectedCapReg_sys, hRet]⟩

private theorem ki2PreExitCode_progSmallC {r_A w slotWords n abortPC subQRetPC basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hn : n < immCapC) (hAb : abortPC < immCapC)
    (hRet : subQRetPC < immCapC) (hPC : basePC + 83 < immCapC) :
    ProgSmallC (ki2PreExitCode (r_A := r_A) w slotWords n abortPC subQRetPC basePC) := by
  obtain ⟨_, _, _, hBuf1, _, _, _, hInW⟩ := ki_geom_immCapC G_geom ⟨0, by decide⟩
  have hInS : kiInSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by omega)
  have hBakS : kiBank0BakSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by omega)
  simp only [ki2PreExitCode, progSmallC_append_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨by simp [ProgSmallC, InstrSmallC, regSmall_sys, hAb,
      show basePC + 48 < immCapC by omega],
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiMode,
      kiClose_immCapC_lt_small (by decide : 1 ≤ 8), kiClose_immCapC_lt_small (by decide : 0 ≤ 8),
      hBakS, hInW]⟩,
    kiClose_copyWords_small regTmp3 (regSmall_sys _) (by omega)⟩,
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, hBuf1]⟩,
    shr1FromRegCode_progSmallC (by omega)⟩,
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, hBuf1]⟩,
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, hn, hAb, hInS]⟩,
    shr1FromRegCode_progSmallC (by omega)⟩,
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, hInS, hRet]⟩

/-- `43`-instruction Stage-2 post-boot initialization (no dedicated `regKiMask`/`regKiWSub1`). -/
@[expose] def ki2Boot2Code {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (qFuel₂ loadFinPC abortPC bootPC : ℕ) : KiProg r_A :=
  [.const regKiFuel qFuel₂, .const regSrcB 0, .const regOutPtr (kiInSlot w slotWords),
   .const regOutLen (1 + wordsFor w ramWireMin)] ++
  copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + 4) ++
  [.branch (.eq regKiMode regZero) loadFinPC, .branch (.eq regKiMode regOne) (bootPC + 15),
   .jump abortPC] ++
  [.const regSrcB (kiBank0BakSlot w slotWords), .const regOutPtr 0,
   .const regOutLen (1 + wordsFor w ramWireMin)] ++
  copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + 18) ++
  [.const regSrcB (kiInSlot w slotWords), .const regOutPtr (stageBank w j),
   .load regOutLen regSrcB, .bin .sub regTmp3 regW regOne, .bin .add regOutLen regOutLen regTmp3,
   .bin .div regOutLen regOutLen regW, .bin .add regOutLen regOutLen regOne] ++
  copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + 33) ++
  [.const regBank (stageBank w j), .const regKiSavePh 0]

@[simp] private theorem ki2Boot2Code_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (qFuel₂ loadFinPC abortPC bootPC : ℕ) :
    (ki2Boot2Code (r_A := r_A) w slotWords j qFuel₂ loadFinPC abortPC bootPC).length = 43 := by
  simp [ki2Boot2Code]

private theorem ki2Boot2Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords : ℕ) (j : Fin 8)
    (qFuel₂ loadFinPC abortPC bootPC : ℕ) (hLF : tgtOK loadFinPC) (hAb : tgtOK abortPC)
    (hIn : ∀ t, bootPC ≤ t → t ≤ bootPC + 43 → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (ki2Boot2Code w slotWords j qFuel₂ loadFinPC abortPC bootPC) := by
  simp only [ki2Boot2Code, progAllowed_append_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨by simp [ProgAllowed, InstrAllowed, regKiFuel, regSrcB, regOutPtr, regOutLen,
      not_isProtectedCapReg_fR, not_isProtectedCapReg_sys],
    kiClose_copyWords_allow regOutLen (bootPC + 4) (fun t h1 h2 => hIn t (by omega) (by omega))⟩,
    by simp [ProgAllowed, InstrAllowed, hLF, hAb, hIn (bootPC + 15) (by omega) (by omega)]⟩,
    by simp [ProgAllowed, InstrAllowed, regSrcB, regOutPtr, regOutLen,
      not_isProtectedCapReg_sys]⟩,
    kiClose_copyWords_allow regOutLen (bootPC + 18) (fun t h1 h2 => hIn t (by omega) (by omega))⟩,
    by simp [ProgAllowed, InstrAllowed, regSrcB, regOutPtr, regOutLen, regTmp3,
      not_isProtectedCapReg_sys]⟩,
    kiClose_copyWords_allow regOutLen (bootPC + 33) (fun t h1 h2 => hIn t (by omega) (by omega))⟩,
    by simp [ProgAllowed, InstrAllowed, regKiSavePh, regBank,
      not_isProtectedCapReg_fR, not_isProtectedCapReg_sys]⟩

private theorem ki2Boot2Code_progSmallC {r_A w slotWords qFuel₂ loadFinPC abortPC bootPC : ℕ}
    (G_geom : BankGeom w slotWords) (j : Fin 8) (hQF : qFuel₂ < immCapC)
    (hLF : loadFinPC < immCapC) (hAb : abortPC < immCapC) (hBoot : bootPC + 43 < immCapC) :
    ProgSmallC (ki2Boot2Code (r_A := r_A) w slotWords j qFuel₂ loadFinPC abortPC bootPC) := by
  obtain ⟨_, hBank, _, _, _, _, _, hInW⟩ := ki_geom_immCapC G_geom j
  have hInS : kiInSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by omega)
  have hBakS : kiBank0BakSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by omega)
  simp only [ki2Boot2Code, progSmallC_append_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiFuel,
      kiClose_immCapC_lt_small (by decide : 0 ≤ 8), hQF, hInS, hInW],
    kiClose_copyWords_small regOutLen (regSmall_sys _) (by omega)⟩,
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiMode,
      hLF, hAb, show bootPC + 15 < immCapC by omega]⟩,
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, hBakS,
      kiClose_immCapC_lt_small (by decide : 0 ≤ 8), hInW]⟩,
    kiClose_copyWords_small regOutLen (regSmall_sys _) (by omega)⟩,
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, hInS, hBank]⟩,
    kiClose_copyWords_small regOutLen (regSmall_sys _) (by omega)⟩,
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh,
      hBank, kiClose_immCapC_lt_small (by decide : 0 ≤ 8)]⟩

/-- `42`-instruction Stage-2 `finishP` input loader (`3 + 32 + 7` instrs). -/
@[expose] def ki2LoadFinCode {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (basePC : ℕ) : KiProg r_A :=
  [.const regTmp1 (kiInSlot w slotWords), .load regALen regTmp1,
   .const regAPtr (kiInSlot w slotWords + 1)] ++
  fastShiftLeft1Code (stageBank w j + 1) (basePC + 3) ++
  [.const regBank (stageBank w j), .store regBank regALen, .bin .add regTmp1 regBank regOne,
   .load regTmp2 regTmp1, .bin .or regTmp2 regTmp2 (sBit j), .store regTmp1 regTmp2,
   .const regKiSavePh 2]

@[simp] private theorem ki2LoadFinCode_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (basePC : ℕ) :
    (ki2LoadFinCode (r_A := r_A) w slotWords j basePC).length = 42 := by
  simp [ki2LoadFinCode]

private theorem ki2LoadFinCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords : ℕ)
    (j : Fin 8) (basePC : ℕ) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 42 → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (ki2LoadFinCode w slotWords j basePC) := by
  simp only [ki2LoadFinCode, progAllowed_append_iff]
  exact ⟨⟨by simp [ProgAllowed, InstrAllowed, regTmp1, regALen, regAPtr,
      not_isProtectedCapReg_sys],
    fastShiftLeft1Code_progAllowed (stageBank w j + 1) (basePC + 3)
      (fun t h1 h2 => hIn t (by omega) (by omega))⟩,
    by simp [ProgAllowed, InstrAllowed, regKiSavePh, regBank, regTmp1, regTmp2,
      not_isProtectedCapReg_fR, not_isProtectedCapReg_sys]⟩

private theorem ki2LoadFinCode_progSmallC {r_A w slotWords basePC : ℕ}
    (G_geom : BankGeom w slotWords) (j : Fin 8) (hPC : basePC + 42 < immCapC) :
    ProgSmallC (ki2LoadFinCode (r_A := r_A) w slotWords j basePC) := by
  have hw192 := G_geom.hw_hi; have hPow := G_geom.pow_eq
  have hPow192 : 2 ^ w ≤ immCapC := Nat.pow_le_pow_right (by decide) (by omega)
  have hBank1 : stageBank w j + 1 < immCapC := by
    have hj8 := j.isLt; have hGe4 := G_geom.bank_ge_four
    have hMul : (4 + j.val + 1) * bankSz w ≤ 16 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hMul; unfold stageBank; omega
  have hInS1 : kiInSlot w slotWords + 1 < immCapC := by
    have h25 := G_geom.slot_lt_immCap (s := 25) (by omega); have hLo := G_geom.hSlot_lo
    unfold kiInSlot slotBase at *; omega
  simp only [ki2LoadFinCode, progSmallC_append_iff]
  exact ⟨⟨by simp [ProgSmallC, InstrSmallC, regSmall_sys,
      show kiInSlot w slotWords < immCapC by omega, hInS1],
    fastShiftLeft1Code_progSmallC hBank1 (by omega)⟩,
    by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, sBit,
      show stageBank w j < immCapC by omega, kiClose_immCapC_lt_small (by decide : 2 ≤ 8)]⟩

end Gadgets

/-! ## §2. `kiClose2Prog1` & `kiClose2Prog2`: Layouts, Query Bounds, Bit Bounds, & Segments -/

section Programs

abbrev ki2Base (subNumCallers : ℕ) : ℕ :=
  8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 36 + queryDispatchLen .twoSum

/-- Full layout addresses for Stage-1 `kiClose2Prog1` (`CapMode.twoSum`, 2 dispatch blocks). -/
structure KiClose2Layout1 (r_A w : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) where
  dPC₀ : ℕ := 8
  afterD0 : ℕ := dPC₀ + queryDispatchLen .twoSum
  rCallPC : ℕ := afterD0 + (448 + 2 * subNumCallers)
  rPrimShlPC : ℕ := rCallPC + 2
  dPC₁ : ℕ := rCallPC + 36
  afterD1 : ℕ := ki2Base subNumCallers
  phaseRetPC : ℕ := afterD1 + 27
  abortPC : ℕ := afterD1 + 30
  bootPC : ℕ := afterD1 + 34
  subBasePC : ℕ := bootPC + 25
  initPC : ℕ := subBasePC + subCodeLen
  initExitPC : ℕ := initPC + stageUnitLen2 r_A j hr₀ R.initP
  handlePreEntryPC : ℕ := initExitPC + 1
  handlePrePC : ℕ := handlePreEntryPC + 54
  handlePreExitPC : ℕ := handlePrePC + stageUnitLen2 r_A j hr₀ R.handlePreP
  doneEntryPC : ℕ := handlePreExitPC + 83
  doneDefaultPC : ℕ := doneEntryPC + 6
  loadCDPC : ℕ := doneDefaultPC + 1
  chDonePC : ℕ := loadCDPC + 6
  chDoneExitPC : ℕ := chDonePC + stageUnitLen2 r_A j hr₀ R.chDoneP

/-- Full layout addresses for Stage-2 `kiClose2Prog2` (`CapMode.twoSum`, 2 dispatch blocks). -/
structure KiClose2Layout2 (r_A w : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) where
  dPC₀ : ℕ := 8
  afterD0 : ℕ := dPC₀ + queryDispatchLen .twoSum
  rCallPC : ℕ := afterD0 + (448 + 2 * subNumCallers)
  rPrimShlPC : ℕ := rCallPC + 2
  dPC₁ : ℕ := rCallPC + 36
  afterD1 : ℕ := ki2Base subNumCallers
  phaseRetPC : ℕ := afterD1 + 27
  abortPC : ℕ := afterD1 + 30
  bootPC : ℕ := afterD1 + 34
  resumePC : ℕ := bootPC + 43
  resumeExitPC : ℕ := resumePC + stageUnitLen2 r_A j hr₀ R.resumeP
  subBasePC : ℕ := resumeExitPC + 3
  handlePostEntryPC : ℕ := subBasePC + subCodeLen
  handlePostPC : ℕ := handlePostEntryPC + 54
  handlePostExitPC : ℕ := handlePostPC + stageUnitLen2 r_A j hr₀ R.handlePostP
  doneEntryPC : ℕ := handlePostExitPC + 3
  doneDefaultPC : ℕ := doneEntryPC + 6
  loadFinPC : ℕ := doneDefaultPC + 1
  finPC : ℕ := loadFinPC + 42
  finExitPC : ℕ := finPC + stageUnitLen2 r_A j hr₀ R.finishP

/-- Shared 2-block `CapMode.twoSum` prefix up to `bootPC` (`552 + 2 * subNumCallers` instrs). -/
@[expose] def kiClose2Prefix {r_A : ℕ}
    (w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ)
    (subMkRets : ℕ → List ℕ) : KiProg r_A :=
  let d₀ := 8
  let afterD0 := 8 + queryDispatchLen .twoSum
  let rPrimShlPC := afterD0 + (448 + 2 * subNumCallers) + 2
  let d₁ := afterD0 + (448 + 2 * subNumCallers) + 36
  let afterD1 := ki2Base subNumCallers
  let abortPC := afterD1 + 30
  let bootPC := afterD1 + 34
  constBootHeader w (qPrimR + cExec) cExec 0 0 ++
  ([.const regW w, .jump bootPC] ++
  (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀ ++
  (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) d₀ afterD0
      (subMkRets subBasePC) abortPC ++
  (ki2RouterCode abortPC ++
  (fastShiftLeft1Code (hubBuf1Addr w) rPrimShlPC ++
  ([.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)] ++
  (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₁ ++
  (fastShiftRight1Code (hubBuf2Addr w) afterD1 ++
  ([.branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1, .jump t2] ++
  kiAbortCode w slotWords 1)))))))))

/-- Stage-1 tail starting at `L.bootPC`. -/
@[expose] def kiClose2Tail1 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (n qFuel₁ cnt0 cnt1 qPrimR : ℕ) : KiProg r_A :=
  let L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
  kiCloseBoot1Code w j (ki2Boot1Pairs qFuel₁ cnt0 cnt1 qPrimR) L.initPC L.bootPC ++
  (subMkCode L.subBasePC L.handlePreEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0)
      L.abortPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.initPC L.rCallPC L.initExitPC L.abortPC R.initP ++
  ([.jump (L.subBasePC + subEntryOff)] ++
  (kiCloseHandleEntry w slotWords j L.handlePreEntryPC L.doneDefaultPC L.abortPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.handlePrePC L.rCallPC L.handlePreExitPC L.abortPC R.handlePreP ++
  (ki2PreExitCode w slotWords n L.abortPC (L.subBasePC + subQRetOff) L.handlePreExitPC ++
  (extractBoolBitCode (sBit j) L.doneEntryPC ++
  ([.jump L.loadCDPC] ++
  ([.const (sBit j) 0] ++
  (loadBoolForStageCode w j ++
  ([.const regBank (stageBank w j), .const regKiSavePh 2] ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.chDonePC L.rCallPC L.chDoneExitPC L.abortPC R.chDoneP ++
  [.const regKiMode 0, .halt regAPtr regALen]))))))))))))

/-- Complete Stage-1 flat-linked program for `KemShCr`. -/
@[expose] def kiClose2Prog1 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (n qFuel₁ cnt0 cnt1 qPrimR cExec : ℕ) : KiProg r_A :=
  let L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
  kiClose2Prefix w slotWords subNumCallers L.subBasePC
    (relocCallDispPC2 L.initPC R.initP) (relocCallDispPC2 L.handlePrePC R.handlePreP)
    (relocCallDispPC2 L.chDonePC R.chDoneP) qPrimR cExec subMkRets ++
  kiClose2Tail1 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
    n qFuel₁ cnt0 cnt1 qPrimR

/-- Stage-2 tail starting at `L.bootPC`. -/
@[expose] def kiClose2Tail2 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (n qFuel₂ : ℕ) : KiProg r_A :=
  let L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
  ki2Boot2Code w slotWords j qFuel₂ L.loadFinPC L.abortPC L.bootPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.resumePC L.rCallPC L.resumeExitPC L.abortPC R.resumeP ++
  ([.const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC, .jump (L.subBasePC + subQRetOff)] ++
  (subMkCode L.subBasePC L.handlePostEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0)
      L.abortPC ++
  (kiCloseHandleEntry w slotWords j L.handlePostEntryPC L.doneDefaultPC L.abortPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.handlePostPC L.rCallPC L.handlePostExitPC L.abortPC R.handlePostP ++
  ([.const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC, .jump (L.subBasePC + subQRetOff)] ++
  (extractBoolBitCode (sBit j) L.doneEntryPC ++
  ([.jump L.loadFinPC] ++
  ([.const (sBit j) 0] ++
  (ki2LoadFinCode w slotWords j L.loadFinPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP ++
  [.halt regAPtr regALen])))))))))))

/-- Complete Stage-2 flat-linked program for `KemShCr`. -/
@[expose] def kiClose2Prog2 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (n qFuel₂ qPrimR cExec : ℕ) : KiProg r_A :=
  let L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
  kiClose2Prefix w slotWords subNumCallers L.subBasePC
    (relocCallDispPC2 L.resumePC R.resumeP) (relocCallDispPC2 L.handlePostPC R.handlePostP)
    (relocCallDispPC2 L.finPC R.finishP) qPrimR cExec subMkRets ++
  kiClose2Tail2 w slotWords j R hr₀ subCodeLen subQRetOff subNumCallers subMkCode n qFuel₂

private theorem kiClose2Prefix_queryBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r_A w slotWords : ℕ} (subCodeLen subNumCallers subBasePC t0 t1 t2 : ℕ)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (rest : KiProg r_A) (qPrimR cExec T : ℕ) (hw : 1 ≤ w) (cls : Fin 2)
    (snap : RAMSnapshot (linkRegs rChain r_A)) (bs : List Bool)
    (hSubGe : ki2Base subNumCallers ≤ subBasePC)
    (ht0 : ki2Base subNumCallers ≤ t0) (ht1 : ki2Base subNumCallers ≤ t1)
    (ht2 : ki2Base subNumCallers ≤ t2)
    (hRest : let tgtOK := ValidCapTarget 6 (queryDispatchLen .twoSum)
               [8, 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 36]
             (∀ t, ki2Base subNumCallers ≤ t → tgtOK t) → tgtOK (ki2Base subNumCallers + 30) →
             tgtOK (hubStripFalseEntryPC (8 + queryDispatchLen .twoSum)) →
             tgtOK (8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers)) →
             ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK rest) :
    IsQueryBoundP
      (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none
        (kiClose2Prefix w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets ++ rest)
        T snap bs)
      (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
      ((![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := by
  let d := queryDispatchLen .twoSum; let d₀ := 8; let afterD0 := 8 + d
  let rCallPC := afterD0 + (448 + 2 * subNumCallers); let rPrimShlPC := rCallPC + 2
  let d₁ := rCallPC + 36; let afterD1 := ki2Base subNumCallers
  let abortPC := afterD1 + 30; let bootPC := afterD1 + 34
  let tgtOK := ValidCapTarget 6 d [d₀, d₁]
  have hTgtGeD1 : ∀ t, afterD1 ≤ t → tgtOK t := fun t ht =>
    ⟨by dsimp [afterD1, ki2Base] at ht ⊢; omega, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
        (dsimp [d, d₀, d₁, rCallPC, afterD0, afterD1, ki2Base] at ht ⊢; omega)⟩
  have hTgtIn1 : ∀ t, afterD0 ≤ t → t ≤ d₁ → tgtOK t := fun t h1 h2 =>
    ⟨by omega, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega⟩
  have hTgtD0 : tgtOK d₀ :=
    ⟨by omega, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega⟩
  have hTgtAb : tgtOK abortPC := hTgtGeD1 _ (by omega)
  let seg0 : KiProg r_A := [.const regW w, .jump bootPC]
  let seg1 : KiProg r_A :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) d₀ afterD0 (subMkRets subBasePC)
      abortPC ++
    ki2RouterCode abortPC ++ fastShiftLeft1Code (hubBuf1Addr w) rPrimShlPC ++
    [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)]
  let seg2 : KiProg r_A :=
    fastShiftRight1Code (hubBuf2Addr w) afterD1 ++
    [.branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1, .jump t2] ++
    kiAbortCode w slotWords 1 ++ rest
  have hReassoc :
      kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec
        subMkRets ++ rest =
      constBootHeader w (qPrimR + cExec) cExec 0 0 ++ seg0 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀ ++ seg1 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₁ ++ seg2 := by
    simp only [kiClose2Prefix, seg0, seg1, seg2, List.append_assoc]; rfl
  rw [hReassoc]
  have hAllow0 : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK seg0 := by
    simp [seg0, ProgAllowed, InstrAllowed, regW, not_isProtectedCapReg_sys,
      hTgtGeD1 bootPC (by omega)]
  have hAllow1 : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK seg1 := by
    simp only [seg1, progAllowed_append_iff]
    exact ⟨⟨⟨primHubTailCode_progAllowed hrChain (hubBuf1Addr w) (hubBuf2Addr w) d₀ afterD0
        (subMkRets subBasePC) abortPC hTgtD0 hTgtAb (fun t h1 h2 => hTgtIn1 t h1 (by omega))
        (fun t ht => hTgtGeD1 t (le_trans hSubGe (hRetBounds subBasePC t ht).1)),
      ki2RouterCode_progAllowed abortPC hTgtAb⟩,
      fastShiftLeft1Code_progAllowed (hubBuf1Addr w) rPrimShlPC
        (fun t h1 h2 => hTgtIn1 t (by omega) (by omega))⟩,
      by simp [ProgAllowed, InstrAllowed, regTmp1, regTmp2, not_isProtectedCapReg_sys]⟩
  have hAllow2 : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK seg2 := by
    simp only [seg2, progAllowed_append_iff]
    exact ⟨⟨⟨fastShiftRight1Code_progAllowed (hubBuf2Addr w) afterD1
        (fun t h1 _ => hTgtGeD1 t (by omega)),
      by simp [ProgAllowed, InstrAllowed, hTgtGeD1 t0 ht0, hTgtGeD1 t1 ht1, hTgtGeD1 t2 ht2]⟩,
      kiAbortCode_progAllowed w slotWords 1⟩,
      hRest hTgtGeD1 hTgtAb
        (hTgtIn1 _ (by unfold hubStripFalseEntryPC; omega) (by unfold hubStripFalseEntryPC; omega))
        (hTgtIn1 _ (by omega) (by omega))⟩
  have hd0 : 6 + seg0.length = d₀ := rfl
  have hd1 : d₀ + d + seg1.length = d₁ := by
    simp [seg1, primHubTailCode_length, hRetLen, d₀, d₁, rCallPC, afterD0, d]; omega
  have hMain := twoBlock_isQueryBoundP_twoSum_anySnap primSpec (sessPrimSpec ℓ Pt)
    (r_R := rChain) (r_A := r_A) (w := w) (cap0 := qPrimR + cExec) (cap1 := cExec)
    (abortPC := abortPC) (T := T) (seg0 := seg0) (seg1 := seg1) (seg2 := seg2) hw cls snap bs
  dsimp only at hMain; rw [hd0, hd1] at hMain
  exact hMain (by dsimp [d, d₁, rCallPC, afterD0, abortPC, afterD1, ki2Base]; omega)
    hAllow0 hAllow1 hAllow2

/-- Unconditional syntactic 2-class `IsQueryBoundP` for Stage-1 `kiClose2Prog1`. -/
theorem kiClose2Prog1_queryBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r_A w slotWords : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubAllow : ∀ {tgtOK : ℕ → Prop} (b q h m f : ℕ), tgtOK q → tgtOK h → tgtOK m → tgtOK f →
      (∀ t, b ≤ t → tgtOK t) →
      ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (subMkCode b q h m f))
    (n qFuel₁ cnt0 cnt1 qPrimR cExec T : ℕ) (hw : 1 ≤ w) (cls : Fin 2) (bs : List Bool) :
    IsQueryBoundP
      (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none
        (kiClose2Prog1 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
          subMkCode subMkRets n qFuel₁ cnt0 cnt1 qPrimR cExec) T
        (RAMSnapshot.empty (linkRegs rChain r_A)) bs)
      (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
      ((![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := by
  set L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
  obtain ⟨hB, hS, hI, hIE, hHE, hHP, hHPE, hDE, hDD, hLCD, hCD, hCDE⟩ :
      ki2Base subNumCallers ≤ L.bootPC ∧ ki2Base subNumCallers ≤ L.subBasePC ∧
      ki2Base subNumCallers ≤ L.initPC ∧ ki2Base subNumCallers ≤ L.initExitPC ∧
      ki2Base subNumCallers ≤ L.handlePreEntryPC ∧ ki2Base subNumCallers ≤ L.handlePrePC ∧
      ki2Base subNumCallers ≤ L.handlePreExitPC ∧ ki2Base subNumCallers ≤ L.doneEntryPC ∧
      ki2Base subNumCallers ≤ L.doneDefaultPC ∧ ki2Base subNumCallers ≤ L.loadCDPC ∧
      ki2Base subNumCallers ≤ L.chDonePC ∧ ki2Base subNumCallers ≤ L.chDoneExitPC := by
    dsimp only [L]; omega
  refine kiClose2Prefix_queryBound subCodeLen subNumCallers L.subBasePC
    (relocCallDispPC2 L.initPC R.initP) (relocCallDispPC2 L.handlePrePC R.handlePreP)
    (relocCallDispPC2 L.chDonePC R.chDoneP) subMkRets hRetLen hRetBounds _ qPrimR cExec T hw cls
    _ bs hS
    (le_trans hI (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.initPC R.initP).1)
    (le_trans hHP (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePrePC R.handlePreP).1)
    (le_trans hCD (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.chDonePC R.chDoneP).1)
    fun hT1 hTgtAb hTgtMid hTgtRCall => ?_
  have pSB : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have hGe : ∀ {x}, ki2Base subNumCallers ≤ x → ∀ t, x ≤ t → _ :=
    fun hx _ ht => hT1 _ (le_trans hx ht)
  simp only [kiClose2Tail1, progAllowed_append_iff]
  exact ⟨kiCloseBoot1Code_progAllowed w j (ki2Boot1Pairs qFuel₁ cnt0 cnt1 qPrimR) L.initPC L.bootPC
      (fun kv hkv => by
        simp only [ki2Boot1Pairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl <;> exact not_isProtectedCapReg_fR _)
      (hT1 _ hI) (fun t h1 _ => hGe hB t h1),
    hSubAllow L.subBasePC L.handlePreEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0) L.abortPC
      (hT1 _ hHE) (hT1 _ hDE) hTgtMid hTgtAb (hGe hS),
    kiClose_reloc_allow j hr₀ L.initPC L.rCallPC L.initExitPC L.abortPC _ R.initP
      hT1 hTgtRCall hTgtAb hI hIE,
    by simp [ProgAllowed, InstrAllowed]; exact hT1 _ (le_trans hS (Nat.le_add_right _ _)),
    kiCloseHandleEntry_progAllowed w slotWords j L.handlePreEntryPC L.doneDefaultPC L.abortPC
      (hT1 _ hDD) hTgtAb (fun t h1 _ => hGe hHE t h1),
    kiClose_reloc_allow j hr₀ L.handlePrePC L.rCallPC L.handlePreExitPC L.abortPC _ R.handlePreP
      hT1 hTgtRCall hTgtAb hHP hHPE,
    ki2PreExitCode_progAllowed w slotWords n L.abortPC (L.subBasePC + subQRetOff) L.handlePreExitPC
      hTgtAb (hT1 _ (le_trans hS (Nat.le_add_right _ _))) (fun t h1 _ => hGe hHPE t h1),
    extractBoolBitCode_progAllowed (sBit j) L.doneEntryPC (by simp [pSB])
      (hT1 _ (le_trans hDE (Nat.le_add_right _ _))),
    by simp [ProgAllowed, InstrAllowed]; exact hT1 _ hLCD,
    by simp [ProgAllowed, InstrAllowed, pSB],
    loadBoolForStageCode_progAllowed w j,
    by simp [ProgAllowed, InstrAllowed, regKiSavePh, regBank,
      not_isProtectedCapReg_fR, not_isProtectedCapReg_sys],
    kiClose_reloc_allow j hr₀ L.chDonePC L.rCallPC L.chDoneExitPC L.abortPC _ R.chDoneP
      hT1 hTgtRCall hTgtAb hCD hCDE,
    by simp [ProgAllowed, InstrAllowed, regKiMode, not_isProtectedCapReg_fR]⟩

/-- Unconditional syntactic 2-class `IsQueryBoundP` for Stage-2 `kiClose2Prog2` from any
`RAMSnapshot`. -/
theorem kiClose2Prog2_queryBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r_A w slotWords : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubAllow : ∀ {tgtOK : ℕ → Prop} (b q h m f : ℕ), tgtOK q → tgtOK h → tgtOK m → tgtOK f →
      (∀ t, b ≤ t → tgtOK t) →
      ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (subMkCode b q h m f))
    (n qFuel₂ qPrimR cExec T : ℕ) (hw : 1 ≤ w) (cls : Fin 2)
    (snap : RAMSnapshot (linkRegs rChain r_A)) (bs : List Bool) :
    IsQueryBoundP
      (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none
        (kiClose2Prog2 w slotWords j R hr₀ subCodeLen subQRetOff subNumCallers
          subMkCode subMkRets n qFuel₂ qPrimR cExec) T snap bs)
      (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
      ((![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := by
  set L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
  obtain ⟨hB, hR, hRE, hS, hHE, hHP, hHPE, hDE, hDD, hLF, hF, hFE⟩ :
      ki2Base subNumCallers ≤ L.bootPC ∧ ki2Base subNumCallers ≤ L.resumePC ∧
      ki2Base subNumCallers ≤ L.resumeExitPC ∧ ki2Base subNumCallers ≤ L.subBasePC ∧
      ki2Base subNumCallers ≤ L.handlePostEntryPC ∧ ki2Base subNumCallers ≤ L.handlePostPC ∧
      ki2Base subNumCallers ≤ L.handlePostExitPC ∧ ki2Base subNumCallers ≤ L.doneEntryPC ∧
      ki2Base subNumCallers ≤ L.doneDefaultPC ∧ ki2Base subNumCallers ≤ L.loadFinPC ∧
      ki2Base subNumCallers ≤ L.finPC ∧ ki2Base subNumCallers ≤ L.finExitPC := by
    dsimp only [L]; omega
  refine kiClose2Prefix_queryBound subCodeLen subNumCallers L.subBasePC
    (relocCallDispPC2 L.resumePC R.resumeP) (relocCallDispPC2 L.handlePostPC R.handlePostP)
    (relocCallDispPC2 L.finPC R.finishP) subMkRets hRetLen hRetBounds _ qPrimR cExec T hw cls
    snap bs hS
    (le_trans hR (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.resumePC R.resumeP).1)
    (le_trans hHP (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePostPC R.handlePostP).1)
    (le_trans hF (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.finPC R.finishP).1)
    fun hT1 hTgtAb hTgtMid hTgtRCall => ?_
  have pSB : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
  have hGe : ∀ {x}, ki2Base subNumCallers ≤ x → ∀ t, x ≤ t → _ :=
    fun hx _ ht => hT1 _ (le_trans hx ht)
  have hRetChk : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum)
        [8, 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 36])
      [.const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC,
       .jump (L.subBasePC + subQRetOff)] := by
    simp [ProgAllowed, InstrAllowed, regTmp1, not_isProtectedCapReg_sys]
    exact ⟨hTgtAb, hT1 _ (le_trans hS (Nat.le_add_right _ _))⟩
  simp only [kiClose2Tail2, progAllowed_append_iff]
  exact ⟨ki2Boot2Code_progAllowed w slotWords j qFuel₂ L.loadFinPC L.abortPC L.bootPC
      (hT1 _ hLF) hTgtAb (fun t h1 _ => hGe hB t h1),
    kiClose_reloc_allow j hr₀ L.resumePC L.rCallPC L.resumeExitPC L.abortPC _ R.resumeP
      hT1 hTgtRCall hTgtAb hR hRE,
    hRetChk,
    hSubAllow L.subBasePC L.handlePostEntryPC L.doneEntryPC (hubStripFalseEntryPC L.afterD0)
      L.abortPC (hT1 _ hHE) (hT1 _ hDE) hTgtMid hTgtAb (hGe hS),
    kiCloseHandleEntry_progAllowed w slotWords j L.handlePostEntryPC L.doneDefaultPC L.abortPC
      (hT1 _ hDD) hTgtAb (fun t h1 _ => hGe hHE t h1),
    kiClose_reloc_allow j hr₀ L.handlePostPC L.rCallPC L.handlePostExitPC L.abortPC _ R.handlePostP
      hT1 hTgtRCall hTgtAb hHP hHPE,
    hRetChk,
    extractBoolBitCode_progAllowed (sBit j) L.doneEntryPC (by simp [pSB])
      (hT1 _ (le_trans hDE (Nat.le_add_right _ _))),
    by simp [ProgAllowed, InstrAllowed]; exact hT1 _ hLF,
    by simp [ProgAllowed, InstrAllowed, pSB],
    ki2LoadFinCode_progAllowed w slotWords j L.loadFinPC (fun t h1 _ => hGe hLF t h1),
    kiClose_reloc_allow j hr₀ L.finPC L.rCallPC L.finExitPC L.abortPC _ R.finishP
      hT1 hTgtRCall hTgtAb hF hFE,
    by simp [ProgAllowed, InstrAllowed]⟩

private theorem kiClose2Prefix_length {r_A : ℕ}
    (w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers) :
    (kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec
        subMkRets).length =
      552 + 2 * subNumCallers := by
  have hDispLen : queryDispatchLen .twoSum = 13 := rfl
  simp only [kiClose2Prefix, List.length_append, constBootHeader_length, queryDispatchCode_length,
    hDispLen, primHubTailCode_length, hRetLen, ki2RouterCode_length, fastShiftLeft1Code_length,
    fastShiftRight1Code_length, kiAbortCode_length, List.length_cons, List.length_nil]
  omega

private theorem kiClose2_ramProgramBits_of_tail {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) (subCodeLen subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ)
    (subMkRets : ℕ → List ℕ) (tail : KiProg r_A) (tailBitsBound : ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubCLen : subNumCallers < 2 ^ 64) (hSubEnd : subBasePC + subCodeLen < immCapC)
    (ht0 : t0 < immCapC) (ht1 : t1 < immCapC) (ht2 : t2 < immCapC)
    (hBoot : ki2Base subNumCallers + 34 < immCapC)
    (hTailBits : (tail.map ramInstrBits).sum ≤ tailBitsBound)
    (hTotalLen : 552 + 2 * subNumCallers + tail.length < 2 ^ 195) :
    ramProgramBits (kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2
        qPrimR cExec subMkRets ++ tail) ≤
      natFieldBits r_A + 500 * (552 + 2 * subNumCallers) + tailBitsBound + 450 := by
  have hw192 := G_geom.hw_hi
  obtain ⟨_, _, _, hBuf1Lt, hBuf2Lt, _, _, _⟩ := ki_geom_immCapC G_geom j
  have hBoot' := hBoot; unfold ki2Base at hBoot'
  have hSmall : ProgSmallC (kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC
      t0 t1 t2 qPrimR cExec subMkRets) := by
    simp only [kiClose2Prefix, progSmallC_append_iff]
    exact ⟨constBootHeader_progSmallC hw192,
      by simp [ProgSmallC, InstrSmallC, regSmall_sys,
        show w < immCapC by unfold immCapC; omega, hBoot],
      queryDispatchCode_progSmallC (w := w) (n_q := 2 ^ w - 1) .twoSum regALen regOutLen _ 8
        hw192 (regSmall_sys _) (regSmall_sys _) (by omega) (by unfold immCapC; decide),
      primHubTailCode_progSmallC hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 _
        (subMkRets subBasePC) _ hBuf1Lt hBuf2Lt (by unfold immCapC; decide) (by omega) (by omega)
        (by rw [hRetLen]; exact hSubCLen)
        (fun t ht => lt_of_le_of_lt (hRetBounds subBasePC t ht).2 hSubEnd),
      ki2RouterCode_progSmallC (by omega),
      fastShiftLeft1Code_progSmallC hBuf1Lt (by omega),
      by simp [ProgSmallC, InstrSmallC, regSmall_sys, hBuf1Lt, hBuf2Lt],
      queryDispatchCode_progSmallC (w := w) (n_q := 2 ^ w - 1) .twoSum regALen regOutLen _ _
        hw192 (regSmall_sys _) (regSmall_sys _) (by omega) (by omega),
      fastShiftRight1Code_progSmallC hBuf2Lt (by omega),
      by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, ht0, ht1, ht2],
      kiAbortCode_progSmallC G_geom (kiClose_immCapC_lt_small (by decide : 1 ≤ 8))⟩
  have hPrefB : ((kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2
        qPrimR cExec subMkRets).map ramInstrBits).sum ≤
      500 * (552 + 2 * subNumCallers) := by
    simpa only [kiClose2Prefix_length w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec
      subMkRets hRetLen] using ramInstrBits_sum_le_of_progSmallC hSmall
  have hSum := kiClose_bits_append hPrefB hTailBits
  have hLenB := le_trans (natFieldBits_le_of_lt_pow (k := 195)
    (n := (kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec
        subMkRets ++ tail).length) (by
      rw [List.length_append, kiClose2Prefix_length w slotWords subNumCallers subBasePC t0 t1 t2
        qPrimR cExec subMkRets hRetLen]
      exact hTotalLen)) (by decide : 2 * 195 + 2 ≤ 392)
  have hRegB := natFieldBits_linkRegs_rChain_le r_A
  unfold ramProgramBits; omega

/-- Combined tight linear description-size bound for `(kiClose2Prog1, kiClose2Prog2)` + `2`
default bits. -/
theorem kiClose2Prog12_ramProgramBits_le {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subEntryOff subQRetOff subNumCallers subInstrBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (hSubEntry : subEntryOff ≤ subCodeLen) (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC, basePC + subCodeLen + 10 < immCapC →
      qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
      ((subMkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤
        subInstrBitsBound)
    {n qFuel₁ qFuel₂ cnt0 cnt1 qPrimR cExec : ℕ}
    (hn : n < immCapC) (hQF1 : qFuel₁ < immCapC) (hQF2 : qFuel₂ < immCapC)
    (hC0 : cnt0 < immCapC) (hC1 : cnt1 < immCapC) (hQP : qPrimR < immCapC)
    (hSubCLen : subNumCallers < 2 ^ 64)
    (hEnd1 : 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82 +
      queryDispatchLen .twoSum + 113 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
      stageUnitLen2 r_A j hr₀ R.handlePreP + 127 + stageUnitLen2 r_A j hr₀ R.chDoneP + 20 <
        immCapC)
    (hEnd2 : 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 82 +
      queryDispatchLen .twoSum + 130 + stageUnitLen2 r_A j hr₀ R.resumeP + 3 + subCodeLen + 54 +
      stageUnitLen2 r_A j hr₀ R.handlePostP + 98 + stageUnitLen2 r_A j hr₀ R.finishP + 20 <
        immCapC) :
    ramProgramBits (kiClose2Prog1 (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff
      subQRetOff subNumCallers subMkCode subMkRets n qFuel₁ cnt0 cnt1 qPrimR cExec) +
    ramProgramBits (kiClose2Prog2 (r_A := r_A) w slotWords j R hr₀ subCodeLen subQRetOff
      subNumCallers subMkCode subMkRets n qFuel₂ qPrimR cExec) + 2 ≤
      2 * natFieldBits r_A + 2 * subInstrBitsBound + relocTransducer2BitsTight R +
        2000 * subNumCallers + 900000 := by
  obtain ⟨_, hBankLt, _⟩ := ki_geom_immCapC G_geom j
  have hDispLen : queryDispatchLen .twoSum = 13 := rfl
  have hGlue : ∀ (p : KiProg r_A) {k : ℕ},
      ProgSmallC p → p.length = k → (p.map ramInstrBits).sum ≤ 500 * k :=
    fun _ {_} hS hL => by simpa only [hL] using ramInstrBits_sum_le_of_progSmallC hS
  have hB1 : ramProgramBits (kiClose2Prog1 (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff
      subQRetOff subNumCallers subMkCode subMkRets n qFuel₁ cnt0 cnt1 qPrimR cExec) ≤
      natFieldBits r_A + subInstrBitsBound +
        (relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handlePreP +
          relocPhaseBitsTight R.chDoneP) + 1000 * subNumCallers + 440000 := by
    let L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
    have hEnd : L.chDoneExitPC + 20 < immCapC := by
      clear * - hEnd1; dsimp only [L, ki2Base]; omega
    have hSm : ∀ x, x ≤ L.chDoneExitPC + 10 → x < immCapC := fun _ hx => by
      clear * - hx hEnd; omega
    obtain ⟨hRc, hAb, hBt, hSub, hSE, hSQ, hIn, hIE, hHE, hHP, hHPE, hHPE83, hDE, hDD, hLCD,
        hCD, hCDE⟩ :
        L.rCallPC < immCapC ∧ L.abortPC < immCapC ∧ L.bootPC + 25 < immCapC ∧
        L.subBasePC + subCodeLen + 10 < immCapC ∧ L.subBasePC + subEntryOff < immCapC ∧
        L.subBasePC + subQRetOff < immCapC ∧ L.initPC < immCapC ∧ L.initExitPC < immCapC ∧
        L.handlePreEntryPC + 54 < immCapC ∧ L.handlePrePC < immCapC ∧
        L.handlePreExitPC < immCapC ∧ L.handlePreExitPC + 83 < immCapC ∧
        L.doneEntryPC + 6 < immCapC ∧ L.doneDefaultPC < immCapC ∧ L.loadCDPC < immCapC ∧
        L.chDonePC < immCapC ∧ L.chDoneExitPC < immCapC := by
      clear * - hEnd hSubEntry hSubQRet; dsimp only [L, ki2Base] at hEnd ⊢; omega
    have hMid : hubStripFalseEntryPC L.afterD0 < immCapC :=
      hSm _ (by clear * -; unfold hubStripFalseEntryPC; dsimp only [L, ki2Base]; omega)
    have hTailBits : ((kiClose2Tail1 (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff
        subQRetOff subNumCallers subMkCode n qFuel₁ cnt0 cnt1 qPrimR).map ramInstrBits).sum ≤
        500 * 178 + subInstrBitsBound + relocPhaseBitsTight R.initP +
          relocPhaseBitsTight R.handlePreP + relocPhaseBitsTight R.chDoneP := by
      simp only [kiClose2Tail1, List.map_append, List.sum_append]
      have b1 := hGlue _ (kiCloseBoot1Code_progSmallC G_geom j
        (ki2Boot1Pairs qFuel₁ cnt0 cnt1 qPrimR)
        (fun kv hkv => by
          simp only [ki2Boot1Pairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨regSmall_fR_chain _, hQF1⟩
          · exact ⟨regSmall_fR_chain _, hC0⟩
          · exact ⟨regSmall_fR_chain _, hC1⟩
          · exact ⟨regSmall_fR_chain _, hQP⟩
          · exact ⟨regSmall_fR_chain _, kiClose_immCapC_lt_small (by decide : 2 ≤ 8)⟩)
        hIn (by simpa [ki2Boot1Pairs_length] using hBt))
        (by rw [kiCloseBoot1Code_length, ki2Boot1Pairs_length])
      have b2 := hSubBits L.subBasePC L.handlePreEntryPC L.doneEntryPC
        (hubStripFalseEntryPC L.afterD0) L.abortPC hSub (by clear * - hHE; omega)
        (by clear * - hDE; omega) hMid hAb
      have b3 := kiClose_reloc_bits (r_A := r_A) (hr₀ := hr₀) G_geom j L.initPC L.rCallPC
        L.initExitPC L.abortPC R.initP hIE hRc hIE hAb
      have b4 := hGlue [.jump (L.subBasePC + subEntryOff)] (k := 1)
        (by simp [ProgSmallC, InstrSmallC, hSE]) rfl
      have b5 := kiCloseHandleEntry_bits (r_A := r_A) j G_geom L.handlePreEntryPC L.doneDefaultPC
        L.abortPC hDD hAb hHE
      have b6 := kiClose_reloc_bits (r_A := r_A) (hr₀ := hr₀) G_geom j L.handlePrePC L.rCallPC
        L.handlePreExitPC L.abortPC R.handlePreP hHPE hRc hHPE hAb
      have b7 := hGlue _ (ki2PreExitCode_progSmallC (subQRetPC := L.subBasePC + subQRetOff)
        (basePC := L.handlePreExitPC) G_geom hn hAb hSQ hHPE83) (ki2PreExitCode_length ..)
      have b8 := hGlue _ (extractBoolBitCode_progSmallC (sBit j) L.doneEntryPC
        (regSmall_fR_chain _) hDE) (extractBoolBitCode_length ..)
      have b9 := hGlue [.jump L.loadCDPC] (k := 1) (by simp [ProgSmallC, InstrSmallC, hLCD]) rfl
      have b10 := hGlue [.const (sBit j) 0] (k := 1)
        (by simp [ProgSmallC, InstrSmallC, sBit, regSmall_fR_chain,
          kiClose_immCapC_lt_small (by decide : 0 ≤ 8)]) rfl
      have b11 := hGlue _ (loadBoolForStageCode_progSmallC j G_geom) (loadBoolForStageCode_length ..)
      have b12 := hGlue [.const regBank (stageBank w j), .const regKiSavePh 2] (k := 2)
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hBankLt,
          kiClose_immCapC_lt_small (by decide : 2 ≤ 8)]) rfl
      have b13 := kiClose_reloc_bits (r_A := r_A) (hr₀ := hr₀) G_geom j L.chDonePC L.rCallPC
        L.chDoneExitPC L.abortPC R.chDoneP hCDE hRc hCDE hAb
      have b14 := hGlue [.const regKiMode 0, .halt regAPtr regALen] (k := 2)
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiMode,
          kiClose_immCapC_lt_small (by decide : 0 ≤ 8)]) rfl
      linarith only [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    have hTailLen : (kiClose2Tail1 (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff
        subQRetOff subNumCallers subMkCode n qFuel₁ cnt0 cnt1 qPrimR).length =
        178 + subCodeLen + stageUnitLen2 r_A j hr₀ R.initP +
          stageUnitLen2 r_A j hr₀ R.handlePreP + stageUnitLen2 r_A j hr₀ R.chDoneP := by
      simp only [kiClose2Tail1, List.length_append, kiCloseBoot1Code_length, ki2Boot1Pairs_length,
        hSubLen, relocCallUnit2_regBank_length j hr₀, kiCloseHandleEntry_length,
        ki2PreExitCode_length, extractBoolBitCode_length, loadBoolForStageCode_length,
        List.length_cons, List.length_nil]
      omega
    have hMain := kiClose2_ramProgramBits_of_tail j G_geom subCodeLen subNumCallers L.subBasePC
      (relocCallDispPC2 L.initPC R.initP) (relocCallDispPC2 L.handlePrePC R.handlePreP)
      (relocCallDispPC2 L.chDonePC R.chDoneP) qPrimR cExec subMkRets _ _ hRetLen hRetBounds
      hSubCLen (by clear * - hSub; omega)
      (lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.initPC R.initP).2 hIE)
      (lt_of_le_of_lt
        (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePrePC R.handlePreP).2 hHPE)
      (lt_of_le_of_lt
        (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.chDonePC R.chDoneP).2 hCDE)
      (by clear * - hBt; dsimp only [L] at hBt; omega) hTailBits
      (by clear * - hTailLen hEnd1 hDispLen
          rw [hTailLen]; unfold immCapC at hEnd1; rw [hDispLen] at hEnd1; omega)
    exact le_trans hMain (by clear * -; omega)
  have hB2 : ramProgramBits (kiClose2Prog2 (r_A := r_A) w slotWords j R hr₀ subCodeLen subQRetOff
      subNumCallers subMkCode subMkRets n qFuel₂ qPrimR cExec) ≤
      natFieldBits r_A + subInstrBitsBound +
        (relocPhaseBitsTight R.resumeP + relocPhaseBitsTight R.handlePostP +
          relocPhaseBitsTight R.finishP) + 1000 * subNumCallers + 455000 := by
    let L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
    have hEnd : L.finExitPC + 20 < immCapC := by
      clear * - hEnd2; dsimp only [L, ki2Base]; omega
    obtain ⟨hRc, hAb, hBt, hRes, hRE, hSub, hSQ, hHE, hHP, hHPE, hDE, hDD, hLF, hLF42, hFn, hFE⟩ :
        L.rCallPC < immCapC ∧ L.abortPC < immCapC ∧ L.bootPC + 43 < immCapC ∧
        L.resumePC < immCapC ∧ L.resumeExitPC < immCapC ∧ L.subBasePC + subCodeLen + 10 < immCapC ∧
        L.subBasePC + subQRetOff < immCapC ∧ L.handlePostEntryPC + 54 < immCapC ∧
        L.handlePostPC < immCapC ∧ L.handlePostExitPC < immCapC ∧ L.doneEntryPC + 6 < immCapC ∧
        L.doneDefaultPC < immCapC ∧ L.loadFinPC < immCapC ∧ L.loadFinPC + 42 < immCapC ∧
        L.finPC < immCapC ∧ L.finExitPC < immCapC := by
      clear * - hEnd hSubQRet; dsimp only [L, ki2Base] at hEnd ⊢; omega
    have hMid : hubStripFalseEntryPC L.afterD0 < immCapC := by
      clear * - hEnd; unfold hubStripFalseEntryPC; dsimp only [L, ki2Base] at hEnd ⊢; omega
    have hResExB : (([.const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC,
        .jump (L.subBasePC + subQRetOff)] : KiProg r_A).map ramInstrBits).sum ≤ 500 * 3 :=
      hGlue _ (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hn, hAb, hSQ]) rfl
    have hTailBits : ((kiClose2Tail2 (r_A := r_A) w slotWords j R hr₀ subCodeLen subQRetOff
        subNumCallers subMkCode n qFuel₂).map ramInstrBits).sum ≤
        500 * 153 + subInstrBitsBound + relocPhaseBitsTight R.resumeP +
          relocPhaseBitsTight R.handlePostP + relocPhaseBitsTight R.finishP := by
      simp only [kiClose2Tail2, List.map_append, List.sum_append]
      have b1 := hGlue _ (ki2Boot2Code_progSmallC (loadFinPC := L.loadFinPC) (bootPC := L.bootPC)
        G_geom j hQF2 hLF hAb hBt) (ki2Boot2Code_length ..)
      have b2 := kiClose_reloc_bits (r_A := r_A) (hr₀ := hr₀) G_geom j L.resumePC L.rCallPC
        L.resumeExitPC L.abortPC R.resumeP hRE hRc hRE hAb
      have b4 := hSubBits L.subBasePC L.handlePostEntryPC L.doneEntryPC
        (hubStripFalseEntryPC L.afterD0) L.abortPC hSub (by clear * - hHE; omega)
        (by clear * - hDE; omega) hMid hAb
      have b5 := kiCloseHandleEntry_bits (r_A := r_A) j G_geom L.handlePostEntryPC L.doneDefaultPC
        L.abortPC hDD hAb hHE
      have b6 := kiClose_reloc_bits (r_A := r_A) (hr₀ := hr₀) G_geom j L.handlePostPC L.rCallPC
        L.handlePostExitPC L.abortPC R.handlePostP hHPE hRc hHPE hAb
      have b8 := hGlue _ (extractBoolBitCode_progSmallC (sBit j) L.doneEntryPC
        (regSmall_fR_chain _) hDE) (extractBoolBitCode_length ..)
      have b9 := hGlue [.jump L.loadFinPC] (k := 1) (by simp [ProgSmallC, InstrSmallC, hLF]) rfl
      have b10 := hGlue [.const (sBit j) 0] (k := 1)
        (by simp [ProgSmallC, InstrSmallC, sBit, regSmall_fR_chain,
          kiClose_immCapC_lt_small (by decide : 0 ≤ 8)]) rfl
      have b11 := hGlue _ (ki2LoadFinCode_progSmallC (basePC := L.loadFinPC) G_geom j hLF42)
        (ki2LoadFinCode_length ..)
      have b12 := kiClose_reloc_bits (r_A := r_A) (hr₀ := hr₀) G_geom j L.finPC L.rCallPC
        L.finExitPC L.abortPC R.finishP hFE hRc hFE hAb
      have b13 := hGlue [.halt regAPtr regALen] (k := 1)
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys]) rfl
      linarith only [hResExB, b1, b2, b4, b5, b6, b8, b9, b10, b11, b12, b13]
    have hTailLen : (kiClose2Tail2 (r_A := r_A) w slotWords j R hr₀ subCodeLen subQRetOff
        subNumCallers subMkCode n qFuel₂).length =
        153 + subCodeLen + stageUnitLen2 r_A j hr₀ R.resumeP +
          stageUnitLen2 r_A j hr₀ R.handlePostP + stageUnitLen2 r_A j hr₀ R.finishP := by
      simp only [kiClose2Tail2, List.length_append, ki2Boot2Code_length,
        relocCallUnit2_regBank_length j hr₀, hSubLen, kiCloseHandleEntry_length,
        extractBoolBitCode_length, ki2LoadFinCode_length, List.length_cons, List.length_nil]
      omega
    have hMain := kiClose2_ramProgramBits_of_tail j G_geom subCodeLen subNumCallers L.subBasePC
      (relocCallDispPC2 L.resumePC R.resumeP) (relocCallDispPC2 L.handlePostPC R.handlePostP)
      (relocCallDispPC2 L.finPC R.finishP) qPrimR cExec subMkRets _ _ hRetLen hRetBounds hSubCLen
      (by clear * - hSub; omega)
      (lt_of_le_of_lt
        (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.resumePC R.resumeP).2 hRE)
      (lt_of_le_of_lt
        (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePostPC R.handlePostP).2 hHPE)
      (lt_of_le_of_lt
        (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.finPC R.finishP).2 hFE)
      (by clear * - hBt; dsimp only [L] at hBt; omega) hTailBits
      (by clear * - hTailLen hEnd2 hDispLen
          rw [hTailLen]; unfold immCapC at hEnd2; rw [hDispLen] at hEnd2; omega)
    exact le_trans hMain (by clear * -; omega)
  clear * - hB1 hB2; unfold relocTransducer2BitsTight; omega

/-- Bundled `ProgAt` segments for the shared `kiClose2Prefix`. -/
structure KiClose2PrefSegs {r_A : ℕ} (p : KiProg r_A)
    (w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ)
    (subMkRets : ℕ → List ℕ) : Prop where
  bootHdr : ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec 0 0)
  seg0 : ProgAt p 6 [.const regW w, .jump (ki2Base subNumCallers + 34)]
  d0 : ProgAt p 8
    (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen (ki2Base subNumCallers + 30) 8)
  hub : ProgAt p (8 + queryDispatchLen .twoSum)
    (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 (8 + queryDispatchLen .twoSum)
      (subMkRets subBasePC) (ki2Base subNumCallers + 30))
  rtr : ProgAt p (8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers))
    (ki2RouterCode (ki2Base subNumCallers + 30))
  shl : ProgAt p (8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 2)
    (fastShiftLeft1Code (hubBuf1Addr w)
      (8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 2))
  prep1 : ProgAt p (8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 2 + 32)
    [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)]
  d1 : ProgAt p (8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 36)
    (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen (ki2Base subNumCallers + 30)
      (8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 36))
  shr : ProgAt p (ki2Base subNumCallers)
    (fastShiftRight1Code (hubBuf2Addr w) (ki2Base subNumCallers))
  phRet : ProgAt p (ki2Base subNumCallers + 27)
    [.branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1, .jump t2]
  ab : ProgAt p (ki2Base subNumCallers + 30) (kiAbortCode w slotWords 1)

private theorem kiClose2Prefix_segments {r_A w slotWords : ℕ}
    (subNumCallers subBasePC t0 t1 t2 qPrimR cExec : ℕ) (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers) (restSeg : KiProg r_A) :
    let p := kiClose2Prefix (r_A := r_A) w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec
      subMkRets ++ restSeg
    KiClose2PrefSegs p w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR cExec subMkRets ∧
    ProgAt p (ki2Base subNumCallers + 34) restSeg := by
  intro p
  obtain ⟨hPref, hRest0⟩ := ProgAt.split_append
    (show ProgAt p 0 _ from fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi])
  have hDispLen : queryDispatchLen .twoSum = 13 := rfl
  have hRest : ProgAt p (ki2Base subNumCallers + 34) restSeg := by
    rwa [Nat.zero_add, kiClose2Prefix_length w slotWords subNumCallers subBasePC t0 t1 t2 qPrimR
        cExec subMkRets hRetLen,
      show 552 + 2 * subNumCallers = ki2Base subNumCallers + 34 by
        dsimp [ki2Base]; rw [hDispLen]; omega] at hRest0
  obtain ⟨hBoot, r0⟩ := progAt_step (b := 6) hPref (by simp only [constBootHeader_length])
  obtain ⟨hSeg0, r1⟩ := progAt_step (b := 8) r0 (by simp only [List.length_cons, List.length_nil])
  obtain ⟨hD0, r2⟩ := progAt_step (b := 8 + queryDispatchLen .twoSum) r1
    (by simp only [queryDispatchCode_length])
  obtain ⟨hHub, r3⟩ := progAt_step (b := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers))
    r2 (by simp only [primHubTailCode_length, hRetLen])
  obtain ⟨hRtr, r4⟩ := progAt_step
    (b := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 2) r3
    (by simp only [ki2RouterCode_length])
  obtain ⟨hShl, r5⟩ := progAt_step
    (b := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 2 + 32) r4
    (by simp only [fastShiftLeft1Code_length])
  obtain ⟨hPrep1, r6⟩ := progAt_step
    (b := 8 + queryDispatchLen .twoSum + (448 + 2 * subNumCallers) + 36) r5
    (by simp only [List.length_cons, List.length_nil])
  obtain ⟨hD1, r7⟩ := progAt_step (b := ki2Base subNumCallers) r6
    (by simp only [queryDispatchCode_length, ki2Base])
  obtain ⟨hShr, r8⟩ := progAt_step (b := ki2Base subNumCallers + 27) r7
    (by simp only [fastShiftRight1Code_length])
  obtain ⟨hPh, hAb⟩ := progAt_step (b := ki2Base subNumCallers + 30) r8
    (by simp only [List.length_cons, List.length_nil])
  exact ⟨⟨hBoot, hSeg0, hD0, hHub, hRtr, hShl, hPrep1, hD1, hShr, hPh, hAb⟩, hRest⟩

/-- Segment extraction (`ProgAt`) for every component of Stage-1 `kiClose2Prog1`. -/
theorem kiClose2Prog1_segments {r_A w slotWords : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (n qFuel₁ cnt0 cnt1 qPrimR cExec : ℕ) :
    let L : KiClose2Layout1 r_A w j R hr₀ subCodeLen subNumCallers := {}
    let p := kiClose2Prog1 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode subMkRets n qFuel₁ cnt0 cnt1 qPrimR cExec
    KiClose2PrefSegs p w slotWords subNumCallers L.subBasePC
      (relocCallDispPC2 L.initPC R.initP) (relocCallDispPC2 L.handlePrePC R.handlePreP)
      (relocCallDispPC2 L.chDonePC R.chDoneP) qPrimR cExec subMkRets ∧
    ProgAt p L.bootPC
      (kiCloseBoot1Code w j (ki2Boot1Pairs qFuel₁ cnt0 cnt1 qPrimR) L.initPC L.bootPC) ∧
    ProgAt p L.subBasePC (subMkCode L.subBasePC L.handlePreEntryPC L.doneEntryPC
      (hubStripFalseEntryPC L.afterD0) L.abortPC) ∧
    ProgAt p L.initPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.initPC L.rCallPC L.initExitPC L.abortPC R.initP) ∧
    ProgAt p L.initExitPC [.jump (L.subBasePC + subEntryOff)] ∧
    ProgAt p L.handlePreEntryPC
      (kiCloseHandleEntry w slotWords j L.handlePreEntryPC L.doneDefaultPC L.abortPC) ∧
    ProgAt p L.handlePrePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.handlePrePC L.rCallPC L.handlePreExitPC L.abortPC R.handlePreP) ∧
    ProgAt p L.handlePreExitPC
      (ki2PreExitCode w slotWords n L.abortPC (L.subBasePC + subQRetOff) L.handlePreExitPC) ∧
    ProgAt p L.doneEntryPC (extractBoolBitCode (sBit j) L.doneEntryPC) ∧
    ProgAt p (L.doneEntryPC + 5) [.jump L.loadCDPC] ∧
    ProgAt p L.doneDefaultPC [.const (sBit j) 0] ∧
    ProgAt p L.loadCDPC (loadBoolForStageCode w j) ∧
    ProgAt p (L.loadCDPC + 4) [.const regBank (stageBank w j), .const regKiSavePh 2] ∧
    ProgAt p L.chDonePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.chDonePC L.rCallPC L.chDoneExitPC L.abortPC R.chDoneP) ∧
    ProgAt p L.chDoneExitPC [.const regKiMode 0, .halt regAPtr regALen] := by
  intro L p
  obtain ⟨hPref, r0⟩ := kiClose2Prefix_segments (r_A := r_A) (w := w) (slotWords := slotWords)
    subNumCallers L.subBasePC (relocCallDispPC2 L.initPC R.initP)
    (relocCallDispPC2 L.handlePrePC R.handlePreP) (relocCallDispPC2 L.chDonePC R.chDoneP)
    qPrimR cExec subMkRets hRetLen
    (kiClose2Tail1 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
      n qFuel₁ cnt0 cnt1 qPrimR)
  obtain ⟨hB1, r1⟩ := progAt_step (b := L.subBasePC) r0
    (by rw [kiCloseBoot1Code_length, ki2Boot1Pairs_length])
  obtain ⟨hSub, r2⟩ := progAt_step (b := L.initPC) r1 (by rw [hSubLen])
  obtain ⟨hUInit, r3⟩ := progAt_step (b := L.initExitPC) r2
    (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hIEx, r4⟩ := progAt_step (b := L.handlePreEntryPC) r3
    (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hHEnt, r5⟩ := progAt_step (b := L.handlePrePC) r4 (by rw [kiCloseHandleEntry_length])
  obtain ⟨hUPre, r6⟩ := progAt_step (b := L.handlePreExitPC) r5
    (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hPreEx, r7⟩ := progAt_step (b := L.doneEntryPC) r6 (by rw [ki2PreExitCode_length])
  obtain ⟨hDE1, r8⟩ := progAt_step (b := L.doneEntryPC + 5) r7 (by rw [extractBoolBitCode_length])
  obtain ⟨hDE2, r9⟩ := progAt_step (b := L.doneDefaultPC) r8
    (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hDDef, r10⟩ := progAt_step (b := L.loadCDPC) r9
    (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hLCD1, r11⟩ := progAt_step (b := L.loadCDPC + 4) r10 (by rw [loadBoolForStageCode_length])
  obtain ⟨hLCD2, r12⟩ := progAt_step (b := L.chDonePC) r11
    (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hUCD, hCDEx⟩ := progAt_step (b := L.chDoneExitPC) r12
    (by rw [relocCallUnit2_regBank_length j hr₀])
  exact ⟨hPref, hB1, hSub, hUInit, hIEx, hHEnt, hUPre, hPreEx, hDE1, hDE2, hDDef, hLCD1, hLCD2,
    hUCD, hCDEx⟩

/-- Segment extraction (`ProgAt`) for every component of Stage-2 `kiClose2Prog2`. -/
theorem kiClose2Prog2_segments {r_A w slotWords : ℕ} (j : Fin 8) (R : TwoStageRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (n qFuel₂ qPrimR cExec : ℕ) :
    let L : KiClose2Layout2 r_A w j R hr₀ subCodeLen subNumCallers := {}
    let p := kiClose2Prog2 w slotWords j R hr₀ subCodeLen subQRetOff subNumCallers
      subMkCode subMkRets n qFuel₂ qPrimR cExec
    KiClose2PrefSegs p w slotWords subNumCallers L.subBasePC
      (relocCallDispPC2 L.resumePC R.resumeP) (relocCallDispPC2 L.handlePostPC R.handlePostP)
      (relocCallDispPC2 L.finPC R.finishP) qPrimR cExec subMkRets ∧
    ProgAt p L.bootPC (ki2Boot2Code w slotWords j qFuel₂ L.loadFinPC L.abortPC L.bootPC) ∧
    ProgAt p L.resumePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.resumePC L.rCallPC L.resumeExitPC L.abortPC R.resumeP) ∧
    ProgAt p L.resumeExitPC [.const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC,
      .jump (L.subBasePC + subQRetOff)] ∧
    ProgAt p L.subBasePC (subMkCode L.subBasePC L.handlePostEntryPC L.doneEntryPC
      (hubStripFalseEntryPC L.afterD0) L.abortPC) ∧
    ProgAt p L.handlePostEntryPC
      (kiCloseHandleEntry w slotWords j L.handlePostEntryPC L.doneDefaultPC L.abortPC) ∧
    ProgAt p L.handlePostPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.handlePostPC L.rCallPC L.handlePostExitPC L.abortPC R.handlePostP) ∧
    ProgAt p L.handlePostExitPC [.const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC,
      .jump (L.subBasePC + subQRetOff)] ∧
    ProgAt p L.doneEntryPC (extractBoolBitCode (sBit j) L.doneEntryPC) ∧
    ProgAt p (L.doneEntryPC + 5) [.jump L.loadFinPC] ∧
    ProgAt p L.doneDefaultPC [.const (sBit j) 0] ∧
    ProgAt p L.loadFinPC (ki2LoadFinCode w slotWords j L.loadFinPC) ∧
    ProgAt p L.finPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP) ∧
    ProgAt p L.finExitPC [.halt regAPtr regALen] := by
  intro L p
  obtain ⟨hPref, r0⟩ := kiClose2Prefix_segments (r_A := r_A) (w := w) (slotWords := slotWords)
    subNumCallers L.subBasePC (relocCallDispPC2 L.resumePC R.resumeP)
    (relocCallDispPC2 L.handlePostPC R.handlePostP) (relocCallDispPC2 L.finPC R.finishP)
    qPrimR cExec subMkRets hRetLen
    (kiClose2Tail2 w slotWords j R hr₀ subCodeLen subQRetOff subNumCallers subMkCode n qFuel₂)
  obtain ⟨hB2, r1⟩ := progAt_step (b := L.resumePC) r0 (by rw [ki2Boot2Code_length])
  obtain ⟨hURes, r2⟩ := progAt_step (b := L.resumeExitPC) r1
    (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hResEx, r3⟩ := progAt_step (b := L.subBasePC) r2
    (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hSub, r4⟩ := progAt_step (b := L.handlePostEntryPC) r3 (by rw [hSubLen])
  obtain ⟨hHEnt, r5⟩ := progAt_step (b := L.handlePostPC) r4 (by rw [kiCloseHandleEntry_length])
  obtain ⟨hUPost, r6⟩ := progAt_step (b := L.handlePostExitPC) r5
    (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hPostEx, r7⟩ := progAt_step (b := L.doneEntryPC) r6
    (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hDE1, r8⟩ := progAt_step (b := L.doneEntryPC + 5) r7 (by rw [extractBoolBitCode_length])
  obtain ⟨hDE2, r9⟩ := progAt_step (b := L.doneDefaultPC) r8
    (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hDDef, r10⟩ := progAt_step (b := L.loadFinPC) r9
    (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hLFin, r11⟩ := progAt_step (b := L.finPC) r10 (by rw [ki2LoadFinCode_length])
  obtain ⟨hUFin, hFEx⟩ := progAt_step (b := L.finExitPC) r11
    (by rw [relocCallUnit2_regBank_length j hr₀])
  exact ⟨hPref, hB2, hURes, hResEx, hSub, hHEnt, hUPost, hPostEx, hDE1, hDE2, hDDef, hLFin, hUFin,
    hFEx⟩

end Programs

/-! ## §3. Semantic 2-Stage Abort Model & Honest Equivalence -/

section SemanticAbort

private abbrev Ki2Out (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (β : Type) :=
  KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) β

private abbrev ki2ResP := restrictAnsAt (spec := primSpec) primAnsBudget

private abbrev ki2EvalP {r : ℕ} (w : ℕ) (p : RAMProgram r) (T : ℕ) :=
  evalRAMPhase (spec := primSpec) w RAMMacros.none p T

@[expose] def ki2SrcCls (_ : primSpec.Domain) : Fin 4 := 0

@[expose] def ki2SimSrc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (pq : primSpec.Domain) :
    KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
      { a : primSpec.Range pq // ShortAnsAt primSpec primAnsBudget pq a } :=
  (fun a : { a : primSpec.Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (.inl pq) a } =>
    ⟨a.1, (shortAnsAt_sum_inl_iff primAnsBudget (sessPrimAnsBudget ℓ) pq a.1).1 a.2⟩) <$>
    (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      (.inr (.inl pq))) : OracleComp _ _)

private theorem ki2SimSrc_qb4 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type} (pq : primSpec.Domain)
    (K : { a : primSpec.Range pq // ShortAnsAt primSpec primAnsBudget pq a } → Ki2Out ℓ Pt β)
    (caps : Fin 4 → ℕ) (hPos : 0 < caps (ki2SrcCls pq))
    (hK : ∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsPredTwoSum cls) t = true)
      (Function.update caps (ki2SrcCls pq) (caps (ki2SrcCls pq) - 1) cls)) :
    ∀ cls : Fin 4, IsQueryBoundP (ki2SimSrc ℓ Pt pq >>= K)
      (fun t => liftPred (clsPredTwoSum cls) t = true) (caps cls) := by
  intro cls; dsimp only [ki2SimSrc, ki2SrcCls] at hPos hK ⊢
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind, isQueryBoundP_query_bind_iff]
  by_cases h0 : cls = 0
  · subst h0; refine ⟨Or.inr hPos, fun _ => isQueryBoundP_mono_nat (hK _ 0) ?_⟩
    simp only [Function.update_self]; split <;> omega
  · have hF : liftPred (clsPredTwoSum cls)
        (.inr (.inl pq) : (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).Domain) =
        false := by
      fin_cases cls <;> first | exact absurd rfl h0 | rfl
    exact ⟨Or.inl (by simp [hF]), fun _ => by simpa [hF, Function.update_of_ne h0] using hK _ cls⟩

inductive Ki2MidAbort (ℓ : ℕ) (Pt : Type) (S : Setup) (r : ℕ) where
  | aborted
  | done (b : Bool) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot r)
  | paused (kq : (keyIndSpec S).Domain)
      (cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot r)

abbrev Ki2LoopState (r : ℕ) := ℕ × (Fin 2 → ℕ) × (Fin 4 → ℕ) × RAMSnapshot r

@[expose] def ki2ChDoneAbort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w : ℕ) (b : Bool) (st : Ki2LoopState R.r) :
    KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (Option Bytes × Ki2MidAbort ℓ Pt S R.r) :=
  evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure (none, .aborted))
    (fun res rCaps' => match res with
      | none => pure (none, .aborted)
      | some (chBits, c_end) =>
          pure (some (decodeOrDefault [] chBits),
            .done b st.2.1 rCaps' ⟨c_end.data, c_end.touched⟩))
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
      (ramRunPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD st.2.2.2 [b]))
    st.2.2.1

@[expose] def ki2PreStepAbort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n : ℕ) (kq : (keyIndSpec S).Domain)
    (cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (st : Ki2LoopState R.r)
    (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } →
      Ki2LoopState R.r →
      KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (Option Bytes × Ki2MidAbort ℓ Pt S R.r)) :
    KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (Option Bytes × Ki2MidAbort ℓ Pt S R.r) :=
  match st.1 with
  | 0 => ki2ChDoneAbort ℓ Pt R w false st
  | fuel' + 1 =>
      let k := keyIndQueryKind kq
      if st.2.1 k = 0 then pure (none, .aborted)
      else
        let kRem' := Function.update st.2.1 k (st.2.1 k - 1)
        evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure (none, .aborted))
          (fun res rCaps' => match res with
            | none => pure (none, .aborted)
            | some (outBits, c_end) => match outBits with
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

@[expose] def mprimStage1Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₁ : ℕ) (counts : Fin 2 → ℕ) (rCaps₀ : Fin 4 → ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (x₁ : Bytes × Bytes) :
    KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (Option Bytes × Ki2MidAbort ℓ Pt S R.r) :=
  evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure (none, .aborted))
    (fun res rCaps₁ => match res with
      | none => pure (none, .aborted)
      | some (_, c_init) =>
          kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PreStepAbort ℓ Pt R w n)
            (ki2ChDoneAbort ℓ Pt R w) oa (qFuel₁, counts, rCaps₁, ⟨c_init.data, c_init.touched⟩))
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
      (ramRunPhase (spec := primSpec) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) (BitCodec.encode x₁)))
    rCaps₀

@[expose] def ki2FinishAbort (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (R : TwoStageRAMTransducer) (w : ℕ) (x₂ : Bytes × Bytes) (b : Bool) (st : Ki2LoopState R.r) :
    KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (Option Bytes) :=
  evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none)
    (fun res _ => match res with
      | none => pure none
      | some (outBits, _) => pure (some (decodeOrDefault [] outBits)))
    (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
      (ramRunPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin
        st.2.2.2 (b :: BitCodec.encode x₂)))
    st.2.2.1

@[expose] def ki2PostStepAbort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n : ℕ) (x₂ : Bytes × Bytes) (kq : (keyIndSpec S).Domain)
    (_cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (st : Ki2LoopState R.r)
    (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } →
      Ki2LoopState R.r → KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (Option Bytes)) :
    KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (Option Bytes) :=
  match st.1 with
  | 0 => ki2FinishAbort ℓ Pt R w x₂ false st
  | fuel' + 1 =>
      let k := keyIndQueryKind kq
      if st.2.1 k = 0 then pure none
      else
        let kRem' := Function.update st.2.1 k (st.2.1 k - 1)
        evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none)
          (fun res rCaps' => match res with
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

@[expose] def mprimStage2Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₂ : ℕ) (mid : Ki2MidAbort ℓ Pt S R.r)
    (x₂ : Bytes × Bytes) : KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (Option Bytes) :=
  match mid with
  | .aborted => pure none
  | .done b rem rCaps snap => ki2FinishAbort ℓ Pt R w x₂ b (0, rem, rCaps, snap)
  | .paused kq cont rem rCaps snap =>
      evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none)
        (fun res rCaps₁ => match res with
          | none => pure none
          | some (respBits, c_res) =>
              if _hLen : respBits.length ≤ n then
                if _hEnc : respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) then
                  kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PostStepAbort ℓ Pt R w n x₂)
                    (ki2FinishAbort ℓ Pt R w x₂) (cont ((keyIndGame S).decR kq respBits))
                    (qFuel₂, rem, rCaps₁, ⟨c_res.data, c_res.touched⟩)
                else pure none
              else pure none)
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (ramRunPhase (spec := primSpec) w RAMMacros.none R.resumeP R.tRes
            snap (BitCodec.encode x₂)))
        rCaps

private theorem ki2_evalPhaseAbort_qb4 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type} {r₀ : ℕ}
    (abVal : β) (k : Option (List Bool × RAMCfg r₀) → (Fin 4 → ℕ) → Ki2Out ℓ Pt β)
    (Z : OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) (Option (List Bool × RAMCfg r₀)))
    (rCaps extra : Fin 4 → ℕ)
    (hk : ∀ res rCaps' cls, IsQueryBoundP (k res rCaps')
      (fun t => liftPred (clsPredTwoSum cls) t = true) (rCaps' cls + extra cls))
    (cls : Fin 4) :
    IsQueryBoundP (evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure abVal) k Z rCaps)
      (fun t => liftPred (clsPredTwoSum cls) t = true) (rCaps cls + extra cls) :=
  isQueryBoundP_evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (ki2SimSrc_qb4 ℓ Pt) (pure abVal) k extra
    (fun _ => isQueryBoundP_pure _ _ _) Z rCaps (fun res rCaps' _ cls' => hk res rCaps' cls') cls

/-- Unconditional 4-class `IsQueryBoundP` for `mprimStage1Abort`. -/
theorem isQueryBoundP_mprimStage1Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₁ cExec : ℕ) (counts : Fin 2 → ℕ) (qPrimR : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (x₁ : Bytes × Bytes)
    (hSubQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa)
      (fun q => q matches .inr (.inl _)) cExec) :
    ∀ cls : Fin 4,
      IsQueryBoundP (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] oa x₁)
        (fun t => liftPred (clsPredTwoSum cls) t = true)
        ((![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := by
  have hCD : ∀ b (st : Ki2LoopState R.r) cE cls,
      IsQueryBoundP (ki2ChDoneAbort ℓ Pt (S := S) R w b st)
        (fun t => liftPred (clsPredTwoSum cls) t = true)
        (st.2.2.1 cls + (![cE, cE, 0, 0] : Fin 4 → ℕ) cls) := fun _ st cE cls =>
    ki2_evalPhaseAbort_qb4 ℓ Pt (β := Option Bytes × Ki2MidAbort ℓ Pt S R.r) (none, .aborted) _ _
      st.2.2.1 ![cE, cE, 0, 0] (fun res _ _ => by cases res <;> exact isQueryBoundP_pure _ _ _) cls
  have hFold := isQueryBoundP_kiFold_gen (kiPrimEnv_shcr ℓ Pt).simMPrim clsPredTwoSum
    (fun st : Ki2LoopState R.r => st.2.2.1) (ki2PreStepAbort ℓ Pt R w n) (ki2ChDoneAbort ℓ Pt R w)
    (isQueryBoundP_kiPrimEnv_shcr_step ℓ Pt) hCD fun kq _ ⟨fuel, kRem, rCaps, snap⟩ cE K_after hK cls => by
      rcases fuel with _ | fuel'
      · exact hCD false (0, kRem, rCaps, snap) cE cls
      · dsimp only [ki2PreStepAbort]; split_ifs
        · exact isQueryBoundP_pure _ _ _
        · refine ki2_evalPhaseAbort_qb4 ℓ Pt (β := Option Bytes × Ki2MidAbort ℓ Pt S R.r)
            (none, .aborted) _ _ rCaps ![cE, cE, 0, 0] (fun res _ cls' => ?_) cls
          rcases res with _ | ⟨_ | ⟨_ | _, _⟩, _⟩
          · exact isQueryBoundP_pure _ _ _
          · exact isQueryBoundP_pure _ _ _
          · dsimp only; split_ifs with hLen hEnc
            · exact hK ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _ cls'
            · exact isQueryBoundP_pure _ _ _
            · exact isQueryBoundP_pure _ _ _
          · exact isQueryBoundP_pure _ _ _
  intro cls
  have hCapsEq : (![qPrimR, 0, 0, 0] : Fin 4 → ℕ) cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls =
      (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls := by fin_cases cls <;> simp
  rw [← hCapsEq]
  refine ki2_evalPhaseAbort_qb4 ℓ Pt (β := Option Bytes × Ki2MidAbort ℓ Pt S R.r)
    (none, .aborted) _ _ ![qPrimR, 0, 0, 0] ![cExec, cExec, 0, 0] (fun res rCaps₁ cls' => ?_) cls
  cases res with
  | none => exact isQueryBoundP_pure _ _ _
  | some pInit =>
      exact hFold oa cExec (qFuel₁, counts, rCaps₁, ⟨pInit.2.data, pInit.2.touched⟩) hSubQB cls'

/-- Unconditional 4-class `IsQueryBoundP` for `mprimStage2Abort`. -/
theorem isQueryBoundP_mprimStage2Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₂ cS : ℕ) (mid : Ki2MidAbort ℓ Pt S R.r)
    (x₂ : Bytes × Bytes) (caps₂ : Fin 4 → ℕ)
    (hMidQB : match mid with
      | .aborted => True
      | .done _ _ rCaps _ => ∀ cls, rCaps cls ≤ caps₂ cls
      | .paused kq cont _ rCaps _ =>
          (∀ cls, rCaps cls + (![cS, cS, 0, 0] : Fin 4 → ℕ) cls ≤ caps₂ cls) ∧
          ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
            IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
                (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (cont a.1))
              (fun q => q matches .inr (.inl _)) cS) :
    ∀ cls : Fin 4, IsQueryBoundP (mprimStage2Abort ℓ Pt R w n qFuel₂ mid x₂)
      (fun t => liftPred (clsPredTwoSum cls) t = true) (caps₂ cls) := by
  have hFin : ∀ b (st : Ki2LoopState R.r) cE cls,
      IsQueryBoundP (ki2FinishAbort ℓ Pt R w x₂ b st)
        (fun t => liftPred (clsPredTwoSum cls) t = true)
        (st.2.2.1 cls + (![cE, cE, 0, 0] : Fin 4 → ℕ) cls) := fun _ st cE cls =>
    ki2_evalPhaseAbort_qb4 ℓ Pt none _ _ st.2.2.1 ![cE, cE, 0, 0]
      (fun res _ _ => by cases res <;> exact isQueryBoundP_pure _ _ _) cls
  have hFold := isQueryBoundP_kiFold_gen (kiPrimEnv_shcr ℓ Pt).simMPrim clsPredTwoSum
    (fun st : Ki2LoopState R.r => st.2.2.1) (ki2PostStepAbort ℓ Pt (S := S) R w n x₂)
    (ki2FinishAbort ℓ Pt R w x₂) (isQueryBoundP_kiPrimEnv_shcr_step ℓ Pt) hFin
    fun kq _ ⟨fuel, kRem, rCaps, snap⟩ cE K_after hK cls => by
      rcases fuel with _ | fuel'
      · exact hFin false (0, kRem, rCaps, snap) cE cls
      · dsimp only [ki2PostStepAbort]; split_ifs
        · exact isQueryBoundP_pure _ _ _
        · refine ki2_evalPhaseAbort_qb4 ℓ Pt none _ _ rCaps ![cE, cE, 0, 0]
            (fun res _ cls' => ?_) cls
          rcases res with _ | ⟨_, _⟩
          · exact isQueryBoundP_pure _ _ _
          · dsimp only; split_ifs with hLen hEnc
            · exact hK ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _ cls'
            · exact isQueryBoundP_pure _ _ _
            · exact isQueryBoundP_pure _ _ _
  intro cls
  cases mid with
  | aborted => exact isQueryBoundP_pure _ _ _
  | done b rem rCaps snap =>
      refine isQueryBoundP_mono_nat (hFin b (0, rem, rCaps, snap) 0 cls) ?_
      have := hMidQB cls; fin_cases cls <;> simp at this ⊢ <;> omega
  | paused kq cont rem rCaps snap =>
      obtain ⟨hRL, hContQB⟩ := hMidQB
      refine isQueryBoundP_mono_nat
        (ki2_evalPhaseAbort_qb4 ℓ Pt none _ _ rCaps ![cS, cS, 0, 0] (fun res rCaps₁ cls' => ?_) cls)
        (hRL cls)
      cases res with
      | none => exact isQueryBoundP_pure _ _ _
      | some pRes =>
          dsimp only; split_ifs with hLen hEnc
          · exact hFold (cont _) cS (qFuel₂, rem, rCaps₁, ⟨pRes.2.data, pRes.2.touched⟩)
              (hContQB ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩) cls'
          · exact isQueryBoundP_pure _ _ _
          · exact isQueryBoundP_pure _ _ _

@[expose] def Ki2MidEqAt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup} {r : ℕ} (n : ℕ) :
    Ki2MidAbort ℓ Pt S r → Ki2MidAbort ℓ Pt S r → Prop
  | .aborted, .aborted => True
  | .done b₁ rem₁ rC₁ s₁, .done b₂ rem₂ rC₂ s₂ =>
      b₁ = b₂ ∧ rem₁ = rem₂ ∧ rC₁ = rC₂ ∧ s₁ = s₂
  | .paused kq₁ cont₁ rem₁ rC₁ s₁, .paused kq₂ cont₂ rem₂ rC₂ s₂ =>
      ∃ h : kq₁ = kq₂, rem₁ = rem₂ ∧ rC₁ = rC₂ ∧ s₁ = s₂ ∧
        ∀ a : (keyIndSpec S).Range kq₁, ShortAnsAt (keyIndSpec S) (fun _ => n) kq₁ a →
          eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (cont₁ a) (cont₂ (h ▸ a))
  | _, _ => False

private theorem coupPure_evalPhaseAbort_refl {ιSrc ιOut : Type}
    {spec_src : OracleSpec.{0, 0} ιSrc} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α β₁ β₂ : Type} {Rel : β₁ → β₂ → Prop} (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      KiOutComp spec_out ansOut { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (K_ab₁ : KiOutComp spec_out ansOut β₁) (K_ab₂ : KiOutComp spec_out ansOut β₂)
    (K₁ : α → (Fin 4 → ℕ) → KiOutComp spec_out ansOut β₁)
    (K₂ : α → (Fin 4 → ℕ) → KiOutComp spec_out ansOut β₂)
    (hAb : CoupPure Rel K_ab₁ K_ab₂)
    (hDone : ∀ a rCaps', CoupPure Rel (K₁ a rCaps') (K₂ a rCaps'))
    (Z : OracleComp (unifSpec + specAnsAt spec_src ansSrc) α) (rCaps : Fin 4 → ℕ) :
    CoupPure Rel (evalPhaseAbort srcCls simSrc K_ab₁ K₁ Z rCaps)
      (evalPhaseAbort srcCls simSrc K_ab₂ K₂ Z rCaps) := by
  induction Z using OracleComp.inductionOn generalizing rCaps with
  | pure a => exact hDone a rCaps
  | query_bind t _ ih =>
      rcases t with _ | _
      · exact CoupPure.bind (CoupPure.refl _) fun v₁ _ hv => by subst hv; exact ih v₁ rCaps
      · change CoupPure Rel (if _ = 0 then K_ab₁ else _) (if _ = 0 then K_ab₂ else _)
        split_ifs
        · exact hAb
        · exact CoupPure.bind (CoupPure.refl _) fun a₁ _ ha => by subst ha; exact ih a₁ _

theorem mprimStage1Abort_coup_eqOnAnsAt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₁ : ℕ) (counts : Fin 2 → ℕ) (rCaps₀ : Fin 4 → ℕ)
    {X_B g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B g_B) (x₁ : Bytes × Bytes) :
    CoupPure (fun p₁ p₂ => p₁.1 = p₂.1 ∧ Ki2MidEqAt ℓ Pt n p₁.2 p₂.2)
      (mprimStage1Abort ℓ Pt R w n qFuel₁ counts rCaps₀ X_B x₁)
      (mprimStage1Abort ℓ Pt R w n qFuel₁ counts rCaps₀ g_B x₁) := by
  let Rel : Option Bytes × Ki2MidAbort ℓ Pt S R.r → Option Bytes × Ki2MidAbort ℓ Pt S R.r → Prop :=
    fun p₁ p₂ => p₁.1 = p₂.1 ∧ Ki2MidEqAt ℓ Pt n p₁.2 p₂.2
  have hReflDone : ∀ b st,
      CoupPure Rel (ki2ChDoneAbort ℓ Pt (S := S) R w b st)
        (ki2ChDoneAbort ℓ Pt (S := S) R w b st) :=
    fun _ _ => CoupPure.mono (CoupPure.refl _) fun p₁ _ hEqP => by
      subst hEqP; refine ⟨rfl, ?_⟩
      cases p₁.2 <;> [trivial; exact ⟨rfl, rfl, rfl, rfl⟩;
        exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩]
  have hAb : CoupPure Rel (pure (none, .aborted) : Ki2Out ℓ Pt _) (pure (none, .aborted)) :=
    CoupPure.pure ⟨rfl, trivial⟩
  have hFold := kiFold_congr_eqOnAnsAt (S := S) (n := n) (kiPrimEnv_shcr ℓ Pt).simMPrim
    (ki2PreStepAbort ℓ Pt R w n) (ki2ChDoneAbort ℓ Pt R w) (CoupPure Rel) hReflDone
    (fun _ _ _ hk => CoupPure.bind (CoupPure.refl _) fun v₁ _ hv => by subst hv; exact hk v₁)
    (fun _ _ _ hk => CoupPure.bind (CoupPure.refl _) fun a₁ _ ha => by subst ha; exact hk a₁)
    fun _ _ _ ⟨fuel, kRem, rCaps, snap⟩ _ _ hmy hk => by
      cases fuel with
      | zero => exact hReflDone false (0, kRem, rCaps, snap)
      | succ _ =>
          dsimp only [ki2PreStepAbort]; split_ifs
          · exact hAb
          · refine coupPure_evalPhaseAbort_refl ki2SrcCls (ki2SimSrc ℓ Pt) _ _ _ _ hAb
              (fun res _ => ?_) _ rCaps
            rcases res with _ | ⟨_ | ⟨_ | _, _⟩, _⟩
            · exact hAb
            · exact hAb
            · dsimp only; split_ifs with hLen hEnc
              · exact hk ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _
              · exact hAb
              · exact hAb
            · exact CoupPure.pure ⟨rfl, rfl, rfl, rfl, rfl, hmy⟩
  refine coupPure_evalPhaseAbort_refl ki2SrcCls (ki2SimSrc ℓ Pt) _ _ _ _ hAb
    (fun res rCaps₁ => ?_) _ rCaps₀
  cases res with
  | none => exact hAb
  | some pInit => exact hFold X_B g_B (qFuel₁, counts, rCaps₁, ⟨pInit.2.data, pInit.2.touched⟩) hEq

theorem mprimStage2Abort_congr_mid (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₂ : ℕ) {mid₁ mid₂ : Ki2MidAbort ℓ Pt S R.r}
    (hMid : Ki2MidEqAt ℓ Pt n mid₁ mid₂) (x₂ : Bytes × Bytes) :
    mprimStage2Abort ℓ Pt R w n qFuel₂ mid₁ x₂ = mprimStage2Abort ℓ Pt R w n qFuel₂ mid₂ x₂ := by
  have hFold := kiFold_congr_eqOnAnsAt (S := S) (n := n) (kiPrimEnv_shcr ℓ Pt).simMPrim
    (ki2PostStepAbort ℓ Pt R w n x₂) (ki2FinishAbort ℓ Pt R w x₂) Eq
    (fun _ _ => rfl) (fun _ _ _ hk => bind_congr hk) (fun _ _ _ hk => bind_congr hk)
    fun _ _ _ ⟨fuel, _, rCaps, _⟩ _ _ _ hk => by
      cases fuel with
      | zero => rfl
      | succ _ =>
          dsimp only [ki2PostStepAbort]; split_ifs
          · rfl
          · refine congrArg (fun K => evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none) K _ rCaps) ?_
            funext res _; rcases res with _ | ⟨_, _⟩
            · rfl
            · dsimp only; split_ifs with hLen hEnc
              · exact hk ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _
              · rfl
              · rfl
  cases mid₁ <;> cases mid₂ <;> try exact False.elim hMid
  · rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hMid; rfl
  · obtain ⟨rfl, rfl, rfl, rfl, hCont⟩ := hMid
    dsimp only [mprimStage2Abort]
    refine congrArg (fun K => evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none) K _ _) ?_
    funext res _; cases res with
    | none => rfl
    | some _ =>
        dsimp only; split_ifs with hLen hEnc
        · exact hFold _ _ _ (hCont _ (shortAnsAt_keyInd_of_enc hLen hEnc))
        · rfl
        · rfl

@[expose] def restrictAnsToHonestMPrim (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      (OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP))) :=
  Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest
    (mprimAnsHonest_shortAnsAt (MP := MP))

private theorem ki2PhaseAbortStep (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {r w T₀ Q₀ Sp : ℕ} {α β γ ιX : Type} {Rel : α → β → Prop}
    (x₀ : ιX) (p₀ : RAMProgram r) (post₀ : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) (K_ab : Ki2Out ℓ Pt α)
    (K_run : Option (List Bool × RAMCfg r) → (Fin 4 → ℕ) → Ki2Out ℓ Pt α)
    (K_ref : List Bool × RAMSnapshot r →
      OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt) (MPrimAnsHonest ℓ Pt MP)) β)
    (K_qb : ιX → List Bool × RAMSnapshot r → OracleComp (unifSpec + primSpec) γ)
    (rCaps : Fin 4 → ℕ)
    (hHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none p₀ T₀ Q₀ Sp primAnsBudget post₀ snap bs)
    (hQBAll : ∀ ix : ιX, IsQueryBoundP (simulateQ ki2ResP (ki2EvalP w p₀ T₀ snap bs >>= K_qb ix))
      (fun t => t.isRight = true) (rCaps 0))
    (hCont : ∀ outBits c_end rCaps', post₀ outBits ⟨c_end.data, c_end.touched⟩ →
      (outBits, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot r)) ∈
        supportHonest PrimAnsHonest (ki2EvalP w p₀ T₀ snap bs) →
      (∀ ix : ιX, IsQueryBoundP (simulateQ ki2ResP (K_qb ix (outBits, ⟨c_end.data, c_end.touched⟩)))
        (fun t => t.isRight = true) (rCaps' 0)) →
      CoupPure Rel (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) (K_run (some (outBits, c_end)) rCaps'))
        (K_ref (outBits, ⟨c_end.data, c_end.touched⟩))) :
    CoupPure Rel (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) (evalPhaseAbort ki2SrcCls
      (ki2SimSrc ℓ Pt) K_ab K_run
      (simulateQ ki2ResP (ramRunPhase (spec := primSpec) w RAMMacros.none p₀ T₀ snap bs)) rCaps))
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (simulateQ (embedPrimOnly ℓ Pt) (ki2EvalP w p₀ T₀ snap bs)) >>= K_ref) :=
  evalPhaseAbort_honest_step (H_out := MPrimAnsHonest ℓ Pt MP)
    (H_src := fun pq u => MPrimAnsHonest ℓ Pt MP (.inl pq) u) (H_hon := PrimAnsHonest)
    ki2SrcCls (ki2SimSrc ℓ Pt) (restrictAnsToHonestMPrim ℓ Pt MP) (embedPrimOnly ℓ Pt) (CoupPure Rel)
    (fun _ _ _ hk => CoupPure.bind (CoupPure.refl _) fun v₁ _ hv => by subst hv; exact hk v₁)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ h => ⟨MP.P, hP, hSpqr, h.1⟩) (fun _ _ h => h.2)
    (fun _ _ _ hk => by
      dsimp only [ki2SimSrc, embedPrimOnly]; rw [simulateQ_map, simulateQ_spec_query, simulateQ_spec_query]
      dsimp only [restrictAnsToHonestMPrim,
        Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest,
        restrictHonest]
      rw [Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
      exact CoupPure.bind (CoupPure.refl _) fun s₁ _ hs => by
        subst hs; simp only [Function.comp_apply, pure_bind]; exact hk s₁.1 s₁.2)
    (fun _ => 0) (fun _ t => t.isRight) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => ⟨x₀, rfl⟩)
    p₀ post₀ snap bs K_ab K_run K_ref K_qb rCaps hHalt hQBAll hCont

private theorem ki2_unif_coup {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt} {α β γ : Type} {Rel : α → γ → Prop}
    (f : β → γ) (u : unifSpec.Domain) (k₁ : unifSpec.Range u → Ki2Out ℓ Pt α)
    (k₂ : unifSpec.Range u → OracleComp (unifSpec + MPrimGA ℓ Pt) β)
    (hk : ∀ v, CoupPure Rel (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) (k₁ v))
      (f <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (k₂ v))) :
    CoupPure Rel
      (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
        ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (.inl u)) : OracleComp _ _) >>= k₁))
      (f <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        ((liftM (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u)) : OracleComp _ _) >>=
          k₂)) := by
  rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query, map_bind]
  dsimp only [restrictAnsToHonestMPrim,
    Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest,
    restrictHonest]
  exact CoupPure.bind (CoupPure.refl _) fun v _ hv => by subst hv; exact hk v

private theorem ki2_mprim_coup {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt} {α β γ : Type} {Rel : α → γ → Prop}
    (f : β → γ) (mpq : (MPrimGA ℓ Pt).Domain) (k₁ : (MPrimGA ℓ Pt).Range mpq → Ki2Out ℓ Pt α)
    (k₂ : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + MPrimGA ℓ Pt) β)
    (hk : ∀ a, a ∈ support (mprimProbImpl ℓ Pt MP mpq) →
      CoupPure Rel (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) (k₁ a))
        (f <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (k₂ a))) :
    CoupPure Rel
      (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
        ((kiPrimEnv_shcr ℓ Pt).simMPrim mpq >>= fun a => k₁ a.1))
      (f <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        ((liftM (OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq)) : OracleComp _ _) >>=
          k₂)) := by
  rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, map_bind]
  dsimp only [kiPrimEnv_shcr, restrictAnsToHonestMPrim,
    Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest,
    restrictHonest]
  rw [simulateQ_spec_query]
  dsimp only [Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest]
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
  exact CoupPure.bind (CoupPure.refl _) fun s _ hs => by
    subst hs; simp only [Function.comp_apply, pure_bind]
    exact hk s.1 (by rcases mpq with _ | _ <;> exact s.2.1)

private theorem ki2_qb_unif_step {α : Type} {q : ℕ} {u : unifSpec.Domain}
    {k : unifSpec.Range u → OracleComp (unifSpec + primSpec) α}
    (hQB : IsQueryBoundP (simulateQ ki2ResP
      ((liftM (OracleSpec.query (spec := unifSpec + primSpec) (.inl u)) : OracleComp _ _) >>= k))
      (fun t => t.isRight = true) q) (v : unifSpec.Range u) :
    IsQueryBoundP (simulateQ ki2ResP (k v)) (fun t => t.isRight = true) q := by
  rw [simulateQ_bind, simulateQ_spec_query] at hQB
  have hq : ki2ResP (.inl u) =
      (liftM (OracleSpec.query (spec := unifSpec + specAnsAt primSpec primAnsBudget) (.inl u)) :
        OracleComp _ _) := rfl
  rw [hq] at hQB
  simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2 v

private theorem ki2_qb_prob_step {α β : Type} {q : ℕ} {P : ProbComp α}
    {k : α → OracleComp (unifSpec + primSpec) β}
    (hQB : IsQueryBoundP (simulateQ ki2ResP ((liftM P : OracleComp _ _) >>= k))
      (fun t => t.isRight = true) q) {a : α} (ha : a ∈ support P) :
    IsQueryBoundP (simulateQ ki2ResP (k a)) (fun t => t.isRight = true) q := by
  rw [simulateQ_bind, aflSimulateQ_restrictAnsAt_liftM_probComp] at hQB
  exact aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp) _ hQB ha

@[expose] def Ki2MidHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} (MP : ModelPrimBundle ℓ Pt)
    (R : TwoStageRAMTransducer) (w n qFuel₂ qRes qFin : ℕ) (qPostK : Fin 2 → ℕ) (Sp : ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (honestIn₂ : Bytes → (Bytes × Bytes) → Prop) (ch : Bytes) :
    Ki2MidAbort ℓ Pt S R.r → RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r → Prop
  | .done b _ rCaps snap₁, .done b₂ snap₂ =>
      b = b₂ ∧ snap₁ = snap₂ ∧
      RAMStage2DoneHaltsByKind ws R w RAMMacros.none qFin (keyIndNIO n) Sp primAnsBudget b snap₁ ∧
      ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ keyIndNIO n →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (R.eval2Kernel w RAMMacros.none ws (.done b snap₁) x₂ qFuel₂))
          (fun t => t.isRight = true) (rCaps 0)
  | .paused kq₁ cont₁ rem rCaps snap₁, .paused (.inr kq₂) snap₂ cont₂ =>
      ∃ h : kq₁ = kq₂, snap₁ = snap₂ ∧ (∀ a, cont₁ a = cont₂ (h ▸ a)) ∧
        RAMStage2PausedHaltsByKind ws R w RAMMacros.none 2 qFuel₂ rem qRes qPostK qFin n
          (keyIndNIO n) Sp primAnsBudget kq₁ snap₁ ∧
        RAMStage2PausedHonestResp ws R w RAMMacros.none 2 qFuel₂ rem n honestIn₂ PrimAnsHonest ch
          kq₁ snap₁ ∧
        (∀ a : (keyIndSpec S).Range kq₁, AdvGameBounded (keyIndGame S) qFuel₂ rem n
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (cont₁ a))) ∧
        (∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ keyIndNIO n →
          IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (R.eval2Kernel w RAMMacros.none ws
              (.paused kq₁ snap₁ (fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (cont₁ a)))
              x₂ qFuel₂))
            (fun t => t.isRight = true) (rCaps 0))
  | _, _ => False

theorem mprimStage1Abort_honest_coup (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : TwoStageRAMTransducer) (w n qFuel₁ qFuel₂ : ℕ) (hn1 : 1 ≤ n) (hFuelLe : qFuel₁ ≤ qFuel₂)
    (counts : Fin 2 → ℕ) (qPrimR qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ) (Sp : ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (hGame : ws.game = keyIndGame S) (hCIn₁ : ∀ x : Bytes × Bytes, ws.cIn₁.encode x = BitCodec.encode x)
    (_hCIn₂ : ∀ x : Bytes × Bytes, ws.cIn₂.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b]) (hCAOutDef : ws.cAOut.defaultVal = false)
    (hCCh : ∀ bs : List Bool, ws.cCh.decodeOut bs = decodeOrDefault [] bs)
    (honestIn₁ : (Bytes × Bytes) → Prop) (honestIn₂ : Bytes → (Bytes × Bytes) → Prop)
    (chOK : Bytes → Prop)
    (hChainByKind : RAMStage1ChainHaltsByKind ws R w RAMMacros.none 2 qFuel₁ qFuel₂ counts qInit
      qCD qRes qFin qPreK qPostK n (keyIndNIO n) Sp primAnsBudget primAnsBudget chOK)
    (hHonResp : RAMStage1ChainHonestResp ws R w RAMMacros.none 2 qFuel₁ qFuel₂ counts n honestIn₁
      honestIn₂ PrimAnsHonest PrimAnsHonest chOK)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (hAdvBnd : AdvGameBounded (keyIndGame S) qFuel₁ counts n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa))
    (x₁ : Bytes × Bytes) (hHonX₁ : honestIn₁ x₁) (hX₁IO : (BitCodec.encode x₁).length ≤ keyIndNIO n)
    (hRQB : ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ keyIndNIO n →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
        (R.eval1Kernel w RAMMacros.none ws
          (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa) x₁ qFuel₁ >>=
          fun (_, mid) => R.eval2Kernel w RAMMacros.none ws mid x₂ qFuel₂))
        (fun t => t.isRight = true) qPrimR) :
    CoupPure (fun a b => a.1 = some b.1 ∧
        Ki2MidHonest ℓ Pt MP R w n qFuel₂ qRes qFin qPostK Sp ws honestIn₂ b.1 a.2 b.2)
      (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
        (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] oa x₁))
      (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimStage1 ℓ Pt R w ws oa x₁ qFuel₁)) := by
  let X₂ := { x₂ : Bytes × Bytes // (BitCodec.encode x₂).length ≤ keyIndNIO n }
  have hx₂0 : X₂ := ⟨([], []), by
    have hEnc : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length = 2 := by decide
    rw [hEnc]; dsimp [keyIndNIO]; omega⟩
  let Rel := fun (a : Option Bytes × Ki2MidAbort ℓ Pt S R.r)
      (b : Bytes × RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r) =>
    a.1 = some b.1 ∧ Ki2MidHonest ℓ Pt MP R w n qFuel₂ qRes qFin qPostK Sp ws honestIn₂ b.1 a.2 b.2
  have hCD : ∀ b (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      (∀ b' : Bool, (ws.cAOut.encode b').length ≤ n →
        RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD Sp primAnsBudget
          (fun chBits snap' => (∀ a ∈ snap'.touched, a < Sp) ∧
            (∃ ch tail, ws.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind ws R w RAMMacros.none qFin (keyIndNIO n) Sp primAnsBudget b'
              snap') snap (ws.cAOut.encode b')) →
      (∀ ix : X₂, IsQueryBoundP (simulateQ ki2ResP (ki2EvalP w R.chDoneP R.tCD snap [b] >>=
          fun p => R.eval2Kernel w RAMMacros.none ws (.done b p.2) ix.1 qFuel₂))
        (fun t => t.isRight = true) (rCaps 0)) →
      CoupPure Rel
        (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
          (ki2ChDoneAbort ℓ Pt (S := S) R w b (fuel, rem, rCaps, snap)))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (simulateQ (embedPrimOnly ℓ Pt)
          (ki2EvalP w R.chDoneP R.tCD snap (ws.cAOut.encode b)) >>=
            fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2))) :=
    fun b _ _ rCaps snap hCDH hCDQB => by
      have hH1 := hCDH b (by rw [hCAOut]; exact hn1); rw [hCAOut] at hH1 ⊢; rw [simulateQ_bind]
      refine ki2PhaseAbortStep ℓ Pt hP hSpqr hx₂0 R.chDoneP _ snap [b] _ _ _
        (fun ix p => R.eval2Kernel w RAMMacros.none ws (.done b p.2) ix.1 qFuel₂) rCaps hH1 hCDQB
        fun _ _ _ hPost _ hQBNext => ?_
      simp only [simulateQ_pure]
      exact CoupPure.pure ⟨by rw [hCCh], rfl, rfl, hPost.2.2, fun x₂ hx₂ => hQBNext ⟨x₂, hx₂⟩⟩
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      fuel ≤ qFuel₂ →
      AdvGameBounded (keyIndGame S) fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') →
      RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK n
        (keyIndNIO n) Sp primAnsBudget primAnsBudget chOK fuel rem snap →
      RAMStage1LoopHonestResp ws R w RAMMacros.none 2 qFuel₂ n honestIn₂ PrimAnsHonest PrimAnsHonest
        chOK fuel rem snap →
      (∀ ix : X₂, IsQueryBoundP (simulateQ ki2ResP
        (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') fuel snap >>=
          fun p => R.eval2Kernel w RAMMacros.none ws p.2 ix.1 qFuel₂))
        (fun t => t.isRight = true) (rCaps 0)) →
      CoupPure Rel
        (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
          (kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PreStepAbort ℓ Pt R w n)
            (ki2ChDoneAbort ℓ Pt R w) oa' (fuel, rem, rCaps, snap)))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (mprimCoinStage1Loop ℓ Pt w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP
            R.tCD ws.game ws.cCh ws.cAOut oa' fuel snap)) := by
    intro oa'; induction oa' using OracleComp.inductionOn with
    | pure b =>
        intro fuel rem rCaps snap _ _ hLoopH _ hQB
        dsimp only [kiFold, mprimCoinStage1Loop, OracleComp.construct_pure]
        exact hCD b fuel rem rCaps snap (match fuel, hLoopH with | 0, h => h | _ + 1, h => h.1)
          fun ix => by
            simpa only [simulateQ_pure, runRAMStage1Loop, OracleComp.construct_pure, bind_assoc,
              pure_bind, hCAOut] using hQB ix
    | query_bind t mx ih =>
        intro fuel rem rCaps snap hfl hAdv hLoopH hHon hQB; rcases t with u | (mpq | kq)
        · dsimp only [kiFold, mprimCoinStage1Loop, OracleComp.construct_query_bind]
          rw [← id_map (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) _)]
          refine ki2_unif_coup id u _ _ fun v₁ => by
            rw [id_map]
            exact ih v₁ fuel rem rCaps snap hfl (advGameBounded_unif_step hAdv v₁) hLoopH hHon
              fun ix => ki2_qb_unif_step (by
                have h0 := hQB ix
                rwa [simMPrimAdv_inl_bind, runRAMStage1Loop_rand, bind_assoc] at h0) v₁
        · dsimp only [kiFold, mprimCoinStage1Loop, OracleComp.construct_query_bind]
          rw [← id_map (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) _)]
          refine ki2_mprim_coup (MP := MP) id mpq _ _ fun a haMem => by
            rw [id_map]
            exact ih a fuel rem rCaps snap hfl (advGameBounded_mprim_step hAdv haMem) hLoopH hHon
              fun ix => by
                have h0 := hQB ix
                rw [kiClose_simMPrimAdv_mprim_eq (S := S) MP mpq mx,
                  runRAMStage1Loop_liftComp_bind, liftComp_eq_liftM, bind_assoc] at h0
                exact ki2_qb_prob_step h0 haMem
        · have hSimK := kiClose_simMPrimAdv_keyInd_eq (S := S) MP kq mx
          cases fuel with
          | zero =>
              dsimp only [kiFold, ki2PreStepAbort, mprimCoinStage1Loop,
                OracleComp.construct_query_bind]; rw [hCAOutDef]
              exact hCD false 0 rem rCaps snap hLoopH fun ix => by
                have h0 := hQB ix; rw [hSimK, runRAMStage1Loop_query_zero] at h0
                simpa [hCAOutDef, hCAOut, bind_assoc] using h0
          | succ fuel' =>
              obtain ⟨hFitK, hRemPos, hAdvNext⟩ := advGameBounded_keyInd_step hAdv
              have hPreH := hLoopH.2 kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos
                (by rw [hGame]; exact hFitK)
              rw [hGame] at hPreH
              have hEncEq : ws.game.encQ kq = BitCodec.encode kq := by rw [hGame]; rfl
              have hStepEq : stepFuel w R.tPre R.tPreK ws.game kq =
                  stepFuel w R.tPre R.tPreK (keyIndGame S) kq := by rw [hGame]
              have hDecEq : ∀ bs, ws.game.decR kq bs = (keyIndGame S).decR kq bs :=
                fun _ => by rw [hGame]
              let K_qb_pre (ix : X₂) (p : List Bool × RAMSnapshot R.r) :
                  OracleComp (unifSpec + primSpec) Bytes :=
                (match p.1 with
                  | true :: chBits => pure (ws.cCh.decodeOut chBits, RAMTransducerMid.paused kq p.2
                      (fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)))
                  | false :: respBits => runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none
                      R.handlePreP (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game
                      ws.cCh ws.cAOut (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                        (mx ((keyIndGame S).decR kq respBits))) fuel' p.2
                  | [] => runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
                      (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
                      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                        (mx ((keyIndGame S).decR kq []))) fuel' p.2) >>=
                  fun q => R.eval2Kernel w RAMMacros.none ws q.2 ix.1 qFuel₂
              have hQBPre : ∀ ix : X₂, IsQueryBoundP (simulateQ ki2ResP
                  (ki2EvalP w R.handlePreP (stepFuel w R.tPre R.tPreK (keyIndGame S) kq) snap
                    (BitCodec.encode kq) >>= K_qb_pre ix)) (fun t => t.isRight = true) (rCaps 0) :=
                fun ix => by
                  have h0 := hQB ix; rw [hSimK, runRAMStage1Loop_query_succ, bind_assoc] at h0
                  convert h0 using 2; rw [hEncEq, hStepEq]
                  exact bind_congr fun p => by
                    rcases p with ⟨_ | ⟨_ | _, _⟩, _⟩ <;> simp [K_qb_pre, hDecEq]
              dsimp only [kiFold, ki2PreStepAbort, mprimCoinStage1Loop,
                OracleComp.construct_query_bind]
              simp only [show ¬(rem (keyIndQueryKind kq) = 0) by omega, ↓reduceIte, hEncEq,
                hStepEq, simulateQ_bind]
              refine ki2PhaseAbortStep ℓ Pt hP hSpqr hx₂0 R.handlePreP _ snap (BitCodec.encode kq)
                _ _ _ K_qb_pre rCaps hPreH hQBPre fun outBits c_end rCaps' hPost hMem hQBNext => ?_
              have hResp := hHon.2 kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos
                (by rw [hGame]; exact hFitK) (outBits, ⟨c_end.data, c_end.touched⟩)
                (by rw [hStepEq, hEncEq]; exact hMem)
              rw [hGame] at hResp
              rcases outBits with _ | ⟨_ | _, tl⟩
              · exact False.elim hResp
              · obtain ⟨hCan, hLen, hHonNext⟩ := hResp
                dsimp only; simp only [hLen, eq_true hCan, ↓reduceDIte]; rw [hDecEq]
                exact ih ((keyIndGame S).decR kq tl) fuel'
                  (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1))
                  rCaps' ⟨c_end.data, c_end.touched⟩ (by omega) (hAdvNext _) hPost.2.2 hHonNext
                  fun ix => by simpa only [K_qb_pre] using hQBNext ix
              · obtain ⟨_, hPausedHR⟩ := hResp; simp only [simulateQ_pure]
                refine CoupPure.pure ⟨by rw [hCCh], rfl, rfl, fun _ => rfl, hPost.2.2, hPausedHR,
                  fun a => ?_, fun x₂ hx₂ => ?_⟩
                · obtain ⟨hT, hK, hFt⟩ := hAdvNext a
                  exact ⟨isQueryBoundP_mono_nat hT (by omega), hK, hFt⟩
                · have h0 := hQBNext ⟨x₂, hx₂⟩; dsimp only [K_qb_pre] at h0
                  simpa only [pure_bind] using h0
  have hInitH := hChainByKind x₁ (by rw [hCIn₁]; exact hX₁IO); rw [hCIn₁] at hInitH
  unfold mprimStage1Abort mprimStage1; rw [hCIn₁, simulateQ_bind]
  dsimp only [TwoStageRAMTransducer.eval1Kernel] at hRQB; rw [hCIn₁] at hRQB
  refine ki2PhaseAbortStep ℓ Pt hP hSpqr hx₂0 R.initP _ (RAMSnapshot.empty R.r) (BitCodec.encode x₁)
    _ _ _
    (fun ix p => runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa) qFuel₁ p.2 >>=
      fun q => R.eval2Kernel w RAMMacros.none ws q.2 ix.1 qFuel₂)
    ![qPrimR, 0, 0, 0] hInitH
    (fun ix => by have h0 := hRQB ix.1 ix.2; rw [bind_assoc] at h0; exact h0)
    fun outBits c_init rCaps₁ hPost₀ hMem₀ hQB₁ =>
      hLoop oa qFuel₁ counts rCaps₁ ⟨c_init.data, c_init.touched⟩ hFuelLe hAdvBnd hPost₀.2.2
        (hHonResp x₁ hHonX₁ (outBits, ⟨c_init.data, c_init.touched⟩) (by rw [hCIn₁]; exact hMem₀))
        hQB₁

theorem mprimStage2Abort_honest_eq (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : TwoStageRAMTransducer) (w n qFuel₂ qRes qFin : ℕ) (hn1 : 1 ≤ n) (qPostK : Fin 2 → ℕ)
    (Sp : ℕ) (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (hGame : ws.game = keyIndGame S)
    (hCIn₂ : ∀ x : Bytes × Bytes, ws.cIn₂.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b]) (hCAOutDef : ws.cAOut.defaultVal = false)
    (hCOut : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault [] bs)
    (honestIn₂ : Bytes → (Bytes × Bytes) → Prop) (ch : Bytes)
    {midAbort : Ki2MidAbort ℓ Pt S R.r}
    {mid : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R.r}
    (hMid : Ki2MidHonest ℓ Pt MP R w n qFuel₂ qRes qFin qPostK Sp ws honestIn₂ ch midAbort mid)
    (x₂ : Bytes × Bytes) (hHonX₂ : honestIn₂ ch x₂) (hX₂IO : (BitCodec.encode x₂).length ≤ keyIndNIO n) :
    simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) (mprimStage2Abort ℓ Pt R w n qFuel₂ midAbort x₂) =
      some <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
        (mprimStage2 ℓ Pt R w ws mid x₂ qFuel₂) := by
  refine CoupPure.eq ?_
  have hFin : ∀ b (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp primAnsBudget
        (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp) ∧
          ∃ out tail, ws.cOut.decode outBits = some (out, tail))
        snap (b :: BitCodec.encode x₂) →
      IsQueryBoundP (simulateQ ki2ResP (ki2EvalP w R.finishP R.tFin snap (b :: BitCodec.encode x₂) >>=
          fun p => pure (ws.cOut.decodeOut p.1))) (fun t => t.isRight = true) (rCaps 0) →
      CoupPure Eq
        (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
          (ki2FinishAbort ℓ Pt R w x₂ b (fuel, rem, rCaps, snap)))
        (some <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (simulateQ (embedPrimOnly ℓ Pt) (ki2EvalP w R.finishP R.tFin snap
              (ws.cAOut.encode b ++ ws.cIn₂.encode x₂)) >>=
            fun p => pure (ws.cOut.decodeOut p.1))) := fun b _ _ rCaps snap hFinH hFinQB => by
    rw [hCAOut, hCIn₂, List.singleton_append, simulateQ_bind, map_bind]
    refine ki2PhaseAbortStep ℓ Pt hP hSpqr () R.finishP _ snap (b :: BitCodec.encode x₂) _ _ _
      (fun _ p => pure (ws.cOut.decodeOut p.1)) rCaps hFinH (fun _ => hFinQB) fun _ _ _ _ _ _ => ?_
    simp only [simulateQ_pure, map_pure, hCOut]; exact CoupPure.pure rfl
  rcases midAbort with _ | ⟨b₁, rem₁, rCaps₁, snap₁⟩ | ⟨kq₁, cont₁, rem₁, rCaps₁, snap₁⟩ <;>
    rcases mid with ⟨b₂, snap₂⟩ | ⟨t₂ | kq₂, snap₂, cont₂⟩ <;> try exact False.elim hMid
  · obtain ⟨rfl, rfl, hDoneH, hDoneQB⟩ := hMid
    have hH := hDoneH x₂ (by rw [hCIn₂]; exact hX₂IO); rw [hCAOut, hCIn₂] at hH
    have hQ := hDoneQB x₂ hX₂IO; dsimp only [TwoStageRAMTransducer.eval2Kernel] at hQ
    rw [hCAOut, hCIn₂] at hQ
    exact hFin b₁ 0 rem₁ rCaps₁ snap₁ hH hQ
  · obtain ⟨rfl, rfl, hContEq, hPausedH, hPausedHR, hAdvCont, hQB2⟩ := hMid
    have hContFun : cont₁ = cont₂ := funext hContEq; subst hContFun
    have hPostLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
        (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
        AdvGameBounded (keyIndGame S) fuel rem n
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') →
        RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp primAnsBudget x₂
          fuel rem snap →
        RAMStage2PostLoopHonestResp ws R w RAMMacros.none 2 n PrimAnsHonest fuel rem snap →
        IsQueryBoundP (simulateQ ki2ResP
          (runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') fuel snap >>= fun q =>
            ki2EvalP w R.finishP R.tFin q.2 (ws.cAOut.encode q.1 ++ ws.cIn₂.encode x₂) >>=
              fun r => pure (ws.cOut.decodeOut r.1))) (fun t => t.isRight = true) (rCaps 0) →
        CoupPure Eq
          (simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
            (kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PostStepAbort ℓ Pt R w n x₂)
              (ki2FinishAbort ℓ Pt R w x₂) oa' (fuel, rem, rCaps, snap)))
          (some <$> simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
            (mprimCoinHandleLoop ℓ Pt w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game)
              ws.game ws.cAOut oa' fuel snap >>= fun q =>
              simulateQ (embedPrimOnly ℓ Pt)
                (ki2EvalP w R.finishP R.tFin q.2 (ws.cAOut.encode q.1 ++ ws.cIn₂.encode x₂)) >>=
                fun r => pure (ws.cOut.decodeOut r.1))) := by
      intro oa'; induction oa' using OracleComp.inductionOn with
      | pure b =>
          intro fuel rem rCaps snap _ hPL _ hQB
          have hFH := (match fuel, hPL with | 0, h => h | _ + 1, h => h.1) b
            (by rw [hCAOut]; exact hn1)
          rw [hCAOut, hCIn₂] at hFH
          dsimp only [kiFold, mprimCoinHandleLoop, OracleComp.construct_pure]
          simp only [pure_bind]
          exact hFin b fuel rem rCaps snap hFH (by
            simpa only [simulateQ_pure, runRAMHandleLoop, OracleComp.construct_pure, pure_bind,
              hCAOut, hCIn₂, List.singleton_append] using hQB)
      | query_bind t mx ih =>
          intro fuel rem rCaps snap hAdv hPL hHon hQB; rcases t with u | (mpq | kq)
          · dsimp only [kiFold, mprimCoinHandleLoop, OracleComp.construct_query_bind]
            rw [bind_assoc]
            refine ki2_unif_coup some u _ _ fun v =>
              ih v fuel rem rCaps snap (advGameBounded_unif_step hAdv v) hPL hHon
                (ki2_qb_unif_step (by rwa [simMPrimAdv_inl_bind, runRAMHandleLoop_rand, bind_assoc] at hQB) v)
          · dsimp only [kiFold, mprimCoinHandleLoop, OracleComp.construct_query_bind]
            rw [bind_assoc]
            refine ki2_mprim_coup some mpq _ _ fun a haMem =>
              ih a fuel rem rCaps snap (advGameBounded_mprim_step hAdv haMem) hPL hHon (by
                rw [kiClose_simMPrimAdv_mprim_eq (S := S) MP mpq mx,
                  runRAMHandleLoop_liftComp_bind, liftComp_eq_liftM, bind_assoc] at hQB
                exact ki2_qb_prob_step hQB haMem)
          · have hSimK := kiClose_simMPrimAdv_keyInd_eq (S := S) MP kq mx
            cases fuel with
            | zero =>
                dsimp only [kiFold, ki2PostStepAbort, mprimCoinHandleLoop,
                  OracleComp.construct_query_bind]; simp only [pure_bind, hCAOutDef]
                have hFH := hPL false (by rw [hCAOut]; exact hn1); rw [hCAOut, hCIn₂] at hFH
                exact hFin false 0 rem rCaps snap hFH (by
                  rw [hSimK, runRAMHandleLoop_query_zero] at hQB
                  simpa [hCAOutDef, hCAOut, hCIn₂] using hQB)
            | succ fuel' =>
                obtain ⟨hFitK, hRemPos, hAdvNext⟩ := advGameBounded_keyInd_step hAdv
                have hPostH := hPL.2 kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos
                  (by rw [hGame]; exact hFitK)
                rw [hGame] at hPostH
                have hEncEq : ws.game.encQ kq = BitCodec.encode kq := by rw [hGame]; rfl
                have hStepEq : stepFuel w R.tPost R.tPostK ws.game kq =
                    stepFuel w R.tPost R.tPostK (keyIndGame S) kq := by rw [hGame]
                have hDecEq : ∀ bs, ws.game.decR kq bs = (keyIndGame S).decR kq bs :=
                  fun _ => by rw [hGame]
                dsimp only [kiFold, ki2PostStepAbort, mprimCoinHandleLoop,
                  OracleComp.construct_query_bind]
                simp only [show ¬(rem (keyIndQueryKind kq) = 0) by omega, ↓reduceIte, hEncEq,
                  hStepEq]
                rw [bind_assoc, simulateQ_bind, map_bind]
                refine ki2PhaseAbortStep ℓ Pt hP hSpqr () R.handlePostP _ snap (BitCodec.encode kq)
                  _ _ _
                  (fun _ p => runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
                      (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
                      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                        (mx ((keyIndGame S).decR kq p.1))) fuel' p.2 >>= fun q =>
                    ki2EvalP w R.finishP R.tFin q.2 (ws.cAOut.encode q.1 ++ ws.cIn₂.encode x₂) >>=
                      fun r => pure (ws.cOut.decodeOut r.1))
                  rCaps hPostH
                  (fun _ => by
                    rw [hSimK, runRAMHandleLoop_query_succ, bind_assoc] at hQB
                    simpa only [hEncEq, hStepEq, hDecEq] using hQB)
                  fun outBits c_end rCaps' hPost hMem hQBNext => ?_
                have hResp := hHon kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos
                  (by rw [hGame]; exact hFitK) (outBits, ⟨c_end.data, c_end.touched⟩)
                  (by rw [hStepEq, hEncEq]; exact hMem)
                rw [hGame] at hResp; obtain ⟨hCan, hLen, hHonNext⟩ := hResp
                dsimp only; simp only [hLen, eq_true hCan, ↓reduceDIte]; rw [hDecEq]
                exact ih ((keyIndGame S).decR kq outBits) fuel'
                  (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) rCaps'
                  ⟨c_end.data, c_end.touched⟩ (hAdvNext _) hPost.2.2 hHonNext (hQBNext ())
    have hResH := hPausedH x₂ (by rw [hCIn₂]; exact hX₂IO); rw [hCIn₂] at hResH
    have hDecEq : ∀ bs, ws.game.decR kq₁ bs = (keyIndGame S).decR kq₁ bs := fun _ => by rw [hGame]
    dsimp only [mprimStage2Abort, mprimStage2]; rw [hCIn₂, simulateQ_bind, map_bind]
    refine ki2PhaseAbortStep ℓ Pt hP hSpqr () R.resumeP _ snap₁ (BitCodec.encode x₂) _ _ _
      (fun _ p => runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (cont₁ ((keyIndGame S).decR kq₁ p.1))) qFuel₂ p.2 >>= fun q =>
        ki2EvalP w R.finishP R.tFin q.2 (ws.cAOut.encode q.1 ++ ws.cIn₂.encode x₂) >>=
          fun r => pure (ws.cOut.decodeOut r.1))
      rCaps₁ hResH
      (fun _ => by
        have hQ := hQB2 x₂ hX₂IO; dsimp only [TwoStageRAMTransducer.eval2Kernel] at hQ
        simpa only [hCIn₂, hDecEq, bind_assoc] using hQ)
      fun respBits c_res rCaps₂ hPost hMem hQBNext => ?_
    have hResp := hPausedHR x₂ hHonX₂ (respBits, ⟨c_res.data, c_res.touched⟩)
      (by rw [hCIn₂]; exact hMem)
    rw [hGame] at hResp; obtain ⟨hCan, hLen, hHonPost⟩ := hResp
    dsimp only; simp only [hLen, eq_true hCan, ↓reduceDIte]; rw [hDecEq, ← hCIn₂ x₂]
    exact hPostLoop (cont₁ ((keyIndGame S).decR kq₁ respBits)) qFuel₂ rem₁ rCaps₂
      ⟨c_res.data, c_res.touched⟩ (hAdvCont _) hPost.2.2 hHonPost (hQBNext ())

end SemanticAbort

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2
