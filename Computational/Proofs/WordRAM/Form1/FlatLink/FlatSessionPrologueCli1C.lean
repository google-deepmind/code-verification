/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import FlatCliSpec, FlatCliCtx, flatCliProlCode, flatCliStage1Comp appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybS0CapBudget, hybLiftMP_adv, hybLiftMP_coin appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import TopPrologue, topSlot28 appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` CLI 2-Stage Session Prologue — Stage-1 Execution & `TopPrologue` (`FlatSessionPrologueCli1C`)

Completes the Stage-1 execution proof for the 2-stage CLI flat session prologue
(`A → R₁ (adapter) → R₂ (prefixRed) → Session (≤ 8 stages)`) by instantiating the unified
`flatCliR1Exec_gen` and `flatCliAdvLoop_exec_gen` engines from `FlatSessionPrologueCli1B`:
1. `Cli1CCtx.execR1`: Stage-1 `R₁` phase execution (`initP`, `handleP`, `finishP`) routing `G₁`
   queries through `R₂.handlePreP` + `flatPreExitCode` (handling pause, fuel-zero, and Catch-C abort).
2. `Cli1CCtx.execFinRun` & `Cli1CCtx.execAdvLoop`: Stage-1 adversary loop (`p_A` / `R₁.handleP` /
   `R₁.finishP` / `R₂.chDoneP`).
3. `flatCliProl_exec`, `flatCliPrologue`, `flatCliPrologue_adv`, `flatCliPrologue_coin`: exported
   `TopPrologue` instances at any `depth ≤ 8`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1C

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrBits ramLoad ramRunHaltsAt ramRunPhase ramRunWithin restrictAnsAt
  specAnsAt stepFuel unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_sys clsPredOne clsPredTwoSum
  exec_branch_eq_false exec_branch_eq_true fA fR fR_ne_fA linkRegs packBits_length
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad regALen regAOut regAPtr regBank regCur
  regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW
  regZero sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr wordsFor_le_self
  wordsFor_mono wordsFor_succ wordsFor_zero writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel advQuerySitesAux
  compileAdvUnit unpackWords_writeWords_packBits zeroWordsCode zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_length
  regHubCaller)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg isHubSavedReg_fA
  isHubSavedReg_fR isHubSavedReg_otherCap)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow bankSz
  ctxSlotAddr foldSub hrChain hubBuf1Addr hubBuf2Addr immCapC rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB foldSub_bind foldSub_pure)
open Computational.Proofs.WordRAM.Link.BankedChainStages (shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (TopPrologue topSlot28)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybLiftMP_adv hybLiftMP_coin
  hybS0CapBudget)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat embFlatR1 embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl
  embFlatR1_ne_sys embFlatR2 embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl embFlatR2_ne_sys fAAdv
  fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel1P fcFuel2P
  fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet fcR2SavePh
  flatCtrl flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatExtractCtx768Code
  flatExtractCtx768Code_length flatHybCallCode flatHybCallCode_length flatHybMPrimEnv_adv
  flatHybMPrimEnv_coin flatLoadEmptyCode flatLoadEmptyCode_length flatProlPreCode
  flatProlPreCode_exec flatProlPreCode_length flatRShift flatSlot flatSlot_end_le_four_bank
  flatSlot_ge_three_bank isHubSavedReg_flatCtrl ramRunHaltsFlat ramRunHaltsFlat_mono relocCallUnit2A
  relocCallUnit2ALen relocCallUnit2A_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_exec_fuelZero flatAdvHaltCode_exec_halt flatAdvHaltCode_length flatAdvQBridgeCode
  flatAdvQBridgeCode_length flatAdvQRetCode flatAdvQRetCode_length flatPreExitCode
  flatPreExitCode_exec flatPreExitCode_length flatR1GameQCode flatR1GameQCode_length
  flatR1GameRetCode flatR1GameRetCode_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatR2PrimLayout
  FlatR2Stage1Env RAMKindBudgetAt advQuerySitesAux_findIdx_eq advUnitLenF
  compileAdvUnit_length_eq_advUnitLenF exec_constPairs flatAbortStage1_exec
  flatExtractCtx_and_jump_exec flatLiftStage1ToOut_eq_foldSub flatLoadEmptyCode_exec_gsi
  flatModelDispR_ge_cd flatModelDispR_ge_init flatModelDispR_ge_pre flatR2QBufOK
  foldl_update_eq_of_not_mem ramLoad_empty_ok zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx FlatCliMid
  FlatCliPausedFinValid FlatCliPausedHandleValid FlatCliPausedInitValid FlatCliPausedR1OK
  FlatCliSpec RemDecN flatCliAdvQCost flatCliBaseInitP0 flatCliDfltCtx flatCliDispR1 flatCliDispR2
  flatCliInitP0 flatCliMinCost flatCliMinCost_done_le flatCliMinCost_pausedFin_le
  flatCliMinCost_pausedHandle_le flatCliMinCost_pausedInit_le flatCliPausedR1Base
  flatCliPrimStepCost1 flatCliPrimStepCost2 flatCliR1G1StepCost flatCliRemTime
  flatCliResumeOverhead flatCliSessStepCost flatCliStage1Fixed flatCliTotalTime flatR1QBufOK
  remDecN_pos remDecN_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (flatCliDispR1_ge_fin
  flatCliDispR1_ge_handle flatCliDispR1_ge_init flatCliProlCode flatCliProlCode_instrBits_le
  flatCliProlCode_length flatCliProlCode_progAllowed flatCliProlLen flatCliProlRetTargets
  flatCliProlRetTargets_bounds flatCliStage1AdvLoop flatCliStage1Comp flatCliStage1FinRun
  flatCliStage1R1Run flatCliStage1Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (fAAdv_ne_capReg
  fAAdv_ne_sysReg flatEvalRAMPhase_eq_runWithin flatOutR_lt_of_ico_cons flatR1GameQ_mem_props
  flatRamLoad_props fsp_mkGInv_frame fsp_notMem5_cap fsp_notMem5_fA
  ramStepWithin_det_spec_change_fl ramStepWithin_halt_spec_change_fl
  ramStepWithin_rand_spec_change_fl regHubCaller_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (fR_val reg_ne_of_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B (FlatCliCfg
  FlatCliR1CoreEnv FlatCliR1MemFrame FlatCliR1RegFrame embFlatR1_ne_hubCaller
  embFlatR2_ne_hubCaller fAAdv_ne_hubCaller flatCap_ne_ctrl flatCap_ne_hubCaller flatCap_ne_r1
  flatCap_ne_sys flatCap_notMem_adv4 flatCap_notMem_advHalt flatCap_notMem_advRet
  flatCap_notMem_r1GameQ flatCliAdvLoop_exec_gen flatCliR1Exec_gen flatCtrl_ne_hubCaller
  flatFA_notMem_adv4 flatFA_notMem_advHalt flatFA_notMem_advRet flatFA_notMem_r1GameQ
  flatFR_ne_ctrl flatFR_ne_fAAdv flatFR_ne_r1 flatFR_ne_sys flatFR_notMem_adv4
  flatFR_notMem_advHalt flatFR_notMem_advRet flatSys_ne_tmp1)

/-! ## §1. Frame Helpers & Stage-1 Context (`Cli1CCtx`) -/

section CliStage1Priv

private theorem progAt_fl_cons {r : ℕ} {p a : RAMProgram r} {ls : List (RAMProgram r)}
    {off : ℕ} (next : ℕ) (h : ProgAt p off (a :: ls).flatten) (hOff : off + a.length = next) :
    ProgAt p off a ∧ ProgAt p next ls.flatten := by
  have ⟨h1, h2⟩ := ProgAt.split_append h; exact ⟨h1, hOff ▸ h2⟩

private theorem memFr_hi {w slotWords a : ℕ} (h1 : 4 * bankSz w ≤ a) (h2 : a < 12 * bankSz w) :
    FlatCliR1MemFrame w slotWords a :=
  Or.inr (Or.inr (Or.inl ⟨h1, by unfold hubBuf1Addr; omega⟩))

private theorem memFr_t28 {w slotWords j : ℕ} (G_geom : BankGeom w slotWords) :
    FlatCliR1MemFrame w slotWords (topSlot28 w slotWords + j) :=
  Or.inr (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))

private theorem memFr_out1 {w slotWords a : ℕ} (ha : FlatCliR1MemFrame w slotWords a) :
    a < bankSz w ∨ bankSz w + bankSz w ≤ a := by
  rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ | h
  · exact Or.inl h
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by unfold hubBuf2Addr at h; omega)

private theorem memFr_out3 {w slotWords a : ℕ} (G_geom : BankGeom w slotWords)
    (ha : FlatCliR1MemFrame w slotWords a) :
    a < flatSlot w slotWords 3 ∨ flatSlot w slotWords 3 + slotWords ≤ a := by
  have hS3G := flatSlot_ge_three_bank w slotWords 3
  have hS3E := flatSlot_end_le_four_bank G_geom (s := 3) (by decide)
  rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩ | h
  · exact Or.inl (by omega)
  · exact Or.inl (by unfold flatSlot at h ⊢; omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by unfold hubBuf2Addr at h; omega)

private theorem memFr_out1_2 {w slotWords a : ℕ} (ha : FlatCliR1MemFrame w slotWords a) :
    a < bankSz w ∨ 2 * bankSz w ≤ a := by
  rcases memFr_out1 ha with h | h; exact Or.inl h; exact Or.inr (by omega)

private theorem memFr_out2 {w slotWords a : ℕ} (G_geom : BankGeom w slotWords)
    (ha : FlatCliR1MemFrame w slotWords a) :
    a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨ hubBuf2Addr w + bankSz w ≤ a := by
  have hS2E := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
  rcases ha with h | ⟨h, _⟩ | ⟨h, h2⟩ | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨h, by unfold hubBuf1Addr; omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, h2⟩)
  · exact Or.inr (Or.inr h)

private theorem memFr_out_hub {w slotWords a : ℕ} (G_geom : BankGeom w slotWords)
    (ha : FlatCliR1MemFrame w slotWords a) :
    a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a := by
  have hS2E := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
  rcases ha with h | ⟨_, _⟩ | ⟨_, h⟩ | h
  · exact Or.inl (by unfold hubBuf1Addr; omega)
  · exact Or.inl (by unfold hubBuf1Addr; omega)
  · exact Or.inl h
  · exact Or.inr h

private theorem regFr_ne_tmp1 {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (h : FlatCliR1RegFrame hr₁ hr₂ rg) :
    rg ≠ regTmp1 := by
  have hH := h.1; simp only [IsHubSavedReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hH
  exact hH.2.2.2.2.2.2.2.2.1

private theorem regFr_ne_aLen {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (h : FlatCliR1RegFrame hr₁ hr₂ rg) :
    rg ≠ regALen := by
  have hH := h.1; simp only [IsHubSavedReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hH
  exact hH.2.2.2.2.1

private theorem mul_sub_succ_split (c n k : ℕ) (h : k + 1 ≤ n) :
    c * (n - k) = c + c * (n - (k + 1)) := by
  rw [show n - k = 1 + (n - (k + 1)) by omega, Nat.mul_add, Nat.mul_one]

private theorem progAt_append_c1c {r : ℕ} {p a b : RAMProgram r} {off off' : ℕ}
    (ha : ProgAt p off a) (hb : ProgAt p off' b) (hOff : off + a.length = off') :
    ProgAt p off (a ++ b) := by
  intro i hi
  by_cases h : i < a.length
  · rw [List.getElem_append_left h]; exact ha i h
  · rw [List.getElem_append_right (Nat.le_of_not_lt h),
      show off + i = off' + (i - a.length) by omega]
    exact hb (i - a.length) (by rw [List.length_append] at hi; omega)

private theorem flatCliR1RegFrame_flatCtrl {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    (ci : ℕ) (hci : ci < 32 := by decide)
    (hNot : ci ∉ ([0, 1, 8, 13, 14, 15, 20] : List ℕ) := by decide) :
    FlatCliR1RegFrame (r_A := r_A) hr₁ hr₂ (flatCtrl ci hci) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
  rcases hNot with ⟨n0, n1, n8, n13, n14, n15, n20⟩
  exact ⟨isHubSavedReg_flatCtrl 0 ci hci, flatCtrl_ne_sys ci hci 10 (by decide),
    flatCtrl_ne_sys ci hci 13 (by decide), flatCtrl_ne_hubCaller ci hci,
    fun i => (embFlatR1_ne_flatCtrl hr₁ i ci hci).symm,
    fun i => (embFlatR2_ne_flatCtrl hr₂ i ci hci).symm,
    flatCtrl_ne_flatCtrl hci (by decide) n0, flatCtrl_ne_flatCtrl hci (by decide) n1,
    flatCtrl_ne_flatCtrl hci (by decide) n8, flatCtrl_ne_flatCtrl hci (by decide) n13,
    flatCtrl_ne_flatCtrl hci (by decide) n14, flatCtrl_ne_flatCtrl hci (by decide) n15,
    flatCtrl_ne_flatCtrl hci (by decide) n20, flatCtrl_ne_sys ci hci 3 (by decide)⟩

private theorem flatCliR1RegFrame_fAAdv {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    (j : Fin r_A) : FlatCliR1RegFrame (r_A := r_A) hr₁ hr₂ (fAAdv j) :=
  ⟨isHubSavedReg_fA hrChain 0 _, fAAdv_ne_sysReg j 10 (by decide),
   fAAdv_ne_sysReg j 13 (by decide), fAAdv_ne_hubCaller j,
   fun i => (embFlatR1_ne_fAAdv hr₁ i j).symm, fun i => (embFlatR2_ne_fAAdv hr₂ i j).symm,
   (flatCtrl_ne_fAAdv 0 (by decide) j).symm, (flatCtrl_ne_fAAdv 1 (by decide) j).symm,
   (flatCtrl_ne_fAAdv 8 (by decide) j).symm, (flatCtrl_ne_fAAdv 13 (by decide) j).symm,
   (flatCtrl_ne_fAAdv 14 (by decide) j).symm, (flatCtrl_ne_fAAdv 15 (by decide) j).symm,
   (flatCtrl_ne_fAAdv 20 (by decide) j).symm, fAAdv_ne_sysReg j 3 (by decide)⟩

private theorem flatCliR1RegFrame_fR {r_A r₁ r₂ depth : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    (_hd : depth ≤ 8) (i : Fin rChain) (h1 : 128 ≤ i.val) (_h2 : i.val < 128 + 256 * depth) :
    FlatCliR1RegFrame (r_A := r_A) hr₁ hr₂ (fR i) :=
  ⟨isHubSavedReg_fR hrChain 0 i (by omega) (by omega), flatFR_ne_sys i 10 (by decide),
   flatFR_ne_sys i 13 (by decide), reg_ne_of_val (by rw [fR_val, regHubCaller_val]; omega),
   fun j => flatFR_ne_r1 i j, fun j => fR_ne_fA i _,
   flatFR_ne_ctrl i 0 (by decide), flatFR_ne_ctrl i 1 (by decide), flatFR_ne_ctrl i 8 (by decide),
   flatFR_ne_ctrl i 13 (by decide), flatFR_ne_ctrl i 14 (by decide), flatFR_ne_ctrl i 15 (by decide),
   flatFR_ne_ctrl i 20 (by decide), flatFR_ne_sys i 3 (by decide)⟩

private theorem flatCliR1RegFrame_notMem_qRegs {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (h : FlatCliR1RegFrame hr₁ hr₂ rg) :
    rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := by
  have hHub := h.1
  simp only [IsHubSavedReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hHub ⊢
  exact ⟨h.2.1, hHub.2.2.2.2.1, hHub.2.2.2.2.2.1, h.2.2.1, hHub.2.2.2.2.2.2.2.2.1⟩

private theorem flatCliR1RegFrame_notMem_r1GameQ {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (h : FlatCliR1RegFrame hr₁ hr₂ rg) :
    rg ∉ ([fcFuel1P, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
      regOutPtr, regOutLen, regStage, regALen, regBank,
      regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
  rcases h with ⟨hHub, _, _, _, _, _, _, _, hF1, hSO, hSR, hSL, hPh2, hBk⟩
  simp only [IsHubSavedReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hHub ⊢
  exact ⟨hF1, hSO, hSR, hSL, hPh2, hHub.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.1, hHub.2.2.2.1,
    hHub.2.2.2.2.1, hBk, hHub.2.2.2.2.2.2.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hHub.2.2.2.2.2.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.2.1,
    hHub.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem flatCliR1RegFrame_notMem_preExit {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (h : FlatCliR1RegFrame hr₁ hr₂ rg)
    (hNeP : rg ≠ fcPaused) :
    rg ∉ ([fcPaused, regAPtr, regALen, regOutPtr, regOutLen, regStage,
      regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
  have hHub := h.1
  simp only [IsHubSavedReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hHub ⊢
  exact ⟨hNeP, h.2.1, hHub.2.2.2.2.1, hHub.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.1, hHub.2.2.2.1,
    hHub.2.2.2.2.2.2.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.2.2.2.2.2, hHub.2.2.2.2.2.2.2.2.2.2.2.1,
    hHub.2.2.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem flatCliR1RegFrame_notMem_gameRet {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (h : FlatCliR1RegFrame hr₁ hr₂ rg) :
    rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) := by
  have hHub := h.1
  simp only [IsHubSavedReg, List.mem_cons, List.not_mem_nil, or_false, not_or] at hHub ⊢
  exact ⟨hHub.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.1, hHub.2.2.2.1, hHub.2.2.2.2.1,
    hHub.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.2.2.2.1,
    hHub.2.2.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.2.1, hHub.2.2.2.2.2.2.2.2.2.2.1, h.2.2.1⟩

private theorem flatCap_notMem_preExit {r_A : ℕ} (cls : Fin 4) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
      ([fcPaused, regAPtr, regALen, regOutPtr, regOutLen, regStage,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨flatCap_ne_ctrl cls 2 (by decide), flatCap_ne_sys cls 10 (by decide),
    flatCap_ne_sys cls 11 (by decide), flatCap_ne_sys cls 14 (by decide),
    flatCap_ne_sys cls 15 (by decide), flatCap_ne_sys cls 5 (by decide),
    flatCap_ne_sys cls 20 (by decide), flatCap_ne_sys cls 21 (by decide),
    flatCap_ne_sys cls 19 (by decide), flatCap_ne_sys cls 16 (by decide),
    flatCap_ne_sys cls 17 (by decide), flatCap_ne_sys cls 18 (by decide)⟩

private theorem flatFA_notMem_preExit {r_A : ℕ} (k : Fin (flatRShift + r_A))
    (hk : fA (r_R := rChain) k ≠ fcPaused) :
    fA (r_R := rChain) k ∉
      ([fcPaused, regAPtr, regALen, regOutPtr, regOutLen, regStage,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨hk, (sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm,
    (sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm,
    (sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm,
    (sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm⟩

private theorem pausedR1_outR_lt_bankSz {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ w T₁ n_1 K₁ qG_max fuelR1 qP_u qG_u wP_u : ℕ}
    {p₁ : RAMProgram r₁} {ansG1 : G₁.Domain → ℕ} {kindOf1 : G₁.Domain → Fin K₁}
    {g1KindOK : Fin K₁ → Prop} {g1q : G₁.Domain} {c_R1 : RAMCfg r₁}
    {ptr1 len1 outR1 outLen1 : Fin r₁} {rem₁_start rem₁ : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot r₁ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hw0 : 0 < w) (hShortNEG1 : ShortAnsNonemptyAt G₁ ansG1)
    (hPaused : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
      g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_start rem₁ post₁) :
    c_R1.data.regs outR1 < bankSz w := by
  obtain ⟨a₁, ha₁⟩ := hShortNEG1 g1q
  exact flatOutR_lt_of_ico_cons hw0 (hPaused.2.2 a₁ ha₁).2.2.2.1

private theorem flatCli_t28_congr {In_top : Type} [BitCodec In_top]
    {w slotWords inBitLen : ℕ} {saveTopSlot28 : Bool} {x : In_top}
    {mem₁ mem₂ : ℕ → ℕ}
    (h1 : saveTopSlot28 = true →
      unpackWords w mem₁ (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hEq : ∀ j, j < wordsFor w inBitLen → mem₂ (topSlot28 w slotWords + j) = mem₁ (topSlot28 w slotWords + j)) :
    saveTopSlot28 = true →
      unpackWords w mem₂ (topSlot28 w slotWords) inBitLen = BitCodec.encode x := fun hS =>
  (unpackWords_congr w (topSlot28 w slotWords) inBitLen hEq).trans (h1 hS)

private theorem mk_flatCliPausedR1Base {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A r₁ r₂ K₁ w slotWords T₁ n_1 nAns_1 qG_max fuelR1 qP_u qG_u wP_u k1 phVal : ℕ}
    {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {p₁ : RAMProgram r₁} {ansG1 : G₁.Domain → ℕ} {kindOf1 : G₁.Domain → Fin K₁}
    {g1KindOK : Fin K₁ → Prop} {g1q : G₁.Domain} {snap₂ : RAMSnapshot r₂} {c_R1 : RAMCfg r₁}
    {ptr1 len1 outR1 outLen1 : Fin r₁} {rem₁_start rem₁ : Fin K₁ → ℕ}
    {post₁ : List Bool → RAMSnapshot r₁ → ℕ → ℕ → ℕ → ℕ → Prop}
    {c_pe c_nxt : FlatCliCfg r_A}
    (G_geom : BankGeom w slotWords) (hShortNEG1 : ShortAnsNonemptyAt G₁ ansG1)
    (hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords)
    (hPausedR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
      g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_start rem₁ post₁)
    (hFitsS2' : RAMDataFits w snap₂.data) (hFitsR1 : RAMDataFits w c_R1.data)
    (hSite1 : ∃ hk1 : k1 < (advQuerySitesAux 0 p₁).length, (advQuerySitesAux 0 p₁)[k1] = (c_R1.pc, ptr1, len1, outR1, outLen1))
    (hpQ1 : p₁[c_R1.pc]? = some (.query ptr1 len1 outR1 outLen1))
    (hLenEq1 : c_R1.data.regs len1 = (BitCodec.encode g1q).length + 1)
    (hLenLe1 : (BitCodec.encode g1q).length ≤ n_1)
    (hPreT1 : c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) ≤ T₁) (hQ1 : c_R1.queries + 1 ≤ T₁)
    (hFitQ1 : Fits w (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)))
    (hIco1 : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)), x < bankSz w)
    (hP1Pe : c_pe.data.regs fcPaused = 1) (hPhNxt : c_nxt.data.regs fcR1SavePh = phVal)
    (hSOPe : c_pe.data.regs fcR1SaveOut = bankSz w + c_R1.data.regs outR1)
    (hSRPe : c_pe.data.regs fcR1SaveRet = k1) (hSLPe : c_pe.data.regs fcR1SaveQLen = c_R1.data.regs len1)
    (hUnpS2 : unpackWords w c_pe.data.mem (flatSlot w slotWords 2) (c_R1.data.regs len1) = true :: BitCodec.encode g1q)
    (hR1Pe : ∀ i : Fin r₁, c_pe.data.regs (embFlatR1 hr₁ i) = c_R1.data.regs i)
    (hMem1Pe : ∀ u < bankSz w, c_pe.data.mem (bankSz w + u) = c_R1.data.mem u)
    (hR2Pe : ∀ i : Fin r₂, c_pe.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i)
    (hMem2Pe : ∀ u < bankSz w, c_pe.data.mem (2 * bankSz w + u) = snap₂.data.mem u)
    (hMemNxtOut : ∀ a < 12 * bankSz w, c_nxt.data.mem a = c_pe.data.mem a)
    (hFrNxt : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_nxt.data.regs rg = c_pe.data.regs rg) :
    flatCliPausedR1Base w slotWords n_1 p₁ T₁ hr₁ hr₂ phVal g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 c_nxt.data.mem (fun k => c_nxt.data.regs (fA k)) :=
  ⟨(hFrNxt fcPaused (by simp [fcPaused, flatCtrl_ne_sys])).trans hP1Pe, hPhNxt,
   fun i => (hFrNxt (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys])).trans (hR2Pe i),
   fun u hu => (hMemNxtOut _ (by omega)).trans (hMem2Pe u hu),
   fun i => (hFrNxt (embFlatR1 hr₁ i) (by simp [embFlatR1_ne_sys])).trans (hR1Pe i),
   fun u hu => (hMemNxtOut _ (by omega)).trans (hMem1Pe u hu),
   pausedR1_outR_lt_bankSz (by have := G_geom.hw_lo; omega) hShortNEG1 hPausedR1,
   (hFrNxt fcR1SaveOut (by simp [fcR1SaveOut, flatCtrl_ne_sys])).trans hSOPe,
   (hFrNxt fcR1SaveRet (by simp [fcR1SaveRet, flatCtrl_ne_sys])).trans hSRPe,
   (hFrNxt fcR1SaveQLen (by simp [fcR1SaveQLen, flatCtrl_ne_sys])).trans hSLPe,
   by rw [← hUnpS2]; refine unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj => ?_
      have hS2End := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
      have hWL := (wordsFor_mono w (n₁ := c_R1.data.regs len1) (n₂ := n_1 + nAns_1 + 2) (by omega)).trans hSlotG1
      exact hMemNxtOut _ (by omega),
   hFitsS2', hFitsR1, hSite1, hpQ1, hLenEq1, hLenLe1, hPreT1, hQ1, hFitQ1, hIco1⟩

variable {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  {spec_out : OracleSpec ιOut}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {Pt : Type} [BitCodec Pt] {In_top : Type} [BitCodec In_top]
  {ℓ r_A K₀ K₁ w slotWords inBitLen T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot
    W_P1_tot n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax
    n_sess nAns_sess depth callerBase maxTime abortPC dPC faultPC nextPC : ℕ}
  {ans_A : G₀.Domain → ℕ} {ansG1 : G₁.Domain → ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {saveTopSlot28 : Bool}
  {p_A : RAMProgram r_A} {dOut : Bool} {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
  {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
  {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
  {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
  {g1KindFin : Fin K₁ → Prop}
  {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
  {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {preRets postRets r2DispPCs r1DispPCs : List ℕ}
  {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}

private theorem hR2PreSpec_of_S {G_geom : BankGeom w slotWords}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
      InvPost InvFin) :
    ∀ (qFuel₁' : ℕ) (rem₁ : Fin K₁ → ℕ) (tR2 qP2 wP2 : ℕ) (snap₂ : RAMSnapshot R₂.r)
      (g1q : G₁.Domain),
      InvPre (qFuel₁' + 1) rem₁ tR2 qP2 wP2 snap₂ → (BitCodec.encode g1q).length ≤ n_1 →
      0 < rem₁ (kindOf1 g1q) →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R₂.handlePreP
        (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q) (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q)
        (bankSz w) (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
        (fun outBits snap₂' tU qP qG wP =>
          qG = 0 ∧ tU ≤ tR2 ∧ qP ≤ qP2 ∧ wP ≤ wP2 ∧
          match outBits with
          | [] => True
          | true :: chBits => chBits.length ≤ nChMax ∧
              (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
              InvPaused g1q (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1))
                (tR2 - tU) (qP2 - qP) (wP2 - wP) snap₂'
          | false :: respBits => respBits.length ≤ ansG1 g1q ∧
              BitCodec.encode (⟨g1q, ws₂.game.decR g1q respBits⟩ :
                Σ q : G₁.Domain, G₁.Range q) = BitCodec.encode g1q ++ respBits ∧
              InvPre qFuel₁' (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1))
                (tR2 - tU) (qP2 - qP) (wP2 - wP) snap₂')
        snap₂ (BitCodec.encode g1q) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ n_sess qPredSess false) R₂.handlePreP
        (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)
        snap₂ (BitCodec.encode g1q) := by
  intro qF r1 t2 q2 w2 sn2 g1q hI hL hR
  obtain ⟨⟨c₀, hLoad, hH⟩, hC⟩ := S.hR2Pre qF r1 t2 q2 w2 sn2 g1q hI hR hL
  refine ⟨⟨c₀, hLoad, ramRunHaltsFlat_mono (fun out sn t qP qG wP h => ?_) hH⟩, hC⟩
  cases out with
  | nil => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩
  | cons b tl => cases b <;> exact h

private structure Cli1CCtx
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
      r1HaltPC uR2PrePC preAbortChkPC preExitPC uR2CDPC extractCtxPC abortStage1PC : ℕ}
    {β : Type}
    (inBitLen depth nextPC : ℕ) (saveTopSlot28 : Bool)
    (EC : FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
      Q_P1_tot 8 (by decide) ansG1 ansOut mode clsP p abortPC dPC faultPC preRets postRets HE
      R₁ hr₁ R₂ hr₂ r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC
      r2DispIdxPC r1DispIdxPC (r1HaltPC + 6) r2DispPCs r1DispPCs)
    (S : FlatCliSpec EC.G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
      qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
    (Rel_final : Option (List Bool × FlatCliCfg r_A) → β → Prop)
    (postReserve extraSubTime extraSubQ : ℕ) (x : In_top)
    (K_next : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (cap1 : ℕ) where
  hd : depth ≤ 8
  hR2PreEq : uR2PrePC = r1QRouterPC + 87
  hPreExEq : preExitPC = preAbortChkPC + 1
  hUCDPC : r1HaltPC + 12 = uR2CDPC
  hR2Disp1 : r2DispPCs[1]'(by have := EC.hR2DispLen; omega) = relocCallDispPC2 uR2PrePC R₂.handlePreP
  hR2Disp2 : r2DispPCs[2]'(by have := EC.hR2DispLen; omega) = relocCallDispPC2 uR2CDPC R₂.chDoneP
  hProgR2Pre : ProgAt p uR2PrePC
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2PrePC r2PrimCallPC preAbortChkPC faultPC R₂.handlePreP)
  hpAbChk : p[preAbortChkPC]? = some (.branch (.eq regALen regZero) abortStage1PC)
  hProgPreEx : ProgAt p preExitPC (flatPreExitCode w slotWords preExitPC extractCtxPC r1GameRetPC)
  hProgR1Halt : ProgAt p r1HaltPC (flatAdvHaltCode (2 * bankSz w) 2 r1HaltPC fcBit2 fcR2SavePh)
  hProgCD : ProgAt p uR2CDPC
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2CDPC r2PrimCallPC extractCtxPC faultPC R₂.chDoneP)
  hProgExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC)
  hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC)
  hProgAbZero : ProgAt p abortStage1PC
    (zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768) abortStage1PC)
  hpAbSet : p[abortStage1PC + 6]? = some (.const fcPaused 2)
  hpAbJmp : p[abortStage1PC + 7]? = some (.jump nextPC)
  hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords
  hCont : ∀ (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (cap0' cap1' : ℕ) (c_next : FlatCliCfg r_A),
    GlobalStateInv w c_next →
    InitBelow w (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
      kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
      counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
      InvR1 InvPaused InvDone o) depth c_next →
    c_next.pc = nextPC →
    c_next.data.regs (capReg 0) = cap0' → c_next.data.regs (capReg 1) = cap1' → cap1' = cap1 →
    (saveTopSlot28 = true →
      unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
    c_next.time + (flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A
      kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1
      counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot
      n_sess nAns_sess InvR1 InvPaused InvDone o + extraSubTime) + postReserve ≤ maxTime →
    c_next.queries + (Q_P1_tot + Q_P2_tot + extraSubQ) ≤ 2 * (Q_P1_tot + Q_P2_tot) + extraSubQ →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_next))
      (K_next o)

section Cli1CCtxMethods

variable {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
  {r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
    r1HaltPC uR2PrePC preAbortChkPC preExitPC uR2CDPC extractCtxPC abortStage1PC : ℕ}
  {β : Type}
  {EC : FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
    Q_P1_tot 8 (by decide) ansG1 ansOut mode clsP p abortPC dPC faultPC preRets postRets HE
    R₁ hr₁ R₂ hr₂ r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC
    r2DispIdxPC r1DispIdxPC (r1HaltPC + 6) r2DispPCs r1DispPCs}
  {S : FlatCliSpec EC.G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
    qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
    InvR1 InvPre InvPaused InvDone InvPost InvFin}
  {Rel_final : Option (List Bool × FlatCliCfg r_A) → β → Prop}
  {postReserve extraSubTime extraSubQ : ℕ} {x : In_top}
  {K_next : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}
  {cap1 : ℕ}

local notation "execQ" c:max =>
  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c)
local notation "CQB" c0:max c1:max lhs:max rhs:max =>
  CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final c0 c1 lhs rhs
local notation "foldS1" comp:max =>
  foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
    (fun o _ => K_next o) (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) comp) ()
local notation "initP0C" o:max =>
  flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
    kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
    counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
    InvR1 InvPaused InvDone o
local notation "baseInitP0C" =>
  flatCliBaseInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
    kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
    counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
    InvR1 InvPaused InvDone
local notation "minCostC" o:max =>
  flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A
    kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1
    counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot
    n_sess nAns_sess InvR1 InvPaused InvDone o
local notation "remTmC" a1:max a2:max a3:max a4:max a5:max a6:max a7:max a8:max a9:max =>
  flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
    a1 a2 a3 a4 a5 a6 Q_G2_tot a7 a8 a9
local notation "C1Ctx" =>
  Cli1CCtx (uR2PrePC := uR2PrePC) (preAbortChkPC := preAbortChkPC) (preExitPC := preExitPC)
    (uR2CDPC := uR2CDPC) (extractCtxPC := extractCtxPC) (abortStage1PC := abortStage1PC)
    inBitLen depth nextPC saveTopSlot28 EC S Rel_final postReserve extraSubTime extraSubQ x K_next cap1
local notation "r1Cost" t1:max qp1:max qg1:max wp1:max =>
  (2 * t1 + flatCliPrimStepCost1 callerBase R₁ * qp1 +
    flatCliR1G1StepCost w n_1 nAns_1 R₁ * qg1 + 12 * wp1)
local notation "r2Cost" t2:max qp2:max wp2:max =>
  (2 * t2 + flatCliPrimStepCost2 callerBase R₂ * qp2 + 12 * wp2)

private abbrev Cli1CCtx.R1B (_C : C1Ctx) (d : RAMData R₁.r) (c : FlatCliCfg r_A) : Prop :=
  (∀ i : Fin R₁.r, c.data.regs (embFlatR1 hr₁ i) = d.regs i) ∧
  (∀ u < bankSz w, c.data.mem (bankSz w + u) = d.mem u)

private abbrev Cli1CCtx.R2B (_C : C1Ctx) (d : RAMData R₂.r) (c : FlatCliCfg r_A) : Prop :=
  (∀ i : Fin R₂.r, c.data.regs (embFlatR2 hr₂ i) = d.regs i) ∧
  (∀ u < bankSz w, c.data.mem (2 * bankSz w + u) = d.mem u)

private def Cli1CCtx.BaseInv (_C : C1Ctx) (c : FlatCliCfg r_A) : Prop :=
  c.data.regs fcBank1 = bankSz w ∧ c.data.regs fcBank2 = 2 * bankSz w ∧
  c.data.regs fcFuel2P = qFuel₂ ∧
  (∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c.data.mem a = 0) ∧
  (∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c.data.regs (fR i) = 0) ∧
  (saveTopSlot28 = true → unpackWords w c.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)

private theorem Cli1CCtx.baseInv_of_r1Frame {C : C1Ctx} {c c' : FlatCliCfg r_A} (hB : C.BaseInv c)
    (hFr : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c'.data.regs rg = c.data.regs rg)
    (hMem : ∀ a, FlatCliR1MemFrame w slotWords a → c'.data.mem a = c.data.mem a) : C.BaseInv c' :=
  ⟨(hFr fcBank1 (flatCliR1RegFrame_flatCtrl 5)).trans hB.1,
   (hFr fcBank2 (flatCliR1RegFrame_flatCtrl 6)).trans hB.2.1,
   (hFr fcFuel2P (flatCliR1RegFrame_flatCtrl 9)).trans hB.2.2.1,
   fun a h1 h2 => (hMem a (memFr_hi h1 h2)).trans (hB.2.2.2.1 a h1 h2),
   fun i h1 h2 => (hFr (fR i) (flatCliR1RegFrame_fR C.hd i h1 h2)).trans (hB.2.2.2.2.1 i h1 h2),
   flatCli_t28_congr hB.2.2.2.2.2 fun _ _ => hMem _ (memFr_t28 EC.G_geom)⟩

private def Cli1CCtx.toR2Env (_C : C1Ctx) :
    FlatR2Stage1Env spec_out ansOut mode clsP Pt ℓ r_A w slotWords callerBase maxTime
      abortPC dPC faultPC ansSess qPredSess n_sess W_P2_tot preRets postRets r2DispPCs p HE R₂ hr₂
      (flatCliDispR2 R₂) (flatCliPrimStepCost2 callerBase R₂) :=
  { G_geom := EC.G_geom, hMode := EC.hMode, hLawMPrim := EC.hLawMPrim,
    hShortNEMPrim := EC.hShortNEMPrim, hShortNESess := S.hShortNESess,
    hMPrimFit := fun pq h => S.hMPrimFit pq (Or.inl h),
    PL := FlatR2PrimLayout.ofCli r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
      EC.hPrimEq EC.hHybEq EC.hR2DispEq (ProgAt.split_append EC.hProgPrim).1,
    hPreLen := EC.hPreLen, hCallerFit := EC.hCallerFit, H := EC.H,
    hPrimCostGe := by unfold flatCliPrimStepCost2; simp only [FlatR2PrimLayout.ofCli, ↓reduceIte]; omega }

/-- Executes `R₂.chDoneP` + 768-bit `PrefixCtx` extraction and discharges `C.hCont` with `.done`. -/
private theorem Cli1CCtx.execChDone (C : C1Ctx)
    (fuelR2 : ℕ) (rem₁ : Fin K₁ → ℕ) (tR2 qP2 wP2 cap0 : ℕ)
    (snap₂ : RAMSnapshot R₂.r) (b₂ : Bool) (c₀ : RAMCfg R₂.r)
    (hqP2Le : qP2 ≤ Q_P2_tot) (hInvPre : InvPre fuelR2 rem₁ tR2 qP2 wP2 snap₂)
    (hFitsSnap : RAMDataFits w snap₂.data) (hLoad : ramLoad w snap₂ [b₂] = some c₀)
    (c : FlatCliCfg r_A) (hG : GlobalStateInv w c) (hpc : c.pc = uR2CDPC)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hBase : C.BaseInv c) (hP0 : c.data.regs fcPaused = 0)
    (hB2 : c.data.regs fcBit2 = (if b₂ then 1 else 0)) (hPh2 : c.data.regs fcR2SavePh = 2)
    (hR2 : C.R2B c₀.data c) (hQ : c.queries + qP2 ≤ Q_P1_tot + Q_P2_tot)
    (hTime : c.time + r2Cost tR2 qP2 wP2 +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16260 + extraSubTime + postReserve) ≤ maxTime) :
    CQB cap0 cap1 (execQ c) (foldS1 (do
      let (chBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        R₂.chDoneP R₂.tCD snap₂ [b₂]
      pure (decodeOrDefault dfltCtx chBits, FlatCliMid.done b₂ snap₂'))) := by
  obtain ⟨⟨c₀', hLoad', hHCD⟩, hCCD⟩ := S.hR2CD fuelR2 rem₁ tR2 qP2 wP2 snap₂ b₂ hInvPre
  rw [hLoad] at hLoad'; injection hLoad' with hEqC; subst hEqC
  refine C.toR2Env.execChDoneExtract C.hd S.hSlot768 C.hInSlot uR2CDPC extractCtxPC
    ⟨by have := EC.hR2DispLen; omega, C.hR2Disp2⟩ S.hR2CDSitesFit (flatModelDispR_ge_cd R₂)
    C.hProgCD C.hProgExt C.hpJmpNext Rel_final dfltCtx (fun ctx sn => (ctx, FlatCliMid.done b₂ sn))
    (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)) K_next x
    (tPostReserve := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 100 + extraSubTime + postReserve)
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    (S.hInvW.2.1 _ _ _ _ _ _ hInvPre) snap₂ b₂ c₀ hLoad hFitsSnap hHCD (hCCD c₀ hLoad)
    cap0 cap1 c hG hpc hC0 hC1 hBase.2.1 hPh2 hR2.1 hR2.2 hBase.2.2.2.2.2 (by clear * - hTime; omega) ?_
  intro ctx _ c₀' tU qP wP cap0' c_nxt hPostH hFitsC0' htU hqP hwP hGNxt hpcNxt hC0N hC1N hCtxN
    hR2N hMem2N hCtrlN hHiMemN hHiFRN hT28N hQN hTimeN
  have hInvDone := hPostH.2.2.2.2.2
  have hInitNxt : InitBelow w (initP0C (ctx, .done b₂ ⟨c₀'.data, c₀'.touched⟩)) depth c_nxt :=
    ⟨⟨⟨(hCtrlN 5 (by decide) (by decide) (fun _ => by decide)).trans hBase.1,
       (hCtrlN 6 (by decide) (by decide) (fun _ => by decide)).trans hBase.2.1,
       (hCtrlN 9 (by decide) (by decide) (fun _ => by decide)).trans hBase.2.2.1,
       (hCtrlN 2 (by decide) (by decide) (fun _ => by decide)).trans hP0,
       (hCtrlN 3 (by decide) (by decide) (fun _ => by decide)).trans hB2,
       hR2N, hMem2N, hFitsC0', ⟨tR2 - tU, qP2 - qP, wP2 - wP, by omega, hInvDone⟩⟩, hCtxN⟩,
     fun a h1 h2 => (hHiMemN a h1 h2).trans (hBase.2.2.2.1 a h1
       (by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by have := C.hd; omega); omega)),
     fun i h1 h2 => (hHiFRN i h1 h2).trans (hBase.2.2.2.2.1 i h1 h2)⟩
  have hMinCost : minCostC (ctx, .done b₂ ⟨c₀'.data, c₀'.touched⟩) ≤
      remTmC 0 0 0 0 (tR2 - tU) (qP2 - qP) (wP2 - wP) 0 0 + 100 :=
    flatCliMinCost_done_le ⟨by omega, hInvDone⟩
  exact C.hCont _ cap0' cap1 c_nxt hGNxt hInitNxt hpcNxt hC0N hC1N rfl hT28N
    (by unfold flatCliRemTime at hMinCost; clear * - hMinCost hTimeN; omega)
    (by clear * - hQN hQ hqP; omega)

/-- Shared post-`flatAdvHaltCode` bridge into `C.execChDone` (used by both fuel-zero and `R₁.finishP` halt). -/
private theorem Cli1CCtx.execAdvHaltToCD (C : C1Ctx)
    (fuelR2 : ℕ) (rem₁ : Fin K₁ → ℕ) (tR2 qP2 wP2 cap0' : ℕ)
    (snap₂' : RAMSnapshot R₂.r) (b₂ : Bool) (c₀_cd : RAMCfg R₂.r) (c_in c_cd : FlatCliCfg r_A)
    (hqP2' : qP2 ≤ Q_P2_tot) (hInvPre' : InvPre fuelR2 rem₁ tR2 qP2 wP2 snap₂')
    (hFitsS2' : RAMDataFits w snap₂'.data) (hLoadCD : ramLoad w snap₂' [b₂] = some c₀_cd)
    (hGCD : GlobalStateInv w c_cd) (hpcCD : c_cd.pc = r1HaltPC + 12)
    (hC0Regs : c₀_cd.data.regs = snap₂'.data.regs)
    (hBit2CD : c_cd.data.regs fcBit2 = if b₂ then 1 else 0) (hPh2CD : c_cd.data.regs fcR2SavePh = 2)
    (hMem2CD : ∀ u < bankSz w, c_cd.data.mem (2 * bankSz w + u) = c₀_cd.data.mem u)
    (hMemOutCD : ∀ a, a < 2 * bankSz w ∨ 2 * bankSz w + 2 ≤ a → c_cd.data.mem a = c_in.data.mem a)
    (hFrCD : ∀ rg, rg ∉ ([fcBit2, regBank, regTmp1, fcR2SavePh] : List _) →
      c_cd.data.regs rg = c_in.data.regs rg)
    (hBaseIn : C.BaseInv c_in) (hP0In : c_in.data.regs fcPaused = 0)
    (hC0In : c_in.data.regs (capReg 0) = cap0') (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hR2In : ∀ i : Fin R₂.r, c_in.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i)
    (hQ : c_cd.queries + qP2 ≤ Q_P1_tot + Q_P2_tot)
    (hTime : c_cd.time + r2Cost tR2 qP2 wP2 +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16260 + extraSubTime + postReserve) ≤ maxTime) :
    CQB cap0' cap1 (execQ c_cd) (foldS1 (do
      let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        R₂.chDoneP R₂.tCD snap₂' [b₂]
      pure (decodeOrDefault dfltCtx chBits, FlatCliMid.done b₂ snap₂''))) := by
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hBGe2 : 2 ≤ bankSz w :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by have := EC.G_geom.hw_lo; omega))
  have hCtrlCD : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (h3 : ci ≠ 3 := by decide) (h20 : ci ≠ 20 := by decide),
      c_cd.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci) := fun ci hci h3 h20 =>
    hFrCD _ (flatFA_notMem_advHalt 3 20 (by decide) (by decide) _ (by dsimp only; omega) (by dsimp only; omega))
  exact C.execChDone fuelR2 rem₁ tR2 qP2 wP2 cap0' snap₂' b₂ c₀_cd hqP2' hInvPre' hFitsS2' hLoadCD
    c_cd hGCD (hpcCD.trans C.hUCDPC)
    ((hFrCD _ (flatCap_notMem_advHalt 3 20 (by decide) (by decide) 0)).trans hC0In)
    ((hFrCD _ (flatCap_notMem_advHalt 3 20 (by decide) (by decide) 1)).trans hC1In)
    ⟨(hCtrlCD 5).trans hBaseIn.1, (hCtrlCD 6).trans hBaseIn.2.1, (hCtrlCD 9).trans hBaseIn.2.2.1,
     fun a h1 h2 => (hMemOutCD a (Or.inr (by omega))).trans (hBaseIn.2.2.2.1 a h1 h2),
     fun i h1 h2 => (hFrCD _ (flatFR_notMem_advHalt 3 20 (by decide) (by decide) i)).trans (hBaseIn.2.2.2.2.1 i h1 h2),
     flatCli_t28_congr hBaseIn.2.2.2.2.2 fun _ _ => hMemOutCD _ (Or.inr (by unfold topSlot28 slotBase; omega))⟩
    ((hCtrlCD 2).trans hP0In) hBit2CD hPh2CD
    ⟨fun i => ((hFrCD _ (flatFA_notMem_advHalt 3 20 (by decide) (by decide) _
        (by have := i.isLt; simp; omega) (by have := i.isLt; simp; omega))).trans (hR2In i)).trans
        (congrFun hC0Regs.symm i), hMem2CD⟩ hQ hTime

/-- Shared `hOnPause` handler across `initP`, `handleP`, and `finishP`. -/
private theorem Cli1CCtx.execPaused (C : C1Ctx)
    {c_in c_pe : FlatCliCfg r_A} {p₁_arg : RAMProgram R₁.r} {T₁_step : ℕ}
    {g1q : G₁.Domain} {chBits remCtx : List Bool} {ctx : PrefixCtx}
    {snap₂' : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r}
    {fuelR1 k1 qG_max qP_u qG_u wP_u phVal cap0' : ℕ}
    {ptr1 len1 outR1 outLen1 : Fin R₁.r} {rem₁_start rem₁ : Fin K₁ → ℕ}
    {g1KindOK : Fin K₁ → Prop} {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (hCtxEq : o.1 = ctx)
    (hDecCtx : BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remCtx))
    (hPausedR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁_step p₁_arg ansG1 n_1 kindOf1 g1KindOK qG_max
      g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_start rem₁ post₁)
    (hFitsS2' : RAMDataFits w snap₂'.data) (hFitsR1 : RAMDataFits w c_R1.data)
    (hSite1 : ∃ hk1 : k1 < (advQuerySitesAux 0 p₁_arg).length, (advQuerySitesAux 0 p₁_arg)[k1] = (c_R1.pc, ptr1, len1, outR1, outLen1))
    (hpQ1 : p₁_arg[c_R1.pc]? = some (.query ptr1 len1 outR1 outLen1))
    (hLenEq1 : c_R1.data.regs len1 = (BitCodec.encode g1q).length + 1)
    (hLenLe1 : (BitCodec.encode g1q).length ≤ n_1)
    (hPreT1 : c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) ≤ T₁_step) (hQ1 : c_R1.queries + 1 ≤ T₁_step)
    (hFitQ1 : Fits w (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)))
    (hIco1 : ∀ x ∈ Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)), x < bankSz w)
    (hGPe : GlobalStateInv w c_pe) (hpcPe : c_pe.pc = extractCtxPC)
    (hC0Pe : c_pe.data.regs (capReg 0) = cap0') (hC1Pe : c_pe.data.regs (capReg 1) = cap1)
    (hP1Pe : c_pe.data.regs fcPaused = 1) (hPhIn : c_in.data.regs fcR1SavePh = phVal)
    (hSOPe : c_pe.data.regs fcR1SaveOut = bankSz w + c_R1.data.regs outR1)
    (hSRPe : c_pe.data.regs fcR1SaveRet = k1) (hSLPe : c_pe.data.regs fcR1SaveQLen = c_R1.data.regs len1)
    (hAPPe : c_pe.data.regs regAPtr = flatSlot w slotWords 3)
    (hUnpCh : unpackWords w c_pe.data.mem (flatSlot w slotWords 3) chBits.length = chBits)
    (hUnpS2 : unpackWords w c_pe.data.mem (flatSlot w slotWords 2) (c_R1.data.regs len1) = true :: BitCodec.encode g1q)
    (hR1Pe : C.R1B c_R1.data c_pe) (hR2Pe : C.R2B snap₂'.data c_pe)
    (hFrPe : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → rg ≠ fcPaused → c_pe.data.regs rg = c_in.data.regs rg)
    (hMemFrPe : ∀ a, FlatCliR1MemFrame w slotWords a → c_pe.data.mem a = c_in.data.mem a)
    (hBaseIn : C.BaseInv c_in)
    (hQPe : c_pe.queries + (Q_P1_tot + Q_P2_tot + extraSubQ) ≤ 2 * (Q_P1_tot + Q_P2_tot) + extraSubQ)
    (hTimePe : c_pe.time + 16153 + (minCostC o + extraSubTime) + postReserve ≤ maxTime)
    (hInitMid : ∀ c_nxt : FlatCliCfg r_A,
      (∀ (ci : ℕ) (hci : ci < 32), ci ∉ ([0, 1, 2, 8, 13, 14, 15, 20] : List ℕ) →
        c_nxt.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci)) →
      (∀ a < 12 * bankSz w, c_nxt.data.mem a = c_pe.data.mem a) →
      (∀ rg, rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_nxt.data.regs rg = c_pe.data.regs rg) →
      flatCliPausedR1Base w slotWords n_1 p₁_arg T₁_step hr₁ hr₂ phVal g1q snap₂' c_R1
        ptr1 len1 outR1 outLen1 k1 c_nxt.data.mem (fun k => c_nxt.data.regs (fA k)) →
      baseInitP0C o c_nxt.data.mem (fun k => c_nxt.data.regs (fA k))) :
    CQB cap0' cap1 (execQ c_pe) (foldS1 (pure (decodeOrDefault dfltCtx chBits, o.2))) := by
  have hDecEq : decodeOrDefault dfltCtx chBits = o.1 := by rw [hCtxEq]; unfold decodeOrDefault; rw [hDecCtx]
  rw [simulateQ_pure, foldSub_pure, hDecEq, Prod.mk.eta]
  obtain ⟨c_nxt, eNxt, hGNxt, hpcNxt, hCtxNxt, hMemNxtOut, hT28Nxt, hQNxt, htNxt, hFrNxt⟩ :=
    flatExtractCtx_and_jump_exec (spec_out := spec_out) (maxTime := maxTime) EC.G_geom S.hSlot768 C.hInSlot
      C.hProgExt C.hpJmpNext x ctx remCtx chBits.length c_pe hGPe hpcPe
      (by rw [hAPPe]; have := flatSlot_end_le_four_bank EC.G_geom (s := 3) (by decide); have := S.hSlot768; omega)
      (by rw [hAPPe, hUnpCh]; exact hDecCtx)
      (flatCli_t28_congr hBaseIn.2.2.2.2.2 fun _ _ => hMemFrPe _ (memFr_t28 EC.G_geom))
      (by clear * - hTimePe; omega)
  rw [eNxt]
  have hFrCtrlP : ∀ (ci : ℕ) (hci : ci < 32) (hNot : ci ∉ ([0, 1, 2, 8, 13, 14, 15, 20] : List ℕ)),
      c_nxt.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci) := fun ci hci hNot => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    rcases hNot with ⟨n0, n1, n2, n8, n13, n14, n15, n20⟩
    exact (hFrNxt (flatCtrl ci hci) (by simp [flatCtrl_ne_sys])).trans
      (hFrPe (flatCtrl ci hci) (flatCliR1RegFrame_flatCtrl ci hci (by simp [n0, n1, n8, n13, n14, n15, n20]))
        (flatCtrl_ne_flatCtrl hci (by decide) n2))
  have hBase := mk_flatCliPausedR1Base EC.G_geom S.hShortNEG1 S.hSlotG1 hPausedR1 hFitsS2' hFitsR1 hSite1 hpQ1
    hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1 hP1Pe ((hFrCtrlP 16 (by decide) (by decide)).trans hPhIn)
    hSOPe hSRPe hSLPe hUnpS2 hR1Pe.1 hR1Pe.2 hR2Pe.1 hR2Pe.2 hMemNxtOut hFrNxt
  have hInitNxt : InitBelow w (initP0C o) depth c_nxt :=
    ⟨⟨hInitMid c_nxt hFrCtrlP hMemNxtOut hFrNxt hBase, by dsimp only; rw [hCtxEq]; exact hCtxNxt⟩,
     fun a h1 h2 => by
       have ha12 : a < 12 * bankSz w := by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by have := C.hd; omega); omega
       exact (hMemNxtOut a ha12).trans ((hMemFrPe a (memFr_hi h1 ha12)).trans (hBaseIn.2.2.2.1 a h1 ha12)),
     fun i h1 h2 => (hFrNxt (fR i) (by simp [(sysReg_ne_fR _ _ _).symm])).trans
       ((hFrPe (fR i) (flatCliR1RegFrame_fR C.hd i h1 h2) (flatFR_ne_ctrl i 2 (by decide))).trans (hBaseIn.2.2.2.2.1 i h1 h2))⟩
  exact C.hCont o cap0' cap1 c_nxt hGNxt hInitNxt hpcNxt
    ((hFrNxt (capReg 0) (by simp [capReg_ne_sys])).trans hC0Pe)
    ((hFrNxt (capReg 1) (by simp [capReg_ne_sys])).trans hC1Pe)
    rfl hT28Nxt (by clear * - hTimePe htNxt; omega) (by rw [hQNxt]; exact hQPe)

/-- Executes Catch-C early abort at `abortStage1PC` → `C.hCont (zeroPrefixCtx, .aborted)`. -/
private theorem Cli1CCtx.execAbort (C : C1Ctx) (cap0 : ℕ) (c_ab : FlatCliCfg r_A)
    (hGAb : GlobalStateInv w c_ab) (hpcAb : c_ab.pc = abortStage1PC)
    (hC0Ab : c_ab.data.regs (capReg 0) = cap0) (hC1Ab : c_ab.data.regs (capReg 1) = cap1)
    (hBaseAb : C.BaseInv c_ab) (hQAb : c_ab.queries ≤ Q_P1_tot + Q_P2_tot)
    (hTimeAb : c_ab.time + 5000 + extraSubTime + postReserve ≤ maxTime) :
    CQB cap0 cap1 (execQ c_ab) (K_next (zeroPrefixCtx, .aborted)) := by
  have hW768 : wordsFor w 768 ≤ 768 := wordsFor_le_self w 768
  obtain ⟨c_nxt, eNxt, hGNxt, hpcNxt, hP2Nxt, hCtxNxt, hMemNxt, hT28Nxt, hqNxt, htNxt, hFrNxt⟩ :=
    flatAbortStage1_exec (spec_out := spec_out) (maxTime := maxTime) EC.G_geom S.hSlot768
      C.hProgAbZero C.hpAbSet C.hpAbJmp x c_ab hGAb hpcAb hBaseAb.2.2.2.2.2 (by clear * - hW768 hTimeAb; omega)
  rw [eNxt]
  have hInitNxt : InitBelow w (initP0C (zeroPrefixCtx, .aborted)) depth c_nxt :=
    ⟨⟨⟨(hFrNxt _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)) (flatCtrl_ne_sys 5 (by decide) 16 (by decide)) (flatCtrl_ne_sys 5 (by decide) 17 (by decide))).trans hBaseAb.1,
       (hFrNxt _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)) (flatCtrl_ne_sys 6 (by decide) 16 (by decide)) (flatCtrl_ne_sys 6 (by decide) 17 (by decide))).trans hBaseAb.2.1,
       (hFrNxt _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)) (flatCtrl_ne_sys 9 (by decide) 16 (by decide)) (flatCtrl_ne_sys 9 (by decide) 17 (by decide))).trans hBaseAb.2.2.1,
       hP2Nxt⟩, hCtxNxt⟩,
     fun a h1 h2 =>
       have ha12 : a < 12 * bankSz w := by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by have := C.hd; omega); omega
       (hMemNxt a ha12).trans (hBaseAb.2.2.2.1 a h1 ha12),
     fun i h1 h2 => (hFrNxt _ (flatFR_ne_ctrl i 2 (by decide)) (flatFR_ne_sys i 16 (by decide)) (flatFR_ne_sys i 17 (by decide))).trans (hBaseAb.2.2.2.2.1 i h1 h2)⟩
  exact C.hCont (zeroPrefixCtx, .aborted) cap0 cap1 c_nxt hGNxt hInitNxt hpcNxt
    ((hFrNxt _ (flatCap_ne_ctrl 0 2 (by decide)) (flatCap_ne_sys 0 16 (by decide)) (flatCap_ne_sys 0 17 (by decide))).trans hC0Ab)
    ((hFrNxt _ (flatCap_ne_ctrl 1 2 (by decide)) (flatCap_ne_sys 1 16 (by decide)) (flatCap_ne_sys 1 17 (by decide))).trans hC1Ab)
    rfl hT28Nxt (by dsimp only [flatCliMinCost]; clear * - hW768 htNxt hTimeAb; omega)
    (by rw [hqNxt]; clear * - hQAb; omega)

/-! ## §2. Stage-1 `R₁` Phase Execution Engine (`Cli1CCtx.execR1`) via `flatCliR1Exec_gen` -/

set_option maxHeartbeats 800000 in
/-- Executes `flatCliStage1R1Run` for any Stage-1 `R₁` phase (`initP`, `handleP`, `finishP`),
handling `MPrimGA`, `G₁` fuel-zero (→ `execAdvHaltToCD`), Catch-C abort (→ `execAbort`),
`G₁` pause (→ `hOnPause`), `G₁` resume (→ `flatR1GameRet_bankStep`), and phase halt (→ `hOnHalt`). -/
private theorem Cli1CCtx.execR1 (C : C1Ctx)
    {T₁ tR1_0 qP1_0 qG1_0 wP1_0 qG_max tR2_0 qP2_0 wP2_0 tReserve : ℕ}
    (g1KindOK : Fin K₁ → Prop) (phIdx : Fin 3) (unitR1PC exitR1PC : ℕ) (p₁ : RAMProgram R₁.r)
    (hR1DispAt : r1DispPCs[phIdx.val]'(by have := EC.hR1DispLen; omega) = relocCallDispPC2 unitR1PC p₁)
    (hR1SitesFit : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hR1DispLe : advDispFuel (advQuerySitesAux 0 p₁).length ≤ flatCliDispR1 R₁)
    (hProgR1 : ProgAt p unitR1PC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
        unitR1PC r1QRouterPC exitR1PC faultPC p₁))
    (htResLe : flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16320 + 11 * (nChMax / w) +
      extraSubTime + postReserve ≤ tReserve)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg R₁.r → ℕ →
      Fin R₁.r → Fin R₁.r → Fin R₁.r → Fin R₁.r → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r))
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ Q_P1_tot) (hqP2Le : qP2_0 ≤ Q_P2_tot) (hwP2Le : wP2_0 ≤ W_P2_tot)
    (snap₁ : RAMSnapshot R₁.r) (inBits : List Bool) (c₀ : RAMCfg R₁.r)
    (hLoad : ramLoad w snap₁ inBits = some c₀) (hFitsSnap1 : RAMDataFits w snap₁.data)
    (hHR1 : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ a ∈ s, a < bankSz w) post₁ T₁ 0 0 0 c₀)
    (hCR1 : ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) T₁ c₀)
    (qFuel₁_0 : ℕ) (rem₁_0 : Fin K₁ → ℕ) (snap₂_0 : RAMSnapshot R₂.r)
    (hKindBound : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
    (hInvPre0 : InvPre qFuel₁_0 rem₁_0 tR2_0 qP2_0 wP2_0 snap₂_0)
    (hFitsSnap2 : RAMDataFits w snap₂_0.data) (hFitF1 : Fits w qFuel₁_0)
    (cap0 : ℕ) (c_in : FlatCliCfg r_A)
    (hGIn : GlobalStateInv w c_in) (hpcIn : c_in.pc = unitR1PC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBaseIn : C.BaseInv c_in)
    (hF1In : c_in.data.regs fcFuel1P = qFuel₁_0) (hP0In : c_in.data.regs fcPaused = 0)
    (hPhIn : c_in.data.regs fcR1SavePh = phIdx.val)
    (hR1In : C.R1B c₀.data c_in) (hR2In : C.R2B snap₂_0.data c_in)
    (hQIn : c_in.queries + qP1_0 + qP2_0 ≤ Q_P1_tot + Q_P2_tot)
    (hTimeIn : c_in.time + r1Cost tR1_0 qP1_0 qG1_0 wP1_0 + r2Cost tR2_0 qP2_0 wP2_0 + tReserve ≤ maxTime)
    (hOnPause : ∀ (g1q : G₁.Domain) (chBits : List Bool) (ctx : PrefixCtx) (remCtx : List Bool)
      (snap₂' : RAMSnapshot R₂.r) (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ)
      (ptr1 len1 outR1 outLen1 : Fin R₁.r) (k1 : ℕ)
      (rem₁' : Fin K₁ → ℕ) (qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' : ℕ) (c_pe : FlatCliCfg r_A),
      chBits.length ≤ nChMax → BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remCtx) →
      c_R1.time ≤ tR1_0 → qP1_u ≤ qP1_0 → qG1_u + 1 ≤ qG1_0 → wP1_u ≤ wP1_0 →
      tR2' ≤ tR2_0 → qP2' ≤ qP2_0 → wP2' ≤ wP2_0 →
      InvPaused g1q rem₁' tR2' qP2' wP2' snap₂' → RAMDataFits w snap₂'.data → RAMDataFits w c_R1.data →
      FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
        g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP1_u qG1_u wP1_u rem₁_0 rem₁' post₁ →
      (∃ hk1 : k1 < (advQuerySitesAux 0 p₁).length, (advQuerySitesAux 0 p₁)[k1] = (c_R1.pc, ptr1, len1, outR1, outLen1)) →
      p₁[c_R1.pc]? = some (.query ptr1 len1 outR1 outLen1) →
      c_R1.data.regs len1 = (BitCodec.encode g1q).length + 1 → (BitCodec.encode g1q).length ≤ n_1 →
      c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) ≤ T₁ → c_R1.queries + 1 ≤ T₁ →
      Fits w (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) →
      (∀ a ∈ Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)), a < bankSz w) →
      GlobalStateInv w c_pe → c_pe.pc = extractCtxPC →
      c_pe.data.regs (capReg 0) = cap0' → c_pe.data.regs (capReg 1) = cap1 →
      c_pe.data.regs fcPaused = 1 →
      c_pe.data.regs fcR1SaveOut = bankSz w + c_R1.data.regs outR1 →
      c_pe.data.regs fcR1SaveRet = k1 → c_pe.data.regs fcR1SaveQLen = c_R1.data.regs len1 →
      c_pe.data.regs regAPtr = flatSlot w slotWords 3 →
      unpackWords w c_pe.data.mem (flatSlot w slotWords 3) chBits.length = chBits →
      unpackWords w c_pe.data.mem (flatSlot w slotWords 2) (c_R1.data.regs len1) = true :: BitCodec.encode g1q →
      C.R1B c_R1.data c_pe → C.R2B snap₂'.data c_pe →
      (∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → rg ≠ fcPaused → c_pe.data.regs rg = c_in.data.regs rg) →
      (∀ a, FlatCliR1MemFrame w slotWords a → c_pe.data.mem a = c_in.data.mem a) →
      c_pe.queries = c_in.queries + qP1_u + (qP2_0 - qP2') →
      c_pe.time + r1Cost (tR1_0 - c_R1.time) (qP1_0 - qP1_u) (qG1_0 - (qG1_u + 1)) (wP1_0 - wP1_u) +
        r2Cost tR2' qP2' wP2' + (tReserve - 11 * (nChMax / w)) ≤ maxTime →
      CQB cap0' cap1 (execQ c_pe) (foldS1 (onPause g1q chBits snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1)))
    (hOnHalt : ∀ (outBits : List Bool) (c₀' : RAMCfg R₁.r) (qFuel₁' : ℕ) (snap₂' : RAMSnapshot R₂.r)
      (rem₁' : Fin K₁ → ℕ) (tU1 qP1_u qG1_u qG_m wP1_u tR2' qP2' wP2' cap0' : ℕ) (c_ex : FlatCliCfg r_A),
      post₁ outBits ⟨c₀'.data, c₀'.touched⟩ tU1 qP1_u qG1_u wP1_u →
      RAMDataFits w c₀'.data → RAMDataFits w snap₂'.data →
      tU1 ≤ tR1_0 → qP1_u ≤ qP1_0 → qG1_u ≤ qG1_0 → qG1_u ≤ qG_m → wP1_u ≤ wP1_0 →
      tR2' ≤ tR2_0 → qP2' ≤ qP2_0 → wP2' ≤ wP2_0 → qFuel₁' ≤ qFuel₁_0 →
      RemDecN g1KindOK qG1_u rem₁_0 rem₁' → InvPre qFuel₁' rem₁' tR2' qP2' wP2' snap₂' →
      GlobalStateInv w c_ex → c_ex.pc = exitR1PC →
      c_ex.data.regs (capReg 0) = cap0' → c_ex.data.regs (capReg 1) = cap1 →
      c_ex.data.regs fcFuel1P = qFuel₁' → c_ex.data.regs regALen = outBits.length →
      bankSz w ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 2 * bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      C.R1B c₀'.data c_ex → C.R2B snap₂'.data c_ex →
      (∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_ex.data.regs rg = c_in.data.regs rg) →
      (∀ a, FlatCliR1MemFrame w slotWords a → c_ex.data.mem a = c_in.data.mem a) →
      c_ex.queries = c_in.queries + qP1_u + (qP2_0 - qP2') →
      c_ex.time + r1Cost (tR1_0 - tU1) (qP1_0 - qP1_u) (qG1_0 - qG1_u) (wP1_0 - wP1_u) +
        r2Cost tR2' qP2' wP2' + (tReserve - 6) ≤ maxTime →
      CQB cap0' cap1 (execQ c_ex) (foldS1 (onHalt outBits c₀' qFuel₁' snap₂'))) :
    CQB cap0 cap1 (execQ c_in) (foldS1 (flatCliStage1R1Run w p₁ T₁ R₂
      (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR onPause
      (fun snap₂' => do
        let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R₂.chDoneP R₂.tCD snap₂' [false]
        pure (decodeOrDefault dfltCtx chBits, FlatCliMid.done false snap₂''))
      (pure (zeroPrefixCtx, .aborted)) onHalt T₁ c₀ qFuel₁_0 snap₂_0)) := by
  have hw0 : 0 < w := by have := EC.G_geom.hw_lo; omega
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  obtain ⟨hC0pc, hC0t, _, _, _⟩ := flatRamLoad_props hLoad
  have hFitsC0 : RAMDataFits w c₀.data := ramDataFits_ramLoad hFitsSnap1 hLoad
  let σ_r1 := ℕ × (Fin K₁ → ℕ) × ℕ × ℕ × ℕ × RAMSnapshot R₂.r
  let ExtraInv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → FlatCliCfg r_A → Prop :=
    fun tU qP qG wP _ cap1' ⟨qF, rem₁, tR2, qP2, wP2, snap₂⟩ c_L =>
      cap1' = cap1 ∧ qF ≤ qFuel₁_0 ∧ tR2 ≤ tR2_0 ∧ qP2 ≤ qP2_0 ∧ wP2 ≤ wP2_0 ∧
      RemDecN g1KindOK qG rem₁_0 rem₁ ∧ InvPre qF rem₁ tR2 qP2 wP2 snap₂ ∧ RAMDataFits w snap₂.data ∧
      (∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_L.data.regs rg = c_in.data.regs rg) ∧
      (∀ a, FlatCliR1MemFrame w slotWords a → c_L.data.mem a = c_in.data.mem a) ∧
      c_L.queries = c_in.queries + qP + (qP2_0 - qP2) ∧
      c_L.time + r1Cost (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) +
        r2Cost tR2 qP2 wP2 + tReserve ≤ maxTime
  let onFZ : RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
    fun snap₂' => do
      let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        R₂.chDoneP R₂.tCD snap₂' [false]
      pure (decodeOrDefault dfltCtx chBits, FlatCliMid.done false snap₂'')
  let runR1 := flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T₁ R₂
    (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR onPause onFZ (pure (zeroPrefixCtx, .aborted)) onHalt
  let RHS : ℕ → σ_r1 → RAMCfg R₁.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
    fun f ⟨qF, _, _, _, _, snap₂⟩ c_r1 => foldS1 (runR1 f c_r1 qF snap₂)
  refine flatCliR1Exec_gen EC g1KindOK phIdx unitR1PC exitR1PC p₁ hR1DispAt hR1SitesFit hR1DispLe
    hProgR1 hPostB hqP1Le (fun st => st.1) (fun st => st.2.2.2.2.2) ExtraInv Rel_final RHS
    (fun hEx _ => by rcases hEx with ⟨_, _, _, _, _, _, _, _, _, _, _, hTm⟩; clear * - hTm htResLe; omega)
    (fun {tU qP qG wP _ _ st c_L c_L'} hEx ⟨f', c₀', hT', hH'⟩ ht2 hq _ hFrR hFrM => by
      rcases st with ⟨qF, rem₁, tR2, qP2, wP2, snap₂⟩
      rcases hEx with ⟨hC1, hFL, htR2, hqP2, hwP2, hDec, hIP, hFS2, hFr, hMem, hQ, hTm⟩
      have hNE := Computational.Proofs.WordRAM.Link.BankedChainLinkers.shortAnsNonemptyAt_sum EC.hShortNEMPrim EC.hShortNEG1
      have hB4 : ∀ o sn t qP qG wP, (post₁ o sn t qP qG wP ∧ RAMDataFits w sn.data) →
          t ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ wP ≤ wP1_0 := fun o sn t qP qG wP hp =>
        let ⟨h1, h2, h3, _, h5⟩ := hPostB o sn t qP qG wP hp.1; ⟨h1, h2, h3, h5⟩
      have htLe := (Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore.ramRunHaltsFlat_counters_le hNE hB4 hH').1
      refine ⟨hC1, hFL, htR2, hqP2, hwP2, hDec, hIP, hFS2,
        fun rg hrg => (hFrR rg (regFr_ne_tmp1 hrg) hrg.2.2.2.2.1).trans (hFr rg hrg),
        fun a ha => (hFrM a (memFr_out1 ha)).trans (hMem a ha),
        hq.trans hQ, by clear * - ht2 hTm htLe hT'; omega⟩)
    (fun f ⟨qF, _, _, _, _, snap₂⟩ c₀ c₀' hNoQ hSW => by
      have hSW2 := ramStepWithin_det_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      dsimp only [RHS, runR1]; congr 1; congr 1; conv_lhs => unfold flatCliStage1R1Run
      split
      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
      · rw [hSW2, pure_bind])
    (fun f ⟨qF, _, _, _, _, snap₂⟩ c₀ _ s c₀_next hNoQ hSW => by
      have hSW2 := ramStepWithin_rand_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      have hEq : runR1 (f + 1) c₀ qF snap₂ =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (c₀.data.regs s + 1))) >>=
            fun v => runR1 f (c₀_next v) qF snap₂) := by
        conv_lhs => unfold runR1 flatCliStage1R1Run
        split
        · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
        · rw [hSW2, bind_assoc]; exact bind_congr fun v => by rw [pure_bind]
      dsimp only [RHS]; rw [hEq, simulateQ_bind]; simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]; rfl)
    (fun {f tU qP qG wP cap0' cap1' st ptr len outBits c₀ c₀' c_pre c_ex}
        hpH hSW hPost hFitsC0' hB hEx hGEx hpcEx hALEx hAPGe hAPEnd hUnpEx hR1Ex hMem1Ex htE hqE hmemE hFrE => by
      rcases st with ⟨qF, rem₁, tR2, qP2, wP2, snap₂⟩
      rcases hEx with ⟨hC1Eq, hFL, htR2, hqP2, hwP2, hDec, hIP, hFS2, hFr, hMem, hQ, hTm⟩
      subst hC1Eq
      have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
      have hEq : runR1 (f + 1) c₀ qF snap₂ = onHalt outBits c₀' qF snap₂ := by
        unfold runR1 flatCliStage1R1Run; simp [hpH, hSW2]
      dsimp only [RHS]; rw [hEq]
      obtain ⟨htB, hqPB, hqGB, hqGMB, hwPB⟩ := hPostB _ _ _ _ _ _ hPost
      exact hOnHalt outBits c₀' qF snap₂ rem₁ (tU + 1 + wordsFor w outBits.length) qP qG qG_max wP
        tR2 qP2 wP2 cap0' c_ex hPost hFitsC0' hFS2 htB hqPB hqGB hqGMB hwPB htR2 hqP2 hwP2 hFL hDec hIP
        hGEx hpcEx
        ((hFrE _ (flatCap_ne_sys 0 10 (by decide)) (flatCap_ne_sys 0 11 (by decide))).trans hB.2.2.2.2.2.2.1)
        ((hFrE _ (flatCap_ne_sys 1 10 (by decide)) (flatCap_ne_sys 1 11 (by decide))).trans hB.2.2.2.2.2.2.2.1)
        ((hFrE _ (flatCtrl_ne_sys 8 (by decide) 10 (by decide)) (flatCtrl_ne_sys 8 (by decide) 11 (by decide))).trans hB.2.2.2.2.2.2.2.2.2.2.2.1)
        hALEx hAPGe hAPEnd hUnpEx ⟨hR1Ex, hMem1Ex⟩
        ⟨fun i => (hFrE _ (embFlatR2_ne_sys hr₂ i 10 (by decide)) (embFlatR2_ne_sys hr₂ i 11 (by decide))).trans (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 i),
         fun u hu => by rw [hmemE]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩
        (fun rg hrg => (hFrE rg hrg.2.1 (regFr_ne_aLen hrg)).trans (hFr rg hrg))
        (fun a ha => by rw [hmemE]; exact hMem a ha)
        (hqE.trans hQ) (by clear * - htE hTm htB htResLe; omega))
    (fun {f st c₀ ptr len outR outLen pq rem} hpQ hPreT hFitQ hDec hAnsFit => by
      rcases st with ⟨qF, _, _, _, _, snap₂⟩
      have hEq : runR1 (f + 1) c₀ qF snap₂ =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inr (.inl pq)) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) ((MPrimGA ℓ Pt).Range pq)) >>=
            fun ans =>
              let bits := BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
              let c₀' := Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore.relocQNextCfg w c₀ ptr len outR outLen bits
              if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) then
                if c₀'.time ≤ T₁ then runR1 f c₀' qF snap₂ else pure (zeroPrefixCtx, .aborted)
              else pure (zeroPrefixCtx, .aborted)) := by
        conv_lhs => unfold runR1 flatCliStage1R1Run
        simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte]; rfl
      dsimp only [RHS]; rw [hEq]
      simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, HasQuery.instOfMonadLift_query]
      conv_lhs => unfold foldSub; rw [OracleComp.construct_query_bind]
      exact bind_congr fun ans => by
        obtain ⟨hF1, hF2, hT'⟩ := hAnsFit ans.1 ans.2
        simp only [hF1, hF2, and_self, hT', ↓reduceIte]; rfl)
    (fun {tU qP qG wP _ _ qLen st c_pre c_q} hEx htQ _ hqP1 _ hwP1 => by
      rcases st with ⟨qF, rem₁, tR2, qP2, wP2, snap₂⟩
      rcases hEx with ⟨_, _, _, _, _, _, _, _, _, _, _, hTm⟩
      have hMulP := mul_sub_succ_split (flatCliPrimStepCost1 callerBase R₁) qP1_0 qP hqP1
      have hCostDef : flatCliPrimStepCost1 callerBase R₁ = 110 + 2 * callerBase + 2 * flatCliDispR1 R₁ := rfl
      refine ⟨by clear * - htQ hTm hMulP hCostDef hwP1; omega, fun aWords _ hwP2 =>
        ⟨by have := phIdx.isLt; clear * - htQ hTm hMulP hCostDef hwP2 this; omega,
         by have := phIdx.isLt; clear * - htQ hTm hMulP hCostDef hwP2 this; omega⟩⟩)
    (fun {tU qP qG wP _ _ qLen aWords st c_pre c_q c_d c_after outLen}
        hEx htQ hqQ hmemQ hFrQ hMemD hFrD hQD htD hMemA hQA htA hFrA ht1 hqP1 _ hwP1 => by
      rcases st with ⟨qF, rem₁, tR2, qP2, wP2, snap₂⟩
      rcases hEx with ⟨hC1, hFL, htR2, hqP2, hwP2, hDec, hIP, hFS2, hFr, hMem, hQ, hTm⟩
      have hMulP := mul_sub_succ_split (flatCliPrimStepCost1 callerBase R₁) qP1_0 qP hqP1
      have hCostDef : flatCliPrimStepCost1 callerBase R₁ = 110 + 2 * callerBase + 2 * flatCliDispR1 R₁ := rfl
      refine ⟨hC1, hFL, htR2, hqP2, hwP2, hDec, hIP, hFS2,
        fun rg hrg => (hFrA rg (regFr_ne_tmp1 hrg) (hrg.2.2.2.2.1 outLen)).trans
          ((hFrD rg hrg.1 hrg.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.1 hrg.2.2.2.1).trans
            ((hFrQ rg (flatCliR1RegFrame_notMem_qRegs hrg)).trans (hFr rg hrg))),
        fun a ha => by rw [hMemA, hMemD a (memFr_out1_2 ha) (memFr_out_hub EC.G_geom ha), hmemQ]; exact hMem a ha,
        by rw [hQA, hQD, hqQ, hQ]; omega,
        by have := phIdx.isLt; clear * - htQ htD htA hTm hMulP hCostDef ht1 hwP1 this; omega⟩)
    (fun {tU qP qG wP _ _ st c_pre c_q} hEx htQ _ _ _ => by
      rcases st with ⟨qF, rem₁, tR2, qP2, wP2, snap₂⟩
      rcases hEx with ⟨_, _, _, _, _, _, _, _, _, _, _, hTm⟩
      clear * - htQ hTm htResLe; omega)
    (fun {f tU qP qG wP cap0' cap1' st c₀ c_pre c_q c_fz ptr len outR outLen g1q rem}
        hQF hpQ _ hPreT hFitQ hDec _ _ _ hqP _ _ _ hB hEx htQ hqQ hmemQ hFrQ
        hGFz hpcFz hmemFz hqFz htFz hFrFz => by
      rcases st with ⟨qF, rem₁, tR2, qP2, wP2, snap₂⟩
      dsimp only at hQF; subst hQF
      rcases hEx with ⟨hC1Eq, _, htR2, hqP2, hwP2, _, hIP, hFS2, hFr, hMem, hQ, hTm⟩
      subst hC1Eq
      have hEq : runR1 (f + 1) c₀ 0 snap₂ = onFZ snap₂ := by
        unfold runR1 flatCliStage1R1Run; simp [hpQ, hPreT, hFitQ, hDec]
      dsimp only [RHS]; rw [hEq]
      have hFrZ : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_fz.data.regs rg = c_in.data.regs rg := fun rg hrg =>
        (hFrFz rg (regFr_ne_tmp1 hrg)).trans ((hFrQ rg (flatCliR1RegFrame_notMem_qRegs hrg)).trans (hFr rg hrg))
      have hMemZ : ∀ a, FlatCliR1MemFrame w slotWords a → c_fz.data.mem a = c_in.data.mem a := fun a ha => by
        rw [hmemFz, hmemQ]; exact hMem a ha
      obtain ⟨c₀_cd, c_cd, hLoadCD, eAH, hGCD, hpcCD, _, _, _, hC0Regs, hBit2CD, hPh2CD,
        hMem2CD, hMemOutCD, hqCD, htCD, hFrCD⟩ :=
        flatAdvHaltCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) EC.G_geom
          (flatCtrl_ne_sys 3 (by decide)) (flatCtrl_ne_sys 20 (by decide))
          (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))
          (by have := EC.G_geom.pow_eq; omega) C.hProgR1Halt snap₂ c_fz hGFz hpcFz
          (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) EC.G_geom.hw_lo; omega)
          (fun u hu => by rw [hmemFz, hmemQ]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
          (by clear * - htFz htQ hTm htResLe; omega)
      rw [eAH]
      exact C.execAdvHaltToCD 0 rem₁ tR2 qP2 wP2 cap0' snap₂ false c₀_cd c_fz c_cd
        (hqP2.trans hqP2Le) hIP hFS2 hLoadCD hGCD hpcCD hC0Regs hBit2CD hPh2CD hMem2CD hMemOutCD hFrCD
        (C.baseInv_of_r1Frame hBaseIn hFrZ hMemZ) ((hFrZ fcPaused (flatCliR1RegFrame_flatCtrl 2)).trans hP0In)
        ((hFrFz _ (flatCap_ne_sys 0 16 (by decide))).trans ((hFrQ _ (fsp_notMem5_cap 0)).trans hB.2.2.2.2.2.2.1))
        ((hFrFz _ (flatCap_ne_sys 1 16 (by decide))).trans ((hFrQ _ (fsp_notMem5_cap 1)).trans hB.2.2.2.2.2.2.2.1))
        (fun i => (hFrFz _ (embFlatR2_ne_sys hr₂ i 16 (by decide))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 i)))
        (by rw [hqCD, hqFz, hqQ, hQ]; clear * - hQIn hqP2 hqP; omega)
        (by clear * - htCD htFz htQ hTm htResLe; omega))
    (fun {tU qP qG wP _ _ qF' st c_pre c_q g1q} hQF hEx htQ hLenG1 _ _ hqG1 _ => by
      rcases st with ⟨qF, rem₁, tR2, qP2, wP2, snap₂⟩
      dsimp only at hQF; subst hQF
      rcases hEx with ⟨_, hFL, _, _, _, _, _, _, _, _, _, hTm⟩
      have hMulG := mul_sub_succ_split (flatCliR1G1StepCost w n_1 nAns_1 R₁) qG1_0 qG hqG1
      have hDiv := Nat.div_le_div_right (c := w) hLenG1
      have hGDef : flatCliR1G1StepCost w n_1 nAns_1 R₁ =
          160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁ := rfl
      exact ⟨by unfold Fits at hFitF1 ⊢; omega, by clear * - htQ hTm hMulG hGDef hLenG1 hDiv; omega⟩)
    (fun {f tU qP qG wP cap0' cap1' qF' k st c₀ c_pre c_q c_rq ptr len outR outLen g1q rem}
        hQF hFitsC0_k hSite hpQ hTimeEq hPreT hQA hFitQ hIco hDec hKind1 hLenG1 hRawLen
        htU hqP hqG1 hqGMax hwP hAnsAll hB hEx hGQ htQ hqQ hmemQ hRegsQ hMemQ hFrQ
        hGRq hpcRq hFRq hSORq hSRRq hSLRq hPh2Rq hmemRq hqRq htRq hFrRq hResumeG1 => by
      rcases st with ⟨qF, rem₁, tR2, qP2, wP2, snap₂⟩
      dsimp only at hQF; subst hQF
      rcases hEx with ⟨hC1Eq, hFL, htR2, hqP2, hwP2, hDecN, hIP, hFS2, hFr, hMem, hQ, hTm⟩
      subst cap1'
      have hRemPos : 0 < rem₁ (kindOf1 g1q) := remDecN_pos hKindBound hDecN (by omega) hKind1
      obtain ⟨⟨c₀_p, hLoadP, hHP⟩, hCP⟩ := hR2PreSpec_of_S S qF' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hLenG1 hRemPos
      obtain ⟨_, _, _, hRegsP, hMemP⟩ := flatRamLoad_props hLoadP
      obtain ⟨hMem2Rq, hMem1Rq, hSlot2Rq⟩ := flatR1GameQ_mem_props (mem₂ := snap₂.data.mem) hw0 hmemRq
        (fun u hu => by rw [hmemQ]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
      have hMemRqFrame : ∀ a, FlatCliR1MemFrame w slotWords a → c_rq.data.mem a = c_in.data.mem a := fun a ha => by
        rw [hmemRq]
        have hS2G := flatSlot_ge_three_bank w slotWords 2
        have hS4G := flatSlot_ge_three_bank w slotWords 4
        have hS4E := flatSlot_end_le_four_bank EC.G_geom (s := 4) (by decide)
        have hS2E := flatSlot_end_le_four_bank EC.G_geom (s := 2) (by decide)
        have hL1 : 1 + (packBits w (BitCodec.encode g1q)).length ≤ bankSz w := by
          rw [packBits_length hw0]; exact le_trans (Nat.add_le_add_left (wordsFor_mono w hLenG1) 1) EC.hBankG1
        have hL2 : (packBits w (true :: BitCodec.encode g1q)).length ≤ slotWords := by
          rw [packBits_length hw0]; exact le_trans (wordsFor_mono w (by simp; omega : (true :: BitCodec.encode g1q).length ≤ n_1 + nAns_1 + 2)) EC.hSlotG1
        have hL4 : (packBits w (BitCodec.encode g1q)).length ≤ slotWords := by
          rw [packBits_length hw0]; exact le_trans (wordsFor_mono w (by omega : (BitCodec.encode g1q).length ≤ n_1 + nAns_1 + 2)) EC.hSlotG1
        rcases ha with h0 | ⟨h3, h2⟩ | ⟨h4, _⟩ | hH
        · rw [writeWords_out _ _ _ a (Or.inl (by omega)), writeWords_out _ _ _ a (Or.inl (by omega)),
            writeWords_out _ _ _ a (Or.inl (by omega)), hmemQ]; exact hMem a (Or.inl h0)
        · rw [writeWords_out _ _ _ a (Or.inr (by simp; omega)), writeWords_out _ _ _ a (Or.inl (by unfold flatSlot at h2 ⊢; omega)),
            writeWords_out _ _ _ a (Or.inl h2), hmemQ]; exact hMem a (Or.inr (Or.inl ⟨h3, h2⟩))
        · rw [writeWords_out _ _ _ a (Or.inr (by simp; omega)), writeWords_out _ _ _ a (Or.inr (by omega)),
            writeWords_out _ _ _ a (Or.inr (by omega)), hmemQ]; exact hMem a (Or.inr (Or.inr (Or.inl ⟨h4, by assumption⟩)))
        · rw [writeWords_out _ _ _ a (Or.inr (by unfold hubBuf2Addr at hH; simp; omega)),
            writeWords_out _ _ _ a (Or.inr (by unfold hubBuf2Addr at hH; omega)),
            writeWords_out _ _ _ a (Or.inr (by unfold hubBuf2Addr at hH; omega)), hmemQ]
          exact hMem a (Or.inr (Or.inr (Or.inr hH)))
      have hFrRqIn : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_rq.data.regs rg = c_in.data.regs rg := fun rg hrg =>
        (hFrRq rg (flatCliR1RegFrame_notMem_r1GameQ hrg)).trans
          ((hFrQ rg (flatCliR1RegFrame_notMem_qRegs hrg)).trans (hFr rg hrg))
      have hMulG := mul_sub_succ_split (flatCliR1G1StepCost w n_1 nAns_1 R₁) qG1_0 qG hqG1
      have hDiv1 := Nat.div_le_div_right (c := w) hLenG1
      have hGDef : flatCliR1G1StepCost w n_1 nAns_1 R₁ =
          160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁ := rfl
      obtain ⟨hkSite, hSiteEq⟩ := hSite
      have hKFind : (advQuerySitesAux 0 p₁).findIdx (fun s => s.1 == c₀.pc) = k :=
        advQuerySitesAux_findIdx_eq 0 p₁ k hkSite c₀.pc ptr len outR outLen hSiteEq
      let contPre : List Bool → RAMCfg R₂.r →
          OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
        fun outBits c₂' => match outBits with
        | [] => pure (zeroPrefixCtx, .aborted)
        | true :: chBits => onPause g1q chBits ⟨c₂'.data, c₂'.touched⟩ c₀ f ptr len outR outLen k
        | false :: respBits =>
            let bits := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q respBits⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
            let c₀' := Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore.relocQNextCfg w c₀ ptr len outR outLen bits
            if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) then
              if c₀'.time ≤ T₁ then runR1 f c₀' qF' ⟨c₂'.data, c₂'.touched⟩
              else pure (zeroPrefixCtx, .aborted)
            else pure (zeroPrefixCtx, .aborted)
      have hRHSEq : RHS (f + 1) (qF' + 1, rem₁, tR2, qP2, wP2, snap₂) c₀ =
          foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
            (fun res _ => match res with
              | some (out, c₂') => foldS1 (contPre out c₂')
              | none => K_next (zeroPrefixCtx, .aborted))
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
              (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePreP
                (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q) (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q) c₀_p)) () := by
        have hStep : runR1 (f + 1) c₀ (qF' + 1) snap₂ =
            (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePreP
                (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q) (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q) c₀_p >>=
              fun res => match res with | some (out, c₂') => contPre out c₂' | none => pure (zeroPrefixCtx, .aborted)) := by
          conv_lhs => unfold runR1 flatCliStage1R1Run
          simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte, flatEvalRAMPhase_eq_runWithin hLoadP, bind_assoc]
          exact bind_congr fun res => by
            cases res with
            | none => simp only [pure_bind]
            | some oc =>
                rcases oc with ⟨out, c₂'⟩; simp only [pure_bind, contPre]
                cases out with | nil => rfl | cons b tl => cases b with | false => rfl | true => simp only [hKFind]
        dsimp only [RHS]; rw [hStep, simulateQ_bind, foldSub_bind]
        congr 1; funext res st'; cases st'; cases res with
        | none => simp only [simulateQ_pure, foldSub_pure] | some _ => rfl
      rw [hRHSEq]
      let tResR2 := r1Cost (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - (qG + 1)) (wP1_0 - wP) +
        (21 * (n_1 + nAns_1) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁ + 70) + tReserve
      refine C.toR2Env.exec 1 (by have := EC.hR2DispLen; omega) (by decide) uR2PrePC preAbortChkPC
        R₂.handlePreP C.hR2Disp1 S.hR2PreSitesFit (flatModelDispR_ge_pre R₂) C.hProgR2Pre
        (tReserve := tResR2) Rel_final (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
        (fun out c₂' => foldS1 (contPre out c₂')) (K_next (zeroPrefixCtx, .aborted))
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (hwP2.trans hwP2Le)
        snap₂ (BitCodec.encode g1q) c₀_p hLoadP hFS2 hHP (hCP c₀_p hLoadP) cap0' cap1 c_rq hGRq
        (hpcRq.trans C.hR2PreEq.symm)
        ((hFrRq _ (flatCap_notMem_r1GameQ 8 (by decide) 0)).trans ((hFrQ _ (fsp_notMem5_cap 0)).trans hB.2.2.2.2.2.2.1))
        ((hFrRq _ (flatCap_notMem_r1GameQ 8 (by decide) 1)).trans ((hFrQ _ (fsp_notMem5_cap 1)).trans hB.2.2.2.2.2.2.2.1))
        ((hFrRq _ (flatFA_notMem_r1GameQ 8 (by decide) _ (by dsimp only; decide))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hB.2.2.2.2.2.2.2.2.2.1))
        hPh2Rq
        (fun i => ((hFrRq _ (flatFA_notMem_r1GameQ 8 (by decide) _ (by have := i.isLt; simp; omega))).trans
          ((hFrQ _ (fsp_notMem5_fA _)).trans (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 i))).trans (congrFun hRegsP.symm i))
        (fun u hu => (hMem2Rq u hu).trans (congrFun hMemP.symm u))
        (by dsimp only [tResR2]; clear * - htRq htQ hTm hMulG hGDef hLenG1 hDiv1; omega) ?_
      intro outBits c₂' tU2 qP2_u wP2_u cap0'' c_ex2 hPost2 hFitsC2' htU2 hqP2_u hwP2_u hGEx2 hpcEx2
        hC0Ex2 hC1Ex2 hALEx2 hAPGe2 hAPEnd2 hUnp2 hR2Ex2 hMem2Ex2 hFrEx2 hMemOut2 hQEx2 hTimeEx2
      have hFrEx2In : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_ex2.data.regs rg = c_in.data.regs rg := fun rg hrg =>
        (hFrEx2 rg hrg.1 hrg.2.2.2.2.2.2.1 (fun _ => hrg.2.2.2.2.2.2.2.1) hrg.2.1 hrg.2.2.2.1 hrg.2.2.1 hrg.2.2.2.2.2.1).trans
          (hFrRqIn rg hrg)
      have hMemEx2In : ∀ a, FlatCliR1MemFrame w slotWords a → c_ex2.data.mem a = c_in.data.mem a := fun a ha =>
        (hMemOut2 a (memFr_out2 EC.G_geom ha)).trans (hMemRqFrame a ha)
      have hFrEx2Ctrl : ∀ (ci : ℕ) (hci : ci < 32), ci ≠ 0 → ci ≠ 1 → c_ex2.data.regs (flatCtrl ci hci) = c_rq.data.regs (flatCtrl ci hci) :=
        fun ci hci n0 n1 => hFrEx2 _ (isHubSavedReg_flatCtrl 0 ci hci) (flatCtrl_ne_flatCtrl hci (by decide) n0)
          (fun _ => flatCtrl_ne_flatCtrl hci (by decide) n1) (flatCtrl_ne_sys ci hci 10 (by decide))
          (flatCtrl_ne_hubCaller ci hci) (flatCtrl_ne_sys ci hci 13 (by decide)) (fun i => (embFlatR2_ne_flatCtrl hr₂ i ci hci).symm)
      cases outBits with
      | nil =>
          let c_ab : FlatCliCfg r_A := ⟨abortStage1PC, c_ex2.data, c_ex2.time + 1, c_ex2.queries, c_ex2.touched⟩
          have eBr : ramExec (spec := spec_out) w p maxTime c_ex2 = ramExec w p maxTime c_ab := by
            simpa [c_ab, hpcEx2] using exec_branch_eq_true (spec := spec_out) (maxTime := maxTime) c_ex2
              (hpcEx2 ▸ C.hpAbChk) (by rw [hALEx2, hGEx2.hZero]; rfl) (by dsimp [tResR2] at hTimeEx2; clear * - hTimeEx2 htResLe; omega)
          rw [eBr]; dsimp only [contPre]; rw [simulateQ_pure, foldSub_pure]
          exact C.execAbort cap0'' c_ab { hGEx2 with } rfl hC0Ex2 hC1Ex2
            (C.baseInv_of_r1Frame hBaseIn hFrEx2In hMemEx2In)
            (by dsimp [c_ab]; rw [hQEx2, hqRq, hqQ, hQ]; clear * - hQIn hqP hqP2 hqP2_u; omega)
            (by dsimp [c_ab, tResR2] at hTimeEx2 ⊢; clear * - hTimeEx2 htResLe; omega)
      | cons tag tl =>
          let c_pe0 : FlatCliCfg r_A := ⟨preExitPC, c_ex2.data, c_ex2.time + 1, c_ex2.queries, c_ex2.touched⟩
          have eBr : ramExec (spec := spec_out) w p maxTime c_ex2 = ramExec w p maxTime c_pe0 := by
            simpa [c_pe0, hpcEx2, C.hPreExEq] using exec_branch_eq_false (spec := spec_out) (maxTime := maxTime) c_ex2
              (hpcEx2 ▸ C.hpAbChk) (by rw [hALEx2, hGEx2.hZero]; simp) (by dsimp [tResR2] at hTimeEx2; clear * - hTimeEx2 htResLe; omega)
          have hSlot2Ex2 : unpackWords w c_ex2.data.mem (flatSlot w slotWords 2) ((BitCodec.encode g1q).length + 1) =
              true :: BitCodec.encode g1q := by
            have hS2G := flatSlot_ge_three_bank w slotWords 2
            have hS2E := flatSlot_end_le_four_bank EC.G_geom (s := 2) (by decide)
            have hL2 := (wordsFor_mono w (by omega : (BitCodec.encode g1q).length + 1 ≤ n_1 + nAns_1 + 2)).trans EC.hSlotG1
            exact (unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj =>
              hMemOut2 _ (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))).trans
              (hSlot2Rq (le_trans (Nat.add_le_add_left (wordsFor_mono w hLenG1) 1) EC.hBankG1) hL2)
          have hR1Ex2 : C.R1B c₀.data c_ex2 :=
            ⟨fun i => (hFrEx2 _ (isHubSavedReg_fA hrChain 0 _) (embFlatR1_ne_flatCtrl hr₁ i 0 (by decide))
                (fun _ => embFlatR1_ne_flatCtrl hr₁ i 1 (by decide)) (embFlatR1_ne_sys hr₁ i 10 (by decide))
                (embFlatR1_ne_hubCaller hr₁ i) (embFlatR1_ne_sys hr₁ i 13 (by decide)) (fun j => embFlatR1_ne_embFlatR2 hr₁ hr₂ i j)).trans
                ((hFrRq _ (flatFA_notMem_r1GameQ 8 (by decide) _ (by have := i.isLt; simp; omega))).trans (hRegsQ i)),
             fun u hu => (hMemOut2 _ (Or.inl (by omega))).trans ((hMem1Rq u hu).trans (hMemQ u hu))⟩
          have hPreTag : wordsFor w tl.length ≤ slotWords ∧ Fits w (tl.length + 1) ∧
              c_pe0.time + (11 * (tl.length / w) + 24) ≤ maxTime := by
            cases tag with
            | true =>
                obtain ⟨hChLen, _, _⟩ := hPost2.2.2.2.2
                have hFC := S.hFitCh; have := Nat.div_le_div_right (c := w) hChLen
                exact ⟨(wordsFor_mono w hChLen).trans S.hSlotCh, by unfold Fits at hFC ⊢; omega,
                  by dsimp [c_pe0, tResR2] at hTimeEx2 ⊢; clear * - hTimeEx2 htResLe this; omega⟩
            | false =>
                obtain ⟨hRespLen, _, _⟩ := hPost2.2.2.2.2
                have hRespMax : tl.length ≤ nAns_1 := le_trans hRespLen (EC.hAnsG1Le g1q hLenG1)
                have hFG := EC.hFitG1; have := Nat.div_le_div_right (c := w) hRespMax
                exact ⟨(wordsFor_mono w (by omega : tl.length ≤ n_1 + nAns_1 + 2)).trans EC.hSlotG1,
                  by unfold Fits at hFG ⊢; omega,
                  by dsimp [c_pe0, tResR2] at hTimeEx2 ⊢; clear * - hTimeEx2 this; omega⟩
          obtain ⟨c_pe, ePe, hGPe, hpcPe, hAPPe, hALPe, hP1Pe, hPFPe, hmemPe, hqPe, htPe, hFrPe⟩ :=
            flatPreExitCode_exec (spec := spec_out) (maxTime := maxTime) EC.G_geom C.hProgPreEx tag tl c_pe0
              { hGEx2 with } rfl (by simpa [c_pe0, hALEx2] using hUnp2) (by simpa [c_pe0, hALEx2] using hAPEnd2)
              hPreTag.1 (by simpa [c_pe0, hALEx2] using hPreTag.2.1) hPreTag.2.2
          rw [eBr, ePe]; dsimp only [contPre]
          have hS3G := flatSlot_ge_three_bank w slotWords 3
          have hS3E := flatSlot_end_le_four_bank EC.G_geom (s := 3) (by decide)
          have hUnpS3 : unpackWords w c_pe.data.mem (flatSlot w slotWords 3) tl.length = tl := by
            rw [hmemPe]; exact unpackWords_writeWords_packBits hw0 _ _ _
          have hUnpS2Pe : unpackWords w c_pe.data.mem (flatSlot w slotWords 2) ((BitCodec.encode g1q).length + 1) =
              true :: BitCodec.encode g1q := by
            rw [← hSlot2Ex2]; refine unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj => ?_
            have hL2 := (wordsFor_mono w (by omega : (BitCodec.encode g1q).length + 1 ≤ n_1 + nAns_1 + 2)).trans EC.hSlotG1
            rw [hmemPe, writeWords_out _ (flatSlot w slotWords 3) _ _ (Or.inl (by unfold flatSlot; omega))]
          have hMemPeIn : ∀ a, FlatCliR1MemFrame w slotWords a → c_pe.data.mem a = c_in.data.mem a := fun a ha => by
            rw [hmemPe, writeWords_out _ (flatSlot w slotWords 3) _ a (by
              rw [packBits_length hw0]; rcases memFr_out3 EC.G_geom ha with h | h
              · exact Or.inl h
              · exact Or.inr (by have := hPreTag.1; omega))]
            exact hMemEx2In a ha
          have hPeCtrl : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (n0 : ci ≠ 0 := by decide) (n1 : ci ≠ 1 := by decide) (n2 : ci ≠ 2 := by decide),
              c_pe.data.regs (flatCtrl ci hci) = c_rq.data.regs (flatCtrl ci hci) := fun ci hci n0 n1 n2 =>
            (hFrPe _ (flatFA_notMem_preExit _ (flatCtrl_ne_flatCtrl hci (by decide) n2))).trans (hFrEx2Ctrl ci hci n0 n1)
          have hC0Pe : c_pe.data.regs (capReg 0) = cap0'' := (hFrPe _ (flatCap_notMem_preExit 0)).trans hC0Ex2
          have hC1Pe : c_pe.data.regs (capReg 1) = cap1 := (hFrPe _ (flatCap_notMem_preExit 1)).trans hC1Ex2
          have hR1Pe : C.R1B c₀.data c_pe :=
            ⟨fun i => (hFrPe _ (flatFA_notMem_preExit _ (embFlatR1_ne_flatCtrl hr₁ i 2 (by decide)))).trans (hR1Ex2.1 i),
             fun u hu => by rw [hmemPe, writeWords_out _ (flatSlot w slotWords 3) _ _ (Or.inl (by omega))]; exact hR1Ex2.2 u hu⟩
          have hR2Pe : C.R2B c₂'.data c_pe :=
            ⟨fun i => (hFrPe _ (flatFA_notMem_preExit _ (embFlatR2_ne_flatCtrl hr₂ i 2 (by decide)))).trans (hR2Ex2 i),
             fun u hu => by rw [hmemPe, writeWords_out _ (flatSlot w slotWords 3) _ _ (Or.inl (by omega))]; exact hMem2Ex2 u hu⟩
          cases tag with
          | true =>
              obtain ⟨hChLen, ⟨ctx, remCtx, hDecCtx⟩, hInvP⟩ := hPost2.2.2.2.2
              have hDivCh := Nat.div_le_div_right (c := w) hChLen
              exact hOnPause g1q tl ctx remCtx ⟨c₂'.data, c₂'.touched⟩ c₀ f ptr len outR outLen k
                (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) qP qG wP
                (tR2 - tU2) (qP2 - qP2_u) (wP2 - wP2_u) cap0'' c_pe hChLen hDecCtx (hTimeEq ▸ htU) hqP hqG1 hwP
                (by omega) (by omega) (by omega) hInvP hFitsC2' hFitsC0_k
                ⟨hKindBound, remDecN_step hKindBound hDecN (by omega) hKind1,
                  fun a ha => let ⟨h1, h2, h3, h4, h5, h6⟩ := hAnsAll a ha
                    ⟨h1, h2, h3, h4, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => h.1) h5, h6⟩⟩ ⟨hkSite, hSiteEq⟩ hpQ hRawLen hLenG1
                hPreT hQA hFitQ hIco hGPe hpcPe hC0Pe hC1Pe (hP1Pe rfl)
                ((hPeCtrl 13).trans hSORq) ((hPeCtrl 14).trans hSRRq)
                ((hPeCtrl 15).trans (hSLRq.trans hRawLen.symm))
                hAPPe hUnpS3 (hRawLen.symm ▸ hUnpS2Pe) hR1Pe hR2Pe
                (fun rg hrg hNeP => (hFrPe rg (flatCliR1RegFrame_notMem_preExit hrg hNeP)).trans (hFrEx2In rg hrg))
                hMemPeIn
                (by rw [hqPe]; dsimp [c_pe0]; rw [hQEx2, hqRq, hqQ, hQ]; clear * - hqP2 hqP2_u; omega)
                (by dsimp [c_pe0, tResR2] at htPe hTimeEx2 ⊢; rw [hTimeEq]; clear * - htPe hTimeEx2 hDivCh htResLe; omega)
          | false =>
              obtain ⟨hRespLen, hPairEnc, hIPNext⟩ := hPost2.2.2.2.2
              have hRespMax : tl.length ≤ nAns_1 := le_trans hRespLen (EC.hAnsG1Le g1q hLenG1)
              have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q tl) :=
                shortAnsAt_of_pair_encode_append hRespLen hPairEnc
              obtain ⟨hFA1, hFA2, hTA1, _⟩ := hAnsAll (ws₂.game.decR g1q tl) hShort1
              simp only [hFA1, hFA2, and_self, hTA1, ↓reduceIte]
              have hDivA := Nat.div_le_div_right (c := w) hRespMax
              have hFrRtIn : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_pe.data.regs rg = c_in.data.regs rg := fun rg hrg => by
                by_cases hp : rg = fcPaused
                · subst hp; exact (hPFPe rfl).trans (hFrEx2In fcPaused hrg)
                · exact (hFrPe rg (flatCliR1RegFrame_notMem_preExit hrg hp)).trans (hFrEx2In rg hrg)
              refine hResumeG1 (ws₂.game.decR g1q tl) tl
                (qF', Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1), tR2 - tU2, qP2 - qP2_u, wP2 - wP2_u, ⟨c₂'.data, c₂'.touched⟩)
                cap0'' cap1 c_pe hShort1 hPairEnc hRespLen hGPe hpcPe hC0Pe hC1Pe
                ((hFrRtIn fcBank1 (flatCliR1RegFrame_flatCtrl 5)).trans hBaseIn.1)
                ((hFrRtIn fcBank2 (flatCliR1RegFrame_flatCtrl 6)).trans hBaseIn.2.1)
                ((hFrRtIn fcR1SavePh (flatCliR1RegFrame_flatCtrl 16)).trans hPhIn)
                ((hPeCtrl 8).trans hFRq) ((hPeCtrl 13).trans hSORq)
                ((hPeCtrl 14).trans hSRRq) ((hPeCtrl 15).trans hSLRq)
                hALPe hUnpS2Pe (by rw [hAPPe]; exact hUnpS3) (by rw [hAPPe]; omega) (by rw [hAPPe]; omega)
                hR1Pe.1 hR1Pe.2 hR2Pe.1 hR2Pe.2
                (by dsimp [c_pe0, tResR2] at htPe hTimeEx2 ⊢; clear * - htPe hTimeEx2 hLenG1 hRespMax hDivA; omega) ?_
              intro c_gr c_after hMemA hMemOutGr hQA' htA hFrGr hFrA
              refine ⟨rfl, by omega, by omega, by omega, by omega, remDecN_step hKindBound hDecN (by omega) hKind1, hIPNext, hFitsC2',
                fun rg hrg => (hFrA rg (regFr_ne_tmp1 hrg) (hrg.2.2.2.2.1 outLen)).trans
                  ((hFrGr rg (flatCliR1RegFrame_notMem_gameRet hrg)).trans (hFrRtIn rg hrg)),
                fun a ha => by rw [hMemA, hMemOutGr a (memFr_out1_2 ha)]; exact hMemPeIn a ha,
                by rw [hQA', hqPe]; dsimp [c_pe0]; rw [hQEx2, hqRq, hqQ, hQ]; clear * - hqP2 hqP2_u; omega,
                by dsimp [c_pe0, tResR2] at htPe hTimeEx2 ⊢; clear * - htA htPe hTimeEx2 hLenG1 hRespMax hDivA; omega⟩)
    T₁ 0 0 0 cap0 cap1 (qFuel₁_0, rem₁_0, tR2_0, qP2_0, wP2_0, snap₂_0) c₀ c_in
    hFitsC0 hHR1 hCR1 (by rw [hpcIn, hC0pc, Computational.Proofs.WordRAM.Link.RelocCallUnit2.callOff2_zero, Nat.add_zero])
    hR1In.1 hR1In.2
    ⟨hGIn.hZero, hGIn.hOne, hGIn.hW, fun a _ => hGIn.hMemFits a, hGIn.hTouched, hGIn.hCapsFit,
     hC0In, hC1In, hBaseIn.1, hBaseIn.2.1, hPhIn, hF1In, hR2In.1, hR2In.2⟩
    ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, RemDecN.zero rem₁_0, hInvPre0, hFitsSnap2,
     fun _ _ => rfl, fun _ _ => rfl, by omega, by rw [hC0t]; simpa using hTimeIn⟩

/-! ## §3. Stage-1 `R₁.finishP` & Adversary Loop (`Cli1CCtx.execFinRun`, `Cli1CCtx.execAdvLoop`) -/

set_option maxHeartbeats 800000 in
/-- Executes `flatCliStage1FinRun` starting at `uR1FinPC` through `R₁.finishP` and `R₂.chDoneP`. -/
private theorem Cli1CCtx.execFinRun (C : C1Ctx) (uR1FinPC : ℕ)
    (hR1Disp2 : r1DispPCs[2]'(by have := EC.hR1DispLen; omega) = relocCallDispPC2 uR1FinPC R₁.finishP)
    (hProgR1Fin : ProgAt p uR1FinPC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
        uR1FinPC r1QRouterPC r1HaltPC faultPC R₁.finishP))
    (fuelA_rem : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ) (rem₁ : Fin K₁ → ℕ)
    (qFuel₁' tR2 qP2 wP2 cap0 : ℕ)
    (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r) (b₁ : Bool) (c₀_fin : RAMCfg R₁.r)
    (hqP1Le : qP1 ≤ Q_P1_tot) (hqP2Le : qP2 ≤ Q_P2_tot)
    (hInvR1 : InvR1 fuelA_rem rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hInvPre : InvPre qFuel₁' rem₁ tR2 qP2 wP2 snap₂)
    (hFitsSnap1 : RAMDataFits w snap₁.data) (hFitsSnap2 : RAMDataFits w snap₂.data)
    (hFitF1 : Fits w qFuel₁') (hLoadFin : ramLoad w snap₁ [b₁] = some c₀_fin)
    (c : FlatCliCfg r_A) (hG : GlobalStateInv w c) (hpc : c.pc = uR1FinPC)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hBase : C.BaseInv c) (hF1P : c.data.regs fcFuel1P = qFuel₁')
    (hP0 : c.data.regs fcPaused = 0) (hPh1 : c.data.regs fcR1SavePh = 2)
    (hR1 : C.R1B c₀_fin.data c) (hR2 : C.R2B snap₂.data c)
    (hQ : c.queries + qP1 + qP2 ≤ Q_P1_tot + Q_P2_tot)
    (hTime : c.time + r1Cost tR1 qP1 qG1 wP1 + r2Cost tR2 qP2 wP2 +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + flatCliResumeOverhead n_1 nAns_1 R₁ +
        16520 + 11 * (nChMax / w) + extraSubTime + postReserve) ≤ maxTime) :
    CQB cap0 cap1 (execQ c) (foldS1 (flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁ R₂
      (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx b₁ snap₁ qFuel₁' snap₂)) := by
  have hw0 : 0 < w := by have := EC.G_geom.hw_lo; omega
  obtain ⟨⟨c₀', hLoad', hHFin⟩, hCFin⟩ := S.hR1Fin fuelA_rem rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hInvR1
  rw [hLoadFin] at hLoad'; injection hLoad' with hEq; subst hEq
  unfold flatCliStage1FinRun; rw [hLoadFin]
  let tResFin := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + flatCliResumeOverhead n_1 nAns_1 R₁ +
    16500 + 11 * (nChMax / w) + extraSubTime + postReserve
  refine C.execR1 (qG_max := qG_fin) (tReserve := tResFin) g1KindFin ⟨2, by decide⟩ uR1FinPC r1HaltPC
    R₁.finishP hR1Disp2 S.hR1FinSitesFit (flatCliDispR1_ge_fin R₁) hProgR1Fin
    (by dsimp [tResFin]; omega) _ _
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    (S.hInvW.1 _ _ _ _ _ _ _ _ hInvR1) hqP2Le (S.hInvW.2.1 _ _ _ _ _ _ hInvPre)
    snap₁ [b₁] c₀_fin hLoadFin hFitsSnap1 hHFin (hCFin c₀_fin hLoadFin) qFuel₁' rem₁ snap₂
    (S.hR1FinKindBound fuelA_rem rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hInvR1) hInvPre hFitsSnap2 hFitF1
    cap0 c hG hpc hC0 hC1 hBase hF1P hP0 hPh1 hR1 hR2 hQ (by dsimp [tResFin]; clear * - hTime; omega) ?_ ?_
  · intro g1q chBits ctx remCtx snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      rem₁' qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' c_pe
      _ hDecCtx htR1_u hqP1_u hqG1_u hwP1_u _ hqP2' _
      hInvPaused hFitsS2' hFitsR1 hPausedR1 hSite1 hpQ1 hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1
      hGPe hpcPe hC0Pe hC1Pe hP1Pe hSOPe hSRPe hSLPe hAPPe hUnpCh hUnpS2
      hR1Pe hR2Pe hFrPe hMemFrPe hQPe hTimePe
    let o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r := (ctx, .pausedFin g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁)
    have hVal : FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
        qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁' (tR1 - c_R1.time) (qP1 - qP1_u) (qG1 - (qG1_u + 1)) (wP1 - wP1_u) tR2' qP2' wP2' :=
      ⟨by omega, by omega, hInvPaused, tR1, qP1, qG1, wP1, qP1_u, qG1_u, wP1_u, rem₁,
        htR1_u, rfl, by omega, hqP1Le, by omega, by omega, hPausedR1⟩
    have hMinCost : minCostC o ≤
        remTmC (tR1 - c_R1.time) (qP1 - qP1_u) (qG1 - (qG1_u + 1)) (wP1 - wP1_u) tR2' qP2' wP2' 0 0 +
        flatCliResumeOverhead n_1 nAns_1 R₁ + 200 := flatCliMinCost_pausedFin_le hVal
    exact C.execPaused o rfl hDecCtx hPausedR1 hFitsS2' hFitsR1 hSite1 hpQ1
      hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1 hGPe hpcPe hC0Pe hC1Pe hP1Pe hPh1
      hSOPe hSRPe hSLPe hAPPe hUnpCh hUnpS2 hR1Pe hR2Pe hFrPe hMemFrPe hBase
      (by clear * - hQPe hQ hqP1_u hqP2'; omega)
      (by unfold flatCliRemTime at hMinCost; dsimp only [o, tResFin] at hMinCost hTimePe ⊢; clear * - hMinCost hTimePe; omega)
      fun _ hFrCtrlP _ _ hBaseR1 =>
        ⟨(hFrCtrlP 5 (by decide) (by decide)).trans hBase.1, (hFrCtrlP 6 (by decide) (by decide)).trans hBase.2.1,
         (hFrCtrlP 9 (by decide) (by decide)).trans hBase.2.2.1, hBaseR1,
         ⟨rem₁', tR1 - c_R1.time, qP1 - qP1_u, qG1 - (qG1_u + 1), wP1 - wP1_u, tR2', qP2', wP2', hVal⟩⟩
  · intro outFin _ qFuel₁'' snap₂' rem₁' _ qP1_u _ _ _ tR2' qP2' wP2' cap0' c_ex
      hPostFin _ hFitsS2' _ hqP1_u _ _ _ _ hqP2' _ _ _ hInvPre'
      hGEx hpcEx hC0Ex hC1Ex _ hALEx hAPGeEx hAPEndEx hUnpEx _ hR2Ex hFrEx hMemFrEx hQEx hTimeEx
    have hAPtrLt : c_ex.data.regs regAPtr < 15 * bankSz w := by
      obtain ⟨_, _, _, _, _, y, remB, hDecB⟩ := hPostFin
      have hLenPos : 0 < outFin.length := by cases outFin <;> simp [BitCodec.decode] at hDecB ⊢
      have hWPos : 1 ≤ wordsFor w outFin.length := by
        cases hL : outFin.length with | zero => omega | succ m => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
      omega
    obtain ⟨c₀_cd, c_cd, hLoadCD, eAH, hGCD, hpcCD, _, _, _, hC0Regs, hBit2CD, hPh2CD,
      hMem2CD, hMemOutCD, hqCD, htCD, hFrCD⟩ :=
      flatAdvHaltCode_exec_halt (spec := spec_out) (maxTime := maxTime) EC.G_geom
        (flatCtrl_ne_sys 3 (by decide)) (flatCtrl_ne_sys 20 (by decide))
        (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))
        (by have := EC.G_geom.pow_eq; omega) C.hProgR1Halt snap₂' c_ex hGEx hpcEx hAPtrLt
        (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) EC.G_geom.hw_lo; omega)
        hR2Ex.2 (by dsimp [tResFin] at hTimeEx; clear * - hTimeEx; omega)
    rw [show unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = outFin by rw [hALEx]; exact hUnpEx] at hLoadCD hBit2CD
    rw [eAH]
    exact C.execAdvHaltToCD qFuel₁'' rem₁' tR2' qP2' wP2' cap0' snap₂' (decodeOrDefault false outFin)
      c₀_cd c_ex c_cd (hqP2'.trans hqP2Le) hInvPre' hFitsS2' hLoadCD hGCD hpcCD hC0Regs hBit2CD hPh2CD
      hMem2CD hMemOutCD hFrCD (C.baseInv_of_r1Frame hBase hFrEx hMemFrEx)
      ((hFrEx _ (flatCliR1RegFrame_flatCtrl 2)).trans hP0) hC0Ex hC1Ex hR2Ex.1
      (by clear * - hqCD hQEx hQ hqP1_u hqP2'; omega)
      (by dsimp [tResFin] at hTimeEx; clear * - htCD hTimeEx; omega)

set_option maxHeartbeats 800000 in
/-- Stage-1 adversary execution loop (`p_A` in Bank `0`, `R₁.{handleP,finishP}` in Bank `1`,
`R₂.{handlePreP,chDoneP}` in Bank `2`), instantiated from `flatCliAdvLoop_exec_gen`. -/
private theorem Cli1CCtx.execAdvLoop (C : C1Ctx)
    (advBasePC advQBridgePC uR1HandlePC advQRetPC advHaltPC uR1FinPC : ℕ)
    (hUHandlePC : advQBridgePC + 56 = uR1HandlePC)
    (hUFinPC : advHaltPC + 12 = uR1FinPC)
    (hR1Disp1 : r1DispPCs[1]'(by have := EC.hR1DispLen; omega) = relocCallDispPC2 uR1HandlePC R₁.handleP)
    (hR1Disp2 : r1DispPCs[2]'(by have := EC.hR1DispLen; omega) = relocCallDispPC2 uR1FinPC R₁.finishP)
    (hProgAdv : ProgAt p advBasePC
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC advQBridgePC advHaltPC faultPC p_A))
    (hProgQB : ProgAt p advQBridgePC
      (flatAdvQBridgeCode w slotWords (bankSz w) 1 advQBridgePC (advHaltPC + 6) fcFuel1A fcR1SavePh))
    (hProgR1Handle : ProgAt p uR1HandlePC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
        uR1HandlePC r1QRouterPC advQRetPC faultPC R₁.handleP))
    (hProgQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A)))
    (hProgAdvHalt : ProgAt p advHaltPC (flatAdvHaltCode (bankSz w) 2 advHaltPC fcBit1 fcR1SavePh))
    (hProgR1Fin : ProgAt p uR1FinPC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
        uR1FinPC r1QRouterPC r1HaltPC faultPC R₁.finishP)) :
    ∀ (fuelA qFuelA' qFuel₁' : ℕ) (rem₀ : Fin K₀ → ℕ) (rem₁ : Fin K₁ → ℕ)
      (tR1 qP1 qG1 wP1 tR2 qP2 wP2 cap0 : ℕ)
      (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r) (c_L : FlatCliCfg r_A),
      qP1 ≤ Q_P1_tot → qP2 ≤ Q_P2_tot →
      RAMDataFits w c_A.data → RAMDataFits w snap₁.data → RAMDataFits w snap₂.data →
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q) p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFuelA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → InvPre qFuel₁' rem₁ tR2 qP2 wP2 snap₂ →
      Fits w qFuelA' → Fits w qFuel₁' → GlobalStateInv w c_L → c_L.pc = advBasePC + c_A.pc →
      c_L.data.regs (capReg 0) = cap0 → c_L.data.regs (capReg 1) = cap1 →
      C.BaseInv c_L → c_L.data.regs fcFuel1A = qFuelA' → c_L.data.regs fcFuel1P = qFuel₁' →
      c_L.data.regs fcPaused = 0 →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < bankSz w, c_L.data.mem u = c_A.data.mem u) →
      C.R1B snap₁.data c_L → C.R2B snap₂.data c_L →
      c_L.queries + qP1 + qP2 ≤ Q_P1_tot + Q_P2_tot →
      c_L.time + remTmC tR1 qP1 qG1 wP1 tR2 qP2 wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
        (flatCliResumeOverhead n_1 nAns_1 R₁ + 16600 + 42 * n_A + 11 * (nChMax / w) +
          extraSubTime + postReserve) ≤ maxTime →
      CQB cap0 cap1 (execQ c_L) (foldS1 (flatCliStage1AdvLoop w T_A p_A R₁
        (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR R₂
        (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
        fuelA c_A qFuelA' snap₁ qFuel₁' snap₂)) := by
  let advLoop := flatCliStage1AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁
    (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR R₂
    (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
  let σ := ℕ × ℕ × (Fin K₁ → ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × RAMSnapshot R₁.r × RAMSnapshot R₂.r
  let ExtraInv : σ → (Fin K₀ → ℕ) → ℕ → ℕ → RAMCfg r_A → FlatCliCfg r_A → Prop :=
    fun ⟨qFA, qF1, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂⟩ rem₀ cap0 cap1' c_A c_L =>
      qP1 ≤ Q_P1_tot ∧ qP2 ≤ Q_P2_tot ∧
      RAMDataFits w snap₁.data ∧ RAMDataFits w snap₂.data ∧
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ ∧ InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ ∧
      Fits w qFA ∧ Fits w qF1 ∧
      c_L.data.regs (capReg 0) = cap0 ∧ c_L.data.regs (capReg 1) = cap1' ∧ cap1' = cap1 ∧
      C.BaseInv c_L ∧ c_L.data.regs fcFuel1A = qFA ∧ c_L.data.regs fcFuel1P = qF1 ∧
      c_L.data.regs fcPaused = 0 ∧ C.R1B snap₁.data c_L ∧ C.R2B snap₂.data c_L ∧
      c_L.queries + qP1 + qP2 ≤ Q_P1_tot + Q_P2_tot ∧
      c_L.time + remTmC tR1 qP1 qG1 wP1 tR2 qP2 wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
        (flatCliResumeOverhead n_1 nAns_1 R₁ + 16600 + 42 * n_A + 11 * (nChMax / w) +
          extraSubTime + postReserve) ≤ maxTime
  let RHS : ℕ → RAMCfg r_A → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
    fun fuelA c_A ⟨qFA, qF1, _, _, _, _, _, _, _, _, snap₁, snap₂⟩ =>
      foldS1 (advLoop fuelA c_A qFA snap₁ qF1 snap₂)
  intro fuelA qFuelA' qFuel₁' rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 cap0 c_A snap₁ snap₂ c_L
    hqP1Le hqP2Le hFitsA hFitsS1 hFitsS2 hHaltsA hCanonA hKindA hInvR1 hInvPre hFitFA hFitF1
    hGL hpcL hC0L hC1L hBaseL hFAL hF1L hP0L hAdvRegs hMem0 hR1L hR2L hQL hTimeL
  refine flatCliAdvLoop_exec_gen EC.G_geom S.hLawG0 S.hASitesFit S.hGameQ0Pos S.hSlotQA S.hBankQA S.hFitQA
    hProgAdv hProgQB hProgQR hProgAdvHalt Rel_final (fun s => s.1) (fun s => s.2.2.2.2.2.2.2.2.2.2.1)
    ExtraInv RHS
    (fun hE _ _ _ => by have hT := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; unfold flatCliRemTime at hT; omega)
    (fun hE => by have hT := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; unfold flatCliRemTime at hT; omega)
    (fun hE _ => by have hT := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; unfold flatCliRemTime at hT; omega)
    (fun {s _ _ _ c_A c_A' c_L c_L'} hE htA' hTA' hqA' hFrL' hMemOut' hqL' htL' => by
      rcases s with ⟨qFA, qF1, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂⟩
      rcases hE with ⟨hqP1, hqP2, hFS1, hFS2, hIR1, hIP, hFFA, hFF1, hC0, hC1, hC1Eq, hB, hFA, hF1, hP0, hR1, hR2, hQL, hTL⟩
      refine ⟨hqP1, hqP2, hFS1, hFS2, hIR1, hIP, hFFA, hFF1,
        (hFrL' _ (fun j => (fAAdv_ne_capReg j 0).symm)).trans hC0,
        (hFrL' _ (fun j => (fAAdv_ne_capReg j 1).symm)).trans hC1, hC1Eq,
        ⟨(hFrL' _ (flatCtrl_ne_fAAdv 5 (by decide))).trans hB.1,
         (hFrL' _ (flatCtrl_ne_fAAdv 6 (by decide))).trans hB.2.1,
         (hFrL' _ (flatCtrl_ne_fAAdv 9 (by decide))).trans hB.2.2.1,
         fun a h1 h2 => (hMemOut' a (by omega)).trans (hB.2.2.2.1 a h1 h2),
         fun i h1 h2 => (hFrL' _ (flatFR_ne_fAAdv i)).trans (hB.2.2.2.2.1 i h1 h2),
         flatCli_t28_congr hB.2.2.2.2.2 fun _ _ => hMemOut' _ (by unfold topSlot28 slotBase; omega)⟩,
        (hFrL' _ (flatCtrl_ne_fAAdv 7 (by decide))).trans hFA,
        (hFrL' _ (flatCtrl_ne_fAAdv 8 (by decide))).trans hF1,
        (hFrL' _ (flatCtrl_ne_fAAdv 2 (by decide))).trans hP0,
        ⟨fun i => (hFrL' _ (embFlatR1_ne_fAAdv hr₁ i)).trans (hR1.1 i), fun u hu => (hMemOut' _ (by omega)).trans (hR1.2 u hu)⟩,
        ⟨fun i => (hFrL' _ (embFlatR2_ne_fAAdv hr₂ i)).trans (hR2.1 i), fun u hu => (hMemOut' _ (by omega)).trans (hR2.2 u hu)⟩,
        hqL'.symm ▸ hQL, by unfold flatCliRemTime at hTL ⊢; rw [hqA']; clear * - htL' hTL htA' hTA'; omega⟩)
    (fun {f c_A c_A' s} hNoQ hSW => by
      rcases s with ⟨qFA, qF1, _, _, _, _, _, _, _, _, snap₁, snap₂⟩
      have hSW2 := ramStepWithin_det_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      dsimp only [RHS, advLoop]; congr 1; congr 1; conv_lhs => unfold flatCliStage1AdvLoop
      split
      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
      · rw [hSW2, pure_bind])
    (fun {f bnd c_A s c_A_next d rs} hpR hBnd hSW => by
      rcases s with ⟨qFA, qF1, _, _, _, _, _, _, _, _, snap₁, snap₂⟩
      have hNoQ : ∀ ptr len o ol, p_A[c_A.pc]? ≠ some (.query ptr len o ol) := fun _ _ _ _ h => by rw [hpR] at h; cases h
      have hSW2 := ramStepWithin_rand_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      have hLoopEq : advLoop (f + 1) c_A qFA snap₁ qF1 snap₂ =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl bnd) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (bnd + 1))) >>=
            fun v => advLoop f (c_A_next v) qFA snap₁ qF1 snap₂) := by
        conv_lhs => unfold advLoop flatCliStage1AdvLoop
        split
        · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
        · rw [hSW2, bind_assoc]; exact bind_congr fun v => by rw [pure_bind]
      dsimp only [RHS]; rw [hLoopEq, simulateQ_bind]; simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]; rfl)
    (fun hE => ⟨hE.2.2.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2⟩)
    (fun {f cap0 cap1' s rem₀ c_A c_L c_prev c_fin b c₀_fin} hE hLoadF hGFin hpcFin hPhFin
        hmemPrev hqPrev hFrPrev hC0Regs hMem1Fin hMemOutFin hFrFin hqFin htFin hSrc => by
      rcases s with ⟨qFA, qF1, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂⟩
      rcases hE with ⟨hqP1, hqP2, hFS1, hFS2, hIR1, hIP, _, hFF1, hC0, hC1, hC1Eq, hB, _, hF1, hP0, hR1, hR2, hQL, hTL⟩
      cases hC1Eq
      have hBGe2 : 2 ≤ bankSz w :=
        Nat.le_trans (by decide : 2 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by have := EC.G_geom.hw_lo; omega))
      have hLoopEq : advLoop (f + 1) c_A qFA snap₁ qF1 snap₂ =
          flatCliStage1FinRun w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx b snap₁ qF1 snap₂ := by
        rcases hSrc with ⟨ptr, len, outBits, c_A', hpH, hSW, rfl⟩ | ⟨ptr, len, outR, outLen, g0q, remQ, hQF0, rfl, hpQ, hPreT, hFitQ, hDecQ⟩
        · have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
          unfold advLoop flatCliStage1AdvLoop; simp [hpH, hSW2]
        · dsimp only at hQF0; subst hQF0; unfold advLoop flatCliStage1AdvLoop; simp [hpQ, hPreT, hFitQ, hDecQ]
      dsimp only [RHS]; rw [hLoopEq]
      have hCtrlF : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (h4 : ci ≠ 4 := by decide) (h16 : ci ≠ 16 := by decide),
          c_fin.data.regs (flatCtrl ci hci) = c_L.data.regs (flatCtrl ci hci) := fun ci hci h4 h16 =>
        (hFrFin _ (flatFA_notMem_advHalt 4 16 (by decide) (by decide) _ (by dsimp only; omega) (by dsimp only; omega))).trans
          (hFrPrev _ (flatFA_notMem_adv4 _))
      exact C.execFinRun uR1FinPC hR1Disp2 hProgR1Fin qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF1 tR2 qP2 wP2
        cap0 snap₁ snap₂ b c₀_fin hqP1 hqP2 hIR1 hIP hFS1 hFS2 hFF1 hLoadF c_fin hGFin (hpcFin.trans hUFinPC)
        ((hFrFin _ (flatCap_notMem_advHalt 4 16 (by decide) (by decide) 0)).trans ((hFrPrev _ (flatCap_notMem_adv4 0)).trans hC0))
        ((hFrFin _ (flatCap_notMem_advHalt 4 16 (by decide) (by decide) 1)).trans ((hFrPrev _ (flatCap_notMem_adv4 1)).trans hC1))
        ⟨(hCtrlF 5).trans hB.1, (hCtrlF 6).trans hB.2.1, (hCtrlF 9).trans hB.2.2.1,
         fun a h1 h2 => (hMemOutFin a (Or.inr (by omega))).trans (by rw [hmemPrev]; exact hB.2.2.2.1 a h1 h2),
         fun i h1 h2 => (hFrFin _ (flatFR_notMem_advHalt 4 16 (by decide) (by decide) i)).trans ((hFrPrev _ (flatFR_notMem_adv4 i)).trans (hB.2.2.2.2.1 i h1 h2)),
         flatCli_t28_congr hB.2.2.2.2.2 fun _ _ => (hMemOutFin _ (Or.inr (by unfold topSlot28 slotBase; omega))).trans (by rw [hmemPrev])⟩
        ((hCtrlF 8).trans hF1) ((hCtrlF 2).trans hP0) hPhFin
        ⟨fun i => ((hFrFin _ (flatFA_notMem_advHalt 4 16 (by decide) (by decide) _ (by have := i.isLt; simp; omega) (by have := i.isLt; simp; omega))).trans
            ((hFrPrev _ (flatFA_notMem_adv4 _)).trans (hR1.1 i))).trans (congrFun hC0Regs.symm i), hMem1Fin⟩
        ⟨fun i => (hFrFin _ (flatFA_notMem_advHalt 4 16 (by decide) (by decide) _ (by have := i.isLt; simp; omega) (by have := i.isLt; simp; omega))).trans
            ((hFrPrev _ (flatFA_notMem_adv4 _)).trans (hR2.1 i)),
         fun u hu => (hMemOutFin _ (Or.inr (by omega))).trans (by rw [hmemPrev]; exact hR2.2 u hu)⟩
        (by rw [hqFin, hqPrev]; exact hQL) (by unfold flatCliRemTime at hTL; clear * - htFin hTL; omega))
    (fun {f qFA' cap0 cap1' k0 s rem₀ c_A c_L c_br ptr0 len0 outR0 outLen0 g0q remQ c₀_h}
        hQF hFitsA hE _ _ _ hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hDecQ hLenLeA hLenEqG hRemPos0 hAnsFull
        hLoadH hGBr hpcBr hFABr hSOBr hSRBr hSLBr hPh1Br hRegsC0H hMem1Br hMemBrOut hSlot0Br hqBr htBr
        hFrBrCtrl hFrBrCap hFrBrR1 hFrBrR2 hFrBrAdv hFrBrFR hMem0 hRetToLoop => by
      rcases s with ⟨qFA, qF1, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂⟩
      dsimp only at hQF; subst hQF
      rcases hE with ⟨hqP1, hqP2, hFS1, hFS2, hIR1, hIP, hFFA, hFF1, hC0, hC1, hC1Eq, hB, _, hF1, hP0, hR1, hR2, hQL, hTL⟩
      cases hC1Eq
      obtain ⟨hkSite, hSiteEq⟩ := hSiteEx
      obtain ⟨⟨c₀_h', hLoadH', hHHandle⟩, hCHandle⟩ :=
        S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRemPos0 hLenLeA
      rw [hLoadH] at hLoadH'; injection hLoadH' with hEqH; subst hEqH
      have hK0Find : (advQuerySitesAux 0 p_A).findIdx (fun s => s.1 == c_A.pc) = k0 :=
        advQuerySitesAux_findIdx_eq 0 p_A k0 hkSite c_A.pc ptr0 len0 outR0 outLen0 hSiteEq
      have hLoopEq : advLoop (f + 1) c_A (qFA' + 1) snap₁ qF1 snap₂ =
          flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.handleP
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
            (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
              pure (decodeOrDefault dfltCtx chBits,
                .pausedHandle g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 g0q c_A f qFA' ptr0 len0 outR0 outLen0 k0))
            (fun snap₂' => do
              let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
              pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
            (pure (zeroPrefixCtx, .aborted))
            (fun outR1 c_R1' qF1' snap₂' =>
              let bits := BitCodec.encode (⟨g0q, ws₁.game.decR g0q outR1⟩ : Σ q', G₀.Range q')
              let c_A' := Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore.relocQNextCfg w c_A ptr0 len0 outR0 outLen0 bits
              if Fits w bits.length ∧ Fits w (c_A.data.regs outR0 + (packBits w bits).length) then
                if c_A'.time ≤ T_A then advLoop f c_A' qFA' ⟨c_R1'.data, c_R1'.touched⟩ qF1' snap₂'
                else flatCliStage1FinRun w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx false ⟨c_R1'.data, c_R1'.touched⟩ qF1' snap₂'
              else flatCliStage1FinRun w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx false ⟨c_R1'.data, c_R1'.touched⟩ qF1' snap₂')
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) c₀_h qF1 snap₂ := by
        conv_lhs => unfold advLoop flatCliStage1AdvLoop
        simp only [hpQ, hPreT, hFitQ, hDecQ, hLoadH, hK0Find, ↓reduceIte]; rfl
      dsimp only [RHS]; rw [hLoopEq]
      let tResH := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + (T_A - c_A.time) +
        flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) + flatCliResumeOverhead n_1 nAns_1 R₁ +
        16530 + 11 * (nChMax / w) + extraSubTime + postReserve
      have hBrC : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([7, 10, 11, 12, 16] : List ℕ) := by decide),
          c_br.data.regs (flatCtrl ci hci) = c_L.data.regs (flatCtrl ci hci) := fun ci hci hNot => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
        rcases hNot with ⟨_, _, _, _, _⟩; exact hFrBrCtrl ci hci ‹_› ‹_› ‹_› ‹_› ‹_›
      have hBaseBr : C.BaseInv c_br :=
        ⟨(hBrC 5).trans hB.1, (hBrC 6).trans hB.2.1, (hBrC 9).trans hB.2.2.1,
         fun a h1 h2 => (hMemBrOut a (Or.inr (Or.inr (by have := flatSlot_end_le_four_bank EC.G_geom (s := 0) (by decide); omega)))).trans (hB.2.2.2.1 a h1 h2),
         fun i h1 h2 => (hFrBrFR i).trans (hB.2.2.2.2.1 i h1 h2),
         flatCli_t28_congr hB.2.2.2.2.2 fun _ _ =>
           hMemBrOut _ (Or.inr (Or.inr (by have := flatSlot_end_le_four_bank EC.G_geom (s := 0) (by decide); unfold topSlot28 slotBase; omega)))⟩
      have hFitFA' : Fits w qFA' := by unfold Fits at hFFA ⊢; omega
      refine C.execR1 (qG_max := qG_step g0q) (tReserve := tResH) (g1KindStep g0q) ⟨1, by decide⟩
        uR1HandlePC advQRetPC R₁.handleP hR1Disp1 S.hR1HandleSitesFit (flatCliDispR1_ge_handle R₁)
        hProgR1Handle (by dsimp [tResH]; omega) _ _
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
        (S.hInvW.1 _ _ _ _ _ _ _ _ hIR1) hqP2 (S.hInvW.2.1 _ _ _ _ _ _ hIP)
        snap₁ (BitCodec.encode g0q) c₀_h hLoadH hFS1 hHHandle (hCHandle c₀_h hLoadH) qF1 rem₁ snap₂
        (S.hR1HandleKindBound qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hRemPos0 hLenLeA)
        hIP hFS2 hFF1 cap0 c_br hGBr (hpcBr.trans hUHandlePC)
        ((hFrBrCap 0).trans hC0) ((hFrBrCap 1).trans hC1) hBaseBr
        ((hBrC 8).trans hF1) ((hBrC 2).trans hP0) hPh1Br
        ⟨fun i => ((hFrBrR1 hr₁ i).trans (hR1.1 i)).trans (congrFun hRegsC0H.symm i), hMem1Br⟩
        ⟨fun i => (hFrBrR2 hr₂ i).trans (hR2.1 i),
         fun u hu => (hMemBrOut _ (Or.inr (Or.inl ⟨by omega, by have := flatSlot_ge_three_bank w slotWords 0; omega⟩))).trans (hR2.2 u hu)⟩
        (hqBr.symm ▸ hQL)
        (by unfold flatCliRemTime at hTL; dsimp [tResH]; clear * - htBr hTL hLenLeA hLenEqG; omega) ?_ ?_
      · intro g1q chBits ctx remCtx snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
          rem₁' qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' c_pe
          _ hDecCtx htR1_u hqP1_u hqG1_u hwP1_u _ hqP2' _
          hInvPaused hFitsS2' hFitsR1 hPausedR1 hSite1 hpQ1 hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1
          hGPe hpcPe hC0Pe hC1Pe hP1Pe hSOPe hSRPe hSLPe hAPPe hUnpCh hUnpS2
          hR1Pe hR2Pe hFrPe hMemFrPe hQPe hTimePe
        have hVal : FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A
            n_A ans_A p_A kindOf0 R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot
            InvR1 InvPaused g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A f qFA'
            ptr0 len0 outR0 outLen0 (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) rem₁'
            (tR1 - c_R1.time) (qP1 - qP1_u) (qG1 - (qG1_u + 1)) (wP1 - wP1_u) tR2' qP2' wP2' :=
          ⟨by omega, by omega, hInvPaused, hAnsFull, tR1, qP1, qG1, wP1, qP1_u, qG1_u, wP1_u, rem₁,
            htR1_u, rfl, by omega, hqP1, by omega, by omega, hPausedR1⟩
        let o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r :=
          (ctx, .pausedHandle g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A f qFA' ptr0 len0 outR0 outLen0 k0)
        have hMinCost : minCostC o ≤
            remTmC (tR1 - c_R1.time) (qP1 - qP1_u) (qG1 - (qG1_u + 1)) (wP1 - wP1_u) tR2' qP2' wP2'
              (T_A - c_A.time) (Q_A - c_A.queries) + flatCliResumeOverhead n_1 nAns_1 R₁ + 200 :=
          flatCliMinCost_pausedHandle_le hVal
        exact C.execPaused o rfl hDecCtx hPausedR1 hFitsS2' hFitsR1 hSite1 hpQ1
          hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1 hGPe hpcPe hC0Pe hC1Pe hP1Pe hPh1Br
          hSOPe hSRPe hSLPe hAPPe hUnpCh hUnpS2 hR1Pe hR2Pe hFrPe hMemFrPe hBaseBr
          (by clear * - hQPe hqBr hQL hqP1_u hqP2'; omega)
          (by unfold flatCliRemTime at hMinCost; dsimp only [o, tResH] at hMinCost hTimePe ⊢; clear * - hMinCost hTimePe; omega)
          fun _ hFrCtrlP hMemNxtOut hFrNxt hBaseR1 =>
            ⟨(hFrCtrlP 5 (by decide) (by decide)).trans hBaseBr.1,
             (hFrCtrlP 6 (by decide) (by decide)).trans hBaseBr.2.1,
             (hFrCtrlP 9 (by decide) (by decide)).trans hBaseBr.2.2.1,
             (hFrCtrlP 7 (by decide) (by decide)).trans hFABr, hFitFA', hBaseR1,
             fun j => (hFrNxt (fAAdv j) (by simp [regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3, fAAdv_ne_sysReg])).trans
               ((hFrPe (fAAdv j) (flatCliR1RegFrame_fAAdv j) (flatCtrl_ne_fAAdv 2 (by decide) j).symm).trans (hFrBrAdv j)),
             fun u hu => (hMemNxtOut u (by omega)).trans ((hMemFrPe u (Or.inl hu)).trans ((hMemBrOut u (Or.inl hu)).trans (hMem0 u hu))),
             (hFrCtrlP 10 (by decide) (by decide)).trans hSOBr, (hFrCtrlP 11 (by decide) (by decide)).trans hSRBr,
             (hFrCtrlP 12 (by decide) (by decide)).trans hSLBr,
             by rw [← hSlot0Br]; refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len0) fun j hj => ?_
                have hS0G := flatSlot_ge_three_bank w slotWords 0
                have hS0E := flatSlot_end_le_four_bank EC.G_geom (s := 0) (by decide)
                have hQL : wordsFor w (c_A.data.regs len0) ≤ slotWords :=
                  hLenEqG ▸ (wordsFor_mono w (n₂ := n_A + nAns_A + 1) (by omega)).trans S.hSlotQA
                exact (hMemNxtOut _ (by omega)).trans (hMemFrPe _ (Or.inr (Or.inl ⟨by omega, by unfold flatSlot; omega⟩))),
             hFitsA, ⟨hkSite, hSiteEq⟩, hpQ, hLenEqG, hLenLeA, hPreT, hQA1, hFitQ, hIcoQ,
             ⟨Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1), rem₁',
              tR1 - c_R1.time, qP1 - qP1_u, qG1 - (qG1_u + 1), wP1 - wP1_u, tR2', qP2', wP2', hVal⟩⟩
      · intro outR1 c_R1' qF1'' snap₂' rem₁' tU1 qP1_u qG1_u _ wP1_u tR2' qP2' wP2' cap0' c_ex
          hPostH hFitsR1' hFitsS2' htU1 hqP1_u hqG1_u _ hwP1_u htR2' hqP2' hwP2' hF1Le hDec1 hIP'
          hGEx hpcEx hC0Ex hC1Ex hF1Ex hALEx hAPGeEx hAPEndEx hUnpEx hR1Ex hR2Ex
          hFrEx hMemFrEx hQEx hTimeEx
        obtain ⟨_, _, _, _, _, hRespLen, hPairEnc, hInvR1Next⟩ := hPostH
        have hRespLenMax : outR1.length ≤ nAns_A := le_trans hRespLen (S.hAnsALe g0q)
        have hShort0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q outR1) :=
          shortAnsAt_of_pair_encode_append hRespLen hPairEnc
        obtain ⟨hFitB0, hFitOut0, hTA', _⟩ := hAnsFull (ws₁.game.decR g0q outR1) hShort0
        simp only [hFitB0, hFitOut0, and_self, hTA', ↓reduceIte]
        have hMulQA := mul_sub_succ_split (flatCliAdvQCost n_A nAns_A p_A) Q_A c_A.queries hQA1
        have hAdvQCostDef : flatCliAdvQCost n_A nAns_A p_A =
            100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
        refine hRetToLoop (ws₁.game.decR g0q outR1) outR1
          (qFA', qF1'', rem₁', tR1 - tU1, qP1 - qP1_u, qG1 - qG1_u, wP1 - wP1_u,
            tR2', qP2', wP2', ⟨c_R1'.data, c_R1'.touched⟩, snap₂') cap0' cap1 c_ex
          hShort0 hPairEnc hGEx hpcEx
          ((hFrEx fcAdvSaveOut (flatCliR1RegFrame_flatCtrl 10)).trans hSOBr)
          ((hFrEx fcAdvSaveRet (flatCliR1RegFrame_flatCtrl 11)).trans hSRBr)
          ((hFrEx fcAdvSaveQLen (flatCliR1RegFrame_flatCtrl 12)).trans (hSLBr.trans hLenEqG))
          hALEx hAPGeEx (by omega)
          (by rw [← hLenEqG, ← hSlot0Br]
              refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len0) fun j hj => ?_
              have hS0G := flatSlot_ge_three_bank w slotWords 0
              have hQL : wordsFor w (c_A.data.regs len0) ≤ slotWords :=
                hLenEqG ▸ (wordsFor_mono w (n₂ := n_A + nAns_A + 1) (by omega)).trans S.hSlotQA
              exact hMemFrEx _ (Or.inr (Or.inl ⟨by omega, by unfold flatSlot; omega⟩)))
          hUnpEx
          (fun j => (hFrEx (fAAdv j) (flatCliR1RegFrame_fAAdv j)).trans (hFrBrAdv j))
          (fun u hu => (hMemFrEx u (Or.inl hu)).trans ((hMemBrOut u (Or.inl hu)).trans (hMem0 u hu)))
          (by dsimp [tResH] at hTimeEx; clear * - hTimeEx hMulQA hAdvQCostDef hLenLeA hRespLenMax; omega) ?_
        intro c_next hMemNOut0 hFrN hqN htN
        have hFrCtrlC : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([0, 1, 8, 13, 14, 15, 20] : List ℕ) := by decide),
            c_next.data.regs (flatCtrl ci hci) = c_br.data.regs (flatCtrl ci hci) := fun ci hci hNot =>
          (hFrN _ (flatFA_notMem_advRet _ (by simp [flatRShift]; omega) outLen0)).trans
            (hFrEx _ (flatCliR1RegFrame_flatCtrl ci hci hNot))
        exact ⟨by omega, by omega, hFitsR1', hFitsS2', hInvR1Next rem₁' hDec1, hIP', hFitFA',
          by unfold Fits at hFF1 ⊢; omega,
          (hFrN _ (flatCap_notMem_advRet 0 outLen0)).trans hC0Ex,
          (hFrN _ (flatCap_notMem_advRet 1 outLen0)).trans hC1Ex, rfl,
          ⟨(hFrCtrlC 5).trans hBaseBr.1, (hFrCtrlC 6).trans hBaseBr.2.1, (hFrCtrlC 9).trans hBaseBr.2.2.1,
           fun a h1 h2 => (hMemNOut0 a (by omega)).trans ((hMemFrEx a (memFr_hi h1 h2)).trans (hBaseBr.2.2.2.1 a h1 h2)),
           fun i h1 h2 => (hFrN _ (flatFR_notMem_advRet i outLen0)).trans ((hFrEx (fR i) (flatCliR1RegFrame_fR C.hd i h1 h2)).trans (hBaseBr.2.2.2.2.1 i h1 h2)),
           flatCli_t28_congr hBaseBr.2.2.2.2.2 fun _ _ => (hMemNOut0 _ (by unfold topSlot28 slotBase; omega)).trans (hMemFrEx _ (memFr_t28 EC.G_geom))⟩,
          (hFrCtrlC 7).trans hFABr,
          (hFrN _ (flatFA_notMem_advRet _ (by dsimp only; decide) outLen0)).trans hF1Ex,
          (hFrCtrlC 2).trans ((hBrC 2).trans hP0),
          ⟨fun i => (hFrN _ (flatFA_notMem_advRet _ (by have := i.isLt; simp [flatRShift]; omega) outLen0)).trans (hR1Ex.1 i),
           fun u hu => (hMemNOut0 _ (by omega)).trans (hR1Ex.2 u hu)⟩,
          ⟨fun i => (hFrN _ (flatFA_notMem_advRet _ (by have := i.isLt; simp [flatRShift]; omega) outLen0)).trans (hR2Ex.1 i),
           fun u hu => (hMemNOut0 _ (by omega)).trans (hR2Ex.2 u hu)⟩,
          by clear * - hqN hQEx hqBr hQL hqP1_u hqP2'; omega,
          by unfold flatCliRemTime; dsimp only [tResH, FlatSessionPrologueCore.relocQNextCfg] at hTA' hTimeEx htN ⊢
             clear * - hTA' hTimeEx htN hMulQA hAdvQCostDef hLenLeA hRespLenMax; omega⟩)
    (fun {s qFA' _ _ rem₀ _ _ g0q} hQF hE hRemPos hLenLe => by
      rcases s with ⟨qFA, _, rem₁, tR1, qP1, qG1, wP1, _, _, _, snap₁, _⟩
      dsimp only at hQF; subst hQF
      obtain ⟨⟨c₀_h, hLoadH, _⟩, _⟩ := S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hE.2.2.2.2.1 hRemPos hLenLe
      exact ⟨c₀_h, hLoadH⟩)
    fuelA (qFuelA', qFuel₁', rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂)
    rem₀ cap0 cap1 c_A c_L hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0
    ⟨hqP1Le, hqP2Le, hFitsS1, hFitsS2, hInvR1, hInvPre, hFitFA, hFitF1, hC0L, hC1L, rfl,
     hBaseL, hFAL, hF1L, hP0L, hR1L, hR2L, hQL, hTimeL⟩

end Cli1CCtxMethods

end CliStage1Priv

/-! ## §4. Full Stage-1 Execution (`flatCliProl_exec`) & Exported `TopPrologue`s -/

private theorem flatCliProlCode_progs {r_A : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hProg : ProgAt p basePC (flatCliProlCode w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase
      saveTopSlot28 isCoin p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC)) :
    let preLen := if saveTopSlot28 then 17 else 0
    let setupPC := basePC + preLen
    let loadR2InitPC := setupPC + 8
    let uR2InitPC := loadR2InitPC + 2
    let loadR1InitPC := uR2InitPC + relocCallUnit2ALen R₂.initP
    let uR1InitPC := loadR1InitPC + 2
    let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
    let advBasePC := loadAdvPC + 2
    let advQBridgePC := advBasePC + advUnitLenF p_A
    let uR1HandlePC := advQBridgePC + 56
    let advQRetPC := uR1HandlePC + relocCallUnit2ALen R₁.handleP
    let advHaltPC := advQRetPC + 52
    let uR1FinPC := advHaltPC + 12
    let r1HaltPC := uR1FinPC + relocCallUnit2ALen R₁.finishP
    let uR2CDPC := r1HaltPC + 12
    let extractCtxPC := uR2CDPC + relocCallUnit2ALen R₂.chDoneP
    let jmpNextPC := extractCtxPC + 26
    let abortStage1PC := jmpNextPC + 1
    let r1QRouterPC := abortStage1PC + 8
    let uR2PrePC := r1QRouterPC + 87
    let preAbortChkPC := uR2PrePC + relocCallUnit2ALen R₂.handlePreP
    let preExitPC := preAbortChkPC + 1
    let r1GameRetPC := preExitPC + 64
    let r1PrimCallPC := r1GameRetPC + 59
    let r2PrimCallPC := r1PrimCallPC + 2
    let primCallPC := r2PrimCallPC + 1
    let hybRetPC := primCallPC + 69
    let r2DispIdxPC := hybRetPC + 1
    let r1DispIdxPC := r2DispIdxPC + 7
    let r2DispPCs := [relocCallDispPC2 uR2InitPC R₂.initP, relocCallDispPC2 uR2PrePC R₂.handlePreP,
      relocCallDispPC2 uR2CDPC R₂.chDoneP]
    let r1DispPCs := [relocCallDispPC2 uR1InitPC R₁.initP, relocCallDispPC2 uR1HandlePC R₁.handleP,
      relocCallDispPC2 uR1FinPC R₁.finishP]
    ProgAt p basePC (flatProlPreCode w slotWords inBitLen basePC saveTopSlot28) ∧
    ProgAt p setupPC ([.const fcBank1 (bankSz w), .const fcBank2 (2 * bankSz w),
      .const fcFuel1A qFuelA, .const fcFuel1P qFuel₁, .const fcFuel2P qFuel₂,
      .const fcPaused 0, .const fcR1SavePh 0, .const fcR2SavePh 0]) ∧
    ProgAt p loadR2InitPC (flatLoadEmptyCode (2 * bankSz w)) ∧
    ProgAt p uR2InitPC (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2InitPC r2PrimCallPC loadR1InitPC faultPC R₂.initP) ∧
    ProgAt p loadR1InitPC (flatLoadEmptyCode (bankSz w)) ∧
    ProgAt p uR1InitPC (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uR1InitPC r1QRouterPC loadAdvPC faultPC R₁.initP) ∧
    ProgAt p loadAdvPC (flatLoadEmptyCode 0) ∧
    ProgAt p advBasePC (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB advBasePC advQBridgePC advHaltPC faultPC p_A) ∧
    ProgAt p advQBridgePC (flatAdvQBridgeCode w slotWords (bankSz w) 1
      advQBridgePC (advHaltPC + 6) fcFuel1A fcR1SavePh) ∧
    ProgAt p uR1HandlePC (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uR1HandlePC r1QRouterPC advQRetPC faultPC R₁.handleP) ∧
    ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A)) ∧
    ProgAt p advHaltPC (flatAdvHaltCode (bankSz w) 2 advHaltPC fcBit1 fcR1SavePh) ∧
    ProgAt p uR1FinPC (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uR1FinPC r1QRouterPC r1HaltPC faultPC R₁.finishP) ∧
    ProgAt p r1HaltPC (flatAdvHaltCode (2 * bankSz w) 2 r1HaltPC fcBit2 fcR2SavePh) ∧
    ProgAt p uR2CDPC (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2CDPC r2PrimCallPC extractCtxPC faultPC R₂.chDoneP) ∧
    ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC) ∧
    p[extractCtxPC + 26]? = some (.jump nextPC) ∧
    ProgAt p abortStage1PC (zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768) abortStage1PC) ∧
    p[abortStage1PC + 6]? = some (.const fcPaused 2) ∧
    p[abortStage1PC + 7]? = some (.jump nextPC) ∧
    ProgAt p r1QRouterPC (flatR1GameQCode w slotWords 1 r1QRouterPC r1PrimCallPC (r1HaltPC + 6) fcFuel1P) ∧
    ProgAt p uR2PrePC (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2PrePC r2PrimCallPC preAbortChkPC faultPC R₂.handlePreP) ∧
    p[preAbortChkPC]? = some (.branch (.eq regALen regZero) abortStage1PC) ∧
    ProgAt p preExitPC (flatPreExitCode w slotWords preExitPC extractCtxPC r1GameRetPC) ∧
    ProgAt p r1GameRetPC (flatR1GameRetCode w slotWords r1GameRetPC
      (r1DispPCs[0]'(by simp [r1DispPCs])) (r1DispPCs[1]'(by simp [r1DispPCs]))
      (r1DispPCs[2]'(by simp [r1DispPCs])) faultPC) ∧
    ProgAt p r1PrimCallPC [.const fcHybOwner 0, .jump primCallPC] ∧
    ProgAt p r2PrimCallPC
      ([.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] ++
        flatHybCallCode isCoin w afterDPC (primCallPC + 1) hybRetPC ++
        [.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
        idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC ++
        idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC) := by
  unfold flatCliProlCode at hProg
  intro preLen setupPC loadR2InitPC uR2InitPC loadR1InitPC uR1InitPC loadAdvPC advBasePC
    advQBridgePC uR1HandlePC advQRetPC advHaltPC uR1FinPC r1HaltPC uR2CDPC extractCtxPC
    jmpNextPC abortStage1PC r1QRouterPC uR2PrePC preAbortChkPC preExitPC r1GameRetPC
    r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC r2DispPCs r1DispPCs
  obtain ⟨hPPreC, h1⟩ := progAt_fl_cons setupPC hProg (by rw [flatProlPreCode_length])
  obtain ⟨hPSetup, h2⟩ := progAt_fl_cons loadR2InitPC h1 rfl
  obtain ⟨hPLR2, h3⟩ := progAt_fl_cons uR2InitPC h2 (by rw [flatLoadEmptyCode_length])
  obtain ⟨hPR2Init, h4⟩ := progAt_fl_cons loadR1InitPC h3 (by rw [relocCallUnit2A_length])
  obtain ⟨hPLR1, h5⟩ := progAt_fl_cons uR1InitPC h4 (by rw [flatLoadEmptyCode_length])
  obtain ⟨hPR1Init, h6⟩ := progAt_fl_cons loadAdvPC h5 (by rw [relocCallUnit2A_length])
  obtain ⟨hPLA, h7⟩ := progAt_fl_cons advBasePC h6 (by rw [flatLoadEmptyCode_length])
  obtain ⟨hPAdv, h8⟩ := progAt_fl_cons advQBridgePC h7 (by rw [compileAdvUnit_length_eq_advUnitLenF])
  obtain ⟨hPQB, h9⟩ := progAt_fl_cons uR1HandlePC h8 (by rw [flatAdvQBridgeCode_length])
  obtain ⟨hPR1Handle, h10⟩ := progAt_fl_cons advQRetPC h9 (by rw [relocCallUnit2A_length])
  obtain ⟨hPQR, h11⟩ := progAt_fl_cons advHaltPC h10 (by rw [flatAdvQRetCode_length])
  obtain ⟨hPAdvHalt, h12⟩ := progAt_fl_cons uR1FinPC h11 (by rw [flatAdvHaltCode_length])
  obtain ⟨hPR1Fin, h13⟩ := progAt_fl_cons r1HaltPC h12 (by rw [relocCallUnit2A_length])
  obtain ⟨hPR1Halt, h14⟩ := progAt_fl_cons uR2CDPC h13 (by rw [flatAdvHaltCode_length])
  obtain ⟨hPCD, h15⟩ := progAt_fl_cons extractCtxPC h14 (by rw [relocCallUnit2A_length])
  obtain ⟨hPExt, h16⟩ := progAt_fl_cons jmpNextPC h15 (by rw [flatExtractCtx768Code_length])
  obtain ⟨hPJmpNext, h17⟩ := progAt_fl_cons abortStage1PC h16 rfl
  obtain ⟨hPAbZero, h18⟩ := progAt_fl_cons (abortStage1PC + 6) h17 (by rw [zeroWordsCode_length])
  obtain ⟨hPAbTail, h19⟩ := progAt_fl_cons r1QRouterPC h18 (by dsimp only [r1QRouterPC]; exact Nat.add_assoc _ _ _)
  obtain ⟨hPRouter, h20⟩ := progAt_fl_cons uR2PrePC h19 (by rw [flatR1GameQCode_length])
  obtain ⟨hPR2Pre, h21⟩ := progAt_fl_cons preAbortChkPC h20 (by rw [relocCallUnit2A_length])
  obtain ⟨hPAbChk, h22⟩ := progAt_fl_cons preExitPC h21 rfl
  obtain ⟨hPPreEx, h23⟩ := progAt_fl_cons r1GameRetPC h22 (by rw [flatPreExitCode_length])
  obtain ⟨hPGameRet, h24⟩ := progAt_fl_cons r1PrimCallPC h23 (by rw [flatR1GameRetCode_length])
  obtain ⟨hPPrimHdr, h25⟩ := progAt_fl_cons (primCallPC + 1) h24 (by dsimp only [primCallPC, r2PrimCallPC]; simp only [List.length_cons, List.length_nil, Nat.add_assoc])
  obtain ⟨hPHyb, h26⟩ := progAt_fl_cons hybRetPC h25 (by rw [flatHybCallCode_length])
  obtain ⟨hPHybBr, h27⟩ := progAt_fl_cons r2DispIdxPC h26 rfl
  obtain ⟨hPR2Idx, h28⟩ := progAt_fl_cons r1DispIdxPC h27 (by rw [idxTableCode_length]; simp only [r1DispIdxPC, List.length_cons, List.length_nil])
  obtain ⟨hPR1Idx, _⟩ := progAt_fl_cons (r1DispIdxPC + 7) h28 (by rw [idxTableCode_length]; simp only [List.length_cons, List.length_nil])
  have hPPrimHdr2 : ProgAt p r2PrimCallPC [.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] := fun i hi => by
    rcases i with _ | _ | _
    · simpa [r2PrimCallPC] using hPPrimHdr 2 (by simp)
    · simpa [r2PrimCallPC, Nat.add_assoc] using hPPrimHdr 3 (by simp)
    · simp at hi
  have hTail : ProgAt p r2PrimCallPC
      ([.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] ++
        flatHybCallCode isCoin w afterDPC (primCallPC + 1) hybRetPC ++
        [.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
        idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC ++
        idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC) := by
    have ha1 := progAt_append_c1c hPPrimHdr2 hPHyb rfl
    have ha2 := progAt_append_c1c ha1 hPHybBr (by rw [List.length_append, flatHybCallCode_length]; rfl)
    have ha3 := progAt_append_c1c ha2 hPR2Idx (by rw [List.length_append, List.length_append, flatHybCallCode_length]; rfl)
    exact progAt_append_c1c ha3 hPR1Idx (by rw [List.length_append, List.length_append, List.length_append, flatHybCallCode_length, idxTableCode_length]; rfl)
  exact ⟨hPPreC, hPSetup, hPLR2, hPR2Init, hPLR1, hPR1Init, hPLA, hPAdv, hPQB, hPR1Handle,
    hPQR, hPAdvHalt, hPR1Fin, hPR1Halt, hPCD, hPExt, hPJmpNext 0 (by simp), hPAbZero,
    hPAbTail 0 (by simp), by simpa [Nat.add_assoc] using hPAbTail 1 (by simp),
    hPRouter, hPR2Pre, hPAbChk 0 (by simp), hPPreEx, hPGameRet,
    fun i hi => by rcases i with _ | _ | _ <;> [simpa using hPPrimHdr 0 (by simp); simpa using hPPrimHdr 1 (by simp); simp at hi],
    hTail⟩

section CliProlPub

variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt]
  {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot
    W_P1_tot n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax
    n_sess nAns_sess depth : ℕ}
  {ans_A : G₀.Domain → ℕ} {ansG1 : G₁.Domain → ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {p_A : RAMProgram r_A} {dOut : Bool} {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
  {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
  {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
  {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
  {g1KindFin : Fin K₁ → Prop}
  {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
  {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}

local notation "initP0P" =>
  flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
    kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
    counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
    InvR1 InvPaused InvDone
local notation "minCostP" cb:max o:max =>
  flatCliMinCost (Pt := Pt) (ℓ := ℓ) w cb T_A Q_A Sp_A n_A nAns_A ans_A p_A
    kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1
    counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot
    n_sess nAns_sess InvR1 InvPaused InvDone o
local notation "SpecP" Gg:max =>
  FlatCliSpec Gg p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
    qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
    InvR1 InvPre InvPaused InvDone InvPost InvFin

public section

set_option maxHeartbeats 1200000 in
/-- Full Stage-1 execution (`flatCliProl_exec`), proving `TopPrologue.exec` for both `isCoin = false`
and `isCoin = true` at any `depth ≤ 8`. -/
theorem flatCliProl_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {In_top : Type} [BitCodec In_top] {inBitLen callerBase extraSubTime extraSubQ : ℕ}
    {saveTopSlot28 : Bool}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) = Subtype.val <$> HE.simMPrim pq)
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (S : SpecP G_geom)
    {β : Type} {maxTime abortPC dPC faultPC basePC nextPC : ℕ}
    {preRets postRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (preRets ++ flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂ basePC ++ postRets) faultPC p)
    (hPreLen : preRets.length = callerBase)
    (hCallerFit : Fits w (preRets.length + 1 + postRets.length))
    (hProg : ProgAt p basePC
      (flatCliProlCode w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 HE.isCoin
        p_A R₁ hr₁ R₂ hr₂ basePC nextPC (dPC + queryDispatchLen mode) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (postReserve : ℕ)
    (K_next : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : In_top) (hInEq : (BitCodec.encode x).length = inBitLen)
    (cap0 cap1 : ℕ) (c_prol : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGProl : GlobalStateInv w c_prol) (hpcProl : c_prol.pc = basePC)
    (hC0Prol : c_prol.data.regs (capReg 0) = cap0) (hC1Prol : c_prol.data.regs (capReg 1) = cap1)
    (hFR0 : ∀ i : Fin rChain, c_prol.data.regs (fR i) = 0)
    (hFA0 : ∀ k : Fin (flatRShift + r_A), c_prol.data.regs (fA k) = 0)
    (hM0 : c_prol.data.mem 0 = inBitLen)
    (hMIn : ∀ j (hj : j < (packBits w (BitCodec.encode x)).length),
      c_prol.data.mem (1 + j) = (packBits w (BitCodec.encode x))[j])
    (hMZero : ∀ a, 1 + wordsFor w inBitLen ≤ a → c_prol.data.mem a = 0)
    (hQ0 : c_prol.queries = 0)
    (hTimeProl : c_prol.time +
      (flatCliTotalTime w callerBase inBitLen T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
        T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess
        saveTopSlot28 p_A R₁ R₂ + extraSubTime) + postReserve ≤ maxTime)
    (hCont : ∀ (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (cap0' cap1' : ℕ)
      (c_next : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      GlobalStateInv w c_next → InitBelow w (initP0P o) depth c_next → c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0' → c_next.data.regs (capReg 1) = cap1' → cap1' = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_next.time + (minCostP callerBase o + extraSubTime) + postReserve ≤ maxTime →
      c_next.queries + (Q_P1_tot + Q_P2_tot + extraSubQ) ≤ 2 * (Q_P1_tot + Q_P2_tot) + extraSubQ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_next))
        (K_next o)) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_prol))
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (flatCliStage1Comp liftMP w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx) >>= K_next) := by
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFitCB : Fits w callerBase := by unfold Fits at hCallerFit ⊢; omega
  rw [flatCliStage1Comp, flatLiftStage1ToOut_eq_foldSub HE liftMP hLiftRes (ansSess := ansSess)]
  obtain ⟨hPPreC, hPSetup0, hPLR2, hPR2Init, hPLR1, hPR1Init, hPLA, hPAdv, hPQB, hPR1Handle,
    hPQR, hPAdvHalt, hPR1Fin, hPR1Halt, hPCD, hPExt, hpJmpNext, hPAbZero, hpAbSet, hpAbJmp,
    hPRouter, hPR2Pre, hpAbChk, hPPreEx, hPGameRet, hPR1Prim, hPPrim⟩ :=
    flatCliProlCode_progs w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28
      HE.isCoin p_A R₁ hr₁ R₂ hr₂ basePC nextPC (dPC + queryDispatchLen mode) faultPC hProg
  clear hProg
  let preLen := if saveTopSlot28 then 17 else 0
  let setupPC := basePC + preLen
  let loadR2InitPC := setupPC + 8
  let uR2InitPC := loadR2InitPC + 2
  let loadR1InitPC := uR2InitPC + relocCallUnit2ALen R₂.initP
  let uR1InitPC := loadR1InitPC + 2
  let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
  let advBasePC := loadAdvPC + 2
  let advQBridgePC := advBasePC + advUnitLenF p_A
  let uR1HandlePC := advQBridgePC + 56
  let advQRetPC := uR1HandlePC + relocCallUnit2ALen R₁.handleP
  let advHaltPC := advQRetPC + 52
  let uR1FinPC := advHaltPC + 12
  let r1HaltPC := uR1FinPC + relocCallUnit2ALen R₁.finishP
  let uR2CDPC := r1HaltPC + 12
  let extractCtxPC := uR2CDPC + relocCallUnit2ALen R₂.chDoneP
  let jmpNextPC := extractCtxPC + 26
  let abortStage1PC := jmpNextPC + 1
  let r1QRouterPC := abortStage1PC + 8
  let uR2PrePC := r1QRouterPC + 87
  let preAbortChkPC := uR2PrePC + relocCallUnit2ALen R₂.handlePreP
  let preExitPC := preAbortChkPC + 1
  let r1GameRetPC := preExitPC + 64
  let r1PrimCallPC := r1GameRetPC + 59
  let r2PrimCallPC := r1PrimCallPC + 2
  let primCallPC := r2PrimCallPC + 1
  let hybRetPC := primCallPC + 69
  let r2DispIdxPC := hybRetPC + 1
  let r1DispIdxPC := r2DispIdxPC + 7
  let r2DispPCs := [relocCallDispPC2 uR2InitPC R₂.initP, relocCallDispPC2 uR2PrePC R₂.handlePreP, relocCallDispPC2 uR2CDPC R₂.chDoneP]
  let r1DispPCs := [relocCallDispPC2 uR1InitPC R₁.initP, relocCallDispPC2 uR1HandlePC R₁.handleP, relocCallDispPC2 uR1FinPC R₁.finishP]
  let setupPairs : List (Fin (linkRegs rChain (flatRShift + r_A)) × ℕ) :=
    [(fcBank1, bankSz w), (fcBank2, 2 * bankSz w), (fcFuel1A, qFuelA), (fcFuel1P, qFuel₁),
     (fcFuel2P, qFuel₂), (fcPaused, 0), (fcR1SavePh, 0), (fcR2SavePh, 0)]
  have hRetEq : flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂ basePC = [primCallPC + 1 + 34] := by
    simp [flatCliProlRetTargets, primCallPC, r2PrimCallPC, r1PrimCallPC, r1GameRetPC, preExitPC,
      preAbortChkPC, uR2PrePC, r1QRouterPC, abortStage1PC, jmpNextPC, extractCtxPC, uR2CDPC, r1HaltPC,
      uR1FinPC, advHaltPC, advQRetPC, uR1HandlePC, advQBridgePC, advBasePC, loadAdvPC, uR1InitPC,
      loadR1InitPC, uR2InitPC, loadR2InitPC, setupPC, preLen]; omega
  rw [hRetEq] at H
  let EC : FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
      Q_P1_tot 8 (by decide) ansG1 ansOut mode clsP p abortPC dPC faultPC preRets postRets HE
      R₁ hr₁ R₂ hr₂ r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC
      r2DispIdxPC r1DispIdxPC (r1HaltPC + 6) r2DispPCs r1DispPCs :=
    { G_geom := G_geom, hMode := hMode, hLawMPrim := S.hLawMPrim, hLawG1 := S.hLawG1,
      hShortNEMPrim := S.hShortNEMPrim, hShortNEG1 := S.hShortNEG1,
      hMPrimFit := fun pq h => S.hMPrimFit pq (Or.inr h), hAnsG1Le := S.hAnsG1Le,
      hSlotG1 := S.hSlotG1, hBankG1 := S.hBankG1, hFitG1 := S.hFitG1, hFuelNe := by decide,
      hPreLen := hPreLen, hCallerFit := hFitCB, H := H, hPrimEq := rfl, hHybEq := rfl,
      hR2DispEq := rfl, hR1DispEq := rfl, hR2DispLen := by simp [r2DispPCs],
      hR1DispLen := by simp [r1DispPCs], hProgRouter := hPRouter, hProgGameRet := hPGameRet,
      hProgR1Prim := hPR1Prim, hProgPrim := hPPrim }
  let C : Cli1CCtx (uR2PrePC := uR2PrePC) (preAbortChkPC := preAbortChkPC) (preExitPC := preExitPC)
      (uR2CDPC := uR2CDPC) (extractCtxPC := extractCtxPC) (abortStage1PC := abortStage1PC)
      inBitLen depth nextPC saveTopSlot28 EC S Rel_final postReserve extraSubTime extraSubQ x K_next cap1 :=
    { hd := hd, hR2PreEq := rfl, hPreExEq := rfl, hUCDPC := rfl, hR2Disp1 := rfl, hR2Disp2 := rfl,
      hProgR2Pre := hPR2Pre, hpAbChk := hpAbChk, hProgPreEx := hPPreEx, hProgR1Halt := hPR1Halt,
      hProgCD := hPCD, hProgExt := hPExt, hpJmpNext := hpJmpNext, hProgAbZero := hPAbZero,
      hpAbSet := hpAbSet, hpAbJmp := hpAbJmp, hInSlot := hInSlot, hCont := hCont }
  obtain ⟨c_p1, ePre, hGP1, hpcP1, hC0P1, hC1P1, hFRP1, hFAP1, hMemP1, hT28P1, hQP1, htP1⟩ :=
    flatProlPreCode_exec (spec_out := spec_out) (maxTime := maxTime) G_geom hInSlot hInBank0 hPPreC
      x hInEq hInZeroFalse c_prol hGProl hpcProl hC0Prol hC1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0
      (by unfold flatCliTotalTime flatCliStage1Fixed at hTimeProl; omega)
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFitB1 : Fits w (bankSz w) := by unfold Fits; omega
  have hFitB2 : Fits w (2 * bankSz w) := by unfold Fits; omega
  let s8 : FlatCliCfg r_A :=
    ⟨loadR2InitPC, ⟨setupPairs.foldl (fun f kv => Function.update f kv.1 kv.2) c_p1.data.regs, c_p1.data.mem⟩,
      c_p1.time + 8, c_p1.queries, c_p1.touched⟩
  have eSetup : ramExec (spec := spec_out) w p maxTime c_p1 = ramExec w p maxTime s8 := by
    simpa [s8, setupPairs, loadR2InitPC] using exec_constPairs (spec := spec_out) (maxTime := maxTime)
      setupPairs c_p1 hPSetup0 hpcP1
      (fun kv hkv => by
        simp only [setupPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hFitB1 | exact hFitB2 | exact S.hFitFuelA | exact S.hFitFuel1 | exact S.hFitFuel2 | exact hFit0)
      (by simp only [setupPairs, List.length_cons, List.length_nil]; unfold flatCliTotalTime flatCliStage1Fixed at hTimeProl; omega)
  have hS8Fr : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ∉ ([fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh] : List _) →
      s8.data.regs rg = c_p1.data.regs rg := fun rg hrg =>
    foldl_update_eq_of_not_mem c_p1.data.regs setupPairs rg fun kv hkv => by
      simp only [setupPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hS8Vals : s8.data.regs fcBank1 = bankSz w ∧ s8.data.regs fcBank2 = 2 * bankSz w ∧
      s8.data.regs fcFuel1A = qFuelA ∧ s8.data.regs fcFuel1P = qFuel₁ ∧ s8.data.regs fcFuel2P = qFuel₂ ∧
      s8.data.regs fcPaused = 0 ∧ s8.data.regs fcR1SavePh = 0 ∧ s8.data.regs fcR2SavePh = 0 := by
    simp [s8, setupPairs, fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl_ne_flatCtrl]
  obtain ⟨hS8_b1, hS8_b2, hS8_fa, hS8_f1, hS8_f2, hS8_p0, hS8_ph1, hS8_ph2⟩ := hS8Vals
  have hGS8 : GlobalStateInv w s8 :=
    fsp_mkGInv_frame hGP1 hS8Fr
      (by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, regZero, flatCtrl_ne_sys, Ne.symm])
      (by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, regOne, flatCtrl_ne_sys, Ne.symm])
      (by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, regW, flatCtrl_ne_sys, Ne.symm])
      (fun cls => by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl, capReg_ne_fA])
      hGP1.hMemFits hGP1.hTouched
  obtain ⟨c_lr2, eLR2, hGLR2, hpcLR2, hmemLR2, hqLR2, htLR2, hFrLR2⟩ :=
    flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLR2 hFitB2 (by omega) s8 hGS8 rfl
      (by dsimp [s8]; unfold flatCliTotalTime flatCliStage1Fixed at hTimeProl; omega)
  obtain ⟨⟨c₀_r2i, hLoadR2i, hHR2i⟩, hCR2i⟩ := S.hR2Init
  obtain ⟨_, _, _, hRegsR2i, hMemR2i⟩ := ramLoad_empty_ok hLoadR2i
  obtain ⟨⟨c₀_r1i, hLoadR1i, hHR1i⟩, hCR1i⟩ := S.hR1Init
  obtain ⟨_, _, _, hRegsR1i, hMemR1i⟩ := ramLoad_empty_ok hLoadR1i
  obtain ⟨c_A0, hLoadA0, hHaltsA0⟩ := S.hAdvHalts
  have hFitsA0 : RAMDataFits w c_A0.data := ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoadA0
  obtain ⟨hA0pc, hA0t, hA0q, hA0regs, hA0mem⟩ := ramLoad_empty_ok hLoadA0
  rw [ePre, eSetup, eLR2]
  let bodyAfterR2i : RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
    fun snap₂_0 =>
      match ramLoad w (RAMSnapshot.empty R₁.r) [] with
      | none => pure (zeroPrefixCtx, .aborted)
      | some c_R1_0 =>
          flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.initP R₁.tInit R₂
            (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
            (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
              pure (decodeOrDefault dfltCtx chBits, .pausedInit g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1))
            (fun snap₂' => do
              let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
              pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
            (pure (zeroPrefixCtx, .aborted))
            (fun _ c_R1' qFuel₁' snap₂' =>
              match ramLoad w (RAMSnapshot.empty r_A) [] with
              | none => flatCliStage1FinRun w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx false ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂'
              | some c_A0 => flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
                  ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx T_A c_A0 qFuelA ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂')
            R₁.tInit c_R1_0 qFuel₁ snap₂_0
  let kontAfterR2i : RAMSnapshot R₂.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
    fun snap₂_0 =>
      foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)) (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (bodyAfterR2i snap₂_0)) ()
  have hStage1Eq : flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx =
      (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.initP R₂.tInit R₂.tInit c₀_r2i >>=
        fun res => match res with | some (_, c₂') => bodyAfterR2i ⟨c₂'.data, c₂'.touched⟩ | none => bodyAfterR2i (RAMSnapshot.empty R₂.r)) := by
    conv_lhs => unfold flatCliStage1Raw
    rw [flatEvalRAMPhase_eq_runWithin hLoadR2i, bind_assoc]
    exact bind_congr fun res => by cases res <;> (simp only [pure_bind, bodyAfterR2i]; rfl)
  rw [hStage1Eq, simulateQ_bind, foldSub_bind]
  have hBindR2i : (fun (res : Option (List Bool × RAMCfg R₂.r)) (st' : Unit) =>
      foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)) (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (match res with | some (_, c₂') => bodyAfterR2i ⟨c₂'.data, c₂'.touched⟩ | none => bodyAfterR2i (RAMSnapshot.empty R₂.r))) st') =
      (fun (res : Option (List Bool × RAMCfg R₂.r)) (_ : Unit) => match res with
        | some (_, c₂') => kontAfterR2i ⟨c₂'.data, c₂'.touched⟩ | none => kontAfterR2i (RAMSnapshot.empty R₂.r)) := by
    funext res st'; cases st'; cases res <;> rfl
  rw [hBindR2i]
  have hS8Ctrl : ∀ (ci : ℕ) (hci : ci < 32), c_lr2.data.regs (flatCtrl ci hci) = s8.data.regs (flatCtrl ci hci) :=
    fun ci hci => hFrLR2 _ (flatCtrl_ne_sys ci hci 16 (by decide))
  let tResR2Init :=
    (2 * T_R1_tot + flatCliPrimStepCost1 callerBase R₁ * Q_P1_tot +
      flatCliR1G1StepCost w n_1 nAns_1 R₁ * Q_G1_tot + 12 * W_P1_tot) +
    flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + T_A + flatCliAdvQCost n_A nAns_A p_A * Q_A +
    flatCliResumeOverhead n_1 nAns_1 R₁ + 16800 + 42 * n_A + 11 * (nChMax / w) + extraSubTime + postReserve
  refine C.toR2Env.exec 0 (by simp [r2DispPCs]) (by decide) uR2InitPC loadR1InitPC R₂.initP rfl
    S.hR2InitSitesFit (flatModelDispR_ge_init R₂) hPR2Init (tReserve := tResR2Init) Rel_final
    (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
    (fun _ c₂' => kontAfterR2i ⟨c₂'.data, c₂'.touched⟩) (kontAfterR2i (RAMSnapshot.empty R₂.r))
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) le_rfl
    (RAMSnapshot.empty R₂.r) [] c₀_r2i hLoadR2i (ramDataFits_empty w R₂.r) hHR2i (hCR2i c₀_r2i hLoadR2i)
    cap0 cap1 c_lr2 hGLR2 hpcLR2
    ((hFrLR2 _ (flatCap_ne_sys 0 16 (by decide))).trans ((hS8Fr _ (by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl, capReg_ne_fA])).trans hC0P1))
    ((hFrLR2 _ (flatCap_ne_sys 1 16 (by decide))).trans ((hS8Fr _ (by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl, capReg_ne_fA])).trans hC1P1))
    ((hS8Ctrl 6 (by decide)).trans hS8_b2) ((hS8Ctrl 20 (by decide)).trans hS8_ph2)
    (fun i => (hFrLR2 _ (embFlatR2_ne_sys hr₂ i 16 (by decide))).trans
      ((hS8Fr _ (by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, embFlatR2_ne_flatCtrl])).trans ((hFAP1 _).trans (hRegsR2i i).symm)))
    (fun u hu => by rw [hmemLR2, hMemR2i u]; by_cases h0 : u = 0; subst h0; simp; rw [Function.update_of_ne (by omega)]; exact hMemP1 _ (by omega))
    (by dsimp only [s8] at htLR2; unfold flatCliTotalTime flatCliStage1Fixed flatCliRemTime at hTimeProl
        dsimp only [tResR2Init]
        cases saveTopSlot28 <;> simp only [↓reduceIte, Bool.false_eq_true] at htP1 hTimeProl <;> clear * - htLR2 htP1 hTimeProl <;> omega) ?_
  intro _ c₂_init tU2i qP2i wP2i cap0_1 c_ex2i hPostR2i hFitsC2i _ hqP2i _ hGEx2i hpcEx2i
    hC0Ex2i hC1Ex2i _ _ _ _ hR2Ex2i hMem2Ex2i hFrEx2i hMemOutEx2i hQEx2i hTimeEx2i
  obtain ⟨_, _, _, _, hInvPre0⟩ := hPostR2i
  obtain ⟨c_lr1, eLR1, hGLR1, hpcLR1, hmemLR1, hqLR1, htLR1, hFrLR1⟩ :=
    flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLR1 hFitB1 (by omega) c_ex2i hGEx2i hpcEx2i
      (by dsimp [tResR2Init] at hTimeEx2i; clear * - hTimeEx2i; omega)
  have hFrCtrlI2 : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([0, 1] : List ℕ) := by decide),
      c_lr1.data.regs (flatCtrl ci hci) = s8.data.regs (flatCtrl ci hci) := fun ci hci hNot => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    exact (hFrLR1 _ (flatCtrl_ne_sys ci hci 16 (by decide))).trans
      ((hFrEx2i _ (isHubSavedReg_flatCtrl 0 ci hci) (flatCtrl_ne_flatCtrl hci (by decide) hNot.1)
        (fun _ => flatCtrl_ne_flatCtrl hci (by decide) hNot.2) (flatCtrl_ne_sys ci hci 10 (by decide))
        (flatCtrl_ne_hubCaller ci hci) (flatCtrl_ne_sys ci hci 13 (by decide))
        (fun i => (embFlatR2_ne_flatCtrl hr₂ i ci hci).symm)).trans (hS8Ctrl ci hci))
  have hAdvLR1 : ∀ j : Fin r_A, c_lr1.data.regs (fAAdv j) = 0 := fun j =>
    (hFrLR1 _ (fAAdv_ne_sysReg j 16 (by decide))).trans
      ((hFrEx2i _ (isHubSavedReg_fA hrChain 0 _) (flatCtrl_ne_fAAdv 0 (by decide) j).symm
        (fun _ => (flatCtrl_ne_fAAdv 1 (by decide) j).symm) (fAAdv_ne_sysReg j 10 (by decide))
        (fAAdv_ne_hubCaller j) (fAAdv_ne_sysReg j 13 (by decide)) (fun i => (embFlatR2_ne_fAAdv hr₂ i j).symm)).trans
        ((hFrLR2 _ (fAAdv_ne_sysReg j 16 (by decide))).trans ((hS8Fr _ (by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl_ne_fAAdv, Ne.symm])).trans (hFAP1 _))))
  have hMemLR1Out2 : ∀ a, (a < 2 * bankSz w ∧ a ≠ bankSz w) ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨
      hubBuf2Addr w + bankSz w ≤ a → c_lr1.data.mem a = c_p1.data.mem a := fun a ha => by
    rw [hmemLR1, Function.update_of_ne (by rcases ha with ⟨_, h⟩ | ⟨h, _⟩ | h; exact h; omega; unfold hubBuf2Addr at h; omega),
      hMemOutEx2i a (by rcases ha with ⟨h, _⟩ | h | h; left; exact h; right; left; exact h; right; right; exact h),
      hmemLR2, Function.update_of_ne (by rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | h; omega; omega; unfold hubBuf2Addr at h; omega)]
  have hBaseLR1 : C.BaseInv c_lr1 :=
    ⟨(hFrCtrlI2 5).trans hS8_b1, (hFrCtrlI2 6).trans hS8_b2, (hFrCtrlI2 9).trans hS8_f2,
     fun a h1 h2 => (hMemLR1Out2 a (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))).trans (hMemP1 a h2),
     fun i h1 h2 => (hFrLR1 _ (flatFR_ne_sys i 16 (by decide))).trans
       ((hFrEx2i _ (isHubSavedReg_fR hrChain 0 i (by omega) (by omega)) (flatFR_ne_ctrl i 0 (by decide))
         (fun _ => flatFR_ne_ctrl i 1 (by decide)) (flatFR_ne_sys i 10 (by decide))
         (reg_ne_of_val (by rw [fR_val, regHubCaller_val]; omega)) (flatFR_ne_sys i 13 (by decide)) (fun _ => fR_ne_fA i _)).trans
         ((hFrLR2 _ (flatFR_ne_sys i 16 (by decide))).trans ((hS8Fr _ (by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl, fR_ne_fA])).trans (hFRP1 i)))),
     flatCli_t28_congr hT28P1 fun _ _ => hMemLR1Out2 _ (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))⟩
  rw [eLR1]; dsimp only [kontAfterR2i, bodyAfterR2i]; rw [hLoadR1i]
  let tResR1Init :=
    flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + T_A + flatCliAdvQCost n_A nAns_A p_A * Q_A +
    flatCliResumeOverhead n_1 nAns_1 R₁ + 16700 + 42 * n_A + 11 * (nChMax / w) + extraSubTime + postReserve
  refine C.execR1 (qG_max := qG_init) (tReserve := tResR1Init) g1KindInit ⟨0, by decide⟩ uR1InitPC loadAdvPC
    R₁.initP rfl S.hR1InitSitesFit (flatCliDispR1_ge_init R₁) hPR1Init (by dsimp [tResR1Init]; omega) _ _
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    le_rfl (by omega) (S.hInvW.2.1 _ _ _ _ _ _ hInvPre0)
    (RAMSnapshot.empty R₁.r) [] c₀_r1i hLoadR1i (ramDataFits_empty w R₁.r) hHR1i (hCR1i c₀_r1i hLoadR1i)
    qFuel₁ counts1 ⟨c₂_init.data, c₂_init.touched⟩ S.hR1InitKindBound hInvPre0 hFitsC2i S.hFitFuel1
    cap0_1 c_lr1 hGLR1 hpcLR1
    ((hFrLR1 _ (flatCap_ne_sys 0 16 (by decide))).trans hC0Ex2i)
    ((hFrLR1 _ (flatCap_ne_sys 1 16 (by decide))).trans hC1Ex2i)
    hBaseLR1 ((hFrCtrlI2 8).trans hS8_f1) ((hFrCtrlI2 2).trans hS8_p0) ((hFrCtrlI2 16).trans hS8_ph1)
    ⟨fun i => (hFrLR1 _ (embFlatR1_ne_sys hr₁ i 16 (by decide))).trans
       ((hFrEx2i _ (isHubSavedReg_fA hrChain 0 _) (embFlatR1_ne_flatCtrl hr₁ i 0 (by decide))
         (fun _ => embFlatR1_ne_flatCtrl hr₁ i 1 (by decide)) (embFlatR1_ne_sys hr₁ i 10 (by decide))
         (embFlatR1_ne_hubCaller hr₁ i) (embFlatR1_ne_sys hr₁ i 13 (by decide)) (fun j => embFlatR1_ne_embFlatR2 hr₁ hr₂ i j)).trans
         ((hFrLR2 _ (embFlatR1_ne_sys hr₁ i 16 (by decide))).trans ((hS8Fr _ (by simp [fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, embFlatR1_ne_flatCtrl])).trans ((hFAP1 _).trans (hRegsR1i i).symm)))),
     fun u hu => by
       rw [hmemLR1, hMemR1i u]; by_cases h0 : u = 0
       · subst h0; simp
       · rw [Function.update_of_ne (by omega), hMemOutEx2i _ (Or.inl (by omega)), hmemLR2, Function.update_of_ne (by omega)]; exact hMemP1 _ (by omega)⟩
    ⟨fun i => (hFrLR1 _ (embFlatR2_ne_sys hr₂ i 16 (by decide))).trans (hR2Ex2i i),
     fun u hu => by rw [hmemLR1, Function.update_of_ne (by omega)]; exact hMem2Ex2i u hu⟩
    (by rw [hqLR1, hQEx2i, hqLR2]; dsimp [s8]; rw [hQP1]; clear * - hqP2i; omega)
    (by dsimp [tResR2Init, tResR1Init] at hTimeEx2i ⊢; clear * - htLR1 hTimeEx2i; omega) ?_ ?_
  · intro g1q chBits ctx remCtx snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      rem₁' qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' c_pe
      _ hDecCtx htR1_u hqP1_u hqG1_u hwP1_u _ hqP2' _
      hInvPaused hFitsS2' hFitsR1 hPausedR1 hSite1 hpQ1 hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1
      hGPe hpcPe hC0Pe hC1Pe hP1Pe hSOPe hSRPe hSLPe hAPPe hUnpCh hUnpS2
      hR1Pe hR2Pe hFrPe hMemFrPe hQPe hTimePe
    let o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r := (ctx, .pausedInit g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1)
    have hVal : FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁
        qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
        InvR1 InvPaused g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁' (T_R1_tot - c_R1.time) (Q_P1_tot - qP1_u) (Q_G1_tot - (qG1_u + 1)) (W_P1_tot - wP1_u) tR2' qP2' wP2' :=
      ⟨htR1_u, by omega, by omega, by omega, by omega, rfl, hInvPaused, qP1_u, qG1_u, wP1_u, by omega, by omega, by omega, hPausedR1⟩
    have hMinCost : minCostP callerBase o ≤
        flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
          (T_R1_tot - c_R1.time) (Q_P1_tot - qP1_u) (Q_G1_tot - (qG1_u + 1)) (W_P1_tot - wP1_u)
          tR2' qP2' Q_G2_tot wP2' T_A Q_A + flatCliResumeOverhead n_1 nAns_1 R₁ + 200 :=
      flatCliMinCost_pausedInit_le hVal
    exact C.execPaused o rfl hDecCtx hPausedR1 hFitsS2' hFitsR1 hSite1 hpQ1
      hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1 hGPe hpcPe hC0Pe hC1Pe hP1Pe ((hFrCtrlI2 16).trans hS8_ph1)
      hSOPe hSRPe hSLPe hAPPe hUnpCh hUnpS2 hR1Pe hR2Pe hFrPe hMemFrPe hBaseLR1
      (by rw [hQPe, hqLR1, hQEx2i, hqLR2]; dsimp [s8]; rw [hQP1]; clear * - hqP1_u hqP2i hqP2'; omega)
      (by unfold flatCliRemTime at hMinCost; dsimp only [o, tResR1Init] at hMinCost hTimePe ⊢; clear * - hMinCost hTimePe; omega)
      fun _ hFrCtrlPI hMemNxtOut hFrNxt hBase =>
        ⟨(hFrCtrlPI 5 (by decide) (by decide)).trans hBaseLR1.1,
         (hFrCtrlPI 6 (by decide) (by decide)).trans hBaseLR1.2.1,
         (hFrCtrlPI 9 (by decide) (by decide)).trans hBaseLR1.2.2.1,
         (hFrCtrlPI 7 (by decide) (by decide)).trans ((hFrCtrlI2 7).trans hS8_fa),
         fun j => (hFrNxt _ (by simp [regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3, (sysReg_ne_fA _ _ _).symm])).trans
           ((hFrPe _ (flatCliR1RegFrame_fAAdv j) (flatCtrl_ne_fAAdv 2 (by decide) j).symm).trans (hAdvLR1 j)),
         fun u hu => (hMemNxtOut u (by omega)).trans
           ((hMemFrPe u (Or.inl hu)).trans ((hMemLR1Out2 u (Or.inl ⟨by omega, by omega⟩)).trans (hMemP1 u (by omega)))),
         hBase, ⟨rem₁', T_R1_tot - c_R1.time, Q_P1_tot - qP1_u, Q_G1_tot - (qG1_u + 1), W_P1_tot - wP1_u, tR2', qP2', wP2', hVal⟩⟩
  · intro _ c_r1i' qFuel₁' snap₂' rem₁' tU1i qP1i qG1i _ wP1i tR2' qP2' wP2' cap0' c_ex1i
      hPostR1i hFitsR1i' hFitsS2' _ hqP1i _ _ _ _ hqP2' _ hF1Le hDec1 hInvPre'
      hGEx1i hpcEx1i hC0Ex1i hC1Ex1i hF1Ex1i _ _ _ _ hR1Ex1i hR2Ex1i
      hFrEx1i hMemFrEx1i hQEx1i hTimeEx1i
    obtain ⟨c_la, eLA, hGLA, hpcLA, hmemLA, hqLA, htLA, hFrLA⟩ :=
      flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLA hFit0 (by omega) c_ex1i hGEx1i hpcEx1i
        (by dsimp [tResR1Init] at hTimeEx1i; clear * - hTimeEx1i; omega)
    rw [eLA, hLoadA0]
    have hFrCtrlLA : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([0, 1, 8, 13, 14, 15, 20] : List ℕ) := by decide),
        c_la.data.regs (flatCtrl ci hci) = s8.data.regs (flatCtrl ci hci) := fun ci hci hNot => by
      have hNot2 : ci ∉ ([0, 1] : List ℕ) := by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot ⊢; exact ⟨hNot.1, hNot.2.1⟩
      exact (hFrLA _ (flatCtrl_ne_sys ci hci 16 (by decide))).trans ((hFrEx1i _ (flatCliR1RegFrame_flatCtrl ci hci hNot)).trans (hFrCtrlI2 ci hci hNot2))
    have hFitF1' : Fits w qFuel₁' := by have hFF1 := S.hFitFuel1; unfold Fits at hFF1 ⊢; omega
    refine C.execAdvLoop advBasePC advQBridgePC uR1HandlePC advQRetPC advHaltPC uR1FinPC
      rfl rfl rfl rfl hPAdv hPQB hPR1Handle hPQR hPAdvHalt hPR1Fin
      T_A qFuelA qFuel₁' counts0 rem₁' (T_R1_tot - tU1i) (Q_P1_tot - qP1i) (Q_G1_tot - qG1i)
      (W_P1_tot - wP1i) tR2' qP2' wP2' cap0' c_A0 ⟨c_r1i'.data, c_r1i'.touched⟩ snap₂' c_la
      (by omega) (by omega) hFitsA0 hFitsR1i' hFitsS2' hHaltsA0 (S.hAdvCanon c_A0 hLoadA0) (S.hAdvKind c_A0 hLoadA0)
      (hPostR1i.2.2.2.2.2 rem₁' hDec1) hInvPre' S.hFitFuelA hFitF1' hGLA (by rw [hpcLA, hA0pc])
      ((hFrLA _ (flatCap_ne_sys 0 16 (by decide))).trans hC0Ex1i)
      ((hFrLA _ (flatCap_ne_sys 1 16 (by decide))).trans hC1Ex1i)
      ⟨(hFrCtrlLA 5).trans hS8_b1, (hFrCtrlLA 6).trans hS8_b2, (hFrCtrlLA 9).trans hS8_f2,
       fun a h1 h2 => by rw [hmemLA, Function.update_of_ne (by omega)]; exact (hMemFrEx1i a (memFr_hi h1 h2)).trans (hBaseLR1.2.2.2.1 a h1 h2),
       fun i h1 h2 => (hFrLA _ (flatFR_ne_sys i 16 (by decide))).trans ((hFrEx1i _ (flatCliR1RegFrame_fR hd i h1 h2)).trans (hBaseLR1.2.2.2.2.1 i h1 h2)),
       flatCli_t28_congr hBaseLR1.2.2.2.2.2 fun _ _ => by rw [hmemLA, Function.update_of_ne (by unfold topSlot28 slotBase; omega)]; exact hMemFrEx1i _ (memFr_t28 G_geom)⟩
      ((hFrCtrlLA 7).trans hS8_fa) ((hFrLA _ (flatCtrl_ne_sys 8 (by decide) 16 (by decide))).trans hF1Ex1i)
      ((hFrCtrlLA 2).trans hS8_p0)
      (fun j => (hFrLA _ (fAAdv_ne_sysReg j 16 (by decide))).trans
        ((hFrEx1i _ (flatCliR1RegFrame_fAAdv j)).trans ((hAdvLR1 j).trans (hA0regs j).symm)))
      (fun u hu => by
        rw [hmemLA, hA0mem u]; by_cases h0 : u = 0
        · subst h0; simp
        · rw [Function.update_of_ne h0, hMemFrEx1i u (Or.inl hu), hMemLR1Out2 u (Or.inl ⟨by omega, by omega⟩)]; exact hMemP1 u (by omega))
      ⟨fun i => (hFrLA _ (embFlatR1_ne_sys hr₁ i 16 (by decide))).trans (hR1Ex1i.1 i),
       fun u hu => by rw [hmemLA, Function.update_of_ne (by omega)]; exact hR1Ex1i.2 u hu⟩
      ⟨fun i => (hFrLA _ (embFlatR2_ne_sys hr₂ i 16 (by decide))).trans (hR2Ex1i.1 i),
       fun u hu => by rw [hmemLA, Function.update_of_ne (by omega)]; exact hR2Ex1i.2 u hu⟩
      (by rw [hqLA, hQEx1i, hqLR1, hQEx2i, hqLR2]; dsimp [s8]; rw [hQP1]; clear * - hqP1i hqP2i hqP2'; omega)
      (by rw [hA0t, hA0q, Nat.sub_zero, Nat.sub_zero]; unfold flatCliRemTime; dsimp [tResR1Init] at hTimeEx1i; clear * - htLA hTimeEx1i; omega)

/-- Generic `TopPrologue` constructor for CLI 2-stage composition → Session
(`A → R₁ → R₂ → Session`), handling both Challenger (`isCoin = false`) and PRG (`isCoin = true`)
leaves at any `depth ≤ 8`. -/
@[expose] noncomputable def flatCliPrologue {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {In_top : Type} [BitCodec In_top] {inBitLen : ℕ}
    (saveTopSlot28 : Bool)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) = Subtype.val <$> HE.simMPrim pq)
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (hNwSmall : 1 + wordsFor w inBitLen < immCapC)
    (S : SpecP G_geom)
    (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue spec_out ansOut mode clsP In_top (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) inBitLen
      (flatRShift + r_A) w slotWords depth initP0P saveTopSlot28 where
  comp _ := flatCliStage1Comp liftMP w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx
  numCallers := 1
  callerBase := callerBase
  mkRetTargets := flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂
  hRetLen _ := rfl
  codeLen := flatCliProlLen saveTopSlot28 p_A R₁ R₂
  mkCode := flatCliProlCode w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28
    HE.isCoin p_A R₁ hr₁ R₂ hr₂
  hCodeLen _ _ _ _ := flatCliProlCode_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  hRetBounds := flatCliProlRetTargets_bounds saveTopSlot28 p_A R₁ R₂
  hProgAllowed basePC nextPC afterDPC faultPC hNext hAfter hFault hIn :=
    flatCliProlCode_progAllowed w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase
      saveTopSlot28 HE.isCoin p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC
      hNext hFault (hAfter 45 (by decide)) hIn
  instrBitsBound :=
    512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ +
      relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP +
      relocPhaseBitsTight R₂.chDoneP + 250000
  hInstrBits basePC nextPC afterDPC faultPC hEnd hNext hAfter hFault :=
    flatCliProlCode_instrBits_le G_geom saveTopSlot28 HE.isCoin S.hSlot768 hNwSmall S.hFuelASmall
      S.hFuel1Small S.hFuel2Small hCBSmall p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC
      hEnd hNext hAfter hFault
  subTime o := minCostP callerBase o + extraSubTime
  subQueries _ := Q_P1_tot + Q_P2_tot + extraSubQ
  totalBudget :=
    flatCliTotalTime w callerBase inBitLen T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess
      saveTopSlot28 p_A R₁ R₂ + extraSubTime
  totalQueries := 2 * (Q_P1_tot + Q_P2_tot) + extraSubQ
  exec hMode H hPreLen hCallerFit hProg Rel_final postReserve K_next x hInEq cap0 cap1 c_prol
      hGProl hpcProl hC0Prol hC1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0 hTimeProl hCont :=
    flatCliProl_exec HE liftMP hLiftRes G_geom hd hInSlot hInBank0 hInZeroFalse S hMode H
      hPreLen hCallerFit hProg Rel_final postReserve K_next x hInEq cap0 cap1 c_prol hGProl
      hpcProl hC0Prol hC1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0 hTimeProl hCont

/-- Specialized `TopPrologue` for Challenger (`CapMode.twoSum`, `HybS0 w ℓ Pt + W_leaf`) leaves. -/
@[expose] noncomputable def flatCliPrologue_adv {ιL : Type} {W_leaf : OracleSpec ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8) (S : SpecP G_geom)
    (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf)
      .twoSum clsPredTwoSum Unit (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) 0 (flatRShift + r_A)
      w slotWords depth initP0P false :=
  flatCliPrologue false (flatHybMPrimEnv_adv (Pt := Pt) w ℓ W_leaf ansLeaf)
    (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf)
    (fun pq =>
      (simulateQ_spec_query (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf)) (.inr (.inl (.inl ⟨pq⟩)))).trans
      (by simp only [flatHybMPrimEnv_adv, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]; rfl))
    G_geom hd (fun h => Bool.noConfusion h)
    (by unfold bankSz; have := Nat.two_pow_pos (w - 4); simp [wordsFor_zero]; omega)
    (fun _ => rfl) (by simp [wordsFor_zero]; unfold immCapC; decide)
    S callerBase extraSubTime extraSubQ hCBSmall

/-- Specialized `TopPrologue` for PRG (`CapMode.one`, `HybS0 w ℓ Pt`) leaves. -/
@[expose] noncomputable def flatCliPrologue_coin {In_top : Type} [BitCodec In_top] {inBitLen : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hNwSmall : 1 + wordsFor w inBitLen < immCapC)
    (S : SpecP G_geom)
    (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ)
      .one clsPredOne In_top (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) inBitLen (flatRShift + r_A)
      w slotWords depth initP0P true :=
  flatCliPrologue true (flatHybMPrimEnv_coin (Pt := Pt) w ℓ) (hybLiftMP_coin (Pt := Pt) w ℓ)
    (fun pq =>
      (simulateQ_spec_query (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ)) (.inr (.inl ⟨pq⟩))).trans
      (by simp only [flatHybMPrimEnv_coin, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]; rfl))
    G_geom hd (fun _ => hInSlot) hInBank0 (fun h => Bool.noConfusion h) hNwSmall
    S callerBase extraSubTime extraSubQ hCBSmall

end

end CliProlPub

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1C
