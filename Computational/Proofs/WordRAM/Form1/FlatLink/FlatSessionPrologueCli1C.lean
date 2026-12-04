/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B -- proof-setup: allow-public-import FlatSessionPrologueCli1B exports the Stage-1 R₁ execution engine
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A -- proof-setup: allow-public-import FlatSessionPrologueModel2A exports pure_ne_queryBind_m2 and ramDataFits_of_stepWithin_next_m2
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep

/-! # Flat Bank-`0..3` CLI 2-Stage Session Prologue — Stage-1 AdvLoop & `TopPrologue` (`FlatSessionPrologueCli1C`)

Completes the Stage-1 execution proof for the 2-stage CLI flat session prologue
(`A → R₁ (adapter) → R₂ (prefixRed) → Session (≤ 8 stages)`):

1. `flatCli_chDone_exec` / `flatCli_fuelZero_to_chDone_exec` — delegates `R₂.chDoneP` + context
   extraction to `FlatR2Stage1Env.execChDoneExtract`.
2. `flatCli_abort_exec` — delegates Catch-C early abort to `flatAbortStage1_exec`.
3. `flatCli_pause_extract` — delegates paused-exit context extraction to `flatExtractCtx_and_jump_exec`.
4. `flatCliStage1FinRun_exec` & `flatCliAdvLoop1_exec` — execute `R₁.finishP` and the Stage-1
   adversary loop (`p_A` / `R₁.handleP` / `R₂.handlePreP`) over `FlatCliStage1Env`.
5. `flatCliProl_exec`, `flatCliPrologue`, `flatCliPrologue_adv`, `flatCliPrologue_coin` —
   exported `TopPrologue` instances at any `depth ≤ 8`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1C

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault
  evalRAMPhase packBits ramCanonQueriesWhere ramInstrBits ramLoad ramRunHaltsAt ramRunPhase
  ramRunWithin restrictAnsAt specAnsAt stepFuel unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_sys clsPredOne clsPredTwoSum fA fR fR_injective
  fR_ne_fA linkRegs
  packBits_length queryDispatchLen ramDataFits_empty ramDataFits_ramLoad regALen regAOut regAPtr
  regBank regCur regOne regOutPtr regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr wordsFor_le_self wordsFor_mono
  wordsFor_succ wordsFor_zero)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel advQuerySitesAux
  compileAdvUnit zeroWordsCode zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_length
  regHubCaller)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx isHubSavedReg_fA isHubSavedReg_fR)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow bankSz
  ctxSlotAddr foldSub hrChain hubBuf1Addr hubBuf2Addr immCapC rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB foldSub_bind foldSub_pure)
open Computational.Proofs.WordRAM.Link.BankedChainStages (shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (TopPrologue topSlot28)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybS0 hybLiftMP_adv
  hybLiftMP_coin hybS0CapBudget)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (fAShift relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat embFlatR1 embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl
  embFlatR1_ne_sys embFlatR2 embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl embFlatR2_ne_sys fAAdv
  fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel1P fcFuel2P
  fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet fcR2SavePh
  flatCtrl flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatExtractCtx768Code
  flatExtractCtx768Code_length flatHybCallCode flatHybCallCode_length flatHybMPrimEnv_adv
  flatHybMPrimEnv_coin flatLoadEmptyCode flatLoadEmptyCode_length flatProlPreCode flatProlPreCode_exec
  flatProlPreCode_length flatRShift flatSlot flatSlot_end_le_four_bank flatSlot_ge_three_bank
  isHubSavedReg_flatCtrl ramRunHaltsFlat_mono relocCallUnit2A relocCallUnit2ALen
  relocCallUnit2A_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_exec_fuelZero flatAdvHaltCode_exec_halt flatAdvHaltCode_length flatAdvQBridgeCode
  flatAdvQBridgeCode_exec_zero flatAdvQBridgeCode_length flatAdvQRetCode flatAdvQRetCode_length
  flatPreExitCode flatPreExitCode_length flatR1GameQCode flatR1GameQCode_length flatR1GameRetCode
  flatR1GameRetCode_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatR2Stage1Env
  RAMKindBudgetAt advQuerySitesAux_findIdx_eq advUnitLenF compileAdvUnit_length_eq_advUnitLenF
  exec_constPairs flatAbortStage1_exec flatExtractCtx_and_jump_exec flatLiftStage1ToOut_eq_foldSub
  flatLoadEmptyCode_exec_gsi flatModelDispR_ge_cd flatModelDispR_ge_init flatModelDispR_ge_pre
  flatR2QBufOK foldl_update_eq_of_not_mem ramLoad_empty_ok zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx FlatCliMid
  FlatCliPausedFinValid FlatCliPausedHandleValid FlatCliPausedInitValid FlatCliPausedR1OK
  FlatCliSpec flatCliAdvQCost flatCliBaseInitP0 flatCliDfltCtx flatCliDispR1 flatCliDispR2
  flatCliInitP0
  flatCliMinCost flatCliMinCost_done_le flatCliMinCost_pausedFin_le flatCliMinCost_pausedHandle_le
  flatCliMinCost_pausedInit_le flatCliPausedR1Base flatCliPrimStepCost1 flatCliPrimStepCost2
  flatCliR1G1StepCost flatCliRemTime flatCliResumeOverhead flatCliSessStepCost flatCliStage1Fixed
  flatCliTotalTime)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (flatCliDispR1_ge_fin
  flatCliDispR1_ge_handle flatCliDispR1_ge_init flatCliProlCode flatCliProlCode_instrBits_le
  flatCliProlCode_length flatCliProlCode_progAllowed flatCliProlLen flatCliProlRetTargets
  flatCliProlRetTargets_bounds flatCliStage1AdvLoop flatCliStage1Comp flatCliStage1FinRun
  flatCliStage1R1Run flatCliStage1Raw)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (fAAdv_ne_capReg fAAdv_ne_sysReg
  flatAdvLoop_exec_gen flatAdvQBridge_exec_pos_clean flatAdvQRet_disp_exec globalStateInv_of_data_eq
  progAt_advDisp_of_compileAdvUnit ramStepWithin_det_spec_change_fl ramStepWithin_halt_spec_change_fl
  ramStepWithin_rand_spec_change_fl)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec (embFlatR1_val embFlatR2_val
  fAAdv_val flatCtrl_val fsp_mkGInv_frame regHubCaller_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim (flatEvalRAMPhase_eq_runWithin
  flatOutR_lt_of_ico_cons)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B (FlatCliR1MemFrame
  FlatCliR1RegFrame FlatCliStage1Env)

local macro "fspc1c_val" : tactic =>
  `(tactic| (
    have _ : rChain = 2176 := rfl
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regSrcB,
      regTmp1, regTmp2, regTmp3, regStage, regCur,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit1, fcBit2, fcBank1, fcBank2,
      fcFuel1A, fcFuel1P, fcFuel2P, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR1SavePh, fcR2SavePh,
      embFlatR1_val, embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, flatRShift, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

/-! ## §1. Stage-1 Exit & Loop Helpers -/

section CliStage1Priv

private theorem progAt_append_c1c {r : ℕ} {p a b : RAMProgram r} {off : ℕ}
    (ha : ProgAt p off a) (hb : ProgAt p (off + a.length) b) :
    ProgAt p off (a ++ b) := by
  intro i hi
  by_cases h : i < a.length
  · rw [List.getElem_append_left h]; exact ha i h
  · have hge : a.length ≤ i := Nat.le_of_not_lt h
    have hi' : i - a.length < b.length := by rw [List.length_append] at hi; omega
    rw [List.getElem_append_right hge]
    have heq : off + i = off + a.length + (i - a.length) := by omega
    rw [heq]; exact hb (i - a.length) hi'

private theorem flatCliR1RegFrame_flatCtrl {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    (ci : ℕ) (hci : ci < 32 := by decide)
    (hNot : ci ∉ ([0, 1, 8, 13, 14, 15, 20] : List ℕ) := by decide) :
    FlatCliR1RegFrame (r_A := r_A) hr₁ hr₂ (flatCtrl ci hci) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
  rcases hNot with ⟨_, _, _, _, _, _, _⟩
  exact ⟨isHubSavedReg_flatCtrl 0 ci hci, reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), fun _ => reg_ne_of_val (by fspc1c_val), fun _ => reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val)⟩

private theorem flatCliR1RegFrame_fAAdv {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    (j : Fin r_A) : FlatCliR1RegFrame (r_A := r_A) hr₁ hr₂ (fAAdv j) :=
  ⟨isHubSavedReg_fA hrChain 0 _, reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), fun _ => reg_ne_of_val (by fspc1c_val), fun _ => reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val)⟩

private theorem flatCliR1RegFrame_fR {r_A r₁ r₂ depth : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    (_hd : depth ≤ 8) (i : Fin rChain) (h1 : 128 ≤ i.val) (_h2 : i.val < 128 + 256 * depth) :
    FlatCliR1RegFrame (r_A := r_A) hr₁ hr₂ (fR i) :=
  ⟨isHubSavedReg_fR hrChain 0 i (by omega) (by omega), reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), fun _ => reg_ne_of_val (by fspc1c_val), fun _ => reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val),
   reg_ne_of_val (by fspc1c_val), reg_ne_of_val (by fspc1c_val)⟩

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
    {c_pe c_nxt : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords) (hShortNEG1 : ShortAnsNonemptyAt G₁ ansG1)
    (hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords)
    (hPausedR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T₁ p₁ ansG1 n_1 kindOf1 g1KindOK qG_max
      g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_start rem₁ post₁)
    (hFitsS2' : RAMDataFits w snap₂.data) (hFitsR1 : RAMDataFits w c_R1.data)
    (hSite1 : ∃ hk1 : k1 < (advQuerySitesAux 0 p₁).length, (advQuerySitesAux 0 p₁)[k1] = (c_R1.pc, ptr1, len1, outR1, outLen1))
    (hpQ1 : p₁[c_R1.pc]? = some (.query ptr1 len1 outR1 outLen1))
    (hLenEq1 : c_R1.data.regs len1 = (BitCodec.encode g1q).length + 1)
    (hLenLe1 : (BitCodec.encode g1q).length ≤ n_1)
    (hPreT1 : c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) ≤ T₁)
    (hQ1 : c_R1.queries + 1 ≤ T₁)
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
  ⟨(hFrNxt fcPaused (by simp [fcPaused, flatCtrl_ne_sys])).trans hP1Pe,
   hPhNxt,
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

/-- Wrapper over `flatExtractCtx_and_jump_exec` for paused Stage-1 exits whose `chBits` live at
`flatSlot 3`. -/
private theorem flatCli_pause_extract {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords inBitLen maxTime extractCtxPC nextPC : ℕ}
    {saveTopSlot28 : Bool} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords) (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hProgExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC))
    (hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC))
    (x : In_top) (chBits : List Bool) (ctx : PrefixCtx) (remC : List Bool)
    (hDecCtx : BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC))
    (c_pe : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGPe : GlobalStateInv w c_pe) (hpcPe : c_pe.pc = extractCtxPC)
    (hAPPe : c_pe.data.regs regAPtr = flatSlot w slotWords 3)
    (hUnpPe : unpackWords w c_pe.data.mem (flatSlot w slotWords 3) chBits.length = chBits)
    (hT28Pe : saveTopSlot28 = true →
      unpackWords w c_pe.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hTimePe : c_pe.time + 16153 ≤ maxTime) :
    ∃ c_nxt : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime c_pe = ramExec w p maxTime c_nxt ∧
      GlobalStateInv w c_nxt ∧
      c_nxt.pc = nextPC ∧
      unpackWords w c_nxt.data.mem (ctxSlotAddr w slotWords) (BitCodec.encode ctx).length =
        BitCodec.encode ctx ∧
      (∀ a < 12 * bankSz w, c_nxt.data.mem a = c_pe.data.mem a) ∧
      (saveTopSlot28 = true →
        unpackWords w c_nxt.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) ∧
      c_nxt.queries = c_pe.queries ∧
      c_nxt.time ≤ c_pe.time + 16153 ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_nxt.data.regs rg = c_pe.data.regs rg :=
  flatExtractCtx_and_jump_exec (spec_out := spec_out) (maxTime := maxTime) G_geom hSlot768 hInSlot
    hProgExt hpJmpNext x ctx remC chBits.length c_pe hGPe hpcPe
    (by rw [hAPPe]; have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega)
    (by rw [hAPPe, hUnpPe]; exact hDecCtx) hT28Pe hTimePe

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
  {ans_A : G₀.Domain → ℕ}
  {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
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

private structure Cli1CCtx
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {r1QRouterPC uR2PrePC preAbortChkPC preExitPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC
      hybRetPC r2DispIdxPC r1DispIdxPC r1HaltPC extractCtxPC abortStage1PC : ℕ}
    {β : Type}
    (inBitLen depth nextPC : ℕ) (saveTopSlot28 : Bool)
    (E : FlatCliStage1Env G₁ T₂ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
      nChMax n_sess W_P2_tot Q_P1_tot ansG1 ansSess qPredSess ansOut mode clsP p abortPC dPC faultPC
      preRets postRets HE R₁ hr₁ R₂ hr₂ ws₂ kindOf1 r1QRouterPC uR2PrePC preAbortChkPC preExitPC
      r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
      (r1HaltPC + 6) extractCtxPC abortStage1PC r2DispPCs r1DispPCs InvPre InvPaused)
    (S : FlatCliSpec E.G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
      qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (postReserve extraSubTime extraSubQ : ℕ) (x : In_top)
    (K_next : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (cap1 : ℕ) where
  hd : depth ≤ 8
  uR2CDPC : ℕ
  hUCDPC : r1HaltPC + 12 = uR2CDPC
  hR2Disp2 : r2DispPCs[2]'(by have := E.hR2DispLen; omega) = relocCallDispPC2 uR2CDPC R₂.chDoneP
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
  hCont : ∀ (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (cap0' cap1' : ℕ)
    (c_next : RAMCfg (linkRegs rChain (flatRShift + r_A))),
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

private theorem hR2PreSpec_of_S {G_geom : BankGeom w slotWords}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
      InvPost InvFin) :
    ∀ (qFuel₁' : ℕ) (rem₁ : Fin K₁ → ℕ) (tR2 qP2 wP2 : ℕ) (snap₂ : RAMSnapshot R₂.r)
      (g1q : G₁.Domain),
      InvPre (qFuel₁' + 1) rem₁ tR2 qP2 wP2 snap₂ →
      (BitCodec.encode g1q).length ≤ n_1 →
      0 < rem₁ (kindOf1 g1q) →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R₂.handlePreP
        (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q)
        (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q)
        (bankSz w) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)
        (fun s => ∀ x ∈ s, x < bankSz w)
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
        (flatR2QBufOK Pt ℓ n_sess qPredSess false)
        R₂.handlePreP (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap₂ (BitCodec.encode g1q) := by
  intro qF r1 t2 q2 w2 sn2 g1q hI hL hR
  obtain ⟨⟨c₀, hLoad, hH⟩, hC⟩ := S.hR2Pre qF r1 t2 q2 w2 sn2 g1q hI hR hL
  refine ⟨⟨c₀, hLoad, ramRunHaltsFlat_mono (fun out sn t qP qG wP h => ?_) hH⟩, hC⟩
  cases out with
  | nil => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩
  | cons b tl => cases b <;> exact h

section Cli1CCtxMethods

variable {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
  {r1QRouterPC uR2PrePC preAbortChkPC preExitPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC
    hybRetPC r2DispIdxPC r1DispIdxPC r1HaltPC extractCtxPC abortStage1PC : ℕ}
  {β : Type}
  {E : FlatCliStage1Env G₁ T₂ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
    nChMax n_sess W_P2_tot Q_P1_tot ansG1 ansSess qPredSess ansOut mode clsP p abortPC dPC faultPC
    preRets postRets HE R₁ hr₁ R₂ hr₂ ws₂ kindOf1 r1QRouterPC uR2PrePC preAbortChkPC preExitPC
    r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
    (r1HaltPC + 6) extractCtxPC abortStage1PC r2DispPCs r1DispPCs InvPre InvPaused}
  {S : FlatCliSpec E.G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
    qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
    qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
    qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
    InvR1 InvPre InvPaused InvDone InvPost InvFin}
  {Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop}
  {postReserve extraSubTime extraSubQ : ℕ} {x : In_top}
  {K_next : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}
  {cap1 : ℕ}

/-- Executes `R₂.chDoneP` + 768-bit `PrefixCtx` extraction via `E.toR2Env.execChDoneExtract` and
discharges `C.hCont` with `.done b₂ snap₂'`. -/
private theorem Cli1CCtx.execChDone
    (C : Cli1CCtx inBitLen depth nextPC saveTopSlot28 E S Rel_final postReserve extraSubTime extraSubQ x K_next cap1)
    (fuelR2 : ℕ) (rem₁ : Fin K₁ → ℕ) (tR2 qP2 wP2 cap0 : ℕ)
    (snap₂ : RAMSnapshot R₂.r) (b₂ : Bool) (c₀ : RAMCfg R₂.r)
    (hqP2Le : qP2 ≤ Q_P2_tot) (hInvPre : InvPre fuelR2 rem₁ tR2 qP2 wP2 snap₂)
    (hFitsSnap : RAMDataFits w snap₂.data) (hLoad : ramLoad w snap₂ [b₂] = some c₀)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG : GlobalStateInv w c) (hpc : c.pc = C.uR2CDPC)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hBk1 : c.data.regs fcBank1 = bankSz w) (hBk2 : c.data.regs fcBank2 = 2 * bankSz w)
    (hF2 : c.data.regs fcFuel2P = qFuel₂) (hP0 : c.data.regs fcPaused = 0)
    (hB2 : c.data.regs fcBit2 = (if b₂ then 1 else 0)) (hPh2 : c.data.regs fcR2SavePh = 2)
    (hR2 : ∀ i : Fin R₂.r, c.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i)
    (hMem2 : ∀ u < bankSz w, c.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hZeroHiMem : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c.data.mem a = 0)
    (hZeroHiFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c.data.regs (fR i) = 0)
    (hT28 : saveTopSlot28 = true → unpackWords w c.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hQ : c.queries + qP2 ≤ Q_P1_tot + Q_P2_tot)
    (hTime : c.time + (2 * tR2 + flatCliPrimStepCost2 callerBase R₂ * qP2 + 12 * wP2) +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16260 + extraSubTime + postReserve) ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c))
      (foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
        (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (do
            let (chBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R₂.chDoneP R₂.tCD snap₂ [b₂]
            pure (decodeOrDefault dfltCtx chBits, FlatCliMid.done b₂ snap₂'))) ()) := by
  obtain ⟨⟨c₀', hLoad', hHCD⟩, hCCD⟩ := S.hR2CD fuelR2 rem₁ tR2 qP2 wP2 snap₂ b₂ hInvPre
  rw [hLoad] at hLoad'; injection hLoad' with hEqC; subst hEqC
  refine E.toR2Env.execChDoneExtract C.hd S.hSlot768 C.hInSlot C.uR2CDPC extractCtxPC
    ⟨by have := E.hR2DispLen; omega, C.hR2Disp2⟩ S.hR2CDSitesFit
    (flatModelDispR_ge_cd R₂) C.hProgCD C.hProgExt C.hpJmpNext Rel_final dfltCtx
    (fun ctx sn => (ctx, FlatCliMid.done b₂ sn)) (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)) K_next x
    (tPostReserve := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 100 + extraSubTime + postReserve)
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    (S.hInvW.2.1 _ _ _ _ _ _ hInvPre) snap₂ b₂ c₀ hLoad hFitsSnap hHCD (hCCD c₀ hLoad)
    cap0 cap1 c hG hpc hC0 hC1 hBk2 hPh2 hR2 hMem2 hT28 (by clear * - hTime; omega) ?_
  intro ctx _ c₀' tU qP wP cap0' c_nxt hPostH hFitsC0' htU hqP hwP hGNxt hpcNxt hC0N hC1N hCtxN
    hR2N hMem2N hCtrlN hHiMemN hHiFRN hT28N hQN hTimeN
  have hInvDone := hPostH.2.2.2.2.2
  have hInitNxt : InitBelow w (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
      kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
      counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
      InvR1 InvPaused InvDone (ctx, .done b₂ ⟨c₀'.data, c₀'.touched⟩)) depth c_nxt :=
    ⟨⟨⟨(hCtrlN 5 (by decide) (by decide) (fun _ => by decide)).trans hBk1,
       (hCtrlN 6 (by decide) (by decide) (fun _ => by decide)).trans hBk2,
       (hCtrlN 9 (by decide) (by decide) (fun _ => by decide)).trans hF2,
       (hCtrlN 2 (by decide) (by decide) (fun _ => by decide)).trans hP0,
       (hCtrlN 3 (by decide) (by decide) (fun _ => by decide)).trans hB2,
       hR2N, hMem2N, hFitsC0', ⟨tR2 - tU, qP2 - qP, wP2 - wP, by omega, hInvDone⟩⟩, hCtxN⟩,
     fun a h1 h2 => (hHiMemN a h1 h2).trans (hZeroHiMem a h1 (by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by have := C.hd; omega); omega)),
     fun i h1 h2 => (hHiFRN i h1 h2).trans (hZeroHiFR i h1 h2)⟩
  have hMinCost := flatCliMinCost_done_le (Pt := Pt) (ℓ := ℓ) (w := w) (callerBase := callerBase)
    (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (p_A := p_A)
    (kindOf0 := kindOf0) (counts0 := counts0) (R₁ := R₁) (ws₁ := ws₁) (qFuelA := qFuelA)
    (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
    (n_1 := n_1) (nAns_1 := nAns_1) (ansG1 := ansG1) (kindOf1 := kindOf1) (counts1 := counts1)
    (qG_init := qG_init) (g1KindInit := g1KindInit) (qG_step := qG_step) (g1KindStep := g1KindStep)
    (qG_fin := qG_fin) (g1KindFin := g1KindFin) (R₂ := R₂) (Q_P2_tot := Q_P2_tot)
    (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess)
    (InvR1 := InvR1) (InvPaused := InvPaused) (InvDone := InvDone) (ctx := ctx) (b₂ := b₂)
    ⟨by omega, hInvDone⟩
  exact C.hCont _ cap0' cap1 c_nxt hGNxt hInitNxt hpcNxt hC0N hC1N rfl hT28N
    (by unfold flatCliRemTime at hMinCost; clear * - hMinCost hTimeN; omega)
    (by clear * - hQN hQ hqP; omega)

/-- Shared `hOnPause` handler for all three Stage-1 `R₁` phases (`initP`, `handleP`, `finishP`):
extracts `ctx`, lifts `c_pe → c_nxt`, builds `InitBelow` / `mk_flatCliPausedR1Base` / high-bank frames,
and discharges `C.hCont`. -/
private theorem Cli1CCtx.execPaused
    (C : Cli1CCtx inBitLen depth nextPC saveTopSlot28 E S Rel_final postReserve extraSubTime extraSubQ x K_next cap1)
    {c_in c_pe : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    {p₁_arg : RAMProgram R₁.r} {T₁_step : ℕ}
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
    (hR1Pe : ∀ i : Fin R₁.r, c_pe.data.regs (embFlatR1 hr₁ i) = c_R1.data.regs i)
    (hMem1Pe : ∀ u < bankSz w, c_pe.data.mem (bankSz w + u) = c_R1.data.mem u)
    (hR2Pe : ∀ i : Fin R₂.r, c_pe.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i)
    (hMem2Pe : ∀ u < bankSz w, c_pe.data.mem (2 * bankSz w + u) = snap₂'.data.mem u)
    (hFrPe : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → rg ≠ fcPaused → c_pe.data.regs rg = c_in.data.regs rg)
    (hMemFrPe : ∀ a, FlatCliR1MemFrame w slotWords a → c_pe.data.mem a = c_in.data.mem a)
    (hZeroHiMem : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_in.data.mem a = 0)
    (hZeroHiFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_in.data.regs (fR i) = 0)
    (hT28 : saveTopSlot28 = true → unpackWords w c_in.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hQPe : c_pe.queries + (Q_P1_tot + Q_P2_tot + extraSubQ) ≤ 2 * (Q_P1_tot + Q_P2_tot) + extraSubQ)
    (hTimePe : c_pe.time + 16153 + (flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A
        kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1
        counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot
        n_sess nAns_sess InvR1 InvPaused InvDone o + extraSubTime) + postReserve ≤ maxTime)
    (hInitMid : ∀ c_nxt : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      (∀ (ci : ℕ) (hci : ci < 32), ci ∉ ([0, 1, 2, 8, 13, 14, 15, 20] : List ℕ) →
        c_nxt.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci)) →
      (∀ a < 12 * bankSz w, c_nxt.data.mem a = c_pe.data.mem a) →
      (∀ rg, rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_nxt.data.regs rg = c_pe.data.regs rg) →
      flatCliPausedR1Base w slotWords n_1 p₁_arg T₁_step hr₁ hr₂ phVal g1q snap₂' c_R1
        ptr1 len1 outR1 outLen1 k1 c_nxt.data.mem (fun k => c_nxt.data.regs (fA k)) →
      flatCliBaseInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
        kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
        counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
        InvR1 InvPaused InvDone o c_nxt.data.mem (fun k => c_nxt.data.regs (fA k))) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_pe))
      (foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
        (fun o' _ => K_next o')
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (pure (decodeOrDefault dfltCtx chBits, o.2))) ()) := by
  have hDecEq : decodeOrDefault dfltCtx chBits = o.1 := by
    rw [hCtxEq]; unfold decodeOrDefault; rw [hDecCtx]
  rw [simulateQ_pure, foldSub_pure, hDecEq, Prod.mk.eta]
  obtain ⟨c_nxt, eNxt, hGNxt, hpcNxt, hCtxNxt, hMemNxtOut, hT28Nxt, hQNxt, htNxt, hFrNxt⟩ :=
    flatCli_pause_extract (spec_out := spec_out) (maxTime := maxTime) E.G_geom S.hSlot768 C.hInSlot
      C.hProgExt C.hpJmpNext x chBits ctx remCtx hDecCtx c_pe hGPe hpcPe hAPPe hUnpCh
      (flatCli_t28_congr hT28 fun j _ =>
        hMemFrPe _ (Or.inr (Or.inr (Or.inr (by have := E.G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))))
      (by omega)
  rw [eNxt]
  have hFrCtrlP : ∀ (ci : ℕ) (hci : ci < 32) (hNot : ci ∉ ([0, 1, 2, 8, 13, 14, 15, 20] : List ℕ)),
      c_nxt.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci) := fun ci hci hNot => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    rcases hNot with ⟨n0, n1, n2, n8, n13, n14, n15, n20⟩
    exact (hFrNxt (flatCtrl ci hci) (by simp [flatCtrl_ne_sys])).trans
      (hFrPe (flatCtrl ci hci) (flatCliR1RegFrame_flatCtrl ci hci (by simp [n0, n1, n8, n13, n14, n15, n20]))
        (flatCtrl_ne_flatCtrl hci (by decide) n2))
  have hBase := mk_flatCliPausedR1Base E.G_geom S.hShortNEG1 S.hSlotG1 hPausedR1 hFitsS2' hFitsR1 hSite1 hpQ1
    hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1 hP1Pe ((hFrCtrlP 16 (by decide) (by decide)).trans hPhIn)
    hSOPe hSRPe hSLPe hUnpS2 hR1Pe hMem1Pe hR2Pe hMem2Pe hMemNxtOut hFrNxt
  have hInitNxt : InitBelow w (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
      kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
      counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
      InvR1 InvPaused InvDone o) depth c_nxt :=
    ⟨⟨hInitMid c_nxt hFrCtrlP hMemNxtOut hFrNxt hBase, by dsimp only; rw [hCtxEq]; exact hCtxNxt⟩,
     fun a h1 h2 => by
       have ha12 : a < 12 * bankSz w := by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by have := C.hd; omega); omega
       exact (hMemNxtOut a ha12).trans ((hMemFrPe a (Or.inr (Or.inr (Or.inl ⟨h1, by unfold hubBuf1Addr; omega⟩)))).trans (hZeroHiMem a h1 ha12)),
     fun i h1 h2 => (hFrNxt (fR i) (by simp [(sysReg_ne_fR _ _ _).symm])).trans
       ((hFrPe (fR i) (flatCliR1RegFrame_fR C.hd i h1 h2) (by unfold fcPaused flatCtrl; exact fR_ne_fA i _)).trans (hZeroHiFR i h1 h2))⟩
  exact C.hCont o cap0' cap1 c_nxt hGNxt hInitNxt hpcNxt
    ((hFrNxt (capReg 0) (by simp [capReg_ne_sys])).trans hC0Pe)
    ((hFrNxt (capReg 1) (by simp [capReg_ne_sys])).trans hC1Pe)
    rfl hT28Nxt (by clear * - hTimePe htNxt; omega) (by rw [hQNxt]; exact hQPe)

/-- Shared `hOnFuelZero` handler for all three Stage-1 `R₁` phases (`initP`, `handleP`, `finishP`):
runs `flatAdvHaltCode_exec_fuelZero` at `r1HaltPC + 6` and delegates to `C.execChDone`. -/
private theorem Cli1CCtx.execFuelZero
    (C : Cli1CCtx inBitLen depth nextPC saveTopSlot28 E S Rel_final postReserve extraSubTime extraSubQ x K_next cap1)
    (snap₂' : RAMSnapshot R₂.r) (rem₁' : Fin K₁ → ℕ) (tR2' qP2' wP2' cap0' : ℕ)
    (c_fz : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hqP2' : qP2' ≤ Q_P2_tot) (hInvPre' : InvPre 0 rem₁' tR2' qP2' wP2' snap₂')
    (hFitsS2' : RAMDataFits w snap₂'.data) (hGFz : GlobalStateInv w c_fz)
    (hpcFz : c_fz.pc = r1HaltPC + 6)
    (hC0Fz : c_fz.data.regs (capReg 0) = cap0') (hC1Fz : c_fz.data.regs (capReg 1) = cap1)
    (hBk1Fz : c_fz.data.regs fcBank1 = bankSz w) (hBk2Fz : c_fz.data.regs fcBank2 = 2 * bankSz w)
    (hF2Fz : c_fz.data.regs fcFuel2P = qFuel₂) (hP0Fz : c_fz.data.regs fcPaused = 0)
    (hR2Fz : ∀ i : Fin R₂.r, c_fz.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i)
    (hMem2Fz : ∀ u < bankSz w, c_fz.data.mem (2 * bankSz w + u) = snap₂'.data.mem u)
    (hZeroHiMem : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_fz.data.mem a = 0)
    (hZeroHiFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_fz.data.regs (fR i) = 0)
    (hT28Fz : saveTopSlot28 = true → unpackWords w c_fz.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hQFz : c_fz.queries + qP2' ≤ Q_P1_tot + Q_P2_tot)
    (hTimeFz : c_fz.time + (2 * tR2' + flatCliPrimStepCost2 callerBase R₂ * qP2' + 12 * wP2') +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16300 + extraSubTime + postReserve) ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_fz))
      (foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
        (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (do
            let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R₂.chDoneP R₂.tCD snap₂' [false]
            pure (decodeOrDefault dfltCtx chBits, FlatCliMid.done false snap₂''))) ()) := by
  obtain ⟨c₀_cd, c_cd, hLoadCD, eAH, hGCD, hpcCD, _, _, _, hC0Regs, hBit2CD, hPh2CD,
    hMem2CD, hMemOutCD, hqCD, htCD, hFrCD⟩ :=
    flatAdvHaltCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) E.G_geom
      (fun _ _ => reg_ne_of_val (by fspc1c_val)) (fun _ _ => reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))
      (by have := E.G_geom.pow_eq; omega) C.hProgR1Halt snap₂' c_fz hGFz hpcFz
      (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) E.G_geom.hw_lo; omega)
      hMem2Fz (by clear * - hTimeFz; omega)
  rw [eAH]
  refine C.execChDone 0 rem₁' tR2' qP2' wP2' cap0' snap₂' false c₀_cd hqP2'
    hInvPre' hFitsS2' hLoadCD c_cd hGCD (hpcCD.trans C.hUCDPC)
    ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans hC0Fz)
    ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans hC1Fz)
    ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans hBk1Fz)
    ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans hBk2Fz)
    ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans hF2Fz)
    ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans hP0Fz)
    hBit2CD hPh2CD
    (fun i => ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans (hR2Fz i)).trans (congrFun hC0Regs.symm i))
    hMem2CD (fun a h1 h2 => (hMemOutCD a (Or.inr (by omega))).trans (hZeroHiMem a h1 h2))
    (fun i h1 h2 => (hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans (hZeroHiFR i h1 h2))
    (flatCli_t28_congr hT28Fz fun j _ =>
      hMemOutCD _ (Or.inr (by have : 0 < bankSz w := Nat.two_pow_pos (w - 4); unfold topSlot28 slotBase; omega)))
    (by rw [hqCD]; exact hQFz) (by clear * - htCD hTimeFz; omega)

/-- Executes Catch-C early abort at `abortStage1PC` via `flatAbortStage1_exec` and discharges
`C.hCont` with `(zeroPrefixCtx, .aborted)`. -/
private theorem Cli1CCtx.execAbort
    (C : Cli1CCtx inBitLen depth nextPC saveTopSlot28 E S Rel_final postReserve extraSubTime extraSubQ x K_next cap1)
    (cap0 : ℕ) (c_ab : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGAb : GlobalStateInv w c_ab) (hpcAb : c_ab.pc = abortStage1PC)
    (hC0Ab : c_ab.data.regs (capReg 0) = cap0) (hC1Ab : c_ab.data.regs (capReg 1) = cap1)
    (hBk1Ab : c_ab.data.regs fcBank1 = bankSz w) (hBk2Ab : c_ab.data.regs fcBank2 = 2 * bankSz w)
    (hF2Ab : c_ab.data.regs fcFuel2P = qFuel₂)
    (hZeroHiMem : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_ab.data.mem a = 0)
    (hZeroHiFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_ab.data.regs (fR i) = 0)
    (hT28Ab : saveTopSlot28 = true → unpackWords w c_ab.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hQAb : c_ab.queries ≤ Q_P1_tot + Q_P2_tot)
    (hTimeAb : c_ab.time + 5000 + extraSubTime + postReserve ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ab))
      (K_next (zeroPrefixCtx, .aborted)) := by
  have hW768 : wordsFor w 768 ≤ 768 := wordsFor_le_self w 768
  obtain ⟨c_nxt, eNxt, hGNxt, hpcNxt, hP2Nxt, hCtxNxt, hMemNxt, hT28Nxt, hqNxt, htNxt, hFrNxt⟩ :=
    flatAbortStage1_exec (spec_out := spec_out) (maxTime := maxTime) E.G_geom S.hSlot768
      C.hProgAbZero C.hpAbSet C.hpAbJmp x c_ab hGAb hpcAb hT28Ab (by omega)
  rw [eNxt]
  have hInitNxt : InitBelow w (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
      kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
      counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
      InvR1 InvPaused InvDone (zeroPrefixCtx, .aborted)) depth c_nxt :=
    ⟨⟨⟨(hFrNxt _ (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))).trans hBk1Ab,
       (hFrNxt _ (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))).trans hBk2Ab,
       (hFrNxt _ (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))).trans hF2Ab,
       hP2Nxt⟩, hCtxNxt⟩,
     fun a h1 h2 =>
       have ha12 : a < 12 * bankSz w := by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by have := C.hd; omega); omega
       (hMemNxt a ha12).trans (hZeroHiMem a h1 ha12),
     fun i h1 h2 => (hFrNxt _ (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))).trans (hZeroHiFR i h1 h2)⟩
  exact C.hCont (zeroPrefixCtx, .aborted) cap0 cap1 c_nxt hGNxt hInitNxt hpcNxt
    ((hFrNxt _ (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))).trans hC0Ab)
    ((hFrNxt _ (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))).trans hC1Ab)
    rfl hT28Nxt (by dsimp only [flatCliMinCost]; omega) (by rw [hqNxt]; omega)

/-- Shared `E.exec` `hOnFuelZero` branch lifter across `initP`, `handleP`, and `finishP`. -/
private theorem Cli1CCtx.execR1FuelZero
    (C : Cli1CCtx inBitLen depth nextPC saveTopSlot28 E S Rel_final postReserve extraSubTime extraSubQ x K_next cap1)
    {c_in c_fz : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    {snap₂' : RAMSnapshot R₂.r} {rem₁' : Fin K₁ → ℕ} {tR2' qP2' wP2' cap0' : ℕ}
    (hqP2' : qP2' ≤ Q_P2_tot) (hInvPre' : InvPre 0 rem₁' tR2' qP2' wP2' snap₂')
    (hFitsS2' : RAMDataFits w snap₂'.data) (hGFz : GlobalStateInv w c_fz)
    (hpcFz : c_fz.pc = r1HaltPC + 6)
    (hC0Fz : c_fz.data.regs (capReg 0) = cap0') (hC1Fz : c_fz.data.regs (capReg 1) = cap1)
    (hR2Fz : ∀ i : Fin R₂.r, c_fz.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i)
    (hMem2Fz : ∀ u < bankSz w, c_fz.data.mem (2 * bankSz w + u) = snap₂'.data.mem u)
    (hFrFz : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_fz.data.regs rg = c_in.data.regs rg)
    (hMemFrFz : ∀ a, FlatCliR1MemFrame w slotWords a → c_fz.data.mem a = c_in.data.mem a)
    (hBk1 : c_in.data.regs fcBank1 = bankSz w) (hBk2 : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hF2 : c_in.data.regs fcFuel2P = qFuel₂) (hP0 : c_in.data.regs fcPaused = 0)
    (hZeroHiMem : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_in.data.mem a = 0)
    (hZeroHiFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_in.data.regs (fR i) = 0)
    (hT28 : saveTopSlot28 = true → unpackWords w c_in.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hQFz : c_fz.queries + qP2' ≤ Q_P1_tot + Q_P2_tot)
    (hTimeFz : c_fz.time + (2 * tR2' + flatCliPrimStepCost2 callerBase R₂ * qP2' + 12 * wP2') +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 16300 + extraSubTime + postReserve) ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_fz))
      (foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
        (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (do
            let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R₂.chDoneP R₂.tCD snap₂' [false]
            pure (decodeOrDefault dfltCtx chBits, FlatCliMid.done false snap₂''))) ()) :=
  C.execFuelZero snap₂' rem₁' tR2' qP2' wP2' cap0' c_fz hqP2' hInvPre' hFitsS2' hGFz hpcFz hC0Fz hC1Fz
    ((hFrFz fcBank1 (flatCliR1RegFrame_flatCtrl 5)).trans hBk1)
    ((hFrFz fcBank2 (flatCliR1RegFrame_flatCtrl 6)).trans hBk2)
    ((hFrFz fcFuel2P (flatCliR1RegFrame_flatCtrl 9)).trans hF2)
    ((hFrFz fcPaused (flatCliR1RegFrame_flatCtrl 2)).trans hP0)
    hR2Fz hMem2Fz
    (fun a h1 h2 => (hMemFrFz a (Or.inr (Or.inr (Or.inl ⟨h1, by unfold hubBuf1Addr; omega⟩)))).trans (hZeroHiMem a h1 h2))
    (fun i h1 h2 => (hFrFz (fR i) (flatCliR1RegFrame_fR C.hd i h1 h2)).trans (hZeroHiFR i h1 h2))
    (flatCli_t28_congr hT28 fun j _ =>
      hMemFrFz _ (Or.inr (Or.inr (Or.inr (by have := E.G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))))
    hQFz hTimeFz

/-- Shared `E.exec` `hOnAbort` branch lifter across `initP`, `handleP`, and `finishP`. -/
private theorem Cli1CCtx.execR1Abort
    (C : Cli1CCtx inBitLen depth nextPC saveTopSlot28 E S Rel_final postReserve extraSubTime extraSubQ x K_next cap1)
    {c_in c_ab : RAMCfg (linkRegs rChain (flatRShift + r_A))} {cap0' : ℕ}
    (hGAb : GlobalStateInv w c_ab) (hpcAb : c_ab.pc = abortStage1PC)
    (hC0Ab : c_ab.data.regs (capReg 0) = cap0') (hC1Ab : c_ab.data.regs (capReg 1) = cap1)
    (hFrAb : ∀ rg, FlatCliR1RegFrame hr₁ hr₂ rg → c_ab.data.regs rg = c_in.data.regs rg)
    (hMemFrAb : ∀ a, FlatCliR1MemFrame w slotWords a → c_ab.data.mem a = c_in.data.mem a)
    (hBk1 : c_in.data.regs fcBank1 = bankSz w) (hBk2 : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hF2 : c_in.data.regs fcFuel2P = qFuel₂)
    (hZeroHiMem : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_in.data.mem a = 0)
    (hZeroHiFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_in.data.regs (fR i) = 0)
    (hT28 : saveTopSlot28 = true → unpackWords w c_in.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hQAb : c_ab.queries ≤ Q_P1_tot + Q_P2_tot)
    (hTimeAb : c_ab.time + 5000 + extraSubTime + postReserve ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ab))
      (foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
        (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (pure (zeroPrefixCtx, .aborted))) ()) := by
  rw [simulateQ_pure, foldSub_pure]
  exact C.execAbort cap0' c_ab hGAb hpcAb hC0Ab hC1Ab
    ((hFrAb fcBank1 (flatCliR1RegFrame_flatCtrl 5)).trans hBk1)
    ((hFrAb fcBank2 (flatCliR1RegFrame_flatCtrl 6)).trans hBk2)
    ((hFrAb fcFuel2P (flatCliR1RegFrame_flatCtrl 9)).trans hF2)
    (fun a h1 h2 => (hMemFrAb a (Or.inr (Or.inr (Or.inl ⟨h1, by unfold hubBuf1Addr; omega⟩)))).trans (hZeroHiMem a h1 h2))
    (fun i h1 h2 => (hFrAb (fR i) (flatCliR1RegFrame_fR C.hd i h1 h2)).trans (hZeroHiFR i h1 h2))
    (flatCli_t28_congr hT28 fun j _ =>
      hMemFrAb _ (Or.inr (Or.inr (Or.inr (by have := E.G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))))
    hQAb hTimeAb

set_option maxHeartbeats 1600000 in
/-- Executes `flatCliStage1FinRun` starting at `uR1FinPC` through `R₁.finishP` and
`R₂.chDoneP` / pause / abort. -/
private theorem Cli1CCtx.execFinRun
    (C : Cli1CCtx inBitLen depth nextPC saveTopSlot28 E S Rel_final postReserve extraSubTime extraSubQ x K_next cap1)
    (uR1FinPC : ℕ)
    (hR1Disp2 : r1DispPCs[2]'(by have := E.hR1DispLen; omega) = relocCallDispPC2 uR1FinPC R₁.finishP)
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
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG : GlobalStateInv w c) (hpc : c.pc = uR1FinPC)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hBk1 : c.data.regs fcBank1 = bankSz w) (hBk2 : c.data.regs fcBank2 = 2 * bankSz w)
    (hF1P : c.data.regs fcFuel1P = qFuel₁') (hF2P : c.data.regs fcFuel2P = qFuel₂)
    (hP0 : c.data.regs fcPaused = 0) (hPh1 : c.data.regs fcR1SavePh = 2)
    (hR1 : ∀ i : Fin R₁.r, c.data.regs (embFlatR1 hr₁ i) = c₀_fin.data.regs i)
    (hMem1 : ∀ u < bankSz w, c.data.mem (bankSz w + u) = c₀_fin.data.mem u)
    (hR2 : ∀ i : Fin R₂.r, c.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i)
    (hMem2 : ∀ u < bankSz w, c.data.mem (2 * bankSz w + u) = snap₂.data.mem u)
    (hZeroHiMem : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c.data.mem a = 0)
    (hZeroHiFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c.data.regs (fR i) = 0)
    (hT28 : saveTopSlot28 = true → unpackWords w c.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hQ : c.queries + qP1 + qP2 ≤ Q_P1_tot + Q_P2_tot)
    (hTime : c.time +
      (2 * tR1 + flatCliPrimStepCost1 callerBase R₁ * qP1 +
        flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1 + 12 * wP1) +
      (2 * tR2 + flatCliPrimStepCost2 callerBase R₂ * qP2 + 12 * wP2) +
      (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + flatCliResumeOverhead n_1 nAns_1 R₁ +
        16520 + 11 * (nChMax / w) + extraSubTime + postReserve) ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c))
      (foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
        (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁ R₂
            (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx b₁ snap₁ qFuel₁' snap₂)) ()) := by
  let G_geom := E.G_geom
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  obtain ⟨⟨c₀', hLoad', hHFin⟩, hCFin⟩ := S.hR1Fin fuelA_rem rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hInvR1
  rw [hLoadFin] at hLoad'; injection hLoad' with hEq; subst hEq
  unfold flatCliStage1FinRun; rw [hLoadFin]
  let tResFin := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + flatCliResumeOverhead n_1 nAns_1 R₁ +
    16500 + 11 * (nChMax / w) + extraSubTime + postReserve
  refine E.exec (qG_max := qG_fin) g1KindFin ⟨2, by decide⟩ uR1FinPC r1HaltPC R₁.finishP hR1Disp2
    S.hR1FinSitesFit (flatCliDispR1_ge_fin R₁) hProgR1Fin tResFin (by dsimp [tResFin]; omega)
    Rel_final (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)) K_next _ _ _ _
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    (S.hInvW.1 _ _ _ _ _ _ _ _ hInvR1) (S.hInvW.2.1 _ _ _ _ _ _ hInvPre)
    snap₁ [b₁] c₀_fin hLoadFin hFitsSnap1 hHFin (hCFin c₀_fin hLoadFin)
    qFuel₁' rem₁ snap₂ (S.hR1FinKindBound fuelA_rem rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ hInvR1)
    hInvPre hFitsSnap2 hFitF1 cap0 cap1 c hG hpc hC0 hC1 hBk1 hBk2 hF1P hPh1 hR1 hMem1 hR2 hMem2
    (by clear * - hTime; dsimp [tResFin]; omega) ?_ ?_ ?_ ?_
  · -- hOnPause → `pausedFin`
    intro g1q chBits ctx remCtx snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      rem₁' qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' c_pe
      hChLen hDecCtx htR1_u hqP1_u hqG1_u hwP1_u htR2' hqP2' hwP2'
      hInvPaused hFitsS2' hFitsR1 hPausedR1 hSite1 hpQ1 hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1
      hGPe hpcPe hC0Pe hC1Pe hP1Pe hSOPe hSRPe hSLPe hAPPe hALPe hUnpCh hUnpS2
      hR1Pe hMem1Pe hR2Pe hMem2Pe hFrPe hMemFrPe hQPe hTimePe
    let o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r :=
      (ctx, .pausedFin g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁)
    have hVal : FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
        qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁' (tR1 - c_R1.time) (qP1 - qP1_u) (qG1 - (qG1_u + 1)) (wP1 - wP1_u) tR2' qP2' wP2' :=
      ⟨by omega, by omega, hInvPaused, tR1, qP1, qG1, wP1, qP1_u, qG1_u, wP1_u, rem₁,
        htR1_u, rfl, by omega, hqP1Le, by omega, by omega, hPausedR1⟩
    have hMinCost := flatCliMinCost_pausedFin_le (Pt := Pt) (ℓ := ℓ) (w := w) (callerBase := callerBase)
      (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (p_A := p_A)
      (kindOf0 := kindOf0) (counts0 := counts0) (R₁ := R₁) (ws₁ := ws₁) (qFuelA := qFuelA)
      (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
      (n_1 := n_1) (nAns_1 := nAns_1) (ansG1 := ansG1) (kindOf1 := kindOf1) (counts1 := counts1)
      (qG_init := qG_init) (g1KindInit := g1KindInit) (qG_step := qG_step) (g1KindStep := g1KindStep)
      (qG_fin := qG_fin) (g1KindFin := g1KindFin) (R₂ := R₂) (Q_P2_tot := Q_P2_tot)
      (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess)
      (InvR1 := InvR1) (InvPaused := InvPaused) (InvDone := InvDone) (ctx := ctx) (k1 := k1) (b₁ := b₁) hVal
    exact C.execPaused o rfl hDecCtx hPausedR1 hFitsS2' hFitsR1 hSite1 hpQ1
      hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1 hGPe hpcPe hC0Pe hC1Pe hP1Pe hPh1
      hSOPe hSRPe hSLPe hAPPe hUnpCh hUnpS2 hR1Pe hMem1Pe hR2Pe hMem2Pe hFrPe hMemFrPe
      hZeroHiMem hZeroHiFR hT28
      (by clear * - hQPe hQ hqP1_u hqP2'; omega)
      (by unfold flatCliRemTime at hMinCost; dsimp only [o, tResFin] at hMinCost hTimePe ⊢; clear * - hMinCost hTimePe; omega)
      fun _ hFrCtrlP _ _ hBase =>
        ⟨(hFrCtrlP 5 (by decide) (by decide)).trans hBk1,
         (hFrCtrlP 6 (by decide) (by decide)).trans hBk2,
         (hFrCtrlP 9 (by decide) (by decide)).trans hF2P, hBase,
          ⟨rem₁', tR1 - c_R1.time, qP1 - qP1_u, qG1 - (qG1_u + 1), wP1 - wP1_u, tR2', qP2', wP2', hVal⟩⟩
  · -- hOnFuelZero
    intro snap₂' rem₁' qP1_u tR2' qP2' wP2' cap0' c_fz hqP1_u htR2' hqP2' hwP2' hInvPre' hFitsS2'
      hGFz hpcFz hC0Fz hC1Fz hR2Fz hMem2Fz hFrFz hMemFrFz hQFz hTimeFz
    exact C.execR1FuelZero (by omega) hInvPre' hFitsS2' hGFz hpcFz hC0Fz hC1Fz hR2Fz hMem2Fz hFrFz hMemFrFz
      hBk1 hBk2 hF2P hP0 hZeroHiMem hZeroHiFR hT28
      (by clear * - hQFz hQ hqP1_u hqP2'; omega) (by clear * - hTimeFz; dsimp [tResFin] at hTimeFz; omega)
  · -- hOnAbort
    intro qP1_u qP2_u cap0' c_ab hqP1_u hqP2_u hGAb hpcAb hC0Ab hC1Ab hFrAb hMemFrAb hQAb hTimeAb
    exact C.execR1Abort hGAb hpcAb hC0Ab hC1Ab hFrAb hMemFrAb hBk1 hBk2 hF2P hZeroHiMem hZeroHiFR hT28
      (by clear * - hQAb hQ hqP1_u hqP2_u; omega) (by clear * - hTimeAb; dsimp [tResFin] at hTimeAb; omega)
  · -- hOnHalt → `flatAdvHaltCode_exec_halt` at `r1HaltPC` → `C.execChDone`
    intro outFin c₀_fin' qFuel₁'' snap₂' rem₁' tU1 qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' c_ex
      hPostFin hFitsFin' hFitsS2' htU1 hqP1_u hqG1_u _ hwP1_u htR2' hqP2' hwP2' _ _ hInvPre'
      hGEx hpcEx hC0Ex hC1Ex _ hALEx hAPGeEx hAPEndEx hUnpEx _ _ hR2Ex hMem2Ex
      hFrEx hMemFrEx hQEx hTimeEx
    have hAPtrLt : c_ex.data.regs regAPtr < 15 * bankSz w := by
      obtain ⟨_, _, _, _, _, y, remB, hDecB⟩ := hPostFin
      have hLenPos : 0 < outFin.length := by cases outFin <;> simp [BitCodec.decode] at hDecB ⊢
      have hWPos : 1 ≤ wordsFor w outFin.length := by
        cases hL : outFin.length with | zero => omega | succ m => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
      omega
    obtain ⟨c₀_cd, c_cd, hLoadCD, eAH, hGCD, hpcCD, _, _, _, hC0Regs, hBit2CD, hPh2CD,
      hMem2CD, hMemOutCD, hqCD, htCD, hFrCD⟩ :=
      flatAdvHaltCode_exec_halt (spec := spec_out) (maxTime := maxTime) G_geom
        (fun _ _ => reg_ne_of_val (by fspc1c_val)) (fun _ _ => reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))
        (by have := G_geom.pow_eq; omega) C.hProgR1Halt snap₂' c_ex hGEx hpcEx hAPtrLt
        (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega)
        hMem2Ex (by clear * - hTimeEx; dsimp [tResFin] at hTimeEx; omega)
    rw [show unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = outFin by
      rw [hALEx]; exact hUnpEx] at hLoadCD hBit2CD
    rw [eAH]
    refine C.execChDone qFuel₁'' rem₁' tR2' qP2' wP2' cap0' snap₂' (decodeOrDefault false outFin) c₀_cd
      (by omega) hInvPre' hFitsS2' hLoadCD c_cd hGCD (hpcCD.trans C.hUCDPC)
      ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans hC0Ex)
      ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans hC1Ex)
      ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans ((hFrEx _ (flatCliR1RegFrame_flatCtrl 5)).trans hBk1))
      ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans ((hFrEx _ (flatCliR1RegFrame_flatCtrl 6)).trans hBk2))
      ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans ((hFrEx _ (flatCliR1RegFrame_flatCtrl 9)).trans hF2P))
      ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans ((hFrEx _ (flatCliR1RegFrame_flatCtrl 2)).trans hP0))
      hBit2CD hPh2CD
      (fun i => ((hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans (hR2Ex i)).trans (congrFun hC0Regs.symm i))
      hMem2CD
      (fun a h1 h2 => (hMemOutCD a (Or.inr (by omega))).trans ((hMemFrEx a (Or.inr (Or.inr (Or.inl ⟨h1, by unfold hubBuf1Addr; omega⟩)))).trans (hZeroHiMem a h1 h2)))
      (fun i h1 h2 => (hFrCD _ (reg_not_mem_of_val (by fspc1c_val))).trans ((hFrEx (fR i) (flatCliR1RegFrame_fR C.hd i h1 h2)).trans (hZeroHiFR i h1 h2)))
      (flatCli_t28_congr hT28 fun j _ =>
        (hMemOutCD _ (Or.inr (by unfold topSlot28 slotBase; omega))).trans
          (hMemFrEx _ (Or.inr (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega))))))
      (by clear * - hqCD hQEx hQ hqP1_u hqP2'; omega)
      (by clear * - htCD hTimeEx; dsimp [tResFin] at hTimeEx; omega)

set_option maxHeartbeats 2800000 in
set_option linter.unusedSimpArgs false in
/-- Stage-1 adversary execution loop (`p_A` in Bank `0`, `R₁.{handleP,finishP}` in Bank `1`,
`R₂.{handlePreP,chDoneP}` in Bank `2`). -/
private theorem Cli1CCtx.execAdvLoop
    (C : Cli1CCtx inBitLen depth nextPC saveTopSlot28 E S Rel_final postReserve extraSubTime extraSubQ x K_next cap1)
    (advBasePC advQBridgePC uR1HandlePC advQRetPC advHaltPC uR1FinPC : ℕ)
    (hUHandlePC : advQBridgePC + 56 = uR1HandlePC)
    (hUFinPC : advHaltPC + 12 = uR1FinPC)
    (hR1Disp1 : r1DispPCs[1]'(by have := E.hR1DispLen; omega) = relocCallDispPC2 uR1HandlePC R₁.handleP)
    (hR1Disp2 : r1DispPCs[2]'(by have := E.hR1DispLen; omega) = relocCallDispPC2 uR1FinPC R₁.finishP)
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
      (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r)
      (c_L : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      qP1 ≤ Q_P1_tot → qP2 ≤ Q_P2_tot →
      RAMDataFits w c_A.data → RAMDataFits w snap₁.data → RAMDataFits w snap₂.data →
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFuelA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      InvPre qFuel₁' rem₁ tR2 qP2 wP2 snap₂ →
      Fits w qFuelA' → Fits w qFuel₁' →
      GlobalStateInv w c_L →
      c_L.pc = advBasePC + c_A.pc →
      c_L.data.regs (capReg 0) = cap0 → c_L.data.regs (capReg 1) = cap1 →
      c_L.data.regs fcBank1 = bankSz w → c_L.data.regs fcBank2 = 2 * bankSz w →
      c_L.data.regs fcFuel1A = qFuelA' → c_L.data.regs fcFuel1P = qFuel₁' →
      c_L.data.regs fcFuel2P = qFuel₂ → c_L.data.regs fcPaused = 0 →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < bankSz w, c_L.data.mem u = c_A.data.mem u) →
      (∀ i : Fin R₁.r, c_L.data.regs (embFlatR1 hr₁ i) = snap₁.data.regs i) →
      (∀ u < bankSz w, c_L.data.mem (bankSz w + u) = snap₁.data.mem u) →
      (∀ i : Fin R₂.r, c_L.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i) →
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap₂.data.mem u) →
      (∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_L.data.mem a = 0) →
      (∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_L.data.regs (fR i) = 0) →
      (saveTopSlot28 = true →
        unpackWords w c_L.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_L.queries + qP1 + qP2 ≤ Q_P1_tot + Q_P2_tot →
      c_L.time + flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
        (flatCliResumeOverhead n_1 nAns_1 R₁ + 16600 + 42 * n_A + 11 * (nChMax / w) +
          extraSubTime + postReserve) ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
          (fun o _ => K_next o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
              ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
              fuelA c_A qFuelA' snap₁ qFuel₁' snap₂)) ()) := by
  let G_geom := E.G_geom
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hB2 : 2 ≤ bankSz w :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega))
  have hDispAdvProg := progAt_advDisp_of_compileAdvUnit hProgAdv
  let σ := ℕ × ℕ × (Fin K₁ → ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × RAMSnapshot R₁.r × RAMSnapshot R₂.r
  let ExtraInv : σ → (Fin K₀ → ℕ) → ℕ → ℕ → RAMCfg r_A →
      RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun ⟨qFA, qF1, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂⟩ rem₀ cap0 cap1' c_A c_L =>
      qP1 ≤ Q_P1_tot ∧ qP2 ≤ Q_P2_tot ∧
      RAMDataFits w snap₁.data ∧ RAMDataFits w snap₂.data ∧
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ ∧ InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ ∧
      Fits w qFA ∧ Fits w qF1 ∧
      c_L.data.regs (capReg 0) = cap0 ∧ c_L.data.regs (capReg 1) = cap1' ∧ cap1' = cap1 ∧
      c_L.data.regs fcBank1 = bankSz w ∧ c_L.data.regs fcBank2 = 2 * bankSz w ∧
      c_L.data.regs fcFuel1A = qFA ∧ c_L.data.regs fcFuel1P = qF1 ∧
      c_L.data.regs fcFuel2P = qFuel₂ ∧ c_L.data.regs fcPaused = 0 ∧
      (∀ i : Fin R₁.r, c_L.data.regs (embFlatR1 hr₁ i) = snap₁.data.regs i) ∧
      (∀ u < bankSz w, c_L.data.mem (bankSz w + u) = snap₁.data.mem u) ∧
      (∀ i : Fin R₂.r, c_L.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i) ∧
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap₂.data.mem u) ∧
      (∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_L.data.mem a = 0) ∧
      (∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_L.data.regs (fR i) = 0) ∧
      (saveTopSlot28 = true →
        unpackWords w c_L.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) ∧
      c_L.queries + qP1 + qP2 ≤ Q_P1_tot + Q_P2_tot ∧
      c_L.time + flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tR1 qP1 qG1 wP1 tR2 qP2 Q_G2_tot wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
        (flatCliResumeOverhead n_1 nAns_1 R₁ + 16600 + 42 * n_A + 11 * (nChMax / w) +
          extraSubTime + postReserve) ≤ maxTime
  let RHS : ℕ → RAMCfg r_A → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
    fun fuelA c_A ⟨qFA, qF1, _, _, _, _, _, _, _, _, snap₁, snap₂⟩ =>
      foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
        (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
            ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
            fuelA c_A qFA snap₁ qF1 snap₂)) ()
  have hRunFin : ∀ {qFA qF1 : ℕ} {rem₀ : Fin K₀ → ℕ} {rem₁ : Fin K₁ → ℕ}
      {tR1 qP1 qG1 wP1 tR2 qP2 wP2 cap0 : ℕ} {b : Bool}
      {snap₁ : RAMSnapshot R₁.r} {c₀_fin : RAMCfg R₁.r} {snap₂ : RAMSnapshot R₂.r}
      {c_prev c_fin : RAMCfg (linkRegs rChain (flatRShift + r_A))},
      qP1 ≤ Q_P1_tot → qP2 ≤ Q_P2_tot → InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      InvPre qF1 rem₁ tR2 qP2 wP2 snap₂ → RAMDataFits w snap₁.data → RAMDataFits w snap₂.data →
      Fits w qF1 → ramLoad w snap₁ [b] = some c₀_fin → GlobalStateInv w c_fin →
      c_fin.pc = advHaltPC + 12 → c_fin.data.regs fcR1SavePh = 2 →
      c_prev.data.regs (capReg 0) = cap0 → c_prev.data.regs (capReg 1) = cap1 →
      c_prev.data.regs fcBank1 = bankSz w → c_prev.data.regs fcBank2 = 2 * bankSz w →
      c_prev.data.regs fcFuel1P = qF1 → c_prev.data.regs fcFuel2P = qFuel₂ → c_prev.data.regs fcPaused = 0 →
      (∀ i : Fin R₁.r, c_prev.data.regs (embFlatR1 hr₁ i) = snap₁.data.regs i) →
      (∀ i : Fin R₂.r, c_prev.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i) →
      (∀ u < bankSz w, c_prev.data.mem (2 * bankSz w + u) = snap₂.data.mem u) →
      (∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_prev.data.mem a = 0) →
      (∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_prev.data.regs (fR i) = 0) →
      (saveTopSlot28 = true → unpackWords w c_prev.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c₀_fin.data.regs = snap₁.data.regs →
      (∀ u < bankSz w, c_fin.data.mem (bankSz w + u) = c₀_fin.data.mem u) →
      (∀ a, a < bankSz w ∨ bankSz w + 2 ≤ a → c_fin.data.mem a = c_prev.data.mem a) →
      (∀ rg ∉ ([fcBit1, regBank, regTmp1, fcR1SavePh] : List _), c_fin.data.regs rg = c_prev.data.regs rg) →
      c_fin.queries + qP1 + qP2 ≤ Q_P1_tot + Q_P2_tot →
      c_fin.time + (2 * tR1 + flatCliPrimStepCost1 callerBase R₁ * qP1 +
          flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1 + 12 * wP1) +
        (2 * tR2 + flatCliPrimStepCost2 callerBase R₂ * qP2 + 12 * wP2) +
        (flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + flatCliResumeOverhead n_1 nAns_1 R₁ +
          16520 + 11 * (nChMax / w) + extraSubTime + postReserve) ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_fin))
        (foldSub HE.simMPrim (fun _ _ _ => K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
          (fun o _ => K_next o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (flatCliStage1FinRun (G₀ := G₀) (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁ R₂
              (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx b snap₁ qF1 snap₂)) ()) := by
    intro qFA qF1 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 cap0 b snap₁ c₀_fin snap₂ c_prev c_fin
      hqP1 hqP2 hIR1 hIP hFS1 hFS2 hFF1 hLoad hGF hpcF hPhF hC0P hC1P hB1P hB2P hF1P hF2P hP0P
      hR1P hR2P hM2P hZMP hZFP hT28P hRegs hMem1 hMemOut hFrF hQF hTF
    exact C.execFinRun uR1FinPC hR1Disp2 hProgR1Fin qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF1 tR2 qP2 wP2
      cap0 snap₁ snap₂ b c₀_fin hqP1 hqP2 hIR1 hIP hFS1 hFS2 hFF1 hLoad c_fin hGF (hpcF.trans hUFinPC)
      ((hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans hC0P)
      ((hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans hC1P)
      ((hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans hB1P)
      ((hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans hB2P)
      ((hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans hF1P)
      ((hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans hF2P)
      ((hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans hP0P) hPhF
      (fun i => ((hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans (hR1P i)).trans (congrFun hRegs.symm i))
      hMem1 (fun i => (hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans (hR2P i))
      (fun u hu => (hMemOut _ (Or.inr (by omega))).trans (hM2P u hu))
      (fun a h1 h2 => (hMemOut a (Or.inr (by omega))).trans (hZMP a h1 h2))
      (fun i h1 h2 => (hFrF _ (reg_not_mem_of_val (by fspc1c_val))).trans (hZFP i h1 h2))
      (flatCli_t28_congr hT28P fun j _ => hMemOut _ (Or.inr (by unfold topSlot28 slotBase; omega))) hQF hTF
  intro fuelA qFuelA' qFuel₁' rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 cap0 c_A snap₁ snap₂ c_L
    hqP1Le hqP2Le hFitsA hFitsS1 hFitsS2 hHaltsA hCanonA hKindA hInvR1 hInvPre hFitFA hFitF1
    hGL hpcL hC0L hC1L hBk1L hBk2L hFAL hF1L hF2L hP0L hAdvRegs hMem0 hR1Regs hMem1 hR2Regs hMem2
    hZeroHiMem hZeroHiFR hT28 hQL hTimeL
  refine flatAdvLoop_exec_gen (G := G₀) (spec_out := spec_out) (ansOut := ansOut) (clsP := clsP)
    (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (ans_A := ans_A) (maxTime := maxTime)
    (advLim := bankSz w) (kindOf := kindOf0) G_geom (by omega) S.hLawG0 S.hASitesFit S.hGameQ0Pos
    hProgAdv Rel_final ExtraInv RHS
    (fun hE _ _ _ => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatCliRemTime at hT; omega)
    (fun hE _ => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatCliRemTime at hT; omega)
    (fun hE => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatCliRemTime at hT; omega)
    (fun hE => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatCliRemTime at hT; omega)
    (fun {s rem₀ cap0 cap1' c_A c_A' c_L c_L'} hE htA' hTA' hqA' hFrL' hMemOut' hqL' htL' => by
      rcases s with ⟨qFA, qF1, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂⟩
      rcases hE with ⟨hqP1, hqP2, hFS1, hFS2, hIR1, hIP, hFFA, hFF1, hC0, hC1, hC1Eq, hB1, hB2, hFA, hF1, hF2, hP0,
        hR1, hM1, hR2, hM2, hZMem, hZFR, hT28, hQL, hTL⟩
      refine ⟨hqP1, hqP2, hFS1, hFS2, hIR1, hIP, hFFA, hFF1,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans hC0,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans hC1, hC1Eq,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans hB1,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans hB2,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans hFA,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans hF1,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans hF2,
        (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans hP0,
        fun i => (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans (hR1 i),
        fun u hu => (hMemOut' _ (by omega)).trans (hM1 u hu),
        fun i => (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans (hR2 i),
        fun u hu => (hMemOut' _ (by omega)).trans (hM2 u hu),
        fun a h1 h2 => (hMemOut' a (by omega)).trans (hZMem a h1 h2),
        fun i h1 h2 => (hFrL' _ (fun _ => reg_ne_of_val (by fspc1c_val))).trans (hZFR i h1 h2),
        flatCli_t28_congr hT28 fun j _ => hMemOut' _ (by unfold topSlot28 slotBase; omega),
        by rw [hqL']; exact hQL, by unfold flatCliRemTime at hTL ⊢; rw [hqA']; omega⟩)
    (fun {f c_A c_A' s} hNoQ hSW => by
      rcases s with ⟨qFA, qF1, _, _, _, _, _, _, _, _, snap₁, snap₂⟩
      have hSW2 := ramStepWithin_det_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      dsimp only [RHS]; congr 1; congr 1; conv_lhs => unfold flatCliStage1AdvLoop
      split
      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
      · rw [hSW2, pure_bind])
    (fun {f c_A s bnd c_A_next d rs} hpR hBnd hSW => by
      rcases s with ⟨qFA, qF1, _, _, _, _, _, _, _, _, snap₁, snap₂⟩
      have hNoQ : ∀ ptr len o ol, p_A[c_A.pc]? ≠ some (.query ptr len o ol) := fun ptr len o ol hpQ => by rw [hpR] at hpQ; cases hpQ
      have hSW2 := ramStepWithin_rand_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      have hLoopEq : flatCliStage1AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
          ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
          (f + 1) c_A qFA snap₁ qF1 snap₂ =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl bnd) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (bnd + 1))) >>=
            fun v => flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
              ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
              f (c_A_next v) qFA snap₁ qF1 snap₂) := by
        conv_lhs => unfold flatCliStage1AdvLoop
        split
        · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
        · rw [hSW2, bind_assoc]; exact bind_congr fun v => by rw [pure_bind]
      dsimp only [RHS]; rw [hLoopEq, simulateQ_bind]; simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]; rfl)
    ?_ ?_ fuelA (qFuelA', qFuel₁', rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂)
    rem₀ cap0 cap1 c_A c_L hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0
    ⟨hqP1Le, hqP2Le, hFitsS1, hFitsS2, hInvR1, hInvPre, hFitFA, hFitF1, hC0L, hC1L, rfl,
     hBk1L, hBk2L, hFAL, hF1L, hF2L, hP0L, hR1Regs, hMem1, hR2Regs, hMem2, hZeroHiMem,
     hZeroHiFR, hT28, hQL, hTimeL⟩
  · intro f s rem₀ cap0 cap1' c_A c_L c_h ptr len outBits c_A' _ hE _ hGH _ _ hpH hSW _ hUnpEq
      hpcH hmemH hqH htH _ _ hAPtrLt hFrH _ _
    rcases s with ⟨qFuelA', qFuel₁', rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂⟩
    rcases hE with ⟨hqP1Le, hqP2Le, hFitsS1, hFitsS2, hInvR1, hInvPre, _, hFitF1, hC0L, hC1L, hC1Eq,
      hBk1L, hBk2L, _, hF1L, hF2L, hP0L, hR1Regs, hMem1, hR2Regs, hMem2, hZeroHiMem, hZeroHiFR, hT28, hQL, hTimeL⟩
    rcases hC1Eq.symm with rfl
    have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
    have hLoopEq : flatCliStage1AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
        ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx (f + 1) c_A qFuelA' snap₁ qFuel₁' snap₂ =
        flatCliStage1FinRun (Pt := Pt) (ℓ := ℓ) w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
          dfltCtx (decodeOrDefault false outBits) snap₁ qFuel₁' snap₂ := by unfold flatCliStage1AdvLoop; simp [hpH, hSW2]
    obtain ⟨c₀_fin, c_fin, hLoadFin, eAH, hGFin, hpcFin, _, _, _, hC0Regs, _, hPh1Fin,
        hMem1Fin, hMemOutFin, hqFin, htFin, hFrFin⟩ :=
      flatAdvHaltCode_exec_halt (spec := spec_out) (maxTime := maxTime) G_geom
        (fun _ _ => reg_ne_of_val (by fspc1c_val)) (fun _ _ => reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))
        (by omega) hProgAdvHalt snap₁ c_h hGH hpcH hAPtrLt
        (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega)
        (fun u hu => by rw [hmemH]; exact hMem1 u hu) (by unfold flatCliRemTime at hTimeL; omega)
    rw [hUnpEq] at hLoadFin; dsimp only [RHS]; rw [eAH, hLoopEq]
    exact hRunFin hqP1Le hqP2Le hInvR1 hInvPre hFitsS1 hFitsS2 hFitF1 hLoadFin hGFin hpcFin hPh1Fin
      ((hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans hC0L)
      ((hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans hC1L)
      ((hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans hBk1L)
      ((hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans hBk2L)
      ((hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans hF1L)
      ((hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans hF2L)
      ((hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans hP0L)
      (fun i => (hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans (hR1Regs i))
      (fun i => (hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans (hR2Regs i))
      (fun u hu => by rw [hmemH]; exact hMem2 u hu) (fun a h1 h2 => by rw [hmemH]; exact hZeroHiMem a h1 h2)
      (fun i h1 h2 => (hFrH _ (reg_not_mem_of_val (by fspc1c_val))).trans (hZeroHiFR i h1 h2))
      (by rw [hmemH]; exact hT28) hC0Regs hMem1Fin hMemOutFin hFrFin
      (by rw [hqFin, hqH]; exact hQL) (by unfold flatCliRemTime at hTimeL; omega)
  · intro f ih s rem₀ cap0 cap1' c_A c_L c_q ptr0 len0 outR0 outLen0 k0 g0q remQ
      hFitsA hE _ hGQ hTA hQA hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hUnpLQ hDecQ
      hLenLeA hUnpEqG hLenEqG hRemPos0 hSrcEndQ hAnsFull hpcQ hmemQ hqQ htQ
      hAPQ hALQ hAOQ hRTQ hFrQ hAdvRegs hMem0
    rcases s with ⟨qFuelA', qFuel₁', rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, snap₁, snap₂⟩
    rcases hE with ⟨hqP1Le, hqP2Le, hFitsS1, hFitsS2, hInvR1, hInvPre, hFitFA, hFitF1, hC0L, hC1L, hC1Eq,
      hBk1L, hBk2L, hFAL, hF1L, hF2L, hP0L, hR1Regs, hMem1, hR2Regs, hMem2, hZeroHiMem, hZeroHiFR, hT28, hQL, hTimeL⟩
    rcases hC1Eq.symm with rfl
    obtain ⟨hkSite, hSiteEq⟩ := hSiteEx
    let rem₀' := Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)
    cases qFuelA' with
    | zero =>
        have hLoopEq : flatCliStage1AdvLoop (Pt := Pt) (ℓ := ℓ) w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
            ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx (f + 1) c_A 0 snap₁ qFuel₁' snap₂ =
            flatCliStage1FinRun (Pt := Pt) (ℓ := ℓ) w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
              dfltCtx false snap₁ qFuel₁' snap₂ := by unfold flatCliStage1AdvLoop; simp [hpQ, hPreT, hFitQ, hDecQ]
        obtain ⟨c_fz, eFZ, hpcFZ, hdataFZ, hqFZ, htcFZ, htFZ⟩ :=
          flatAdvQBridgeCode_exec_zero (spec := spec_out) (maxTime := maxTime) hProgQB c_q
            hpcQ hGQ.hZero ((hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans hFAL)
            (by unfold flatCliRemTime at hTimeL; omega)
        have hGFZ := globalStateInv_of_data_eq hGQ hdataFZ htcFZ
        obtain ⟨c₀_fin, c_fin, hLoadFin, eAH, hGFin, hpcFin, _, _, _, hC0Regs, _, hPh1Fin,
            hMem1Fin, hMemOutFin, hqFin, htFin, hFrFin⟩ :=
          flatAdvHaltCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) G_geom
            (fun _ _ => reg_ne_of_val (by fspc1c_val)) (fun _ _ => reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))
            (by omega) hProgAdvHalt snap₁ c_fz hGFZ hpcFZ
            (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega)
            (fun u hu => by rw [hdataFZ, hmemQ]; exact hMem1 u hu) (by unfold flatCliRemTime at hTimeL; omega)
        dsimp only [RHS]; rw [eFZ, eAH, hLoopEq]
        exact hRunFin hqP1Le hqP2Le hInvR1 hInvPre hFitsS1 hFitsS2 hFitF1 hLoadFin hGFin hpcFin hPh1Fin
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans hC0L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans hC1L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans hBk1L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans hBk2L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans hF1L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans hF2L)
          (by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans hP0L)
          (fun i => by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans (hR1Regs i))
          (fun i => by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans (hR2Regs i))
          (fun u hu => by rw [hdataFZ, hmemQ]; exact hMem2 u hu)
          (fun a h1 h2 => by rw [hdataFZ, hmemQ]; exact hZeroHiMem a h1 h2)
          (fun i h1 h2 => by rw [hdataFZ]; exact (hFrQ _ (reg_not_mem_of_val (by fspc1c_val))).trans (hZeroHiFR i h1 h2))
          (by rw [hdataFZ, hmemQ]; exact hT28) hC0Regs hMem1Fin hMemOutFin hFrFin
          (by rw [hqFin, hqFZ, hqQ]; exact hQL) (by unfold flatCliRemTime at hTimeL; omega)
    | succ qFuelA'' =>
        obtain ⟨⟨c₀_h, hLoadH, hHHandle⟩, hCHandle⟩ :=
          S.hR1Handle qFuelA'' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hInvR1 hRemPos0 (by omega)
        have hK0Find : (advQuerySitesAux 0 p_A).findIdx (fun s => s.1 == c_A.pc) = k0 :=
          advQuerySitesAux_findIdx_eq 0 p_A k0 hkSite c_A.pc ptr0 len0 outR0 outLen0 hSiteEq
        have hLoopEq : flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
            ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
            (f + 1) c_A (qFuelA'' + 1) snap₁ qFuel₁' snap₂ =
            flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.handleP
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) R₂
              (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
              (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
                pure (decodeOrDefault dfltCtx chBits,
                  .pausedHandle g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1
                    g0q c_A f qFuelA'' ptr0 len0 outR0 outLen0 k0))
              (fun snap₂' => do
                let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
                pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
              (pure (zeroPrefixCtx, .aborted))
              (fun outR1 c_R1' qFuel₁'' snap₂' =>
                let ans₀ := ws₁.game.decR g0q outR1
                let bits := BitCodec.encode (⟨g0q, ans₀⟩ : Σ q', G₀.Range q')
                let ws := packBits w bits
                let c_A' : RAMCfg r_A :=
                  { pc := c_A.pc + 1
                    data := ⟨Function.update c_A.data.regs outLen0 bits.length,
                             writeWords c_A.data.mem (c_A.data.regs outR0) ws⟩
                    time := c_A.time + 1 + wordsFor w (c_A.data.regs len0) + ws.length
                    queries := c_A.queries + 1
                    touched := c_A.touched ∪
                      Finset.Ico (c_A.data.regs ptr0) (c_A.data.regs ptr0 + wordsFor w (c_A.data.regs len0)) ∪
                      Finset.Ico (c_A.data.regs outR0) (c_A.data.regs outR0 + ws.length) }
                if Fits w bits.length ∧ Fits w (c_A.data.regs outR0 + ws.length) then
                  if c_A'.time ≤ T_A then
                    flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
                      ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
                      dfltCtx f c_A' qFuelA'' ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁'' snap₂'
                  else
                    flatCliStage1FinRun w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game)
                      ws₂.game.decR dfltCtx false ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁'' snap₂'
                else
                  flatCliStage1FinRun w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game)
                    ws₂.game.decR dfltCtx false ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁'' snap₂')
              (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) c₀_h qFuel₁' snap₂ := by
          conv_lhs => unfold flatCliStage1AdvLoop
          simp only [hpQ, hPreT, hFitQ, hDecQ, hLoadH, hK0Find, ↓reduceIte]
        have hQLenSlot : wordsFor w (c_A.data.regs len0) ≤ slotWords :=
          (wordsFor_mono w (n₂ := n_A + nAns_A + 1) (by omega)).trans S.hSlotQA
        have hFitFA' : Fits w qFuelA'' := by unfold Fits at hFitFA ⊢; omega
        obtain ⟨c_br, eBr, hGBr, hpcBr, hFABr, hSOBr, hSRBr, hSLBr, hPh1Br, hRegsC0H, hMem1Br, hMemBrOut1S0,
            hSlot0Br, hqBr, htBr, hFrBrCtrl, hFrBrCap, hFrBrR1, hFrBrR2, hFrBrAdv, hFrBrFR⟩ :=
          flatAdvQBridge_exec_pos_clean (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (_outLen := outLen0)
            (fuel := qFuelA'') (advEnd := bankSz w) (fuelIdx := 7) (phIdx := 16)
            (hFuelIdx := by decide) (hPhIdx := by decide) G_geom (by omega)
            (by decide) (by decide) (by decide) (by omega) hProgQB hLoadH hGQ hpcQ hmemQ
            hAPQ hALQ hAOQ hRTQ hFrQ hUnpLQ hUnpEqG hLenEqG hFAL hFitFA'
            (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega)
            hSrcEndQ hQLenSlot (by have := wordsFor_mono w hLenLeA; have := S.hBankQA; omega)
            (by have hF := S.hFitQA; unfold Fits at hF ⊢; omega) hMem1
            (by unfold flatCliRemTime at hTimeL; omega)
        dsimp only [RHS]; rw [eBr, hLoopEq]
        let tResH := flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot +
          (T_A - c_A.time) + flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) +
          flatCliResumeOverhead n_1 nAns_1 R₁ + 16530 + 11 * (nChMax / w) + extraSubTime + postReserve
        have hBrC : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([7, 10, 11, 12, 16] : List ℕ) := by decide),
            c_br.data.regs (flatCtrl ci hci) = c_L.data.regs (flatCtrl ci hci) := fun ci hci hNot => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
          rcases hNot with ⟨_, _, _, _, _⟩; exact hFrBrCtrl ci hci ‹_› ‹_› ‹_› ‹_› ‹_›
        have hZeroHiBr : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_br.data.mem a = 0 := fun a h1 h2 =>
          (hMemBrOut1S0 a (Or.inr (Or.inr (by have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); omega)))).trans (hZeroHiMem a h1 h2)
        have hT28Br : saveTopSlot28 = true → unpackWords w c_br.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x :=
          flatCli_t28_congr hT28 fun j _ =>
            hMemBrOut1S0 _ (Or.inr (Or.inr (by have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); unfold topSlot28 slotBase; omega)))
        refine E.exec (qG_max := qG_step g0q) (g1KindStep g0q) ⟨1, by decide⟩ uR1HandlePC advQRetPC
          R₁.handleP hR1Disp1 S.hR1HandleSitesFit (flatCliDispR1_ge_handle R₁) hProgR1Handle
          tResH (by dsimp [tResH]; omega)
          Rel_final (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)) K_next _ _ _ _
          (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
          (S.hInvW.1 _ _ _ _ _ _ _ _ hInvR1) (S.hInvW.2.1 _ _ _ _ _ _ hInvPre)
          snap₁ (BitCodec.encode g0q) c₀_h hLoadH hFitsS1 hHHandle (hCHandle c₀_h hLoadH)
          qFuel₁' rem₁ snap₂ (S.hR1HandleKindBound qFuelA'' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hInvR1 hRemPos0 (by omega))
          hInvPre hFitsS2 hFitF1 cap0 cap1 c_br hGBr (hpcBr.trans hUHandlePC)
          ((hFrBrCap 0).trans hC0L) ((hFrBrCap 1).trans hC1L)
          ((hBrC 5).trans hBk1L) ((hBrC 6).trans hBk2L) ((hBrC 8).trans hF1L) hPh1Br
          (fun i => ((hFrBrR1 hr₁ i).trans (hR1Regs i)).trans (congrFun hRegsC0H.symm i)) hMem1Br
          (fun i => (hFrBrR2 hr₂ i).trans (hR2Regs i))
          (fun u hu => (hMemBrOut1S0 _ (Or.inr (Or.inl ⟨by omega, by have := flatSlot_ge_three_bank w slotWords 0; omega⟩))).trans (hMem2 u hu))
          (by unfold flatCliRemTime at hTimeL; dsimp [tResH]
              clear * - htBr htQ hTimeL hLenLeA; omega) ?_ ?_ ?_ ?_
        · -- hOnPause → `pausedHandle`
          intro g1q chBits ctx remCtx snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
            rem₁' qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' c_pe
            hChLen hDecCtx htR1_u hqP1_u hqG1_u hwP1_u htR2' hqP2' hwP2'
            hInvPaused hFitsS2' hFitsR1 hPausedR1 hSite1 hpQ1 hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1
            hGPe hpcPe hC0Pe hC1Pe hP1Pe hSOPe hSRPe hSLPe hAPPe hALPe hUnpCh hUnpS2
            hR1Pe hMem1Pe hR2Pe hMem2Pe hFrPe hMemFrPe hQPe hTimePe
          have hVal : FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A
              n_A ans_A p_A kindOf0 R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot
              InvR1 InvPaused g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A f qFuelA''
              ptr0 len0 outR0 outLen0 rem₀' rem₁' (tR1 - c_R1.time) (qP1 - qP1_u)
              (qG1 - (qG1_u + 1)) (wP1 - wP1_u) tR2' qP2' wP2' :=
            ⟨by omega, by omega, hInvPaused, hAnsFull, tR1, qP1, qG1, wP1, qP1_u, qG1_u, wP1_u, rem₁,
              htR1_u, rfl, by omega, hqP1Le, by omega, by omega, hPausedR1⟩
          let o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r :=
            (ctx, .pausedHandle g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A f qFuelA'' ptr0 len0 outR0 outLen0 k0)
          have hMinCost := flatCliMinCost_pausedHandle_le (Pt := Pt) (ℓ := ℓ) (w := w) (callerBase := callerBase)
            (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (p_A := p_A)
            (kindOf0 := kindOf0) (counts0 := counts0) (R₁ := R₁) (ws₁ := ws₁) (qFuelA := qFuelA)
            (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
            (n_1 := n_1) (nAns_1 := nAns_1) (ansG1 := ansG1) (kindOf1 := kindOf1) (counts1 := counts1)
            (qG_init := qG_init) (g1KindInit := g1KindInit) (qG_step := qG_step) (g1KindStep := g1KindStep)
            (qG_fin := qG_fin) (g1KindFin := g1KindFin) (R₂ := R₂) (Q_P2_tot := Q_P2_tot)
            (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess)
            (InvR1 := InvR1) (InvPaused := InvPaused) (InvDone := InvDone) (ctx := ctx) (k1 := k1) (k0 := k0) hVal
          exact C.execPaused o rfl hDecCtx hPausedR1 hFitsS2' hFitsR1 hSite1 hpQ1
            hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1 hGPe hpcPe hC0Pe hC1Pe hP1Pe hPh1Br
            hSOPe hSRPe hSLPe hAPPe hUnpCh hUnpS2 hR1Pe hMem1Pe hR2Pe hMem2Pe hFrPe hMemFrPe
            hZeroHiBr (fun i h1 h2 => (hFrBrFR i).trans (hZeroHiFR i h1 h2)) hT28Br
            (by clear * - hQPe hqBr hqQ hQL hqP1_u hqP2'; omega)
            (by unfold flatCliRemTime at hMinCost; dsimp only [o, tResH] at hMinCost hTimePe ⊢; clear * - hMinCost hTimePe; omega)
            fun c_nxt hFrCtrlP hMemNxtOut hFrNxt hBase =>
              ⟨(hFrCtrlP 5 (by decide) (by decide)).trans ((hBrC 5).trans hBk1L),
               (hFrCtrlP 6 (by decide) (by decide)).trans ((hBrC 6).trans hBk2L),
               (hFrCtrlP 9 (by decide) (by decide)).trans ((hBrC 9).trans hF2L),
               (hFrCtrlP 7 (by decide) (by decide)).trans hFABr, hFitFA', hBase,
               fun j => (hFrNxt (fAAdv j) (by simp [fAAdv_ne_sysReg])).trans
                 ((hFrPe (fAAdv j) (flatCliR1RegFrame_fAAdv j) (flatCtrl_ne_fAAdv 2 (by decide) j).symm).trans
                   ((hFrBrAdv j).trans (hAdvRegs j))),
               fun u hu => (hMemNxtOut u (by omega)).trans
                 ((hMemFrPe u (Or.inl hu)).trans ((hMemBrOut1S0 u (Or.inl hu)).trans (hMem0 u hu))),
               (hFrCtrlP 10 (by decide) (by decide)).trans hSOBr,
               (hFrCtrlP 11 (by decide) (by decide)).trans hSRBr,
               (hFrCtrlP 12 (by decide) (by decide)).trans hSLBr,
               by rw [← hSlot0Br]; refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len0) fun j hj => ?_
                  have hS0Ge := flatSlot_ge_three_bank w slotWords 0
                  have hS0End := flatSlot_end_le_four_bank G_geom (s := 0) (by decide)
                  exact (hMemNxtOut _ (by omega)).trans (hMemFrPe _ (Or.inr (Or.inl ⟨by omega, by unfold flatSlot; omega⟩))),
               hFitsA, ⟨hkSite, hSiteEq⟩, hpQ, hLenEqG, hLenEqG ▸ hLenLeA, hPreT, hQA1, hFitQ, hIcoQ,
               ⟨rem₀', rem₁', tR1 - c_R1.time, qP1 - qP1_u, qG1 - (qG1_u + 1), wP1 - wP1_u, tR2', qP2', wP2', hVal⟩⟩
        · -- hOnFuelZero
          intro snap₂' rem₁' qP1_u tR2' qP2' wP2' cap0' c_fz hqP1_u htR2' hqP2' hwP2' hInvPre' hFitsS2'
            hGFz hpcFz hC0Fz hC1Fz hR2Fz hMem2Fz hFrFz hMemFrFz hQFz hTimeFz
          exact C.execR1FuelZero (by omega) hInvPre' hFitsS2' hGFz hpcFz hC0Fz hC1Fz hR2Fz hMem2Fz hFrFz hMemFrFz
            ((hBrC 5).trans hBk1L) ((hBrC 6).trans hBk2L) ((hBrC 9).trans hF2L) ((hBrC 2).trans hP0L)
            hZeroHiBr (fun i h1 h2 => (hFrBrFR i).trans (hZeroHiFR i h1 h2)) hT28Br
            (by clear * - hQFz hqBr hqQ hQL hqP1_u hqP2'; omega)
            (by clear * - hTimeFz; dsimp [tResH] at hTimeFz; omega)
        · -- hOnAbort
          intro qP1_u qP2_u cap0' c_ab hqP1_u hqP2_u hGAb hpcAb hC0Ab hC1Ab hFrAb hMemFrAb hQAb hTimeAb
          exact C.execR1Abort hGAb hpcAb hC0Ab hC1Ab hFrAb hMemFrAb
            ((hBrC 5).trans hBk1L) ((hBrC 6).trans hBk2L) ((hBrC 9).trans hF2L)
            hZeroHiBr (fun i h1 h2 => (hFrBrFR i).trans (hZeroHiFR i h1 h2)) hT28Br
            (by clear * - hQAb hqBr hqQ hQL hqP1_u hqP2_u; omega)
            (by clear * - hTimeAb; dsimp [tResH] at hTimeAb; omega)
        · -- hOnHalt → `flatAdvQRet_disp_exec` → `ih`!
          intro outR1 c_R1' qFuel₁'' snap₂' rem₁' tU1 qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' c_ex
            hPostH hFitsR1' hFitsS2' htU1 hqP1_u hqG1_u _ hwP1_u htR2' hqP2' hwP2' hF1Le hDec1 hInvPre'
            hGEx hpcEx hC0Ex hC1Ex hF1Ex hALEx hAPGeEx hAPEndEx hUnpEx hR1Ex hMem1Ex hR2Ex hMem2Ex
            hFrEx hMemFrEx hQEx hTimeEx
          obtain ⟨_, _, _, _, _, hRespLen, hPairEnc, hInvR1Next⟩ := hPostH
          have hRespLenMax : outR1.length ≤ nAns_A := le_trans hRespLen (S.hAnsALe g0q)
          have hShort0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q outR1) :=
            shortAnsAt_of_pair_encode_append hRespLen hPairEnc
          obtain ⟨hFitB0, hFitOut0, hTA', hOutIco0, hHaltsA', hCanonA', hKindA'⟩ := hAnsFull (ws₁.game.decR g0q outR1) hShort0
          have hMulQA : flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) =
              flatCliAdvQCost n_A nAns_A p_A + flatCliAdvQCost n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) := by
            have hEq : Q_A - c_A.queries = 1 + (Q_A - (c_A.queries + 1)) := by omega
            rw [hEq, Nat.mul_add, Nat.mul_one]
          have hAdvQCostDef : flatCliAdvQCost n_A nAns_A p_A =
              100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
          obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, hqN, htN⟩ :=
            flatAdvQRet_disp_exec (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (advEnd := bankSz w)
              G_geom (by omega) S.hASitesFit hProgQR hDispAdvProg hFitsA hkSite hSiteEq hPairEnc hFitB0 hOutIco0
              (S.hGameQ0Pos g0q) hGEx hpcEx
              ((hFrEx fcAdvSaveOut (flatCliR1RegFrame_flatCtrl 10)).trans hSOBr)
              ((hFrEx fcAdvSaveRet (flatCliR1RegFrame_flatCtrl 11)).trans hSRBr)
              ((hFrEx fcAdvSaveQLen (flatCliR1RegFrame_flatCtrl 12)).trans (hSLBr.trans hLenEqG))
              hALEx (hLenEqG ▸ hQLenSlot) hAPGeEx (by omega)
              (by rw [← hLenEqG, ← hSlot0Br]
                  refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len0) fun j hj => ?_
                  have hS0Ge := flatSlot_ge_three_bank w slotWords 0
                  exact hMemFrEx _ (Or.inr (Or.inl ⟨by omega, by unfold flatSlot; omega⟩)))
              hUnpEx
              (fun j => (hFrEx (fAAdv j) (flatCliR1RegFrame_fAAdv j)).trans ((hFrBrAdv j).trans (hAdvRegs j)))
              (fun u hu => (hMemFrEx u (Or.inl hu)).trans ((hMemBrOut1S0 u (Or.inl hu)).trans (hMem0 u hu)))
              (by dsimp [tResH] at hTimeEx; clear * - hTimeEx hMulQA hAdvQCostDef hLenLeA hLenEqG hRespLenMax; omega)
          rw [eRet]; dsimp only; simp only [hFitB0, hFitOut0, and_self, hTA', ↓reduceIte]
          have hFrCtrlC : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([0, 1, 8, 13, 14, 15, 20] : List ℕ) := by decide),
              c_next.data.regs (flatCtrl ci hci) = c_br.data.regs (flatCtrl ci hci) := fun ci hci hNot =>
            (hFrN _ (by simp [flatCtrl_ne_sys, flatCtrl_ne_fAAdv])).trans
              (hFrEx _ (flatCliR1RegFrame_flatCtrl ci hci hNot))
          exact ih (qFuelA'', qFuel₁'', rem₁', tR1 - tU1, qP1 - qP1_u, qG1 - qG1_u, wP1 - wP1_u,
            tR2', qP2', wP2', ⟨c_R1'.data, c_R1'.touched⟩, snap₂') rem₀' cap0' cap1 _ c_next
            hFitsA' hHaltsA' hCanonA' hKindA' hGN hpcN hAdvN hMem0N
            ⟨by omega, by omega, hFitsR1', hFitsS2', hInvR1Next rem₁' hDec1, hInvPre', hFitFA',
             by unfold Fits at hFitF1 ⊢; omega,
             (hFrN (capReg 0) (by simp [capReg_ne_sys, (fAAdv_ne_capReg _ _).symm])).trans hC0Ex,
             (hFrN (capReg 1) (by simp [capReg_ne_sys, (fAAdv_ne_capReg _ _).symm])).trans hC1Ex, rfl,
             (hFrCtrlC 5).trans ((hBrC 5).trans hBk1L), (hFrCtrlC 6).trans ((hBrC 6).trans hBk2L),
             (hFrCtrlC 7).trans hFABr,
             (hFrN fcFuel1P (by simp [fcFuel1P, flatCtrl_ne_sys, flatCtrl_ne_fAAdv])).trans hF1Ex,
             (hFrCtrlC 9).trans ((hBrC 9).trans hF2L), (hFrCtrlC 2).trans ((hBrC 2).trans hP0L),
             fun i => (hFrN (embFlatR1 hr₁ i) (by simp [embFlatR1_ne_sys, embFlatR1_ne_fAAdv])).trans (hR1Ex i),
             fun u hu => (hMemNOut0 _ (by omega)).trans (hMem1Ex u hu),
             fun i => (hFrN (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys, embFlatR2_ne_fAAdv])).trans (hR2Ex i),
             fun u hu => (hMemNOut0 _ (by omega)).trans (hMem2Ex u hu),
             fun a h1 h2 => (hMemNOut0 a (by omega)).trans ((hMemFrEx a (Or.inr (Or.inr (Or.inl ⟨h1, by unfold hubBuf1Addr; omega⟩)))).trans ((hMemBrOut1S0 a (Or.inr (Or.inr (by have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); omega)))).trans (hZeroHiMem a h1 h2))),
             fun i h1 h2 => (hFrN (fR i) (by simp [fAAdv, fAShift, (sysReg_ne_fR _ _ _).symm, fR_ne_fA])).trans ((hFrEx (fR i) (flatCliR1RegFrame_fR C.hd i h1 h2)).trans ((hFrBrFR i).trans (hZeroHiFR i h1 h2))),
             fun hS => by
               rw [← hT28 hS]
               exact unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j _ =>
                 (hMemNOut0 _ (by unfold topSlot28 slotBase; omega)).trans ((hMemFrEx _ (Or.inr (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega))))).trans (hMemBrOut1S0 _ (Or.inr (Or.inr (by have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); unfold topSlot28 slotBase; omega))))),
             by clear * - hqN hQEx hqBr hqQ hQL hqP1_u hqP2'; omega,
             by unfold flatCliRemTime; dsimp only [tResH] at hTA' hTimeEx htN ⊢
                clear * - hTA' hTimeEx htN hMulQA hAdvQCostDef hLenLeA hLenEqG hRespLenMax; omega⟩

end Cli1CCtxMethods

end CliStage1Priv

/-! ## §2. Full Stage-1 Execution (`flatCliProl_exec`) & Exported `TopPrologue`s -/

private theorem progAt_eq_c1c {r a b : ℕ} {p c1 c2 : RAMProgram r}
    (h : ProgAt p a c1) (h1 : a = b) (h2 : c1 = c2) : ProgAt p b c2 := h1 ▸ h2 ▸ h

local macro "cli_seg" h:ident : tactic =>
  `(tactic| (
    refine progAt_eq_c1c $h ?_ rfl
    simp only [List.length_append, List.length_cons, List.length_nil,
      flatProlPreCode_length, flatLoadEmptyCode_length,
      relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length,
      flatAdvQRetCode_length, flatAdvHaltCode_length, flatExtractCtx768Code_length,
      zeroWordsCode_length, flatR1GameQCode_length, flatPreExitCode_length,
      flatR1GameRetCode_length, flatHybCallCode_length, idxTableCode_length]
    try omega))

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
  unfold flatCliProlCode at hProg; dsimp only at hProg
  obtain ⟨hP0_28, hPR1Idx0⟩ := ProgAt.split_append hProg
  obtain ⟨hP0_27, hPR2Idx0⟩ := ProgAt.split_append hP0_28
  obtain ⟨hP0_26, hPHybBr0⟩ := ProgAt.split_append hP0_27
  obtain ⟨hP0_25, hPHyb0⟩ := ProgAt.split_append hP0_26
  obtain ⟨hP0_24, hPPrimHdr0⟩ := ProgAt.split_append hP0_25
  obtain ⟨hP0_23, hPGameRet0⟩ := ProgAt.split_append hP0_24
  obtain ⟨hP0_22, hPPreEx0⟩ := ProgAt.split_append hP0_23
  obtain ⟨hP0_21, hPAbChk0⟩ := ProgAt.split_append hP0_22
  obtain ⟨hP0_20, hPR2Pre0⟩ := ProgAt.split_append hP0_21
  obtain ⟨hP0_19, hPRouter0⟩ := ProgAt.split_append hP0_20
  obtain ⟨hP0_18, hPAbTail0⟩ := ProgAt.split_append hP0_19
  obtain ⟨hP0_17, hPAbZero0⟩ := ProgAt.split_append hP0_18
  obtain ⟨hP0_16, hPJmpNext0⟩ := ProgAt.split_append hP0_17
  obtain ⟨hP0_15, hPExt0⟩ := ProgAt.split_append hP0_16
  obtain ⟨hP0_14, hPCD0⟩ := ProgAt.split_append hP0_15
  obtain ⟨hP0_13, hPR1Halt0⟩ := ProgAt.split_append hP0_14
  obtain ⟨hP0_12, hPR1Fin0⟩ := ProgAt.split_append hP0_13
  obtain ⟨hP0_11, hPAdvHalt0⟩ := ProgAt.split_append hP0_12
  obtain ⟨hP0_10, hPQR0⟩ := ProgAt.split_append hP0_11
  obtain ⟨hP0_9, hPR1Handle0⟩ := ProgAt.split_append hP0_10
  obtain ⟨hP0_8, hPQB0⟩ := ProgAt.split_append hP0_9
  obtain ⟨hP0_7, hPAdv0⟩ := ProgAt.split_append hP0_8
  obtain ⟨hP0_6, hPLA0⟩ := ProgAt.split_append hP0_7
  obtain ⟨hP0_5, hPR1Init0⟩ := ProgAt.split_append hP0_6
  obtain ⟨hP0_4, hPLR10⟩ := ProgAt.split_append hP0_5
  obtain ⟨hP0_3, hPR2Init0⟩ := ProgAt.split_append hP0_4
  obtain ⟨hP0_2, hPLR20⟩ := ProgAt.split_append hP0_3
  obtain ⟨hPPreC, hPSetup0⟩ := ProgAt.split_append hP0_2
  intro preLen setupPC loadR2InitPC uR2InitPC loadR1InitPC uR1InitPC loadAdvPC advBasePC
    advQBridgePC uR1HandlePC advQRetPC advHaltPC uR1FinPC r1HaltPC uR2CDPC extractCtxPC
    jmpNextPC abortStage1PC r1QRouterPC uR2PrePC preAbortChkPC preExitPC r1GameRetPC
    r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC r2DispPCs r1DispPCs
  have hPAbTail : ProgAt p (abortStage1PC + 6) [.const fcPaused 2, .jump nextPC] := by cli_seg hPAbTail0
  have hPPrimHdr : ProgAt p r1PrimCallPC
      [.const fcHybOwner 0, .jump primCallPC, .const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] := by cli_seg hPPrimHdr0
  have hPHyb : ProgAt p (primCallPC + 1)
      (flatHybCallCode isCoin w afterDPC (primCallPC + 1) hybRetPC) := by cli_seg hPHyb0
  have hPHybBr : ProgAt p hybRetPC [.branch (.eq fcHybOwner regZero) r1DispIdxPC] := by cli_seg hPHybBr0
  have hPR2Idx : ProgAt p r2DispIdxPC (idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC) := by cli_seg hPR2Idx0
  have hPR1Idx : ProgAt p r1DispIdxPC (idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC) := by cli_seg hPR1Idx0
  have hPPrimHdr2 : ProgAt p r2PrimCallPC [.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] := fun i hi => by
    rcases i with _ | _ | _
    · simpa [r2PrimCallPC] using hPPrimHdr 2 (by simp)
    · simpa [r2PrimCallPC, Nat.add_assoc] using hPPrimHdr 3 (by simp)
    · simp at hi
  refine ⟨hPPreC, by cli_seg hPSetup0, by cli_seg hPLR20, by cli_seg hPR2Init0, by cli_seg hPLR10,
    by cli_seg hPR1Init0, by cli_seg hPLA0, by cli_seg hPAdv0, by cli_seg hPQB0, by cli_seg hPR1Handle0,
    by cli_seg hPQR0, by cli_seg hPAdvHalt0, by cli_seg hPR1Fin0, by cli_seg hPR1Halt0, by cli_seg hPCD0,
    by cli_seg hPExt0, (show ProgAt p jmpNextPC [.jump nextPC] by cli_seg hPJmpNext0) 0 (by simp),
    by cli_seg hPAbZero0, hPAbTail 0 (by simp), by simpa [Nat.add_assoc] using hPAbTail 1 (by simp),
    by cli_seg hPRouter0, by cli_seg hPR2Pre0,
    (show ProgAt p preAbortChkPC [.branch (.eq regALen regZero) abortStage1PC] by cli_seg hPAbChk0) 0 (by simp),
    by cli_seg hPPreEx0, by cli_seg hPGameRet0,
    fun i hi => by rcases i with _ | _ | _ <;> [simpa using hPPrimHdr 0 (by simp); simpa using hPPrimHdr 1 (by simp); simp at hi],
    progAt_append_c1c (progAt_append_c1c (progAt_append_c1c (progAt_append_c1c hPPrimHdr2
      (by simpa [primCallPC, Nat.add_assoc] using hPHyb))
      (by simpa [hybRetPC, primCallPC, flatHybCallCode_length, Nat.add_assoc] using hPHybBr))
      (by simpa [r2DispIdxPC, hybRetPC, primCallPC, flatHybCallCode_length, Nat.add_assoc] using hPR2Idx))
      (by simpa [r1DispIdxPC, r2DispIdxPC, hybRetPC, primCallPC, flatHybCallCode_length, idxTableCode_length, r2DispPCs, Nat.add_assoc] using hPR1Idx)⟩

section CliProlPub

variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt]
  {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot
    W_P1_tot n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax
    n_sess nAns_sess depth : ℕ}
  {ans_A : G₀.Domain → ℕ}
  {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}

set_option maxHeartbeats 2400000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Full Stage-1 execution (`flatCliProl_exec`), proving `TopPrologue.exec` for both `isCoin = false`
and `isCoin = true` at any `depth ≤ 8`. -/
theorem flatCliProl_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {In_top : Type} [BitCodec In_top] {inBitLen callerBase extraSubTime extraSubQ : ℕ}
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
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) = Subtype.val <$> HE.simMPrim pq)
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
      qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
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
        (K_next o)) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_prol))
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (flatCliStage1Comp liftMP w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx) >>= K_next) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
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
  let r2DispPCs := [relocCallDispPC2 uR2InitPC R₂.initP, relocCallDispPC2 uR2PrePC R₂.handlePreP,
    relocCallDispPC2 uR2CDPC R₂.chDoneP]
  let r1DispPCs := [relocCallDispPC2 uR1InitPC R₁.initP, relocCallDispPC2 uR1HandlePC R₁.handleP,
    relocCallDispPC2 uR1FinPC R₁.finishP]
  let setupPairs : List (Fin (linkRegs rChain (flatRShift + r_A)) × ℕ) :=
    [(fcBank1, bankSz w), (fcBank2, 2 * bankSz w), (fcFuel1A, qFuelA), (fcFuel1P, qFuel₁),
     (fcFuel2P, qFuel₂), (fcPaused, 0), (fcR1SavePh, 0), (fcR2SavePh, 0)]
  have hPSetup : ProgAt p setupPC (setupPairs.map fun kv => RAMInstr.const kv.1 kv.2) := hPSetup0
  have hRetEq : flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂ basePC = [primCallPC + 1 + 34] := by
    simp [flatCliProlRetTargets, primCallPC, r2PrimCallPC, r1PrimCallPC, r1GameRetPC, preExitPC,
      preAbortChkPC, uR2PrePC, r1QRouterPC, abortStage1PC, jmpNextPC, extractCtxPC, uR2CDPC, r1HaltPC,
      uR1FinPC, advHaltPC, advQRetPC, uR1HandlePC, advQBridgePC, advBasePC, loadAdvPC, uR1InitPC,
      loadR1InitPC, uR2InitPC, loadR2InitPC, setupPC, preLen]; omega
  rw [hRetEq] at H
  let E : FlatCliStage1Env G₁ T₂ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
      nChMax n_sess W_P2_tot Q_P1_tot ansG1 ansSess qPredSess ansOut mode clsP p abortPC dPC faultPC
      preRets postRets HE R₁ hr₁ R₂ hr₂ ws₂ kindOf1 r1QRouterPC uR2PrePC preAbortChkPC preExitPC
      r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
      (r1HaltPC + 6) extractCtxPC abortStage1PC r2DispPCs r1DispPCs InvPre InvPaused :=
    { G_geom := G_geom, hMode := hMode, hLawMPrim := S.hLawMPrim, hLawG1 := S.hLawG1,
      hShortNEMPrim := S.hShortNEMPrim, hShortNEG1 := S.hShortNEG1, hShortNESess := S.hShortNESess,
      hMPrimFit := S.hMPrimFit, hAnsG1Le := S.hAnsG1Le, hSlotG1 := S.hSlotG1, hSlotCh := S.hSlotCh,
      hBankG1 := S.hBankG1, hFitG1 := S.hFitG1, hFitCh := S.hFitCh,
      hPreSitesFit := S.hR2PreSitesFit, hPreDispLe := flatModelDispR_ge_pre R₂,
      hPreLen := hPreLen, hCallerFit := hFitCB, H := H,
      hR2PreEq := rfl, hPreExEq := rfl, hPrimEq := rfl, hHybEq := rfl, hR2DispEq := rfl,
      hR1DispEq := rfl, hR2DispLen := by simp [r2DispPCs], hR2Disp1 := rfl,
      hR1DispLen := by simp [r1DispPCs],
      hProgRouter := hPRouter, hProgR2Pre := hPR2Pre, hpAbChk := hpAbChk,
      hProgPreEx := hPPreEx, hProgGameRet := hPGameRet, hProgR1Prim := hPR1Prim, hProgPrim := hPPrim,
      hR2PreSpec := hR2PreSpec_of_S S }
  -- Step 1: `flatProlPreCode_exec`
  obtain ⟨c_p1, ePre, hGP1, hpcP1, hC0P1, hC1P1, hFRP1, hFAP1, hMemP1, hT28P1, hQP1, htP1⟩ :=
    flatProlPreCode_exec (spec_out := spec_out) (maxTime := maxTime) G_geom hInSlot hInBank0 hPPreC
      x hInEq hInZeroFalse c_prol hGProl hpcProl hC0Prol hC1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0
      (by unfold flatCliTotalTime flatCliStage1Fixed at hTimeProl; omega)
  -- Step 2: 8 setup `.const`s via `exec_constPairs`
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFitB1 : Fits w (bankSz w) := by unfold Fits; omega
  have hFitB2 : Fits w (2 * bankSz w) := by unfold Fits; omega
  let s8 : RAMCfg (linkRegs rChain (flatRShift + r_A)) :=
    ⟨loadR2InitPC, ⟨setupPairs.foldl (fun f kv => Function.update f kv.1 kv.2) c_p1.data.regs, c_p1.data.mem⟩,
      c_p1.time + 8, c_p1.queries, c_p1.touched⟩
  have eSetup : ramExec (spec := spec_out) w p maxTime c_p1 = ramExec w p maxTime s8 := by
    simpa [s8, setupPairs, loadR2InitPC] using exec_constPairs (spec := spec_out) (maxTime := maxTime)
      setupPairs c_p1 hPSetup hpcP1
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
  have hS8_b1 : s8.data.regs fcBank1 = bankSz w := by simp [s8, setupPairs, fcBank1, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl_ne_flatCtrl]
  have hS8_b2 : s8.data.regs fcBank2 = 2 * bankSz w := by simp [s8, setupPairs, fcBank2, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl_ne_flatCtrl]
  have hS8_fa : s8.data.regs fcFuel1A = qFuelA := by simp [s8, setupPairs, fcFuel1A, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl_ne_flatCtrl]
  have hS8_f1 : s8.data.regs fcFuel1P = qFuel₁ := by simp [s8, setupPairs, fcFuel1P, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl_ne_flatCtrl]
  have hS8_f2 : s8.data.regs fcFuel2P = qFuel₂ := by simp [s8, setupPairs, fcFuel2P, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl_ne_flatCtrl]
  have hS8_p0 : s8.data.regs fcPaused = 0 := by simp [s8, setupPairs, fcPaused, fcR1SavePh, fcR2SavePh, flatCtrl_ne_flatCtrl]
  have hS8_ph1 : s8.data.regs fcR1SavePh = 0 := by simp [s8, setupPairs, fcR1SavePh, fcR2SavePh, flatCtrl_ne_flatCtrl]
  have hS8_ph2 : s8.data.regs fcR2SavePh = 0 := by simp [s8, setupPairs, fcR2SavePh]
  have hGS8 : GlobalStateInv w s8 :=
    fsp_mkGInv_frame hGP1 hS8Fr (reg_not_mem_of_val (by fspc1c_val)) (reg_not_mem_of_val (by fspc1c_val))
      (reg_not_mem_of_val (by fspc1c_val)) (fun _ => reg_not_mem_of_val (by fspc1c_val)) hGP1.hMemFits hGP1.hTouched
  -- Step 3: `flatLoadEmptyCode (2 * bankSz w)` before `R₂.initP`
  obtain ⟨c_lr2, eLR2, hGLR2, hpcLR2, hmemLR2, hqLR2, htLR2, hFrLR2⟩ :=
    flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLR2 hFitB2 (by omega) s8 hGS8 rfl
      (by dsimp [s8]; unfold flatCliTotalTime flatCliStage1Fixed at hTimeProl; omega)
  -- Step 4: `R₂.initP` via `E.toR2Env.exec`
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
    fun ci hci => hFrLR2 _ (reg_ne_of_val (by fspc1c_val))
  let tResR2Init :=
    (2 * T_R1_tot + flatCliPrimStepCost1 callerBase R₁ * Q_P1_tot +
      flatCliR1G1StepCost w n_1 nAns_1 R₁ * Q_G1_tot + 12 * W_P1_tot) +
    flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + T_A + flatCliAdvQCost n_A nAns_A p_A * Q_A +
    flatCliResumeOverhead n_1 nAns_1 R₁ + 16800 + 42 * n_A + 11 * (nChMax / w) + extraSubTime + postReserve
  refine E.toR2Env.exec 0 (by simp [r2DispPCs]) (by decide) uR2InitPC loadR1InitPC R₂.initP rfl
    S.hR2InitSitesFit (flatModelDispR_ge_init R₂) hPR2Init (tReserve := tResR2Init) Rel_final
    (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx))
    (fun _ c₂' => kontAfterR2i ⟨c₂'.data, c₂'.touched⟩) (kontAfterR2i (RAMSnapshot.empty R₂.r))
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) le_rfl
    (RAMSnapshot.empty R₂.r) [] c₀_r2i hLoadR2i (ramDataFits_empty w R₂.r) hHR2i (hCR2i c₀_r2i hLoadR2i)
    cap0 cap1 c_lr2 hGLR2 hpcLR2
    ((hFrLR2 _ (reg_ne_of_val (by fspc1c_val))).trans ((hS8Fr _ (reg_not_mem_of_val (by fspc1c_val))).trans hC0P1))
    ((hFrLR2 _ (reg_ne_of_val (by fspc1c_val))).trans ((hS8Fr _ (reg_not_mem_of_val (by fspc1c_val))).trans hC1P1))
    ((hS8Ctrl 6 (by decide)).trans hS8_b2) ((hS8Ctrl 20 (by decide)).trans hS8_ph2)
    (fun i => (hFrLR2 _ (reg_ne_of_val (by fspc1c_val))).trans
      ((hS8Fr _ (reg_not_mem_of_val (by fspc1c_val))).trans ((hFAP1 _).trans (hRegsR2i i).symm)))
    (fun u hu => by rw [hmemLR2, hMemR2i u]; by_cases h0 : u = 0; subst h0; simp; rw [Function.update_of_ne (by omega)]; exact hMemP1 _ (by omega))
    (by dsimp only [s8] at htLR2; unfold flatCliTotalTime flatCliStage1Fixed flatCliRemTime at hTimeProl
        dsimp only [tResR2Init]
        cases saveTopSlot28 <;> simp only [↓reduceIte, Bool.false_eq_true] at htP1 hTimeProl <;> clear * - htLR2 htP1 hTimeProl <;> omega) ?_
  intro _ c₂_init tU2i qP2i wP2i cap0_1 c_ex2i hPostR2i hFitsC2i htU2i hqP2i hwP2i hGEx2i hpcEx2i
    hC0Ex2i hC1Ex2i _ _ _ _ hR2Ex2i hMem2Ex2i hFrEx2i hMemOutEx2i hQEx2i hTimeEx2i
  obtain ⟨_, _, _, _, hInvPre0⟩ := hPostR2i
  -- Step 5: `flatLoadEmptyCode (bankSz w)` before `R₁.initP`
  obtain ⟨c_lr1, eLR1, hGLR1, hpcLR1, hmemLR1, hqLR1, htLR1, hFrLR1⟩ :=
    flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLR1 hFitB1 (by omega) c_ex2i hGEx2i hpcEx2i
      (by clear * - hTimeEx2i; dsimp [tResR2Init] at hTimeEx2i; omega)
  have hFrCtrlI2 : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([0, 1] : List ℕ) := by decide),
      c_lr1.data.regs (flatCtrl ci hci) = s8.data.regs (flatCtrl ci hci) := fun ci hci hNot => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot; rcases hNot with ⟨_, _⟩
    exact (hFrLR1 _ (reg_ne_of_val (by fspc1c_val))).trans
      ((hFrEx2i _ (isHubSavedReg_flatCtrl 0 ci hci) (reg_ne_of_val (by fspc1c_val)) (fun _ => reg_ne_of_val (by fspc1c_val))
        (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))
        (fun _ => reg_ne_of_val (by fspc1c_val))).trans (hS8Ctrl ci hci))
  have hAdvLR1 : ∀ j : Fin r_A, c_lr1.data.regs (fAAdv j) = 0 := fun j =>
    (hFrLR1 _ (reg_ne_of_val (by fspc1c_val))).trans
      ((hFrEx2i _ (isHubSavedReg_fA hrChain 0 _) (reg_ne_of_val (by fspc1c_val)) (fun _ => reg_ne_of_val (by fspc1c_val))
        (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))
        (fun _ => reg_ne_of_val (by fspc1c_val))).trans
        ((hFrLR2 _ (reg_ne_of_val (by fspc1c_val))).trans ((hS8Fr _ (reg_not_mem_of_val (by fspc1c_val))).trans (hFAP1 _))))
  have hMemLR1Out2 : ∀ a, (a < 2 * bankSz w ∧ a ≠ bankSz w) ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨
      hubBuf2Addr w + bankSz w ≤ a → c_lr1.data.mem a = c_p1.data.mem a := fun a ha => by
    rw [hmemLR1, Function.update_of_ne (by rcases ha with ⟨_, h⟩ | ⟨h, _⟩ | h; exact h; omega; unfold hubBuf2Addr at h; omega),
      hMemOutEx2i a (by rcases ha with ⟨h, _⟩ | h | h; left; exact h; right; left; exact h; right; right; exact h),
      hmemLR2, Function.update_of_ne (by rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | h; omega; omega; unfold hubBuf2Addr at h; omega)]
  have hFRHiLR1 : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_lr1.data.regs (fR i) = 0 :=
    fun i h1 h2 => (hFrLR1 _ (reg_ne_of_val (by fspc1c_val))).trans
      ((hFrEx2i _ (isHubSavedReg_fR hrChain 0 i (by omega) (by omega)) (reg_ne_of_val (by fspc1c_val))
        (fun _ => reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))
        (reg_ne_of_val (by fspc1c_val)) (fun _ => reg_ne_of_val (by fspc1c_val))).trans
        ((hFrLR2 _ (reg_ne_of_val (by fspc1c_val))).trans ((hS8Fr _ (reg_not_mem_of_val (by fspc1c_val))).trans (hFRP1 i))))
  have hZeroHiLR1 : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_lr1.data.mem a = 0 := fun a h1 h2 =>
    (hMemLR1Out2 a (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))).trans (hMemP1 a h2)
  have hT28LR1 : saveTopSlot28 = true →
      unpackWords w c_lr1.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x :=
    flatCli_t28_congr hT28P1 fun j _ =>
      hMemLR1Out2 _ (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))
  let C : Cli1CCtx inBitLen depth nextPC saveTopSlot28 E S Rel_final postReserve extraSubTime extraSubQ x K_next cap1 :=
    { hd := hd, uR2CDPC := uR2CDPC, hUCDPC := rfl, hR2Disp2 := rfl, hProgR1Halt := hPR1Halt,
      hProgCD := hPCD, hProgExt := hPExt, hpJmpNext := hpJmpNext, hProgAbZero := hPAbZero,
      hpAbSet := hpAbSet, hpAbJmp := hpAbJmp, hInSlot := hInSlot, hCont := hCont }
  -- Step 6: `R₁.initP` via `E.exec`
  rw [eLR1]; dsimp only [kontAfterR2i, bodyAfterR2i]; rw [hLoadR1i]
  let tResR1Init :=
    flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + T_A + flatCliAdvQCost n_A nAns_A p_A * Q_A +
    flatCliResumeOverhead n_1 nAns_1 R₁ + 16700 + 42 * n_A + 11 * (nChMax / w) + extraSubTime + postReserve
  refine E.exec (qG_max := qG_init) g1KindInit ⟨0, by decide⟩ uR1InitPC loadAdvPC R₁.initP rfl
    S.hR1InitSitesFit (flatCliDispR1_ge_init R₁) hPR1Init tResR1Init (by dsimp [tResR1Init]; omega)
    Rel_final (K_next (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)) K_next _ _ _ _
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    le_rfl (S.hInvW.2.1 _ _ _ _ _ _ hInvPre0)
    (RAMSnapshot.empty R₁.r) [] c₀_r1i hLoadR1i (ramDataFits_empty w R₁.r) hHR1i (hCR1i c₀_r1i hLoadR1i)
    qFuel₁ counts1 ⟨c₂_init.data, c₂_init.touched⟩ S.hR1InitKindBound hInvPre0 hFitsC2i S.hFitFuel1
    cap0_1 cap1 c_lr1 hGLR1 hpcLR1
    ((hFrLR1 _ (reg_ne_of_val (by fspc1c_val))).trans hC0Ex2i)
    ((hFrLR1 _ (reg_ne_of_val (by fspc1c_val))).trans hC1Ex2i)
    ((hFrCtrlI2 5).trans hS8_b1) ((hFrCtrlI2 6).trans hS8_b2)
    ((hFrCtrlI2 8).trans hS8_f1) ((hFrCtrlI2 16).trans hS8_ph1)
    (fun i => (hFrLR1 _ (reg_ne_of_val (by fspc1c_val))).trans
      ((hFrEx2i _ (isHubSavedReg_fA hrChain 0 _) (reg_ne_of_val (by fspc1c_val)) (fun _ => reg_ne_of_val (by fspc1c_val))
        (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val)) (reg_ne_of_val (by fspc1c_val))
        (fun _ => reg_ne_of_val (by fspc1c_val))).trans
        ((hFrLR2 _ (reg_ne_of_val (by fspc1c_val))).trans ((hS8Fr _ (reg_not_mem_of_val (by fspc1c_val))).trans ((hFAP1 _).trans (hRegsR1i i).symm)))))
    (fun u hu => by
      rw [hmemLR1, hMemR1i u]; by_cases h0 : u = 0
      · subst h0; simp
      · rw [Function.update_of_ne (by omega), hMemOutEx2i _ (Or.inl (by omega)), hmemLR2, Function.update_of_ne (by omega)]; exact hMemP1 _ (by omega))
    (fun i => (hFrLR1 _ (reg_ne_of_val (by fspc1c_val))).trans (hR2Ex2i i))
    (fun u hu => by rw [hmemLR1, Function.update_of_ne (by omega)]; exact hMem2Ex2i u hu)
    (by clear * - htLR1 hTimeEx2i; dsimp [tResR2Init, tResR1Init] at hTimeEx2i ⊢; omega) ?_ ?_ ?_ ?_
  · -- hOnPause of `R₁.initP` → `pausedInit`
    intro g1q chBits ctx remCtx snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      rem₁' qP1_u qG1_u wP1_u tR2' qP2' wP2' cap0' c_pe
      hChLen hDecCtx htR1_u hqP1_u hqG1_u hwP1_u htR2' hqP2' hwP2'
      hInvPaused hFitsS2' hFitsR1 hPausedR1 hSite1 hpQ1 hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1
      hGPe hpcPe hC0Pe hC1Pe hP1Pe hSOPe hSRPe hSLPe hAPPe hALPe hUnpCh hUnpS2
      hR1Pe hMem1Pe hR2Pe hMem2Pe hFrPe hMemFrPe hQPe hTimePe
    let o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r := (ctx, .pausedInit g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1)
    have hVal : FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁
        qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
        InvR1 InvPaused g1q snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1
        rem₁' (T_R1_tot - c_R1.time) (Q_P1_tot - qP1_u) (Q_G1_tot - (qG1_u + 1)) (W_P1_tot - wP1_u) tR2' qP2' wP2' :=
      ⟨htR1_u, by omega, by omega, by omega, by omega, rfl, hInvPaused, qP1_u, qG1_u, wP1_u, by omega, by omega, by omega, hPausedR1⟩
    have hMinCost := flatCliMinCost_pausedInit_le (Pt := Pt) (ℓ := ℓ) (w := w) (callerBase := callerBase)
      (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (p_A := p_A)
      (kindOf0 := kindOf0) (counts0 := counts0) (R₁ := R₁) (ws₁ := ws₁) (qFuelA := qFuelA)
      (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
      (n_1 := n_1) (nAns_1 := nAns_1) (ansG1 := ansG1) (kindOf1 := kindOf1) (counts1 := counts1)
      (qG_init := qG_init) (g1KindInit := g1KindInit) (qG_step := qG_step) (g1KindStep := g1KindStep)
      (qG_fin := qG_fin) (g1KindFin := g1KindFin) (R₂ := R₂) (Q_P2_tot := Q_P2_tot)
      (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess)
      (InvR1 := InvR1) (InvPaused := InvPaused) (InvDone := InvDone) (ctx := ctx) (k1 := k1) hVal
    exact C.execPaused o rfl hDecCtx hPausedR1 hFitsS2' hFitsR1 hSite1 hpQ1
      hLenEq1 hLenLe1 hPreT1 hQ1 hFitQ1 hIco1 hGPe hpcPe hC0Pe hC1Pe hP1Pe ((hFrCtrlI2 16).trans hS8_ph1)
      hSOPe hSRPe hSLPe hAPPe hUnpCh hUnpS2 hR1Pe hMem1Pe hR2Pe hMem2Pe hFrPe hMemFrPe
      hZeroHiLR1 hFRHiLR1 hT28LR1
      (by rw [hQPe, hqLR1, hQEx2i, hqLR2]; dsimp [s8]; rw [hQP1]; clear * - hqP1_u hqP2i hqP2'; omega)
      (by unfold flatCliRemTime at hMinCost; dsimp only [o, tResR1Init] at hMinCost hTimePe ⊢; clear * - hMinCost hTimePe; omega)
      fun _ hFrCtrlPI hMemNxtOut hFrNxt hBase =>
        ⟨(hFrCtrlPI 5 (by decide) (by decide)).trans ((hFrCtrlI2 5).trans hS8_b1),
         (hFrCtrlPI 6 (by decide) (by decide)).trans ((hFrCtrlI2 6).trans hS8_b2),
         (hFrCtrlPI 9 (by decide) (by decide)).trans ((hFrCtrlI2 9).trans hS8_f2),
         (hFrCtrlPI 7 (by decide) (by decide)).trans ((hFrCtrlI2 7).trans hS8_fa),
         fun j => (hFrNxt _ (reg_not_mem_of_val (by fspc1c_val))).trans
           ((hFrPe _ (flatCliR1RegFrame_fAAdv j) (reg_ne_of_val (by fspc1c_val))).trans (hAdvLR1 j)),
         fun u hu => (hMemNxtOut u (by omega)).trans
           ((hMemFrPe u (Or.inl hu)).trans ((hMemLR1Out2 u (Or.inl ⟨by omega, by omega⟩)).trans (hMemP1 u (by omega)))),
         hBase,
         ⟨rem₁', T_R1_tot - c_R1.time, Q_P1_tot - qP1_u, Q_G1_tot - (qG1_u + 1), W_P1_tot - wP1_u, tR2', qP2', wP2', hVal⟩⟩
  · -- hOnFuelZero of `R₁.initP`
    intro snap₂' rem₁' qP1_u tR2' qP2' wP2' cap0' c_fz hqP1_u htR2' hqP2' hwP2' hInvPre' hFitsS2'
      hGFz hpcFz hC0Fz hC1Fz hR2Fz hMem2Fz hFrFz hMemFrFz hQFz hTimeFz
    exact C.execR1FuelZero (by omega) hInvPre' hFitsS2' hGFz hpcFz hC0Fz hC1Fz hR2Fz hMem2Fz hFrFz hMemFrFz
      ((hFrCtrlI2 5).trans hS8_b1) ((hFrCtrlI2 6).trans hS8_b2)
      ((hFrCtrlI2 9).trans hS8_f2) ((hFrCtrlI2 2).trans hS8_p0)
      hZeroHiLR1 hFRHiLR1 hT28LR1
      (by rw [hQFz, hqLR1, hQEx2i, hqLR2]; dsimp [s8]; rw [hQP1]; clear * - hqP1_u hqP2i hqP2'; omega)
      (by clear * - hTimeFz; dsimp [tResR1Init] at hTimeFz; omega)
  · -- hOnAbort of `R₁.initP`
    intro qP1_u qP2_u cap0' c_ab hqP1_u hqP2_u hGAb hpcAb hC0Ab hC1Ab hFrAb hMemFrAb hQAb hTimeAb
    exact C.execR1Abort hGAb hpcAb hC0Ab hC1Ab hFrAb hMemFrAb
      ((hFrCtrlI2 5).trans hS8_b1) ((hFrCtrlI2 6).trans hS8_b2) ((hFrCtrlI2 9).trans hS8_f2)
      hZeroHiLR1 hFRHiLR1 hT28LR1
      (by rw [hQAb, hqLR1, hQEx2i, hqLR2]; dsimp [s8]; rw [hQP1]; clear * - hqP1_u hqP2i hqP2_u; omega)
      (by clear * - hTimeAb; dsimp [tResR1Init] at hTimeAb; omega)
  · -- hOnHalt of `R₁.initP` → `flatLoadEmptyCode 0` → `C.execAdvLoop`!
    intro _ c_r1i' qFuel₁' snap₂' rem₁' tU1i qP1i qG1i wP1i tR2' qP2' wP2' cap0' c_ex1i
      hPostR1i hFitsR1i' hFitsS2' htU1i hqP1i hqG1i _ hwP1i htR2' hqP2' hwP2' hF1Le hDec1 hInvPre'
      hGEx1i hpcEx1i hC0Ex1i hC1Ex1i hF1Ex1i _ _ _ _ hR1Ex1i hMem1Ex1i hR2Ex1i hMem2Ex1i
      hFrEx1i hMemFrEx1i hQEx1i hTimeEx1i
    obtain ⟨c_la, eLA, hGLA, hpcLA, hmemLA, hqLA, htLA, hFrLA⟩ :=
      flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLA hFit0 (by omega) c_ex1i hGEx1i hpcEx1i
        (by clear * - hTimeEx1i; dsimp [tResR1Init] at hTimeEx1i; omega)
    rw [eLA, hLoadA0]
    have hFrCtrlLA : ∀ (ci : ℕ) (hci : ci < 32 := by decide) (hNot : ci ∉ ([0, 1, 8, 13, 14, 15, 20] : List ℕ) := by decide),
        c_la.data.regs (flatCtrl ci hci) = s8.data.regs (flatCtrl ci hci) := fun ci hci hNot => by
      have hNot2 : ci ∉ ([0, 1] : List ℕ) := by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot ⊢; exact ⟨hNot.1, hNot.2.1⟩
      exact (hFrLA _ (reg_ne_of_val (by fspc1c_val))).trans ((hFrEx1i _ (flatCliR1RegFrame_flatCtrl ci hci hNot)).trans (hFrCtrlI2 ci hci hNot2))
    have hFitF1' : Fits w qFuel₁' := by have hFF1 := S.hFitFuel1; unfold Fits at hFF1 ⊢; omega
    refine C.execAdvLoop advBasePC advQBridgePC uR1HandlePC advQRetPC advHaltPC uR1FinPC
      rfl rfl rfl rfl hPAdv hPQB hPR1Handle hPQR hPAdvHalt hPR1Fin
      T_A qFuelA qFuel₁' counts0 rem₁' (T_R1_tot - tU1i) (Q_P1_tot - qP1i) (Q_G1_tot - qG1i)
      (W_P1_tot - wP1i) tR2' qP2' wP2' cap0' c_A0 ⟨c_r1i'.data, c_r1i'.touched⟩ snap₂' c_la
      (by omega) (by omega) hFitsA0 hFitsR1i' hFitsS2' hHaltsA0 (S.hAdvCanon c_A0 hLoadA0) (S.hAdvKind c_A0 hLoadA0)
      (hPostR1i.2.2.2.2.2 rem₁' hDec1) hInvPre' S.hFitFuelA hFitF1' hGLA (by rw [hpcLA, hA0pc])
      ((hFrLA _ (reg_ne_of_val (by fspc1c_val))).trans hC0Ex1i)
      ((hFrLA _ (reg_ne_of_val (by fspc1c_val))).trans hC1Ex1i)
      ((hFrCtrlLA 5).trans hS8_b1) ((hFrCtrlLA 6).trans hS8_b2) ((hFrCtrlLA 7).trans hS8_fa)
      ((hFrLA _ (reg_ne_of_val (by fspc1c_val))).trans hF1Ex1i)
      ((hFrCtrlLA 9).trans hS8_f2) ((hFrCtrlLA 2).trans hS8_p0)
      (fun j => (hFrLA _ (reg_ne_of_val (by fspc1c_val))).trans
        ((hFrEx1i _ (flatCliR1RegFrame_fAAdv j)).trans ((hAdvLR1 j).trans (hA0regs j).symm)))
      (fun u hu => by
        rw [hmemLA, hA0mem u]; by_cases h0 : u = 0
        · subst h0; simp
        · rw [Function.update_of_ne h0, hMemFrEx1i u (Or.inl hu), hMemLR1Out2 u (Or.inl ⟨by omega, by omega⟩)]; exact hMemP1 u (by omega))
      (fun i => (hFrLA _ (reg_ne_of_val (by fspc1c_val))).trans (hR1Ex1i i))
      (fun u hu => by rw [hmemLA, Function.update_of_ne (by omega)]; exact hMem1Ex1i u hu)
      (fun i => (hFrLA _ (reg_ne_of_val (by fspc1c_val))).trans (hR2Ex1i i))
      (fun u hu => by rw [hmemLA, Function.update_of_ne (by omega)]; exact hMem2Ex1i u hu)
      (fun a h1 h2 => by
        rw [hmemLA, Function.update_of_ne (by omega), hMemFrEx1i a (Or.inr (Or.inr (Or.inl ⟨h1, by unfold hubBuf1Addr; omega⟩))),
          hMemLR1Out2 a (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))]; exact hMemP1 a h2)
      (fun i h1 h2 => (hFrLA _ (reg_ne_of_val (by fspc1c_val))).trans ((hFrEx1i _ (flatCliR1RegFrame_fR hd i h1 h2)).trans (hFRHiLR1 i h1 h2)))
      (flatCli_t28_congr hT28LR1 fun j _ => by
        rw [hmemLA, Function.update_of_ne (by unfold topSlot28 slotBase; omega)]
        exact hMemFrEx1i _ (Or.inr (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))))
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
    (p_A : RAMProgram r_A) (dOut : Bool) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
      qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
    (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue spec_out ansOut mode clsP In_top (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) inBitLen
      (flatRShift + r_A) w slotWords depth
      (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
        kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
        counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
        InvR1 InvPaused InvDone)
      saveTopSlot28 where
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
    512 * (p_A.map ramInstrBits).sum +
      relocTransducer1BitsTight R₁ +
      relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP + relocPhaseBitsTight R₂.chDoneP +
      250000
  hInstrBits basePC nextPC afterDPC faultPC hEnd hNext hAfter hFault :=
    flatCliProlCode_instrBits_le G_geom saveTopSlot28 HE.isCoin S.hSlot768 hNwSmall S.hFuelASmall
      S.hFuel1Small S.hFuel2Small hCBSmall p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC
      hEnd hNext hAfter hFault
  subTime o :=
    flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A
      kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1
      counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot
      n_sess nAns_sess InvR1 InvPaused InvDone o + extraSubTime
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
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (p_A : RAMProgram r_A) (dOut : Bool) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
      qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
    (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf)
      .twoSum clsPredTwoSum Unit (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) 0 (flatRShift + r_A) w slotWords depth
      (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
        kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
        counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
        InvR1 InvPaused InvDone)
      false :=
  flatCliPrologue false
    (flatHybMPrimEnv_adv (Pt := Pt) w ℓ W_leaf ansLeaf)
    (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf)
    (fun pq =>
      (simulateQ_spec_query
        (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (.inr (.inl (.inl ⟨pq⟩)))).trans
      (by
        simp only [flatHybMPrimEnv_adv, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
          pure_bind, Function.comp_apply]
        rfl))
    G_geom hd (fun h => Bool.noConfusion h)
    (by unfold bankSz; have := Nat.two_pow_pos (w - 4); simp [wordsFor_zero]; omega)
    (fun _ => rfl) (by simp [wordsFor_zero]; unfold immCapC; decide)
    p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep g1KindFin
    R₂ hr₂ ws₂ dfltCtx flip S callerBase extraSubTime extraSubQ hCBSmall

/-- Specialized `TopPrologue` for PRG (`CapMode.one`, `HybS0 w ℓ Pt`) leaves. -/
@[expose] noncomputable def flatCliPrologue_coin {In_top : Type} [BitCodec In_top] {inBitLen : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hNwSmall : 1 + wordsFor w inBitLen < immCapC)
    (p_A : RAMProgram r_A) (dOut : Bool) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
      qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
    (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ)
      .one clsPredOne In_top (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) inBitLen (flatRShift + r_A) w slotWords depth
      (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
        kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
        counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
        InvR1 InvPaused InvDone)
      true :=
  flatCliPrologue true
    (flatHybMPrimEnv_coin (Pt := Pt) w ℓ)
    (hybLiftMP_coin (Pt := Pt) w ℓ)
    (fun pq =>
      (simulateQ_spec_query
        (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
        (.inr (.inl ⟨pq⟩))).trans
      (by
        simp only [flatHybMPrimEnv_coin, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
          pure_bind, Function.comp_apply]
        rfl))
    G_geom hd (fun _ => hInSlot) hInBank0 (fun h => Bool.noConfusion h) hNwSmall
    p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep g1KindFin
    R₂ hr₂ ws₂ dfltCtx flip S callerBase extraSubTime extraSubQ hCBSmall

end CliProlPub

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1C
