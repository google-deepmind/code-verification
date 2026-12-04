/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2 -- proof-setup: allow-public-import ki2RouterCode, shr1FromRegCode, ki2Boot1Code, ki2PreExitCode, ki2Boot2Code, ki2LoadFinCode, ki2SrcCls, ki2SimSrc appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon -- proof-setup: allow-public-import CoupPureQB4, evalPhaseAbort, regKiMode, regKiPrimRem appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat Multi-Stage 2-Stage KeyInd Closer Execution Primitives (`FlatKeyIndClose2Exec`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Proves the execution specs for every 2-stage gadget in `FlatKeyIndClose2` plus the unified
3-phase execution engine shared by both Stage 1 (`initP`, `handlePreP`, `chDoneP`) and Stage 2
(`resumeP`, `handlePostP`, `finishP`):

1. **§1. Gadget Execution Lemmas:** `ki2Router_exec`, `shr1FromRegCode_exec`, `ki2Boot1_exec`,
   `ki2PreExit_exec`, `ki2Boot2_exec`, and `ki2LoadFin_exec`.
2. **§2. Unified 2-Stage 3-Phase Execution Engine:** `ki2Phase_exec`, coupling any relocated
   `primSpec` phase `p₀` inside either `kiClose2Prog1` or `kiClose2Prog2` to `evalPhaseAbort`
   via `relocCallUnit2_exec_abortQB4` and `kiRPrimCall_exec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Exec

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMStep ShortAnsAt TwoStageRAMTransducer bitsToNat
  instBitCodecAddOracleSigma packBits ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase ramRunWithin
  ramStep ramStepWithin restrictAnsAt specAnsAt supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (primSpec)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget ramWireMin)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget sessPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec ramExec_det_halt
  ramExec_step ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec
  RAMDataFits and_one_eq_zero_iff capReg capReg_injective capReg_ne_fA capReg_ne_fR capReg_ne_sys
  clsPredTwoSum constBootHeader constBootHeader_exec constBootHeader_length copyWordsCode
  copyWordsCode_exec copyWordsCode_length copyWordsMem exec_bin exec_branch_eq_false
  exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const exec_copy exec_jump
  exec_load exec_store fA fR fR_injective fR_ne_fA leafBitTag linkRegs modeNumClasses
  modeSpec_twoSum packBits_getElem packBits_length packBits_mem_lt queryDispatchCode
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramRunHaltsAt_of_supportAnsAt regALen
  regAOut regAPtr regBank regCap0 regCap1 regCap2 regCap3 regCur regOne regOutLen regOutPtr
  regPaused regRetIdx regSrcB regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne sysReg_ne_fA
  sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length wordsFor_ge
  wordsFor_gt_div_of_lt wordsFor_le_self wordsFor_mono wordsFor_succ wordsFor_zero writeWords_cons
  writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispFuel advQuerySitesAux
  np_ramRunHaltsAt_iff unpackWords_writeWords_packBits zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (decode_sum_inl_cons writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv bankSz embStage
  embStage_injective hubBuf1Addr hubBuf2Addr rChain sBit slotBase stageBank)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2_zero relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (shortAnsNonemptyAt_primSpec)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery applyConsts
  applyConsts_eq_of_not_mem applyConsts_getElem_of_nodup capDecFall_dnq capReg_val constInstrs
  constInstrs_dnq dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true
  dnq_const dnq_copy dnq_jump fA_val fR_val instrNoMemOp instrNoStore instrStraightTag
  instrWrittenRegs reg_ne_of_val reg_not_mem_of_val reg_update_apply straightCfgRun
  straightCfgRun_dnq straightCfgRun_dnq_branch_eq straightCfgRun_dnq_jump straightCfgRun_mem
  straightCfgRun_pc straightCfgRun_queries straightCfgRun_reg_frame straightCfgRun_time
  straightCfgRun_touched straightCfgStep straightRunOK straightStepOK sysReg_val writtenRegs)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 isQueryBoundP_inr_step4)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (applyConsts_eq_of_not_mem_fst
  bitsToNat_ofFn_testBit_ki embStage_fR_val evalPhaseAbort fastShiftLeft1Code
  fastShiftLeft1Code_exec fastShiftLeft1Code_length fastShiftRight1Code fastShiftRight1Code_length
  kiAbortCode kiAbortCode_length kiBank0BakSlot kiBoot_common_exec kiInSlot kiRPrimCall_exec
  kiReg_ne_embStage kiShrWord kiShrWord_full kiShrWord_tail ki_copyRegs_std ki_fits_of_lt_64
  ki_len_le_w_mul_wordsFor ki_nodup_of_val_map ki_phaseRet_exec ki_stageBank_bounds
  mkGInv_frame_caps packBits_drop1_ofFn regKi3 regKi3_val regKiFuel regKiFuel_val regKiMask
  regKiMask_val regKiMode regKiMode_val regKiPrimRem regKiPrimRem_val regKiRem0 regKiRem0_val
  regKiRem1 regKiRem1_val regKiSaveOut regKiSaveOut_val regKiSavePh regKiSavePh_val regKiWSub1
  regKiWSub1_val relocCallUnit2_exec_abortQB4 sBit_val writeWords_range_succ)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2 (ki2Boot1Code
  ki2Boot1Code_length ki2Boot2Code ki2Boot2Code_length ki2LoadFinCode ki2LoadFinCode_length
  ki2PreExitCode ki2PreExitCode_length ki2RouterCode ki2RouterCode_length ki2SimSrc ki2SrcCls
  shr1FromRegCode shr1FromRegCode_length shr1StepDyn shr1StepDyn_length)

/-! ## §0. Local Helpers & Macros -/

section Helpers

private theorem writeWords_snoc2 (m : ℕ → ℕ) (base : ℕ) (ws : List ℕ) (x : ℕ) :
    writeWords m base (ws ++ [x]) =
      Function.update (writeWords m base ws) (base + ws.length) x := by
  funext a
  by_cases ha : a = base + ws.length
  · subst ha; rw [Function.update_self]
    simpa [List.getElem_append_right (le_refl _)] using writeWords_in m base (ws ++ [x]) ws.length (by simp)
  · rw [Function.update_of_ne ha]
    by_cases hlt : base ≤ a ∧ a < base + ws.length
    · have h1 := writeWords_in m base (ws ++ [x]) (a - base) (by rw [List.length_append]; omega)
      have h2 := writeWords_in m base ws (a - base) (by omega)
      rw [show base + (a - base) = a by omega] at h1 h2
      rw [h1, h2, List.getElem_append_left (by omega)]
    · rw [writeWords_out m base (ws ++ [x]) a (by simp; omega), writeWords_out m base ws a (by omega)]

end Helpers

local macro "ki2_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map,
      List.getElem_cons_zero, List.getElem_cons_succ,
      Function.comp_def, writtenRegs, instrWrittenRegs, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_cons, List.nodup_nil, not_false_eq_true, and_true,
      sysReg_val, capReg_val, fR_val, fA_val, regKiFuel_val, regKiRem0_val, regKiRem1_val,
      regKiPrimRem_val, regKiSaveOut_val, regKiSavePh_val, regKiMode_val, regKi3_val,
      regKiMask_val, regKiWSub1_val, sBit_val, embStage, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

local macro "ki2_simp_regs" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [straightCfgRun, straightCfgStep, straightRunOK, straightStepOK,
      RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, capReg_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSaveOut_val,
      regKiSavePh_val, regKiMode_val, regKi3_val, regKiMask_val, regKiWSub1_val,
      Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, $xs,*])

local macro "ki2_simp_regs_at" h:ident "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (revert $h:ident; simp only [straightCfgRun, straightCfgStep, straightRunOK, straightStepOK,
      RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, capReg_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSaveOut_val,
      regKiSavePh_val, regKiMode_val, regKi3_val, regKiMask_val, regKiWSub1_val,
      Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, $xs,*]; intro $h:ident))

/-! ## §1. 2-Stage Gadget Execution Lemmas -/

section GadgetExec

/-- Execute `ki2RouterCode` (`2` instructions): aborts (`1` step) if `regKiPrimRem = 0`, otherwise
decrements `regKiPrimRem` (`2` steps) and falls through to `basePC + 2`. -/
theorem ki2Router_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime abortPC basePC : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (hProg : ProgAt p basePC (ki2RouterCode abortPC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hFitP : Fits w (c.data.regs regKiPrimRem))
    (hTime : c.time + 2 ≤ maxTime) :
    if c.data.regs regKiPrimRem = 0 then
      ∃ c' : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = abortPC ∧
        c'.data = c.data ∧
        c'.queries = c.queries ∧
        c'.touched = c.touched ∧
        c'.time ≤ c.time + 1
    else
      ∃ c' : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 2 ∧
        c'.data.mem = c.data.mem ∧
        c'.queries = c.queries ∧
        c'.touched = c.touched ∧
        c'.time ≤ c.time + 2 ∧
        c'.data.regs regKiPrimRem = c.data.regs regKiPrimRem - 1 ∧
        (∀ rg, rg ≠ regKiPrimRem → c'.data.regs rg = c.data.regs rg) := by
  have d := capDecFall_dnq (w := w) (maxTime := maxTime) regKiPrimRem regZero regOne c hProg hpc hZero hOne
    (by unfold Fits at hFitP ⊢; omega) hTime
  split_ifs with hZ
  · simp only [hZ, ↓reduceIte] at d
    exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, le_rfl⟩
  · simp only [hZ, ↓reduceIte] at d
    exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, le_rfl,
      by simp [RAMData.set], fun rg hne => by simp [RAMData.set, Function.update_of_ne hne]⟩

private theorem shr1StepDyn_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime stepPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (vCur vNext : Fin (linkRegs rChain r_A))
    (hNe : vCur ≠ vNext)
    (hCurSys : vCur = regTmp1 ∨ vCur = regTmp2)
    (hNextSys : vNext = regTmp1 ∨ vNext = regTmp2)
    (hw : 2 ≤ w) (hProg : ProgAt p stepPC (shr1StepDyn vCur vNext))
    (m0 : ℕ → ℕ) (srcBase srcLen dstBase : ℕ) (t0 : Finset ℕ)
    (hPos : 1 ≤ srcLen)
    (hDisj : srcBase + wordsFor w srcLen ≤ dstBase ∨
      dstBase + wordsFor w (srcLen - 1) ≤ srcBase)
    (hWordsFit : ∀ j < wordsFor w srcLen, m0 (srcBase + j) < 2 ^ w)
    (hFitSrcEnd : Fits w (srcBase + wordsFor w srcLen))
    (hFitDstEnd : Fits w (dstBase + wordsFor w (srcLen - 1)))
    {k : ℕ} (hk : k < (srcLen - 1) / w) (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = stepPC)
    (hOne : c.data.regs regOne = 1)
    (hW1 : c.data.regs regKiWSub1 = w - 1)
    (hAP : c.data.regs regAPtr = srcBase + (k + 1))
    (hCur : c.data.regs regCur = dstBase + k)
    (hVCur : c.data.regs vCur = m0 (srcBase + k))
    (hMem : c.data.mem = writeWords m0 dstBase
      ((List.range k).map (kiShrWord w m0 srcBase srcLen)))
    (hTc : c.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
      Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)))
    (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = stepPC + 8 ∧
      c'.data.regs regAPtr = srcBase + (k + 2) ∧
      c'.data.regs regCur = dstBase + (k + 1) ∧
      c'.data.regs vNext = m0 (srcBase + (k + 1)) ∧
      c'.data.mem = writeWords m0 dstBase
        ((List.range (k + 1)).map (kiShrWord w m0 srcBase srcLen)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) ∧
      c'.time ≤ c.time + 8 ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regCur, regPaused, regTmp1, regTmp2] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  have hkw1 : (k + 1) * w < srcLen := by
    have := Nat.mul_le_mul_right w (by omega : k + 1 ≤ (srcLen - 1) / w)
    have := Nat.div_mul_le_self (srcLen - 1) w; omega
  have hk1_wf : k + 1 < wordsFor w srcLen := by
    have h1 := wordsFor_gt_div_of_lt hw0 hkw1; rw [Nat.mul_div_cancel (k + 1) hw0] at h1; exact h1
  have hk_dst : k < wordsFor w (srcLen - 1) := by have := wordsFor_ge hw0 (srcLen - 1); omega
  let v0 := m0 (srcBase + k); let v1 := m0 (srcBase + (k + 1))
  have hv0_lt : v0 < 2 ^ w := hWordsFit k (by omega)
  have hReadNext : c.data.mem (srcBase + (k + 1)) = v1 := by
    rw [hMem, writeWords_out]; rw [List.length_map, List.length_range]
    rcases hDisj with hd | hd <;> [left; right] <;> omega
  let b0 := v1 &&& 1; let hi := b0 <<< (w - 1); let lo := v0 >>> 1; let outW := lo ||| hi
  have hFitB0 : Fits w b0 := by
    have : b0 ≤ 1 := Nat.and_le_right; have : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega); unfold Fits; omega
  have hFitHi : Fits w hi := by
    unfold Fits; dsimp only [hi]; rw [Nat.shiftLeft_eq]
    have : b0 ≤ 1 := Nat.and_le_right; have : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega); nlinarith
  have hFitLo : Fits w lo := by
    unfold Fits; dsimp only [lo]; rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
  have hFitOut : Fits w outW := Nat.or_lt_two_pow hFitLo hFitHi
  have hOutEq : outW = kiShrWord w m0 srcBase srcLen k :=
    (kiShrWord_full hw m0 srcBase srcLen hPos hk hv0_lt).symm
  have hOK : straightRunOK w (shr1StepDyn vCur vNext) c := by
    rcases hCurSys with rfl | rfl <;> rcases hNextSys with rfl | rfl
    · exact absurd rfl hNe
    · ki2_simp_regs [shr1StepDyn, hAP, hReadNext, hOne, hW1, hVCur, hCur]
      exact ⟨trivial, hFitB0, hFitHi, hFitLo, hFitOut, trivial,
        by unfold Fits at hFitSrcEnd ⊢; omega, by unfold Fits at hFitDstEnd ⊢; omega, trivial⟩
    · ki2_simp_regs [shr1StepDyn, hAP, hReadNext, hOne, hW1, hVCur, hCur]
      exact ⟨trivial, hFitB0, hFitHi, hFitLo, hFitOut, trivial,
        by unfold Fits at hFitSrcEnd ⊢; omega, by unfold Fits at hFitDstEnd ⊢; omega, trivial⟩
    · exact absurd rfl hNe
  let c' := straightCfgRun (shr1StepDyn vCur vNext) c
  have d := straightCfgRun_dnq (w := w) (maxTime := maxTime) (shr1StepDyn vCur vNext) c hProg hpc (by simp; omega) hOK
  refine ⟨c', d.ramExec_eq (spec := spec),
    by rw [straightCfgRun_pc _ c (by simp [shr1StepDyn, instrStraightTag]), hpc]; rfl,
    by rcases hCurSys with rfl | rfl <;> rcases hNextSys with rfl | rfl
       · exact absurd rfl hNe
       · ki2_simp_regs [c', shr1StepDyn, hAP, hOne]; omega
       · ki2_simp_regs [c', shr1StepDyn, hAP, hOne]; omega
       · exact absurd rfl hNe,
    by rcases hCurSys with rfl | rfl <;> rcases hNextSys with rfl | rfl
       · exact absurd rfl hNe
       · ki2_simp_regs [c', shr1StepDyn, hCur, hOne]; omega
       · ki2_simp_regs [c', shr1StepDyn, hCur, hOne]; omega
       · exact absurd rfl hNe,
    by rcases hCurSys with rfl | rfl <;> rcases hNextSys with rfl | rfl
       · exact absurd rfl hNe
       · ki2_simp_regs [c', v1, shr1StepDyn, hAP, hReadNext]
       · ki2_simp_regs [c', v1, shr1StepDyn, hAP, hReadNext]
       · exact absurd rfl hNe,
    by have hm : c'.data.mem = Function.update c.data.mem (dstBase + k) outW := by
         rcases hCurSys with rfl | rfl <;> rcases hNextSys with rfl | rfl
         · exact absurd rfl hNe
         · ki2_simp_regs [c', shr1StepDyn, hAP, hReadNext, hOne, hW1, hVCur, hCur]; rfl
         · ki2_simp_regs [c', shr1StepDyn, hAP, hReadNext, hOne, hW1, hVCur, hCur]; rfl
         · exact absurd rfl hNe
       rw [hm, hMem, hOutEq]; exact writeWords_range_succ m0 dstBase k (kiShrWord w m0 srcBase srcLen),
    straightCfgRun_queries _ c,
    fun a ha => by
      have ha' : a = dstBase + k ∨ a = srcBase + (k + 1) ∨ a ∈ c.touched := by
        rcases hCurSys with rfl | rfl <;> rcases hNextSys with rfl | rfl
        · exact absurd rfl hNe
        · ki2_simp_regs_at ha [c', shr1StepDyn, hAP, hCur, Finset.mem_insert]; exact ha
        · ki2_simp_regs_at ha [c', shr1StepDyn, hAP, hCur, Finset.mem_insert]; exact ha
        · exact absurd rfl hNe
      rcases ha' with rfl | rfl | haC
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
      · exact hTc haC,
    by rw [straightCfgRun_time _ c (by simp [shr1StepDyn, instrStraightTag])]; simp,
    fun rg hrg => straightCfgRun_reg_frame _ c rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      have hNeCur : rg ≠ vCur := by rcases hCurSys with rfl | rfl <;> [exact hrg.2.2.2.1; exact hrg.2.2.2.2]
      have hNeNxt : rg ≠ vNext := by rcases hNextSys with rfl | rfl <;> [exact hrg.2.2.2.1; exact hrg.2.2.2.2]
      simp [shr1StepDyn, writtenRegs, instrWrittenRegs, hrg, hNeCur, hNeNxt])⟩

set_option maxHeartbeats 600000 in
/-- Complete execution spec of `shr1FromRegCode` (`43` instrs, 2×-unrolled dynamic-pointer
right-shift-1): shifts `(regAPtr, regALen)` (`regALen ≥ 1`) right by 1 bit into `regOutPtr`,
setting `regOutLen := regALen - 1`, in `2 * Δt ≤ 17 * wordsFor w (srcLen - 1) + 34` steps! -/
theorem shr1FromRegCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hw : 64 ≤ w)
    (hProg : ProgAt p basePC (shr1FromRegCode basePC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hW1 : c.data.regs regKiWSub1 = w - 1)
    (hPos : 1 ≤ c.data.regs regALen)
    (hFitLen : Fits w (c.data.regs regALen))
    (hWordsFit : ∀ j < wordsFor w (c.data.regs regALen), c.data.mem (c.data.regs regAPtr + j) < 2 ^ w)
    (hDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ c.data.regs regOutPtr ∨
      c.data.regs regOutPtr + wordsFor w (c.data.regs regALen - 1) ≤ c.data.regs regAPtr)
    (hFitSrc : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hFitDst : Fits w (c.data.regs regOutPtr + wordsFor w (c.data.regs regALen - 1)))
    (hTime : 2 * c.time + 17 * wordsFor w (c.data.regs regALen - 1) + 34 ≤ 2 * maxTime) :
    let srcBase := c.data.regs regAPtr
    let srcLen := c.data.regs regALen
    let dstBase := c.data.regs regOutPtr
    let bs := unpackWords w c.data.mem srcBase srcLen
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 43 ∧
      c'.data.regs regOutLen = srcLen - 1 ∧
      c'.data.mem = writeWords c.data.mem dstBase (packBits w (bs.drop 1)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) ∧
      2 * c'.time ≤ 2 * c.time + 17 * wordsFor w (srcLen - 1) + 34 ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regOutLen, regCur, regPaused, regSrcB, regTmp1, regTmp2,
          regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  dsimp only
  have hw0 : 0 < w := by omega
  have hw2 : 2 ≤ w := by omega
  set srcBase := c.data.regs regAPtr; set srcLen := c.data.regs regALen; set dstBase := c.data.regs regOutPtr
  set chLen := srcLen - 1; set q := chLen / w; set rem2 := q % 2; set q2 := 2 * (q / 2)
  have hAnd1 : q &&& 1 = rem2 := by rw [Nat.and_one_is_mod]
  have hWfPos : 1 ≤ wordsFor w srcLen := Nat.succ_le_of_lt (by simpa using wordsFor_gt_div_of_lt hw0 hPos)
  have hqLeWfCh : q ≤ wordsFor w chLen := wordsFor_ge hw0 chLen
  have hq1LeWfSrc : q + 1 ≤ wordsFor w srcLen := by
    have := Nat.div_mul_le_self chLen w
    have h1 := wordsFor_gt_div_of_lt hw0 (show q * w < srcLen by dsimp only [q, chLen] at *; omega)
    rwa [Nat.mul_div_cancel q hw0] at h1
  set loopPC := basePC + 9; set remPC := basePC + 26; set tailPC := basePC + 36
  unfold shr1FromRegCode at hProg
  obtain ⟨h06, hTail0⟩ := ProgAt.split_append hProg
  obtain ⟨h05, hRemCopy0⟩ := ProgAt.split_append h06
  obtain ⟨h04, hRemStep0⟩ := ProgAt.split_append h05
  obtain ⟨h03, hRemBr0⟩ := ProgAt.split_append h04
  obtain ⟨h02, hLoopBr0⟩ := ProgAt.split_append h03
  obtain ⟨h01, hLoopS2_0⟩ := ProgAt.split_append h02
  obtain ⟨hSetup, hLoopS1_0⟩ := ProgAt.split_append h01
  have hLoopS1 : ProgAt p loopPC (shr1StepDyn regTmp1 regTmp2) := by simpa [loopPC] using hLoopS1_0
  have hLoopS2 : ProgAt p (loopPC + 8) (shr1StepDyn regTmp2 regTmp1) := by simpa [loopPC, Nat.add_assoc] using hLoopS2_0
  have hLoopBr : ProgAt p (loopPC + 16) [.branch (.lt regAPtr regSrcB) loopPC] := by simpa [loopPC, Nat.add_assoc] using hLoopBr0
  have hRemBr : ProgAt p remPC [.branch (.eq regTmp3 regZero) tailPC] := by simpa [remPC, tailPC, Nat.add_assoc] using hRemBr0
  have hRemStep : ProgAt p (remPC + 1) (shr1StepDyn regTmp1 regTmp2) := by simpa [remPC, Nat.add_assoc] using hRemStep0
  have hRemCopy : ProgAt p (remPC + 9) [.copy regTmp1 regTmp2] := by simpa [remPC, Nat.add_assoc] using hRemCopy0
  have hTail : ProgAt p tailPC
      [.bin .mod regTmp2 regOutLen regW, .branch (.eq regTmp2 regZero) (basePC + 43),
       .bin .shiftRight regTmp1 regTmp1 regOne, .bin .shiftLeft regTmp2 regOne regTmp2,
       .bin .sub regTmp2 regTmp2 regOne, .bin .and regTmp1 regTmp1 regTmp2, .store regCur regTmp1] := by
    simpa [tailPC, Nat.add_assoc] using hTail0
  -- 1. Execute 8 setup instrs (`c → s8`)
  let setup8 : RAMProgram (linkRegs rChain r_A) :=
    [.bin .sub regOutLen regALen regOne, .bin .div regSrcB regOutLen regW, .load regTmp1 regAPtr,
     .bin .add regAPtr regAPtr regOne, .bin .and regTmp3 regSrcB regOne, .bin .sub regSrcB regSrcB regTmp3,
     .bin .add regSrcB regAPtr regSrcB, .copy regCur regOutPtr]
  obtain ⟨hSetup8, hSetupBr⟩ := ProgAt.split_append (s₁ := setup8) (s₂ := [.branch (.eq regAPtr regSrcB) remPC]) hSetup
  have hOK8 : straightRunOK w setup8 c := by
    ki2_simp_regs [setup8, hOne, hW]
    exact ⟨by unfold Fits at hFitLen ⊢; omega,
      by unfold Fits at hFitLen ⊢; have := Nat.div_le_self (c.data.regs regALen - 1) w; omega, trivial,
      by unfold Fits at hFitSrc ⊢; omega,
      ki_fits_of_lt_64 hw (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)),
      by unfold Fits at hFitLen ⊢; have := Nat.div_le_self (c.data.regs regALen - 1) w; omega,
      by unfold Fits at hFitSrc ⊢; have := Nat.and_le_left (n := (c.data.regs regALen - 1) / w) (m := 1)
         dsimp only [srcBase, srcLen, chLen, q, q2] at hFitSrc hq1LeWfSrc ⊢; omega, trivial, trivial⟩
  let s8 := straightCfgRun setup8 c
  have dSetup8 := straightCfgRun_dnq (w := w) (maxTime := maxTime) setup8 c hSetup8 hpc (by simp [setup8]; omega) hOK8
  have hS8_pc : s8.pc = basePC + 8 := by rw [straightCfgRun_pc setup8 c (by simp [setup8, instrStraightTag]), hpc]; rfl
  have hS8_t : s8.time = c.time + 8 := straightCfgRun_time setup8 c (by simp [setup8, instrStraightTag])
  have hS8_m : s8.data.mem = c.data.mem := straightCfgRun_mem setup8 c (by simp [setup8, instrNoStore])
  have hS8_q : s8.queries = c.queries := straightCfgRun_queries setup8 c
  have hFrS8 : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regAPtr, regOutLen, regCur, regSrcB, regTmp1, regTmp3] : List _) → s8.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame setup8 c rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [setup8, writtenRegs, instrWrittenRegs, hrg])
  have hS8_regs : s8.data.regs regAPtr = srcBase + 1 ∧ s8.data.regs regSrcB = srcBase + (q2 + 1) ∧
      s8.data.regs regCur = dstBase ∧ s8.data.regs regTmp1 = c.data.mem srcBase ∧
      s8.data.regs regTmp3 = rem2 ∧ s8.data.regs regOutLen = chLen := by
    ki2_simp_regs [s8, setup8, hOne, hW]
    have hAnd1' : (c.data.regs regALen - 1) / w &&& 1 = rem2 := hAnd1
    rw [hAnd1']
    exact ⟨rfl, by dsimp only [srcBase, srcLen, chLen, q, rem2, q2]; omega, rfl, rfl, rfl, rfl⟩
  obtain ⟨hS8_AP, hS8_SB, hS8_Cur, hS8_T1, hS8_T3, hS8_OL⟩ := hS8_regs
  have hS8_Tc : s8.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
      Finset.Ico dstBase (dstBase + wordsFor w chLen) := fun a ha => by
    ki2_simp_regs_at ha [s8, setup8, Finset.mem_insert]
    rcases ha with rfl | haC
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_refl _, by omega⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ haC)
  -- 2. Execute setup branch + 2×-unrolled loop (`s8 → cL` at `remPC`)
  have hLoopExec :
      ∃ cL : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime s8 = ramExec (spec := spec) w p maxTime cL ∧
        cL.pc = remPC ∧ cL.data.regs regAPtr = srcBase + (q2 + 1) ∧ cL.data.regs regCur = dstBase + q2 ∧
        cL.data.regs regTmp1 = c.data.mem (srcBase + q2) ∧
        cL.data.mem = writeWords c.data.mem dstBase ((List.range q2).map (kiShrWord w c.data.mem srcBase srcLen)) ∧
        cL.queries = c.queries ∧
        cL.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + wordsFor w chLen) ∧
        cL.time ≤ c.time + 9 + 17 * (q / 2) ∧
        ∀ rg, rg ∉ ([regAPtr, regCur, regPaused, regTmp1, regTmp2] : List _) → cL.data.regs rg = s8.data.regs rg := by
    by_cases hQ2Z : q / 2 = 0
    · have hQ20 : q2 = 0 := by omega
      have d := dnq_branch_eq_true (w := w) (maxTime := maxTime) s8
        (by rw [hS8_pc]; simpa [setup8] using hSetupBr 0 (by simp)) (by rw [hS8_AP, hS8_SB, hQ20]) (by omega)
      exact ⟨_, d.ramExec_eq (spec := spec), rfl, by rw [hQ20]; exact hS8_AP, by rw [hQ20, Nat.add_zero]; exact hS8_Cur,
        by rw [hQ20, Nat.add_zero]; exact hS8_T1, by rw [hQ20, hS8_m]; simp [writeWords_nil],
        hS8_q, hS8_Tc, by dsimp; omega, fun _ _ => rfl⟩
    · have hQ2Pos : 0 < q / 2 := Nat.pos_of_ne_zero hQ2Z
      let s9 : RAMCfg (linkRegs rChain r_A) := ⟨loopPC, s8.data, s8.time + 1, s8.queries, s8.touched⟩
      have ds9 : DetNonQuery w p maxTime s8 s9 := by
        simpa [s9, loopPC, hS8_pc] using dnq_branch_eq_false (w := w) (maxTime := maxTime) s8
          (by rw [hS8_pc]; simpa [setup8] using hSetupBr 0 (by simp)) (by rw [hS8_AP, hS8_SB]; omega) (by omega)
      have hInd : ∀ (remI k0 : ℕ) (cI : RAMCfg (linkRegs rChain r_A)),
          1 ≤ remI → k0 + 2 * remI = q2 → cI.pc = loopPC → cI.data.regs regOne = 1 →
          cI.data.regs regKiWSub1 = w - 1 → cI.data.regs regSrcB = srcBase + (q2 + 1) →
          cI.data.regs regAPtr = srcBase + (k0 + 1) → cI.data.regs regCur = dstBase + k0 →
          cI.data.regs regTmp1 = c.data.mem (srcBase + k0) →
          cI.data.mem = writeWords c.data.mem dstBase ((List.range k0).map (kiShrWord w c.data.mem srcBase srcLen)) →
          cI.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + wordsFor w chLen) →
          cI.time + 17 * remI ≤ maxTime →
          ∃ cL : RAMCfg (linkRegs rChain r_A),
            ramExec (spec := spec) w p maxTime cI = ramExec (spec := spec) w p maxTime cL ∧
            cL.pc = remPC ∧ cL.data.regs regAPtr = srcBase + (q2 + 1) ∧ cL.data.regs regCur = dstBase + q2 ∧
            cL.data.regs regTmp1 = c.data.mem (srcBase + q2) ∧
            cL.data.mem = writeWords c.data.mem dstBase ((List.range q2).map (kiShrWord w c.data.mem srcBase srcLen)) ∧
            cL.queries = cI.queries ∧
            cL.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + wordsFor w chLen) ∧
            cL.time ≤ cI.time + 17 * remI ∧
            ∀ rg, rg ∉ ([regAPtr, regCur, regPaused, regTmp1, regTmp2] : List _) → cL.data.regs rg = cI.data.regs rg := by
        intro remI; induction remI with
        | zero => intro _ _ h1; omega
        | succ m ih =>
            intro k0 cI _ hSum hpcI hOI hW1I hSBI hAPI hCurI hT1I hMemI hTcI hTmI
            obtain ⟨b1, hs1, hpc1, hAP1, hCur1, hT2_1, hMem1, hq1, hTc1, ht1, hFr1⟩ :=
              shr1StepDyn_exec (spec := spec) (maxTime := maxTime) regTmp1 regTmp2 (reg_ne_of_val (by ki2_reg_val))
                (Or.inl rfl) (Or.inr rfl) hw2 hLoopS1 c.data.mem srcBase srcLen dstBase c.touched hPos
                hDisj hWordsFit hFitSrc hFitDst (by dsimp only [q2, q, chLen] at hSum ⊢; omega) cI hpcI hOI hW1I hAPI hCurI hT1I hMemI hTcI (by omega)
            obtain ⟨b2, hs2, hpc2, hAP2, hCur2, hT1_2, hMem2, hq2, hTc2, ht2, hFr2⟩ :=
              shr1StepDyn_exec (spec := spec) (maxTime := maxTime) regTmp2 regTmp1 (reg_ne_of_val (by ki2_reg_val))
                (Or.inr rfl) (Or.inl rfl) hw2 hLoopS2 c.data.mem srcBase srcLen dstBase c.touched hPos
                hDisj hWordsFit hFitSrc hFitDst (by dsimp only [q2, q, chLen] at hSum ⊢; omega) b1 hpc1
                ((hFr1 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hOI)
                ((hFr1 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hW1I)
                hAP1 hCur1 hT2_1 hMem1 hTc1 (by omega)
            have hSB2 : b2.data.regs regSrcB = srcBase + (q2 + 1) :=
              (hFr2 regSrcB (reg_not_mem_of_val (by ki2_reg_val))).trans
                ((hFr1 regSrcB (reg_not_mem_of_val (by ki2_reg_val))).trans hSBI)
            have hpBr : p[b2.pc]? = some (.branch (.lt regAPtr regSrcB) loopPC) := by
              rw [hpc2]; simpa [show loopPC + 8 + 8 = loopPC + 16 by omega] using hLoopBr 0 (by simp)
            cases m with
            | zero =>
                have hkEnd : k0 + 2 = q2 := by omega
                have d3 := dnq_branch_lt_false (w := w) (maxTime := maxTime) b2 hpBr (by rw [hAP2, hSB2]; omega) (by omega)
                exact ⟨_, hs1.trans (hs2.trans (d3.ramExec_eq (spec := spec))), by dsimp; rw [hpc2],
                  by rw [← hkEnd]; exact hAP2, by rw [← hkEnd]; exact hCur2, by rw [← hkEnd]; exact hT1_2,
                  by rw [← hkEnd]; exact hMem2, hq2.trans hq1, hTc2, by dsimp; omega,
                  fun rg hrg => (hFr2 rg hrg).trans (hFr1 rg hrg)⟩
            | succ m' =>
                let b3 : RAMCfg (linkRegs rChain r_A) := ⟨loopPC, b2.data, b2.time + 1, b2.queries, b2.touched⟩
                have d3 : DetNonQuery w p maxTime b2 b3 :=
                  dnq_branch_lt_true b2 hpBr (by rw [hAP2, hSB2]; omega) (by omega)
                obtain ⟨cL, hsRest, hpcL, hAPL, hCurL, hT1L, hMemL, hqL, hTcL, htL, hFrL⟩ :=
                  ih (k0 + 2) b3 (by omega) (by omega) rfl
                    ((hFr2 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans ((hFr1 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hOI))
                    ((hFr2 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans ((hFr1 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hW1I))
                    hSB2 (by simpa [show k0 + 2 + 1 = k0 + 1 + 2 by omega] using hAP2)
                    (by simpa [show k0 + 1 + 1 = k0 + 2 by omega] using hCur2)
                    (by simpa [show k0 + 1 + 1 = k0 + 2 by omega] using hT1_2)
                    (by simpa [show k0 + 1 + 1 = k0 + 2 by omega] using hMem2) hTc2 (by dsimp [b3]; omega)
                exact ⟨cL, hs1.trans (hs2.trans ((d3.ramExec_eq (spec := spec)).trans hsRest)), hpcL, hAPL, hCurL,
                  hT1L, hMemL, hqL.trans (hq2.trans hq1), hTcL, by dsimp [b3] at htL; omega,
                  fun rg hrg => (hFrL rg hrg).trans ((hFr2 rg hrg).trans (hFr1 rg hrg))⟩
      obtain ⟨cL, hsL, hpcL, hAPL, hCurL, hT1L, hMemL, hqL, hTcL, htL, hFrL⟩ :=
        hInd (q / 2) 0 s9 hQ2Pos (by omega) rfl
          ((hFrS8 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hOne)
          ((hFrS8 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hW1)
          hS8_SB hS8_AP (by simpa using hS8_Cur) (by simpa using hS8_T1)
          (by simp [s9, hS8_m, writeWords_nil]) hS8_Tc (by dsimp [s9]; omega)
      exact ⟨cL, (ds9.ramExec_eq (spec := spec)).trans hsL, hpcL, hAPL, hCurL, hT1L, hMemL,
        hqL.trans hS8_q, hTcL, by dsimp [s9] at htL; omega, hFrL⟩
  obtain ⟨cL, hsL, hpcL, hAPL, hCurL, hT1L, hMemL, hqL, hTcL, htL, hFrL⟩ := hLoopExec
  have hCL_Z : cL.data.regs regZero = 0 :=
    (hFrL regZero (reg_not_mem_of_val (by ki2_reg_val))).trans ((hFrS8 regZero (reg_not_mem_of_val (by ki2_reg_val))).trans hZero)
  have hCL_O : cL.data.regs regOne = 1 :=
    (hFrL regOne (reg_not_mem_of_val (by ki2_reg_val))).trans ((hFrS8 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hOne)
  have hCL_W : cL.data.regs regW = w :=
    (hFrL regW (reg_not_mem_of_val (by ki2_reg_val))).trans ((hFrS8 regW (reg_not_mem_of_val (by ki2_reg_val))).trans hW)
  have hCL_OL : cL.data.regs regOutLen = chLen := (hFrL regOutLen (reg_not_mem_of_val (by ki2_reg_val))).trans hS8_OL
  have hCL_T3 : cL.data.regs regTmp3 = rem2 := (hFrL regTmp3 (reg_not_mem_of_val (by ki2_reg_val))).trans hS8_T3
  have hCL_W1 : cL.data.regs regKiWSub1 = w - 1 :=
    (hFrL regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans ((hFrS8 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hW1)
  -- 3. Execute parity remainder (`rem2 ∈ {0, 1}`, `cL → cR` at `tailPC`)
  have hRemExec :
      ∃ cR : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime cL = ramExec (spec := spec) w p maxTime cR ∧
        cR.pc = tailPC ∧ cR.data.regs regCur = dstBase + q ∧ cR.data.regs regTmp1 = c.data.mem (srcBase + q) ∧
        cR.data.mem = writeWords c.data.mem dstBase ((List.range q).map (kiShrWord w c.data.mem srcBase srcLen)) ∧
        cR.queries = c.queries ∧
        cR.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + wordsFor w chLen) ∧
        2 * cR.time ≤ 2 * c.time + 17 * q + 21 ∧
        ∀ rg, rg ∉ ([regAPtr, regCur, regPaused, regTmp1, regTmp2] : List _) → cR.data.regs rg = cL.data.regs rg := by
    have hRemLt : rem2 < 2 := Nat.mod_lt q (by decide)
    rcases hR : rem2 with _ | _ | _
    · have hqEq : q = q2 := by omega
      have d := dnq_branch_eq_true (w := w) (maxTime := maxTime) cL
        (by rw [hpcL]; exact hRemBr 0 (by simp)) (by rw [hCL_T3, hCL_Z, hR]) (by omega)
      exact ⟨_, d.ramExec_eq (spec := spec), rfl, by rw [hqEq]; exact hCurL, by rw [hqEq]; exact hT1L,
        by rw [hqEq]; exact hMemL, hqL, hTcL, by dsimp; omega, fun _ _ => rfl⟩
    · have hqEq : q = q2 + 1 := by omega
      let r0 : RAMCfg (linkRegs rChain r_A) := ⟨remPC + 1, cL.data, cL.time + 1, cL.queries, cL.touched⟩
      have d0 : DetNonQuery w p maxTime cL r0 := by
        simpa [r0, hpcL] using dnq_branch_eq_false (w := w) (maxTime := maxTime) cL
          (by rw [hpcL]; exact hRemBr 0 (by simp)) (by rw [hCL_T3, hCL_Z, hR]; decide) (by omega)
      obtain ⟨r1, hs1, hpc1, _, hCur1, hT2_1, hMem1, hq1, hTc1, ht1, hFr1⟩ :=
        shr1StepDyn_exec (spec := spec) (maxTime := maxTime) regTmp1 regTmp2 (reg_ne_of_val (by ki2_reg_val))
          (Or.inl rfl) (Or.inr rfl) hw2 hRemStep c.data.mem srcBase srcLen dstBase c.touched hPos
          hDisj hWordsFit hFitSrc hFitDst (by dsimp only [q2, q, chLen] at hqEq ⊢; omega) r0 rfl hCL_O hCL_W1 hAPL hCurL hT1L hMemL hTcL (by dsimp [r0]; omega)
      have d2 := dnq_copy (w := w) (maxTime := maxTime) r1
        (by rw [hpc1]; simpa [show remPC + 1 + 8 = remPC + 9 by omega] using hRemCopy 0 (by simp)) hT2_1
        (by dsimp [r0] at ht1; omega)
      exact ⟨_, (d0.ramExec_eq (spec := spec)).trans (hs1.trans (d2.ramExec_eq (spec := spec))),
        by dsimp; rw [hpc1],
        by rw [hqEq]; simp [RAMData.set, Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regCur (r_A := r_A) ≠ regTmp1), hCur1],
        by rw [hqEq]; simp [RAMData.set], by rw [hqEq]; exact hMem1, hq1.trans hqL, hTc1,
        by dsimp [r0] at ht1 ⊢; omega, fun rg hrg => by
          have hNeT1 : rg ≠ regTmp1 := by simp only [List.mem_cons, not_or] at hrg; exact hrg.2.2.2.1
          simp [RAMData.set, Function.update_of_ne hNeT1]; exact hFr1 rg hrg⟩
    · omega
  obtain ⟨cR, hsR, hpcR, hCurR, hT1R, hMemR, hqR, hTcR, htR, hFrR⟩ := hRemExec
  have hCR_Z : cR.data.regs regZero = 0 := (hFrR regZero (reg_not_mem_of_val (by ki2_reg_val))).trans hCL_Z
  have hCR_O : cR.data.regs regOne = 1 := (hFrR regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hCL_O
  have hCR_W : cR.data.regs regW = w := (hFrR regW (reg_not_mem_of_val (by ki2_reg_val))).trans hCL_W
  have hCR_OL : cR.data.regs regOutLen = chLen := (hFrR regOutLen (reg_not_mem_of_val (by ki2_reg_val))).trans hCL_OL
  -- 4. Execute 7-instruction tail (`cR → cEnd` at `basePC + 43`)
  set rem := chLen % w
  have hRemLtW : rem < w := Nat.mod_lt chLen hw0
  have hFitRem : Fits w rem := by unfold Fits; have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  let t1 : RAMCfg (linkRegs rChain r_A) := ⟨tailPC + 1, cR.data.set regTmp2 rem, cR.time + 1, cR.queries, cR.touched⟩
  have dt1 : DetNonQuery w p maxTime cR t1 := by
    simpa [t1, hpcR] using AutoFlatlinkStep.dnq_bin (w := w) (maxTime := maxTime) (v := rem) cR
      (by rw [hpcR]; simpa using hTail 0 (by simp)) (by simp [RAMBinOp.eval, hCR_OL, hCR_W, rem]) hFitRem (by omega)
  by_cases hRemZ : rem = 0
  · have hWfEq : wordsFor w (srcLen - 1) = q := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      have hdm := Nat.div_add_mod chLen w; dsimp only [q, rem, chLen] at hdm hRemZ ⊢
      cases hQ : (srcLen - 1) / w with
      | zero => rw [hQ, Nat.mul_zero, hRemZ] at hdm; rw [show srcLen - 1 = 0 by omega, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
      | succ k =>
          rw [hQ, hRemZ, Nat.add_zero] at hdm
          have hEq : srcLen - 1 + w - 1 = (w - 1) + (k + 1) * w := by rw [Nat.mul_comm] at hdm; omega
          rw [hEq, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have dt2 := dnq_branch_eq_true (w := w) (maxTime := maxTime) t1 (hTail 1 (by simp))
      (by simp [t1, RAMData.set, Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regZero (r_A := r_A) ≠ regTmp2), hCR_Z, hRemZ])
      (by dsimp [t1]; omega)
    have hPackEq : packBits w ((unpackWords w c.data.mem srcBase srcLen).drop 1) =
        (List.range q).map (kiShrWord w c.data.mem srcBase srcLen) := by
      rw [packBits_drop1_ofFn (by omega)]
      exact List.ext_getElem (by simp [hWfEq]) fun k _ _ => by simp
    refine ⟨_, (dSetup8.ramExec_eq (spec := spec)).trans (hsL.trans (hsR.trans ((dt1.trans dt2).ramExec_eq (spec := spec)))), rfl,
      by simp [t1, RAMData.set, Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regOutLen (r_A := r_A) ≠ regTmp2), hCR_OL, chLen],
      by change cR.data.mem = _; rw [hMemR, hPackEq], hqR, hTcR, by dsimp [t1]; omega, fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (by simp [t1, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2.1] : t1.data.regs rg = cR.data.regs rg).trans
          ((hFrR rg (by simp [hrg])).trans ((hFrL rg (by simp [hrg])).trans (hFrS8 rg (by simp [hrg]))))⟩
  · have hRemPos : 0 < rem := Nat.pos_of_ne_zero hRemZ
    have hWfEq : wordsFor w (srcLen - 1) = q + 1 := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      have hdm := Nat.div_add_mod chLen w; dsimp only [q, rem, chLen] at hdm hRemPos hRemLtW ⊢
      have hEq : srcLen - 1 + w - 1 = ((srcLen - 1) % w - 1) + ((srcLen - 1) / w + 1) * w := by
        rw [Nat.succ_mul]; rw [Nat.mul_comm] at hdm; omega
      rw [hEq, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hPowRem : 2 ^ rem < 2 ^ w := Nat.pow_lt_pow_right (by decide) hRemLtW
    have hPowRemPos : 0 < 2 ^ rem := Nat.two_pow_pos rem
    have hLastFit : c.data.mem (srcBase + q) < 2 ^ w := hWordsFit q (by omega)
    let vLast := c.data.mem (srcBase + q) >>> 1; let maskR := 2 ^ rem - 1; let wTail := vLast &&& maskR
    have hFitVLast : Fits w vLast := by unfold Fits; dsimp only [vLast]; rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    have hFitTail : Fits w wTail := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    let tail6 : RAMProgram (linkRegs rChain r_A) :=
      [.branch (.eq regTmp2 regZero) (basePC + 43), .bin .shiftRight regTmp1 regTmp1 regOne,
       .bin .shiftLeft regTmp2 regOne regTmp2, .bin .sub regTmp2 regTmp2 regOne,
       .bin .and regTmp1 regTmp1 regTmp2, .store regCur regTmp1]
    have hPTail6 : ProgAt p (tailPC + 1) tail6 := by
      have h := ProgAt.split_append (s₁ := [.bin .mod regTmp2 regOutLen regW]) (s₂ := tail6) hTail; exact h.2
    have hOK6 : straightRunOK w tail6 t1 := by
      ki2_simp_regs [tail6, t1, hCR_Z, hT1R, hCR_O, Nat.shiftLeft_eq]
      exact ⟨by omega, hFitVLast, by unfold Fits; simpa using hPowRem, by unfold Fits; omega, by simpa [wTail, vLast, maskR] using hFitTail, trivial, trivial⟩
    let cEnd := straightCfgRun tail6 t1
    have dTail6 := straightCfgRun_dnq (w := w) (maxTime := maxTime) tail6 t1 hPTail6 rfl (by simp [tail6, t1]; omega) hOK6
    have hPackEq : packBits w ((unpackWords w c.data.mem srcBase srcLen).drop 1) =
        (List.range q).map (kiShrWord w c.data.mem srcBase srcLen) ++ [wTail] := by
      dsimp only [wTail, vLast, maskR, q, rem, chLen]
      rw [packBits_drop1_ofFn (by omega), (kiShrWord_tail hw2 c.data.mem srcBase srcLen hPos hRemPos).symm]
      refine List.ext_getElem (by dsimp only [q, chLen] at hWfEq; simp [hWfEq]) fun k h1 _ => ?_
      rw [List.getElem_ofFn]
      by_cases hk : k < q
      · rw [List.getElem_append_left (by dsimp only [q, chLen] at hk; simp [hk]), List.getElem_map, List.getElem_range]
      · have hkEq : k = q := by rw [List.length_ofFn, hWfEq] at h1; omega
        subst hkEq; rw [List.getElem_append_right (by dsimp only [q, chLen]; simp)]; dsimp only [q, chLen]; simp
    refine ⟨cEnd, (dSetup8.ramExec_eq (spec := spec)).trans (hsL.trans (hsR.trans ((dt1.trans dTail6).ramExec_eq (spec := spec)))),
      by rw [straightCfgRun_pc tail6 t1 (by simp [tail6, instrStraightTag])]; dsimp [t1, tailPC, tail6],
      (straightCfgRun_reg_frame tail6 t1 regOutLen (reg_not_mem_of_val (by simp only [tail6]; ki2_reg_val))).trans
        (by ki2_simp_regs [t1, hCR_OL, chLen]),
      by ki2_simp_regs [cEnd, tail6, t1, hT1R, hCR_O, hCurR, Nat.shiftLeft_eq]
         change Function.update cR.data.mem (dstBase + q) (vLast &&& (1 * 2 ^ rem - 1)) = _
         rw [Nat.one_mul, hMemR, hPackEq, writeWords_snoc2]; simp [wTail, maskR],
      (straightCfgRun_queries tail6 t1).trans hqR,
      fun a ha => by
        ki2_simp_regs_at ha [cEnd, tail6, t1, hCurR, Finset.mem_insert]
        rcases ha with rfl | haR
        · dsimp only [dstBase, chLen, srcLen] at hWfEq ⊢
          exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by rw [hWfEq]; omega⟩)
        · exact hTcR haR,
      by rw [straightCfgRun_time tail6 t1 (by simp [tail6, instrStraightTag])]; dsimp [t1, tail6, chLen, srcLen] at hWfEq ⊢; omega,
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        refine (straightCfgRun_reg_frame tail6 t1 rg (by simp [tail6, writtenRegs, instrWrittenRegs, hrg])).trans ?_
        exact (by simp [t1, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2.1] : t1.data.regs rg = cR.data.regs rg).trans
          ((hFrR rg (by simp [hrg])).trans ((hFrL rg (by simp [hrg])).trans (hFrS8 rg (by simp [hrg]))))⟩

/-- Execute Stage-1 boot of `kiClose2Prog1` (`constBootHeader` + `kiClose2Seg0_1` + `ki2Boot1Code`),
landing at `initPC` with `GlobalStateInv`, `regKiMode = 2`, all `regKi*` initialized, `stageBank w j`
loaded with `xBits`, all other memory `0`, in `≤ 11 * wordsFor w ramWireMin + 40` steps. -/
theorem ki2Boot1_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime bootPC initPC qFuel₁ cnt0 cnt1 qPrimR cExec : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hPBoot : ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec 0 0))
    (hPSeg0 : ProgAt p 6 [ .const regW w, .jump bootPC ])
    (hPKiBoot : ProgAt p bootPC (ki2Boot1Code w j qFuel₁ cnt0 cnt1 qPrimR initPC bootPC))
    (hQF : Fits w qFuel₁) (hC0 : Fits w cnt0) (hC1 : Fits w cnt1) (hQP : Fits w qPrimR)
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
      c_init.data.regs regKiFuel = qFuel₁ ∧
      c_init.data.regs regKiRem0 = cnt0 ∧
      c_init.data.regs regKiRem1 = cnt1 ∧
      c_init.data.regs regKiPrimRem = qPrimR ∧
      c_init.data.regs regKiMode = 2 ∧
      c_init.data.regs regBank = stageBank w j ∧
      c_init.data.regs regKiSavePh = 0 ∧
      (∀ cls : Fin 4, c_init.data.regs (capReg cls) = (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) ∧
      (∀ k : Fin r_A, c_init.data.regs (fA k) = 0) ∧
      (∀ i : Fin rChain, (i.val < 100 ∨ 112 ≤ i.val) → c_init.data.regs (fR i) = 0) ∧
      (∀ u < bankSz w, c_init.data.mem (stageBank w j + u) =
        (writeWords (fun _ => 0) 0 (xBits.length :: packBits w xBits)) u) ∧
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c_init.data.mem addr = 0) := by
  have hw64 := G_geom.hw_lo; have hw192 := G_geom.hw_hi; have hPow := G_geom.pow_eq
  obtain ⟨_, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  let nW := 1 + wordsFor w ramWireMin
  let pairs13 : List (Fin (linkRegs rChain r_A) × ℕ) :=
    [(regKi3, 3), (regKiWSub1, w - 1), (regKiMask, 2 ^ (w - 1) - 1), (regKiFuel, qFuel₁),
     (regKiRem0, cnt0), (regKiRem1, cnt1), (regKiPrimRem, qPrimR), (regKiMode, 2),
     (regBank, stageBank w j), (regKiSavePh, 0), (regSrcB, 0), (regOutPtr, stageBank w j), (regOutLen, nW)]
  have hND13 : (pairs13.map Prod.fst).Nodup := ki_nodup_of_val_map (by simp only [pairs13]; ki2_reg_val)
  have hFitW : Fits w w := ki_fits_of_lt_64 hw64 (by omega)
  have hFitMask : Fits w (2 ^ (w - 1) - 1) := by
    unfold Fits; have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  obtain ⟨c_init, hs, hG, hpc, hq, ht, hAt, hCaps, hZeroOther, hMemIn, hMemOut⟩ :=
    kiBoot_common_exec (spec := spec) (maxTime := maxTime) j G_geom pairs13 (by simp [pairs13]) hND13
      (by intro kv hkv; simp only [pairs13, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ki_fits_of_lt_64 hw64 (show 3 < 2 ^ 64 by decide)
          · unfold Fits at hFitW ⊢; omega
          · exact hFitMask
          · exact hQF
          · exact hC0
          · exact hC1
          · exact hQP
          · exact ki_fits_of_lt_64 hw64 (show 2 < 2 ^ 64 by decide)
          · unfold Fits; omega
          · exact Nat.two_pow_pos w
          · exact Nat.two_pow_pos w
          · unfold Fits; omega
          · unfold Fits; dsimp [nW]; omega)
      ⟨reg_not_mem_of_val (by simp only [pairs13]; ki2_reg_val),
       reg_not_mem_of_val (by simp only [pairs13]; ki2_reg_val),
       reg_not_mem_of_val (by simp only [pairs13]; ki2_reg_val),
       fun cls => reg_not_mem_of_val (by simp only [pairs13]; ki2_reg_val)⟩
      (by simpa [pairs13] using applyConsts_getElem_of_nodup (Function.update (fun _ => 0) regW w) pairs13 10 (by simp [pairs13]) hND13)
      (by simpa [pairs13] using applyConsts_getElem_of_nodup (Function.update (fun _ => 0) regW w) pairs13 11 (by simp [pairs13]) hND13)
      (by simpa [pairs13] using applyConsts_getElem_of_nodup (Function.update (fun _ => 0) regW w) pairs13 12 (by simp [pairs13]) hND13)
      hPBoot hPSeg0 (by simpa [pairs13, nW, constInstrs, ki2Boot1Code, List.append_assoc] using hPKiBoot)
      hCap0 hCap1 (Nat.two_pow_pos w) (Nat.two_pow_pos w) hInBank hXLen hLoad hTime
  refine ⟨c_init, hs, hG, hpc, hq, ht,
    hAt 0 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hAt 1 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hAt 2 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hAt 3 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hAt 4 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hAt 5 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hAt 6 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hAt 7 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hAt 8 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hAt 9 (by simp [pairs13]) (reg_not_mem_of_val (by dsimp only [pairs13]; ki2_reg_val)),
    hCaps,
    fun k => hZeroOther (fA k) (reg_not_mem_of_val (by ki2_reg_val)) (fun cls => reg_ne_of_val (by ki2_reg_val))
      (reg_not_mem_of_val (by simp only [pairs13]; ki2_reg_val)),
    fun i hi => hZeroOther (fR i) (reg_not_mem_of_val (by ki2_reg_val)) (fun cls => reg_ne_of_val (by ki2_reg_val))
      (reg_not_mem_of_val (by simp only [pairs13]; ki2_reg_val)),
    hMemIn, hMemOut⟩

set_option maxHeartbeats 600000 in
/-- Execute `ki2PreExitCode` (`113` instrs) on `outBits`:
* `outBits = []` → jumps to `abortPC` (`1` step).
* `outBits = true :: chBits` → sets `regKiMode := 1`, backs up Bank `0` `[0 .. 1 + wordsFor w ramWireMin)`
  to `kiBank0BakSlot w slotWords`, strips bit `0` into `hubBuf1Addr w`, and halts immediately with `chBits`.
* `outBits = false :: respBits` → if `n < respBits.length` jumps to `abortPC` (`7` steps), else
  strips bit `0` into `kiInSlot w slotWords`, sets `regAPtr := kiInSlot w slotWords`,
  `regALen := respBits.length`, and jumps to `subQRetPC`. -/
theorem ki2PreExit_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords n maxTime abortPC subQRetPC basePC : ℕ}
    (G_geom : BankGeom w slotWords) (j : Fin 8)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hProg : ProgAt p basePC (ki2PreExitCode w slotWords n abortPC subQRetPC basePC))
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    (hSlotN : wordsFor w n ≤ slotWords)
    (hFitN : Fits w n)
    (c : RAMCfg (linkRegs rChain r_A))
    (hG : GlobalStateInv w c)
    (hpc : c.pc = basePC)
    (hW1 : c.data.regs regKiWSub1 = w - 1)
    {outBits : List Bool}
    (hFitLen : Fits w outBits.length)
    (hAL : c.data.regs regALen = outBits.length)
    (hAPGe : stageBank w j ≤ c.data.regs regAPtr)
    (hAPEnd : c.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) outBits.length = outBits)
    (hTime : match outBits with
      | [] => c.time + 1 ≤ maxTime
      | true :: chBits => 2 * c.time + 14 * wordsFor w ramWireMin + 19 * wordsFor w chBits.length + 78 ≤ 2 * maxTime
      | false :: respBits =>
          if n < respBits.length then c.time + 7 ≤ maxTime
          else 2 * c.time + 17 * wordsFor w respBits.length + 58 ≤ 2 * maxTime) :
    match outBits with
    | [] =>
        ∃ c' : RAMCfg (linkRegs rChain r_A),
          ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
          GlobalStateInv w c' ∧ c'.pc = abortPC ∧ c'.time ≤ c.time + 1 ∧ c'.queries = c.queries ∧
          c'.data.regs regKiMode = c.data.regs regKiMode
    | true :: chBits =>
        ∃ cEnd : RAMCfg (linkRegs rChain r_A),
          ramExec (spec := spec) w p maxTime c = pure (some (chBits, cEnd)) ∧
          cEnd.data.regs regKiMode = 1 ∧
          (∀ a < 1 + wordsFor w ramWireMin,
            cEnd.data.mem (kiBank0BakSlot w slotWords + a) = c.data.mem a) ∧
          (∀ a, (a < kiBank0BakSlot w slotWords ∨ kiBank0BakSlot w slotWords + (1 + wordsFor w ramWireMin) ≤ a) →
            (a < hubBuf1Addr w ∨ hubBuf1Addr w + wordsFor w chBits.length ≤ a) →
            cEnd.data.mem a = c.data.mem a) ∧
          (∀ a, cEnd.data.mem a < 2 ^ w) ∧
          (∀ a ∈ cEnd.touched, a < 15 * bankSz w) ∧
          cEnd.queries = c.queries ∧
          (∀ rg, rg ∉ ([regKiMode, regAPtr, regALen, regSrcB, regOutPtr, regOutLen, regCur,
            regPaused, regTmp1, regTmp2, regTmp3] : List _) → cEnd.data.regs rg = c.data.regs rg)
    | false :: respBits =>
        if n < respBits.length then
          ∃ c' : RAMCfg (linkRegs rChain r_A),
            ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
            GlobalStateInv w c' ∧ c'.pc = abortPC ∧ c'.time ≤ c.time + 7 ∧ c'.queries = c.queries ∧
            c'.data.regs regKiMode = c.data.regs regKiMode
        else
          ∃ c' : RAMCfg (linkRegs rChain r_A),
            ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
            GlobalStateInv w c' ∧
            c'.pc = subQRetPC ∧
            c'.data.regs regAPtr = kiInSlot w slotWords ∧
            c'.data.regs regALen = respBits.length ∧
            unpackWords w c'.data.mem (kiInSlot w slotWords) respBits.length = respBits ∧
            (∀ a, (a < kiInSlot w slotWords ∨ kiInSlot w slotWords + wordsFor w respBits.length ≤ a) →
              c'.data.mem a = c.data.mem a) ∧
            c'.queries = c.queries ∧
            2 * c'.time ≤ 2 * c.time + 17 * wordsFor w respBits.length + 58 ∧
            (∀ rg, rg ∉ ([regAPtr, regALen, regSrcB, regOutPtr, regOutLen, regCur,
              regPaused, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg) := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4); have hSlotHi := G_geom.hSlot_fit
  obtain ⟨hBankGe4, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  let nW := 1 + wordsFor w ramWireMin
  have hBakGe : 14 * bankSz w ≤ kiBank0BakSlot w slotWords := by unfold kiBank0BakSlot slotBase; omega
  have hBakEnd : kiBank0BakSlot w slotWords + nW ≤ 15 * bankSz w := by unfold kiBank0BakSlot slotBase; dsimp [nW]; omega
  have hInGe : 14 * bankSz w ≤ kiInSlot w slotWords := by unfold kiInSlot slotBase; omega
  have hInEnd : kiInSlot w slotWords + slotWords ≤ 15 * bankSz w := by unfold kiInSlot slotBase; omega
  unfold ki2PreExitCode at hProg
  obtain ⟨hP7, hPFPost0⟩ := ProgAt.split_append hProg
  obtain ⟨hP6, hPFShr0⟩ := ProgAt.split_append hP7
  obtain ⟨hP5, hPFPre0⟩ := ProgAt.split_append hP6
  obtain ⟨hP4, hPTPost0⟩ := ProgAt.split_append hP5
  obtain ⟨hP3, hPTShr0⟩ := ProgAt.split_append hP4
  obtain ⟨hP2, hPTSetO0⟩ := ProgAt.split_append hP3
  obtain ⟨hP1, hPTCopy0⟩ := ProgAt.split_append hP2
  obtain ⟨hPHead, hPTPre0⟩ := ProgAt.split_append hP1
  cases outBits with
  | nil =>
      dsimp only at hAL hTime ⊢
      have d := dnq_branch_eq_true (w := w) (maxTime := maxTime) c
        (by rw [hpc]; simpa using hPHead 0 (by simp)) (by rw [hAL, hG.hZero]; rfl) hTime
      exact ⟨_, d.ramExec_eq (spec := spec), ⟨hG.hZero, hG.hOne, hG.hW, hG.hMemFits, hG.hTouched, hG.hCapsFit⟩, rfl, le_rfl, rfl, rfl⟩
  | cons hd tl =>
      have hWfPos : 1 ≤ wordsFor w (hd :: tl).length :=
        Nat.succ_le_of_lt (by simpa using wordsFor_gt_div_of_lt hw0 (by simp : 1 ≤ (hd :: tl).length))
      have hBit0 : (c.data.mem (c.data.regs regAPtr)).testBit 0 = hd := by
        have hget := unpackWords_getElem hw0 c.data.mem (c.data.regs regAPtr) (hd :: tl).length 0 (by simp)
        simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero] at hget
        have h0 : (unpackWords w c.data.mem (c.data.regs regAPtr) (hd :: tl).length)[0]? = some hd := by rw [hUnp]; rfl
        have h1 : (unpackWords w c.data.mem (c.data.regs regAPtr) (hd :: tl).length)[0]? =
            some ((unpackWords w c.data.mem (c.data.regs regAPtr) (hd :: tl).length)[0]'(by rw [unpackWords_length hw0]; simp)) :=
          List.getElem?_eq_getElem _
        rw [← hget]; exact Option.some.inj (h1.symm.trans h0)
      have hFitAnd1 : Fits w (c.data.mem (c.data.regs regAPtr) &&& 1) :=
        Nat.lt_of_le_of_lt Nat.and_le_right (ki_fits_of_lt_64 hw64 (by decide))
      have hT4 : c.time + 4 ≤ maxTime := by cases hd <;> dsimp only at hTime <;> [split_ifs at hTime <;> omega; omega]
      let w0 := c.data.mem (c.data.regs regAPtr)
      let head3 : RAMProgram (linkRegs rChain r_A) :=
        [.branch (.eq regALen regZero) abortPC, .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne]
      have hHead3OK : straightRunOK w head3 c := by
        simp only [head3, straightRunOK, straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_self, Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regOne (r_A := r_A) ≠ regTmp1),
          hAL, hG.hZero, hG.hOne]
        exact ⟨by simp, trivial, hFitAnd1, trivial⟩
      let c3 := straightCfgRun head3 c
      have hC3_fr : ∀ rg, rg ≠ regTmp1 → c3.data.regs rg = c.data.regs rg := fun rg hne =>
        straightCfgRun_reg_frame head3 c rg (by simp [head3, writtenRegs, instrWrittenRegs, hne])
      have hT1_3 : c3.data.regs regTmp1 = w0 &&& 1 := by
        simp [c3, head3, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regOne (r_A := r_A) ≠ regTmp1), hG.hOne, w0]
      have hTcC3 : ∀ a ∈ c3.touched, a < 15 * bankSz w := fun a ha => by
        simp only [c3, head3, straightCfgRun, straightCfgStep, Finset.mem_insert] at ha
        rcases ha with rfl | haC; omega; exact hG.hTouched a haC
      have hC3_m : c3.data.mem = c.data.mem := straightCfgRun_mem head3 c (by simp [head3, instrNoStore])
      have hC3_q : c3.queries = c.queries := straightCfgRun_queries head3 c
      have hC3_t : c3.time = c.time + 3 := straightCfgRun_time head3 c (by simp [head3, instrStraightTag])
      cases hd with
      | true =>
          dsimp only at hTime ⊢
          have hAnd1Ne : w0 &&& 1 ≠ 0 := fun h => absurd ((and_one_eq_zero_iff w0).1 h) (by rw [hBit0]; decide)
          have dHead4 := straightCfgRun_dnq (w := w) (maxTime := maxTime)
            (head3 ++ [.branch (.eq regTmp1 regZero) (basePC + 63)]) c hPHead hpc (by simp [head3]; omega)
            (by simp only [head3, List.cons_append, List.nil_append, straightRunOK, straightStepOK, straightCfgStep,
                  RAMData.set, RAMBinOp.eval, Function.update_self,
                  Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regOne (r_A := r_A) ≠ regTmp1),
                  Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regZero (r_A := r_A) ≠ regTmp1),
                  hAL, hG.hZero, hG.hOne]
                exact ⟨by simp, trivial, hFitAnd1, hAnd1Ne, trivial⟩)
          let c4 := straightCfgRun (head3 ++ [.branch (.eq regTmp1 regZero) (basePC + 63)]) c
          have hc4_eq : c4 = ⟨basePC + 4, c3.data, c.time + 4, c.queries, c3.touched⟩ := by
            dsimp only [c4, c3, head3, List.cons_append, List.nil_append, straightCfgRun, straightCfgStep]; rw [hpc]
          let pT4 : List (Fin (linkRegs rChain r_A) × ℕ) :=
            [(regKiMode, 1), (regSrcB, 0), (regOutPtr, kiBank0BakSlot w slotWords), (regTmp3, nW)]
          have hND4 : (pT4.map Prod.fst).Nodup := ki_nodup_of_val_map (by simp only [pT4]; ki2_reg_val)
          let c8 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 8, ⟨applyConsts c4.data.regs pT4, c4.data.mem⟩, c4.time + 4, c4.queries, c4.touched⟩
          have dC8 : DetNonQuery w p maxTime c4 c8 :=
            constInstrs_dnq pT4 c4 (by simpa [pT4, constInstrs, nW] using hPTPre0) (by rw [hc4_eq]) (by
              intro kv hkv; simp only [pT4, List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl | rfl | rfl | rfl
              · dsimp only; exact ki_fits_of_lt_64 hw64 (by decide)
              · exact Nat.two_pow_pos w
              · unfold Fits; omega
              · unfold Fits; dsimp [nW]; omega) (by rw [hc4_eq]; simp [pT4]; omega)
          have hFrC8 : ∀ rg, rg ∉ ([regKiMode, regSrcB, regOutPtr, regTmp1, regTmp3] : List _) → c8.data.regs rg = c.data.regs rg := fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            refine (applyConsts_eq_of_not_mem_fst _ pT4 rg (by simp [pT4, hrg])).trans ?_
            rw [hc4_eq]; exact hC3_fr rg hrg.2.2.2.1
          have hC8_at : ∀ i (hi : i < pT4.length), c8.data.regs (pT4[i]'hi).1 = (pT4[i]'hi).2 :=
            fun i hi => applyConsts_getElem_of_nodup c4.data.regs pT4 i hi hND4
          have hSrc8 : c8.data.regs regSrcB = 0 := hC8_at 1 (by simp [pT4])
          have hDst8 : c8.data.regs regOutPtr = kiBank0BakSlot w slotWords := hC8_at 2 (by simp [pT4])
          have hCnt8 : c8.data.regs regTmp3 = nW := hC8_at 3 (by simp [pT4])
          have hCRegs : CopyWordsRegs (r := linkRegs rChain r_A) regSrcB regOutPtr regTmp3 regOne regCur regTmp1 regTmp2 :=
            ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
             sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
             sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
             sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩
          obtain ⟨c9, hs9, hpc9, hMem9, hq9, hTc9, ht9, hFr9⟩ :=
            copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) hCRegs (by simpa [Nat.add_assoc] using hPTCopy0) c8 rfl
              ((hFrC8 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hOne)
              (by rw [hSrc8, hDst8, hCnt8]; left; omega) (by rw [hSrc8, hCnt8]; unfold Fits; dsimp [nW]; omega)
              (by rw [hDst8, hCnt8]; unfold Fits; omega) (by rw [hCnt8]; dsimp [c8]; rw [hc4_eq]; dsimp [nW]; omega)
          let c10 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 17, c9.data.set regOutPtr (hubBuf1Addr w), c9.time + 1, c9.queries, c9.touched⟩
          have d10 : DetNonQuery w p maxTime c9 c10 := by
            simpa [c10, hpc9] using dnq_const (w := w) (maxTime := maxTime) c9
              (by rw [hpc9]; simpa [copyWordsCode_length, Nat.add_assoc] using hPTSetO0 0 (by simp))
              (by unfold Fits hubBuf1Addr; omega) (by rw [hCnt8] at ht9; dsimp [c8, nW] at ht9; rw [hc4_eq] at ht9; dsimp at ht9; omega)
          have hFrC10 : ∀ rg, rg ∉ ([regKiMode, regSrcB, regOutPtr, regCur, regTmp1, regTmp2, regTmp3] : List _) →
              c10.data.regs rg = c.data.regs rg := fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            exact (by simp [c10, RAMData.set, Function.update_of_ne hrg.2.2.1] : c10.data.regs rg = c9.data.regs rg).trans
              ((hFr9 rg hrg.2.2.2.1 hrg.2.2.2.2.1 hrg.2.2.2.2.2.1).trans (hFrC8 rg (by simp [hrg])))
          have hAP10 : c10.data.regs regAPtr = c.data.regs regAPtr := hFrC10 regAPtr (reg_not_mem_of_val (by ki2_reg_val))
          have hAL10 : c10.data.regs regALen = (true :: tl).length := (hFrC10 regALen (reg_not_mem_of_val (by ki2_reg_val))).trans hAL
          have hOP10 : c10.data.regs regOutPtr = hubBuf1Addr w := by simp [c10, RAMData.set]
          have hMem10_stage : ∀ a, stageBank w j ≤ a → a < stageBank w j + bankSz w → c10.data.mem a = c.data.mem a := fun a h1 h2 => by
            change c9.data.mem a = _; rw [hMem9, hSrc8, hDst8, hCnt8]; unfold copyWordsMem
            simp only [show ¬(kiBank0BakSlot w slotWords ≤ a ∧ a < kiBank0BakSlot w slotWords + nW) by omega, ↓reduceIte]
            dsimp [c8]; rw [hc4_eq]; exact congrFun hC3_m a
          have hWfTlLe : wordsFor w tl.length ≤ bankSz w := le_trans (wordsFor_mono w (by simp : tl.length ≤ (true :: tl).length)) (by omega)
          obtain ⟨c11, hs11, hpc11, hOL11, hMem11, hq11, hTc11, ht11, hFr11⟩ :=
            shr1FromRegCode_exec (spec := spec) (w := w) (maxTime := maxTime) hw64
              (by simpa [copyWordsCode_length, Nat.add_assoc] using hPTShr0) c10 rfl
              ((hFrC10 regZero (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hZero)
              ((hFrC10 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hOne)
              ((hFrC10 regW (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hW)
              ((hFrC10 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hW1)
              (by rw [hAL10]; simp) (by rw [hAL10]; exact hFitLen)
              (fun k hk => by rw [hAL10] at hk; rw [hAP10, hMem10_stage _ (by omega) (by omega)]; exact hG.hMemFits _)
              (Or.inl (by rw [hAP10, hAL10, hOP10]; unfold hubBuf1Addr; omega))
              (by rw [hAP10, hAL10]; unfold Fits; omega)
              (by rw [hOP10, hAL10]; simp only [List.length_cons, Nat.add_sub_cancel]; unfold Fits hubBuf1Addr; omega)
              (by rw [hAL10]; simp only [List.length_cons, Nat.add_sub_cancel]
                  rw [hCnt8] at ht9; dsimp [c10, c8, nW] at ht9 ⊢; rw [hc4_eq] at ht9; dsimp at ht9; omega)
          have hOL11' : c11.data.regs regOutLen = tl.length := by rw [hOL11, hAL10]; simp
          have hMem11Eq : c11.data.mem = writeWords c10.data.mem (hubBuf1Addr w) (packBits w tl) := by
            rw [hMem11, hAP10, hAL10, hOP10,
              (unpackWords_congr w (c.data.regs regAPtr) (true :: tl).length fun u hu => hMem10_stage _ (by omega) (by omega)).trans hUnp]; rfl
          have ht11' : 2 * c11.time ≤ 2 * c.time + 14 * wordsFor w ramWireMin + 17 * wordsFor w tl.length + 70 := by
            rw [hAL10] at ht11; simp only [List.length_cons, Nat.add_sub_cancel] at ht11
            rw [hCnt8] at ht9; dsimp [c10, c8, nW] at ht9 ht11; rw [hc4_eq] at ht9; dsimp at ht9; omega
          let postT2 : RAMProgram (linkRegs rChain r_A) := [.const regAPtr (hubBuf1Addr w), .copy regALen regOutLen]
          obtain ⟨hPTPost2, hPTHalt⟩ := ProgAt.split_append (s₁ := postT2) (s₂ := [.halt regAPtr regALen])
            (by simpa [postT2, copyWordsCode_length, shr1FromRegCode_length, Nat.add_assoc] using hPTPost0)
          let c13 := straightCfgRun postT2 c11
          have dPostT := straightCfgRun_dnq (w := w) (maxTime := maxTime) postT2 c11 hPTPost2 hpc11
            (by simp [postT2]; omega) ⟨by simp [straightStepOK, Fits, hubBuf1Addr]; omega, trivial, trivial⟩
          let cEnd : RAMCfg (linkRegs rChain r_A) :=
            ⟨c13.pc, c13.data, c13.time + 1 + wordsFor w tl.length, c13.queries,
             c13.touched ∪ Finset.Ico (hubBuf1Addr w) (hubBuf1Addr w + wordsFor w tl.length)⟩
          have hC13_pc : c13.pc = basePC + 62 := by rw [straightCfgRun_pc postT2 c11 (by simp [postT2, instrStraightTag]), hpc11]; rfl
          have hC13_t : c13.time = c11.time + 2 := straightCfgRun_time postT2 c11 (by simp [postT2, instrStraightTag])
          have hC13_AP : c13.data.regs regAPtr = hubBuf1Addr w := by
            simp [c13, postT2, straightCfgRun, straightCfgStep, RAMData.set,
              Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regAPtr (r_A := r_A) ≠ regALen)]
          have hC13_AL : c13.data.regs regALen = tl.length := by
            simp [c13, postT2, straightCfgRun, straightCfgStep, RAMData.set,
              Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regOutLen (r_A := r_A) ≠ regAPtr), hOL11']
          have hsHalt : ramExec (spec := spec) w p maxTime c13 = pure (some (tl, cEnd)) := by
            rw [ramExec_step w p maxTime c13 (by omega)]
            have hp2 : p[basePC + 62]? = some (.halt regAPtr regALen) := by simpa [postT2, Nat.add_assoc] using hPTHalt 0 (by simp)
            have hUnp13 : unpackWords w c13.data.mem (hubBuf1Addr w) tl.length = tl := by
              change unpackWords w c11.data.mem (hubBuf1Addr w) tl.length = tl
              rw [hMem11Eq, unpackWords_writeWords_packBits hw0]
            have hFitH : Fits w (hubBuf1Addr w + wordsFor w tl.length) := by unfold Fits hubBuf1Addr; omega
            have hLeT : c13.time + (1 + wordsFor w tl.length) ≤ maxTime := by omega
            have hLeEnd : cEnd.time ≤ maxTime := by dsimp [cEnd]; omega
            unfold ramStepWithin ramStep
            simp only [hC13_pc, hp2, ramInstrPreCost, hC13_AL, hC13_AP, hFitH, hUnp13, cEnd, Nat.add_assoc]
            simp only [hLeT, ↓reduceIte, pure_bind]
          have hC8_m : c8.data.mem = c.data.mem := by dsimp [c8]; rw [hc4_eq]; exact hC3_m
          have hMode8 : c8.data.regs regKiMode = 1 := hC8_at 0 (by simp [pT4])
          refine ⟨cEnd, ((dHead4.trans dC8).ramExec_eq (spec := spec)).trans
              (hs9.trans ((d10.ramExec_eq (spec := spec)).trans (hs11.trans ((dPostT.ramExec_eq (spec := spec)).trans hsHalt)))),
            (straightCfgRun_reg_frame postT2 c11 regKiMode (reg_not_mem_of_val (by simp only [postT2]; ki2_reg_val))).trans
              ((hFr11 regKiMode (reg_not_mem_of_val (by ki2_reg_val))).trans
                (by simp [c10, RAMData.set, Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regKiMode (r_A := r_A) ≠ regOutPtr),
                      hFr9 regKiMode (reg_ne_of_val (by ki2_reg_val)) (reg_ne_of_val (by ki2_reg_val)) (reg_ne_of_val (by ki2_reg_val)),
                      hMode8])),
            fun a ha => by
              change c11.data.mem _ = _
              rw [hMem11Eq, writeWords_out _ _ _ _ (by rw [packBits_length hw0]; unfold hubBuf1Addr; omega)]
              change c9.data.mem _ = _; rw [hMem9, hSrc8, hDst8, hCnt8]; unfold copyWordsMem
              simp only [show kiBank0BakSlot w slotWords ≤ kiBank0BakSlot w slotWords + a ∧
                kiBank0BakSlot w slotWords + a < kiBank0BakSlot w slotWords + nW by dsimp [nW]; omega,
                and_self, ↓reduceIte, Nat.add_sub_cancel_left, Nat.zero_add, hC8_m],
            fun a hOutBak hOutHub => by
              change c11.data.mem _ = _
              rw [hMem11Eq, writeWords_out _ _ _ _ (by rw [packBits_length hw0]; exact hOutHub)]
              change c9.data.mem _ = _; rw [hMem9, hSrc8, hDst8, hCnt8]; unfold copyWordsMem
              simp only [show ¬(kiBank0BakSlot w slotWords ≤ a ∧ a < kiBank0BakSlot w slotWords + nW) by dsimp [nW]; omega,
                ↓reduceIte, hC8_m],
            fun a => by
              change c11.data.mem a < 2 ^ w; rw [hMem11Eq]
              refine writeWords_packBits_lt (fun b => ?_) _ _ a
              change c9.data.mem b < 2 ^ w; rw [hMem9, hSrc8, hDst8, hCnt8, hC8_m]; unfold copyWordsMem; split_ifs <;> exact hG.hMemFits _,
            fun a ha => by
              simp only [cEnd, Finset.mem_union, Finset.mem_Ico] at ha
              rcases ha with ha13 | ⟨_, hHi⟩
              · have ha11 := hTc11 (by rwa [straightCfgRun_touched postT2 c11 (by simp [postT2, instrNoMemOp])] at ha13)
                rw [hAP10, hAL10, hOP10] at ha11
                simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_union, Finset.mem_Ico] at ha11 hAPEnd
                rcases ha11 with (ha10 | ⟨_, _⟩) | ⟨_, hHi⟩
                · have ha9 := hTc9 (by simpa [c10] using ha10); rw [hSrc8, hDst8, hCnt8] at ha9
                  simp only [Finset.mem_union, Finset.mem_Ico] at ha9
                  rcases ha9 with (ha8 | ⟨_, _⟩) | ⟨_, _⟩
                  · exact hTcC3 a (by dsimp [c8] at ha8; rwa [hc4_eq] at ha8)
                  · dsimp [nW] at *; omega
                  · omega
                · omega
                · unfold hubBuf1Addr at hHi; omega
              · unfold hubBuf1Addr at hHi; omega,
            by change c13.queries = _; rw [straightCfgRun_queries, hq11]; dsimp [c10]; rw [hq9]; dsimp [c8]; rw [hc4_eq],
            fun rg hrg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              exact (straightCfgRun_reg_frame postT2 c11 rg (by simp [postT2, writtenRegs, instrWrittenRegs, hrg])).trans
                ((hFr11 rg (by simp [hrg])).trans (hFrC10 rg (by simp [hrg])))⟩
      | false =>
          dsimp only at hTime ⊢
          have hAnd1Eq : w0 &&& 1 = 0 := (and_one_eq_zero_iff w0).2 hBit0
          have dHead4 := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime) head3 regTmp1 regZero c hPHead hpc
            (by simp [head3]; omega) hHead3OK (by rw [hT1_3, hC3_fr regZero (reg_ne_of_val (by ki2_reg_val)), hG.hZero]; exact hAnd1Eq)
          let c4 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 63, c3.data, c3.time + 1, c3.queries, c3.touched⟩
          have hFitTl : Fits w tl.length := by unfold Fits at hFitLen ⊢; simp at hFitLen; omega
          have hT7 : c.time + 7 ≤ maxTime := by split_ifs at hTime <;> omega
          let fPre2 : RAMProgram (linkRegs rChain r_A) := [.bin .sub regTmp2 regALen regOne, .const regTmp1 n]
          obtain ⟨hPFPre2, hPFPreRest⟩ := ProgAt.split_append (s₁ := fPre2)
            (s₂ := [.branch (.lt regTmp1 regTmp2) abortPC, .const regOutPtr (kiInSlot w slotWords)])
            (by simpa [fPre2, copyWordsCode_length, shr1FromRegCode_length, Nat.add_assoc] using hPFPre0)
          let c6 := straightCfgRun fPre2 c4
          have dFPre2 := straightCfgRun_dnq (w := w) (maxTime := maxTime) fPre2 c4 hPFPre2 rfl (by simp [fPre2, c4]; omega)
            ⟨by simp [straightStepOK, RAMBinOp.eval, c4, hC3_fr regALen (reg_ne_of_val (by ki2_reg_val)),
                  hC3_fr regOne (reg_ne_of_val (by ki2_reg_val)), hAL, hG.hOne, hFitTl], hFitN, trivial⟩
          have hT1_6 : c6.data.regs regTmp1 = n := by simp [c6, fPre2, straightCfgRun, straightCfgStep, RAMData.set]
          have hT2_6 : c6.data.regs regTmp2 = tl.length := by
            simp [c6, fPre2, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
              Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regTmp2 (r_A := r_A) ≠ regTmp1),
              c4, hC3_fr regALen (reg_ne_of_val (by ki2_reg_val)), hC3_fr regOne (reg_ne_of_val (by ki2_reg_val)), hAL, hG.hOne]
          have hFrC6 : ∀ rg, rg ∉ ([regTmp1, regTmp2] : List _) → c6.data.regs rg = c.data.regs rg := fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            exact (straightCfgRun_reg_frame fPre2 c4 rg (by simp [fPre2, writtenRegs, instrWrittenRegs, hrg])).trans (hC3_fr rg hrg.1)
          have hC6_pc : c6.pc = basePC + 65 := by rw [straightCfgRun_pc fPre2 c4 (by simp [fPre2, instrStraightTag])]; rfl
          have hC6_t : c6.time = c.time + 6 := by rw [straightCfgRun_time fPre2 c4 (by simp [fPre2, instrStraightTag])]; dsimp [c4, fPre2]; omega
          have hC6_m : c6.data.mem = c.data.mem := (straightCfgRun_mem fPre2 c4 (by simp [fPre2, instrNoStore])).trans hC3_m
          have hC6_q : c6.queries = c.queries := (straightCfgRun_queries fPre2 c4).trans hC3_q
          have hC6_tc : c6.touched = c3.touched := straightCfgRun_touched fPre2 c4 (by simp [fPre2, instrNoMemOp])
          split_ifs with hGt
          · have d7 := dnq_branch_lt_true (w := w) (maxTime := maxTime) c6
              (by rw [hC6_pc]; simpa [fPre2, Nat.add_assoc] using hPFPreRest 0 (by simp))
              (by rw [hT1_6, hT2_6]; exact hGt) (by omega)
            have hG7 : GlobalStateInv w ⟨abortPC, c6.data, c6.time + 1, c6.queries, c6.touched⟩ :=
              mkGInv_frame_caps hG hFrC6 (reg_not_mem_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))
                (reg_not_mem_of_val (by ki2_reg_val)) (fun cls => reg_not_mem_of_val (by ki2_reg_val))
                (fun a => by rw [hC6_m]; exact hG.hMemFits a) (fun a ha => hTcC3 a (hC6_tc ▸ ha))
            exact ⟨_, ((dHead4.trans (dFPre2.trans d7)).ramExec_eq (spec := spec)), hG7, rfl, by dsimp; omega, hC6_q,
              hFrC6 regKiMode (reg_not_mem_of_val (by ki2_reg_val))⟩
          · simp only [hGt, ↓reduceIte] at hTime
            have hWfTlSlot : wordsFor w tl.length ≤ slotWords := le_trans (wordsFor_mono w (Nat.le_of_not_lt hGt)) hSlotN
            let fPreTail : RAMProgram (linkRegs rChain r_A) :=
              [.branch (.lt regTmp1 regTmp2) abortPC, .const regOutPtr (kiInSlot w slotWords)]
            let c8 := straightCfgRun fPreTail c6
            have d8 := straightCfgRun_dnq (w := w) (maxTime := maxTime) fPreTail c6
              (by simpa [fPre2, Nat.add_assoc] using hPFPreRest) hC6_pc (by simp [fPreTail]; omega)
              ⟨by simp [straightStepOK, hT1_6, hT2_6]; omega, by simp [straightStepOK, Fits]; omega, trivial⟩
            have hFrC8 : ∀ rg, rg ∉ ([regOutPtr, regTmp1, regTmp2] : List _) → c8.data.regs rg = c.data.regs rg := fun rg hrg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              exact (straightCfgRun_reg_frame fPreTail c6 rg (by simp [fPreTail, writtenRegs, instrWrittenRegs, hrg])).trans
                (hFrC6 rg (by simp [hrg]))
            have hAP8 : c8.data.regs regAPtr = c.data.regs regAPtr := hFrC8 regAPtr (reg_not_mem_of_val (by ki2_reg_val))
            have hAL8 : c8.data.regs regALen = (false :: tl).length := (hFrC8 regALen (reg_not_mem_of_val (by ki2_reg_val))).trans hAL
            have hOP8 : c8.data.regs regOutPtr = kiInSlot w slotWords := by simp [c8, fPreTail, straightCfgRun, straightCfgStep, RAMData.set]
            have hC8_m : c8.data.mem = c.data.mem := (straightCfgRun_mem fPreTail c6 (by simp [fPreTail, instrNoStore])).trans hC6_m
            have hC8_t : c8.time = c.time + 8 := by rw [straightCfgRun_time fPreTail c6 (by simp [fPreTail, instrStraightTag])]; dsimp [fPreTail]; omega
            obtain ⟨c9, hs9, hpc9, hOL9, hMem9, hq9, hTc9, ht9, hFr9⟩ :=
              shr1FromRegCode_exec (spec := spec) (w := w) (maxTime := maxTime) hw64
                (by simpa [copyWordsCode_length, shr1FromRegCode_length, Nat.add_assoc] using hPFShr0) c8
                (by rw [straightCfgRun_pc fPreTail c6 (by simp [fPreTail, instrStraightTag]), hC6_pc]; rfl)
                ((hFrC8 regZero (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hZero)
                ((hFrC8 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hOne)
                ((hFrC8 regW (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hW)
                ((hFrC8 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hW1)
                (by rw [hAL8]; simp) (by rw [hAL8]; exact hFitLen) (fun k _ => by rw [hC8_m]; exact hG.hMemFits _)
                (Or.inl (by rw [hAP8, hAL8, hOP8]; omega)) (by rw [hAP8, hAL8]; unfold Fits; omega)
                (by rw [hOP8, hAL8]; simp only [List.length_cons, Nat.add_sub_cancel]; unfold Fits; omega)
                (by rw [hAL8]; simp only [List.length_cons, Nat.add_sub_cancel]; omega)
            have hOL9' : c9.data.regs regOutLen = tl.length := by rw [hOL9, hAL8]; simp
            have hMem9Eq : c9.data.mem = writeWords c.data.mem (kiInSlot w slotWords) (packBits w tl) := by
              rw [hMem9, hAP8, hAL8, hOP8, hC8_m, hUnp]; rfl
            let postF2 : RAMProgram (linkRegs rChain r_A) := [.const regAPtr (kiInSlot w slotWords), .copy regALen regOutLen]
            have ht9' : 2 * c9.time ≤ 2 * c.time + 17 * wordsFor w tl.length + 50 := by
              rw [hAL8] at ht9; simp only [List.length_cons, Nat.add_sub_cancel] at ht9; omega
            have dPostF := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) postF2 c9
              (by simpa [postF2, copyWordsCode_length, shr1FromRegCode_length, Nat.add_assoc] using hPFPost0)
              hpc9 (by simp [postF2]; omega) ⟨by simp [straightStepOK, Fits]; omega, trivial, trivial⟩
            let c11 := straightCfgRun postF2 c9
            let c12 : RAMCfg (linkRegs rChain r_A) := ⟨subQRetPC, c11.data, c11.time + 1, c11.queries, c11.touched⟩
            have hFr12 : ∀ rg, rg ∉ ([regAPtr, regALen, regSrcB, regOutPtr, regOutLen, regCur,
                regPaused, regTmp1, regTmp2, regTmp3] : List _) → c12.data.regs rg = c.data.regs rg := fun rg hrg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              exact (straightCfgRun_reg_frame postF2 c9 rg (by simp [postF2, writtenRegs, instrWrittenRegs, hrg])).trans
                ((hFr9 rg (by simp [hrg])).trans (hFrC8 rg (by simp [hrg])))
            have hG12 : GlobalStateInv w c12 :=
              mkGInv_frame_caps hG hFr12 (reg_not_mem_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))
                (reg_not_mem_of_val (by ki2_reg_val)) (fun cls => reg_not_mem_of_val (by ki2_reg_val))
                (fun a => by change c11.data.mem a < 2 ^ w; rw [straightCfgRun_mem postF2 c9 (by simp [postF2, instrNoStore]), hMem9Eq]; exact writeWords_packBits_lt hG.hMemFits _ _ a)
                (fun a ha => by
                  have ha9 := hTc9 (by rwa [show c12.touched = c9.touched from straightCfgRun_touched postF2 c9 (by simp [postF2, instrNoMemOp])] at ha)
                  rw [hAP8, hAL8, hOP8] at ha9
                  simp only [List.length_cons, Nat.add_sub_cancel, Finset.mem_union, Finset.mem_Ico] at ha9 hAPEnd
                  rcases ha9 with (ha8 | ⟨_, _⟩) | ⟨_, _⟩
                  · exact hTcC3 a (by rwa [straightCfgRun_touched fPreTail c6 (by simp [fPreTail, instrNoMemOp]), hC6_tc] at ha8)
                  · omega
                  · omega)
            have hC12_m : c12.data.mem = writeWords c.data.mem (kiInSlot w slotWords) (packBits w tl) :=
              (straightCfgRun_mem postF2 c9 (by simp [postF2, instrNoStore])).trans hMem9Eq
            refine ⟨c12, ((dHead4.trans (dFPre2.trans d8)).ramExec_eq (spec := spec)).trans (hs9.trans (dPostF.ramExec_eq (spec := spec))),
              hG12, rfl,
              by simp [c12, c11, postF2, straightCfgRun, straightCfgStep, RAMData.set,
                   Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regAPtr (r_A := r_A) ≠ regALen)],
              by simp [c12, c11, postF2, straightCfgRun, straightCfgStep, RAMData.set,
                   Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regOutLen (r_A := r_A) ≠ regAPtr), hOL9'],
              by rw [hC12_m, unpackWords_writeWords_packBits hw0],
              fun a hOut => by rw [hC12_m, writeWords_out _ _ _ _ (by rw [packBits_length hw0]; exact hOut)],
              by change c11.queries = _; rw [straightCfgRun_queries, hq9, straightCfgRun_queries, hC6_q],
              by dsimp [c12]; rw [straightCfgRun_time postF2 c9 (by simp [postF2, instrStraightTag])]; dsimp [postF2]; omega, hFr12⟩

set_option maxHeartbeats 800000 in
/-- Execute Stage-2 boot (`constBootHeader` + `kiClose2Seg0_2` + `ki2Boot2Code`) from an arbitrary
`snap` and `xBits` (`xBits.length ≤ ramWireMin`), dispatching cleanly on `snap.data.regs regKiMode`:
`0` (`done`) → `loadFinPC`; `1` (`paused`) → restores Bank `0` and loads exact `1 + wordsFor w xBits.length`
words into `stageBank w j` at `bootPC + 45` (`resumePC`); `≥ 2` → `abortPC`. -/
theorem ki2Boot2_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime bootPC loadFinPC abortPC qFuel₂ qPrimR cExec : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hPBoot : ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec 0 0))
    (hPSeg0 : ProgAt p 6 [ .const regW w, .jump bootPC ])
    (hPKiBoot : ProgAt p bootPC (ki2Boot2Code w slotWords j qFuel₂ loadFinPC abortPC bootPC))
    (hQF : Fits w qFuel₂) (hCap0 : Fits w (qPrimR + cExec)) (hCap1 : Fits w cExec)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    {snap : RAMSnapshot (linkRegs rChain r_A)}
    (hSnapMem : ∀ a, snap.data.mem a < 2 ^ w)
    (hSnapTc : ∀ a ∈ snap.touched, a < 15 * bankSz w)
    {xBits : List Bool} (hXLen : xBits.length ≤ ramWireMin)
    {c₀ : RAMCfg (linkRegs rChain r_A)}
    (hLoad : ramLoad w snap xBits = some c₀)
    (hTime : 21 * wordsFor w ramWireMin + 64 ≤ maxTime) :
    match snap.data.regs regKiMode with
    | 0 =>
        ∃ c' : RAMCfg (linkRegs rChain r_A),
          ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c' ∧
          GlobalStateInv w c' ∧
          c'.pc = loadFinPC ∧
          c'.queries = 0 ∧
          c'.time ≤ 7 * wordsFor w ramWireMin + 30 ∧
          c'.data.regs regKi3 = 3 ∧
          c'.data.regs regKiWSub1 = w - 1 ∧
          c'.data.regs regKiMask = 2 ^ (w - 1) - 1 ∧
          c'.data.regs regKiFuel = qFuel₂ ∧
          (∀ cls : Fin 4, c'.data.regs (capReg cls) = (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) ∧
          c'.data.mem (kiInSlot w slotWords) = xBits.length ∧
          unpackWords w c'.data.mem (kiInSlot w slotWords + 1) xBits.length = xBits ∧
          (∀ a, 1 + wordsFor w ramWireMin ≤ a →
            (a < kiInSlot w slotWords ∨ kiInSlot w slotWords + (1 + wordsFor w ramWireMin) ≤ a) →
            c'.data.mem a = snap.data.mem a) ∧
          (∀ rg, rg ∉ ([regZero, regOne, regW, capReg 0, capReg 1, capReg 2, capReg 3,
            regKi3, regKiWSub1, regKiMask, regKiFuel, regSrcB, regOutPtr, regOutLen, regCur,
            regTmp1, regTmp2] : List _) → c'.data.regs rg = snap.data.regs rg)
    | 1 =>
        ∃ c' : RAMCfg (linkRegs rChain r_A),
          ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c' ∧
          GlobalStateInv w c' ∧
          c'.pc = bootPC + 45 ∧
          c'.queries = 0 ∧
          c'.time ≤ 21 * wordsFor w ramWireMin + 64 ∧
          c'.data.regs regKi3 = 3 ∧
          c'.data.regs regKiWSub1 = w - 1 ∧
          c'.data.regs regKiMask = 2 ^ (w - 1) - 1 ∧
          c'.data.regs regKiFuel = qFuel₂ ∧
          c'.data.regs regBank = stageBank w j ∧
          c'.data.regs regKiSavePh = 0 ∧
          (∀ cls : Fin 4, c'.data.regs (capReg cls) = (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) ∧
          c'.data.mem (kiInSlot w slotWords) = xBits.length ∧
          unpackWords w c'.data.mem (kiInSlot w slotWords + 1) xBits.length = xBits ∧
          (∀ u < 1 + wordsFor w ramWireMin, c'.data.mem u = snap.data.mem (kiBank0BakSlot w slotWords + u)) ∧
          (∀ u < bankSz w, c'.data.mem (stageBank w j + u) =
            (writeWords (fun k => snap.data.mem (stageBank w j + k)) 0 (xBits.length :: packBits w xBits)) u) ∧
          (∀ a, 1 + wordsFor w ramWireMin ≤ a →
            (a < stageBank w j ∨ stageBank w j + bankSz w ≤ a) →
            (a < kiInSlot w slotWords ∨ kiInSlot w slotWords + (1 + wordsFor w ramWireMin) ≤ a) →
            c'.data.mem a = snap.data.mem a) ∧
          (∀ rg, rg ∉ ([regZero, regOne, regW, capReg 0, capReg 1, capReg 2, capReg 3,
            regKi3, regKiWSub1, regKiMask, regKiFuel, regBank, regKiSavePh, regSrcB, regOutPtr,
            regOutLen, regCur, regTmp1, regTmp2] : List _) → c'.data.regs rg = snap.data.regs rg)
    | _ + 2 =>
        ∃ c' : RAMCfg (linkRegs rChain r_A),
          ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c' ∧
          GlobalStateInv w c' ∧
          c'.pc = abortPC ∧
          c'.queries = 0 ∧
          c'.time ≤ 7 * wordsFor w ramWireMin + 32 := by
  have hw64 := G_geom.hw_lo; have hw192 := G_geom.hw_hi; have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4); have hSlotHi := G_geom.hSlot_fit
  obtain ⟨hStageGe4, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  let nW := 1 + wordsFor w ramWireMin
  have hInGe : 14 * bankSz w ≤ kiInSlot w slotWords := by unfold kiInSlot slotBase; omega
  have hInEnd : kiInSlot w slotWords + nW ≤ 15 * bankSz w := by unfold kiInSlot slotBase; dsimp [nW]; omega
  have hBakGe : kiInSlot w slotWords + nW ≤ kiBank0BakSlot w slotWords := by unfold kiInSlot kiBank0BakSlot slotBase; dsimp [nW]; omega
  have hBakEnd : kiBank0BakSlot w slotWords + nW ≤ 15 * bankSz w := by unfold kiBank0BakSlot slotBase; dsimp [nW]; omega
  have hc0 : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (xBits.length :: packBits w xBits) ∧
      c₀.touched = snap.touched ∪ Finset.range (1 + wordsFor w xBits.length) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
    cases hLoad; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [packBits_length hw0, Nat.add_comm]⟩
  obtain ⟨hpc0, ht0, hq0, hRegs0, hMem0, hTc0⟩ := hc0
  have hMem0Fits : ∀ a, c₀.data.mem a < 2 ^ w := fun a => by
    rw [hMem0, writeWords_cons]
    refine writeWords_packBits_lt (fun b => ?_) _ _ a
    by_cases hb : b = 0
    · subst hb; rw [Function.update_self]
      have : ramWireMin < 2 ^ 64 := by unfold ramWireMin; decide
      exact ki_fits_of_lt_64 hw64 (by omega)
    · rw [Function.update_of_ne hb]; exact hSnapMem b
  have hTc0Lt : ∀ a ∈ c₀.touched, a < 15 * bankSz w := fun a ha => by
    rw [hTc0] at ha; simp only [Finset.mem_union, Finset.mem_range] at ha
    rcases ha with haS | _; exact hSnapTc a haS; have := wordsFor_mono w hXLen; omega
  obtain ⟨c1, hs1, hpc1, hMem1, hq1, hTc1, ht1, hZ1, hO1, hC0', hC1', hC2', hC3', hFr1⟩ :=
    constBootHeader_exec (spec := spec) (w := w) (maxTime := maxTime) (by omega) hPBoot c₀ hpc0 (by omega)
  have hFitW : Fits w w := ki_fits_of_lt_64 hw64 (by omega)
  have hFitMask : Fits w (2 ^ (w - 1) - 1) := by
    unfold Fits; have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hCapEq1 : ∀ cls : Fin 4, c1.data.regs (capReg cls) = (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls := fun cls => by
    fin_cases cls
    · change c1.data.regs regCap0 = qPrimR + cExec; rw [hC0']; unfold Fits at hCap0; omega
    · change c1.data.regs regCap1 = cExec; rw [hC1']; unfold Fits at hCap1; omega
    · change c1.data.regs regCap2 = 0; rw [hC2']; simp
    · change c1.data.regs regCap3 = 0; rw [hC3']; simp
  let c3 : RAMCfg (linkRegs rChain r_A) := ⟨bootPC, c1.data.set regW w, c1.time + 2, c1.queries, c1.touched⟩
  have dSeg0 : DetNonQuery w p maxTime c1 c3 := by
    simpa [c3, straightCfgRun, straightCfgStep, Nat.add_assoc] using
      straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.const regW w] c1 hPSeg0 hpc1 (by simp; omega) ⟨hFitW, trivial⟩
  unfold ki2Boot2Code at hPKiBoot
  obtain ⟨hB6, hBSetEnd0⟩ := ProgAt.split_append hPKiBoot
  obtain ⟨hB5, hBCopy3_0⟩ := ProgAt.split_append hB6
  obtain ⟨hB4, hBPrep3_0⟩ := ProgAt.split_append hB5
  obtain ⟨hB3, hBCopy2_0⟩ := ProgAt.split_append hB4
  obtain ⟨hB2, hBPrep2_0⟩ := ProgAt.split_append hB3
  obtain ⟨hB1, hBDisp0⟩ := ProgAt.split_append hB2
  obtain ⟨hBPre1, hBCopy1_0⟩ := ProgAt.split_append hB1
  let p7 : List (Fin (linkRegs rChain r_A) × ℕ) :=
    [(regKi3, 3), (regKiWSub1, w - 1), (regKiMask, 2 ^ (w - 1) - 1), (regKiFuel, qFuel₂),
     (regSrcB, 0), (regOutPtr, kiInSlot w slotWords), (regOutLen, nW)]
  have hND7 : (p7.map Prod.fst).Nodup := ki_nodup_of_val_map (by simp only [p7]; ki2_reg_val)
  let c4 : RAMCfg (linkRegs rChain r_A) := ⟨bootPC + 7, ⟨applyConsts c3.data.regs p7, c3.data.mem⟩, c3.time + 7, c3.queries, c3.touched⟩
  have d4 : DetNonQuery w p maxTime c3 c4 :=
    constInstrs_dnq p7 c3 hBPre1 rfl (by
      intro kv hkv; simp only [p7, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; exact ki_fits_of_lt_64 hw64 (by decide)
      · unfold Fits at hFitW ⊢; omega
      · exact hFitMask
      · exact hQF
      · exact Nat.two_pow_pos w
      · unfold Fits; omega
      · unfold Fits; dsimp [nW]; omega) (by dsimp [c3, p7]; omega)
  have hC4_at : ∀ i (hi : i < p7.length), c4.data.regs (p7[i]'hi).1 = (p7[i]'hi).2 :=
    fun i hi => applyConsts_getElem_of_nodup c3.data.regs p7 i hi hND7
  have hOne4 : c4.data.regs regOne = 1 :=
    (applyConsts_eq_of_not_mem_fst _ p7 regOne (reg_not_mem_of_val (by simp only [p7]; ki2_reg_val))).trans
      (by change Function.update c1.data.regs regW w regOne = 1; rw [Function.update_of_ne (reg_ne_of_val (by ki2_reg_val))]; exact hO1)
  have hSrc4 : c4.data.regs regSrcB = 0 := hC4_at 4 (by simp [p7])
  have hDst4 : c4.data.regs regOutPtr = kiInSlot w slotWords := hC4_at 5 (by simp [p7])
  have hLen4 : c4.data.regs regOutLen = nW := hC4_at 6 (by simp [p7])
  obtain ⟨c5, hs5, hpc5, hMem5, hq5, hTc5, ht5, hFr5⟩ :=
    copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) ki_copyRegs_std (by simpa using hBCopy1_0) c4 rfl hOne4
      (by rw [hSrc4, hDst4, hLen4]; left; dsimp [nW]; omega) (by rw [hSrc4, hLen4]; unfold Fits; dsimp [nW]; omega)
      (by rw [hDst4, hLen4]; unfold Fits; omega) (by rw [hLen4]; dsimp [c4, c3, nW]; omega)
  have ht5' : c5.time ≤ 7 * wordsFor w ramWireMin + 24 := by rw [hLen4] at ht5; dsimp [c4, c3, nW] at ht5; omega
  have hq5' : c5.queries = 0 := by rw [hq5]; simp [c4, c3, hq1, hq0]
  have hPreExec : ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c5 :=
    hs1.trans (((dSeg0.trans d4).ramExec_eq (spec := spec)).trans hs5)
  have hC5_from4 : ∀ rg, rg ∉ ([regCur, regTmp1, regTmp2] : List _) → c5.data.regs rg = c4.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hFr5 rg hrg.1 hrg.2.1 hrg.2.2
  have hC5_Z : c5.data.regs regZero = 0 :=
    (hC5_from4 regZero (reg_not_mem_of_val (by ki2_reg_val))).trans
      ((applyConsts_eq_of_not_mem_fst _ p7 regZero (reg_not_mem_of_val (by simp only [p7]; ki2_reg_val))).trans
        (by change Function.update c1.data.regs regW w regZero = 0; rw [Function.update_of_ne (reg_ne_of_val (by ki2_reg_val))]; exact hZ1))
  have hC5_O : c5.data.regs regOne = 1 := (hC5_from4 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hOne4
  have hC5_W : c5.data.regs regW = w :=
    (hC5_from4 regW (reg_not_mem_of_val (by ki2_reg_val))).trans
      ((applyConsts_eq_of_not_mem_fst c3.data.regs p7 regW (reg_not_mem_of_val (by simp only [p7]; ki2_reg_val))).trans
        (by change Function.update c1.data.regs regW w regW = w; exact Function.update_self regW w c1.data.regs))
  have hC5_K3 : c5.data.regs regKi3 = 3 := (hC5_from4 regKi3 (reg_not_mem_of_val (by ki2_reg_val))).trans (hC4_at 0 (by simp [p7]))
  have hC5_W1 : c5.data.regs regKiWSub1 = w - 1 := (hC5_from4 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans (hC4_at 1 (by simp [p7]))
  have hC5_Mask : c5.data.regs regKiMask = 2 ^ (w - 1) - 1 := (hC5_from4 regKiMask (reg_not_mem_of_val (by ki2_reg_val))).trans (hC4_at 2 (by simp [p7]))
  have hC5_Fuel : c5.data.regs regKiFuel = qFuel₂ := (hC5_from4 regKiFuel (reg_not_mem_of_val (by ki2_reg_val))).trans (hC4_at 3 (by simp [p7]))
  have hC5_Caps : ∀ cls : Fin 4, c5.data.regs (capReg cls) = (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls := fun cls =>
    (hC5_from4 _ (reg_not_mem_of_val (by ki2_reg_val))).trans
      ((applyConsts_eq_of_not_mem_fst _ p7 _ (reg_not_mem_of_val (by simp only [p7]; ki2_reg_val))).trans
        (by change Function.update c1.data.regs regW w (capReg cls) = _; rw [Function.update_of_ne (reg_ne_of_val (by ki2_reg_val))]; exact hCapEq1 cls))
  have hFrC5_snap : ∀ rg, rg ∉ ([regZero, regOne, regW, capReg 0, capReg 1, capReg 2, capReg 3,
      regKi3, regKiWSub1, regKiMask, regKiFuel, regSrcB, regOutPtr, regOutLen, regCur,
      regTmp1, regTmp2] : List _) → c5.data.regs rg = snap.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨hZ, hO, hW', hC0, hC1, hC2, hC3, hK3, hW1, hMk, hFl, hSB, hOP, hOL, hCu, hT1, hT2⟩
    refine (hC5_from4 rg (by simp [hCu, hT1, hT2])).trans
      ((applyConsts_eq_of_not_mem_fst _ p7 rg (by simp [p7, hK3, hW1, hMk, hFl, hSB, hOP, hOL])).trans ?_)
    simp only [c3, RAMData.set, Function.update_of_ne hW']
    exact (hFr1 rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hZ, hO, hC0, hC1, hC2, hC3⟩)).trans (congrFun hRegs0 rg)
  have hC5_Mode : c5.data.regs regKiMode = snap.data.regs regKiMode :=
    hFrC5_snap regKiMode (reg_not_mem_of_val (by ki2_reg_val))
  have hC5_MemEq : ∀ a, c5.data.mem a =
      if kiInSlot w slotWords ≤ a ∧ a < kiInSlot w slotWords + nW then c₀.data.mem (a - kiInSlot w slotWords)
      else c₀.data.mem a := fun a => by
    rw [hMem5, hSrc4, hDst4, hLen4]; unfold copyWordsMem; split_ifs <;> simp [c4, c3, RAMData.set, hMem1]
  have hC5_InLen : c5.data.mem (kiInSlot w slotWords) = xBits.length := by
    rw [hC5_MemEq]; simp only [show kiInSlot w slotWords ≤ kiInSlot w slotWords ∧
      kiInSlot w slotWords < kiInSlot w slotWords + nW by dsimp [nW]; omega, and_self, ↓reduceIte, Nat.sub_self, hMem0]
    exact writeWords_in snap.data.mem 0 (xBits.length :: packBits w xBits) 0 (by simp)
  have hC5_InBits : unpackWords w c5.data.mem (kiInSlot w slotWords + 1) xBits.length = xBits := by
    have hEq : unpackWords w c5.data.mem (kiInSlot w slotWords + 1) xBits.length =
        unpackWords w (writeWords c5.data.mem (kiInSlot w slotWords + 1) (packBits w xBits)) (kiInSlot w slotWords + 1) xBits.length :=
      unpackWords_congr w (kiInSlot w slotWords + 1) xBits.length fun u hu => by
        have huW : u < wordsFor w ramWireMin := lt_of_lt_of_le hu (wordsFor_mono w hXLen)
        rw [hC5_MemEq]; simp only [show kiInSlot w slotWords ≤ kiInSlot w slotWords + 1 + u ∧
          kiInSlot w slotWords + 1 + u < kiInSlot w slotWords + nW by dsimp [nW]; omega, and_self, ↓reduceIte,
          show kiInSlot w slotWords + 1 + u - kiInSlot w slotWords = 1 + u by omega, hMem0]
        have h1 := writeWords_in snap.data.mem 0 (xBits.length :: packBits w xBits) (1 + u) (by simp [packBits_length hw0]; omega)
        have h2 := writeWords_in c5.data.mem (kiInSlot w slotWords + 1) (packBits w xBits) u (by rw [packBits_length hw0]; exact hu)
        simp only [Nat.zero_add, show 1 + u = u + 1 by omega, List.getElem_cons_succ] at h1
        rw [show 1 + u = u + 1 by omega, h1, h2]
    rw [hEq, unpackWords_writeWords_packBits hw0]
  have hG5 : GlobalStateInv w c5 :=
    ⟨hC5_Z, hC5_O, hC5_W, fun a => by rw [hC5_MemEq a]; split_ifs <;> exact hMem0Fits _,
     fun a ha => by
       have ha4 := hTc5 ha; rw [hSrc4, hDst4, hLen4] at ha4; simp only [Finset.mem_union, Finset.mem_Ico] at ha4
       rcases ha4 with (haC | ⟨_, _⟩) | ⟨_, _⟩
       · exact hTc0Lt a (by simpa [c4, c3, hTc1] using haC)
       · dsimp [nW] at *; omega
       · omega,
     fun cls => by
       rw [hC5_Caps cls]; fin_cases cls
       · exact hCap0
       · exact hCap1
       · exact Nat.two_pow_pos w
       · exact Nat.two_pow_pos w⟩
  have hBDisp : ProgAt p (bootPC + 15)
      [.branch (.eq regKiMode regZero) loadFinPC, .branch (.eq regKiMode regOne) (bootPC + 18), .jump abortPC] := by
    simpa [copyWordsCode_length, Nat.add_assoc] using hBDisp0
  rcases hM : snap.data.regs regKiMode with _ | _ | k
  · have d6 := dnq_branch_eq_true (w := w) (maxTime := maxTime) c5
      (by rw [hpc5]; simpa using hBDisp 0 (by simp)) (by rw [hC5_Mode, hM, hC5_Z]) (by omega)
    exact ⟨_, hPreExec.trans (d6.ramExec_eq (spec := spec)), ⟨hG5.hZero, hG5.hOne, hG5.hW, hG5.hMemFits, hG5.hTouched, hG5.hCapsFit⟩, rfl, hq5', by dsimp; omega,
      hC5_K3, hC5_W1, hC5_Mask, hC5_Fuel, hC5_Caps, hC5_InLen, hC5_InBits, fun a hGe hOut => by
        rw [hC5_MemEq a]; simp only [show ¬(kiInSlot w slotWords ≤ a ∧ a < kiInSlot w slotWords + nW) by dsimp [nW]; omega, ↓reduceIte, hMem0]
        exact writeWords_out _ _ _ _ (by right; simp only [List.length_cons, packBits_length hw0]; have := wordsFor_mono w hXLen; omega),
      hFrC5_snap⟩
  · have hBDisp2 : ProgAt p (bootPC + 15) [.branch (.eq regKiMode regZero) loadFinPC, .branch (.eq regKiMode regOne) (bootPC + 18)] :=
      (ProgAt.split_append (s₁ := [.branch (.eq regKiMode regZero) loadFinPC, .branch (.eq regKiMode regOne) (bootPC + 18)])
        (s₂ := [.jump abortPC]) hBDisp).1
    have dDisp := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime)
      [.branch (.eq regKiMode regZero) loadFinPC] regKiMode regOne c5 hBDisp2 hpc5 (by simp; omega)
      ⟨by simp [straightStepOK, hC5_Mode, hM, hC5_Z], trivial⟩
      (by simp [straightCfgRun, straightCfgStep, hC5_Mode, hM, hC5_O])
    let c7 : RAMCfg (linkRegs rChain r_A) := ⟨bootPC + 18, c5.data, c5.time + 2, c5.queries, c5.touched⟩
    let p3 : List (Fin (linkRegs rChain r_A) × ℕ) := [(regSrcB, kiBank0BakSlot w slotWords), (regOutPtr, 0), (regOutLen, nW)]
    have hND3 : (p3.map Prod.fst).Nodup := ki_nodup_of_val_map (by simp only [p3]; ki2_reg_val)
    let c10 : RAMCfg (linkRegs rChain r_A) := ⟨bootPC + 21, ⟨applyConsts c7.data.regs p3, c7.data.mem⟩, c7.time + 3, c7.queries, c7.touched⟩
    have d10 : DetNonQuery w p maxTime c7 c10 :=
      constInstrs_dnq p3 c7 (by simpa [p3, constInstrs, copyWordsCode_length, Nat.add_assoc, nW] using hBPrep2_0) rfl (by
        intro kv hkv; simp only [p3, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl; unfold Fits; omega; exact Nat.two_pow_pos w; unfold Fits; dsimp [nW]; omega)
        (by dsimp [c7, p3]; omega)
    have hC10_at : ∀ i (hi : i < p3.length), c10.data.regs (p3[i]'hi).1 = (p3[i]'hi).2 :=
      fun i hi => applyConsts_getElem_of_nodup c7.data.regs p3 i hi hND3
    have hSrc10 : c10.data.regs regSrcB = kiBank0BakSlot w slotWords := hC10_at 0 (by simp [p3])
    have hDst10 : c10.data.regs regOutPtr = 0 := hC10_at 1 (by simp [p3])
    have hLen10 : c10.data.regs regOutLen = nW := hC10_at 2 (by simp [p3])
    obtain ⟨c11, hs11, hpc11, hMem11, hq11, hTc11, ht11, hFr11⟩ :=
      copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) ki_copyRegs_std
        (by simpa [copyWordsCode_length, Nat.add_assoc] using hBCopy2_0) c10 rfl
        ((applyConsts_eq_of_not_mem_fst _ p3 regOne (reg_not_mem_of_val (by simp only [p3]; ki2_reg_val))).trans hC5_O)
        (by rw [hSrc10, hDst10, hLen10]; right; dsimp [nW]; omega) (by rw [hSrc10, hLen10]; unfold Fits; omega)
        (by rw [hDst10, hLen10]; unfold Fits; dsimp [nW]; omega) (by rw [hLen10]; dsimp [c10, c7, nW]; omega)
    have ht11' : c11.time ≤ 14 * wordsFor w ramWireMin + 40 := by rw [hLen10] at ht11; dsimp [c10, c7, nW] at ht11; omega
    have hC11_MemEq : ∀ a, c11.data.mem a = if a < nW then snap.data.mem (kiBank0BakSlot w slotWords + a) else c5.data.mem a := fun a => by
      rw [hMem11, hSrc10, hDst10, hLen10]; unfold copyWordsMem
      change (if 0 ≤ a ∧ a < 0 + nW then c5.data.mem (kiBank0BakSlot w slotWords + (a - 0)) else c5.data.mem a) = _
      by_cases ha : a < nW
      · simp only [Nat.zero_le, Nat.zero_add, ha, and_self, ↓reduceIte, Nat.sub_zero]
        rw [hC5_MemEq]; simp only [show ¬(kiInSlot w slotWords ≤ kiBank0BakSlot w slotWords + a ∧
          kiBank0BakSlot w slotWords + a < kiInSlot w slotWords + nW) by omega, ↓reduceIte, hMem0]
        exact writeWords_out _ _ _ _ (by right; simp only [List.length_cons, packBits_length hw0]; have := wordsFor_mono w hXLen; omega)
      · simp only [Nat.zero_le, Nat.zero_add, ha, and_false, ↓reduceIte]
    have hC11_InLen : c11.data.mem (kiInSlot w slotWords) = xBits.length := by
      rw [hC11_MemEq]; simp only [show ¬(kiInSlot w slotWords < nW) by dsimp [nW]; omega, ↓reduceIte]; exact hC5_InLen
    have hWordsFormula : (xBits.length + (w - 1)) / w = wordsFor w xBits.length := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; rw [show xBits.length + (w - 1) = xBits.length + w - 1 by omega]
    have hC11_Fr5 : ∀ rg, rg ∉ ([regSrcB, regOutPtr, regOutLen, regCur, regTmp1, regTmp2] : List _) →
        c11.data.regs rg = c5.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr11 rg hrg.2.2.2.1 hrg.2.2.2.2.1 hrg.2.2.2.2.2).trans (applyConsts_eq_of_not_mem_fst _ p3 rg (by simp [p3, hrg]))
    have hC11_O : c11.data.regs regOne = 1 := (hC11_Fr5 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hC5_O
    have hC11_W : c11.data.regs regW = w := (hC11_Fr5 regW (reg_not_mem_of_val (by ki2_reg_val))).trans hC5_W
    have hC11_W1 : c11.data.regs regKiWSub1 = w - 1 := (hC11_Fr5 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hC5_W1
    let prep3 : RAMProgram (linkRegs rChain r_A) :=
      [.const regSrcB (kiInSlot w slotWords), .const regOutPtr (stageBank w j), .load regOutLen regSrcB,
       .bin .add regOutLen regOutLen regKiWSub1, .bin .div regOutLen regOutLen regW, .bin .add regOutLen regOutLen regOne]
    have hWfXLe : wordsFor w xBits.length ≤ wordsFor w ramWireMin := wordsFor_mono w hXLen
    have hFitAdd : Fits w (xBits.length + (w - 1)) := by
      have : ramWireMin + 192 < 2 ^ 64 := by unfold ramWireMin; decide
      exact ki_fits_of_lt_64 hw64 (by omega)
    let c17 := straightCfgRun prep3 c11
    have d17 := straightCfgRun_dnq (w := w) (maxTime := maxTime) prep3 c11
      (by simpa [prep3, copyWordsCode_length, Nat.add_assoc] using hBPrep3_0) hpc11 (by simp [prep3]; omega) (by
        ki2_simp_regs [prep3, hC11_InLen, hC11_W1, hC11_W, hC11_O, hWordsFormula]
        exact ⟨by unfold Fits; omega, by unfold Fits; omega, trivial, hFitAdd,
          by unfold Fits; omega, by unfold Fits; omega, trivial⟩)
    have hC17_regs : c17.data.regs regSrcB = kiInSlot w slotWords ∧ c17.data.regs regOutPtr = stageBank w j ∧
        c17.data.regs regOutLen = 1 + wordsFor w xBits.length := by
      ki2_simp_regs [c17, prep3, hC11_InLen, hC11_W1, hC11_W, hC11_O, hWordsFormula]
      exact ⟨trivial, trivial, by omega⟩
    obtain ⟨hSrc17, hDst17, hLen17⟩ := hC17_regs
    have hC17_t : c17.time = c11.time + 6 := straightCfgRun_time prep3 c11 (by simp [prep3, instrStraightTag])
    have hC17_m : c17.data.mem = c11.data.mem := straightCfgRun_mem prep3 c11 (by simp [prep3, instrNoStore])
    obtain ⟨c18, hs18, hpc18, hMem18, hq18, hTc18, ht18, hFr18⟩ :=
      copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) ki_copyRegs_std
        (by simpa [copyWordsCode_length, Nat.add_assoc] using hBCopy3_0) c17
        (by rw [straightCfgRun_pc prep3 c11 (by simp [prep3, instrStraightTag]), hpc11]; rfl)
        ((straightCfgRun_reg_frame prep3 c11 regOne (reg_not_mem_of_val (by simp only [prep3]; ki2_reg_val))).trans hC11_O)
        (by rw [hSrc17, hDst17, hLen17]; right; omega) (by rw [hSrc17, hLen17]; unfold Fits; dsimp [nW] at hInEnd; omega)
        (by rw [hDst17, hLen17]; unfold Fits; omega) (by rw [hLen17]; omega)
    let pEnd2 : List (Fin (linkRegs rChain r_A) × ℕ) := [(regBank, stageBank w j), (regKiSavePh, 0)]
    let c20 : RAMCfg (linkRegs rChain r_A) := ⟨bootPC + 45, ⟨applyConsts c18.data.regs pEnd2, c18.data.mem⟩, c18.time + 2, c18.queries, c18.touched⟩
    have d20 : DetNonQuery w p maxTime c18 c20 := by
      simpa [c20, pEnd2, Nat.add_assoc] using constInstrs_dnq (w := w) (maxTime := maxTime) pEnd2 c18
        (by simpa [pEnd2, constInstrs, copyWordsCode_length, Nat.add_assoc] using hBSetEnd0) hpc18
        (by intro kv hkv; simp only [pEnd2, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl; unfold Fits; omega; exact Nat.two_pow_pos w)
        (by rw [hLen17] at ht18; dsimp [pEnd2]; omega)
    have hFrC20_c5 : ∀ rg, rg ∉ ([regBank, regKiSavePh, regSrcB, regOutPtr, regOutLen, regCur, regTmp1, regTmp2] : List _) →
        c20.data.regs rg = c5.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨hBk, hPh, hSB, hOP, hOL, hCu, hT1, hT2⟩
      exact (applyConsts_eq_of_not_mem_fst _ pEnd2 rg (by simp [pEnd2, hBk, hPh])).trans
        ((hFr18 rg hCu hT1 hT2).trans
          ((straightCfgRun_reg_frame prep3 c11 rg (by simp [prep3, writtenRegs, instrWrittenRegs, hSB, hOP, hOL])).trans
            (hC11_Fr5 rg (by simp [hSB, hOP, hOL, hCu, hT1, hT2]))))
    have hC20_MemEq : ∀ a, c20.data.mem a =
        if stageBank w j ≤ a ∧ a < stageBank w j + (1 + wordsFor w xBits.length) then c11.data.mem (kiInSlot w slotWords + (a - stageBank w j))
        else c11.data.mem a := fun a => by
      change c18.data.mem a = _; rw [hMem18, hSrc17, hDst17, hLen17, hC17_m]; rfl
    have h11Fit : ∀ b, c11.data.mem b < 2 ^ w := fun b => by rw [hC11_MemEq b]; split_ifs; exact hSnapMem _; exact hG5.hMemFits b
    have hG20 : GlobalStateInv w c20 :=
      mkGInv_frame_caps hG5 hFrC20_c5 (reg_not_mem_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))
        (reg_not_mem_of_val (by ki2_reg_val)) (fun cls => reg_not_mem_of_val (by ki2_reg_val))
        (fun a => by rw [hC20_MemEq a]; split_ifs <;> exact h11Fit _)
        (fun a ha => by
          have ha18 := hTc18 ha; rw [hSrc17, hDst17, hLen17] at ha18; simp only [Finset.mem_union, Finset.mem_Ico] at ha18
          rcases ha18 with (ha17 | ⟨_, _⟩) | ⟨_, _⟩
          · simp only [c17, prep3, straightCfgRun, straightCfgStep, RAMData.set, Function.update_self,
              Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regSrcB (r_A := r_A) ≠ regOutPtr),
              Finset.mem_insert] at ha17
            rcases ha17 with rfl | ha11
            · dsimp [nW] at hInEnd; omega
            · have ha10 := hTc11 ha11; rw [hSrc10, hDst10, hLen10] at ha10; simp only [Finset.mem_union, Finset.mem_Ico] at ha10
              rcases ha10 with (ha5 | ⟨_, _⟩) | ⟨_, _⟩
              · exact hG5.hTouched a ha5
              · omega
              · dsimp [nW] at *; omega
          · dsimp [nW] at hInEnd; omega
          · omega)
    refine ⟨c20, hPreExec.trans (((dDisp.trans d10).ramExec_eq (spec := spec)).trans
        (hs11.trans ((d17.ramExec_eq (spec := spec)).trans (hs18.trans (d20.ramExec_eq (spec := spec)))))),
      hG20, rfl, by dsimp [c20]; rw [hq18, straightCfgRun_queries, hq11]; exact hq5',
      by rw [hLen17] at ht18; dsimp [c20]; omega,
      (hFrC20_c5 regKi3 (reg_not_mem_of_val (by ki2_reg_val))).trans hC5_K3,
      (hFrC20_c5 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hC5_W1,
      (hFrC20_c5 regKiMask (reg_not_mem_of_val (by ki2_reg_val))).trans hC5_Mask,
      (hFrC20_c5 regKiFuel (reg_not_mem_of_val (by ki2_reg_val))).trans hC5_Fuel,
      by simpa [c20, pEnd2] using applyConsts_getElem_of_nodup c18.data.regs pEnd2 0 (by simp [pEnd2]) (ki_nodup_of_val_map (by simp only [pEnd2]; ki2_reg_val)),
      by simpa [c20, pEnd2] using applyConsts_getElem_of_nodup c18.data.regs pEnd2 1 (by simp [pEnd2]) (ki_nodup_of_val_map (by simp only [pEnd2]; ki2_reg_val)),
      fun cls => (hFrC20_c5 _ (reg_not_mem_of_val (by ki2_reg_val))).trans (hC5_Caps cls),
      by rw [hC20_MemEq]; simp only [show ¬(stageBank w j ≤ kiInSlot w slotWords ∧
           kiInSlot w slotWords < stageBank w j + (1 + wordsFor w xBits.length)) by omega, ↓reduceIte]; exact hC11_InLen,
      (unpackWords_congr w (kiInSlot w slotWords + 1) xBits.length fun u hu => by
         rw [hC20_MemEq]; simp only [show ¬(stageBank w j ≤ kiInSlot w slotWords + 1 + u ∧
           kiInSlot w slotWords + 1 + u < stageBank w j + (1 + wordsFor w xBits.length)) by omega, ↓reduceIte]
         rw [hC11_MemEq]; simp only [show ¬(kiInSlot w slotWords + 1 + u < nW) by dsimp [nW]; omega, ↓reduceIte]).trans hC5_InBits,
      fun u hu => by
        rw [hC20_MemEq]; simp only [show ¬(stageBank w j ≤ u ∧ u < stageBank w j + (1 + wordsFor w xBits.length)) by omega, ↓reduceIte]
        rw [hC11_MemEq]; simp only [show u < nW by dsimp [nW]; exact hu, ↓reduceIte],
      fun u hu => by
        rw [hC20_MemEq (stageBank w j + u)]
        by_cases hU : u < 1 + wordsFor w xBits.length
        · simp only [show stageBank w j ≤ stageBank w j + u ∧ stageBank w j + u < stageBank w j + (1 + wordsFor w xBits.length) by omega,
            and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [hC11_MemEq]; simp only [show ¬(kiInSlot w slotWords + u < nW) by dsimp [nW]; omega, ↓reduceIte]
          rw [hC5_MemEq]; simp only [show kiInSlot w slotWords ≤ kiInSlot w slotWords + u ∧
            kiInSlot w slotWords + u < kiInSlot w slotWords + nW by dsimp [nW]; omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left, hMem0]
          have h1 := writeWords_in snap.data.mem 0 (xBits.length :: packBits w xBits) u (by simp [packBits_length hw0]; omega)
          have h2 := writeWords_in (fun k => snap.data.mem (stageBank w j + k)) 0 (xBits.length :: packBits w xBits) u (by simp [packBits_length hw0]; omega)
          simp only [Nat.zero_add] at h1 h2; rw [h1, h2]
        · simp only [show ¬(stageBank w j ≤ stageBank w j + u ∧ stageBank w j + u < stageBank w j + (1 + wordsFor w xBits.length)) by omega, ↓reduceIte]
          rw [hC11_MemEq]; simp only [show ¬(stageBank w j + u < nW) by dsimp [nW]; omega, ↓reduceIte]
          rw [hC5_MemEq]; simp only [show ¬(kiInSlot w slotWords ≤ stageBank w j + u ∧
            stageBank w j + u < kiInSlot w slotWords + nW) by omega, ↓reduceIte, hMem0]
          rw [writeWords_out _ _ _ _ (by right; simp [packBits_length hw0]; omega),
              writeWords_out _ _ _ _ (by right; simp [packBits_length hw0]; omega)],
      fun a hGe hOutSt hOutIn => by
        rw [hC20_MemEq]; simp only [show ¬(stageBank w j ≤ a ∧ a < stageBank w j + (1 + wordsFor w xBits.length)) by omega, ↓reduceIte]
        rw [hC11_MemEq]; simp only [show ¬(a < nW) by dsimp [nW]; omega, ↓reduceIte]
        rw [hC5_MemEq]; simp only [show ¬(kiInSlot w slotWords ≤ a ∧ a < kiInSlot w slotWords + nW) by dsimp [nW]; omega, ↓reduceIte, hMem0]
        exact writeWords_out _ _ _ _ (by right; simp [packBits_length hw0]; omega),
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFrC20_c5 rg (by simp [hrg])).trans (hFrC5_snap rg (by simp [hrg]))⟩
  · have dAb := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime)
      [.branch (.eq regKiMode regZero) loadFinPC, .branch (.eq regKiMode regOne) (bootPC + 18)] c5 hBDisp hpc5
      (by simp; omega)
      ⟨by simp [straightStepOK, hC5_Mode, hM, hC5_Z], by simp [straightStepOK, straightCfgStep, hC5_Mode, hM, hC5_O], trivial⟩
    exact ⟨_, hPreExec.trans (dAb.ramExec_eq (spec := spec)),
      ⟨by simp [straightCfgRun, straightCfgStep, hG5.hZero], by simp [straightCfgRun, straightCfgStep, hG5.hOne],
       by simp [straightCfgRun, straightCfgStep, hG5.hW],
       by simp [straightCfgRun, straightCfgStep]; exact hG5.hMemFits,
       by simp [straightCfgRun, straightCfgStep]; exact hG5.hTouched,
       fun cls => by simp [straightCfgRun, straightCfgStep, hG5.hCapsFit cls]⟩, rfl, hq5', by dsimp [straightCfgRun, straightCfgStep]; omega⟩

private theorem or_bit0_double (m : ℕ) (b : Bool) :
    (2 * m) ||| (if b then 1 else 0) = (if b then 1 else 0) + 2 * m := by
  cases b with
  | false => simp
  | true =>
      simp only [↓reduceIte]; refine Nat.eq_of_testBit_eq fun i => ?_; rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
          rw [show (1 : ℕ).testBit (k + 1) = false by rw [Nat.testBit_succ]; simp,
            Bool.or_false, Nat.testBit_succ, Nat.testBit_succ, show (2 * m) / 2 = m by omega,
            show (1 + 2 * m) / 2 = m by omega]

private theorem packBits_cons_eq_or_bit0 {w : ℕ} (hw : 1 ≤ w) (b : Bool) (bs : List Bool) :
    packBits w (b :: bs) =
      match packBits w (false :: bs) with
      | [] => []
      | w0 :: rest => (w0 ||| (if b then 1 else 0)) :: rest := by
  have hw0 : 0 < w := by omega
  have hLenF : (packBits w (false :: bs)).length = wordsFor w (bs.length + 1) := by rw [packBits_length hw0]; rfl
  have hLenB : (packBits w (b :: bs)).length = wordsFor w (bs.length + 1) := by rw [packBits_length hw0]; rfl
  have hPos : 1 ≤ wordsFor w (bs.length + 1) :=
    Nat.succ_le_of_lt (by simpa using wordsFor_gt_div_of_lt hw0 (Nat.succ_pos bs.length))
  cases hPF : packBits w (false :: bs) with
  | nil => rw [hPF] at hLenF; simp at hLenF; omega
  | cons w0 rest =>
      have hLenR : (w0 :: rest).length = wordsFor w (bs.length + 1) := by rw [← hPF, hLenF]
      refine List.ext_getElem (by simp only [List.length_cons] at hLenR ⊢; rw [hLenB, ← hLenR]) fun k hk1 hk2 => ?_
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero]
          have hB0 : (packBits w (b :: bs))[0]'hk1 = bitsToNat ((b :: bs).take w) := by rw [packBits_getElem]; simp
          have hF0 : w0 = bitsToNat ((false :: bs).take w) := by
            have h := packBits_getElem (w := w) (false :: bs) 0 (by rw [hPF]; simp)
            simpa [hPF] using h
          rw [hB0, hF0]
          cases w with
          | zero => omega
          | succ w' => simp only [List.take_succ_cons, bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact (or_bit0_double _ b).symm
      | succ k' =>
          simp only [List.getElem_cons_succ]
          have hF := packBits_getElem (w := w) (false :: bs) (k' + 1) (by rw [hPF]; exact hk2)
          simp only [hPF, List.getElem_cons_succ] at hF
          rw [packBits_getElem (w := w) (b :: bs) (k' + 1) hk1, hF]
          have hPosM : 1 ≤ (k' + 1) * w := Nat.mul_pos (Nat.succ_pos k') hw0
          rw [show (k' + 1) * w = ((k' + 1) * w - 1) + 1 by omega]; simp

/-- Execute `ki2LoadFinCode` (`88` instrs): reads `xBits` from `kiInSlot w slotWords`, writes
`((b :: xBits).length :: packBits w (b :: xBits))` into `stageBank w j`, sets `regBank := stageBank w j`,
`regKiSavePh := 2`, and falls into `basePC + 88` (`finPC`) in `2 * Δt ≤ 17 * wordsFor w xBits.length + 56` steps. -/
theorem ki2LoadFin_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC : ℕ} (G_geom : BankGeom w slotWords) (j : Fin 8)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hProg : ProgAt p basePC (ki2LoadFinCode w slotWords j basePC))
    (hInBank2 : 2 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    (c : RAMCfg (linkRegs rChain r_A))
    (hG : GlobalStateInv w c)
    (hpc : c.pc = basePC)
    (hKi3 : c.data.regs regKi3 = 3)
    (hW1 : c.data.regs regKiWSub1 = w - 1)
    (hMask : c.data.regs regKiMask = 2 ^ (w - 1) - 1)
    {b : Bool} (hSBit : c.data.regs (sBit j) = if b then 1 else 0)
    {xBits : List Bool} (hXLen : xBits.length ≤ ramWireMin)
    (hInLen : c.data.mem (kiInSlot w slotWords) = xBits.length)
    (hInBits : unpackWords w c.data.mem (kiInSlot w slotWords + 1) xBits.length = xBits)
    (hTime : 2 * c.time + 17 * wordsFor w xBits.length + 56 ≤ 2 * maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 88 ∧
      c'.data.regs regBank = stageBank w j ∧
      c'.data.regs regKiSavePh = 2 ∧
      c'.data.mem = writeWords c.data.mem (stageBank w j) ((b :: xBits).length :: packBits w (b :: xBits)) ∧
      c'.queries = c.queries ∧
      2 * c'.time ≤ 2 * c.time + 17 * wordsFor w xBits.length + 56 ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regBank, regKiSavePh, regKiSaveOut, regAPtr, regALen, regCur, regPaused,
          regSrcB, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4); have hSlotHi := G_geom.hSlot_fit
  obtain ⟨_, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  have hInGe : 14 * bankSz w ≤ kiInSlot w slotWords := by unfold kiInSlot slotBase; omega
  have hInEnd : kiInSlot w slotWords + (1 + wordsFor w ramWireMin) ≤ 15 * bankSz w := by unfold kiInSlot slotBase; omega
  have hWfXLe : wordsFor w xBits.length ≤ wordsFor w ramWireMin := wordsFor_mono w hXLen
  have hDivLe : xBits.length / w ≤ wordsFor w xBits.length := wordsFor_ge hw0 xBits.length
  unfold ki2LoadFinCode at hProg
  obtain ⟨hP1, hPPost0⟩ := ProgAt.split_append hProg
  obtain ⟨hPPre, hPShl0⟩ := ProgAt.split_append hP1
  let pre3 : RAMProgram (linkRegs rChain r_A) :=
    [.const regTmp1 (kiInSlot w slotWords), .load regALen regTmp1, .const regAPtr (kiInSlot w slotWords + 1)]
  let c3 := straightCfgRun pre3 c
  have dPre3 := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre3 c hPPre hpc (by simp [pre3]; omega)
    ⟨by simp [straightStepOK, Fits]; omega, trivial, by simp [straightStepOK, Fits]; omega, trivial⟩
  have hFrC3 : ∀ rg, rg ∉ ([regAPtr, regALen, regTmp1] : List _) → c3.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact straightCfgRun_reg_frame pre3 c rg (by simp [pre3, writtenRegs, instrWrittenRegs, hrg])
  have hAP3 : c3.data.regs regAPtr = kiInSlot w slotWords + 1 := by simp [c3, pre3, straightCfgRun, straightCfgStep, RAMData.set]
  have hAL3 : c3.data.regs regALen = xBits.length := by
    simp [c3, pre3, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regALen (r_A := r_A) ≠ regAPtr), hInLen]
  have hC3_m : c3.data.mem = c.data.mem := straightCfgRun_mem pre3 c (by simp [pre3, instrNoStore])
  have hC3_t : c3.time = c.time + 3 := straightCfgRun_time pre3 c (by simp [pre3, instrStraightTag])
  have hFitLen1 : Fits w (xBits.length + 1) := by
    have : ramWireMin + 1 < 2 ^ 64 := by unfold ramWireMin; decide
    exact ki_fits_of_lt_64 hw64 (by omega)
  obtain ⟨c4, hs4, hpc4, _, hAL4, hMem4, hq4, hTc4, ht4, hFr4⟩ :=
    fastShiftLeft1Code_exec (spec := spec) (w := w) (maxTime := maxTime) hw64 (by simpa using hPShl0) c3
      (by rw [straightCfgRun_pc pre3 c (by simp [pre3, instrStraightTag]), hpc]; rfl)
      ((hFrC3 regZero (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hZero)
      ((hFrC3 regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hOne)
      ((hFrC3 regW (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hW)
      ((hFrC3 regKi3 (reg_not_mem_of_val (by ki2_reg_val))).trans hKi3)
      ((hFrC3 regKiMask (reg_not_mem_of_val (by ki2_reg_val))).trans hMask)
      ((hFrC3 regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hW1)
      (by rw [hAL3]; exact hFitLen1) (fun k _ => by rw [hC3_m]; exact hG.hMemFits _)
      (Or.inr (by rw [hAP3, hAL3]; omega)) (by rw [hAP3, hAL3]; unfold Fits; omega)
      (by rw [hAL3]; unfold Fits; omega) (by rw [hAL3]; omega)
  have hAL4' : c4.data.regs regALen = xBits.length + 1 := by rw [hAL4, hAL3]
  have hMem4Eq : c4.data.mem = writeWords c.data.mem (stageBank w j + 1) (packBits w (false :: xBits)) := by
    rw [hMem4, hAP3, hAL3, hC3_m, hInBits]
  have ht4' : 2 * c4.time ≤ 2 * c.time + 17 * wordsFor w xBits.length + 42 := by rw [hAL3] at ht4; omega
  have hC4_Fr : ∀ rg, rg ∉ ([regKiSaveOut, regAPtr, regALen, regCur, regPaused, regSrcB, regTmp1, regTmp2, regTmp3] : List _) →
      c4.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hFr4 rg (by simp [hrg])).trans (hFrC3 rg (by simp [hrg]))
  have hC4_O : c4.data.regs regOne = 1 := (hC4_Fr regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hG.hOne
  have hC4_SBit : c4.data.regs (sBit j) = if b then 1 else 0 :=
    (hC4_Fr (sBit j) (reg_not_mem_of_val (by ki2_reg_val))).trans hSBit
  have hPF_ne : (packBits w (false :: xBits)).length ≥ 1 := by
    rw [packBits_length hw0]; exact Nat.succ_le_of_lt (by simpa using wordsFor_gt_div_of_lt hw0 (Nat.succ_pos xBits.length))
  let w0 := (packBits w (false :: xBits))[0]'(by omega)
  have hReadW0 : Function.update c4.data.mem (stageBank w j) (xBits.length + 1) (stageBank w j + 1) = w0 := by
    rw [Function.update_of_ne (by omega), hMem4Eq]
    simpa [w0] using writeWords_in c.data.mem (stageBank w j + 1) (packBits w (false :: xBits)) 0 (by omega)
  have hFitW0' : Fits w (w0 ||| if b then 1 else 0) :=
    Nat.or_lt_two_pow (packBits_mem_lt (false :: xBits) (List.getElem_mem _))
      (by cases b <;> [exact Nat.two_pow_pos w; exact Nat.one_lt_two_pow (by omega)])
  have hSBitNe : ∀ k : ℕ, k < 22 → (sBit (r_A := r_A) j).val ≠ k := fun k hk => by rw [sBit_val]; omega
  let post7 : RAMProgram (linkRegs rChain r_A) :=
    [.const regBank (stageBank w j), .store regBank regALen, .bin .add regTmp1 regBank regOne,
     .load regTmp2 regTmp1, .bin .or regTmp2 regTmp2 (sBit j), .store regTmp1 regTmp2, .const regKiSavePh 2]
  let c11 := straightCfgRun post7 c4
  have dPost7 := straightCfgRun_dnq (w := w) (maxTime := maxTime) post7 c4
    (by simpa [post7, fastShiftLeft1Code_length, Nat.add_assoc] using hPPost0) hpc4 (by simp [post7]; omega) (by
      ki2_simp_regs [post7, hSBitNe 17 (by decide), hSBitNe 16 (by decide), hSBitNe 3 (by decide),
        hAL4', hC4_O, hReadW0, hC4_SBit]
      exact ⟨by unfold Fits; omega, trivial, by unfold Fits; omega, trivial, hFitW0', trivial, ki_fits_of_lt_64 hw64 (by decide), trivial⟩)
  have hMem11Eq : c11.data.mem = writeWords c.data.mem (stageBank w j) ((b :: xBits).length :: packBits w (b :: xBits)) := by
    ki2_simp_regs [c11, post7, hSBitNe 17 (by decide), hSBitNe 16 (by decide), hSBitNe 3 (by decide),
      hAL4', hC4_O, hReadW0, hC4_SBit]
    rw [hMem4Eq, packBits_cons_eq_or_bit0 (by omega) b xBits]
    cases hPF : packBits w (false :: xBits) with
    | nil => rw [hPF] at hPF_ne; simp at hPF_ne
    | cons x0 rest =>
        have hx0 : w0 = x0 := by simp [w0, hPF]
        rw [hx0]; funext a
        by_cases ha1 : a = stageBank w j + 1
        · subst ha1; rw [Function.update_self]
          simpa using (writeWords_in c.data.mem (stageBank w j) ((b :: xBits).length :: (x0 ||| if b then 1 else 0) :: rest) 1 (by simp)).symm
        · rw [Function.update_of_ne ha1]
          by_cases ha0 : a = stageBank w j
          · subst ha0; rw [Function.update_self]
            simpa using (writeWords_in c.data.mem (stageBank w j) ((b :: xBits).length :: (x0 ||| if b then 1 else 0) :: rest) 0 (by simp)).symm
          · rw [Function.update_of_ne ha0]
            by_cases haIn : stageBank w j + 2 ≤ a ∧ a < stageBank w j + 2 + rest.length
            · let m := a - (stageBank w j + 2)
              have hL := writeWords_in c.data.mem (stageBank w j + 1) (x0 :: rest) (m + 1) (by dsimp [m]; simp; omega)
              have hR := writeWords_in c.data.mem (stageBank w j) ((b :: xBits).length :: (x0 ||| if b then 1 else 0) :: rest) (m + 2) (by dsimp [m]; simp; omega)
              rw [show stageBank w j + 1 + (m + 1) = a by dsimp [m]; omega] at hL
              rw [show stageBank w j + (m + 2) = a by dsimp [m]; omega] at hR; rw [hL, hR]; rfl
            · rw [writeWords_out _ _ _ _ (by simp; omega), writeWords_out _ _ _ _ (by simp; omega)]
  have hFr11 : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regBank, regKiSavePh, regKiSaveOut, regAPtr, regALen, regCur, regPaused, regSrcB, regTmp1, regTmp2, regTmp3] : List _) →
      c11.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (straightCfgRun_reg_frame post7 c4 rg (by simp [post7, writtenRegs, instrWrittenRegs, hrg])).trans
      (hC4_Fr rg (by simp [hrg]))
  have hG11 : GlobalStateInv w c11 :=
    mkGInv_frame_caps hG hFr11 (reg_not_mem_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))
      (reg_not_mem_of_val (by ki2_reg_val)) (fun cls => reg_not_mem_of_val (by ki2_reg_val))
      (fun a => by
        rw [hMem11Eq, writeWords_cons]
        refine writeWords_packBits_lt (fun b => ?_) _ _ a
        by_cases hb : b = stageBank w j; subst hb; rw [Function.update_self]; exact hFitLen1
        rw [Function.update_of_ne hb]; exact hG.hMemFits b)
      (fun a ha => by
        simp only [c11, post7, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval, Function.update_self,
          Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regOne (r_A := r_A) ≠ regBank),
          Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regTmp1 (r_A := r_A) ≠ regTmp2),
          hC4_O, Finset.mem_insert] at ha
        rcases ha with rfl | rfl | rfl | ha4
        · omega
        · omega
        · omega
        · have ha3 := hTc4 ha4; rw [hAP3, hAL3] at ha3; simp only [Finset.mem_union, Finset.mem_Ico] at ha3
          rcases ha3 with (haC | ⟨_, _⟩) | ⟨_, _⟩
          · simp only [c3, pre3, straightCfgRun, straightCfgStep, RAMData.set, Function.update_self, Finset.mem_insert] at haC
            rcases haC with rfl | hC; omega; exact hG.hTouched a hC
          · omega
          · omega)
  refine ⟨c11, (dPre3.ramExec_eq (spec := spec)).trans (hs4.trans (dPost7.ramExec_eq (spec := spec))),
    hG11, by rw [straightCfgRun_pc post7 c4 (by simp [post7, instrStraightTag]), hpc4]; rfl,
    by simp [c11, post7, straightCfgRun, straightCfgStep, RAMData.set,
         Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regBank (r_A := r_A) ≠ regKiSavePh),
         Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regBank (r_A := r_A) ≠ regTmp2),
         Function.update_of_ne (reg_ne_of_val (by ki2_reg_val) : regBank (r_A := r_A) ≠ regTmp1)],
    by simp [c11, post7, straightCfgRun, straightCfgStep, RAMData.set], hMem11Eq,
    (straightCfgRun_queries post7 c4).trans (hq4.trans (straightCfgRun_queries pre3 c)),
    by rw [straightCfgRun_time post7 c4 (by simp [post7, instrStraightTag])]; dsimp [post7]; omega, hFr11⟩

end GadgetExec

/-! ## §2. Unified 2-Stage 3-Phase Execution Engine (`ki2Phase_exec`) -/

section PhaseEngine

set_option maxHeartbeats 600000 in
/-- Execute any relocated `primSpec` phase `p₀` (`phIdx : Fin 3`) inside either Stage-1
`kiClose2Prog1` (`initP`, `handlePreP`, `chDoneP`) or Stage-2 `kiClose2Prog2` (`resumeP`,
`handlePostP`, `finishP`), coupling directly to `evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt)`!
Tracks `tRem ≤ T₀` inside `Inv_ext` so `hExit` automatically receives `Fits w outBits.length`! -/
theorem ki2Phase_exec (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {r_A w slotWords maxTime : ℕ} {β : Type}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {r₀ : ℕ} (hr₀ : r₀ ≤ 256)
    {p : RAMProgram (linkRegs rChain r_A)}
    (rCallPC dPC₁ afterD1 phaseRetPC abortPC pc0 pc1 pc2 : ℕ)
    (p0 p1 p2 : RAMProgram r₀)
    (phIdx : Fin 3) (p₀ : RAMProgram r₀) (basePC exitPC T₀ Q₀ Sp₀ df tailReserve4 : ℕ)
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (K_abort : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (K_cont : List Bool → RAMCfg r₀ → (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (K_none : (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (hD1PC : dPC₁ = rCallPC + 82)
    (hAfterD1 : afterD1 = dPC₁ + queryDispatchLen .twoSum)
    (hPhaseRet : phaseRetPC = afterD1 + 78)
    (hPhMatch : (phIdx = 0 → basePC = pc0 ∧ p₀ = p0) ∧
      (phIdx = 1 → basePC = pc1 ∧ p₀ = p1) ∧
      (phIdx = 2 → basePC = pc2 ∧ p₀ = p2))
    (hDf : advDispFuel (advQuerySitesAux 0 p₀).length ≤ df)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hT0Bank : T₀ ≤ bankSz w)
    (hWT0 : w * T₀ + 1 < 2 ^ w)
    (hTailMin : 100 ≤ tailReserve4)
    (hPUnit : ProgAt p basePC
      (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
        basePC rCallPC exitPC abortPC p₀))
    (hPRouter : ProgAt p rCallPC (ki2RouterCode abortPC))
    (hPShl : ProgAt p (rCallPC + 2) (fastShiftLeft1Code (hubBuf1Addr w) (rCallPC + 2)))
    (hPPrep1 : ProgAt p (rCallPC + 80) [ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ])
    (hPD1 : ProgAt p dPC₁ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC dPC₁))
    (hPShr : ProgAt p afterD1 (fastShiftRight1Code (hubBuf2Addr w) afterD1))
    (hPRetPh : ProgAt p phaseRetPC
      [ .branch (.eq regKiSavePh regZero) (relocCallDispPC2 pc0 p0),
        .branch (.eq regKiSavePh regOne) (relocCallDispPC2 pc1 p1),
        .jump (relocCallDispPC2 pc2 p2) ])
    (snap : RAMSnapshot r₀) (inBits : List Bool)
    (rCaps₀ caps₀ : Fin 4 → ℕ) (c_start : RAMCfg (linkRegs rChain r_A))
    (hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_ab → c_ab.pc = abortPC →
      c_ab.data.regs regKiMode = c_start.data.regs regKiMode →
      c_ab.time + 5 ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p maxTime c_ab))
        K_abort)
    (hFitsSnap : RAMDataFits w snap.data)
    (hInLenFit : Fits w inBits.length)
    (hInMem : 1 + (packBits w inBits).length ≤ bankSz w)
    (hPostMem : ∀ out snap', post₀ out snap' → ∀ a ∈ snap'.touched, a < bankSz w)
    (hHalts : RAMPhaseHaltsAt primSpec w RAMMacros.none p₀ T₀ Q₀ Sp₀ primAnsBudget post₀ snap inBits)
    (hGStart : GlobalStateInv w c_start)
    (hpcStart : c_start.pc = basePC)
    (hBankStart : c_start.data.regs regBank = stageBank w j)
    (hKi3Start : c_start.data.regs regKi3 = 3)
    (hKiW1Start : c_start.data.regs regKiWSub1 = w - 1)
    (hKiMStart : c_start.data.regs regKiMask = 2 ^ (w - 1) - 1)
    (hPhStart : c_start.data.regs regKiSavePh = phIdx.val)
    (hPRStart : c_start.data.regs regKiPrimRem = rCaps₀ 0)
    (hFitR0 : Fits w (rCaps₀ 0))
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w j + u) =
      (writeWords snap.data.mem 0 (inBits.length :: packBits w inBits)) u)
    (hTimeStart : 4 * c_start.time + 39 * T₀ + (270 + 8 * df) * Q₀ + tailReserve4 ≤ 4 * maxTime)
    (hExit : ∀ (outBits : List Bool) (c₀' : RAMCfg r₀) (rCaps' caps' : Fin 4 → ℕ)
        (c_ex : RAMCfg (linkRegs rChain r_A)),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ →
      c₀'.time ≤ T₀ →
      c₀'.queries ≤ Q₀ →
      (∀ a ∈ c₀'.touched, a < bankSz w) →
      RAMDataFits w c₀'.data →
      Fits w outBits.length →
      GlobalStateInv w c_ex →
      c_ex.pc = exitPC →
      c_ex.data.regs regBank = stageBank w j →
      c_ex.data.regs regKi3 = 3 →
      c_ex.data.regs regKiWSub1 = w - 1 →
      c_ex.data.regs regKiMask = 2 ^ (w - 1) - 1 →
      c_ex.data.regs regKiPrimRem = rCaps' 0 →
      rCaps' 0 ≤ rCaps₀ 0 →
      (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
      c_ex.data.regs regALen = outBits.length →
      stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ i)) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = c₀'.data.mem u) →
      (∀ rg, rg ≠ regBank → rg ≠ regKiSavePh → rg ≠ regKiPrimRem →
        (∀ cls, rg ≠ capReg cls) →
        (∀ i : Fin r₀, rg ≠ fR (embStage j hr₀ i)) →
        rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regCur, regPaused,
          regSrcB, regTmp1, regTmp2, regTmp3, regKiSaveOut] : List _) →
        c_ex.data.regs rg = c_start.data.regs rg) →
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) →
        (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
        c_ex.data.mem addr = c_start.data.mem addr) →
      4 * c_ex.time + 39 * (T₀ - c₀'.time) + 39 * (1 + wordsFor w outBits.length) + tailReserve4 ≤
        4 * maxTime + 24 →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel_final caps'
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p maxTime c_ex))
        (K_cont outBits c₀' rCaps')) :
    CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel_final caps₀
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (ramExec (spec := MPrimGA ℓ Pt) w p maxTime c_start))
      (evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) K_abort
        (fun res rCaps' => match res with | none => K_none rCaps' | some (out, c') => K_cont out c' rCaps')
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (ramRunPhase (spec := primSpec) w RAMMacros.none p₀ T₀ snap inBits))
        rCaps₀) := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  obtain ⟨_, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  have hInPackFit : Fits w ((packBits w inBits).length + 1) := by unfold Fits; omega
  let c₀Init : RAMCfg r₀ :=
    ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (inBits.length :: packBits w inBits)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w inBits).length + 1)⟩
  have hLoad₀ : ramLoad w snap inBits = some c₀Init := by
    unfold ramLoad; dsimp only; simp only [hInLenFit, hInPackFit, and_self, ↓reduceIte]; rfl
  have hRunEq : ramRunPhase (spec := primSpec) w RAMMacros.none p₀ T₀ snap inBits = ramExec (spec := primSpec) w p₀ T₀ c₀Init := by
    rw [ramRunPhase_eq_ramExec, hLoad₀]
  rw [hRunEq]
  have hFitsInit : RAMDataFits w c₀Init.data := ramDataFits_ramLoad hFitsSnap hLoad₀
  have hH0 : ramRunHaltsAt primSpec w p₀ T₀ Q₀ Sp₀ primAnsBudget (fun s => ∀ x ∈ s, x < bankSz w) post₀ T₀ c₀Init :=
    (np_ramRunHaltsAt_iff primSpec w p₀ T₀ Q₀ Sp₀ primAnsBudget (fun s => ∀ x ∈ s, x < bankSz w) post₀ T₀ c₀Init).1
      (ramRunHaltsAt_of_supportAnsAt primSpec (memOK := fun s => ∀ x ∈ s, x < bankSz w)
        shortAnsNonemptyAt_primSpec (fun hSub h a ha => h a (hSub ha)) fun o ho => by
        have ho' : o ∈ supportAnsAt (spec := primSpec) primAnsBudget (ramRunPhase (spec := primSpec) w RAMMacros.none p₀ T₀ snap inBits) := by
          rw [hRunEq]; rwa [ramRunWithin_eq_ramExec w p₀ T₀ T₀ c₀Init (by dsimp [c₀Init]; omega)] at ho
        obtain ⟨out, c', rfl, ht, hq, hCard, hp⟩ := hHalts o ho'
        exact ⟨out, c', rfl, ht, hq, hCard, hp, hPostMem out ⟨c'.data, c'.touched⟩ hp⟩)
  let PresReg : Fin (linkRegs rChain r_A) → Prop := fun rg =>
    rg ≠ regBank ∧ rg ≠ regKiSavePh ∧ rg ≠ regKiPrimRem ∧ (∀ cls, rg ≠ capReg cls) ∧
    (∀ i : Fin r₀, rg ≠ fR (embStage j hr₀ i)) ∧
    rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regCur, regPaused,
      regSrcB, regTmp1, regTmp2, regTmp3, regKiSaveOut] : List _)
  let Inv_ext : ℕ → ℕ → (Fin 4 → ℕ) → (Fin 4 → ℕ) → RAMCfg (linkRegs rChain r_A) → Prop :=
    fun tRem qRem rCaps caps c_L =>
      GlobalStateInv w c_L ∧ c_L.data.regs regBank = stageBank w j ∧
      c_L.data.regs regKi3 = 3 ∧ c_L.data.regs regKiWSub1 = w - 1 ∧
      c_L.data.regs regKiMask = 2 ^ (w - 1) - 1 ∧ c_L.data.regs regKiSavePh = phIdx.val ∧
      c_L.data.regs regKiPrimRem = rCaps 0 ∧ rCaps 0 ≤ rCaps₀ 0 ∧ tRem ≤ T₀ ∧
      (∀ cls : Fin 4, c_L.data.regs (capReg cls) = caps cls) ∧
      (∀ rg, PresReg rg → c_L.data.regs rg = c_start.data.regs rg) ∧
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) →
        (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) → c_L.data.mem addr = c_start.data.mem addr) ∧
      4 * c_L.time + 39 * tRem + (270 + 8 * df) * qRem + tailReserve4 ≤ 4 * maxTime
  have hPhaseRetExec : ∀ (c_r : RAMCfg (linkRegs rChain r_A)),
      c_r.pc = phaseRetPC → c_r.data.regs regZero = 0 → c_r.data.regs regOne = 1 →
      c_r.data.regs regKiSavePh = phIdx.val → c_r.time + 3 ≤ maxTime →
      ∃ c_d : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := MPrimGA ℓ Pt) w p maxTime c_r = ramExec (spec := MPrimGA ℓ Pt) w p maxTime c_d ∧
        c_d.pc = relocCallDispPC2 basePC p₀ ∧ c_d.data = c_r.data ∧ c_d.queries = c_r.queries ∧
        c_d.touched = c_r.touched ∧ c_d.time ≤ c_r.time + 3 := by
    intro c_r hpcR hZR hOR hPhR hTR
    obtain ⟨c_d, hs, hpcD, hd, hq, htc, ht⟩ := ki_phaseRet_exec (spec := MPrimGA ℓ Pt) (w := w) phIdx hPRetPh c_r hpcR hZR hOR hPhR hTR
    have hTgt : (match phIdx.val with | 0 => relocCallDispPC2 pc0 p0 | 1 => relocCallDispPC2 pc1 p1 | _ => relocCallDispPC2 pc2 p2) = relocCallDispPC2 basePC p₀ := by
      fin_cases phIdx
      · obtain ⟨rfl, rfl⟩ := hPhMatch.1 rfl; rfl
      · obtain ⟨rfl, rfl⟩ := hPhMatch.2.1 rfl; rfl
      · obtain ⟨rfl, rfl⟩ := hPhMatch.2.2 rfl; rfl
    exact ⟨c_d, hs, hpcD.trans hTgt, hd, hq, htc, ht⟩
  have hLenBound : ∀ n : ℕ, wordsFor w n ≤ T₀ → Fits w (n + 1) := fun n hn => by
    have hLe := ki_len_le_w_mul_wordsFor hw0 n; have := Nat.mul_le_mul_left w hn; unfold Fits; omega
  have hInvStep : ∀ {tRem₁ tRem₂ qRem : ℕ} {rCaps caps : Fin 4 → ℕ} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem₁ qRem rCaps caps c₁ → tRem₂ + 1 ≤ tRem₁ → c₂.time ≤ c₁.time + 2 → c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico (stageBank w j) (stageBank w j + bankSz w) →
      (∀ rg : Fin (linkRegs rChain r_A), rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (embStage j hr₀ i)) → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c₂.data.mem addr = c₁.data.mem addr) →
      (∀ addr, stageBank w j ≤ addr → addr < stageBank w j + bankSz w → c₂.data.mem addr < 2 ^ w) →
      Inv_ext tRem₂ qRem rCaps caps c₂ := by
    intro tRem₁ tRem₂ qRem rCaps caps c₁ c₂ ⟨hG1, hBk1, hK31, hW11, hM1, hPh1, hP1, hLe0, hTLe1, hCp1, hPr1, hMm1, hTm1⟩
      htD htC _ hTcC hRegC hMemC hMemIn
    have hG2 : GlobalStateInv w c₂ :=
      ⟨(hRegC regZero (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans hG1.hZero,
       (hRegC regOne (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans hG1.hOne,
       (hRegC regW (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans hG1.hW,
       fun a => by by_cases hIn : stageBank w j ≤ a ∧ a < stageBank w j + bankSz w; exact hMemIn a hIn.1 hIn.2; rw [hMemC a (by omega)]; exact hG1.hMemFits a,
       fun a ha => by have ha' := hTcC ha; simp only [Finset.mem_union, Finset.mem_Ico] at ha'; rcases ha' with ha1 | ⟨_, _⟩; exact hG1.hTouched a ha1; omega,
       fun cls => by rw [hRegC (capReg cls) (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))]; exact hG1.hCapsFit cls⟩
    refine ⟨hG2,
      (hRegC regBank (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans hBk1,
      (hRegC regKi3 (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans hK31,
      (hRegC regKiWSub1 (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans hW11,
      (hRegC regKiMask (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans hM1,
      (hRegC regKiSavePh (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans hPh1,
      (hRegC regKiPrimRem (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans hP1,
      hLe0, by omega,
      fun cls => (hRegC (capReg cls) (reg_ne_of_val (by ki2_reg_val)) (fun i => reg_ne_of_val (by ki2_reg_val))).trans (hCp1 cls),
      fun rg hrg => (hRegC rg (fun h => hrg.2.2.2.2.2 (by simp [h])) hrg.2.2.2.2.1).trans (hPr1 rg hrg),
      fun a hOutB hOutH => (hMemC a hOutB).trans (hMm1 a hOutB hOutH), by omega⟩
  have hExecEq := relocCallUnit2_exec_abortQB4 (r_A := r_A)
    (ansSrc := primAnsBudget) (ansOut := mprimAnsBudget ℓ) (clsP := clsPredTwoSum)
    (T₀ := T₀) (Q₀ := Q₀) (Sp₀ := Sp₀) (maxTime := maxTime) (post₀ := post₀)
    (embStage j hr₀) (fun _ _ h => embStage_injective j hr₀ h)
    regBank (stageBank w j) (bankSz w) basePC rCallPC exitPC abortPC p₀
    ki2SrcCls (ki2SimSrc ℓ Pt) Inv_ext Rel_final K_abort (fun out c' rCaps' => K_cont out c' rCaps') (fun rCaps' => K_none rCaps')
    (by omega) (by omega) (by unfold Fits; omega) (by unfold Fits; omega) hSitesLt hPUnit
    hInvStep (fun hI => hI.2.1) (fun hI => by have := hI.2.2.2.2.2.2.2.2.2.2.2.2; omega)
    -- `hQueryAbort`
    (fun qRem rCaps caps c₀ c_q ptr len outR outLen k hk q_src rem hCap0 hFits0 hDec hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ hPre => by
      obtain ⟨c_pre, ⟨hGPre, hBkPre, hK3Pre, hW1Pre, hMPre, hPhPre, hPPre, hLe0, hTLePre, hCpPre, hPrPre, hMmPre, hTmPre⟩,
        htQ, hqQ, hTcQ, hMemQ, hFrQ⟩ := hPre
      have hOneQ : c_q.data.regs regOne = 1 := (hFrQ regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hGPre.hOne
      have hPRQ : c_q.data.regs regKiPrimRem = rCaps 0 := (hFrQ regKiPrimRem (reg_not_mem_of_val (by ki2_reg_val))).trans hPPre
      have hRtr := ki2Router_exec (spec := MPrimGA ℓ Pt) (w := w) (maxTime := maxTime) hPRouter c_q hpcQ hZQ hOneQ
        (by rw [hPRQ]; unfold Fits at hFitR0 ⊢; omega) (by omega)
      simp only [show c_q.data.regs regKiPrimRem = 0 by rw [hPRQ]; exact hCap0, ↓reduceIte] at hRtr
      obtain ⟨c_ab, hsAb, hpcAb, hDataAb, _, hTcAb, htAb⟩ := hRtr
      have hGAb : GlobalStateInv w c_ab :=
        mkGInv_frame_caps hGPre (fun rg hrg => by rw [hDataAb]; exact hFrQ rg hrg)
          (reg_not_mem_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))
          (reg_not_mem_of_val (by ki2_reg_val)) (fun cls => reg_not_mem_of_val (by ki2_reg_val))
          (fun a => by rw [hDataAb, hMemQ]; exact hGPre.hMemFits a) (fun a ha => by rw [hTcAb, hTcQ] at ha; exact hGPre.hTouched a ha)
      have hModeAb : c_ab.data.regs regKiMode = c_start.data.regs regKiMode := by
        rw [hDataAb, hFrQ regKiMode (reg_not_mem_of_val (by ki2_reg_val))]
        exact hPrPre regKiMode ⟨reg_ne_of_val (by ki2_reg_val), reg_ne_of_val (by ki2_reg_val), reg_ne_of_val (by ki2_reg_val),
          fun cls => reg_ne_of_val (by ki2_reg_val), fun i => reg_ne_of_val (by ki2_reg_val), reg_not_mem_of_val (by ki2_reg_val)⟩
      rw [hsAb]; exact hAbortCoup caps c_ab hGAb hpcAb hModeAb (by omega))
    -- `hQuery`
    (fun qRem rCaps caps c₀ c_q ptr len outR outLen k hk q_src rem K_after
        hPosR hFits0 hSite hAtQ hPreT0 hPreQ0 hDec hInBank0 hAns
        hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ hAOutQ hRetQ hRegsQ hMemQ hPre hResume => by
      obtain ⟨c_pre, ⟨hGPre, hBkPre, hK3Pre, hW1Pre, hMPre, hPhPre, hPPre, hLe0, hTLePre, hCpPre, hPrPre, hMmPre, hTmPre⟩,
        htQ, hqQ, hTcQ, hMemQ_pre, hFrQ⟩ := hPre
      have hOneQ : c_q.data.regs regOne = 1 := (hFrQ regOne (reg_not_mem_of_val (by ki2_reg_val))).trans hGPre.hOne
      have hPRQ : c_q.data.regs regKiPrimRem = rCaps 0 := (hFrQ regKiPrimRem (reg_not_mem_of_val (by ki2_reg_val))).trans hPPre
      have hCapQ : ∀ cls : Fin 4, c_q.data.regs (capReg cls) = caps cls := fun cls =>
        (hFrQ (capReg cls) (reg_not_mem_of_val (by ki2_reg_val))).trans (hCpPre cls)
      have hRtr := ki2Router_exec (spec := MPrimGA ℓ Pt) (w := w) (maxTime := maxTime) hPRouter c_q hpcQ hZQ hOneQ
        (by rw [hPRQ]; unfold Fits at hFitR0 ⊢; omega) (by omega)
      simp only [show c_q.data.regs regKiPrimRem ≠ 0 by rw [hPRQ]; exact Nat.ne_of_gt hPosR, ↓reduceIte] at hRtr
      obtain ⟨c_r1, hsR1, hpcR1, hMemR1, hqR1, hTcR1, htR1, hPR_r1, hFrR1⟩ := hRtr
      rw [Nat.mul_succ] at hTmPre
      have hAP_r1 : c_r1.data.regs regAPtr = c_q.data.regs regAPtr := hFrR1 regAPtr (reg_ne_of_val (by ki2_reg_val))
      have hAL_r1 : c_r1.data.regs regALen = c_q.data.regs regALen := hFrR1 regALen (reg_ne_of_val (by ki2_reg_val))
      have hAO_r1 : c_r1.data.regs regAOut = c_q.data.regs regAOut := hFrR1 regAOut (reg_ne_of_val (by ki2_reg_val))
      have hRet_r1 : c_r1.data.regs regRetIdx = c_q.data.regs regRetIdx := hFrR1 regRetIdx (reg_ne_of_val (by ki2_reg_val))
      have hCap_r1 : ∀ cls : Fin 4, c_r1.data.regs (capReg cls) = caps cls := fun cls =>
        (hFrR1 (capReg cls) (reg_ne_of_val (by ki2_reg_val))).trans (hCapQ cls)
      have hGR1 : GlobalStateInv w c_r1 :=
        mkGInv_frame_caps (W := [regKiPrimRem, regAPtr, regALen, regAOut, regRetIdx, regTmp1]) hGPre (fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          exact (hFrR1 rg hrg.1).trans (hFrQ rg (by simp [hrg])))
          (reg_not_mem_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))
          (reg_not_mem_of_val (by ki2_reg_val)) (fun cls => reg_not_mem_of_val (by ki2_reg_val))
          (fun a => by rw [hMemR1, hMemQ_pre]; exact hGPre.hMemFits a) (fun a ha => by rw [hTcR1, hTcQ] at ha; exact hGPre.hTouched a ha)
      intro hQB
      have hQB0 := isQueryBoundP_inr_step4 (fun cls => liftPred (clsPredTwoSum cls))
        (.inl q_src : (specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).Domain)
        (fun ans => K_after ⟨ans.1, (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt)
          primAnsBudget (sessPrimAnsBudget ℓ) q_src ans.1).1 ans.2⟩)
        caps 0 rfl (fun cls hne => by fin_cases cls <;> simp at hne <;> rfl) (fun cls => by
          have h0 := hQB cls; dsimp only [ki2SimSrc] at h0; rw [map_eq_bind_pure_comp, bind_assoc] at h0
          dsimp only [Function.comp_apply, pure_bind] at h0 ⊢; exact h0)
      have hFitQ1 : Fits w (c_q.data.regs regALen + 1) := by
        have := hLenBound (c_q.data.regs regALen) (by rw [hALQ]; omega); unfold Fits at this ⊢; omega
      have hInBuf1 : wordsFor w (c_q.data.regs regALen + 1) ≤ bankSz w := by
        have h1 := wordsFor_succ hw0 (c_q.data.regs regALen); have h2 := wordsFor_ge hw0 (c_q.data.regs regALen)
        rw [hALQ] at h1 h2 ⊢; omega
      have hCall := kiRPrimCall_exec (spec_src := primSpec) (spec_out := MPrimGA ℓ Pt)
        (ansOut := mprimAnsBudget ℓ) (maxTime := maxTime) (abortPC := abortPC) (prePC := rCallPC + 2)
        (mode := .twoSum) (p := p) G_geom (by decide) (by decide) hPShl
        (by simpa [show rCallPC + 2 + 78 = rCallPC + 80 by omega] using hPPrep1)
        (by simpa [show rCallPC + 2 + 80 = dPC₁ by omega] using hPD1)
        (by simpa [show rCallPC + 2 + 80 + queryDispatchLen .twoSum = afterD1 by omega] using hPShr)
        (q_src := q_src) (q_out := .inl q_src) (rem := rem)
        (fun bs hD => decode_sum_inl_cons hD) (fun v _ hb0 _ => by simp [leafBitTag, hb0]) id (fun _ => rfl)
        c_r1 hGR1 hpcR1
        ((hFrR1 regKi3 (reg_ne_of_val (by ki2_reg_val))).trans ((hFrQ regKi3 (reg_not_mem_of_val (by ki2_reg_val))).trans hK3Pre))
        ((hFrR1 regKiMask (reg_ne_of_val (by ki2_reg_val))).trans ((hFrQ regKiMask (reg_not_mem_of_val (by ki2_reg_val))).trans hMPre))
        ((hFrR1 regKiWSub1 (reg_ne_of_val (by ki2_reg_val))).trans ((hFrQ regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hW1Pre))
        (by rw [hCap_r1 0]; exact hQB0.1) (by rw [hAP_r1, hAL_r1]; omega)
        (by rw [hAO_r1, hAOutQ]; split_ifs <;> omega) (by rw [hAL_r1]; exact hFitQ1) (by rw [hAL_r1]; exact hInBuf1)
        (by rw [hAP_r1, hAL_r1, hMemR1, hUnpQ]; exact hDec) (fun h => absurd h (by decide))
        (by intro a haOut; dsimp only [id]
            have haSrc : ShortAnsAt primSpec primAnsBudget q_src a :=
              (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt) primAnsBudget (sessPrimAnsBudget ℓ) q_src a).1 haOut
            obtain ⟨htA, _, hIcoO⟩ := hAns ⟨a, haSrc⟩; dsimp only at htA hIcoO
            rw [packBits_length hw0] at htA hIcoO
            have hFitB := hLenBound (BitCodec.encode (⟨q_src, a⟩ : Σ q', primSpec.Range q')).length (by omega)
            have hWfB1 : wordsFor w ((BitCodec.encode (⟨q_src, a⟩ : Σ q', primSpec.Range q')).length + 1) ≤ bankSz w := by
              rw [wordsFor_succ hw0]; have := wordsFor_ge hw0 (BitCodec.encode (⟨q_src, a⟩ : Σ q', primSpec.Range q')).length; omega
            have hOutEnd : c_r1.data.regs regAOut + wordsFor w (BitCodec.encode (⟨q_src, a⟩ : Σ q', primSpec.Range q')).length ≤ 12 * bankSz w := by
              rw [hAO_r1, hAOutQ]
              by_cases hZ : wordsFor w (BitCodec.encode (⟨q_src, a⟩ : Σ q', primSpec.Range q')).length = 0
              · split_ifs <;> omega
              · have hIn0 := hIcoO (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_refl _, by omega⟩)
                have hLast := hIcoO (c₀.data.regs outR + wordsFor w (BitCodec.encode (⟨q_src, a⟩ : Σ q', primSpec.Range q')).length - 1)
                  (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
                simp only [hIn0, ↓reduceIte]; omega
            exact ⟨by unfold Fits at hFitB ⊢; omega, hWfB1, hOutEnd, by rw [hAL_r1, hALQ]; omega⟩)
        (by rw [hAL_r1, hALQ]; omega)
      obtain ⟨nextC, hSimCall, hSpec⟩ := hCall
      rw [hsR1, hSimCall]; dsimp only [ki2SimSrc]; rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
      refine CoupPure.bind (CoupPure.refl _) fun ans₁ ans₂ hEqA => by
        subst hEqA; let ans := ans₁
        obtain ⟨hGN, hpcN, hOLN, hCap0N, hFrN, hMemNIn, hMemNOut, hqN, htN⟩ := hSpec ans
        dsimp only [id] at hOLN hMemNIn hMemNOut htN
        set outBits := BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', primSpec.Range q')
        have hPhN : (nextC ans).data.regs regKiSavePh = phIdx.val :=
          (hFrN regKiSavePh (reg_not_mem_of_val (by ki2_reg_val))).trans
            ((hFrR1 regKiSavePh (reg_ne_of_val (by ki2_reg_val))).trans ((hFrQ regKiSavePh (reg_not_mem_of_val (by ki2_reg_val))).trans hPhPre))
        have haSrc : ShortAnsAt primSpec primAnsBudget q_src ans.1 :=
          (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt) primAnsBudget (sessPrimAnsBudget ℓ) q_src ans.1).1 ans.2
        obtain ⟨hAT, _, hAMem⟩ := hAns ⟨ans.1, haSrc⟩; dsimp only at hAT hAMem
        have hPLen : (packBits w outBits).length = wordsFor w outBits.length := packBits_length hw0 _
        rw [hPLen] at hAT hAMem
        have hOutREnd : 0 < wordsFor w outBits.length →
            c₀.data.regs outR + wordsFor w outBits.length ≤ bankSz w ∧ c_r1.data.regs regAOut = c₀.data.regs outR + stageBank w j := fun hPosW => by
          have hIn0 := hAMem (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_refl _, by omega⟩)
          have hLast := hAMem (c₀.data.regs outR + wordsFor w outBits.length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          exact ⟨by omega, by rw [hAO_r1, hAOutQ]; simp only [hIn0, ↓reduceIte]⟩
        obtain ⟨c_d, hsD, hpcD, hDataD, hqD, hTcD, htD⟩ :=
          hPhaseRetExec (nextC ans) (by rw [hpcN, hPhaseRet, hAfterD1, hD1PC]) hGN.hZero hGN.hOne hPhN (by rw [hAL_r1, hALQ] at htN; omega)
        rw [hsD]
        exact hResume ⟨ans.1, haSrc⟩ c_d hpcD (by rw [hDataD]; exact hGN.hZero) (by rw [hDataD]; exact hOLN)
          (by rw [hDataD, hFrN regRetIdx (reg_not_mem_of_val (by ki2_reg_val)), hRet_r1]; exact hRetQ)
          (fun i => by rw [hDataD, hFrN _ (reg_not_mem_of_val (by ki2_reg_val)), hFrR1 _ (reg_ne_of_val (by ki2_reg_val))]; exact hRegsQ i)
          (fun u hu => by
            rw [hDataD]
            by_cases hIn : c₀.data.regs outR ≤ u ∧ u < c₀.data.regs outR + (packBits w outBits).length
            · have hAOutEq := (hOutREnd (by rw [hPLen] at hIn; omega)).2
              have hjLt : u - c₀.data.regs outR < (packBits w outBits).length := by omega
              rw [show stageBank w j + u = c_r1.data.regs regAOut + (u - c₀.data.regs outR) by omega, hMemNIn _ hjLt]
              have hWIn := writeWords_in c₀.data.mem (c₀.data.regs outR) (packBits w outBits) (u - c₀.data.regs outR) hjLt
              rw [show c₀.data.regs outR + (u - c₀.data.regs outR) = u by omega] at hWIn; exact hWIn.symm
            · have hOutA : stageBank w j + u < c_r1.data.regs regAOut ∨ c_r1.data.regs regAOut + (packBits w outBits).length ≤ stageBank w j + u := by
                by_cases hZ : wordsFor w outBits.length = 0
                · rw [hPLen, hZ, Nat.add_zero]; omega
                · have := (hOutREnd (Nat.pos_of_ne_zero hZ)).2; omega
              rw [hMemNOut _ (Or.inl (by unfold hubBuf1Addr; omega)) hOutA, hMemR1, hMemQ u hu, writeWords_out _ _ _ u (by dsimp only [outBits] at hIn ⊢; omega)])
          (by rw [hAL_r1, hALQ] at htN; omega)
          (fun c_L' htL' hqL' hTcL' hMemL' hFrL' => by
            have hRegPass : ∀ rg : Fin (linkRegs rChain r_A),
                rg ≠ fR (embStage j hr₀ outLen) →
                rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regCur, regPaused,
                  regSrcB, regTmp1, regTmp2, regTmp3, capReg 0, regKiPrimRem, regAOut, regRetIdx] : List _) →
                c_L'.data.regs rg = c_pre.data.regs rg := fun rg hEmb hL => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hL
              exact (hFrL' rg hL.2.2.2.2.2.2.2.2.1 hEmb).trans (by
                rw [hDataD, hFrN rg (by simp [hL]), hFrR1 rg hL.2.2.2.2.2.2.2.2.2.2.2.2.1, hFrQ rg (by simp [hL])])
            have hCapL' : ∀ cls : Fin 4, c_L'.data.regs (capReg cls) = Function.update caps 0 (caps 0 - 1) cls := fun cls => by
              rw [hFrL' (capReg cls) (reg_ne_of_val (by ki2_reg_val)) (reg_ne_of_val (by ki2_reg_val)), hDataD]
              fin_cases cls
              · simpa [Function.update_self, hCap_r1 0] using hCap0N
              · exact (hFrN (capReg 1) (reg_not_mem_of_val (by ki2_reg_val))).trans (hCap_r1 1)
              · exact (hFrN (capReg 2) (reg_not_mem_of_val (by ki2_reg_val))).trans (hCap_r1 2)
              · exact (hFrN (capReg 3) (reg_not_mem_of_val (by ki2_reg_val))).trans (hCap_r1 3)
            have hGL' : GlobalStateInv w c_L' :=
              ⟨(hFrL' regZero (reg_ne_of_val (by ki2_reg_val)) (reg_ne_of_val (by ki2_reg_val))).trans (by rw [hDataD]; exact hGN.hZero),
               (hFrL' regOne (reg_ne_of_val (by ki2_reg_val)) (reg_ne_of_val (by ki2_reg_val))).trans (by rw [hDataD]; exact hGN.hOne),
               (hFrL' regW (reg_ne_of_val (by ki2_reg_val)) (reg_ne_of_val (by ki2_reg_val))).trans (by rw [hDataD]; exact hGN.hW),
               fun a => by rw [hMemL', hDataD]; exact hGN.hMemFits a,
               fun a ha => by rw [hTcL', hTcD] at ha; exact hGN.hTouched a ha,
               fun cls => by rw [hFrL' (capReg cls) (reg_ne_of_val (by ki2_reg_val)) (reg_ne_of_val (by ki2_reg_val)), hDataD]; exact hGN.hCapsFit cls⟩
            refine ⟨hGL',
              (hRegPass regBank (reg_ne_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))).trans hBkPre,
              (hRegPass regKi3 (reg_ne_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))).trans hK3Pre,
              (hRegPass regKiWSub1 (reg_ne_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))).trans hW1Pre,
              (hRegPass regKiMask (reg_ne_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))).trans hMPre,
              (hRegPass regKiSavePh (reg_ne_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))).trans hPhPre,
              by rw [hFrL' regKiPrimRem (reg_ne_of_val (by ki2_reg_val)) (reg_ne_of_val (by ki2_reg_val)), hDataD,
                   hFrN regKiPrimRem (reg_not_mem_of_val (by ki2_reg_val)), hPR_r1, hPRQ]; dsimp only [ki2SrcCls]; rw [Function.update_self],
              by dsimp only [ki2SrcCls]; rw [Function.update_self]; omega, by omega, hCapL',
              fun rg hrg => by
                have hNotL := hrg.2.2.2.2.2; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotL
                exact (hRegPass rg (hrg.2.2.2.2.1 outLen) (by simp [hNotL, hrg.2.2.2.1 0, hrg.2.2.1])).trans (hPrPre rg hrg),
              fun a hOutB hOutH => by
                have hOutA : a < c_r1.data.regs regAOut ∨ c_r1.data.regs regAOut + (packBits w outBits).length ≤ a := by
                  by_cases hZ : wordsFor w outBits.length = 0; rw [hPLen, hZ, Nat.add_zero]; omega
                  obtain ⟨_, _⟩ := hOutREnd (Nat.pos_of_ne_zero hZ); rw [hPLen]; omega
                rw [hMemL', hDataD, hMemNOut a hOutH hOutA, hMemR1, hMemQ_pre]; exact hMmPre a hOutB hOutH,
              by rw [hAL_r1, hALQ] at htN; rw [hPLen]; omega⟩) (hQB0.2 ans))
    -- `hExit`
    (fun qRem rCaps caps out₀ c₀_end c_pre c_ex hFitsEnd hTEnd hQEnd hPostEnd hPreEx
        hpcEx hZEx hALEx hAPGe hAPEnd hUnpEx hRegsEx hMemEx htEx hqEx hTcEx hMemEqEx hFrEx => by
      obtain ⟨tPre, ⟨hGPre, hBkPre, hK3Pre, hW1Pre, hMPre, hPhPre, hPPre, hLe0, hTLePre, hCpPre, hPrPre, hMmPre, hTmPre⟩, hTPreLe⟩ := hPreEx
      have hGEx : GlobalStateInv w c_ex :=
        mkGInv_frame_caps hGPre hFrEx (reg_not_mem_of_val (by ki2_reg_val)) (reg_not_mem_of_val (by ki2_reg_val))
          (reg_not_mem_of_val (by ki2_reg_val)) (fun cls => reg_not_mem_of_val (by ki2_reg_val))
          (fun a => by rw [hMemEqEx]; exact hGPre.hMemFits a) (fun a ha => by rw [hTcEx] at ha; exact hGPre.hTouched a ha)
      exact hExit out₀ c₀_end rCaps caps c_ex hPostEnd hTEnd (by omega)
        (hPostMem out₀ ⟨c₀_end.data, c₀_end.touched⟩ hPostEnd) hFitsEnd (by have := hLenBound out₀.length (by omega); unfold Fits at this ⊢; omega) hGEx hpcEx
        ((hFrEx regBank (reg_not_mem_of_val (by ki2_reg_val))).trans hBkPre)
        ((hFrEx regKi3 (reg_not_mem_of_val (by ki2_reg_val))).trans hK3Pre)
        ((hFrEx regKiWSub1 (reg_not_mem_of_val (by ki2_reg_val))).trans hW1Pre)
        ((hFrEx regKiMask (reg_not_mem_of_val (by ki2_reg_val))).trans hMPre)
        ((hFrEx regKiPrimRem (reg_not_mem_of_val (by ki2_reg_val))).trans hPPre)
        hLe0 (fun cls => (hFrEx (capReg cls) (reg_not_mem_of_val (by ki2_reg_val))).trans (hCpPre cls))
        hALEx hAPGe (by rw [← hALEx]; exact hAPEnd) (by rw [← hALEx]; exact hUnpEx) hRegsEx hMemEx
        (fun rg hBk hPh hPR hCp hEmb hList =>
          (hFrEx rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hList ⊢; exact ⟨hList.1, hList.2.1⟩)).trans
            (hPrPre rg ⟨hBk, hPh, hPR, hCp, hEmb, hList⟩))
        (fun a hOutB hOutH => (congrFun hMemEqEx a).trans (hMmPre a hOutB hOutH)) (by omega))
    (fuel := T₀) (c₀ := c₀Init) (c_L := c_start) (rCaps := rCaps₀) (caps := caps₀)
    hFitsInit hH0 (by dsimp [c₀Init]; rw [hpcStart, callOff2_zero, Nat.add_zero]) hGStart.hZero hRegsStart hMemStart
    ⟨hGStart, hBankStart, hKi3Start, hKiW1Start, hKiMStart, hPhStart, hPRStart,
      le_refl _, le_refl _, hCapsStart, fun _ _ => rfl, fun _ _ _ => rfl, hTimeStart⟩
  convert hExecEq using 2; funext o r; cases o <;> rfl

end PhaseEngine

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Exec
