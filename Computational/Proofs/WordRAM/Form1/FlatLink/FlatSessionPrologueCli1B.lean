/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A -- proof-setup: allow-public-import FlatCliSpec, RemDecN, FlatHybMPrimEnv, BankGeom, HubCtx, CoupPureQB appear in public signatures
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep

/-!
# Unified Flat Bank-`0..3` CLI Stage-1 & Stage-2 `R₁` and `AdvLoop` Engines (`FlatSessionPrologueCli1B`)

Shared execution infrastructure for both Stage 1 (`FlatSessionPrologueCli1C`) and Stage 2
(`FlatSessionPrologueCli2C`) of the flat Bank-`0..3` CLI 2-stage prologue (`A → R₁ → R₂ → Session`):
1. Pre-proved register-disjointness & frame-lifting lemmas (eliminating per-call tactic overhead).
2. `FlatCliR1CoreEnv` & `flatCliR1Exec_gen`: unified `R₁` phase execution engine via
   `relocCallUnit2A_exec_cps`, handling Bank-1 step/halt, shared `MPrimGA` (`flatR1MPrim_step`),
   `G₁` fuel-zero (`flatR1GameQCode_exec_fuelZero`), `G₁` dispatch (`flatR1GameQCode_exec_pos`),
   and `G₁` return (`flatR1GameRet_bankStep` + resume) across both Stage 1 (`fcFuel1P`) and
   Stage 2 (`fcFuel2P`).
3. `flatCliAdvLoop_exec_gen`: unified Bank-`0` adversary loop engine wrapping
   `flatAdvLoop_exec_gen`, `flatAdvHaltCode_exec_{halt,fuelZero}`, `flatAdvQBridgeCode_exec_zero`,
   `flatAdvQBridge_exec_pos_clean`, and `flatAdvQRet_disp_exec` across both Stage 1 and Stage 2.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMData
  RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt TwoStageRAMTransducer
  ansBudgetSum decodeOrDefault packBits ramCanonQueriesWhere ramLoad ramRunHaltsAt
  ramStepWithin restrictAnsAt specAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_sys fA fR fR_ne_fA linkRegs packBits_length
  queryDispatchLen ramDataFits_ramLoad regALen regAOut regAPtr regBank regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_length wordsFor_mono
  wordsFor_succ)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispBasePC advDispFuel
  advQuerySitesAux compileAdvUnit)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_length
  regHubCaller shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg isHubSavedReg_fA
  isHubSavedReg_otherCap)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv IsSavedAbove
  bankSz hrChain hubBuf1Addr hubBuf2Addr isSavedAbove_ne_sys_work rChain)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB)
open Computational.Proofs.WordRAM.Link.BankedChainStages (shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  embFlatR1 embFlatR1_injective embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl
  embFlatR1_ne_sys embFlatR2 embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl embFlatR2_ne_sys fAAdv
  fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel1P
  fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet
  fcR2SavePh flatCtrl flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatHybCallCode
  flatHybCallCode_length flatRShift flatSlot flatSlot_end_le_four_bank flatSlot_ge_three_bank
  isHubSavedReg_flatCtrl isSavedAbove_ne_flatCtrl ramRunHaltsFlat ramRunHaltsFlat_counters_le
  relocCallUnit2A relocCallUnit2A_exec_cps relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_exec_fuelZero flatAdvHaltCode_exec_halt flatAdvQBridgeCode
  flatAdvQBridgeCode_exec_zero flatAdvQRetCode flatR1GameQCode flatR1GameQCode_exec_fuelZero
  flatR1GameQCode_exec_pos flatR1GameRetCode)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (RAMKindBudgetAt
  advQuerySitesAux_findIdx_eq fcSessCap ramRunHaltsFlat_with_dataFits)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (flatCliDispR1
  flatCliPrimStepCost1 flatCliR1G1StepCost flatR1QBufOK mprim_inl_len_eq mprim_sigma_inl_eq
  r1_sigma_inr_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (embFlatR1_val embFlatR2_val
  fAAdv_ne_capReg fAAdv_ne_sysReg fAAdv_val flatAdvLoop_exec_gen flatAdvQBridge_exec_pos_clean
  flatAdvQRet_disp_exec flatBank_mkGInv flatCtrl_val flatOutR_lt_of_ico_cons
  flatR1GameQ_mem_props flatR1GameRet_bankStep flatR1MPrim_step fsp_isSavedAbove0_ne_fA_or_sys
  fsp_notMem5_abv fsp_notMem5_cap fsp_notMem5_fA globalStateInv_of_data_eq
  progAt_advDisp_of_compileAdvUnit regHubCaller_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK)

local macro "fspc_val" : tactic =>
  `(tactic| (
    have _ : rChain = 2176 := rfl
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regSrcB, regTmp1, regTmp2, regTmp3, regStage, regPaused, regCur,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit1, fcBit2, fcBank1, fcBank2,
      fcFuel1A, fcFuel1P, fcFuel2P, fcSessCap, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR1SavePh, fcR2SavePh,
      embFlatR1_val, embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, flatRShift, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

/-! ## §1. Pre-Proved Register Disjointness & Frame Lifters -/

section RegDisj

variable {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}

theorem flatSys_ne_tmp1 (k : ℕ) (hk : k < 22) (hNe : k ≠ 16) :
    sysReg (r_R := rChain) (r_A := flatRShift + r_A) k hk ≠ regTmp1 := sysReg_ne hNe

theorem flatCap_ne_sys (cls : Fin 4) (k : ℕ) (hk : k < 22)
    (hNe : k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 := by decide) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ≠ sysReg k hk :=
  capReg_ne_sys cls hNe.1 hNe.2.1 hNe.2.2.1 hNe.2.2.2

theorem flatCap_ne_r1 (cls : Fin 4) (i : Fin r₁) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ≠ embFlatR1 hr₁ i := capReg_ne_fA cls _

theorem flatCap_ne_ctrl (cls : Fin 4) (ci : ℕ) (hci : ci < 32) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ≠ flatCtrl ci hci := capReg_ne_fA cls _

theorem flatCap_ne_hubCaller (cls : Fin 4) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ≠ regHubCaller hrChain :=
  reg_ne_of_val (by fspc_val)

theorem flatCtrl_ne_hubCaller (ci : ℕ) (hci : ci < 32) :
    flatCtrl (r_A := r_A) ci hci ≠ regHubCaller hrChain := reg_ne_of_val (by fspc_val)

theorem embFlatR1_ne_hubCaller (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    embFlatR1 (r_A := r_A) hr₁ i ≠ regHubCaller hrChain := reg_ne_of_val (by fspc_val)

theorem embFlatR2_ne_hubCaller (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ regHubCaller hrChain := reg_ne_of_val (by fspc_val)

theorem fAAdv_ne_hubCaller (j : Fin r_A) : fAAdv j ≠ regHubCaller hrChain :=
  reg_ne_of_val (by fspc_val)

theorem flatFR_ne_r1 (i : Fin rChain) (j : Fin r₁) :
    fR (r_A := flatRShift + r_A) i ≠ embFlatR1 hr₁ j := fR_ne_fA i _

theorem flatFR_ne_sys (i : Fin rChain) (k : ℕ) (hk : k < 22) :
    fR (r_A := flatRShift + r_A) i ≠ sysReg k hk := (sysReg_ne_fR k hk i).symm

theorem flatFR_ne_ctrl (i : Fin rChain) (ci : ℕ) (hci : ci < 32) :
    fR (r_A := flatRShift + r_A) i ≠ flatCtrl ci hci := fR_ne_fA i _

theorem flatFR_ne_fAAdv (i : Fin rChain) (j : Fin r_A) :
    fR (r_A := flatRShift + r_A) i ≠ fAAdv j := fR_ne_fA i _

theorem flatSys_notMem_qRegs (k : ℕ) (hk : k < 22)
    (h : k ∉ ([10, 11, 12, 13, 16] : List ℕ) := by decide) :
    sysReg (r_R := rChain) (r_A := flatRShift + r_A) k hk ∉
      ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  reg_not_mem_of_val (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; fspc_val)

private theorem isSavedAbove0_notMem_aux {rg : Fin (linkRegs rChain (flatRShift + r_A))}
    (hAbv : IsSavedAbove 0 0 rg) :
    ∀ x ∈ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB, regCur,
      regTmp1, regTmp2, regTmp3, regRetIdx, regBank, regPaused] : List _), rg ≠ x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact isSavedAbove_ne_sys_work hAbv (by decide) (by decide) (by decide)

theorem flatCap_notMem_gameRet (cls : Fin 4) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
      ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) := reg_not_mem_of_val (by fspc_val)

theorem flatFA_notMem_gameRet (k : Fin (flatRShift + r_A)) :
    fA (r_R := rChain) k ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) := reg_not_mem_of_val (by fspc_val)

theorem isSavedAbove0_notMem_gameRet {rg : Fin (linkRegs rChain (flatRShift + r_A))}
    (hAbv : IsSavedAbove 0 0 rg) :
    rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) := fun h =>
  isSavedAbove0_notMem_aux hAbv rg (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto) rfl

theorem flatCap_notMem_r1GameQ (fuelIdx : ℕ) (hFuelIdx : fuelIdx < 32) (cls : Fin 4) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
      ([flatCtrl fuelIdx hFuelIdx, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
        regOutPtr, regOutLen, regStage, regALen, regBank,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  reg_not_mem_of_val (by fspc_val)

theorem flatFA_notMem_r1GameQ (fuelIdx : ℕ) (hFuelIdx : fuelIdx < 32)
    (k : Fin (flatRShift + r_A))
    (hk : k.val ≠ 512 + fuelIdx ∧ k.val ≠ 525 ∧ k.val ≠ 526 ∧ k.val ≠ 527 ∧ k.val ≠ 532) :
    fA (r_R := rChain) k ∉
      ([flatCtrl fuelIdx hFuelIdx, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
        regOutPtr, regOutLen, regStage, regALen, regBank,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) :=
  reg_not_mem_of_val (by fspc_val)

theorem isSavedAbove0_notMem_r1GameQ (fuelIdx : ℕ) (hFuelIdx : fuelIdx < 32)
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (hAbv : IsSavedAbove 0 0 rg) :
    rg ∉ ([flatCtrl fuelIdx hFuelIdx, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
        regOutPtr, regOutLen, regStage, regALen, regBank,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) := fun h => by
  have hFA := (fsp_isSavedAbove0_ne_fA_or_sys hAbv).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | h'
  · exact hFA _ rfl
  · exact hFA _ rfl
  · exact hFA _ rfl
  · exact hFA _ rfl
  · exact hFA _ rfl
  · exact isSavedAbove0_notMem_aux hAbv rg
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; tauto) rfl

theorem isSavedAbove0_notMem_advRet {rg : Fin (linkRegs rChain (flatRShift + r_A))}
    (hAbv : IsSavedAbove 0 0 rg) (outLen : Fin r_A) :
    rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx, fAAdv outLen] : List _) := fun h => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | rfl
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact isSavedAbove0_notMem_aux hAbv _ (by simp) h1
  · exact (fsp_isSavedAbove0_ne_fA_or_sys hAbv).1 _ rfl

theorem flatCap_notMem_advRet (cls : Fin 4) (outLen : Fin r_A) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
      ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3, regRetIdx, fAAdv outLen] : List _) :=
  reg_not_mem_of_val (by fspc_val)

theorem flatFA_notMem_advRet (k : Fin (flatRShift + r_A)) (hk : k.val < flatRShift)
    (outLen : Fin r_A) :
    fA (r_R := rChain) k ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx, fAAdv outLen] : List _) := by
  dsimp only [flatRShift] at hk; exact reg_not_mem_of_val (by fspc_val)

theorem flatFR_notMem_advRet (i : Fin rChain) (outLen : Fin r_A) :
    fR (r_A := flatRShift + r_A) i ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
      regCur, regTmp1, regTmp2, regTmp3, regRetIdx, fAAdv outLen] : List _) :=
  reg_not_mem_of_val (by fspc_val)

theorem flatCap_notMem_advHalt (bIdx phIdx : ℕ) (hb : bIdx < 32) (hp : phIdx < 32) (cls : Fin 4) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
      ([flatCtrl bIdx hb, regBank, regTmp1, flatCtrl phIdx hp] : List _) :=
  reg_not_mem_of_val (by fspc_val)

theorem flatFA_notMem_advHalt (bIdx phIdx : ℕ) (hb : bIdx < 32) (hp : phIdx < 32)
    (k : Fin (flatRShift + r_A)) (h1 : k.val ≠ 512 + bIdx) (h2 : k.val ≠ 512 + phIdx) :
    fA (r_R := rChain) k ∉ ([flatCtrl bIdx hb, regBank, regTmp1, flatCtrl phIdx hp] : List _) :=
  reg_not_mem_of_val (by fspc_val)

theorem flatFR_notMem_advHalt (bIdx phIdx : ℕ) (hb : bIdx < 32) (hp : phIdx < 32) (i : Fin rChain) :
    fR (r_A := flatRShift + r_A) i ∉
      ([flatCtrl bIdx hb, regBank, regTmp1, flatCtrl phIdx hp] : List _) :=
  reg_not_mem_of_val (by fspc_val)

theorem isSavedAbove0_notMem_advHalt (bIdx phIdx : ℕ) (hb : bIdx < 32) (hp : phIdx < 32)
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (hAbv : IsSavedAbove 0 0 rg) :
    rg ∉ ([flatCtrl bIdx hb, regBank, regTmp1, flatCtrl phIdx hp] : List _) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨isSavedAbove_ne_flatCtrl hAbv bIdx hb, isSavedAbove0_notMem_aux hAbv _ (by simp),
    isSavedAbove0_notMem_aux hAbv _ (by simp), isSavedAbove_ne_flatCtrl hAbv phIdx hp⟩

theorem flatCap_notMem_adv4 (cls : Fin 4) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
      ([regAPtr, regALen, regAOut, regRetIdx] : List _) := reg_not_mem_of_val (by fspc_val)

theorem flatFA_notMem_adv4 (k : Fin (flatRShift + r_A)) :
    fA (r_R := rChain) k ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) :=
  reg_not_mem_of_val (by fspc_val)

theorem flatFR_notMem_adv4 (i : Fin rChain) :
    fR (r_A := flatRShift + r_A) i ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) :=
  reg_not_mem_of_val (by fspc_val)

end RegDisj

/-! ## §2. Unified `R₁` Phase Execution Engine (`flatCliR1Exec_gen`) -/

section CliR1Gen

/-- Register preservation predicate outside `{R₁, R₂, work, R₁/R₂ query-save}` for Stage-1 `R₁`
phase execution. -/
abbrev FlatCliR1RegFrame {r_A r₁ r₂ : ℕ} (hr₁ : r₁ ≤ 256) (hr₂ : r₂ ≤ 256)
    (rg : Fin (linkRegs rChain (flatRShift + r_A))) : Prop :=
  IsHubSavedReg hrChain 0 rg ∧
  rg ≠ regAPtr ∧ rg ≠ regRetIdx ∧ rg ≠ regHubCaller hrChain ∧
  (∀ i : Fin r₁, rg ≠ embFlatR1 hr₁ i) ∧
  (∀ i : Fin r₂, rg ≠ embFlatR2 hr₂ i) ∧
  rg ≠ fcHybSaveOut ∧ rg ≠ fcHybOwner ∧ rg ≠ fcFuel1P ∧
  rg ≠ fcR1SaveOut ∧ rg ≠ fcR1SaveRet ∧ rg ≠ fcR1SaveQLen ∧ rg ≠ fcR2SavePh ∧ rg ≠ regBank

/-- Memory preservation predicate outside Bank `1`, Bank `2`, Bank `3` slots `2..4`, and the Hub
buffers (`hubBuf1Addr..hubBuf2Addr+bankSz`) for Stage-1 `R₁` phase execution. -/
abbrev FlatCliR1MemFrame (w slotWords a : ℕ) : Prop :=
  a < bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 2) ∨
  (4 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨ hubBuf2Addr w + bankSz w ≤ a

/-- Shared `R₁` code/layout/hub environment unifying Stage-1 (`fuelIdx = 8`, `fcFuel1P`) and
Stage-2 (`fuelIdx = 9`, `fcFuel2P`) `R₁` phase execution. -/
structure FlatCliR1CoreEnv {ιG1 ιOut : Type}
    (G₁ : OracleSpec ιG1) (spec_out : OracleSpec ιOut)
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (Pt : Type) [BitCodec Pt]
    (ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1 qP1Cap fuelIdx : ℕ)
    (hFuelIdx : fuelIdx < 32)
    (ansG1 : G₁.Domain → ℕ)
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool)
    (p : RAMProgram (linkRegs rChain (flatRShift + r_A)))
    (abortPC dPC faultPC : ℕ) (preRets postRets : List ℕ)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC
      r1DispIdxPC r1FuelZeroPC : ℕ)
    (r2DispPCs r1DispPCs : List ℕ) where
  G_geom : BankGeom w slotWords
  hMode : ModeSpec mode spec_out w clsP
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hLawG1 : LawfulBitCodec G₁.Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNEG1 : ShortAnsNonemptyAt G₁ ansG1
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    0 < qP1Cap →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  hAnsG1Le : ∀ g1q : G₁.Domain, (BitCodec.encode g1q).length ≤ n_1 → ansG1 g1q ≤ nAns_1
  hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords
  hBankG1 : 1 + wordsFor w n_1 ≤ bankSz w
  hFitG1 : Fits w (n_1 + nAns_1 + 2)
  hFuelNe : fuelIdx ∉ ([0, 1, 5, 6, 13, 14, 15, 16, 20] : List ℕ)
  hPreLen : preRets.length = callerBase
  hCallerFit : Fits w callerBase
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    (preRets ++ [primCallPC + 1 + 34] ++ postRets) faultPC p
  hPrimEq : primCallPC = r2PrimCallPC + 1
  hHybEq : hybRetPC = primCallPC + 69
  hR2DispEq : r2DispIdxPC = hybRetPC + 1
  hR1DispEq : r1DispIdxPC = r2DispIdxPC + 7
  hR2DispLen : r2DispPCs.length = 3
  hR1DispLen : r1DispPCs.length = 3
  hProgRouter : ProgAt p r1QRouterPC
    (flatR1GameQCode w slotWords 1 r1QRouterPC r1PrimCallPC r1FuelZeroPC (flatCtrl fuelIdx hFuelIdx))
  hProgGameRet : ProgAt p r1GameRetPC
    (flatR1GameRetCode w slotWords r1GameRetPC
      (r1DispPCs[0]'(by omega)) (r1DispPCs[1]'(by omega)) (r1DispPCs[2]'(by omega)) faultPC)
  hProgR1Prim : ProgAt p r1PrimCallPC [.const fcHybOwner 0, .jump primCallPC]
  hProgPrim : ProgAt p r2PrimCallPC
    ([.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] ++
     flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC ++
     [.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
     idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC ++
     idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC)

/-- Base invariant on system/cap/Bank-1/2/control registers maintained automatically by
`flatCliR1Exec_gen`, leaving only stage-specific state in `ExtraInv`. -/
abbrev FlatCliR1BaseInv {r_A r₂ : ℕ} (hr₂ : r₂ ≤ 256) (w fuelIdx : ℕ) (hFuelIdx : fuelIdx < 32)
    (phVal qF c0 c1 : ℕ) (snap2 : RAMSnapshot r₂)
    (c_L : RAMCfg (linkRegs rChain (flatRShift + r_A))) : Prop :=
  c_L.data.regs regZero = 0 ∧ c_L.data.regs regOne = 1 ∧ c_L.data.regs regW = w ∧
  (∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) → c_L.data.mem a < 2 ^ w) ∧
  (∀ a ∈ c_L.touched, a < 15 * bankSz w) ∧
  (∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))) ∧
  c_L.data.regs (capReg 0) = c0 ∧ c_L.data.regs (capReg 1) = c1 ∧
  c_L.data.regs fcBank1 = bankSz w ∧ c_L.data.regs fcBank2 = 2 * bankSz w ∧
  c_L.data.regs fcR1SavePh = phVal ∧ c_L.data.regs (flatCtrl fuelIdx hFuelIdx) = qF ∧
  (∀ i : Fin r₂, c_L.data.regs (embFlatR2 hr₂ i) = snap2.data.regs i) ∧
  (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap2.data.mem u)

private theorem flatCliR1BaseInv_trans {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {w fuelIdx phVal qF c0 c1 : ℕ} {hFuelIdx : fuelIdx < 32} {snap2 : RAMSnapshot r₂}
    {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hZ : c₁.data.regs regZero = 0) (hO : c₁.data.regs regOne = 1) (hW : c₁.data.regs regW = w)
    (hMF : ∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) → c₂.data.mem a < 2 ^ w)
    (hTc : ∀ a ∈ c₂.touched, a < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, Fits w (c₁.data.regs (capReg cls)))
    (hC0 : c₁.data.regs (capReg 0) = c0) (hC1 : c₁.data.regs (capReg 1) = c1)
    (hB1 : c₁.data.regs fcBank1 = bankSz w) (hB2 : c₁.data.regs fcBank2 = 2 * bankSz w)
    (hPh : c₁.data.regs fcR1SavePh = phVal) (hFl : c₁.data.regs (flatCtrl fuelIdx hFuelIdx) = qF)
    (hR2 : ∀ i : Fin r₂, c₁.data.regs (embFlatR2 hr₂ i) = snap2.data.regs i)
    (hM2 : ∀ u < bankSz w, c₂.data.mem (2 * bankSz w + u) = snap2.data.mem u)
    (hFr : ∀ rg, rg ≠ regTmp1 → (∀ i : Fin r₁, rg ≠ embFlatR1 hr₁ i) →
      c₂.data.regs rg = c₁.data.regs rg) :
    FlatCliR1BaseInv hr₂ w fuelIdx hFuelIdx phVal qF c0 c1 snap2 c₂ :=
  ⟨(hFr _ (flatSys_ne_tmp1 0 (by decide) (by decide)) (fun _ => (embFlatR1_ne_sys hr₁ _ _ _).symm)).trans hZ,
   (hFr _ (flatSys_ne_tmp1 1 (by decide) (by decide)) (fun _ => (embFlatR1_ne_sys hr₁ _ _ _).symm)).trans hO,
   (hFr _ (flatSys_ne_tmp1 2 (by decide) (by decide)) (fun _ => (embFlatR1_ne_sys hr₁ _ _ _).symm)).trans hW,
   hMF, hTc,
   fun cls => by rw [hFr _ (flatCap_ne_sys cls 16 (by decide)) (flatCap_ne_r1 cls)]; exact hCF cls,
   (hFr _ (flatCap_ne_sys 0 16 (by decide)) (flatCap_ne_r1 0)).trans hC0,
   (hFr _ (flatCap_ne_sys 1 16 (by decide)) (flatCap_ne_r1 1)).trans hC1,
   (hFr _ (flatCtrl_ne_sys 5 (by decide) 16 (by decide)) (fun _ => (embFlatR1_ne_flatCtrl hr₁ _ _ _).symm)).trans hB1,
   (hFr _ (flatCtrl_ne_sys 6 (by decide) 16 (by decide)) (fun _ => (embFlatR1_ne_flatCtrl hr₁ _ _ _).symm)).trans hB2,
   (hFr _ (flatCtrl_ne_sys 16 (by decide) 16 (by decide)) (fun _ => (embFlatR1_ne_flatCtrl hr₁ _ _ _).symm)).trans hPh,
   (hFr _ (flatCtrl_ne_sys fuelIdx hFuelIdx 16 (by decide)) (fun _ => (embFlatR1_ne_flatCtrl hr₁ _ _ _).symm)).trans hFl,
   fun i => (hFr _ (embFlatR2_ne_sys hr₂ i 16 (by decide)) (fun j => (embFlatR1_ne_embFlatR2 hr₁ hr₂ j i).symm)).trans (hR2 i),
   hM2⟩

private theorem flatCliR1BaseInv_of_after {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {w fuelIdx phVal qF c0 c1 : ℕ} {hFuelIdx : fuelIdx < 32} {snap2 : RAMSnapshot r₂}
    {c_d c_after : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hGd : GlobalStateInv w c_d) (hMem : c_after.data.mem = c_d.data.mem)
    (hTc : c_after.touched = c_d.touched)
    (hFr : ∀ rg, rg ≠ regTmp1 → (∀ i : Fin r₁, rg ≠ embFlatR1 hr₁ i) →
      c_after.data.regs rg = c_d.data.regs rg)
    (hC0 : c_d.data.regs (capReg 0) = c0) (hC1 : c_d.data.regs (capReg 1) = c1)
    (hB1 : c_d.data.regs fcBank1 = bankSz w) (hB2 : c_d.data.regs fcBank2 = 2 * bankSz w)
    (hPh : c_d.data.regs fcR1SavePh = phVal) (hFl : c_d.data.regs (flatCtrl fuelIdx hFuelIdx) = qF)
    (hR2 : ∀ i : Fin r₂, c_d.data.regs (embFlatR2 hr₂ i) = snap2.data.regs i)
    (hM2 : ∀ u < bankSz w, c_d.data.mem (2 * bankSz w + u) = snap2.data.mem u) :
    FlatCliR1BaseInv hr₂ w fuelIdx hFuelIdx phVal qF c0 c1 snap2 c_after :=
  flatCliR1BaseInv_trans hGd.hZero hGd.hOne hGd.hW (fun a _ => hMem ▸ hGd.hMemFits a)
    (fun a ha => hGd.hTouched a (hTc ▸ ha)) hGd.hCapsFit hC0 hC1 hB1 hB2 hPh hFl hR2
    (fun u hu => hMem ▸ hM2 u hu) hFr

private theorem flatCliR1BaseInv_step {r_A r₁ r₂ : ℕ} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256}
    {w fuelIdx phVal qF c0 c1 : ℕ} {hFuelIdx : fuelIdx < 32} {snap2 : RAMSnapshot r₂}
    {c_L c_L' : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hB : FlatCliR1BaseInv hr₂ w fuelIdx hFuelIdx phVal qF c0 c1 snap2 c_L)
    (htc : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz w) (bankSz w + bankSz w))
    (hFrR : ∀ rg, rg ≠ regTmp1 → (∀ i : Fin r₁, rg ≠ embFlatR1 hr₁ i) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hFrM : ∀ a, a < bankSz w ∨ bankSz w + bankSz w ≤ a → c_L'.data.mem a = c_L.data.mem a) :
    FlatCliR1BaseInv hr₂ w fuelIdx hFuelIdx phVal qF c0 c1 snap2 c_L' := by
  obtain ⟨hZ, hO, hW, hMF, hTc, hCF, hC0, hC1, hB1, hB2, hPh, hFl, hR2, hM2⟩ := hB
  exact flatCliR1BaseInv_trans hZ hO hW (fun a ha => by rw [hFrM a (by omega)]; exact hMF a ha)
    (fun a ha => (Finset.mem_union.1 (htc ha)).elim (hTc a) (fun h => by have := (Finset.mem_Ico.1 h).2; omega))
    hCF hC0 hC1 hB1 hB2 hPh hFl hR2 (fun u hu => (hFrM (2 * bankSz w + u) (Or.inr (by omega))).trans (hM2 u hu)) hFrR

private theorem flatCliR1CoreEnv_primProgs {ιG1 ιOut : Type}
    {G₁ : OracleSpec ιG1} {spec_out : OracleSpec ιOut}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1 qP1Cap fuelIdx : ℕ}
    {hFuelIdx : fuelIdx < 32} {ansG1 : G₁.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {abortPC dPC faultPC : ℕ} {preRets postRets : List ℕ}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
    {r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC
      r1DispIdxPC r1FuelZeroPC : ℕ} {r2DispPCs r1DispPCs : List ℕ}
    (E : FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
      qP1Cap fuelIdx hFuelIdx ansG1 ansOut mode clsP p abortPC dPC faultPC preRets postRets HE
      R₁ hr₁ R₂ hr₂ r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC
      r2DispIdxPC r1DispIdxPC r1FuelZeroPC r2DispPCs r1DispPCs) :
    p[primCallPC]? = some (.const (regHubCaller hrChain) callerBase) ∧
    ProgAt p (primCallPC + 1)
      (flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC) ∧
    p[hybRetPC]? = some (.branch (.eq fcHybOwner regZero) r1DispIdxPC) ∧
    ProgAt p r1DispIdxPC (idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC) := by
  obtain ⟨hPPrimR2, hPR1Idx0⟩ := ProgAt.split_append E.hProgPrim
  obtain ⟨hP02, _⟩ := ProgAt.split_append hPPrimR2
  obtain ⟨hP01, hPBr0⟩ := ProgAt.split_append hP02
  obtain ⟨hPSet, hPHyb0⟩ := ProgAt.split_append hP01
  refine ⟨by rw [E.hPrimEq]; exact hPSet 1 (by simp),
    by simpa [E.hPrimEq, Nat.add_assoc] using hPHyb0,
    by simpa [E.hPrimEq, E.hHybEq, flatHybCallCode_length, Nat.add_assoc] using hPBr0 0 (by simp), ?_⟩
  have hL : (([.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] :
        RAMProgram (linkRegs rChain (flatRShift + r_A))) ++
      flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC ++
      [RAMInstr.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
      idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC).length = 78 := by
    simp [flatHybCallCode_length, idxTableCode_length, E.hR2DispLen]
  simpa [hL, E.hPrimEq, E.hHybEq, E.hR2DispEq, E.hR1DispEq, E.hR2DispLen, Nat.add_assoc] using hPR1Idx0

/-- Shorthand for the flat Bank-`0..3` linked RAM configuration type. -/
abbrev FlatCliCfg (r_A : ℕ) := RAMCfg (linkRegs rChain (flatRShift + r_A))

set_option maxHeartbeats 400000 in
/-- Unified CLI `R₁` phase execution engine (`R₁.{initP,handleP,finishP}` in Bank `1`) shared
between Stage 1 (`fuelIdx = 8`, `fcFuel1P`) and Stage 2 (`fuelIdx = 9`, `fcFuel2P`).
Handles `relocCallUnit2A_exec_cps`, Bank-1 step/halt, shared `MPrimGA` (`flatR1MPrim_step`),
`G₁` fuel-zero (`flatR1GameQCode_exec_fuelZero`), `G₁` dispatch (`flatR1GameQCode_exec_pos`),
and `G₁` return (`flatR1GameRet_bankStep` + CPS resume). -/
theorem flatCliR1Exec_gen {ιG1 ιOut : Type}
    {G₁ : OracleSpec ιG1} {spec_out : OracleSpec ιOut}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {Pt : Type} [BitCodec Pt] {σ_r1 β : Type}
    {ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1 qP1Cap fuelIdx
      T₁ qG_max tR1_0 qP1_0 qG1_0 wP1_0 : ℕ}
    {hFuelIdx : fuelIdx < 32} {ansG1 : G₁.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {abortPC dPC faultPC : ℕ} {preRets postRets : List ℕ}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
    {r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC
      r1DispIdxPC r1FuelZeroPC : ℕ} {r2DispPCs r1DispPCs : List ℕ}
    (E : FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime callerBase n_1 nAns_1
      qP1Cap fuelIdx hFuelIdx ansG1 ansOut mode clsP p abortPC dPC faultPC preRets postRets HE
      R₁ hr₁ R₂ hr₂ r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC
      r2DispIdxPC r1DispIdxPC r1FuelZeroPC r2DispPCs r1DispPCs)
    {kindOf1 : G₁.Domain → Fin K₁} (g1KindOK : Fin K₁ → Prop)
    (phIdx : Fin 3) (unitR1PC exitR1PC : ℕ) (p₁ : RAMProgram R₁.r)
    (hR1DispAt : r1DispPCs[phIdx.val]'(by have := E.hR1DispLen; omega) = relocCallDispPC2 unitR1PC p₁)
    (hR1SitesFit : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hR1DispLe : advDispFuel (advQuerySitesAux 0 p₁).length ≤ flatCliDispR1 R₁)
    (hProgR1 : ProgAt p unitR1PC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
        unitR1PC r1QRouterPC exitR1PC faultPC p₁))
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ qP1Cap)
    (qFuelOf : σ_r1 → ℕ) (snap2Of : σ_r1 → RAMSnapshot R₂.r)
    (ExtraInv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → FlatCliCfg r_A → Prop)
    (Rel_final : Option (List Bool × FlatCliCfg r_A) → β → Prop)
    (RHS : ℕ → σ_r1 → RAMCfg R₁.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    -- Step hooks
    (hTimeOk : ∀ {tU qP qG wP c0 c1 : ℕ} {st : σ_r1} {c_L : FlatCliCfg r_A},
      ExtraInv tU qP qG wP c0 c1 st c_L →
      (∃ (f' : ℕ) (c₀' : RAMCfg R₁.r), c₀'.time = tU ∧
        ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
          (fun o sn t qP qG wP => post₁ o sn t qP qG wP ∧ RAMDataFits w sn.data)
          f' qP qG wP c₀') →
      c_L.time + 12 ≤ maxTime)
    (hExtraStep : ∀ {tU qP qG wP c0 c1 : ℕ} {st : σ_r1} {c_L c_L' : FlatCliCfg r_A},
      ExtraInv tU qP qG wP c0 c1 st c_L →
      (∃ (f' : ℕ) (c₀' : RAMCfg R₁.r), c₀'.time = tU + 1 ∧
        ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
          (fun o sn t qP qG wP => post₁ o sn t qP qG wP ∧ RAMDataFits w sn.data)
          f' qP qG wP c₀') →
      c_L'.time ≤ c_L.time + 2 → c_L'.queries = c_L.queries →
      c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (bankSz w) (bankSz w + bankSz w) →
      (∀ rg, rg ≠ regTmp1 → (∀ i : Fin R₁.r, rg ≠ embFlatR1 hr₁ i) →
        c_L'.data.regs rg = c_L.data.regs rg) →
      (∀ a, a < bankSz w ∨ bankSz w + bankSz w ≤ a → c_L'.data.mem a = c_L.data.mem a) →
      ExtraInv (tU + 1) qP qG wP c0 c1 st c_L')
    -- RHS step laws
    (hRHS_det : ∀ (f : ℕ) (st : σ_r1) (c₀ c₀' : RAMCfg R₁.r),
      (∀ ptr len outR outLen, p₁[c₀.pc]? ≠ some (.query ptr len outR outLen)) →
      ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T₁ p₁ c₀ = pure (RAMStep.next c₀') →
      RHS (f + 1) st c₀ = RHS f st c₀')
    (hRHS_rand : ∀ (f : ℕ) (st : σ_r1) (c₀ : RAMCfg R₁.r) (_d s : Fin R₁.r)
        (c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg R₁.r),
      (∀ ptr len outR outLen, p₁[c₀.pc]? ≠ some (.query ptr len outR outLen)) →
      ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T₁ p₁ c₀ =
        ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G₁)) (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) (Fin (c₀.data.regs s + 1))) >>=
          fun v => pure (RAMStep.next (c₀_next v))) →
      RHS (f + 1) st c₀ =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
            (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (c₀.data.regs s + 1))) >>=
          fun v => RHS f st (c₀_next v)))
    -- Halt handler
    (hOnHalt : ∀ {f tU qP qG wP cap0' cap1' : ℕ} {st : σ_r1} {ptr len : Fin R₁.r}
        {outBits : List Bool} {c₀ c₀' : RAMCfg R₁.r} {c_pre c_ex : FlatCliCfg r_A},
      p₁[c₀.pc]? = some (.halt ptr len) →
      ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T₁ p₁ c₀ =
        pure (RAMStep.halt outBits c₀') →
      post₁ outBits ⟨c₀'.data, c₀'.touched⟩ (tU + 1 + wordsFor w outBits.length) qP qG wP →
      RAMDataFits w c₀'.data →
      FlatCliR1BaseInv hr₂ w fuelIdx hFuelIdx phIdx.val (qFuelOf st) cap0' cap1' (snap2Of st) c_pre →
      ExtraInv tU qP qG wP cap0' cap1' st c_pre →
      GlobalStateInv w c_ex → c_ex.pc = exitR1PC →
      c_ex.data.regs regALen = outBits.length →
      bankSz w ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 2 * bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R₁.r, c_ex.data.regs (embFlatR1 hr₁ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (bankSz w + u) = c₀'.data.mem u) →
      c_ex.time ≤ c_pre.time + 6 → c_ex.queries = c_pre.queries →
      c_ex.data.mem = c_pre.data.mem →
      (∀ rg, rg ≠ regAPtr → rg ≠ regALen → c_ex.data.regs rg = c_pre.data.regs rg) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
        (RHS (f + 1) st c₀))
    -- MPrimGA hooks
    (hRHS_mprim : ∀ {f : ℕ} {st : σ_r1} {c₀ : RAMCfg R₁.r} {ptr len outR outLen : Fin R₁.r}
        {pq : (MPrimGA ℓ Pt).Domain} {rem : List Bool},
      p₁[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₁ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inl pq, rem) →
      (∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
        let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
        let c₀' := relocQNextCfg w c₀ ptr len outR outLen bits
        Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧ c₀'.time ≤ T₁) →
      RHS (f + 1) st c₀ =
        (HE.simMPrim pq >>= fun ans =>
          RHS f st (relocQNextCfg w c₀ ptr len outR outLen
            (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')))))
    (hMPrimBounds : ∀ {tU qP qG wP cap0' cap1' qLen : ℕ} {st : σ_r1} {c_pre c_q : FlatCliCfg r_A},
      ExtraInv tU qP qG wP cap0' cap1' st c_pre →
      c_q.time ≤ c_pre.time + 11 →
      tU + 1 + wordsFor w qLen ≤ tR1_0 → qP + 1 ≤ qP1_0 → qG ≤ qG1_0 →
      wP + wordsFor w qLen ≤ wP1_0 →
      c_q.time + 76 + 2 * (callerBase + 1) + 12 * wordsFor w qLen ≤ maxTime ∧
      ∀ aWords, tU + 1 + wordsFor w qLen + aWords ≤ tR1_0 →
        wP + wordsFor w qLen + aWords ≤ wP1_0 →
        c_q.time + 76 + 2 * (callerBase + 1) + 2 * (phIdx.val + 1) +
          12 * wordsFor w qLen + 12 * aWords ≤ maxTime ∧
        c_q.time + 69 + 2 * (callerBase + 1) + 2 * (phIdx.val + 1) +
          12 * wordsFor w qLen + 12 * aWords + (2 * flatCliDispR1 R₁ + 5) ≤ maxTime)
    (hExtraMPrim : ∀ {tU qP qG wP cap0' cap1' qLen aWords : ℕ} {st : σ_r1}
        {c_pre c_q c_d c_after : FlatCliCfg r_A} {outLen : Fin R₁.r},
      ExtraInv tU qP qG wP cap0' cap1' st c_pre →
      c_q.time ≤ c_pre.time + 11 → c_q.queries = c_pre.queries → c_q.data.mem = c_pre.data.mem →
      (∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
        c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) →
        (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_d.data.mem a = c_q.data.mem a) →
      (∀ rg, IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
        rg ≠ regHubCaller hrChain → c_d.data.regs rg = c_q.data.regs rg) →
      c_d.queries = c_q.queries + 1 →
      c_d.time ≤ c_q.time + 69 + 2 * (callerBase + 1) + 2 * (phIdx.val + 1) +
        12 * wordsFor w qLen + 12 * aWords →
      c_after.data.mem = c_d.data.mem → c_after.queries = c_d.queries →
      c_after.time ≤ c_d.time + (2 * flatCliDispR1 R₁ + 4) →
      (∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ outLen → c_after.data.regs rg = c_d.data.regs rg) →
      tU + 1 + (wordsFor w qLen + aWords) ≤ tR1_0 → qP + 1 ≤ qP1_0 → qG ≤ qG1_0 →
      wP + (wordsFor w qLen + aWords) ≤ wP1_0 →
      ExtraInv (tU + 1 + (wordsFor w qLen + aWords)) (qP + 1) qG
        (wP + (wordsFor w qLen + aWords)) (cap0' - 1) cap1' st c_after)
    -- G₁ fuel-zero hooks
    (hG1ZeroTime : ∀ {tU qP qG wP cap0' cap1' : ℕ} {st : σ_r1} {c_pre c_q : FlatCliCfg r_A},
      ExtraInv tU qP qG wP cap0' cap1' st c_pre →
      c_q.time ≤ c_pre.time + 11 → qP ≤ qP1_0 → qG + 1 ≤ qG1_0 → wP ≤ wP1_0 →
      c_q.time + 4 ≤ maxTime)
    (hOnG1Zero : ∀ {f tU qP qG wP cap0' cap1' : ℕ} {st : σ_r1} {c₀ : RAMCfg R₁.r}
        {c_pre c_q c_fz : FlatCliCfg r_A} {ptr len outR outLen : Fin R₁.r}
        {g1q : G₁.Domain} {rem : List Bool},
      qFuelOf st = 0 →
      p₁[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time = tU →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₁ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inr g1q, rem) →
      g1KindOK (kindOf1 g1q) → (BitCodec.encode g1q).length ≤ n_1 →
      c₀.data.regs len = (BitCodec.encode g1q).length + 1 →
      qP ≤ qP1_0 → qG + 1 ≤ qG1_0 → qG + 1 ≤ qG_max → wP ≤ wP1_0 →
      FlatCliR1BaseInv hr₂ w fuelIdx hFuelIdx phIdx.val 0 cap0' cap1' (snap2Of st) c_pre →
      ExtraInv tU qP qG wP cap0' cap1' st c_pre →
      c_q.time ≤ c_pre.time + 11 → c_q.queries = c_pre.queries → c_q.data.mem = c_pre.data.mem →
      (∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
        c_q.data.regs rg = c_pre.data.regs rg) →
      GlobalStateInv w c_fz → c_fz.pc = r1FuelZeroPC →
      c_fz.data.mem = c_q.data.mem → c_fz.queries = c_q.queries → c_fz.time = c_q.time + 4 →
      (∀ rg, rg ≠ regTmp1 → c_fz.data.regs rg = c_q.data.regs rg) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_fz))
        (RHS (f + 1) st c₀))
    -- G₁ positive-fuel hooks (receives ready-made `hResumeG1` running `flatR1GameRet_bankStep` + `hResume`)
    (hG1PosPre : ∀ {tU qP qG wP cap0' cap1' qF' : ℕ} {st : σ_r1} {c_pre c_q : FlatCliCfg r_A}
        {g1q : G₁.Domain},
      qFuelOf st = qF' + 1 → ExtraInv tU qP qG wP cap0' cap1' st c_pre →
      c_q.time ≤ c_pre.time + 11 → (BitCodec.encode g1q).length ≤ n_1 →
      tU ≤ tR1_0 → qP ≤ qP1_0 → qG + 1 ≤ qG1_0 → wP ≤ wP1_0 →
      Fits w qF' ∧
      c_q.time + (42 * (BitCodec.encode g1q).length + 11 * ((BitCodec.encode g1q).length / w) + 58) ≤ maxTime)
    (hOnG1Pos : ∀ {f tU qP qG wP cap0' cap1' qF' k : ℕ} {st : σ_r1} {c₀ : RAMCfg R₁.r}
        {c_pre c_q c_rq : FlatCliCfg r_A} {ptr len outR outLen : Fin R₁.r}
        {g1q : G₁.Domain} {rem : List Bool},
      qFuelOf st = qF' + 1 →
      RAMDataFits w c₀.data →
      (∃ hk : k < (advQuerySitesAux 0 p₁).length, (advQuerySitesAux 0 p₁)[k]'hk = (c₀.pc, ptr, len, outR, outLen)) →
      p₁[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time = tU →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₁ →
      c₀.queries + 1 ≤ T₁ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSz w) →
      BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inr g1q, rem) →
      g1KindOK (kindOf1 g1q) → (BitCodec.encode g1q).length ≤ n_1 →
      c₀.data.regs len = (BitCodec.encode g1q).length + 1 →
      tU ≤ tR1_0 → qP ≤ qP1_0 → qG + 1 ≤ qG1_0 → qG + 1 ≤ qG_max → wP ≤ wP1_0 →
      (∀ (a : G₁.Range g1q), ShortAnsAt G₁ ansG1 g1q a →
        let bits := BitCodec.encode (⟨.inr g1q, a⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
        let ws := packBits w bits
        let c₀' := relocQNextCfg w c₀ ptr len outR outLen bits
        Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) ∧ c₀'.time ≤ T₁ ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSz w) ∧
        ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
          (fun o sn t qP qG wP => post₁ o sn t qP qG wP ∧ RAMDataFits w sn.data)
          f qP (qG + 1) wP c₀' ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK)
          p₁ T₁ (ansBudgetSum (mprimAnsBudget ℓ) ansG1) f c₀') →
      FlatCliR1BaseInv hr₂ w fuelIdx hFuelIdx phIdx.val (qF' + 1) cap0' cap1' (snap2Of st) c_pre →
      ExtraInv tU qP qG wP cap0' cap1' st c_pre →
      GlobalStateInv w c_q →
      c_q.time ≤ c_pre.time + 11 → c_q.queries = c_pre.queries → c_q.data.mem = c_pre.data.mem →
      (∀ i : Fin R₁.r, c_q.data.regs (embFlatR1 hr₁ i) = c₀.data.regs i) →
      (∀ u < bankSz w, c_q.data.mem (bankSz w + u) = c₀.data.mem u) →
      (∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
        c_q.data.regs rg = c_pre.data.regs rg) →
      GlobalStateInv w c_rq → c_rq.pc = r1QRouterPC + 87 →
      c_rq.data.regs (flatCtrl fuelIdx hFuelIdx) = qF' →
      c_rq.data.regs fcR1SaveOut = bankSz w + c₀.data.regs outR →
      c_rq.data.regs fcR1SaveRet = k →
      c_rq.data.regs fcR1SaveQLen = (BitCodec.encode g1q).length + 1 →
      c_rq.data.regs fcR2SavePh = 1 →
      c_rq.data.mem = writeWords
        (writeWords (writeWords c_q.data.mem (flatSlot w slotWords 2) (packBits w (true :: BitCodec.encode g1q)))
          (flatSlot w slotWords 4) (packBits w (BitCodec.encode g1q)))
        (2 * bankSz w) ((BitCodec.encode g1q).length :: packBits w (BitCodec.encode g1q)) →
      c_rq.queries = c_q.queries →
      c_rq.time ≤ c_q.time + (42 * (BitCodec.encode g1q).length + 11 * ((BitCodec.encode g1q).length / w) + 58) →
      (∀ rg, rg ∉ ([flatCtrl fuelIdx hFuelIdx, fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR2SavePh,
        regOutPtr, regOutLen, regStage, regALen, regBank,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_rq.data.regs rg = c_q.data.regs rg) →
      -- Ready-made `flatR1GameRet_bankStep` + `hResume` continuation!
      (∀ (ans₁ : G₁.Range g1q) (respBits : List Bool) (st' : σ_r1) (cap0'' cap1'' : ℕ)
          (c_rt : FlatCliCfg r_A),
        ShortAnsAt G₁ ansG1 g1q ans₁ →
        BitCodec.encode (⟨g1q, ans₁⟩ : Σ q', G₁.Range q') = BitCodec.encode g1q ++ respBits →
        respBits.length ≤ ansG1 g1q →
        GlobalStateInv w c_rt → c_rt.pc = r1GameRetPC →
        c_rt.data.regs (capReg 0) = cap0'' → c_rt.data.regs (capReg 1) = cap1'' →
        c_rt.data.regs fcBank1 = bankSz w → c_rt.data.regs fcBank2 = 2 * bankSz w →
        c_rt.data.regs fcR1SavePh = phIdx.val →
        c_rt.data.regs (flatCtrl fuelIdx hFuelIdx) = qFuelOf st' →
        c_rt.data.regs fcR1SaveOut = bankSz w + c₀.data.regs outR →
        c_rt.data.regs fcR1SaveRet = k →
        c_rt.data.regs fcR1SaveQLen = (BitCodec.encode g1q).length + 1 →
        c_rt.data.regs regALen = respBits.length →
        unpackWords w c_rt.data.mem (flatSlot w slotWords 2) (true :: BitCodec.encode g1q).length =
          true :: BitCodec.encode g1q →
        unpackWords w c_rt.data.mem (c_rt.data.regs regAPtr) respBits.length = respBits →
        2 * bankSz w ≤ c_rt.data.regs regAPtr →
        c_rt.data.regs regAPtr + wordsFor w respBits.length ≤ 4 * bankSz w →
        (∀ i : Fin R₁.r, c_rt.data.regs (embFlatR1 hr₁ i) = c₀.data.regs i) →
        (∀ u < bankSz w, c_rt.data.mem (bankSz w + u) = c₀.data.mem u) →
        (∀ i : Fin R₂.r, c_rt.data.regs (embFlatR2 hr₂ i) = (snap2Of st').data.regs i) →
        (∀ u < bankSz w, c_rt.data.mem (2 * bankSz w + u) = (snap2Of st').data.mem u) →
        c_rt.time + (21 * ((BitCodec.encode g1q).length + 1 + respBits.length) + 18) +
          (2 * flatCliDispR1 R₁ + 5) ≤ maxTime →
        (∀ c_gr c_after : FlatCliCfg r_A,
          c_after.data.mem = c_gr.data.mem →
          (∀ a, a < bankSz w ∨ 2 * bankSz w ≤ a → c_gr.data.mem a = c_rt.data.mem a) →
          c_after.queries = c_rt.queries →
          c_after.time ≤ c_rt.time + (21 * ((BitCodec.encode g1q).length + 1 + respBits.length) + 18) +
            (2 * flatCliDispR1 R₁ + 4) →
          (∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
            regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
            c_gr.data.regs rg = c_rt.data.regs rg) →
          (∀ rg, rg ≠ regTmp1 → rg ≠ embFlatR1 hr₁ outLen →
            c_after.data.regs rg = c_gr.data.regs rg) →
          ExtraInv
            (tU + 1 + (wordsFor w (c₀.data.regs len) +
              (packBits w (BitCodec.encode (⟨.inr g1q, ans₁⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length))
            qP (qG + 1) wP cap0'' cap1'' st' c_after) →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0'' cap1''
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_rt))
          (RHS f st' (relocQNextCfg w c₀ ptr len outR outLen
            (BitCodec.encode (⟨.inr g1q, ans₁⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))))) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_rq))
        (RHS (f + 1) st c₀))
    -- Starting state
    (fuel qP_init qG_init wP_init cap0 cap1 : ℕ) (st₀ : σ_r1)
    (c₀ : RAMCfg R₁.r) (c_in : FlatCliCfg r_A)
    (hFitsC0 : RAMDataFits w c₀.data)
    (hHR1 : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
      post₁ fuel qP_init qG_init wP_init c₀)
    (hCR1 : ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuel c₀)
    (hpcIn : c_in.pc = unitR1PC + callOff2 p₁ c₀.pc)
    (hR1In : ∀ i : Fin R₁.r, c_in.data.regs (embFlatR1 hr₁ i) = c₀.data.regs i)
    (hMem1In : ∀ u < bankSz w, c_in.data.mem (bankSz w + u) = c₀.data.mem u)
    (hBaseIn : FlatCliR1BaseInv hr₂ w fuelIdx hFuelIdx phIdx.val (qFuelOf st₀) cap0 cap1 (snap2Of st₀) c_in)
    (hExtraIn : ExtraInv c₀.time qP_init qG_init wP_init cap0 cap1 st₀ c_in) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in))
      (RHS fuel st₀ c₀) := by
  have hw0 : 0 < w := by have := E.G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := E.G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hNE1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) :=
    shortAnsNonemptyAt_sum E.hShortNEMPrim E.hShortNEG1
  let post₁F := fun o sn t qP qG wP => post₁ o sn t qP qG wP ∧ RAMDataFits w sn.data
  have hPostB4 : ∀ o sn tU qP qG wP, post₁F o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ wP ≤ wP1_0 := fun o sn tU qP qG wP hp =>
    let ⟨h1, h2, h3, _, h5⟩ := hPostB o sn tU qP qG wP hp.1; ⟨h1, h2, h3, h5⟩
  have hPostB_qG : ∀ o sn tU qP qG wP, post₁F o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0 := fun o sn tU qP qG wP hp =>
    let ⟨h1, h2, _, h4, h5⟩ := hPostB o sn tU qP qG wP hp.1; ⟨h1, h2, h4, h5⟩
  have hCallerLt : callerBase < (preRets ++ [primCallPC + 1 + 34] ++ postRets).length := by
    simp [E.hPreLen]
  have hRetTarget : (preRets ++ [primCallPC + 1 + 34] ++ postRets)[callerBase]'hCallerLt =
      primCallPC + 1 + 34 := by
    rw [List.getElem_append_left (by simp [E.hPreLen] : callerBase < (preRets ++ [primCallPC + 1 + 34]).length),
      List.getElem_append_right (by rw [E.hPreLen])]
    simp [E.hPreLen]
  obtain ⟨hpSetCaller, hPHyb, hpHybBr, hPR1Idx⟩ := flatCliR1CoreEnv_primProgs E
  have hFuelNeS : fuelIdx ≠ 0 ∧ fuelIdx ≠ 1 ∧ fuelIdx ≠ 13 ∧ fuelIdx ≠ 14 ∧ fuelIdx ≠ 15 ∧ fuelIdx ≠ 20 := by
    have h := E.hFuelNe
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  let Inv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun tU qP qG wP c0 c1 st c_L =>
      FlatCliR1BaseInv hr₂ w fuelIdx hFuelIdx phIdx.val (qFuelOf st) c0 c1 (snap2Of st) c_L ∧
      ExtraInv tU qP qG wP c0 c1 st c_L
  refine relocCallUnit2A_exec_cps (Prim := MPrimGA ℓ Pt) (G := G₁) (spec_out := spec_out)
    (bPrim := mprimAnsBudget ℓ) (ansG := ansG1) (ansOut := ansOut) (clsP := clsP)
    (T₀ := T₁) (Q₀ := T₁) (Sp₀ := bankSz w) (maxTime := maxTime)
    (embFlatR1 hr₁) (embFlatR1_injective hr₁) (embFlatR1_ne_sys hr₁)
    fcBank1 (bankSz w) (bankSz w) unitR1PC r1QRouterPC exitR1PC faultPC p₁
    (qBufOK := flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) (post₀ := post₁F)
    Inv Rel_final RHS hw1 (by omega) (by unfold Fits; omega) (by unfold Fits; omega)
    hR1SitesFit hProgR1
    (fun hI hHW => ⟨hI.1.1, hI.1.2.2.2.2.2.2.2.2.1, hTimeOk hI.2 hHW⟩)
    (fun hI hHW ht2 hq htc hFrR hFrM =>
      ⟨flatCliR1BaseInv_step hI.1 htc hFrR hFrM, hExtraStep hI.2 hHW ht2 hq htc hFrR hFrM⟩)
    hRHS_det hRHS_rand
    -- hHalt
    (fun f tU qP qG wP cap0' cap1' st ptr len outBits c₀ c₀' c_ex hp0 hSW hPostF
      hpcE hALE hAPGe hAPEnd hUnpE hRegsE hMemE ⟨c_pre, hInvP, htE, hqE, htcE, hmemE, hFrE⟩ => by
      obtain ⟨hB, hEx⟩ := hInvP
      have ⟨hZ, hO, hW, hMF, hTc, hCF, _⟩ := hB
      have hG_ex : GlobalStateInv w c_ex := flatBank_mkGInv hPostF.2.2 hMemE
        ((hFrE _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ)
        ((hFrE _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hO)
        ((hFrE _ (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hW)
        (fun a ha => by rw [hmemE]; exact hMF a (by omega))
        (by rw [htcE]; exact hTc)
        (fun cls => by rw [hFrE _ (flatCap_ne_sys cls 10 (by decide)) (flatCap_ne_sys cls 11 (by decide))]; exact hCF cls)
      exact hOnHalt hp0 hSW hPostF.1 hPostF.2 hB hEx hG_ex hpcE hALE hAPGe (by omega) hUnpE hRegsE hMemE htE hqE hmemE hFrE)
    -- hQuery
    (fun f tU qP qG wP cap0' cap1' st c₀ c_q ptr len outR outLen k hk qSum rem
      hFitsC0 hSite hpcQ0 hTimeEq hPreT hQA hFitQ hDec hQBuf _ hIco _ hAnsAll
      hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ hAOQ hRTQ hRegsQ hMemQ
      ⟨c_pre, hInvP, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hResume => by
      obtain ⟨hB, hEx⟩ := hInvP
      have ⟨hZ, hO, hW, hMF, hTc, hCF, hC0, hC1, hBk1, hBk2, hPh1, hFl, hR2, hM2⟩ := hB
      have hG_q : GlobalStateInv w c_q := flatBank_mkGInv hFitsC0.2 hMemQ hZQ
        ((hFrQ _ (flatSys_notMem_qRegs 1 (by decide))).trans hO)
        ((hFrQ _ (flatSys_notMem_qRegs 2 (by decide))).trans hW)
        (fun a ha => by rw [hmemQ]; exact hMF a (by omega))
        (by rw [htcQ]; exact hTc)
        (fun cls => by rw [hFrQ _ (fsp_notMem5_cap cls)]; exact hCF cls)
      cases qSum with
      | inl pq =>
          have hRawEq : unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) =
              BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain) :=
            decode_flatR1QBufOK E.hLawMPrim E.hLawG1 hQBuf hDec
          have hQLenEq : c₀.data.regs len = (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)).length := by
            have h1 := unpackWords_length hw0 c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
            rw [hRawEq] at h1; exact h1.symm
          obtain ⟨a₀, ha₀⟩ := E.hShortNEMPrim pq
          have hP0 := hAnsAll a₀ ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG1 pq a₀).2 ha₀)
          obtain ⟨htLe₀, hqPLe₀, hqGLe₀, hwPLe₀⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hP0.2.2.2.2.1
          simp only [relocQNextCfg, Sum.isRight, Bool.false_eq_true, ↓reduceIte] at htLe₀ hqPLe₀ hqGLe₀ hwPLe₀ hP0
          obtain ⟨hFitQMP, hBankQMP, hAnsFit⟩ := E.hMPrimFit pq (by clear * - hqPLe₀ hqP1Le; omega)
          have hBnd := hMPrimBounds (qLen := c₀.data.regs len) hEx htQ
            (by clear * - htLe₀ hTimeEq; omega) hqPLe₀ hqGLe₀ (by clear * - hwPLe₀; omega)
          rw [hRHS_mprim hpcQ0 hPreT hFitQ hDec (fun a ha => by
            have hP := hAnsAll a ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG1 pq a).2 ha)
            exact ⟨hP.1, hP.2.1, hP.2.2.1⟩)]
          intro hQB0 hQB1
          obtain ⟨hCapPos, hQBNext⟩ := HE.hSimQB pq _ cap0' cap1' hQB0 hQB1
          obtain ⟨nextD, hSimD, hSpecD⟩ := flatR1MPrim_step (G₁ := G₁) (spec_out := spec_out)
            (maxTime := maxTime) HE E.G_geom E.hMode hCallerLt hRetTarget E.hCallerFit E.H
            E.hProgRouter E.hProgR1Prim hpSetCaller hPHyb hpHybBr hPR1Idx phIdx E.hR1DispLen hR1DispAt
            pq rem c_q hG_q hpcQ ((hFrQ _ (fsp_notMem5_cap 0)).trans hC0) hCapPos
            ((hFrQ _ (fsp_notMem5_fA _)).trans hPh1) hALQ (by omega)
            (by rw [hUnpQ, hRawEq]; rfl) (by rw [hUnpQ]; exact hDec) hAOQ hRTQ hMemQ
            (flatOutR_lt_of_ico_cons hw0 hP0.2.2.2.1)
            (by rw [hQLenEq, mprim_inl_len_eq]; exact hFitQMP)
            (by rw [hQLenEq, mprim_inl_len_eq]; exact hBankQMP) hBnd.1
            (fun a ha => by
              have hP1 := hAnsAll a ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG1 pq a).2 ha)
              obtain ⟨ht1, _, _, hwP1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hP1.2.2.2.2.1
              simp only [relocQNextCfg, Sum.isRight, Bool.false_eq_true, ↓reduceIte] at ht1 hwP1 hP1
              obtain ⟨hFA1, hBA1⟩ := hAnsFit a ha
              exact ⟨by simpa [mprim_sigma_inl_eq] using hFA1,
                by simpa [mprim_sigma_inl_eq] using hBA1, hP1.2.2.2.1,
                (hBnd.2 ((packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
                  (by clear * - ht1 hTimeEq; omega) (by clear * - hwP1; omega)).1⟩)
          rw [hSimD]
          refine (CoupPure.refl _).bind fun ans _ hEq => ?_
          subst hEq
          obtain ⟨hG_d, hpc_d, hOL_d, hRT_d, hC0_d, hPh_d, hMem1_d, hMemOut_d, hFrD, hQ_d, ht_d⟩ := hSpecD ans
          have hP1 := hAnsAll ans.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG1 pq ans.1).2 ans.2)
          obtain ⟨ht1, hqP1, hqG1, hwP1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hP1.2.2.2.2.1
          simp only [relocQNextCfg, Sum.isRight, Bool.false_eq_true, ↓reduceIte] at ht1 hqP1 hqG1 hwP1
          have hResTm := (hBnd.2 ((packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
            (by clear * - ht1 hTimeEq; omega) (by clear * - hwP1; omega)).2
          refine hResume ans.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG1 pq ans.1).2 ans.2)
            st (cap0' - 1) cap1' (nextD ans) hpc_d hOL_d hRT_d
            (fun i => (hFrD _ (isHubSavedReg_fA hrChain 0 _) (embFlatR1_ne_flatCtrl hr₁ i 0 (by decide))
              (embFlatR1_ne_flatCtrl hr₁ i 1 (by decide)) (embFlatR1_ne_hubCaller hr₁ i)).trans (hRegsQ i))
            hMem1_d (by clear * - ht_d hResTm hR1DispLe; omega)
            (fun c_after _ hMemA hQA' hTcA htA _ hFrA => by
              simp only [Sum.isRight, Bool.false_eq_true, ↓reduceIte]
              refine ⟨flatCliR1BaseInv_of_after hG_d hMemA hTcA (fun rg h1 h2 => hFrA rg h1 (h2 outLen))
                hC0_d
                ((hFrD _ (isHubSavedReg_otherCap hrChain (by decide)) (flatCap_ne_ctrl 1 0 (by decide))
                  (flatCap_ne_ctrl 1 1 (by decide)) (flatCap_ne_hubCaller 1)).trans ((hFrQ _ (fsp_notMem5_cap 1)).trans hC1))
                ((hFrD _ (isHubSavedReg_flatCtrl 0 5 (by decide)) (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))
                  (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)) (flatCtrl_ne_hubCaller 5 (by decide))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hBk1))
                ((hFrD _ (isHubSavedReg_flatCtrl 0 6 (by decide)) (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))
                  (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)) (flatCtrl_ne_hubCaller 6 (by decide))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hBk2))
                hPh_d
                ((hFrD _ (isHubSavedReg_flatCtrl 0 fuelIdx hFuelIdx) (flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.1)
                  (flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.2.1) (flatCtrl_ne_hubCaller fuelIdx hFuelIdx)).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hFl))
                (fun i => (hFrD _ (isHubSavedReg_fA hrChain 0 _) (embFlatR2_ne_flatCtrl hr₂ i 0 (by decide))
                  (embFlatR2_ne_flatCtrl hr₂ i 1 (by decide)) (embFlatR2_ne_hubCaller hr₂ i)).trans ((hFrQ _ (fsp_notMem5_fA _)).trans (hR2 i)))
                (fun u hu => by rw [hMemOut_d (2 * bankSz w + u) (Or.inr (by omega)) (Or.inl (by unfold hubBuf1Addr; omega)), hmemQ]; exact hM2 u hu),
                hExtraMPrim hEx htQ hqQ hmemQ hFrQ hMemOut_d hFrD hQ_d ht_d hMemA hQA'
                  (by clear * - htA hR1DispLe; omega) hFrA (by clear * - ht1 hTimeEq; omega) hqP1 hqG1 (by clear * - hwP1; omega)⟩)
            (hQBNext ans).1 (hQBNext ans).2
      | inr g1q =>
          obtain ⟨hKind1, hLenG1, hRawLen, hRawEq⟩ := decode_flatR1QBufOK E.hLawMPrim E.hLawG1 hQBuf hDec
          obtain ⟨a₁, ha₁⟩ := E.hShortNEG1 g1q
          have hPA1 := hAnsAll a₁ ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG1 g1q a₁).2 ha₁)
          obtain ⟨htA1, hqPA1, hqGA1, hwPA1⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB4 hPA1.2.2.2.2.1
          obtain ⟨_, _, hqGMaxA1, _⟩ := ramRunHaltsFlat_counters_le hNE1 hPostB_qG hPA1.2.2.2.2.1
          simp only [relocQNextCfg, Sum.isRight, ↓reduceIte] at htA1 hqPA1 hqGA1 hwPA1 hqGMaxA1 hPA1
          have hUnpQCons : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
              true :: BitCodec.encode g1q := by rw [hUnpQ, hRawEq]; rfl
          have hAPtrLt : c_q.data.regs regAPtr < 15 * bankSz w := by
            have hW1 : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
              rw [hALQ, hRawLen, wordsFor_succ hw0]; exact Nat.succ_pos _
            omega
          cases hQF : qFuelOf st with
          | zero =>
              rw [hQF] at hFl
              obtain ⟨c_fz, eFz, hG_fz, hpc_fz, hmem_fz, hq_fz, ht_fz, hFr_fz⟩ :=
                flatR1GameQCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) E.G_geom
                  (flatCtrl_ne_sys fuelIdx hFuelIdx 16 (by decide)) E.hProgRouter (BitCodec.encode g1q) c_q
                  hG_q hpcQ hUnpQCons hAPtrLt ((hFrQ _ (fsp_notMem5_fA _)).trans hFl)
                  (hG1ZeroTime hEx htQ hqPA1 hqGA1 hwPA1)
              rw [eFz]
              exact hOnG1Zero hQF hpcQ0 hTimeEq hPreT hFitQ hDec hKind1 hLenG1 hRawLen
                hqPA1 hqGA1 hqGMaxA1 hwPA1 (hQF ▸ hB) hEx htQ hqQ hmemQ hFrQ
                hG_fz hpc_fz hmem_fz hq_fz ht_fz hFr_fz
          | succ qF' =>
              rw [hQF] at hFl
              obtain ⟨hFitF', hPosTm⟩ := hG1PosPre hQF hEx htQ hLenG1 (by omega) hqPA1 hqGA1 hwPA1
              have hQLenSlot : wordsFor w (c_q.data.regs regALen) ≤ slotWords := by
                rw [hALQ, hRawLen]
                exact (wordsFor_mono w (n₂ := n_1 + nAns_1 + 2) (by omega)).trans E.hSlotG1
              have hQLenBank : 1 + wordsFor w (BitCodec.encode g1q).length ≤ bankSz w :=
                le_trans (Nat.add_le_add_left (wordsFor_mono w hLenG1) 1) E.hBankG1
              have hFitQLen : Fits w (c_q.data.regs regALen) := by
                rw [hALQ, hRawLen]; have hF := E.hFitG1; unfold Fits at hF ⊢; omega
              obtain ⟨c_rq, eRq, hG_rq, hpc_rq, hF_rq, hSO_rq, hSR_rq, hSL_rq, hPh2_rq, hmem_rq, hq_rq, ht_rq, hFrRq⟩ :=
                flatR1GameQCode_exec_pos (spec := spec_out) (maxTime := maxTime) (fuel := qF')
                  E.G_geom (fun k hk => flatCtrl_ne_sys fuelIdx hFuelIdx k hk)
                  ⟨flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.2.2.1,
                   flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.2.2.2.1,
                   flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.2.2.2.2.1,
                   flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeS.2.2.2.2.2⟩
                  E.hProgRouter (BitCodec.encode g1q) c_q hG_q hpcQ
                  ((hFrQ _ (fsp_notMem5_fA _)).trans hFl) hFitF' hFit1
                  hUnpQCons (by omega) hQLenSlot hQLenBank hFitQLen hPosTm
              have hOutLt : c₀.data.regs outR < bankSz w := flatOutR_lt_of_ico_cons hw0 hPA1.2.2.2.1
              have hSO_eq : c_rq.data.regs fcR1SaveOut = bankSz w + c₀.data.regs outR := by
                rw [hSO_rq, hAOQ]; simp only [hOutLt, ↓reduceIte]
              rw [eRq]
              refine hOnG1Pos hQF hFitsC0 ⟨hk, hSite⟩ hpcQ0 hTimeEq hPreT hQA hFitQ hIco hDec
                hKind1 hLenG1 hRawLen (by omega) hqPA1 hqGA1 hqGMaxA1 hwPA1
                (fun a ha => hAnsAll a ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG1 g1q a).2 ha))
                (hQF ▸ hB) hEx hG_q htQ hqQ hmemQ hRegsQ hMemQ hFrQ hG_rq hpc_rq hF_rq hSO_eq
                (hSR_rq.trans hRTQ) hSL_rq hPh2_rq hmem_rq hq_rq ht_rq hFrRq ?_
              intro ans₁ respBits st' cap0'' cap1'' c_rt hSh1 hPairEnc hRespLen
                hG_rt hpc_rt hC0_rt hC1_rt hB1_rt hB2_rt hPh_rt hFl_rt hSO_rt hSR_rt hSL_rt
                hAL_rt hRawQ_rt hResp_rt hAPGe_rt hAPEnd_rt hR1_rt hMem1_rt hR2_rt hMem2_rt
                hTm_rt hExtraAfter
              have hP1 := hAnsAll ans₁ ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG1 g1q ans₁).2 hSh1)
              have hRespMax : respBits.length ≤ nAns_1 := le_trans hRespLen (E.hAnsG1Le g1q hLenG1)
              have hPairFull : BitCodec.encode (⟨.inr g1q, ans₁⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q') =
                  (true :: BitCodec.encode g1q) ++ respBits := by rw [r1_sigma_inr_eq, hPairEnc]; rfl
              obtain ⟨c_gr, eRet, hG_ret, hpc_ret, hOL_ret, hRT_ret, hMem1_ret, hMemOut1_ret, hq_ret, ht_ret, hFr_ret⟩ :=
                flatR1GameRet_bankStep (spec := spec_out) (maxTime := maxTime) E.G_geom E.hR1DispLen
                  E.hProgGameRet phIdx hR1DispAt c_rt hPairFull (by rw [hPairFull]; simp)
                  hG_rt hpc_rt hPh_rt hSO_rt hSR_rt hSL_rt hAL_rt hRawQ_rt hResp_rt hMem1_rt
                  hP1.2.2.2.1 ((wordsFor_mono w (n₂ := n_1 + nAns_1 + 2) (by simp; omega)).trans E.hSlotG1)
                  hAPGe_rt hAPEnd_rt (by simp; have hF := E.hFitG1; unfold Fits at hF ⊢; omega)
                  (by simp; clear * - hTm_rt; omega)
              rw [eRet]
              refine hResume ans₁ ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG1 g1q ans₁).2 hSh1)
                st' cap0'' cap1'' c_gr hpc_ret hOL_ret hRT_ret
                (fun i => (hFr_ret _ (flatFA_notMem_gameRet _)).trans (hR1_rt i))
                hMem1_ret (by simp at ht_ret; clear * - ht_ret hTm_rt hR1DispLe; omega)
                (fun c_after _ hMemA hQA' hTcA htA _ hFrA => by
                  simp only [Sum.isRight, ↓reduceIte]
                  refine ⟨flatCliR1BaseInv_of_after hG_ret hMemA hTcA (fun rg h1 h2 => hFrA rg h1 (h2 outLen))
                    ((hFr_ret _ (flatCap_notMem_gameRet 0)).trans hC0_rt)
                    ((hFr_ret _ (flatCap_notMem_gameRet 1)).trans hC1_rt)
                    ((hFr_ret _ (flatFA_notMem_gameRet _)).trans hB1_rt)
                    ((hFr_ret _ (flatFA_notMem_gameRet _)).trans hB2_rt)
                    ((hFr_ret _ (flatFA_notMem_gameRet _)).trans hPh_rt)
                    ((hFr_ret _ (flatFA_notMem_gameRet _)).trans hFl_rt)
                    (fun i => (hFr_ret _ (flatFA_notMem_gameRet _)).trans (hR2_rt i))
                    (fun u hu => by rw [hMemOut1_ret (2 * bankSz w + u) (Or.inr (by clear * - hu; omega))]; exact hMem2_rt u hu),
                    hExtraAfter c_gr c_after hMemA hMemOut1_ret (hQA'.trans hq_ret)
                      (by simp at ht_ret; clear * - htA ht_ret hR1DispLe; omega) hFr_ret hFrA⟩))
    fuel qP_init qG_init wP_init cap0 cap1 st₀ c₀ c_in
    hFitsC0 (ramRunHaltsFlat_with_dataFits hFitsC0 hHR1) hCR1 hpcIn hR1In hMem1In ⟨hBaseIn, hExtraIn⟩

end CliR1Gen

/-! ## §3. Unified Bank-`0` Adversary Loop Engine (`flatCliAdvLoop_exec_gen`) -/

section CliAdvLoopGen

set_option maxHeartbeats 400000 in
/-- Unified Bank-`0` adversary loop engine shared by Stage 1 (`FlatSessionPrologueCli1C`) and
Stage 2 (`FlatSessionPrologueCli2C`), wrapping `flatAdvLoop_exec_gen`, `flatAdvHaltCode_exec_*`,
`flatAdvQBridgeCode_exec_zero`, `flatAdvQBridge_exec_pos_clean`, and `flatAdvQRet_disp_exec`. -/
theorem flatCliAdvLoop_exec_gen {ιG0 ιOut : Type}
    {G₀ : OracleSpec ιG0} {spec_out : OracleSpec ιOut}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {σ β : Type}
    {r_A r₁ K₀ w slotWords T_A Q_A Sp_A n_A nAns_A maxTime
      advBasePC advQBridgePC advQRetPC advHaltPC faultPC : ℕ}
    {ans_A : G₀.Domain → ℕ} {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} {p_A : RAMProgram r_A}
    {kindOf0 : G₀.Domain → Fin K₀}
    (G_geom : BankGeom w slotWords) (hLawG0 : LawfulBitCodec G₀.Domain)
    (hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hGameQ0Pos : ∀ g0q : G₀.Domain, 0 < (BitCodec.encode g0q).length)
    (hSlotQA : wordsFor w (n_A + nAns_A + 1) ≤ slotWords)
    (hBankQA : 1 + wordsFor w n_A ≤ bankSz w)
    (hFitQA : Fits w (n_A + nAns_A + 1))
    (hProgAdv : ProgAt p advBasePC
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC advQBridgePC advHaltPC faultPC p_A))
    (hProgQB : ProgAt p advQBridgePC
      (flatAdvQBridgeCode w slotWords (bankSz w) 1 advQBridgePC (advHaltPC + 6) fcFuel1A fcR1SavePh))
    (hProgQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A)))
    (hProgAdvHalt : ProgAt p advHaltPC (flatAdvHaltCode (bankSz w) 2 advHaltPC fcBit1 fcR1SavePh))
    (Rel_final : Option (List Bool × FlatCliCfg r_A) → β → Prop)
    (qFAOf : σ → ℕ) (snap1Of : σ → RAMSnapshot r₁)
    (ExtraInv : σ → (Fin K₀ → ℕ) → ℕ → ℕ → RAMCfg r_A → FlatCliCfg r_A → Prop)
    (RHS : ℕ → RAMCfg r_A → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    -- Step & budget hooks
    (hDetBudget : ∀ {s : σ} {rem₀ : Fin K₀ → ℕ} {cap0 cap1 : ℕ} {c_A c_A' : RAMCfg r_A}
        {c_L : FlatCliCfg r_A},
      ExtraInv s rem₀ cap0 cap1 c_A c_L → c_A'.time ≤ T_A → c_A.time ≤ c_A'.time →
      c_A'.queries = c_A.queries → c_L.time + (c_A'.time - c_A.time) ≤ maxTime)
    (hTimeHalt : ∀ {s : σ} {rem₀ : Fin K₀ → ℕ} {cap0 cap1 : ℕ} {c_A : RAMCfg r_A} {c_L : FlatCliCfg r_A},
      ExtraInv s rem₀ cap0 cap1 c_A c_L → c_L.time + 36 ≤ maxTime)
    (hTimeQPre : ∀ {s : σ} {rem₀ : Fin K₀ → ℕ} {cap0 cap1 : ℕ} {c_A : RAMCfg r_A} {c_L : FlatCliCfg r_A},
      ExtraInv s rem₀ cap0 cap1 c_A c_L → c_A.queries + 1 ≤ Q_A → c_L.time + (42 * n_A + 36) ≤ maxTime)
    (hExtraStep : ∀ {s : σ} {rem₀ : Fin K₀ → ℕ} {cap0 cap1 : ℕ}
        {c_A c_A' : RAMCfg r_A} {c_L c_L' : FlatCliCfg r_A},
      ExtraInv s rem₀ cap0 cap1 c_A c_L →
      c_A.time ≤ c_A'.time → c_A'.time ≤ T_A → c_A'.queries = c_A.queries →
      (∀ rg, (∀ j : Fin r_A, rg ≠ fAAdv j) → c_L'.data.regs rg = c_L.data.regs rg) →
      (∀ a, bankSz w ≤ a → c_L'.data.mem a = c_L.data.mem a) →
      c_L'.queries = c_L.queries → c_L'.time ≤ c_L.time + (c_A'.time - c_A.time) →
      ExtraInv s rem₀ cap0 cap1 c_A' c_L')
    (hRHS_det : ∀ {f : ℕ} {c_A c_A' : RAMCfg r_A} {s : σ},
      (∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen)) →
      ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A = pure (RAMStep.next c_A') →
      RHS (f + 1) c_A s = RHS f c_A' s)
    (hRHS_rand : ∀ {f bnd : ℕ} {c_A : RAMCfg r_A} {s : σ}
        {c_A_next : Fin (bnd + 1) → RAMCfg r_A} {d rs : Fin r_A},
      p_A[c_A.pc]? = some (.rand d rs) → bnd = c_A.data.regs rs →
      ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A =
        ((OracleSpec.query (spec := unifSpec + G₀) (.inl bnd) :
            OracleComp (unifSpec + G₀) (Fin (bnd + 1))) >>=
          fun v => pure (RAMStep.next (c_A_next v))) →
      RHS (f + 1) c_A s =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl bnd) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (bnd + 1))) >>=
          fun v => RHS f (c_A_next v) s))
    -- Base register/bank-1 extraction from `ExtraInv`
    (hExtraProps : ∀ {s : σ} {rem₀ : Fin K₀ → ℕ} {cap0 cap1 : ℕ} {c_A : RAMCfg r_A} {c_L : FlatCliCfg r_A},
      ExtraInv s rem₀ cap0 cap1 c_A c_L →
      c_L.data.regs fcFuel1A = qFAOf s ∧ Fits w (qFAOf s) ∧
      ∀ u < bankSz w, c_L.data.mem (bankSz w + u) = (snap1Of s).data.mem u)
    -- Unified finish handler (called for BOTH `p_A` halt and `qFA = 0`)
    (hOnFin : ∀ {f cap0 cap1 : ℕ} {s : σ} {rem₀ : Fin K₀ → ℕ} {c_A : RAMCfg r_A}
        {c_L c_prev c_fin : FlatCliCfg r_A} {b : Bool} {c₀_fin : RAMCfg r₁},
      ExtraInv s rem₀ cap0 cap1 c_A c_L →
      ramLoad w (snap1Of s) [b] = some c₀_fin →
      GlobalStateInv w c_fin → c_fin.pc = advHaltPC + 12 → c_fin.data.regs fcR1SavePh = 2 →
      c_prev.data.mem = c_L.data.mem → c_prev.queries = c_L.queries →
      (∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) →
        c_prev.data.regs rg = c_L.data.regs rg) →
      c₀_fin.data.regs = (snap1Of s).data.regs →
      (∀ u < bankSz w, c_fin.data.mem (bankSz w + u) = c₀_fin.data.mem u) →
      (∀ a, a < bankSz w ∨ bankSz w + 2 ≤ a → c_fin.data.mem a = c_prev.data.mem a) →
      (∀ rg, rg ∉ ([fcBit1, regBank, regTmp1, fcR1SavePh] : List _) →
        c_fin.data.regs rg = c_prev.data.regs rg) →
      c_fin.queries = c_prev.queries → c_fin.time ≤ c_L.time + 32 →
      ((∃ ptr len outBits c_A', p_A[c_A.pc]? = some (.halt ptr len) ∧
          ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A = pure (RAMStep.halt outBits c_A') ∧
          b = decodeOrDefault false outBits) ∨
       (∃ ptr len outR outLen g0q remQ, qFAOf s = 0 ∧ b = false ∧
          p_A[c_A.pc]? = some (.query ptr len outR outLen) ∧
          c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A ∧
          Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∧
          BitCodec.decode (α := G₀.Domain)
            (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (g0q, remQ))) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_fin))
        (RHS (f + 1) c_A s))
    -- Query handler for `qFA = qFA' + 1` (receives `c_br` at `advQBridgePC + 56` + `hRetToLoop`!)
    (hOnHandle : ∀ {f qFA' cap0 cap1 k : ℕ} {s : σ} {rem₀ : Fin K₀ → ℕ}
        {c_A : RAMCfg r_A} {c_L c_br : FlatCliCfg r_A} {ptr len outR outLen : Fin r_A}
        {g0q : G₀.Domain} {remQ : List Bool} {c₀_h : RAMCfg r₁},
      qFAOf s = qFA' + 1 →
      RAMDataFits w c_A.data →
      ExtraInv s rem₀ cap0 cap1 c_A c_L →
      GlobalStateInv w c_L →
      c_A.time ≤ T_A → c_A.queries ≤ Q_A →
      p_A[c_A.pc]? = some (.query ptr len outR outLen) →
      (∃ hk : k < (advQuerySitesAux 0 p_A).length,
        (advQuerySitesAux 0 p_A)[k]'hk = (c_A.pc, ptr, len, outR, outLen)) →
      c_A.queries + 1 ≤ Q_A →
      c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A →
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) →
      (∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < bankSz w) →
      BitCodec.decode (α := G₀.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (g0q, remQ) →
      (BitCodec.encode g0q).length ≤ n_A →
      c_A.data.regs len = (BitCodec.encode g0q).length →
      0 < rem₀ (kindOf0 g0q) →
      (∀ (a : G₀.Range g0q), ShortAnsAt G₀ ans_A g0q a →
        let bits := BitCodec.encode (⟨g0q, a⟩ : Σ q', G₀.Range q')
        let c_A' := relocQNextCfg w c_A ptr len outR outLen bits
        Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧ c_A'.time ≤ T_A ∧
        (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + (packBits w bits).length), x < bankSz w) ∧
        ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < bankSz w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) f c_A' ∧
        ramCanonQueriesWhere G₀ w
          (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
          p_A T_A ans_A f c_A' ∧
        RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 f
          (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) c_A') →
      ramLoad w (snap1Of s) (BitCodec.encode g0q) = some c₀_h →
      GlobalStateInv w c_br → c_br.pc = advQBridgePC + 56 →
      c_br.data.regs fcFuel1A = qFA' →
      c_br.data.regs fcAdvSaveOut = c_A.data.regs outR →
      c_br.data.regs fcAdvSaveRet = k →
      c_br.data.regs fcAdvSaveQLen = c_A.data.regs len →
      c_br.data.regs fcR1SavePh = 1 →
      c₀_h.data.regs = (snap1Of s).data.regs →
      (∀ u < bankSz w, c_br.data.mem (bankSz w + u) = c₀_h.data.mem u) →
      (∀ a, (a < bankSz w ∨ (2 * bankSz w ≤ a ∧ a < flatSlot w slotWords 0) ∨
          flatSlot w slotWords 0 + slotWords ≤ a) → c_br.data.mem a = c_L.data.mem a) →
      unpackWords w c_br.data.mem (flatSlot w slotWords 0) (c_A.data.regs len) = BitCodec.encode g0q →
      c_br.queries = c_L.queries →
      c_br.time ≤ c_L.time + (42 * c_A.data.regs len + 23) →
      (∀ ci (hci : ci < 32), ci ≠ 7 → ci ≠ 16 → ci ≠ 10 → ci ≠ 11 → ci ≠ 12 →
        c_br.data.regs (flatCtrl ci hci) = c_L.data.regs (flatCtrl ci hci)) →
      (∀ cls, c_br.data.regs (capReg cls) = c_L.data.regs (capReg cls)) →
      (∀ {r₁' : ℕ} (hr₁' : r₁' ≤ 256) (i : Fin r₁'),
        c_br.data.regs (embFlatR1 hr₁' i) = c_L.data.regs (embFlatR1 hr₁' i)) →
      (∀ {r₂' : ℕ} (hr₂' : r₂' ≤ 256) (i : Fin r₂'),
        c_br.data.regs (embFlatR2 hr₂' i) = c_L.data.regs (embFlatR2 hr₂' i)) →
      (∀ j : Fin r_A, c_br.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ i : Fin rChain, c_br.data.regs (fR i) = c_L.data.regs (fR i)) →
      (∀ u < bankSz w, c_L.data.mem u = c_A.data.mem u) →
      -- Ready-made `flatAdvQRet_disp_exec` + inductive loop continuation!
      (∀ (ans₀ : G₀.Range g0q) (respBits : List Bool) (s' : σ) (cap0' cap1' : ℕ)
          (c_ex : FlatCliCfg r_A),
        ShortAnsAt G₀ ans_A g0q ans₀ →
        BitCodec.encode (⟨g0q, ans₀⟩ : Σ q', G₀.Range q') = BitCodec.encode g0q ++ respBits →
        GlobalStateInv w c_ex → c_ex.pc = advQRetPC →
        c_ex.data.regs fcAdvSaveOut = c_A.data.regs outR →
        c_ex.data.regs fcAdvSaveRet = k →
        c_ex.data.regs fcAdvSaveQLen = (BitCodec.encode g0q).length →
        c_ex.data.regs regALen = respBits.length →
        bankSz w ≤ c_ex.data.regs regAPtr →
        c_ex.data.regs regAPtr + wordsFor w respBits.length ≤ 4 * bankSz w →
        unpackWords w c_ex.data.mem (flatSlot w slotWords 0) (BitCodec.encode g0q).length = BitCodec.encode g0q →
        unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) respBits.length = respBits →
        (∀ j : Fin r_A, c_ex.data.regs (fAAdv j) = c_A.data.regs j) →
        (∀ u < bankSz w, c_ex.data.mem u = c_A.data.mem u) →
        c_ex.time + (21 * ((BitCodec.encode g0q).length + respBits.length) + 12) +
          (2 * advDispFuel (advQuerySitesAux 0 p_A).length + 2) ≤ maxTime →
        (∀ c_next : FlatCliCfg r_A,
          (∀ a, bankSz w ≤ a → c_next.data.mem a = c_ex.data.mem a) →
          (∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
            regCur, regTmp1, regTmp2, regTmp3, regRetIdx, fAAdv outLen] : List _) →
            c_next.data.regs rg = c_ex.data.regs rg) →
          c_next.queries = c_ex.queries →
          c_next.time ≤ c_ex.time + (21 * ((BitCodec.encode g0q).length + respBits.length) + 12) +
            (2 * advDispFuel (advQuerySitesAux 0 p_A).length + 2) →
          ExtraInv s' (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) cap0' cap1'
            (relocQNextCfg w c_A ptr len outR outLen (BitCodec.encode (⟨g0q, ans₀⟩ : Σ q', G₀.Range q'))) c_next) →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
          (RHS f (relocQNextCfg w c_A ptr len outR outLen (BitCodec.encode (⟨g0q, ans₀⟩ : Σ q', G₀.Range q'))) s')) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_br))
        (RHS (f + 1) c_A s))
    (hLoadHandle : ∀ {s : σ} {qFA' cap0 cap1 : ℕ} {rem₀ : Fin K₀ → ℕ}
        {c_A : RAMCfg r_A} {c_L : FlatCliCfg r_A} {g0q : G₀.Domain},
      qFAOf s = qFA' + 1 → ExtraInv s rem₀ cap0 cap1 c_A c_L →
      0 < rem₀ (kindOf0 g0q) → (BitCodec.encode g0q).length ≤ n_A →
      ∃ c₀_h, ramLoad w (snap1Of s) (BitCodec.encode g0q) = some c₀_h)
    -- Starting state
    (fuelA : ℕ) (s₀ : σ) (rem₀ : Fin K₀ → ℕ) (cap0 cap1 : ℕ)
    (c_A : RAMCfg r_A) (c_L : FlatCliCfg r_A)
    (hFitsA : RAMDataFits w c_A.data)
    (hHaltsA : ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A)
    (hCanonA : ramCanonQueriesWhere G₀ w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
      p_A T_A ans_A fuelA c_A)
    (hKindA : RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A)
    (hGL : GlobalStateInv w c_L) (hpcL : c_L.pc = advBasePC + c_A.pc)
    (hAdvRegs : ∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j)
    (hMem0 : ∀ u < bankSz w, c_L.data.mem u = c_A.data.mem u)
    (hExtraIn : ExtraInv s₀ rem₀ cap0 cap1 c_A c_L) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
      (RHS fuelA c_A s₀) := by
  have hPow := G_geom.pow_eq
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hFit2 : Fits w 2 := by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega
  have hDispAdvProg := progAt_advDisp_of_compileAdvUnit hProgAdv
  refine flatAdvLoop_exec_gen (G := G₀) (spec_out := spec_out) (ansOut := ansOut) (clsP := clsP)
    (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (ans_A := ans_A) (maxTime := maxTime)
    (advLim := bankSz w) (kindOf := kindOf0) G_geom (by omega) hLawG0 hASitesFit hGameQ0Pos
    hProgAdv Rel_final ExtraInv RHS
    hDetBudget
    (fun hE _ => by have := hTimeHalt hE; clear * - this; omega)
    (fun hE => by have := hTimeHalt hE; clear * - this; omega)
    (fun hE => by have := hTimeHalt hE; clear * - this; omega)
    hExtraStep hRHS_det hRHS_rand ?_ ?_ fuelA s₀ rem₀ cap0 cap1 c_A c_L
    hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0 hExtraIn
  · -- hHalt
    intro f s rem₀ cap0 cap1 c_A c_L c_h ptr len outBits c_A' _ hE _ hGH _ _ hpH hSW _ hUnpEq
      hpcH hmemH hqH htH _ _ hAPtrLt hFrH _ _
    obtain ⟨_, _, hMem1⟩ := hExtraProps hE
    have hTH := hTimeHalt hE
    obtain ⟨c₀_fin, c_fin, hLoadFin, eAH, hGFin, hpcFin, _, _, _, hC0Regs, _, hPh1Fin,
        hMem1Fin, hMemOutFin, hqFin, htFin, hFrFin⟩ :=
      flatAdvHaltCode_exec_halt (spec := spec_out) (maxTime := maxTime) G_geom
        (flatCtrl_ne_sys 4 (by decide)) (flatCtrl_ne_sys 16 (by decide))
        (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))
        (by clear * - hPow; omega) hProgAdvHalt (snap1Of s) c_h hGH hpcH hAPtrLt hFit2
        (fun u hu => by rw [hmemH]; exact hMem1 u hu) (by clear * - hTH htH; omega)
    rw [hUnpEq] at hLoadFin; rw [eAH]
    exact hOnFin hE hLoadFin hGFin hpcFin hPh1Fin hmemH hqH
      (fun rg hrg => hFrH rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢; exact ⟨hrg.1, hrg.2.1⟩))
      hC0Regs hMem1Fin hMemOutFin hFrFin hqFin (by clear * - htH htFin; omega)
      (Or.inl ⟨ptr, len, outBits, c_A', hpH, hSW, rfl⟩)
  · -- hQuery
    intro f ih s rem₀ cap0 cap1 c_A c_L c_q ptr len outR outLen k g0q remQ
      hFitsA hE hGL hGQ hTA hQA hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hUnpLQ hDecQ
      hLenLeA hUnpEqG hLenEqG hRemPos0 hSrcEndQ hAnsFull hpcQ hmemQ hqQ htQ
      hAPQ hALQ hAOQ hRTQ hFrQ hAdvRegs hMem0
    obtain ⟨hFAL, hFitFA, hMem1⟩ := hExtraProps hE
    have hTQ := hTimeQPre hE hQA1
    cases hQF : qFAOf s with
    | zero =>
        rw [hQF] at hFAL
        obtain ⟨c_fz, eFZ, hpcFZ, hdataFZ, hqFZ, htcFZ, htFZ⟩ :=
          flatAdvQBridgeCode_exec_zero (spec := spec_out) (maxTime := maxTime) hProgQB c_q
            hpcQ hGQ.hZero ((hFrQ _ (flatFA_notMem_adv4 _)).trans hFAL) (by clear * - hTQ htQ; omega)
        have hGFZ := globalStateInv_of_data_eq hGQ hdataFZ htcFZ
        obtain ⟨c₀_fin, c_fin, hLoadFin, eAH, hGFin, hpcFin, _, _, _, hC0Regs, _, hPh1Fin,
            hMem1Fin, hMemOutFin, hqFin, htFin, hFrFin⟩ :=
          flatAdvHaltCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) G_geom
            (flatCtrl_ne_sys 4 (by decide)) (flatCtrl_ne_sys 16 (by decide))
            (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))
            (by clear * - hPow; omega) hProgAdvHalt (snap1Of s) c_fz hGFZ hpcFZ hFit2
            (fun u hu => by rw [hdataFZ, hmemQ]; exact hMem1 u hu) (by clear * - hTQ htQ htFZ; omega)
        rw [eFZ, eAH]
        exact hOnFin hE hLoadFin hGFin hpcFin hPh1Fin (by rw [hdataFZ, hmemQ]) (hqFZ.trans hqQ)
          (fun rg hrg => by rw [hdataFZ]; exact hFrQ rg hrg) hC0Regs hMem1Fin hMemOutFin hFrFin hqFin
          (by clear * - htQ htFZ htFin; omega) (Or.inr ⟨ptr, len, outR, outLen, g0q, remQ, hQF, rfl, hpQ, hPreT, hFitQ, hDecQ⟩)
    | succ qFA' =>
        rw [hQF] at hFAL hFitFA
        obtain ⟨c₀_h, hLoadH⟩ := hLoadHandle hQF hE hRemPos0 (hLenEqG ▸ hLenLeA)
        have hQLenSlot : wordsFor w (c_A.data.regs len) ≤ slotWords :=
          le_trans (wordsFor_mono w (n₂ := n_A + nAns_A + 1) (by omega)) hSlotQA
        have hFitFA' : Fits w qFA' := by unfold Fits at hFitFA ⊢; omega
        obtain ⟨c_br, eBr, hGBr, hpcBr, hFABr, hSOBr, hSRBr, hSLBr, hPh1Br, hRegsC0H, hMem1Br, hMemBrOut1S0,
            hSlot0Br, hqBr, htBr, hFrBrCtrl, hFrBrCap, hFrBrR1, hFrBrR2, hFrBrAdv, hFrBrFR⟩ :=
          flatAdvQBridge_exec_pos_clean (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (_outLen := outLen)
            (fuel := qFA') (advEnd := bankSz w) (fuelIdx := 7) (phIdx := 16)
            (hFuelIdx := by decide) (hPhIdx := by decide) G_geom (by clear * - hPow; omega)
            (by decide) (by decide) (by decide) (by clear * - hPow; omega) hProgQB hLoadH hGQ hpcQ hmemQ
            hAPQ hALQ hAOQ hRTQ hFrQ hUnpLQ hUnpEqG hLenEqG hFAL hFitFA' hFit1
            hSrcEndQ hQLenSlot (by have := wordsFor_mono w hLenLeA; clear * - this hBankQA hLenEqG; omega)
            (by unfold Fits at hFitQA ⊢; clear * - hFitQA hLenLeA hLenEqG; omega) hMem1 (by clear * - hTQ htQ hLenLeA hLenEqG; omega)
        rw [eBr]
        refine hOnHandle hQF hFitsA hE hGL hTA hQA hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hDecQ
          (hLenEqG ▸ hLenLeA) hLenEqG hRemPos0 hAnsFull hLoadH hGBr hpcBr hFABr hSOBr hSRBr hSLBr hPh1Br
          hRegsC0H hMem1Br (fun a ha => hMemBrOut1S0 a (Or.imp_right (Or.imp_left (fun ⟨h2, h3⟩ => ⟨by clear * - h2; omega, h3⟩)) ha))
          hSlot0Br (hqBr.trans hqQ) (by clear * - htQ htBr; omega) hFrBrCtrl hFrBrCap hFrBrR1 hFrBrR2
          (fun j => (hFrBrAdv j).trans (hAdvRegs j)) hFrBrFR hMem0 ?_
        intro ans₀ respBits s' cap0' cap1' c_ex hSh0 hPairEnc hGEx hpcEx
          hSOEx hSREx hSLEx hALEx hAPGeEx hAPEndEx hSlot0Ex hRespEx hAdvEx hMem0Ex hTmEx hExtraNext
        obtain ⟨hkSite, hSiteEq⟩ := hSiteEx
        obtain ⟨hFitB0, _, _, hOutIco0, hHaltsA', hCanonA', hKindA'⟩ := hAnsFull ans₀ hSh0
        obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, hqN, htN⟩ :=
          flatAdvQRet_disp_exec (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (advEnd := bankSz w)
            G_geom (by omega) hASitesFit hProgQR hDispAdvProg hFitsA hkSite hSiteEq hPairEnc hFitB0 hOutIco0
            (hGameQ0Pos g0q) hGEx hpcEx hSOEx hSREx hSLEx hALEx (hLenEqG ▸ hQLenSlot) hAPGeEx hAPEndEx
            hSlot0Ex hRespEx hAdvEx hMem0Ex hTmEx
        rw [eRet]
        exact ih s' (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) cap0' cap1' _ c_next
          hFitsA' hHaltsA' hCanonA' hKindA' hGN hpcN hAdvN hMem0N
          (hExtraNext c_next hMemNOut0 hFrN hqN htN)

end CliAdvLoopGen

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B
