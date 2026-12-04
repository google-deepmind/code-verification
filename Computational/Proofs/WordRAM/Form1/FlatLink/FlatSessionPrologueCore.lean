/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight, relocTransducer1BitsTight, relocTransducer2BitsTight, fAShift, step2MkCodeG_instrBits_tight, advSubWhere_withTightBits appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, hybS0CapBudget, hybAmbEnv_adv, hybCoinTopEnv, hybImpl, hybPrimQueryGlue appear in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` Session Prologue Core Infrastructure (`FlatSessionPrologueCore`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Shared Bank-`0..3` register/memory layout, low-`fA` phase relocation unit (`relocCallUnit2A`),
1-caller `HybS0` `MPrimGA` call shim (`flatHybCallCode` + `FlatHybMPrimEnv`), shared Bank-`0..3`
gadgets, and tight 2-stage chain wrapper (`step2AdvSubSharedTight`) used by both
`FlatSessionPrologueModel` (`A → prefixRed → Session`) and `FlatSessionPrologueCli`
(`A → adapter → prefixRed → Session`).

* **Unified Bank `0..3` + Low-`fA` Register Map (`flatRShift = 544`, `r_A_tot = 544 + r_A`):**
  - `fA 0..255`: `R_adapt` registers (`embFlatR1`, CLI)
  - `fA 256..511`: `R_pref` registers (`embFlatR2`, Model & CLI)
  - `fA 512..543`: 32 named Bank-`0..3` control registers (`fc*`)
  - `fAShift (shift := 544) k`: adversary `p_A` registers (`22 + rChain + 544 = 2742 < 2 ^ 12`,
    so `RelocTight.compileAdvUnit_instrSum_le_shifted` applies directly!)
  - All `fA` registers are preserved by `IsSavedBelow 0` and `IsHubSavedReg hrChain cls`, and
    disjoint from `IsSavedAbove primCls 0` and `isProtectedCapReg`.
* **Bank `3` scratch slots:** `flatSlot w slotWords s := 3 * bankSz w + s * slotWords` (`s < 32`),
  strictly `< 4 * bankSz w`, preserved by `IsSavedMemBelow w slotWords 0` and disjoint from
  `IsSavedMemAbove w slotWords 0`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt TwoStageRAMTransducer
  TwoStageWireSpec ansBudgetSum bitsToNat decodeOrDefault evalRAMPhase natFieldBits packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt specAnsAt supportAnsAt
  unpackWords wordsFor writeWords)
open _root_.SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (encode_prefixCtx_eq_take_768)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  binTreeAux_length_le liftPred natFieldBits_le_of_lt_pow ramExec ramExec_det_halt ramExec_det_next
  ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec RAMDataFits
  ShortAnsNonemptyAt StreamAppendRegs capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredOne clsPredTwoSum
  concatPackToACode concatPackToACode_exec concatPackToACode_length copyWordsCode
  copyWordsCode_exec copyWordsCode_length copyWordsMem exec_bin exec_branch_eq_false
  exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const exec_copy exec_jump
  exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA isProtectedCapReg linkRegs
  modeNumClasses not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys
  packBits_getElem packBits_length packBits_mem_lt packBits_nil queryDispatchLen ramDataFits_ramStep
  ramInstrBits_ge_six ramLoadAtBankCode ramLoadAtBankCode_exec ramLoadAtBankCode_length regALen
  regAOut regAPtr regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1
  regTmp2 regTmp3 regW regZero streamAppendCode streamAppendCode_exec streamAppendCode_length
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr
  unpackWords_getElem unpackWords_length wordsFor_le_self wordsFor_mono wordsFor_succ wordsFor_zero
  writeWords_cons writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispFuel advHaltSitesAux advQuerySitesAux binTreeAux_progAllowed concatPackToACode_progAllowed
  le_two_pow_advDispFuel mapCond pc_lt_length_of_ramRunHaltsAt progAllowed_append progAllowed_cons
  progAllowed_nil ramLoadAtBankCode_progAllowed streamAppendCode_progAllowed
  unpackWords_writeWords_packBits zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (hubStripFalsePairCode idxTableCode
  idxTableCode_exec idxTableCode_length idxTableCode_progAllowed loadBoolAtBankCode
  loadBoolAtBankCode_exec loadBoolAtBankCode_length loadBoolAtBankCode_progAllowed
  packBits_singleton_bool regHubCaller regHubWrap shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff
  wordShiftLeft1Code wordShiftLeft1Code_exec wordShiftLeft1Code_length
  wordShiftLeft1Code_progAllowed wordShiftRight1PackCode wordShiftRight1PackCode_exec
  wordShiftRight1PackCode_length wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_of_pre_post hubPostTargets isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap
  isHubSavedReg_regOne isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero
  regSmall_sys writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  IsSavedAbove IsSavedMemAbove ProgSmallC bankSz concatPackToACode_progSmallC
  copyWordsCode_progSmallC ctxSlotAddr foldSub hrChain hubBuf1Addr hubBuf2Addr
  idxTableCode_progSmallC immCapC isHubSavedReg_of_isSavedAbove isSavedAbove_ne_fA
  isSavedAbove_ne_sys_work isSavedMemAbove_not_hub loadBoolAtBankCode_progSmallC progSmallC_append
  rChain ramInstrBits_sum_le_of_progSmallC ramLoadAtBankCode_progSmallC regSmall_fR_chain
  slotBase streamAppendCode_progSmallC wordShiftLeft1Code_progSmallC
  wordShiftRight1PackCode_progSmallC zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow PassAInMode StageInMode foldSub_bind foldSub_pure isQueryBoundP_inr_step
  upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callInstrLen2 callInstrLen2_le_two
  callOff2 callOff2_le_sum callOff2_succ callOff2_zero relocCallDispPC2 sum_callInstrLen2_le)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere PhaseQSpec Step2Spec
  binTreeAux_length_of_eq_len passAInCodeLen stageInCodeLen step2AdvSubShared)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (topSlot28)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybS0 decode_hybAdv_zero_word_false
  decode_hybCoin_zero_word encode_hybAdv_inl_inl encode_hybAdv_sigma_inl_inl encode_hybCoin_inl
  encode_hybCoin_sigma_inl hybAmbEnv_adv hybCoinTopEnv hybPrimQueryGlue hybS0CapBudget
  packBits_replicate_false_append shortAnsAt_hybAdv_inl_inl_iff shortAnsAt_hybCoin_inl_iff
  unpackWords_zero_word_cons wordsFor_add_w)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (advHaltSitesAux_len_shift
  advQuerySitesAux_len_shift advSubWhere_withTightBits binTreeAux_instrSum_le_param fAShift
  fAShift_injective fAShift_val natFieldBits_of_regSmall relocPhaseBitsTight
  relocTransducer1BitsTight relocTransducer2BitsTight step2MkCodeG_instrBits_tight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery capReg_val
  dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true dnq_jump fA_val
  fR_val isDetRAMInstr reg_update_apply relocDetCode relocDetCode_length_le relocDetStep_dnq
  straightCfgRun straightCfgRun_dnq straightCfgRun_dnq_jump straightCfgRun_reg_frame
  straightCfgStep straightRunOK straightStepOK sysReg_val)

/-! ## §1. Unified Low-`fA` Register Map & Bank-`3` Scratch Slots -/

section FlatLayout

/-- Number of low `fA` registers reserved for Bank-`0..3` flat prologues:
`0..255` (`R_adapt`), `256..511` (`R_pref`), `512..543` (`32` control regs).
Adversary `p_A` registers sit at `fA (544 + k)` (`22 + rChain + 544 = 2742 < 2 ^ 12`). -/
abbrev flatRShift : ℕ := 544

theorem flatRShift_off_lt : 22 + rChain + flatRShift < 2 ^ 12 := by decide

/-- Register embedding for `R_adapt` (`r₁ ≤ 256`) into `fA 0..255`. -/
@[expose] def embFlatR1 {r₁ r_A : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    Fin (linkRegs rChain (flatRShift + r_A)) :=
  fA ⟨i.val, by unfold flatRShift; omega⟩

/-- Register embedding for `R_pref` (`r₂ ≤ 256`) into `fA 256..511`. -/
@[expose] def embFlatR2 {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    Fin (linkRegs rChain (flatRShift + r_A)) :=
  fA ⟨256 + i.val, by unfold flatRShift; omega⟩

/-- Bank-`0..3` control register `k < 32` at `fA (512 + k)`. -/
@[expose] def flatCtrl {r_A : ℕ} (k : ℕ) (hk : k < 32) :
    Fin (linkRegs rChain (flatRShift + r_A)) :=
  fA ⟨512 + k, by unfold flatRShift; omega⟩

/-- Shifted register embedding for adversary `p_A : RAMProgram r_A` into `fA (544 + k)`. -/
@[expose] def fAAdv {r_A : ℕ} (k : Fin r_A) : Fin (linkRegs rChain (flatRShift + r_A)) :=
  fAShift (r_R := rChain) (shift := flatRShift) k

/-- Named Bank-`0..3` control registers (`fA 512..533`). -/
@[expose] def fcHybSaveOut {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 0 (by decide)
@[expose] def fcHybOwner   {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 1 (by decide)
@[expose] def fcPaused     {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 2 (by decide)
@[expose] def fcBit2       {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 3 (by decide)
@[expose] def fcBit1       {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 4 (by decide)
@[expose] def fcBank1      {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 5 (by decide)
@[expose] def fcBank2      {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 6 (by decide)
@[expose] def fcFuel1A     {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 7 (by decide)
@[expose] def fcFuel1P     {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 8 (by decide)
@[expose] def fcFuel2P     {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 9 (by decide)
@[expose] def fcAdvSaveOut {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 10 (by decide)
@[expose] def fcAdvSaveRet {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 11 (by decide)
@[expose] def fcAdvSaveQLen {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 12 (by decide)
@[expose] def fcR1SaveOut  {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 13 (by decide)
@[expose] def fcR1SaveRet  {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 14 (by decide)
@[expose] def fcR1SaveQLen {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 15 (by decide)
@[expose] def fcR1SavePh   {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 16 (by decide)
@[expose] def fcR2SaveOut  {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 17 (by decide)
@[expose] def fcR2SaveRet  {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 18 (by decide)
@[expose] def fcR2SaveQLen {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 19 (by decide)
@[expose] def fcR2SavePh   {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) := flatCtrl 20 (by decide)

theorem regSmall_fA_low {r_A : ℕ} (k : Fin (flatRShift + r_A)) (hk : k.val < flatRShift) :
    RegSmall (fA (r_R := rChain) k) = true := by
  unfold RegSmall fA
  dsimp only
  unfold flatRShift at hk
  unfold rChain flatRShift
  rw [decide_eq_true_eq]
  omega

theorem regSmall_embFlatR1 {r₁ r_A : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    RegSmall (embFlatR1 (r_A := r_A) hr₁ i) = true :=
  regSmall_fA_low _ (by dsimp; have := i.isLt; unfold flatRShift; omega)

theorem regSmall_embFlatR2 {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    RegSmall (embFlatR2 (r_A := r_A) hr₂ i) = true :=
  regSmall_fA_low _ (by dsimp; have := i.isLt; unfold flatRShift; omega)

theorem regSmall_flatCtrl {r_A : ℕ} (k : ℕ) (hk : k < 32) :
    RegSmall (flatCtrl (r_A := r_A) k hk) = true :=
  regSmall_fA_low _ (by dsimp; unfold flatRShift; omega)

theorem embFlatR1_injective {r₁ r_A : ℕ} (hr₁ : r₁ ≤ 256) :
    Function.Injective (embFlatR1 (r_A := r_A) hr₁) := by
  intro i₁ i₂ h
  have := Fin.ext_iff.1 (fA_injective h)
  exact Fin.ext (by dsimp at this; omega)

theorem embFlatR2_injective {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) :
    Function.Injective (embFlatR2 (r_A := r_A) hr₂) := by
  intro i₁ i₂ h
  have := Fin.ext_iff.1 (fA_injective h)
  exact Fin.ext (by dsimp at this; omega)

theorem fAAdv_injective {r_A : ℕ} : Function.Injective (fAAdv (r_A := r_A)) :=
  fAShift_injective

theorem embFlatR1_ne_sys {r₁ r_A : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁) (k : ℕ) (hk : k < 22) :
    embFlatR1 (r_A := r_A) hr₁ i ≠ sysReg k hk :=
  (sysReg_ne_fA k hk _).symm

theorem embFlatR2_ne_sys {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂) (k : ℕ) (hk : k < 22) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ sysReg k hk :=
  (sysReg_ne_fA k hk _).symm

theorem flatCtrl_ne_sys {r_A : ℕ} (c : ℕ) (hc : c < 32) (k : ℕ) (hk : k < 22) :
    flatCtrl (r_A := r_A) c hc ≠ sysReg k hk :=
  (sysReg_ne_fA k hk _).symm

theorem embFlatR1_ne_embFlatR2 {r₁ r₂ r_A : ℕ} (hr₁ : r₁ ≤ 256) (hr₂ : r₂ ≤ 256)
    (i₁ : Fin r₁) (i₂ : Fin r₂) :
    embFlatR1 (r_A := r_A) hr₁ i₁ ≠ embFlatR2 hr₂ i₂ := by
  intro h
  have := Fin.ext_iff.1 (fA_injective h)
  dsimp at this; omega

theorem embFlatR1_ne_flatCtrl {r₁ r_A : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁) (c : ℕ) (hc : c < 32) :
    embFlatR1 (r_A := r_A) hr₁ i ≠ flatCtrl c hc := by
  intro h
  have := Fin.ext_iff.1 (fA_injective h)
  dsimp at this; omega

theorem embFlatR2_ne_flatCtrl {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂) (c : ℕ) (hc : c < 32) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ flatCtrl c hc := by
  intro h
  have := Fin.ext_iff.1 (fA_injective h)
  dsimp at this; omega

theorem embFlatR1_ne_fAAdv {r₁ r_A : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁) (k : Fin r_A) :
    embFlatR1 (r_A := r_A) hr₁ i ≠ fAAdv k := by
  intro h
  have := Fin.ext_iff.1 (fA_injective h)
  dsimp [flatRShift] at this; omega

theorem embFlatR2_ne_fAAdv {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂) (k : Fin r_A) :
    embFlatR2 (r_A := r_A) hr₂ i ≠ fAAdv k := by
  intro h
  have := Fin.ext_iff.1 (fA_injective h)
  dsimp [flatRShift] at this; omega

theorem flatCtrl_ne_fAAdv {r_A : ℕ} (c : ℕ) (hc : c < 32) (k : Fin r_A) :
    flatCtrl (r_A := r_A) c hc ≠ fAAdv k := by
  intro h
  have := Fin.ext_iff.1 (fA_injective h)
  dsimp [flatRShift] at this; omega

theorem flatCtrl_ne_flatCtrl {r_A : ℕ} {c₁ c₂ : ℕ} (h₁ : c₁ < 32) (h₂ : c₂ < 32) (hne : c₁ ≠ c₂) :
    flatCtrl (r_A := r_A) c₁ h₁ ≠ flatCtrl c₂ h₂ := by
  intro h
  have := Fin.ext_iff.1 (fA_injective h)
  dsimp at this; omega

theorem not_isProtectedCapReg_embFlatR1 {r₁ r_A : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    isProtectedCapReg (embFlatR1 (r_A := r_A) hr₁ i) = false :=
  not_isProtectedCapReg_fA _

theorem not_isProtectedCapReg_embFlatR2 {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    isProtectedCapReg (embFlatR2 (r_A := r_A) hr₂ i) = false :=
  not_isProtectedCapReg_fA _

theorem not_isProtectedCapReg_flatCtrl {r_A : ℕ} (c : ℕ) (hc : c < 32) :
    isProtectedCapReg (flatCtrl (r_A := r_A) c hc) = false :=
  not_isProtectedCapReg_fA _

theorem isHubSavedReg_flatCtrl {r_A : ℕ} (cls : Fin 4) (c : ℕ) (hc : c < 32) :
    IsHubSavedReg hrChain cls (flatCtrl (r_A := r_A) c hc) :=
  isHubSavedReg_fA hrChain cls _

theorem isSavedAbove_ne_embFlatR2 {r₂ r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (h : IsSavedAbove primCls depth rg)
    (hr₂ : r₂ ≤ 256) (i : Fin r₂) : rg ≠ embFlatR2 hr₂ i :=
  isSavedAbove_ne_fA h _

theorem isSavedAbove_ne_flatCtrl {r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (h : IsSavedAbove primCls depth rg)
    (c : ℕ) (hc : c < 32) : rg ≠ flatCtrl c hc :=
  isSavedAbove_ne_fA h _

private theorem flatCtrl_val {r_A : ℕ} (k : ℕ) (hk : k < 32) :
    (flatCtrl (r_A := r_A) k hk).val = 22 + rChain + (512 + k) := rfl

private theorem fcHybSaveOut_val {r_A : ℕ} :
    (fcHybSaveOut (r_A := r_A)).val = 22 + rChain + 512 := rfl

private theorem regHubCaller_val {r_A : ℕ} :
    (regHubCaller (r_A := r_A) hrChain).val = 22 := rfl

private theorem regHubWrap_val {r_A : ℕ} :
    (regHubWrap (r_A := r_A) hrChain).val = 23 := rfl

/-- Bank-`3` scratch slot `s` (`0 ≤ s < 32`): `[3 * bankSz w + s * slotWords, 3 * bankSz w + (s + 1) * slotWords)`.
Strictly inside Bank `3` (`[3 * bankSz w, 4 * bankSz w)`) by `G_geom.hSlot_fit`. -/
@[expose] def flatSlot (w slotWords s : ℕ) : ℕ :=
  3 * bankSz w + s * slotWords

theorem flatSlot_ge_three_bank (w slotWords s : ℕ) :
    3 * bankSz w ≤ flatSlot w slotWords s :=
  Nat.le_add_right _ _

theorem flatSlot_end_le_four_bank {w slotWords : ℕ} (G : BankGeom w slotWords)
    {s : ℕ} (hs : s + 1 ≤ 32) :
    flatSlot w slotWords s + slotWords ≤ 4 * bankSz w := by
  have hFit := G.hSlot_fit
  have hMul : (s + 1) * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right _ hs
  unfold flatSlot
  rw [Nat.add_mul, Nat.one_mul] at hMul
  omega

theorem flatSlot_lt_immCapC {w slotWords : ℕ} (G : BankGeom w slotWords)
    {s : ℕ} (hs : s ≤ 32) :
    flatSlot w slotWords s < immCapC := by
  have hFit := G.hSlot_fit
  have hMul : s * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right _ hs
  have h4 := G.bank_lt_immCap (k := 4) (by decide)
  unfold flatSlot
  omega

theorem isSavedMemAbove_ne_lt_four_bank {w slotWords depth a : ℕ}
    (h : IsSavedMemAbove w slotWords depth a) : 4 * bankSz w ≤ a := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · have : 4 * bankSz w ≤ (4 + depth) * bankSz w := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold slotBase at h1; omega
  · unfold slotBase at h1; omega

theorem isSavedMemBelow_of_lt_four_bank {w slotWords depth a : ℕ} (ha : a < 4 * bankSz w) :
    IsSavedMemBelow w slotWords depth a :=
  Or.inl (lt_of_lt_of_le ha (Nat.mul_le_mul_right _ (by omega)))

end FlatLayout

local macro "fsp_simp_regs" : tactic =>
  `(tactic| simp only [straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
    reg_update_apply, sysReg_val, capReg_val, fR_val, fA_val, flatCtrl_val, fcHybSaveOut_val,
    regHubCaller_val, regHubWrap_val, rChain, Fin.val_zero, Nat.add_zero, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceIte])

/-! ## §2. General Low-`fA` Phase Relocation Unit (`relocCallUnit2A`) & `RAMPhaseHaltsFlat` -/

section RelocCallUnit2A

/-- Inline instruction translation for `relocCallUnit2A`, addressing the bank through `bankReg`
and mapping phase registers via an arbitrary register embedding `regOf`. -/
@[expose] def compileCallInstr2A {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A))
    (bankReg : Fin (linkRegs rChain r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀)
    (qOrd hOrd : ℕ) (instr : RAMInstr r₀) : RAMProgram (linkRegs rChain r_A) :=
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

@[simp] theorem compileCallInstr2A_length {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) (qOrd hOrd : ℕ)
    (instr : RAMInstr r₀) :
    (compileCallInstr2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd instr).length =
      callInstrLen2 instr := by
  cases instr <;> rfl

/-- Compile `xs` inline via `regOf` + `bankReg`. -/
@[expose] def compileCallBodyAux2A {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ℕ → ℕ → List (RAMInstr r₀) → RAMProgram (linkRegs rChain r_A)
  | _, _, [] => [.jump faultPC]
  | qOrd, hOrd, instr :: rest =>
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      compileCallInstr2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd instr ++
        compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd' hOrd' rest

@[simp] theorem compileCallBodyAux2A_length {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      (compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd xs).length =
        (xs.map callInstrLen2).sum + 1
  | _, _, [] => rfl
  | qOrd, hOrd, instr :: rest => by
      simp [compileCallBodyAux2A,
        compileCallBodyAux2A_length regOf bankReg basePC qStubsBase hStubsBase faultPC p _ _ rest,
        Nat.add_assoc]

/-- 11-instruction bank-relocated `.query` stub parameterized by `regOf`. -/
@[expose] def compileCallQStubA {r₀ r_A : ℕ} (regOf : Fin r₀ → Fin (linkRegs rChain r_A))
    (bankBase bankSize qCallPC off k : ℕ) (site : ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀) :
    RAMProgram (linkRegs rChain r_A) :=
  let (_, ptr, len, outR, _) := site
  [ .const regAPtr bankBase,
    .copy regALen (regOf len),
    .branch (.eq regALen regZero) (off + 4),
    .bin .add regAPtr regAPtr (regOf ptr),
    .const regAOut bankBase,
    .const regTmp1 bankSize,
    .branch (.lt (regOf outR) regTmp1) (off + 8),
    .jump (off + 9),
    .bin .add regAOut regAOut (regOf outR),
    .const regRetIdx k,
    .jump qCallPC ]

@[expose] def compileCallQStubsAuxA {r₀ r_A : ℕ} (regOf : Fin r₀ → Fin (linkRegs rChain r_A))
    (bankBase bankSize qCallPC : ℕ) :
    ℕ → ℕ → List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀) → RAMProgram (linkRegs rChain r_A)
  | _, _, [] => []
  | off, k₀, site :: rest =>
      compileCallQStubA regOf bankBase bankSize qCallPC off k₀ site ++
        compileCallQStubsAuxA regOf bankBase bankSize qCallPC (off + 11) (k₀ + 1) rest

@[simp] theorem compileCallQStubsAuxA_length {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankBase bankSize qCallPC : ℕ) :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      (compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites).length =
        11 * sites.length
  | _, _, [] => rfl
  | off, k₀, _ :: rest => by
      simp [compileCallQStubsAuxA, compileCallQStubA,
        compileCallQStubsAuxA_length regOf bankBase bankSize qCallPC (off + 11) (k₀ + 1) rest]
      omega

/-- 5-instruction bank-relocated `.halt` stub parameterized by `regOf`. -/
@[expose] def compileCallHStubA {r₀ r_A : ℕ} (regOf : Fin r₀ → Fin (linkRegs rChain r_A))
    (bankBase exitPC off : ℕ) (site : ℕ × Fin r₀ × Fin r₀) : RAMProgram (linkRegs rChain r_A) :=
  let (_, ptr, len) := site
  [ .const regAPtr bankBase,
    .copy regALen (regOf len),
    .branch (.eq regALen regZero) (off + 4),
    .bin .add regAPtr regAPtr (regOf ptr),
    .jump exitPC ]

@[expose] def compileCallHStubsAuxA {r₀ r_A : ℕ} (regOf : Fin r₀ → Fin (linkRegs rChain r_A))
    (bankBase exitPC : ℕ) :
    ℕ → List (ℕ × Fin r₀ × Fin r₀) → RAMProgram (linkRegs rChain r_A)
  | _, [] => []
  | off, site :: rest =>
      compileCallHStubA regOf bankBase exitPC off site ++
        compileCallHStubsAuxA regOf bankBase exitPC (off + 5) rest

@[simp] theorem compileCallHStubsAuxA_length {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankBase exitPC : ℕ) :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      (compileCallHStubsAuxA regOf bankBase exitPC off sites).length = 5 * sites.length
  | _, [] => rfl
  | off, _ :: rest => by
      simp [compileCallHStubsAuxA, compileCallHStubA,
        compileCallHStubsAuxA_length regOf bankBase exitPC (off + 5) rest]
      omega

/-- Return-dispatch leaves for `relocCallUnit2A`. -/
@[expose] def callDispLeaves2A {r₀ r_A : ℕ} (regOf : Fin r₀ → Fin (linkRegs rChain r_A))
    (basePC : ℕ) (p : RAMProgram r₀) (qSites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)) :
    List (Fin (linkRegs rChain r_A) × ℕ) :=
  qSites.map fun (pc, _, _, _, outLen) => (regOf outLen, basePC + callOff2 p (pc + 1))

/-- Complete bank-relocated phase unit over arbitrary low-`fA` register embedding `regOf` and
bank-base register `bankReg`. -/
@[expose] def relocCallUnit2A {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    RAMProgram (linkRegs rChain r_A) :=
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves2A regOf basePC p qSites
  (((compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p 0 0 p ++
      compileCallQStubsAuxA regOf bankBase bankSize qCallPC qStubsBase 0 qSites) ++
    compileCallHStubsAuxA regOf bankBase exitPC hStubsBase hSites) ++
    binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves)

/-- Static length of `relocCallUnit2A` (independent of `regOf`, `bankReg`, `bankBase`, `bankSize`,
`basePC`, `qCallPC`, `exitPC`, `faultPC`). -/
@[expose] def relocCallUnit2ALen {r₀ : ℕ} (p : RAMProgram r₀) : ℕ :=
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  (p.map callInstrLen2).sum + 1 + 11 * qSites.length + 5 * hSites.length +
    (binTreeAux (r := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      (advDispFuel qSites.length) 0 0 (qSites.map fun _ => (⟨0, by decide⟩, 0))).length

private theorem binTreeAux_length_cross {r₁ r₂ : ℕ}
    (ret₁ tmp₁ val₁ : Fin r₁) (ret₂ tmp₂ val₂ : Fin r₂) :
    ∀ (fuel idx₁ base₁ idx₂ base₂ : ℕ) (ls₁ : List (Fin r₁ × ℕ)) (ls₂ : List (Fin r₂ × ℕ)),
      ls₁.length = ls₂.length →
      (binTreeAux ret₁ tmp₁ val₁ fuel idx₁ base₁ ls₁).length =
        (binTreeAux ret₂ tmp₂ val₂ fuel idx₂ base₂ ls₂).length
  | 0, _, _, _, _, [], [], _ => rfl
  | 0, _, _, _, _, [_], [_], _ => rfl
  | 0, _, _, _, _, _ :: _ :: _, _ :: _ :: _, _ => rfl
  | _ + 1, _, _, _, _, [], [], _ => rfl
  | _ + 1, _, _, _, _, [_], [_], _ => rfl
  | fuel + 1, idx₁, base₁, idx₂, base₂, a₁ :: b₁ :: t₁, a₂ :: b₂ :: t₂, hLen => by
      simp only [List.length_cons] at hLen
      have hLen' : (a₁ :: b₁ :: t₁).length = (a₂ :: b₂ :: t₂).length := by simp; omega
      let m := (a₁ :: b₁ :: t₁).length / 2
      have ihR := binTreeAux_length_cross ret₁ tmp₁ val₁ ret₂ tmp₂ val₂ fuel
        (idx₁ + m) (base₁ + 2) (idx₂ + m) (base₂ + 2)
        ((a₁ :: b₁ :: t₁).drop m) ((a₂ :: b₂ :: t₂).drop m) (by simp [m, hLen'])
      have ihL := binTreeAux_length_cross ret₁ tmp₁ val₁ ret₂ tmp₂ val₂ fuel
        idx₁ (base₁ + 2 + (binTreeAux ret₁ tmp₁ val₁ fuel (idx₁ + m) (base₁ + 2) ((a₁ :: b₁ :: t₁).drop m)).length)
        idx₂ (base₂ + 2 + (binTreeAux ret₂ tmp₂ val₂ fuel (idx₂ + m) (base₂ + 2) ((a₂ :: b₂ :: t₂).drop m)).length)
        ((a₁ :: b₁ :: t₁).take m) ((a₂ :: b₂ :: t₂).take m) (by simp [m, hLen'])
      change (binTreeAux ret₁ tmp₁ val₁ (fuel + 1) idx₁ base₁ (a₁ :: b₁ :: t₁)).length =
        (binTreeAux ret₂ tmp₂ val₂ (fuel + 1) idx₂ base₂ (a₂ :: b₂ :: t₂)).length
      rcases a₁ with ⟨r₁', p₁'⟩; rcases a₂ with ⟨r₂', p₂'⟩
      dsimp only [binTreeAux]
      simp only [List.length_append, List.length_cons, List.length_nil]
      have hm₁ : (t₁.length + 1 + 1) / 2 = m := rfl
      have hm₂ : (t₂.length + 1 + 1) / 2 = m := by dsimp [m]; omega
      simp only [hm₁, hm₂]
      omega
  | _, _, _, _, _, [], _ :: _, hLen => by simp at hLen
  | _, _, _, _, _, _ :: _, [], hLen => by simp at hLen
  | _, _, _, _, _, [_], _ :: _ :: _, hLen => by simp at hLen
  | _, _, _, _, _, _ :: _ :: _, [_], hLen => by simp at hLen

@[simp] theorem relocCallUnit2A_length {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length =
      relocCallUnit2ALen p := by
  dsimp only [relocCallUnit2A, relocCallUnit2ALen]
  simp only [List.length_append, compileCallBodyAux2A_length, compileCallQStubsAuxA_length,
    compileCallHStubsAuxA_length]
  have hBT := binTreeAux_length_cross (r₁ := linkRegs rChain r_A) (r₂ := 3)
    regRetIdx regTmp1 regOutLen ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (advDispFuel (advQuerySitesAux 0 p).length)
    0 (basePC + (p.map callInstrLen2).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length)
    0 0
    (callDispLeaves2A regOf basePC p (advQuerySitesAux 0 p))
    ((advQuerySitesAux 0 p).map fun _ => (⟨0, by decide⟩, 0))
    (by simp [callDispLeaves2A])
  omega

private theorem advQuerySitesAux_len_le_c {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advQuerySitesAux]
  | pc, x :: rest => by
      have ih := advQuerySitesAux_len_le_c (pc + 1) rest
      cases x <;> simp [advQuerySitesAux] <;> omega

private theorem advHaltSitesAux_len_le_c {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advHaltSitesAux]
  | pc, x :: rest => by
      have ih := advHaltSitesAux_len_le_c (pc + 1) rest
      cases x <;> simp [advHaltSitesAux] <;> omega

theorem relocCallUnit2ALen_le_linear {r₀ : ℕ} (p : RAMProgram r₀) :
    relocCallUnit2ALen p ≤ 24 * p.length + 2 := by
  dsimp only [relocCallUnit2ALen]
  have hSum := sum_callInstrLen2_le p
  have hQ := advQuerySitesAux_len_le_c 0 p
  have hH := advHaltSitesAux_len_le_c 0 p
  have hbt := binTreeAux_length_le (r := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (advDispFuel (advQuerySitesAux 0 p).length) 0 0
    ((advQuerySitesAux 0 p).map fun _ => (⟨0, by decide⟩, 0))
  simp only [List.length_map] at hbt
  omega

theorem relocCallDispPC2_boundsA {r₀ : ℕ} (basePC : ℕ) (p : RAMProgram r₀) :
    basePC ≤ relocCallDispPC2 basePC p ∧
      relocCallDispPC2 basePC p ≤ basePC + relocCallUnit2ALen p := by
  dsimp only [relocCallDispPC2, relocCallUnit2ALen]
  omega

theorem relocCallUnit2A_progAllowed {r₀ r_A : ℕ} {tgtOK : ℕ → Prop}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (hRegP : ∀ i : Fin r₀, isProtectedCapReg (regOf i) = false)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hQCall : tgtOK qCallPC) (hExit : tgtOK exitPC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p) := by
  have p10 : isProtectedCapReg (regAPtr   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p12 : isProtectedCapReg (regAOut   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p13 : isProtectedCapReg (regRetIdx (r_R := rChain) (r_A := r_A)) = false := rfl
  have p16 : isProtectedCapReg (regTmp1   (r_R := rChain) (r_A := r_A)) = false := rfl
  have hBody : ∀ (qS hS qO hO : ℕ) (xs : List (RAMInstr r₀)),
      basePC ≤ qS → basePC ≤ hS →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (compileCallBodyAux2A regOf bankReg basePC qS hS faultPC p qO hO xs) := by
    intro qS hS qO hO xs hqS hhS
    induction xs generalizing qO hO with
    | nil => simp [compileCallBodyAux2A, ProgAllowed, InstrAllowed, hFault]
    | cons instr rest ih =>
        refine progAllowed_append ?_ (ih _ _)
        cases instr with
        | const d v => simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hRegP d]
        | copy d s => simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hRegP d]
        | bin op d j₁ j₂ => simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hRegP d]
        | load d a => simp [compileCallInstr2A, ProgAllowed, InstrAllowed, p16, hRegP d]
        | store a s => simp [compileCallInstr2A, ProgAllowed, InstrAllowed, p16]
        | jump t =>
            have hT : tgtOK (if t < p.length then basePC + callOff2 p t else faultPC) := by
              split_ifs; exact hGe _ (by omega); exact hFault
            simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hT]
        | branch cnd t =>
            have hT : tgtOK (if t < p.length then basePC + callOff2 p t else faultPC) := by
              split_ifs; exact hGe _ (by omega); exact hFault
            simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hT]
        | rand d s => simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hRegP d]
        | «macro» _ _ _ _ _ => simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hFault]
        | query _ _ _ _ =>
            have hT := hGe (qS + 11 * qO) (by omega)
            simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hT]
        | halt _ _ =>
            have hT := hGe (hS + 5 * hO) (by omega)
            simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hT]
  have hQStubs : ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      basePC ≤ off →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites) := by
    intro off k₀ sites hoff
    induction sites generalizing off k₀ with
    | nil => exact progAllowed_nil _ _
    | cons site rest ih =>
        refine progAllowed_append ?_ (ih (off + 11) (k₀ + 1) (by omega))
        rcases site with ⟨_, ptr, len, outR, _⟩
        have t4 := hGe (off + 4) (by omega)
        have t8 := hGe (off + 8) (by omega)
        have t9 := hGe (off + 9) (by omega)
        simp [compileCallQStubA, ProgAllowed, InstrAllowed, p10, p11, p12, p13, p16,
          t4, t8, t9, hQCall]
  have hHStubs : ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      basePC ≤ off →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (compileCallHStubsAuxA regOf bankBase exitPC off sites) := by
    intro off sites hoff
    induction sites generalizing off with
    | nil => exact progAllowed_nil _ _
    | cons site rest ih =>
        refine progAllowed_append ?_ (ih (off + 5) (by omega))
        rcases site with ⟨_, ptr, len⟩
        have t4 := hGe (off + 4) (by omega)
        simp [compileCallHStubA, ProgAllowed, InstrAllowed, p10, p11, t4, hExit]
  dsimp only [relocCallUnit2A]
  refine progAllowed_append
    (progAllowed_append
      (progAllowed_append
        (hBody _ _ 0 0 p (by omega) (by omega))
        (hQStubs _ 0 _ (by omega)))
      (hHStubs _ _ (by omega)))
    (binTreeAux_progAllowed regRetIdx regTmp1 regOutLen (by simp [p16]) _ 0 _ _
      (fun l hl => by
        rcases List.mem_map.1 hl with ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩
        exact ⟨by simp [hRegP outLen], hGe _ (by dsimp only; omega)⟩)
      (fun t ht => hGe t (by omega)))

/-! ### Exact `relocPhaseBitsTight` Description-Bit Bound for `relocCallUnit2A` -/

/-- Exact site-aware `< immCapC` description-bit bound for `relocCallUnit2A`, matching
`RelocTight.relocPhaseBitsTight p` verbatim. -/
theorem relocCallUnit2A_instrSum_le_sites_immCapC {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (regOf i) = true)
    (hBankReg : RegSmall bankReg = true)
    (hBank : bankBase < immCapC) (hBankSz : bankSize < immCapC)
    (hEnd : basePC + relocCallUnit2ALen p < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC) :
    ((relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤
      relocPhaseBitsTight p := by
  have hPC : ∀ v, v < immCapC → natFieldBits v ≤ 392 := fun v hv => by
    unfold immCapC at hv; exact le_trans (natFieldBits_le_of_lt_pow hv) (by decide)
  have hBankB := hPC _ hBank; have hBankSzB := hPC _ hBankSz
  have hQCB := hPC _ hQC; have hExB := hPC _ hEx; have hFlB := hPC _ hFl
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves2A regOf basePC p qSites
  have hLenEq : (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).length =
      ((p.map callInstrLen2).sum + 1) + 11 * qSites.length + 5 * hSites.length +
        (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves).length := by
    simp [relocCallUnit2A, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves]; omega
  rw [← relocCallUnit2A_length regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p,
    hLenEq] at hEnd
  have hAP : natFieldBits (regAPtr   (r_R := rChain) (r_A := r_A)).val ≤ 26 := natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hAL : natFieldBits (regALen   (r_R := rChain) (r_A := r_A)).val ≤ 26 := natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hAO : natFieldBits (regAOut   (r_R := rChain) (r_A := r_A)).val ≤ 26 := natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hRT : natFieldBits (regRetIdx (r_R := rChain) (r_A := r_A)).val ≤ 26 := natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hT1 : natFieldBits (regTmp1   (r_R := rChain) (r_A := r_A)).val ≤ 26 := natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hZ  : natFieldBits (regZero   (r_R := rChain) (r_A := r_A)).val ≤ 26 := natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hBk := natFieldBits_of_regSmall hBankReg
  have hRegB : ∀ i : Fin r₀, natFieldBits (regOf i).val ≤ 26 := fun i => natFieldBits_of_regSmall (hReg i)
  have hBody : ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      qStubsBase + 11 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ hStubsBase →
      hStubsBase + 5 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ dispBase →
      ((compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p qOrd hOrd xs).map
          ramInstrBits).sum ≤ (xs.map ramInstrBits).sum + 443 * xs.length + 396 := by
    intro qOrd hOrd xs
    induction xs generalizing qOrd hOrd with
    | nil => intro _ _; simp only [compileCallBodyAux2A, List.map, List.sum_cons, List.sum_nil,
        List.length_nil, Nat.mul_zero, ramInstrBits]; omega
    | cons instr rest ih =>
        intro hQB hHB
        have hSafeB : ∀ t, natFieldBits (if t < p.length then basePC + callOff2 p t else faultPC) ≤ 392 := by
          intro t; split_ifs with ht
          · have := callOff2_le_sum p t; exact hPC _ (by omega)
          · exact hFlB
        have h6 := ramInstrBits_ge_six instr
        let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
        let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
        have ih' := ih qOrd' hOrd'
          (by have := advQuerySitesAux_len_shift (0 + 1) 0 rest
              cases instr <;> simp only [qOrd', advQuerySitesAux, List.length_cons] at hQB ⊢ <;> omega)
          (by have := advHaltSitesAux_len_shift (0 + 1) 0 rest
              cases instr <;> simp only [hOrd', advHaltSitesAux, List.length_cons] at hHB ⊢ <;> omega)
        have hIns : ((compileCallInstr2A regOf bankReg basePC qStubsBase hStubsBase faultPC p
            qOrd hOrd instr).map ramInstrBits).sum ≤ ramInstrBits instr + 443 := by
          cases instr with
          | const d _ => have := hRegB d; simp only [compileCallInstr2A, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | copy d s | load d s | store d s | rand d s =>
              have := hRegB d; have := hRegB s
              simp only [compileCallInstr2A, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | bin _ d j₁ j₂ =>
              have := hRegB d; have := hRegB j₁; have := hRegB j₂
              simp only [compileCallInstr2A, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | jump t =>
              have := hSafeB t; simp only [compileCallInstr2A, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | branch cnd t =>
              have := hSafeB t
              cases cnd with
              | eq i j | lt i j =>
                  have := hRegB i; have := hRegB j
                  simp only [compileCallInstr2A, mapCond, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | «macro» _ _ _ _ _ =>
              simp only [compileCallInstr2A, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | query _ _ _ _ =>
              simp only [advQuerySitesAux, advQuerySitesAux_len_shift 1 0 rest, List.length_cons] at hQB
              have := hPC (qStubsBase + 11 * qOrd) (by omega)
              simp only [compileCallInstr2A, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
          | halt _ _ =>
              simp only [advHaltSitesAux, advHaltSitesAux_len_shift 1 0 rest, List.length_cons] at hHB
              have := hPC (hStubsBase + 5 * hOrd) (by omega)
              simp only [compileCallInstr2A, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; omega
        simp only [compileCallBodyAux2A, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.length_cons, Nat.mul_succ]
        cases instr <;> (dsimp only [qOrd', hOrd'] at ih' ⊢; omega)
  have hQStubs : ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      off + 11 * sites.length ≤ immCapC → k₀ + sites.length ≤ immCapC →
      ((compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites).map ramInstrBits).sum ≤
        3606 * sites.length := by
    intro off k₀ sites
    induction sites generalizing off k₀ with
    | nil => intro _ _; simp [compileCallQStubsAuxA]
    | cons site rest ih =>
        intro hO hK; rcases site with ⟨_, ptr, len, outR, _⟩; simp only [List.length_cons] at hO hK
        have := hRegB ptr; have := hRegB len; have := hRegB outR
        have := hPC (off + 4) (by omega); have := hPC (off + 8) (by omega)
        have := hPC (off + 9) (by omega); have := hPC k₀ (by omega)
        have hT := ih (off + 11) (k₀ + 1) (by omega) (by omega)
        simp only [compileCallQStubsAuxA, compileCallQStubA, List.map_append, List.sum_append,
          List.map, List.sum_cons, List.sum_nil, List.length_cons, Nat.mul_succ, ramInstrBits] at hT ⊢
        omega
  have hHStubs : ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      off + 5 * sites.length ≤ immCapC →
      ((compileCallHStubsAuxA regOf bankBase exitPC off sites).map ramInstrBits).sum ≤
        1409 * sites.length := by
    intro off sites
    induction sites generalizing off with
    | nil => intro _; simp [compileCallHStubsAuxA]
    | cons site rest ih =>
        intro hO; rcases site with ⟨_, ptr, len⟩; simp only [List.length_cons] at hO
        have := hRegB ptr; have := hRegB len; have := hPC (off + 4) (by omega)
        have hT := ih (off + 5) (by omega)
        simp only [compileCallHStubsAuxA, compileCallHStubA, List.map_append, List.sum_append,
          List.map, List.sum_cons, List.sum_nil, List.length_cons, Nat.mul_succ, ramInstrBits] at hT ⊢
        omega
  have hLeavesLen : leaves.length = qSites.length := by simp [leaves, callDispLeaves2A]
  have hLeavesOK : ∀ l ∈ leaves, RegSmall l.1 = true ∧ natFieldBits l.2 ≤ 392 := by
    intro l hl; rcases List.mem_map.1 hl with ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩
    have := callOff2_le_sum p (pc + 1); exact ⟨hReg outLen, hPC (basePC + callOff2 p (pc + 1)) (by omega)⟩
  have hBT := binTreeAux_instrSum_le_param regRetIdx regTmp1 regOutLen
    (regSmall_sys (k := 13) (by decide)) (regSmall_sys (k := 16) (by decide))
    (regSmall_sys (k := 15) (by decide)) 392 immCapC hPC (advDispFuel qSites.length) 0 dispBase
    leaves (by rw [hLeavesLen]; omega) (by omega) hLeavesOK
  rw [hLeavesLen] at hBT
  have hB0 := hBody 0 0 p (by simp [qStubsBase, hStubsBase, qSites])
    (by simp [hStubsBase, dispBase, hSites])
  have hQS := hQStubs qStubsBase 0 qSites (by omega) (by omega)
  have hHS := hHStubs hStubsBase hSites (by omega)
  have hSumLe : (p.map ramInstrBits).sum ≤ ramProgramBits p := by unfold ramProgramBits; omega
  dsimp only [relocCallUnit2A, relocPhaseBitsTight]
  simp only [List.map_append, List.sum_append]
  dsimp only [qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves] at hB0 hQS hHS hBT
  omega

/-! ### Execution Semantics (`relocCallUnit2A_exec_foldQB`) & 4-Counter `RAMPhaseHaltsFlat` -/

/-- 4-counter step-inductive halting certificate for a single phase `p₀` over `MPrim + G`:
tracks exact `(time, qPrim, qGame, wPrim)` across all short-answer branches, where `qPrim` counts
`false :: _` queries, `qGame` counts non-`false :: _` queries, and `wPrim` sums `c'.time - c.time - 1`
on `false :: _` queries. -/
@[expose] def ramRunHaltsFlat {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop) :
    ℕ → ℕ → ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _, _, _ => False
  | fuel + 1, qP, qG, wP, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' =>
            let isP : Bool :=
              match p[c.pc]? with
              | some (.query ptr len _ _) =>
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? == some false
              | _ => false
            let isQ : Bool :=
              match p[c.pc]? with
              | some (.query _ _ _ _) => true
              | _ => false
            let qP' := if isP then qP + 1 else qP
            let qG' := if isQ && !isP then qG + 1 else qG
            let wP' := if isP then wP + (c'.time - c.time - 1) else wP
            ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP' qG' wP' c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩ c'.time qP qG wP

/-- Phase-level counterpart of `ramRunHaltsFlat` starting at `(qP, qG, wP) = (0, 0, 0)`. -/
@[expose] def RAMPhaseHaltsFlat {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHaltsFlat spec w p T Q S ansBudget memOK post T 0 0 0 c₀

theorem ramRunHaltsFlat_to_at {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP qG wP c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK
        (fun out snap => ∃ t qP' qG' wP', post out snap t qP' qG' wP') fuel c
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, _, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsFlat_to_at h
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, _, _, _, _, h.2.2.2.2⟩⟩

theorem ramRunHaltsFlat_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hImp : ∀ o sn t qP qG wP, post₁ o sn t qP qG wP → post₂ o sn t qP qG wP) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post₁ fuel qP qG wP c →
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post₂ fuel qP qG wP c
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, _, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsFlat_mono hImp h
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hImp _ _ _ _ _ _ h.2.2.2.2⟩⟩

private theorem supportAnsAt_nonempty_f {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansBudget) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) :
    ∃ a, a ∈ supportAnsAt (spec := spec) ansBudget oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp [supportAnsAt]⟩
  | query_bind q mx ih =>
      rcases q with u | sq
      · obtain ⟨a, ha⟩ := ih ⟨0, Nat.succ_pos u⟩
        exact ⟨a, by
          change a ∈ ⋃ v : Fin (u + 1), supportAnsAt (spec := spec) ansBudget (mx v)
          exact Set.mem_iUnion.2 ⟨⟨0, Nat.succ_pos u⟩, ha⟩⟩
      · obtain ⟨r, hr⟩ := hNE sq
        obtain ⟨a, ha⟩ := ih r
        exact ⟨a, by
          unfold supportAnsAt
          rw [simulateQ_bind]
          refine (mem_support_bind_iff _ _ _).2 ⟨r, ?_, ha⟩
          simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image]
          exact ⟨⟨r, hr⟩, by simp, rfl⟩⟩

private theorem ramStepWithin_time_ge_f {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hMem : st ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    match st with
    | .next c' => c.time ≤ c'.time
    | .halt _ c' => c.time ≤ c'.time
    | .fault => True := by
  unfold ramStepWithin at hMem
  cases hp : p[c.pc]? with
  | none => simp [hp] at hMem; subst hMem; trivial
  | some instr =>
      rw [hp] at hMem; dsimp only at hMem
      split_ifs at hMem with hPre
      · rw [mem_support_bind_iff] at hMem
        obtain ⟨st₀, hst₀, hPost⟩ := hMem
        have hStepGe : match st₀ with | .next c₁ => c.time ≤ c₁.time | .halt _ c₁ => c.time ≤ c₁.time | .fault => True := by
          unfold ramStep at hst₀; rw [hp] at hst₀
          cases instr with
          | const d v => dsimp only at hst₀; split_ifs at hst₀ <;> (simp at hst₀; subst hst₀; simp)
          | copy d s => simp at hst₀; subst hst₀; simp
          | bin op d s₁ s₂ => dsimp only at hst₀; split_ifs at hst₀ <;> (simp at hst₀; subst hst₀; simp)
          | load d a => simp at hst₀; subst hst₀; simp
          | store a s => simp at hst₀; subst hst₀; simp
          | jump t => simp at hst₀; subst hst₀; simp
          | branch cnd t =>
              cases cnd <;> (simp at hst₀; subst hst₀; simp)
          | rand d s =>
              dsimp only at hst₀
              rw [mem_support_bind_iff] at hst₀
              obtain ⟨v, _, hv⟩ := hst₀
              split_ifs at hv <;> (simp at hv; subst hv; simp)
          | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hst₀; subst hst₀; trivial
          | halt ptr len =>
              dsimp only at hst₀; split_ifs at hst₀ <;> (simp at hst₀; subst hst₀; simp; try omega)
          | query ptr len outR outLen =>
              dsimp only at hst₀; split_ifs at hst₀
              · cases hD : BitCodec.decode (α := spec.Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                | none => rw [hD] at hst₀; simp at hst₀; subst hst₀; trivial
                | some qr =>
                    rw [hD] at hst₀; dsimp only at hst₀
                    rw [mem_support_bind_iff] at hst₀
                    obtain ⟨a, _, ha⟩ := hst₀
                    split_ifs at ha <;> (simp at ha; subst ha; simp; try omega)
              · simp at hst₀; subst hst₀; trivial
        cases st₀ with
        | fault => simp at hPost; subst hPost; trivial
        | next c₁ =>
            dsimp only at hPost
            split_ifs at hPost
            · simp at hPost; subst hPost; exact hStepGe
            · simp at hPost; subst hPost; trivial
        | halt o₁ c₁ =>
            dsimp only at hPost
            split_ifs at hPost
            · simp at hPost; subst hPost; exact hStepGe
            · simp at hPost; subst hPost; trivial
      · simp at hMem; subst hMem; trivial

theorem ramRunHaltsFlat_counters_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S T_b Q_Pb Q_Gb W_Pb : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hPostB : ∀ o sn tU qP' qG' wP', post o sn tU qP' qG' wP' →
      tU ≤ T_b ∧ qP' ≤ Q_Pb ∧ qG' ≤ Q_Gb ∧ wP' ≤ W_Pb) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP qG wP c →
      c.time ≤ T_b ∧ qP ≤ Q_Pb ∧ qG ≤ Q_Gb ∧ wP ≤ W_Pb
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, qP, qG, wP, c, ⟨_, _, _, _, _, hst⟩ => by
      obtain ⟨st, hMem⟩ := supportAnsAt_nonempty_f hNE
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)
      have hGe := ramStepWithin_time_ge_f (supportAnsAt_subset_support ansBudget _ hMem)
      have hNext := hst st hMem
      cases st with
      | fault => exact False.elim hNext
      | halt out c' =>
          have hB := hPostB _ _ _ _ _ _ hNext.2.2.2.2
          exact ⟨le_trans hGe hB.1, hB.2.1, hB.2.2.1, hB.2.2.2⟩
      | next c' =>
          have hIH := ramRunHaltsFlat_counters_le hNE hPostB hNext
          rcases hIH with ⟨h1, h2, h3, h4⟩
          split_ifs at h2 h3 h4 <;> exact ⟨le_trans hGe h1, by omega, by omega, by omega⟩

private theorem compileCallBodyAux2A_progAt {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p₀ : RAMProgram r₀)
    {p : RAMProgram (linkRegs rChain r_A)} :
    ∀ (off pc qOrd hOrd : ℕ) (xs : List (RAMInstr r₀))
      (_hP : ProgAt p off
        (compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ qOrd hOrd xs))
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
            (compileCallInstr2A regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ 0 0 instr)
  | _, _, _, _, [], _, _, hi => by simp at hi
  | off, pc, qOrd, hOrd, instr :: rest, hP, 0, _ => by
      obtain ⟨hHead, -⟩ := ProgAt.split_append hP
      dsimp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      cases instr with
      | query ptr len outR outLen =>
          exact ⟨0, Nat.zero_lt_succ _, by simpa [compileCallInstr2A] using hHead, by simp [advQuerySitesAux]⟩
      | halt ptr len =>
          exact ⟨0, Nat.zero_lt_succ _, by simpa [compileCallInstr2A] using hHead, by simp [advHaltSitesAux]⟩
      | _ => simpa [compileCallInstr2A] using hHead
  | off, pc, qOrd, hOrd, instr :: rest, hP, i + 1, hi => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hi' : i < rest.length := by simp at hi; omega
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      have hTail' : ProgAt p (off + callInstrLen2 instr)
          (compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ qOrd' hOrd' rest) := by
        rw [← compileCallInstr2A_length regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ qOrd hOrd instr]
        exact hTail
      have ih := compileCallBodyAux2A_progAt regOf bankReg basePC qStubsBase hStubsBase faultPC p₀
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
              exact ⟨k', hk', hPr, by simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
      | halt ptr len =>
          rw [hxi] at ih
          obtain ⟨m', hm', hPr, hSite⟩ := ih
          cases instr with
          | halt _ _ =>
              refine ⟨m' + 1, Nat.succ_lt_succ hm', ?_, ?_⟩
              · convert hPr using 3; dsimp [hOrd']; omega
              · simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite
          | _ =>
              exact ⟨m', hm', hPr, by simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
      | _ => rw [hxi] at ih; exact ih

private theorem compileCallQStubsAuxA_progAt {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankBase bankSize qCallPC : ℕ)
    {p : RAMProgram (linkRegs rChain r_A)} :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀))
      (_hP : ProgAt p off (compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites))
      (k : ℕ) (hk : k < sites.length),
      ProgAt p (off + 11 * k)
        (compileCallQStubA regOf bankBase bankSize qCallPC (off + 11 * k) (k₀ + k) sites[k])
  | _, _, [], _, _, hk => by simp at hk
  | off, k₀, _ :: _, hP, 0, _ => by
      obtain ⟨hHead, -⟩ := ProgAt.split_append hP; simpa using hHead
  | off, k₀, _ :: rest, hP, k + 1, hk => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hk' : k < rest.length := by simp at hk; omega
      have hSub := compileCallQStubsAuxA_progAt regOf bankBase bankSize qCallPC (off + 11) (k₀ + 1)
        rest (by simpa [compileCallQStubA] using hTail) k hk'
      have hOff : off + 11 + 11 * k = off + 11 * (k + 1) := by omega
      have hK : k₀ + 1 + k = k₀ + (k + 1) := by omega
      rw [hOff, hK] at hSub; exact hSub

private theorem compileCallHStubsAuxA_progAt {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankBase exitPC : ℕ)
    {p : RAMProgram (linkRegs rChain r_A)} :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀))
      (_hP : ProgAt p off (compileCallHStubsAuxA regOf bankBase exitPC off sites))
      (m : ℕ) (hm : m < sites.length),
      ProgAt p (off + 5 * m) (compileCallHStubA regOf bankBase exitPC (off + 5 * m) sites[m])
  | _, [], _, _, hm => by simp at hm
  | off, _ :: _, hP, 0, _ => by
      obtain ⟨hHead, -⟩ := ProgAt.split_append hP; simpa using hHead
  | off, _ :: rest, hP, m + 1, hm => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hm' : m < rest.length := by simp at hm; omega
      have hSub := compileCallHStubsAuxA_progAt regOf bankBase exitPC (off + 5)
        rest (by simpa [compileCallHStubA] using hTail) m hm'
      have hOff : off + 5 + 5 * m = off + 5 * (m + 1) := by omega
      rw [hOff] at hSub; exact hSub

/-- Execute `relocCallUnit2A`'s `binTreeAux` return dispatcher. -/
theorem relocCallDisp2A_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_A w maxTime : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hProg : ProgAt p basePC
      (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    {k pc_k : ℕ} {ptr len outR outLen : Fin r₀}
    (hk : k < (advQuerySitesAux 0 p₀).length)
    (hSite : (advQuerySitesAux 0 p₀)[k] = (pc_k, ptr, len, outR, outLen))
    (hFitsN : Fits w (advQuerySitesAux 0 p₀).length)
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = relocCallDispPC2 basePC p₀)
    (hRet : c.data.regs regRetIdx = k)
    (hTime : c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + callOff2 p₀ (pc_k + 1) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ∧
      c'.data.regs (regOf outLen) = c.data.regs regOutLen ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → rg ≠ regOf outLen → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨_, hTree0⟩ := ProgAt.split_append hProg
  let qSites := advQuerySitesAux 0 p₀
  let leaves := callDispLeaves2A regOf basePC p₀ qSites
  have hDispOff : basePC +
      (((compileCallBodyAux2A regOf bankReg basePC
            (basePC + (p₀.map callInstrLen2).sum + 1)
            (basePC + (p₀.map callInstrLen2).sum + 1 + 11 * qSites.length) faultPC p₀ 0 0 p₀ ++
          compileCallQStubsAuxA regOf bankBase bankSize qCallPC
            (basePC + (p₀.map callInstrLen2).sum + 1) 0 qSites) ++
        compileCallHStubsAuxA regOf bankBase exitPC
          (basePC + (p₀.map callInstrLen2).sum + 1 + 11 * qSites.length)
          (advHaltSitesAux 0 p₀))).length =
      relocCallDispPC2 basePC p₀ := by
    simp [relocCallDispPC2, qSites]; omega
  have hTree : ProgAt p (relocCallDispPC2 basePC p₀)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0
        (relocCallDispPC2 basePC p₀) leaves) := by
    simpa only [hDispOff, relocCallDispPC2, qSites, leaves] using hTree0
  have hLL : leaves.length = qSites.length := by simp [leaves, callDispLeaves2A]
  have hkL : k < leaves.length := hLL ▸ hk
  have hLeafEq : leaves[k]'hkL = (regOf outLen, basePC + callOff2 p₀ (pc_k + 1)) := by
    simp only [leaves, callDispLeaves2A, List.getElem_map]; rw [hSite]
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

private theorem exec_callStubPrefix {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_A w maxTime : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk)
    {bankBase bankSize off : ℕ} {ptr len : Fin r₀}
    (hPre : ProgAt p off [ .const regAPtr bankBase, .copy regALen (regOf len),
      .branch (.eq regALen regZero) (off + 4), .bin .add regAPtr regAPtr (regOf ptr) ])
    (hFitBase : Fits w bankBase) (hFitEnd : bankBase + bankSize ≤ 2 ^ w)
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = off) (hZero : c.data.regs regZero = 0)
    (hPtrLt : c.data.regs (regOf len) ≠ 0 → c.data.regs (regOf ptr) < bankSize)
    (hTime : c.time + 4 ≤ maxTime) :
    ∃ c₄ : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₄ ∧
      c₄.pc = off + 4 ∧ c₄.data.mem = c.data.mem ∧ c₄.queries = c.queries ∧
      c₄.touched = c.touched ∧ c₄.time ≤ c.time + 4 ∧
      c₄.data.regs regAPtr = (if c.data.regs (regOf len) = 0 then bankBase
                              else bankBase + c.data.regs (regOf ptr)) ∧
      c₄.data.regs regALen = c.data.regs (regOf len) ∧
      ∀ rg, rg ≠ regAPtr → rg ≠ regALen → c₄.data.regs rg = c.data.regs rg := by
  have neP : ∀ i, (regOf i).val ≠ 10 := fun i h => hNotSys i 10 (by decide) (Fin.ext h)
  have neL : ∀ i, (regOf i).val ≠ 11 := fun i h => hNotSys i 11 (by decide) (Fin.ext h)
  let b0 : RAMProgram (linkRegs rChain r_A) := [.const regAPtr bankBase, .copy regALen (regOf len)]
  have hP0 : ProgAt p off b0 := (ProgAt.split_append (s₁ := b0) hPre).1
  have d0 := straightCfgRun_dnq (w := w) (maxTime := maxTime) b0 c hP0 hpc (by dsimp [b0]; omega)
    ⟨hFitBase, trivial, trivial⟩
  set c₂ := straightCfgRun b0 c
  have hpc2 : c₂.pc = off + 2 := by simp [c₂, b0, straightCfgRun, straightCfgStep, hpc]
  have ht2 : c₂.time = c.time + 2 := by simp [c₂, b0, straightCfgRun, straightCfgStep]
  have hAL2 : c₂.data.regs regALen = c.data.regs (regOf len) := by
    dsimp [c₂, b0]; fsp_simp_regs; simp [neP]
  have hAP2 : c₂.data.regs regAPtr = bankBase := by dsimp [c₂, b0]; fsp_simp_regs
  have hZ2 : c₂.data.regs regZero = 0 := by dsimp [c₂, b0]; fsp_simp_regs; exact hZero
  have hFr2 : ∀ rg, rg ≠ regAPtr → rg ≠ regALen → c₂.data.regs rg = c.data.regs rg := fun rg n1 n2 =>
    straightCfgRun_reg_frame b0 c rg (by simp [b0, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, n1, n2])
  by_cases hLen0 : c.data.regs (regOf len) = 0
  · have d1 := dnq_branch_eq_true (w := w) (maxTime := maxTime) c₂
      (by rw [hpc2]; exact hPre 2 (by simp)) (by rw [hAL2, hZ2, hLen0]) (by omega)
    exact ⟨_, (d0.trans d1).ramExec_eq, rfl, rfl, rfl, rfl, by dsimp; omega,
      by simpa [hLen0] using hAP2, hAL2, hFr2⟩
  · have hP23 : ProgAt p (off + 2) [.branch (.eq regALen regZero) (off + 4), .bin .add regAPtr regAPtr (regOf ptr)] :=
      (ProgAt.split_append (s₁ := b0) hPre).2
    have hFitA : Fits w (bankBase + c.data.regs (regOf ptr)) := by have := hPtrLt hLen0; unfold Fits; omega
    have d1 := straightCfgRun_dnq (w := w) (maxTime := maxTime) _ c₂ hP23 hpc2 (by dsimp; omega)
      ⟨by dsimp [straightStepOK]; rw [hAL2, hZ2]; exact hLen0, by dsimp [straightStepOK, straightCfgStep]; rw [hAP2, hFr2 _ (hNotSys ptr 10 (by decide)) (hNotSys ptr 11 (by decide))]; exact hFitA, trivial⟩
    exact ⟨_, (d0.trans d1).ramExec_eq, by simp [straightCfgRun, straightCfgStep, hpc2], rfl, rfl, rfl,
      by simp [straightCfgRun, straightCfgStep, ht2],
      by simp [straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval, hAP2, hFr2 _ (hNotSys ptr 10 (by decide)) (hNotSys ptr 11 (by decide)), hLen0],
      by simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte]; exact hAL2,
      fun rg n1 n2 => by simp only [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne n1]; exact hFr2 rg n1 n2⟩

private theorem exec_callQStubA {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_A w maxTime : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk)
    {bankBase bankSize qCallPC off k : ℕ} {pc_k : ℕ} {ptr len outR outLen : Fin r₀}
    (hStub : ProgAt p off (compileCallQStubA regOf bankBase bankSize qCallPC off k
      (pc_k, ptr, len, outR, outLen)))
    (hFitBase : Fits w bankBase) (hFitSz : Fits w bankSize) (hFitEnd : bankBase + bankSize ≤ 2 ^ w)
    (hFitK : Fits w k) (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = off)
    (hZero : c.data.regs regZero = 0)
    (hPtrLt : c.data.regs (regOf len) ≠ 0 → c.data.regs (regOf ptr) < bankSize)
    (hTime : c.time + 10 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = qCallPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 10 ∧
      c'.data.regs regAPtr = (if c.data.regs (regOf len) = 0 then bankBase
                              else bankBase + c.data.regs (regOf ptr)) ∧
      c'.data.regs regALen = c.data.regs (regOf len) ∧
      c'.data.regs regAOut = (if c.data.regs (regOf outR) < bankSize
                              then bankBase + c.data.regs (regOf outR) else bankBase) ∧
      c'.data.regs regRetIdx = k ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  let pre : RAMProgram (linkRegs rChain r_A) :=
    [.const regAPtr bankBase, .copy regALen (regOf len),
     .branch (.eq regALen regZero) (off + 4), .bin .add regAPtr regAPtr (regOf ptr)]
  obtain ⟨hPre, hRest⟩ := ProgAt.split_append (s₁ := pre) (by simpa [pre, compileCallQStubA] using hStub)
  obtain ⟨c₄, e04, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    exec_callStubPrefix (spec := spec) (maxTime := maxTime) regOf hNotSys hPre hFitBase hFitEnd c hpc hZero hPtrLt (by omega)
  let mid : RAMProgram (linkRegs rChain r_A) := [.const regAOut bankBase, .const regTmp1 bankSize]
  have hMid : ProgAt p (off + 4) mid := (ProgAt.split_append (s₁ := mid) hRest).1
  have d46 := straightCfgRun_dnq (w := w) (maxTime := maxTime) mid c₄ hMid hpc4 (by dsimp [mid]; omega)
    ⟨hFitBase, hFitSz, trivial⟩
  set c₆ := straightCfgRun mid c₄
  have hpc6 : c₆.pc = off + 6 := by simp [c₆, mid, straightCfgRun, straightCfgStep, hpc4]
  have ht6 : c₆.time = c₄.time + 2 := by simp [c₆, mid, straightCfgRun, straightCfgStep]
  have hFr6 : ∀ rg, rg ≠ regAOut → rg ≠ regTmp1 → c₆.data.regs rg = c₄.data.regs rg := fun rg n1 n2 =>
    straightCfgRun_reg_frame mid c₄ rg (by simp [mid, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, n1, n2])
  have hOR6 : c₆.data.regs (regOf outR) = c.data.regs (regOf outR) :=
    (hFr6 _ (hNotSys outR 12 (by decide)) (hNotSys outR 16 (by decide))).trans
      (hFr4 _ (hNotSys outR 10 (by decide)) (hNotSys outR 11 (by decide)))
  have hT1_6 : c₆.data.regs regTmp1 = bankSize := by dsimp [c₆, mid]; fsp_simp_regs
  have hAO6 : c₆.data.regs regAOut = bankBase := by dsimp [c₆, mid]; fsp_simp_regs
  have hAt9 : ∃ c₉ : RAMCfg (linkRegs rChain r_A),
      DetNonQuery w p maxTime c₆ c₉ ∧ c₉.pc = off + 9 ∧ c₉.data.mem = c.data.mem ∧
      c₉.queries = c.queries ∧ c₉.touched = c.touched ∧ c₉.time ≤ c.time + 8 ∧
      c₉.data.regs regAOut = (if c.data.regs (regOf outR) < bankSize then bankBase + c.data.regs (regOf outR) else bankBase) ∧
      ∀ rg, rg ≠ regAOut → rg ≠ regTmp1 → c₉.data.regs rg = c₄.data.regs rg := by
    by_cases hOutLt : c.data.regs (regOf outR) < bankSize
    · have d6 := dnq_branch_lt_true (w := w) (maxTime := maxTime) c₆ (by rw [hpc6]; exact hStub 6 (by simp [compileCallQStubA]))
        (by rw [hOR6, hT1_6]; exact hOutLt) (by omega)
      have d8 := AutoFlatlinkStep.dnq_bin (w := w) (maxTime := maxTime)
        ⟨off + 8, c₆.data, c₆.time + 1, c₆.queries, c₆.touched⟩
        (v := bankBase + c.data.regs (regOf outR)) (hStub 8 (by simp [compileCallQStubA]))
        (by dsimp [RAMBinOp.eval]; rw [hAO6, hOR6]) (by unfold Fits; omega) (by dsimp; omega)
      exact ⟨_, d6.trans d8, rfl, hmem4, hq4, htc4, by dsimp; omega, by simp [RAMData.set, hOutLt],
        fun rg n1 n2 => by simp [RAMData.set, Function.update_of_ne n1, hFr6 rg n1 n2]⟩
    · have d6 := dnq_branch_lt_false (w := w) (maxTime := maxTime) c₆ (by rw [hpc6]; exact hStub 6 (by simp [compileCallQStubA]))
        (by rw [hOR6, hT1_6]; exact hOutLt) (by omega)
      have d7 := dnq_jump (w := w) (maxTime := maxTime)
        ⟨c₆.pc + 1, c₆.data, c₆.time + 1, c₆.queries, c₆.touched⟩
        (by rw [show c₆.pc + 1 = off + 7 by omega]; exact hStub 7 (by simp [compileCallQStubA])) (by dsimp; omega)
      exact ⟨_, d6.trans d7, rfl, hmem4, hq4, htc4, by dsimp; omega, by simpa [hOutLt] using hAO6, hFr6⟩
  obtain ⟨c₉, d69, hpc9, hmem9, hq9, htc9, ht9, hAO9, hFr9⟩ := hAt9
  have hEnd : ProgAt p (off + 9) ([.const regRetIdx k] ++ [.jump qCallPC]) := fun i hi => by
    have hS := hStub (9 + i) (by simp [compileCallQStubA] at hi ⊢; omega)
    rcases i with _ | _ | i
    · simpa [compileCallQStubA, Nat.add_assoc] using hS
    · simpa [compileCallQStubA, Nat.add_assoc] using hS
    · simp at hi
  have d9 := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.const regRetIdx k] c₉ hEnd hpc9 (by simp; omega) ⟨hFitK, trivial⟩
  refine ⟨_, e04.trans (d46.trans (d69.trans d9)).ramExec_eq, rfl, hmem9, hq9, htc9, by simp [straightCfgRun, straightCfgStep]; omega,
    by simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte]
       rw [hFr9 regAPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)), hAP4],
    by simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte]
       rw [hFr9 regALen (sysReg_ne (by decide)) (sysReg_ne (by decide)), hAL4],
    by simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte]; exact hAO9,
    by dsimp; fsp_simp_regs, fun rg hrg => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
  rcases hrg with ⟨nAP, nAL, nAO, nRT, nT1⟩
  simp only [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne nRT]
  rw [hFr9 rg nAO nT1, hFr4 rg nAP nAL]

private theorem exec_callHStubA {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_A w maxTime : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk)
    {bankBase bankSize exitPC off : ℕ} {pc_m : ℕ} {ptr len : Fin r₀}
    (hStub : ProgAt p off (compileCallHStubA regOf bankBase exitPC off (pc_m, ptr, len)))
    (hFitBase : Fits w bankBase) (hFitEnd : bankBase + bankSize ≤ 2 ^ w)
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = off) (hZero : c.data.regs regZero = 0)
    (hPtrLt : c.data.regs (regOf len) ≠ 0 → c.data.regs (regOf ptr) < bankSize)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = exitPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 5 ∧
      c'.data.regs regAPtr = (if c.data.regs (regOf len) = 0 then bankBase
                              else bankBase + c.data.regs (regOf ptr)) ∧
      c'.data.regs regALen = c.data.regs (regOf len) ∧
      ∀ rg : Fin (linkRegs rChain r_A), rg ≠ regAPtr → rg ≠ regALen →
        c'.data.regs rg = c.data.regs rg := by
  let pre : RAMProgram (linkRegs rChain r_A) :=
    [.const regAPtr bankBase, .copy regALen (regOf len),
     .branch (.eq regALen regZero) (off + 4), .bin .add regAPtr regAPtr (regOf ptr)]
  obtain ⟨hPre, hJ⟩ := ProgAt.split_append (s₁ := pre) (by simpa [pre, compileCallHStubA] using hStub)
  obtain ⟨c₄, e04, hpc4, hmem4, hq4, htc4, ht4, hAP4, hAL4, hFr4⟩ :=
    exec_callStubPrefix (spec := spec) (maxTime := maxTime) regOf hNotSys hPre hFitBase hFitEnd c hpc hZero hPtrLt (by omega)
  have d4 := dnq_jump (w := w) (maxTime := maxTime) c₄ (by rw [hpc4]; exact hJ 0 (by simp)) (by omega)
  exact ⟨_, e04.trans d4.ramExec_eq, rfl, hmem4, hq4, htc4, by dsimp; omega, hAP4, hAL4, hFr4⟩

private theorem mem_supportAnsAt_pure_f {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (x : α) :
    x ∈ supportAnsAt (spec := spec) ansBudget (pure x) := by
  simp [supportAnsAt]

private theorem mem_supportAnsAt_inl_f {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type}
    (n : ℕ) (k : Fin (n + 1) → OracleComp (unifSpec + spec) α) (v : Fin (n + 1)) {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) ansBudget (k v)) :
    x ∈ supportAnsAt (spec := spec) ansBudget
      ((OracleSpec.query (spec := unifSpec + spec) (.inl n) :
        OracleComp (unifSpec + spec) (Fin (n + 1))) >>= k) := by
  unfold supportAnsAt at hx ⊢
  rw [simulateQ_bind, mem_support_bind_iff]
  exact ⟨v, by simp [restrictAnsAt], hx⟩

private theorem mem_supportAnsAt_inr_f {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type}
    (q : spec.Domain) (k : spec.Range q → OracleComp (unifSpec + spec) α)
    (a : spec.Range q) (hSh : ShortAnsAt spec ansBudget q a) {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) ansBudget (k a)) :
    x ∈ supportAnsAt (spec := spec) ansBudget
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= k) := by
  unfold supportAnsAt at hx ⊢
  rw [simulateQ_bind, mem_support_bind_iff]
  refine ⟨a, ?_, hx⟩
  simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image]
  exact ⟨⟨a, hSh⟩, by simp, rfl⟩

private def evalCondF {r₀ : ℕ} (cnd : RAMCond r₀) (regs : Fin r₀ → ℕ) : Bool :=
  match cnd with
  | .eq i j => decide (regs i = regs j)
  | .lt i j => decide (regs i < regs j)

/-- Single-step classification outcome for `relocCallUnit2A` over `ramRunHaltsFlat`,
shared by `relocCallUnit2A_exec_foldQB` and `FlatSessionPrologueCli1B.relocCallUnit2A_exec_cliStage1`. -/
inductive RelocCall2AStepOutcome {ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ}
    {r₀ r_A : ℕ} (regOf : Fin r₀ → Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC : ℕ) (p₀ : RAMProgram r₀)
    (w T₀ Q₀ Sp₀ maxTime f qP qG wP : ℕ)
    (qBufOK : ℕ → List Bool → Prop)
    (post₀ : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop)
    (p : RAMProgram (linkRegs rChain r_A))
    (c₀ : RAMCfg r₀) (c_L : RAMCfg (linkRegs rChain r_A)) : Prop where
  | detStep (c₀' : RAMCfg r₀) (c_L' : RAMCfg (linkRegs rChain r_A))
      (hNoQ : ∀ a b c d, p₀[c₀.pc]? ≠ some (.query a b c d))
      (hSW : ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀'))
      (hFits' : RAMDataFits w c₀'.data)
      (hTime0 : c₀'.time = c₀.time + 1)
      (hH' : ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
        (fun s => ∀ x ∈ s, x < bankSize) post₀ f qP qG wP c₀')
      (hC' : ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ (ansBudgetSum bPrim ansG) f c₀')
      (hExL : ramExec (spec := spec_out) w p maxTime c_L = ramExec (spec := spec_out) w p maxTime c_L')
      (hpcL' : c_L'.pc = basePC + callOff2 p₀ c₀'.pc)
      (hRegs' : ∀ i : Fin r₀, c_L'.data.regs (regOf i) = c₀'.data.regs i)
      (hMem' : ∀ u < bankSize, c_L'.data.mem (bankBase + u) = c₀'.data.mem u)
      (htL' : c_L'.time ≤ c_L.time + 2)
      (hqL' : c_L'.queries = c_L.queries)
      (hTcL' : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize))
      (hFrR : ∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ regOf i) → c_L'.data.regs rg = c_L.data.regs rg)
      (hMemO : ∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c_L'.data.mem addr = c_L.data.mem addr) :
      RelocCall2AStepOutcome (Prim := Prim) (G := G) (spec_out := spec_out)
        (bPrim := bPrim) (ansG := ansG) regOf bankBase bankSize basePC qCallPC exitPC p₀
        w T₀ Q₀ Sp₀ maxTime f qP qG wP qBufOK post₀ p c₀ c_L
  | randStep (d s : Fin r₀) (c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀)
      (c_L_next : Fin (c₀.data.regs s + 1) → RAMCfg (linkRegs rChain r_A))
      (hNoQ : ∀ a b c d', p₀[c₀.pc]? ≠ some (.query a b c d'))
      (hSW : ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀ =
        ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + (Prim + G)) (Fin (c₀.data.regs s + 1))) >>=
          fun v => pure (.next (c₀_next v))))
      (hExL : ramExec (spec := spec_out) w p maxTime c_L =
        ((OracleSpec.query (spec := unifSpec + spec_out) (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + spec_out) (Fin (c₀.data.regs s + 1))) >>=
          fun v => ramExec (spec := spec_out) w p maxTime (c_L_next v)))
      (hBr : ∀ v : Fin (c₀.data.regs s + 1),
        RAMDataFits w (c₀_next v).data ∧
        (c₀_next v).time = c₀.time + 1 ∧
        ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
          (fun s => ∀ x ∈ s, x < bankSize) post₀ f qP qG wP (c₀_next v) ∧
        ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ (ansBudgetSum bPrim ansG) f (c₀_next v) ∧
        (c_L_next v).pc = basePC + callOff2 p₀ (c₀_next v).pc ∧
        (∀ i : Fin r₀, (c_L_next v).data.regs (regOf i) = (c₀_next v).data.regs i) ∧
        (∀ u < bankSize, (c_L_next v).data.mem (bankBase + u) = (c₀_next v).data.mem u) ∧
        (c_L_next v).time ≤ c_L.time + 2 ∧
        (c_L_next v).queries = c_L.queries ∧
        (c_L_next v).touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) ∧
        (∀ rg : Fin (linkRegs rChain r_A),
          rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ regOf i) →
          (c_L_next v).data.regs rg = c_L.data.regs rg) ∧
        (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
          (c_L_next v).data.mem addr = c_L.data.mem addr)) :
      RelocCall2AStepOutcome (Prim := Prim) (G := G) (spec_out := spec_out)
        (bPrim := bPrim) (ansG := ansG) regOf bankBase bankSize basePC qCallPC exitPC p₀
        w T₀ Q₀ Sp₀ maxTime f qP qG wP qBufOK post₀ p c₀ c_L
  | haltSite (ptr len : Fin r₀) (outBits : List Bool) (c₀' : RAMCfg r₀)
      (c_ex : RAMCfg (linkRegs rChain r_A))
      (hp0 : p₀[c₀.pc]? = some (.halt ptr len))
      (hSW : ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀'))
      (hFits' : RAMDataFits w c₀'.data)
      (hPost : post₀ outBits ⟨c₀'.data, c₀'.touched⟩ (c₀.time + 1 + wordsFor w outBits.length) qP qG wP)
      (hExL : ramExec (spec := spec_out) w p maxTime c_L = ramExec (spec := spec_out) w p maxTime c_ex)
      (hpcE : c_ex.pc = exitPC)
      (hALE : c_ex.data.regs regALen = outBits.length)
      (hAP_lo : bankBase ≤ c_ex.data.regs regAPtr)
      (hAP_hi : c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ bankBase + bankSize)
      (hUnpE : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits)
      (hRegsE : ∀ i : Fin r₀, c_ex.data.regs (regOf i) = c₀'.data.regs i)
      (hMemE : ∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀'.data.mem u)
      (htE : c_ex.time ≤ c_L.time + 6)
      (hqE : c_ex.queries = c_L.queries)
      (htcE : c_ex.touched = c_L.touched)
      (hmemEq : c_ex.data.mem = c_L.data.mem)
      (hFrE : ∀ rg : Fin (linkRegs rChain r_A), rg ≠ regAPtr → rg ≠ regALen →
        c_ex.data.regs rg = c_L.data.regs rg) :
      RelocCall2AStepOutcome (Prim := Prim) (G := G) (spec_out := spec_out)
        (bPrim := bPrim) (ansG := ansG) regOf bankBase bankSize basePC qCallPC exitPC p₀
        w T₀ Q₀ Sp₀ maxTime f qP qG wP qBufOK post₀ p c₀ c_L
  | querySite (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
      (qSum : (Prim + G).Domain) (rem : List Bool) (c_q : RAMCfg (linkRegs rChain r_A))
      (hp0 : p₀[c₀.pc]? = some (.query ptr len outR outLen))
      (hSite : (advQuerySitesAux 0 p₀)[k]'hk = (c₀.pc, ptr, len, outR, outLen))
      (hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀)
      (hQA : c₀.queries + 1 ≤ Q₀)
      (hFitQ : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
      (hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize)
      (hDec : BitCodec.decode (α := (Prim + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (qSum, rem))
      (hQBuf : qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)))
      (hQHead : (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? =
        some qSum.isRight)
      (hSimStep : simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
          (ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
            (.inr qSum) :
          OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
            { a : (Prim + G).Range qSum // ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) qSum a }) >>=
          fun ans => pure (.next
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen
                  (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q')).length,
                writeWords c₀.data.mem (c₀.data.regs outR)
                  (packBits w (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q')))⟩
              time := c₀.time + 1 + wordsFor w (c₀.data.regs len) +
                (packBits w (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q'))).length
              queries := c₀.queries + 1
              touched := c₀.touched ∪
                Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR +
                  (packBits w (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q'))).length) })))
      (hAnsProps : ∀ (a : (Prim + G).Range qSum),
        ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) qSum a →
        let bits := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits
        let c₀' : RAMCfg r₀ :=
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length,
              writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
        Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) ∧ c₀'.time ≤ T₀ ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
        ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
          (fun s => ∀ x ∈ s, x < bankSize) post₀ f
          (if (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false then qP + 1 else qP)
          (if !((unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false) then qG + 1 else qG)
          (if (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false then wP + (wordsFor w (c₀.data.regs len) + ws.length) else wP)
          c₀' ∧
        ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ (ansBudgetSum bPrim ansG) f c₀')
      (hExL : ramExec (spec := spec_out) w p maxTime c_L = ramExec (spec := spec_out) w p maxTime c_q)
      (hpcQ : c_q.pc = qCallPC)
      (hZ_q : c_q.data.regs regZero = 0)
      (hALQ : c_q.data.regs regALen = c₀.data.regs len)
      (hAP_lo : bankBase ≤ c_q.data.regs regAPtr)
      (hAP_hi : c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize)
      (hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len))
      (hAOQ : c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then bankBase + c₀.data.regs outR else bankBase))
      (hRTQ : c_q.data.regs regRetIdx = k)
      (hRegsQ : ∀ i : Fin r₀, c_q.data.regs (regOf i) = c₀.data.regs i)
      (hMemQ : ∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u)
      (htQ : c_q.time ≤ c_L.time + 11)
      (hqQ : c_q.queries = c_L.queries)
      (htcQ : c_q.touched = c_L.touched)
      (hmemEq : c_q.data.mem = c_L.data.mem)
      (hFrQ : ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
        c_q.data.regs rg = c_L.data.regs rg) :
      RelocCall2AStepOutcome (Prim := Prim) (G := G) (spec_out := spec_out)
        (bPrim := bPrim) (ansG := ansG) regOf bankBase bankSize basePC qCallPC exitPC p₀
        w T₀ Q₀ Sp₀ maxTime f qP qG wP qBufOK post₀ p c₀ c_L

set_option maxHeartbeats 800000 in
/-- **Unified single-step classifier for `relocCallUnit2A` over `ramRunHaltsFlat`:**
handles all 11 `RAMInstr` constructors once for both `relocCallUnit2A_exec_foldQB` and
`FlatSessionPrologueCli1B.relocCallUnit2A_exec_cliStage1`. -/
theorem relocCall2A_step_classify {ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ}
    {r₀ r_A : ℕ}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (hInj : Function.Injective regOf)
    (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk)
    (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {w T₀ Q₀ Sp₀ maxTime f qP qG wP : ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    {post₀ : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop}
    {p : RAMProgram (linkRegs rChain r_A)}
    (hw : 1 ≤ w)
    (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hProg : ProgAt p basePC
      (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs rChain r_A)}
    (hFits0 : RAMDataFits w c₀.data)
    (hH : ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
      (fun s => ∀ x ∈ s, x < bankSize) post₀ (f + 1) qP qG wP c₀)
    (hCanon : ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ (ansBudgetSum bPrim ansG) (f + 1) c₀)
    (hpcL : c_L.pc = basePC + callOff2 p₀ c₀.pc)
    (hRegs : ∀ i : Fin r₀, c_L.data.regs (regOf i) = c₀.data.regs i)
    (hMem : ∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u)
    (hZ_L : c_L.data.regs regZero = 0)
    (hBk_L : c_L.data.regs bankReg = bankBase)
    (hTime12 : c_L.time + 12 ≤ maxTime) :
    RelocCall2AStepOutcome (Prim := Prim) (G := G) (spec_out := spec_out)
      (bPrim := bPrim) (ansG := ansG) regOf bankBase bankSize basePC qCallPC exitPC p₀
      w T₀ Q₀ Sp₀ maxTime f qP qG wP qBufOK post₀ p c₀ c_L := by
  have hw0 : 0 < w := by omega
  let qSites := advQuerySitesAux 0 p₀
  let hSites := advHaltSitesAux 0 p₀
  let qStubsBase := basePC + (p₀.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  obtain ⟨hPBodyQH, _⟩ := ProgAt.split_append hProg
  obtain ⟨hPBodyQ, hPHStubs0⟩ := ProgAt.split_append hPBodyQH
  obtain ⟨hPBody, hPQStubs0⟩ := ProgAt.split_append hPBodyQ
  have hPQStubs : ProgAt p qStubsBase
      (compileCallQStubsAuxA regOf bankBase bankSize qCallPC qStubsBase 0 qSites) := by
    simpa [qStubsBase, compileCallBodyAux2A_length, Nat.add_assoc] using hPQStubs0
  have hPHStubs : ProgAt p hStubsBase
      (compileCallHStubsAuxA regOf bankBase exitPC hStubsBase hSites) := by
    have hL : (compileCallBodyAux2A regOf bankReg basePC qStubsBase hStubsBase faultPC p₀ 0 0 p₀ ++
        compileCallQStubsAuxA regOf bankBase bankSize qCallPC qStubsBase 0 qSites).length =
        (p₀.map callInstrLen2).sum + 1 + 11 * qSites.length := by
      simp [compileCallBodyAux2A_length, compileCallQStubsAuxA_length]
    simpa [hL, hStubsBase, qStubsBase, Nat.add_assoc] using hPHStubs0
  obtain ⟨hT0, hQ0, hSp0, hMem0, hPreQ, hStep⟩ := hH
  have hNotFault : RAMStep.fault ∉ supportAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)
      (ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀) :=
    fun hf => hStep .fault hf
  have hpc0_lt : c₀.pc < p₀.length := by
    by_contra hGe
    have hNone : p₀[c₀.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
    apply hNotFault; unfold ramStepWithin; simp [hNone, supportAnsAt]
  have hp0_some : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hpc0_lt
  have hCallSucc : callOff2 p₀ (c₀.pc + 1) = callOff2 p₀ c₀.pc + callInstrLen2 p₀[c₀.pc] :=
    callOff2_succ p₀ hpc0_lt
  have hBodyAt := compileCallBodyAux2A_progAt regOf bankReg basePC qStubsBase hStubsBase faultPC
    p₀ basePC 0 0 0 p₀ hPBody c₀.pc hpc0_lt
  by_cases hDet : isDetRAMInstr p₀[c₀.pc] = true
  · have hCode : ProgAt p c_L.pc
        (relocDetCode regOf (some (regTmp1, bankReg)) p₀.length basePC faultPC (callOff2 p₀) p₀[c₀.pc]) := by
      rw [hpcL]
      cases hI : p₀[c₀.pc] with
      | branch cnd _ => rw [hI] at hBodyAt; cases cnd <;> exact hBodyAt
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
          rw [hI] at hBodyAt; exact hBodyAt
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
    have hLenEq : (relocDetCode regOf (some (regTmp1, bankReg)) p₀.length basePC faultPC
        (callOff2 p₀) p₀[c₀.pc]).length = callInstrLen2 p₀[c₀.pc] := by
      cases hI : p₀[c₀.pc] with
      | branch cnd _ => cases cnd <;> rfl
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ => rfl
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
    have hLenLe : (relocDetCode regOf (some (regTmp1, bankReg)) p₀.length basePC faultPC
        (callOff2 p₀) p₀[c₀.pc]).length ≤ 2 :=
      relocDetCode_length_le regOf (some (regTmp1, bankReg)) p₀.length basePC faultPC (callOff2 p₀) _ hDet
    have hNotQ : ∀ a b c d, p₀[c₀.pc]? ≠ some (.query a b c d) := fun a b c d h => by
      rw [hp0_some] at h; have hI := Option.some.inj h; rw [hI] at hDet; simp [isDetRAMInstr] at hDet
    have hStepNext : ∀ c', ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c') →
        ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
          (fun s => ∀ x ∈ s, x < bankSize) post₀ f qP qG wP c' := fun c' hS => by
      have hH' := hStep (.next c') (by rw [hS]; exact mem_supportAnsAt_pure_f _ _)
      dsimp only at hH'; rw [hp0_some] at hH'
      cases hI : p₀[c₀.pc] <;> simp [hI, isDetRAMInstr] at hDet hH' ⊢
      all_goals exact hH'
    obtain ⟨c₀', c_L', hSW, d0, dL, hpcL', hTimeL', hT0', _, hQL', hRegs', hFrR', hMem', hMemO', hTc'⟩ :=
      relocDetStep_dnq (G := Prim + G) (maxTime_L := maxTime) regOf hInj (some (regTmp1, bankReg)) (callOff2 p₀)
        hp0_some hDet hCode hpcL (by rw [hLenEq]; exact hCallSucc) hRegs hMem
        (fun _ hp => by cases hp; exact hBk_L)
        (fun _ i hp => by cases hp; exact hNotSys i 16 (by decide))
        (fun h => by cases h) hEndBank (by omega)
        (fun hF => hNotFault (by rw [hF]; exact mem_supportAnsAt_pure_f _ _))
        (fun c' hS => by
          have hH' := hStepNext c' hS
          cases f with
          | zero => exact False.elim hH'
          | succ _ => exact hH'.2.2.2.1)
        (fun c' hS => pc_lt_length_of_ramRunHaltsAt (Prim + G) (ramRunHaltsFlat_to_at (hStepNext c' hS)))
    have hH' := hStepNext c₀' hSW
    have hC' := hCanon.2 (.next c₀') (by rw [hSW]; exact mem_supportAnsAt_pure_f _ _)
    exact .detStep c₀' c_L' hNotQ hSW (d0.preserves_ramDataFits hFits0) hT0' hH' hC'
      (dL.ramExec_eq (spec := spec_out)) hpcL' hRegs' hMem' (by omega) hQL' hTc'
      (fun rg hnT hrg => hFrR' rg hrg (fun _ hp => by cases hp; exact hnT))
      (fun a ha => hMemO' a ha)
  cases hInstr : p₀[c₀.pc] with
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
      simp [hInstr, isDetRAMInstr] at hDet
  | rand d s =>
      rw [hInstr] at hBodyAt hp0_some hCallSucc
      have hpL : p[c_L.pc]? = some (.rand (regOf d) (regOf s)) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr2A])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp0_some, ramInstrPreCost, hNP, supportAnsAt]
      let c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀ := fun v =>
        { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 }
      have hRandEq : ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + (Prim + G)) (Fin (c₀.data.regs s + 1))) >>=
            fun v => if Fits w v.val then pure (.next (c₀_next v)) else pure .fault) := by
        unfold ramStepWithin ramStep
        simp only [hp0_some, ramInstrPreCost, hPre0, ↓reduceIte, bind_assoc]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        by_cases hF : Fits w v.val <;> simp [hF, hPre0, c₀_next]
      have hFitV : ∀ v : Fin (c₀.data.regs s + 1), Fits w v.val := by
        intro v; by_contra hNF; apply hStep .fault; rw [hRandEq]
        exact mem_supportAnsAt_inl_f (c₀.data.regs s) _ v (by simp [hNF, mem_supportAnsAt_pure_f])
      have hSW : ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + (Prim + G)) (Fin (c₀.data.regs s + 1))) >>=
            fun v => pure (.next (c₀_next v))) := by
        rw [hRandEq]; exact OracleComp.bind_congr_of_forall_mem_support _ fun v _ => by simp [hFitV v]
      let c_L_next : Fin (c₀.data.regs s + 1) → RAMCfg (linkRegs rChain r_A) := fun v =>
        RAMCfg.mk (basePC + callOff2 p₀ (c₀.pc + 1)) (c_L.data.set (regOf d) v.val)
          (c_L.time + 1) c_L.queries c_L.touched
      have eR : ramExec (spec := spec_out) w p maxTime c_L =
          ((OracleSpec.query (spec := unifSpec + spec_out) (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + spec_out) (Fin (c₀.data.regs s + 1))) >>=
            fun v => ramExec (spec := spec_out) w p maxTime (c_L_next v)) := by
        rw [ramExec_step w p maxTime c_L (by omega)]
        unfold ramStepWithin ramStep
        simp only [hpL, ramInstrPreCost, show c_L.time + 1 ≤ maxTime by omega, ↓reduceIte, bind_assoc]
        generalize hRs : c_L.data.regs (regOf s) = nS
        have hNsEq : nS = c₀.data.regs s := hRs.symm.trans (hRegs s)
        subst hNsEq
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        simp only [hFitV v, ↓reduceIte, pure_bind, show c_L.time + 1 ≤ maxTime by omega]
        congr 1; dsimp [c_L_next]; simp only [callInstrLen2] at hCallSucc; congr 1; omega
      refine .randStep d s c₀_next c_L_next (fun _ _ _ _ h => by rw [hp0_some] at h; cases h)
        hSW eR fun v => ?_
      have hHv := hStep (.next (c₀_next v)) (by
        rw [hSW]; exact mem_supportAnsAt_inl_f _ _ v (mem_supportAnsAt_pure_f _ _))
      simp only [hp0_some, Bool.false_eq_true, ↓reduceIte] at hHv
      have hCv := hCanon.2 (.next (c₀_next v)) (by
        rw [hSW]; exact mem_supportAnsAt_inl_f _ _ v (mem_supportAnsAt_pure_f _ _))
      exact ⟨⟨fun i => by
          by_cases hi : i = d
          · subst hi; simp [c₀_next, RAMData.set]; exact hFitV v
          · simp [c₀_next, RAMData.set, hi, hFits0.1 i], hFits0.2⟩,
        rfl, hHv, hCv, rfl,
        fun i => by
          by_cases hi : i = d
          · subst hi; simp [c_L_next, c₀_next, RAMData.set]
          · simp [c_L_next, c₀_next, RAMData.set, hi, Function.update_of_ne (hInj.ne hi), hRegs i],
        hMem, by dsimp [c_L_next]; omega, rfl, Finset.subset_union_left,
        fun rg _ hrg => by simp [c_L_next, RAMData.set, Function.update_of_ne (hrg d)],
        fun _ _ => rfl⟩
  | «macro» _ _ _ _ _ =>
      rw [hInstr] at hp0_some; exfalso; apply hNotFault
      unfold ramStepWithin ramStep; rw [hp0_some]; dsimp; split_ifs <;> simp [RAMMacros.none, supportAnsAt]
  | halt ptr len =>
      rw [hInstr] at hBodyAt hp0_some
      obtain ⟨m, hm, hOutJump, hSiteEq⟩ := hBodyAt
      simp only [Nat.zero_add] at hOutJump hSiteEq
      have hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin
        simp only [hp0_some, ramInstrPreCost]
        have : ¬ (c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀) := by omega
        simp [this, supportAnsAt]
      have hFitH : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        simp [hp0_some, ramInstrPreCost, hPreT', hNF, supportAnsAt]
      let outBits := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      let c₀' : RAMCfg r₀ :=
        RAMCfg.mk c₀.pc c₀.data (c₀.time + 1 + wordsFor w (c₀.data.regs len)) c₀.queries
          (c₀.touched ∪
            Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
      have hSW : ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀') := by
        unfold ramStepWithin ramStep
        have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        simp [hp0_some, ramInstrPreCost, hPreT', hFitH, outBits, c₀', Nat.add_assoc]
      have hHaltStep := hStep (.halt outBits c₀') (by rw [hSW]; exact mem_supportAnsAt_pure_f _ _)
      have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr)
          (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
        fun x hx => hHaltStep.2.2.2.1 x (Finset.mem_union_right _ hx)
      have hPostH := hHaltStep.2.2.2.2
      have hOutLen : outBits.length = c₀.data.regs len := unpackWords_length hw0 _ _ _
      have hStubM := compileCallHStubsAuxA_progAt regOf bankBase exitPC hStubsBase hSites hPHStubs m hm
      rw [hSiteEq] at hStubM
      have hpJ : p[c_L.pc]? = some (.jump (hStubsBase + 5 * m)) := by
        rw [hpcL]; exact hOutJump 0 (by simp)
      let c_j := RAMCfg.mk (hStubsBase + 5 * m) c_L.data (c_L.time + 1) c_L.queries c_L.touched
      have eJ : ramExec (spec := spec_out) w p maxTime c_L = ramExec (spec := spec_out) w p maxTime c_j :=
        exec_jump c_L hpJ (by omega)
      have hPtrLt : c_j.data.regs (regOf len) ≠ 0 → c_j.data.regs (regOf ptr) < bankSize := by
        intro hne
        have hWPos : 0 < wordsFor w (c₀.data.regs len) := by
          rw [hRegs len] at hne
          cases hL : c₀.data.regs len with
          | zero => exact absurd hL hne
          | succ n => exact (wordsFor_succ hw0 n).symm ▸ Nat.succ_pos _
        rw [hRegs ptr]; exact hIco (c₀.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      obtain ⟨c_ex, eStub, hpcE, hmemE, hqE, htcE, htE, hAPE, hALE, hFrE⟩ :=
        exec_callHStubA (spec := spec_out) (maxTime := maxTime) regOf hNotSys hStubM hBankFit hEndBank c_j rfl hZ_L
          hPtrLt (by dsimp [c_j]; omega)
      have hBankEndE : c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ bankBase + bankSize := by
        rw [hAPE, hRegs len, hOutLen]
        by_cases hL0 : c₀.data.regs len = 0
        · simp [hL0, wordsFor_zero]
        · simp only [hL0, ↓reduceIte]
          have hWPos : 0 < wordsFor w (c₀.data.regs len) := by
            cases hL : c₀.data.regs len with
            | zero => exact absurd hL hL0
            | succ n => exact (wordsFor_succ hw0 n).symm ▸ Nat.succ_pos _
          have hLast := hIco (c₀.data.regs ptr + wordsFor w (c₀.data.regs len) - 1)
            (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          rw [hRegs ptr]; omega
      have hUnpE : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits := by
        rw [hmemE, hAPE, hRegs len, hOutLen]
        by_cases hL0 : c₀.data.regs len = 0
        · simp [outBits, hL0, unpackWords]
        · simp only [hL0, ↓reduceIte, outBits]
          unfold unpackWords; congr 1
          refine List.flatMap_congr fun j hj => ?_
          rw [List.mem_range] at hj
          rw [hRegs ptr, Nat.add_assoc, hMem _ (hIco _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))]
      exact .haltSite ptr len outBits c₀' c_ex hp0_some hSW hFits0
        (by rw [hOutLen]; exact hPostH) (eJ.trans eStub) hpcE
        (by rw [hALE, hRegs len, hOutLen]) (by rw [hAPE]; split_ifs <;> omega)
        hBankEndE hUnpE
        (fun i => (hFrE (regOf i) (hNotSys i 10 (by decide)) (hNotSys i 11 (by decide))).trans (hRegs i))
        (fun u hu => by rw [hmemE]; exact hMem u hu)
        (by dsimp [c_j] at htE; omega) hqE htcE hmemE hFrE
  | query ptr len outR outLen =>
      rw [hInstr] at hBodyAt hp0_some
      obtain ⟨k, hk, hOutJump, hSiteEq⟩ := hBodyAt
      simp only [Nat.zero_add] at hOutJump hSiteEq
      unfold ramQueryPreOK at hPreQ; rw [hp0_some] at hPreQ
      obtain ⟨hQA, _, hMemPre⟩ := hPreQ
      have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr)
          (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
        fun x hx => hMemPre x (Finset.mem_union_right _ hx)
      have hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin
        simp only [hp0_some, ramInstrPreCost]
        have : ¬ (c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀) := by omega
        simp [this, supportAnsAt]
      have hFitQ : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        simp [hp0_some, ramInstrPreCost, hPreT', hNF, supportAnsAt]
      rcases hDec : BitCodec.decode (α := (Prim + G).Domain)
          (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with _ | ⟨qSum, rem⟩
      · exfalso; apply hNotFault; unfold ramStepWithin ramStep
        have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        simp [hp0_some, ramInstrPreCost, hPreT', hFitQ, hDec, supportAnsAt]
      · have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        let kAns : (Prim + G).Range qSum → OracleComp (unifSpec + (Prim + G)) (RAMStep r₀) := fun a =>
          let b := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
          let wL := packBits w b
          let cN : RAMCfg r₀ :=
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen b.length,
                writeWords c₀.data.mem (c₀.data.regs outR) wL⟩
              time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + wL.length
              queries := c₀.queries + 1
              touched := c₀.touched ∪
                Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + wL.length) }
          if Fits w b.length ∧ Fits w (c₀.data.regs outR + wL.length) then
            if cN.time ≤ T₀ then pure (.next cN) else pure .fault
          else pure .fault
        have hQSW : ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀ =
            ((OracleSpec.query (spec := unifSpec + (Prim + G)) (.inr qSum) :
                OracleComp (unifSpec + (Prim + G)) ((Prim + G).Range qSum)) >>= kAns) := by
          unfold ramStepWithin ramStep
          simp only [hp0_some, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
          dsimp only [kAns]
          by_cases h1 : Fits w (BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')).length ∧
              Fits w (c₀.data.regs outR + (packBits w (BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q'))).length)
          · by_cases h2 : c₀.time + 1 + wordsFor w (c₀.data.regs len) +
                (packBits w (BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q'))).length ≤ T₀
            · simp [h1, h2, Finset.union_assoc]
            · simp [h1, h2]
          · simp [h1]
        have hStubK := compileCallQStubsAuxA_progAt regOf bankBase bankSize qCallPC qStubsBase 0
          qSites hPQStubs k hk
        simp only [Nat.zero_add] at hStubK
        rw [hSiteEq] at hStubK
        have hpJ : p[c_L.pc]? = some (.jump (qStubsBase + 11 * k)) := by
          rw [hpcL]; exact hOutJump 0 (by simp)
        let c_j := RAMCfg.mk (qStubsBase + 11 * k) c_L.data (c_L.time + 1) c_L.queries c_L.touched
        have eJ : ramExec (spec := spec_out) w p maxTime c_L = ramExec (spec := spec_out) w p maxTime c_j :=
          exec_jump c_L hpJ (by omega)
        have hPtrLt : c_j.data.regs (regOf len) ≠ 0 → c_j.data.regs (regOf ptr) < bankSize := by
          intro hne
          have hWPos : 0 < wordsFor w (c₀.data.regs len) := by
            rw [hRegs len] at hne
            cases hL : c₀.data.regs len with
            | zero => exact absurd hL hne
            | succ n => exact (wordsFor_succ hw0 n).symm ▸ Nat.succ_pos _
          rw [hRegs ptr]; exact hIco (c₀.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        have hFitK : Fits w k := by unfold Fits; exact lt_trans hk hSitesLt
        obtain ⟨c_q, eStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRTQ, hFrQ⟩ :=
          exec_callQStubA (spec := spec_out) (maxTime := maxTime) regOf hNotSys hStubK hBankFit hBankSzFit hEndBank
            hFitK c_j rfl hZ_L hPtrLt (by dsimp [c_j]; omega)
        have hQEnd : c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize := by
          rw [hAPQ, hALQ, hRegs len]
          by_cases hL0 : c₀.data.regs len = 0
          · simp [hL0, wordsFor_zero]
          · simp only [hL0, ↓reduceIte]
            have hWPos : 0 < wordsFor w (c₀.data.regs len) := by
              cases hL : c₀.data.regs len with
              | zero => exact absurd hL hL0
              | succ n => exact (wordsFor_succ hw0 n).symm ▸ Nat.succ_pos _
            have hLast := hIco (c₀.data.regs ptr + wordsFor w (c₀.data.regs len) - 1)
              (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            rw [hRegs ptr]; omega
        have hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
            unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) := by
          rw [hmemQ, hAPQ, hALQ, hRegs len]
          by_cases hL0 : c₀.data.regs len = 0
          · simp [hL0, unpackWords]
          · simp only [hL0, ↓reduceIte]
            unfold unpackWords; congr 1
            refine List.flatMap_congr fun j hj => ?_
            rw [List.mem_range] at hj
            rw [hRegs ptr, Nat.add_assoc, hMem _ (hIco _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))]
        have hQBuf : qBufOK (c₀.data.regs len)
            (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) := by
          have hC0 := hCanon.1; rw [hp0_some] at hC0; exact hC0 hPreT
        have hAnsProps : ∀ (a : (Prim + G).Range qSum),
            ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) qSum a →
            let bits := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
            let ws := packBits w bits
            let c₀' : RAMCfg r₀ :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen bits.length,
                  writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪
                  Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                  Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
            Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) ∧ c₀'.time ≤ T₀ ∧
            (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
            kAns a = pure (.next c₀') ∧
            ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
              (fun s => ∀ x ∈ s, x < bankSize) post₀ f
              (if (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false then qP + 1 else qP)
              (if !((unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false) then qG + 1 else qG)
              (if (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? == some false then wP + (wordsFor w (c₀.data.regs len) + ws.length) else wP)
              c₀' ∧
            ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ (ansBudgetSum bPrim ansG) f c₀' := by
          intro a hSh
          let bits := BitCodec.encode (⟨qSum, a⟩ : Σ q', (Prim + G).Range q')
          let ws := packBits w bits
          have hFitB : Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) := by
            by_contra hNF; apply hStep .fault; rw [hQSW]
            refine mem_supportAnsAt_inr_f qSum kAns a hSh ?_
            have : kAns a = pure .fault := by dsimp [kAns]; exact ite_eq_right_iff.2 (fun h => absurd h hNF)
            rw [this]; exact mem_supportAnsAt_pure_f _ _
          have hTB : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
            by_contra hNT; apply hStep .fault; rw [hQSW]
            refine mem_supportAnsAt_inr_f qSum kAns a hSh ?_
            have : kAns a = pure .fault := by
              dsimp [kAns]; rw [ite_eq_left_iff.2 (fun h => absurd hFitB h)]
              exact ite_eq_right_iff.2 (fun h => absurd h hNT)
            rw [this]; exact mem_supportAnsAt_pure_f _ _
          let c₀' : RAMCfg r₀ :=
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen bits.length,
                writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
              time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
              queries := c₀.queries + 1
              touched := c₀.touched ∪
                Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
          have hkN : kAns a = pure (.next c₀') := by
            dsimp [kAns]; rw [ite_eq_left_iff.2 (fun h => absurd hFitB h),
              ite_eq_left_iff.2 (fun h => absurd hTB h)]
          have hMemNext : RAMStep.next c₀' ∈ supportAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)
              (ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀) := by
            rw [hQSW]; exact mem_supportAnsAt_inr_f qSum kAns a hSh (by rw [hkN]; exact mem_supportAnsAt_pure_f _ _)
          have hHA := hStep (.next c₀') hMemNext
          have hCA := hCanon.2 (.next c₀') hMemNext
          simp only [hp0_some, Bool.true_and] at hHA
          have hSub : c₀'.time - c₀.time - 1 = wordsFor w (c₀.data.regs len) + ws.length := by
            dsimp [c₀']; omega
          rw [hSub] at hHA
          have hOutIco : ∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize := by
            cases f with
            | zero => exact False.elim hHA
            | succ _ => exact fun x hx => hHA.2.2.2.1 x (Finset.mem_union_right _ hx)
          exact ⟨hFitB.1, hFitB.2, hTB, hOutIco, hkN, hHA, hCA⟩
        have hQHead : (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? =
            some qSum.isRight := by
          generalize hU : unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) = bs at hDec ⊢
          cases bs with
          | nil => simp [BitCodec.decode] at hDec
          | cons b tl => cases b <;> cases qSum <;> simp [BitCodec.decode] at hDec ⊢
        have hSimStep : simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀) =
            ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
                (.inr qSum) :
              OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
                { a : (Prim + G).Range qSum // ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) qSum a }) >>=
              fun ans => pure (.next
                { pc := c₀.pc + 1
                  data := ⟨Function.update c₀.data.regs outLen
                      (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q')).length,
                    writeWords c₀.data.mem (c₀.data.regs outR)
                      (packBits w (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q')))⟩
                  time := c₀.time + 1 + wordsFor w (c₀.data.regs len) +
                    (packBits w (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q'))).length
                  queries := c₀.queries + 1
                  touched := c₀.touched ∪
                    Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                    Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR +
                      (packBits w (BitCodec.encode (⟨qSum, ans.1⟩ : Σ q', (Prim + G).Range q'))).length) })) := by
          rw [hQSW, simulateQ_bind]
          simp only [restrictAnsAt, simulateQ_spec_query, map_eq_bind_pure_comp, bind_assoc,
            Function.comp_def, pure_bind]
          refine bind_congr fun ans => ?_
          rw [(hAnsProps ans.1 ans.2).2.2.2.2.1, simulateQ_pure]
        exact .querySite ptr len outR outLen k hk qSum rem c_q hp0_some hSiteEq hPreT hQA hFitQ
          hIco hDec hQBuf hQHead hSimStep
          (fun a hSh => let hP := hAnsProps a hSh; ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩)
          (eJ.trans eStub) hpcQ ((hFrQ regZero (by simp [sysReg_ne])).trans hZ_L)
          (by rw [hALQ, hRegs len]) (by rw [hAPQ]; split_ifs <;> omega)
          hQEnd hUnpQ (by rw [hAOQ, hRegs outR]) hRTQ
          (fun i => (hFrQ (regOf i) (by simp [hNotSys i 10 (by decide), hNotSys i 11 (by decide),
            hNotSys i 12 (by decide), hNotSys i 13 (by decide), hNotSys i 16 (by decide)])).trans (hRegs i))
          (fun u hu => by rw [hmemQ]; exact hMem u hu)
          (by dsimp [c_j] at htQ; omega) hqQ htcQ hmemQ hFrQ

set_option maxHeartbeats 1200000 in
/-- **CPS + Query-Bounded Execution Engine for `relocCallUnit2A` over `ramRunHaltsFlat`:**
tracks exact `(t_used, qP, qG, wP)` across `.inl pq` (prim) and `.inr gq` (game) queries in
Bank `1` or Bank `2` over low-`fA` registers `regOf`, preserving every register outside
`{regTmp1} ∪ range regOf` during computation steps and coupling directly against `foldSub`. -/
theorem relocCallUnit2A_exec_foldQB {ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {clsP : Fin 4 → spec_out.Domain → Bool}
    {r₀ r_A : ℕ} {σ_ext β : Type}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (hInj : Function.Injective regOf)
    (hNotSys : ∀ i k hk, regOf i ≠ sysReg k hk)
    (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {w T₀ Q₀ Sp₀ maxTime : ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    {post₀ : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop}
    {p : RAMProgram (linkRegs rChain r_A)}
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : (gq : G.Domain) → σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (Inv_ext : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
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
      (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hInvBank : ∀ {tU qP qG wP cap0 cap1 : ℕ} {st : σ_ext} {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tU qP qG wP cap0 cap1 st c_L →
      (∃ (f' : ℕ) (c₀ : RAMCfg r₀), c₀.time = tU ∧
        ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
          (fun s => ∀ x ∈ s, x < bankSize) post₀ f' qP qG wP c₀) →
      c_L.data.regs regZero = 0 ∧ c_L.data.regs bankReg = bankBase ∧ c_L.time + 12 ≤ maxTime)
    (hInvStep : ∀ {tU qP qG wP cap0 cap1 : ℕ} {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tU qP qG wP cap0 cap1 st c₁ →
      c₂.time ≤ c₁.time + 2 →
      c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ regOf i) → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c₂.data.mem addr = c₁.data.mem addr) →
      Inv_ext (tU + 1) qP qG wP cap0 cap1 st c₂)
    (hQueryPrim : ∀ (tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (pq : Prim.Domain) (rem : List Bool)
        (K_after : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      let dispPC := relocCallDispPC2 basePC p₀
      RAMDataFits w c₀.data →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time = tU →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.queries + 1 ≤ Q₀ →
      BitCodec.decode (α := (Prim + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inl pq, rem) →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits
        let c₀' : RAMCfg r₀ :=
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length,
              writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ ∧
        Fits w bits.length ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
        ∃ f', ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
          (fun s => ∀ x ∈ s, x < bankSize) post₀ f' (qP + 1) qG
          (wP + (wordsFor w (c₀.data.regs len) + ws.length)) c₀') →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then bankBase + c₀.data.regs outR else bankBase) →
      c_q.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_q.data.regs (regOf i) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext tU qP qG wP cap0 cap1 st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧ c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧ c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
          (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits
        let dw := wordsFor w (c₀.data.regs len) + ws.length
        c_d.pc = dispPC →
        c_d.data.regs regOutLen = bits.length →
        c_d.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_d.data.regs (regOf i) = c₀.data.regs i) →
        (∀ u < bankSize,
          c_d.data.mem (bankBase + u) = writeWords c₀.data.mem (c₀.data.regs outR) ws u) →
        c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime →
        (∀ c_after : RAMCfg (linkRegs rChain r_A),
          c_after.pc = basePC + callOff2 p₀ (c₀.pc + 1) →
          c_after.data.mem = c_d.data.mem →
          c_after.queries = c_d.queries →
          c_after.touched = c_d.touched →
          c_after.time ≤ c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) →
          c_after.data.regs (regOf outLen) = bits.length →
          (∀ rg, rg ≠ regTmp1 → rg ≠ regOf outLen → c_after.data.regs rg = c_d.data.regs rg) →
          Inv_ext (tU + 1 + dw) (qP + 1) qG (wP + dw) (cap0 - 1) cap1 st c_after) →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - 1) cap1
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans)) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (simPrim pq >>= K_after))
    (hQueryGame : ∀ (tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (gq : G.Domain) (rem : List Bool)
        (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      let dispPC := relocCallDispPC2 basePC p₀
      RAMDataFits w c₀.data →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time = tU →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.queries + 1 ≤ Q₀ →
      BitCodec.decode (α := (Prim + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inr gq, rem) →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : G.Range gq // ShortAnsAt G ansG gq a },
        let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits
        let c₀' : RAMCfg r₀ :=
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length,
              writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ ∧
        Fits w bits.length ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
        ∃ f', ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
          (fun s => ∀ x ∈ s, x < bankSize) post₀ f' qP (qG + 1) wP c₀') →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then bankBase + c₀.data.regs outR else bankBase) →
      c_q.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_q.data.regs (regOf i) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext tU qP qG wP cap0 cap1 st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧ c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧ c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a }) (st' : σ_ext)
          (cap0' cap1' : ℕ) (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits
        let dt := 1 + wordsFor w (c₀.data.regs len) + ws.length
        c_d.pc = dispPC →
        c_d.data.regs regOutLen = bits.length →
        c_d.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_d.data.regs (regOf i) = c₀.data.regs i) →
        (∀ u < bankSize,
          c_d.data.mem (bankBase + u) = writeWords c₀.data.mem (c₀.data.regs outR) ws u) →
        c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime →
        (∀ c_after : RAMCfg (linkRegs rChain r_A),
          c_after.pc = basePC + callOff2 p₀ (c₀.pc + 1) →
          c_after.data.mem = c_d.data.mem →
          c_after.queries = c_d.queries →
          c_after.touched = c_d.touched →
          c_after.time ≤ c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) →
          c_after.data.regs (regOf outLen) = bits.length →
          (∀ rg, rg ≠ regTmp1 → rg ≠ regOf outLen → c_after.data.regs rg = c_d.data.regs rg) →
          Inv_ext (tU + dt) qP (qG + 1) wP cap0' cap1' st' c_after) →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans st')) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (stepGame gq st K_after))
    (hHalt : ∀ (tU qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (outBits : List Bool) (c₀' : RAMCfg r₀)
        (c_ex : RAMCfg (linkRegs rChain r_A)),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ (tU + 1 + wordsFor w outBits.length) qP qG wP →
      c_ex.pc = exitPC →
      c_ex.data.regs regALen = outBits.length →
      bankBase ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ bankBase + bankSize →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin r₀, c_ex.data.regs (regOf i) = c₀'.data.regs i) →
      (∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀'.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext tU qP qG wP cap0 cap1 st c_pre ∧
        c_ex.time ≤ c_pre.time + 6 ∧ c_ex.queries = c_pre.queries ∧
        c_ex.touched = c_pre.touched ∧ c_ex.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A), rg ≠ regAPtr → rg ≠ regALen →
          c_ex.data.regs rg = c_pre.data.regs rg) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_ex))
        (K_cont outBits c₀' st)) :
    ∀ (fuel : ℕ) (qP qG wP cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
        (c_L : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w c₀.data →
      ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
        (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel qP qG wP c₀ →
      ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ (ansBudgetSum bPrim ansG) fuel c₀ →
      c_L.pc = basePC + callOff2 p₀ c₀.pc →
      (∀ i : Fin r₀, c_L.data.regs (regOf i) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext c₀.time qP qG wP cap0 cap1 st c_L →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub simPrim stepGame
          (fun res st' => match res with
            | some (out, c₀') => K_cont out c₀' st'
            | none => K_none st')
          (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramRunWithin (spec := Prim + G) w RAMMacros.none p₀ T₀ fuel c₀))
          st) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hH _; exact False.elim hH
  | succ f ih =>
      intro qP qG wP cap0 cap1 st c₀ c_L hFits0 hH hCanon hpcL hRegs hMem hInv
      obtain ⟨hZ_L, hBk_L, hTime12⟩ := hInvBank hInv ⟨f + 1, c₀, rfl, hH⟩
      have hRwSim : simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
          (ramRunWithin (spec := Prim + G) w RAMMacros.none p₀ T₀ (f + 1) c₀) =
          (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀) >>= fun st' =>
            match st' with
            | .next c' => simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
                (ramRunWithin (spec := Prim + G) w RAMMacros.none p₀ T₀ f c')
            | .halt out c' => pure (some (out, c'))
            | .fault => pure none) := by
        rw [ramRunWithin, simulateQ_bind]
        refine bind_congr fun st' => ?_
        cases st' <;> simp
      rw [hRwSim, foldSub_bind]
      rcases relocCall2A_step_classify (Prim := Prim) (G := G) (spec_out := spec_out)
          (bPrim := bPrim) (ansG := ansG) regOf hInj hNotSys bankReg bankBase bankSize basePC
          qCallPC exitPC faultPC p₀ hw hEndBank hBankFit hBankSzFit hSitesLt hProg
          hFits0 hH hCanon hpcL hRegs hMem hZ_L hBk_L hTime12 with
        ⟨c₀', c_L', _, hSW, hFits', hTime0, hH', hC', hExL, hpcL', hRegs', hMem', htL', hqL', hTcL', hFrR, hMemO⟩ |
        ⟨d, s, c₀_next, c_L_next, _, hSW, hExL, hBr⟩ |
        ⟨ptr, len, outBits, c₀', c_ex, _, hSW, _, hPostH', hExL, hpcE, hALE, hAP_lo, hAP_hi, hUnpE, hRegsE, hMemE, htE, hqE, htcE, hmemEq, hFrE⟩ |
        ⟨ptr, len, outR, outLen, k, hk, qSum, rem, c_q, hp0_some, hSiteEq, hPreT, hQA, _, hIco, hDec, hQBuf, hQHead, hSimStep, hAnsProps, hExL, hpcQ, hZ_q, hALQ, hAP_lo, hAP_hi, hUnpQ, hAOQ, hRTQ, hRegs_q, hMemQ, htQ, hqQ, htcQ, hmemEq, hFrQ⟩
      · rw [hExL, hSW, simulateQ_pure, foldSub_pure]
        exact ih qP qG wP cap0 cap1 st c₀' c_L' hFits' hH' hC' hpcL' hRegs' hMem'
          (hTime0 ▸ hInvStep hInv htL' hqL' hTcL' hFrR hMemO)
      · rw [hExL, hSW, simulateQ_bind, simulateQ_bind]
        simp only [restrictAnsAt, simulateQ_spec_query, simulateQ_pure, foldSub_bind, foldSub_pure]
        refine CoupPureQB.query_inl (c₀.data.regs s) (by simp [liftPred]) (by simp [liftPred]) _ _ fun v => ?_
        obtain ⟨hFv, hTv, hHv, hCv, hpcLv, hRegsv, hMemv, htLv, hqLv, hTcLv, hFrv, hMemOv⟩ := hBr v
        exact ih qP qG wP cap0 cap1 st (c₀_next v) (c_L_next v) hFv hHv hCv hpcLv hRegsv hMemv
          (hTv ▸ hInvStep hInv htLv hqLv hTcLv hFrv hMemOv)
      · rw [hExL, hSW, simulateQ_pure, foldSub_pure]
        exact hHalt c₀.time qP qG wP cap0 cap1 st outBits c₀' c_ex hPostH' hpcE hALE hAP_lo hAP_hi
          hUnpE hRegsE hMemE ⟨c_L, hInv, htE, hqE, htcE, hmemEq, hFrE⟩
      · rw [hExL, hSimStep, foldSub_bind]
        have hPreEx : ∃ c_pre : RAMCfg (linkRegs rChain r_A),
            Inv_ext c₀.time qP qG wP cap0 cap1 st c_pre ∧
            c_q.time ≤ c_pre.time + 11 ∧ c_q.queries = c_pre.queries ∧
            c_q.touched = c_pre.touched ∧ c_q.data.mem = c_pre.data.mem ∧
            ∀ rg : Fin (linkRegs rChain r_A),
              rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
              c_q.data.regs rg = c_pre.data.regs rg :=
          ⟨c_L, hInv, htQ, hqQ, htcQ, hmemEq, hFrQ⟩
        cases qSum with
        | inl pq =>
            simp only [Sum.isRight] at hQHead
            change CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
              (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
                (ramExec (spec := spec_out) w p maxTime c_q))
              (simPrim pq >>= fun ans => _)
            refine hQueryPrim c₀.time qP qG wP cap0 cap1 st c₀ c_q ptr len outR outLen k hk pq rem _
              hFits0 hSiteEq hp0_some rfl hPreT hQA hDec hQBuf hIco
              (fun ans => by
                have hP := hAnsProps ans.1 ((shortAnsAt_sum_inl_iff bPrim ansG pq ans.1).2 ans.2)
                have hHN := hP.2.2.2.2.1
                simp only [hQHead, beq_self_eq_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hHN
                exact ⟨hP.2.2.1, hP.1, hP.2.2.2.1, f, hHN⟩)
              hpcQ hZ_q hALQ hAP_lo hAP_hi hUnpQ hAOQ hRTQ hRegs_q hMemQ hPreEx
              (fun ans c_d hpcD hOLD hRTD hRegsD hMemD hTimeD hInvAfter => ?_)
            have hP := hAnsProps ans.1 ((shortAnsAt_sum_inl_iff bPrim ansG pq ans.1).2 ans.2)
            obtain ⟨c_after, eDisp, hpcA, hmemA, hqA, htcA, htA, hOutLenA, hFrA⟩ :=
              relocCallDisp2A_exec (spec := spec_out) regOf bankReg bankBase bankSize basePC
                qCallPC exitPC faultPC p₀ hProg hk hSiteEq hSitesLt c_d hpcD hRTD hTimeD
            rw [eDisp]
            have hHNext := hP.2.2.2.2.1
            have hCNext := hP.2.2.2.2.2
            simp only [hQHead, beq_self_eq_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hHNext
            let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G).Range q')
            let ws := packBits w bits
            let c₀' : RAMCfg r₀ :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen bits.length,
                  writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪
                  Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                  Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
            have hFits' : RAMDataFits w c₀'.data :=
              ⟨fun i => by
                by_cases hi : i = outLen
                · subst hi; simp [c₀']; exact hP.1
                · simp [c₀', hi, hFits0.1 i],
               writeWords_packBits_lt hFits0.2 _ _⟩
            have hInvA : Inv_ext c₀'.time (qP + 1) qG (wP + (wordsFor w (c₀.data.regs len) + ws.length))
                (cap0 - 1) cap1 st c_after := by
              have hTEq : c₀'.time = c₀.time + 1 + (wordsFor w (c₀.data.regs len) + ws.length) := by
                dsimp [c₀']; omega
              rw [hTEq]; exact hInvAfter c_after hpcA hmemA hqA htcA htA (hOutLenA.trans hOLD) hFrA
            exact ih (qP + 1) qG (wP + (wordsFor w (c₀.data.regs len) + ws.length)) (cap0 - 1) cap1 st
              c₀' c_after hFits' hHNext hCNext hpcA
              (fun i => by
                by_cases hi : i = outLen
                · subst hi; simp [c₀', hOutLenA, hOLD]; rfl
                · simp only [c₀', Function.update_of_ne hi]
                  exact (hFrA (regOf i) (hNotSys i 16 (by decide)) (hInj.ne hi)).trans (hRegsD i))
              (fun u hu => by rw [hmemA]; exact hMemD u hu) hInvA
        | inr gq =>
            simp only [Sum.isRight] at hQHead
            change CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
              (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
                (ramExec (spec := spec_out) w p maxTime c_q))
              (stepGame gq st fun ans st' => _)
            refine hQueryGame c₀.time qP qG wP cap0 cap1 st c₀ c_q ptr len outR outLen k hk gq rem _
              hFits0 hSiteEq hp0_some rfl hPreT hQA hDec hQBuf hIco
              (fun ans => by
                have hP := hAnsProps ans.1 ((shortAnsAt_sum_inr_iff bPrim ansG gq ans.1).2 ans.2)
                have hHN := hP.2.2.2.2.1
                have hNeF : (some true == some false) = false := rfl
                simp only [hQHead, hNeF, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hHN
                exact ⟨hP.2.2.1, hP.1, hP.2.2.2.1, f, hHN⟩)
              hpcQ hZ_q hALQ hAP_lo hAP_hi hUnpQ hAOQ hRTQ hRegs_q hMemQ hPreEx
              (fun ans st' cap0' cap1' c_d hpcD hOLD hRTD hRegsD hMemD hTimeD hInvAfter => ?_)
            have hP := hAnsProps ans.1 ((shortAnsAt_sum_inr_iff bPrim ansG gq ans.1).2 ans.2)
            obtain ⟨c_after, eDisp, hpcA, hmemA, hqA, htcA, htA, hOutLenA, hFrA⟩ :=
              relocCallDisp2A_exec (spec := spec_out) regOf bankReg bankBase bankSize basePC
                qCallPC exitPC faultPC p₀ hProg hk hSiteEq hSitesLt c_d hpcD hRTD hTimeD
            rw [eDisp]
            have hHNext := hP.2.2.2.2.1
            have hCNext := hP.2.2.2.2.2
            have hNeF : (some true == some false) = false := rfl
            simp only [hQHead, hNeF, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hHNext
            let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G).Range q')
            let ws := packBits w bits
            let c₀' : RAMCfg r₀ :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen bits.length,
                  writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪
                  Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                  Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
            have hFits' : RAMDataFits w c₀'.data :=
              ⟨fun i => by
                by_cases hi : i = outLen
                · subst hi; simp [c₀']; exact hP.1
                · simp [c₀', hi, hFits0.1 i],
               writeWords_packBits_lt hFits0.2 _ _⟩
            have hInvA : Inv_ext c₀'.time qP (qG + 1) wP cap0' cap1' st' c_after := by
              have hTEq : c₀'.time = c₀.time + (1 + wordsFor w (c₀.data.regs len) + ws.length) := by
                dsimp [c₀']; omega
              rw [hTEq]; exact hInvAfter c_after hpcA hmemA hqA htcA htA (hOutLenA.trans hOLD) hFrA
            exact ih qP (qG + 1) wP cap0' cap1' st' c₀' c_after hFits' hHNext hCNext hpcA
              (fun i => by
                by_cases hi : i = outLen
                · subst hi; simp [c₀', hOutLenA, hOLD]; rfl
                · simp only [c₀', Function.update_of_ne hi]
                  exact (hFrA (regOf i) (hNotSys i 16 (by decide)) (hInj.ne hi)).trans (hRegsD i))
              (fun u hu => by rw [hmemA]; exact hMemD u hu) hInvA

end RelocCallUnit2A

/-! ## §3. 1-Caller Hybrid `MPrimGA` Call Shim (`flatHybCallCode`) & `FlatHybMPrimEnv` -/

section FlatHybCallShim

/-- `68`-instruction hybrid `MPrimGA` call/return shim (`primRetOff = 34` for both `isCoin = false`
and `isCoin = true`), using low-`fA` save register `fcHybSaveOut` (preserved by `IsSavedBelow 0`
and disjoint from `IsSavedAbove primCls 0`!). Shared across ALL `R_adapt` and `R_pref` phases via
a single `PrimHub` caller slot (`numCallers = 1`). -/
@[expose] def flatHybCallCode {r_A : ℕ} (isCoin : Bool) (w afterDPC primCallPC retPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  if isCoin then
    [ .copy fcHybSaveOut regAOut,
      .const (regHubWrap hrChain) 0,
      .const regAOut (hubBuf2Addr w),
      .const regTmp1 (hubBuf1Addr w),
      .store regTmp1 regZero,
      .copy regOutPtr regAPtr,
      .copy regOutLen regALen,
      .const regStage (hubBuf1Addr w + 1) ] ++
    wordShiftRight1PackCode (primCallPC + 8) ++
    [ .bin .add regSrcB regSrcB regW,
      .jump (afterDPC + 45),
      .const regOutPtr (hubBuf2Addr w + 1),
      .bin .sub regOutLen regOutLen regW,
      .copy regStage fcHybSaveOut,
      .copy regAOut fcHybSaveOut,
      .const fcHybSaveOut 0,
      .const regPaused 0 ] ++
    wordShiftLeft1Code (primCallPC + 40) ++
    [ .copy regOutLen regSrcB,
      .jump retPC ]
  else
    [ .copy fcHybSaveOut regAOut,
      .const (regHubWrap hrChain) 0,
      .const regAOut (hubBuf2Addr w),
      .const regTmp1 (hubBuf1Addr w),
      .store regTmp1 regZero,
      .const regOutPtr (hubBuf1Addr w + 1),
      .bin .add regSrcB regALen regW,
      .bin .sub regALen regALen regOne,
      .bin .div regALen regALen regW,
      .bin .add regALen regALen regOne,
      .copy regStage regAPtr ] ++
    copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 11) ++
    [ .jump (afterDPC + 45) ] ++
    List.replicate 14 (.const regTmp1 0) ++
    [ .bin .sub regOutLen regOutLen regW,
      .const regStage (hubBuf2Addr w + 1),
      .copy regOutPtr fcHybSaveOut,
      .copy regAOut fcHybSaveOut,
      .const fcHybSaveOut 0,
      .bin .sub regALen regOutLen regOne,
      .bin .div regALen regALen regW,
      .bin .add regALen regALen regOne ] ++
    copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 42) ++
    [ .jump retPC ] ++
    List.replicate 17 (.const regTmp1 0)

@[simp] theorem flatHybCallCode_length {r_A : ℕ} (isCoin : Bool)
    (w afterDPC primCallPC retPC : ℕ) :
    (flatHybCallCode (r_A := r_A) isCoin w afterDPC primCallPC retPC).length = 68 := by
  cases isCoin <;>
    simp [flatHybCallCode, wordShiftRight1PackCode_length, wordShiftLeft1Code_length,
      copyWordsCode_length]

private theorem progAllowed_replicate_const_f {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    {rg : Fin r} (hRg : regOK rg = true) (v : ℕ) :
    ∀ k : ℕ, ProgAllowed regOK tgtOK (List.replicate k (.const rg v))
  | 0 => progAllowed_nil _ _
  | k + 1 => progAllowed_cons.2 ⟨by simp [InstrAllowed, hRg], progAllowed_replicate_const_f hRg v k⟩

private theorem progSmallC_replicate_const_f {r : ℕ} {rg : Fin r} (hRg : RegSmall rg = true)
    {v : ℕ} (hv : v < immCapC) :
    ∀ k : ℕ, ProgSmallC (List.replicate k (RAMInstr.const rg v))
  | 0 => by simp [ProgSmallC]
  | k + 1 => by
      have hHead : ProgSmallC ([RAMInstr.const rg v] : RAMProgram r) := by
        simp [ProgSmallC, InstrSmallC, hRg, hv]
      simpa only [List.replicate_succ, List.singleton_append] using
        progSmallC_append hHead (progSmallC_replicate_const_f hRg hv k)

theorem flatHybCallCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (isCoin : Bool) (w afterDPC primCallPC retPC : ℕ)
    (hAfter45 : tgtOK (afterDPC + 45)) (hRet : tgtOK retPC)
    (hIn : ∀ t, primCallPC ≤ t → t ≤ primCallPC + 68 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatHybCallCode isCoin w afterDPC primCallPC retPC) := by
  have pSO : isProtectedCapReg (fcHybSaveOut (r_A := r_A)) = false := not_isProtectedCapReg_flatCtrl 0 (by decide)
  have pHW : isProtectedCapReg (regHubWrap (r_A := flatRShift + r_A) hrChain) = false := by
    simp [regHubWrap, not_isProtectedCapReg_fR]
  have p5  : isProtectedCapReg (regStage  (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen   (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have p12 : isProtectedCapReg (regAOut   (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have p15 : isProtectedCapReg (regOutLen (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have p16 : isProtectedCapReg (regTmp1   (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2   (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have p19 : isProtectedCapReg (regCur    (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have p20 : isProtectedCapReg (regSrcB   (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have p21 : isProtectedCapReg (regPaused (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have r16 : (!isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := flatRShift + r_A))) = true := rfl
  cases isCoin with
  | true =>
      dsimp only [flatHybCallCode]; simp only [↓reduceIte]
      refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_
      · simp [ProgAllowed, InstrAllowed, pSO, pHW, p12, p16, p14, p15, p5]
      · exact wordShiftRight1PackCode_progAllowed (primCallPC + 8)
          (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      · simp [ProgAllowed, InstrAllowed, p20, hAfter45, p14, p15, p5, p12, pSO, p21]
      · exact wordShiftLeft1Code_progAllowed (primCallPC + 40)
          (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      · simp [ProgAllowed, InstrAllowed, p15, hRet]
  | false =>
      dsimp only [flatHybCallCode]; simp only [Bool.false_eq_true, ↓reduceIte]
      have t11_1 := hIn (primCallPC + 11 + 1) (by omega) (by omega)
      have t11_8 := hIn (primCallPC + 11 + 8) (by omega) (by omega)
      have t42_1 := hIn (primCallPC + 42 + 1) (by omega) (by omega)
      have t42_8 := hIn (primCallPC + 42 + 8) (by omega) (by omega)
      refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_)
          (progAllowed_replicate_const_f r16 0 14)) ?_) ?_) ?_)
        (progAllowed_replicate_const_f r16 0 17)
      · simp [ProgAllowed, InstrAllowed, pSO, pHW, p12, p16, p14, p20, p11, p5]
      · simp [copyWordsCode, ProgAllowed, InstrAllowed, p19, p16, p17, t11_8, t11_1]
      · simp [ProgAllowed, InstrAllowed, hAfter45]
      · simp [ProgAllowed, InstrAllowed, p15, p5, p14, p12, pSO, p11]
      · simp [copyWordsCode, ProgAllowed, InstrAllowed, p19, p16, p17, t42_8, t42_1]
      · simp [ProgAllowed, InstrAllowed, hRet]

theorem flatHybCallCode_progSmallC {r_A w slotWords afterDPC primCallPC retPC : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin : Bool)
    (hAfter45 : afterDPC + 45 < immCapC) (hEnd : primCallPC + 70 < immCapC) (hRet : retPC < immCapC) :
    ProgSmallC (flatHybCallCode (r_A := r_A) isCoin w afterDPC primCallPC retPC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hb1 : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hb1p : hubBuf1Addr w + 1 < immCapC := by
    have := G_geom.bank_lt_immCap (by decide : 13 ≤ 15)
    have : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    unfold hubBuf1Addr; omega
  have hb2 : hubBuf2Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hb2p : hubBuf2Addr w + 1 < immCapC := by
    have := G_geom.bank_lt_immCap (by decide : 14 ≤ 15)
    have : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    unfold hubBuf2Addr; omega
  have rsSO : RegSmall (fcHybSaveOut (r_A := r_A)) = true := regSmall_flatCtrl 0 (by decide)
  have rsHW : RegSmall (regHubWrap (r_A := flatRShift + r_A) hrChain) = true := regSmall_fR_chain _
  cases isCoin with
  | true =>
      dsimp only [flatHybCallCode]; simp only [↓reduceIte]
      exact progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, rsHW, c0, hb2, hb1, hb1p])
        (wordShiftRight1PackCode_progSmallC (basePC := primCallPC + 8) (by omega)))
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, c0, hb2p, hAfter45]))
        (wordShiftLeft1Code_progSmallC (basePC := primCallPC + 40) (by omega)))
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hRet])
  | false =>
      dsimp only [flatHybCallCode]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
        (progSmallC_append (progSmallC_append (progSmallC_append
          (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, rsHW, c0, hb2, hb1, hb1p])
          (copyWordsCode_progSmallC _ _ _ _ _ _ _ (primCallPC + 11)
            (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
            (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
          (by simp [ProgSmallC, InstrSmallC, hAfter45]))
          (progSmallC_replicate_const_f (regSmall_sys _) c0 14))
          (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, c0, hb2p]))
          (copyWordsCode_progSmallC _ _ _ _ _ _ _ (primCallPC + 42)
            (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
            (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
          (by simp [ProgSmallC, InstrSmallC, hRet]))
          (progSmallC_replicate_const_f (regSmall_sys _) c0 17)

/-- Unified polymorphic hybrid `MPrimGA ℓ Pt` call environment over `spec_out`
(`HybS0 w ℓ Pt + W_leaf` in `.twoSum`, `HybS0 w ℓ Pt` in `.one`), handling `MPrimGA ℓ Pt + G_other`
for ANY game oracle `G_other` (`SessGA ℓ` for `R_pref`, `G₁` for `R_adapt`). -/
structure FlatHybMPrimEnv {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    {ιOut : Type} (spec_out : OracleSpec ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode)
    (clsP : Fin 4 → spec_out.Domain → Bool) where
  isCoin : Bool
  simMPrim : (pq : (MPrimGA ℓ Pt).Domain) →
    OracleComp (unifSpec + specAnsAt spec_out ansOut)
      { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }
  hSimQB : ∀ {β : Type} (pq : (MPrimGA ℓ Pt).Domain)
      (K : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
      (cap0 cap1 : ℕ),
    IsQueryBoundP (simMPrim pq >>= K) (fun q => liftPred (clsP 0) q = true) cap0 →
    IsQueryBoundP (simMPrim pq >>= K) (fun q => liftPred (clsP 1) q = true) cap1 →
    0 < cap0 ∧
    ∀ a, IsQueryBoundP (K a) (fun q => liftPred (clsP 0) q = true) (cap0 - 1) ∧
         IsQueryBoundP (K a) (fun q => liftPred (clsP 1) q = true) cap1
  exec_mprim : ∀ {ιG : Type} {G_other : OracleSpec ιG}
    [BitCodec G_other.Domain] [BitCodec (Σ q : G_other.Domain, G_other.Range q)]
    {r_A slotWords maxTime abortPC dPC faultPC callerID primCallPC retPC : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (_G_geom : BankGeom w slotWords)
    (_hMode : ModeSpec mode spec_out w clsP)
    (hCaller : callerID < retTargets.length)
    (_hRetTarget : retTargets[callerID]'hCaller = primCallPC + 34)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (_hProgCall : ProgAt p primCallPC
      (flatHybCallCode isCoin w (dPC + queryDispatchLen mode) primCallPC retPC))
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))),
    GlobalStateInv w c →
    c.pc = primCallPC →
    c.data.regs (regHubCaller hrChain) = callerID →
    0 < c.data.regs (capReg 0) →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w →
    Fits w (w + c.data.regs regALen) →
    1 + wordsFor w (c.data.regs regALen) ≤ bankSz w →
    BitCodec.decode (α := (MPrimGA ℓ Pt + G_other).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem) →
    (∀ a : (MPrimGA ℓ Pt).Range pq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q')
      Fits w (w + bits.length) ∧
      1 + (packBits w bits).length ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w ∧
      c.time + 70 + 2 * (callerID + 1) +
        12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length ≤ maxTime) →
    c.time + 45 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime →
    ∃ nextC : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        RAMCfg (linkRegs rChain (flatRShift + r_A)),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c) =
        (simMPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
        let bits := BitCodec.encode
          (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_other).Domain,
            (MPrimGA ℓ Pt + G_other).Range q')
        GlobalStateInv w (nextC ans) ∧
        (nextC ans).pc = retPC ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs fcHybSaveOut = 0 ∧
        (nextC ans).data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut →
          (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).time ≤ c.time + 62 + 2 * (callerID + 1) +
          12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length

private theorem head_false_of_decode_inl_f {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    ∃ tl : List Bool, bs = false :: tl ∧ BitCodec.decode (α := α) tl = some (a, rem) := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨a', r'⟩, ha, heq⟩ := h; cases heq; exact ⟨tl, rfl, ha⟩
    · simp [BitCodec.decode] at h

private theorem flatHybHubMid_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {r_A w maxTime abortPC dPC faultPC callerID qRawLen : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP) (hCaller : callerID < retTargets.length)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    {q_hyb : spec_out.Domain} {rem : List Bool}
    (hCls : (0 : Fin 4).val < modeNumClasses mode) (hPred : clsP 0 q_hyb = true)
    (c₁ c_sh : RAMCfg (linkRegs rChain r_A))
    (hsPre1 : ramExec (spec := spec_out) w p maxTime c₁ = ramExec (spec := spec_out) w p maxTime c_sh)
    (hZ1 : c₁.data.regs regZero = 0) (hO1 : c₁.data.regs regOne = 1)
    (hHC1 : c₁.data.regs (regHubCaller hrChain) = callerID)
    (hAO1 : c₁.data.regs regAOut = hubBuf2Addr w)
    (hAPEnd1 : c₁.data.regs regAPtr + wordsFor w (c₁.data.regs regALen) ≤ hubBuf1Addr w)
    (hTc1 : ∀ a ∈ c₁.touched, a < 15 * bankSz w)
    (hCapPos : 0 < c₁.data.regs (capReg 0)) (hCapFit : Fits w (c₁.data.regs (capReg 0)))
    (hpcSh : c_sh.pc = (dPC + queryDispatchLen mode) + 45)
    (hHWSh : c_sh.data.regs (regHubWrap hrChain) = 0)
    (hSBSh : c_sh.data.regs regSrcB = qRawLen)
    (hAOSh : c_sh.data.regs regAOut = c₁.data.regs regAOut)
    (hCapSh : c_sh.data.regs (capReg 0) = c₁.data.regs (capReg 0))
    (hSavedSh : ∀ rg : Fin (linkRegs rChain r_A), IsHubSavedReg hrChain 0 rg → c_sh.data.regs rg = c₁.data.regs rg)
    (hLenFit : Fits w qRawLen) (hInBuf : wordsFor w qRawLen ≤ bankSz w)
    (hMemFitsSh : ∀ a, c_sh.data.mem a < 2 ^ w)
    (hMemOutSh : ∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_sh.data.mem a = c₁.data.mem a)
    (hDecSh : BitCodec.decode (α := spec_out.Domain) (unpackWords w c_sh.data.mem (hubBuf1Addr w) qRawLen) = some (q_hyb, rem))
    (hqSh : c_sh.queries = c₁.queries)
    (hTcSh : c_sh.touched ⊆ insert (c₁.data.regs regAPtr) c₁.touched ∪
      Finset.Ico (c₁.data.regs regAPtr) (c₁.data.regs regAPtr + wordsFor w (c₁.data.regs regALen)) ∪
      Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w))
    (hPreTimeSh : c_sh.time + 16 + wordsFor w qRawLen ≤ maxTime)
    (hAnsFitSh : ∀ ans : { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a },
      let rawBits := BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q')
      Fits w rawBits.length ∧ (packBits w rawBits).length ≤ bankSz w ∧
      c_sh.time + 20 + 2 * (callerID + 1) + wordsFor w qRawLen + (packBits w rawBits).length ≤ maxTime) :
    ∃ nextM : { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c₁) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inr q_hyb) :
          OracleComp (unifSpec + specAnsAt spec_out ansOut)
            { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime (nextM ans))) ∧
      ∀ ans : { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a },
        let rawBits := BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q')
        (nextM ans).pc = retTargets[callerID]'hCaller ∧
        (nextM ans).data.regs regOutLen = rawBits.length ∧
        (nextM ans).data.regs (capReg 0) = c₁.data.regs (capReg 0) - 1 ∧
        (∀ rg : Fin (linkRegs rChain r_A), IsHubSavedReg hrChain 0 rg → (nextM ans).data.regs rg = c₁.data.regs rg) ∧
        (∀ j (hj : j < (packBits w rawBits).length), (nextM ans).data.mem (hubBuf2Addr w + j) = (packBits w rawBits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → (nextM ans).data.mem a = c₁.data.mem a) ∧
        (∀ a, (nextM ans).data.mem a < 2 ^ w) ∧
        (nextM ans).queries = c₁.queries + 1 ∧
        (∀ a ∈ (nextM ans).touched, a < 15 * bankSz w) ∧
        (nextM ans).time ≤ c_sh.time + 18 + 2 * (callerID + 1) + wordsFor w qRawLen + (packBits w rawBits).length := by
  obtain ⟨-, -, hPair, -, -, -, -, -⟩ := H.subProgs
  set afterDPC := dPC + queryDispatchLen mode
  unfold hubStripFalsePairCode at hPair
  obtain ⟨hPreAll, _⟩ := ProgAt.split_append hPair
  obtain ⟨_, hPreTail0⟩ := ProgAt.split_append hPreAll
  have hPreTail : ProgAt p (afterDPC + 45)
      [.const regTmp1 (hubBuf1Addr w), .copy regALen regSrcB,
       .const regTmp2 (hubBuf2Addr w), .jump dPC] := by
    simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPreTail0
  have hFitB1 : Fits w (hubBuf1Addr w) := by have := H.hFitBuf1End; unfold Fits at this ⊢; omega
  have hFitB2 : Fits w (hubBuf2Addr w) := by have := H.hFitBuf2End; unfold Fits at this ⊢; omega
  let t1 := RAMCfg.mk (afterDPC + 46) (c_sh.data.set regTmp1 (hubBuf1Addr w)) (c_sh.time + 1) c_sh.queries c_sh.touched
  let t2 := RAMCfg.mk (afterDPC + 47) (t1.data.set regALen qRawLen) (t1.time + 1) t1.queries t1.touched
  let t3 := RAMCfg.mk (afterDPC + 48) (t2.data.set regTmp2 (hubBuf2Addr w)) (t2.time + 1) t2.queries t2.touched
  let c_d := RAMCfg.mk dPC t3.data (t3.time + 1) t3.queries t3.touched
  have et0 : ramExec (spec := spec_out) w p maxTime c_sh = ramExec (spec := spec_out) w p maxTime t1 := by
    simpa [t1, hpcSh, afterDPC, Nat.add_assoc] using exec_const (spec := spec_out) c_sh (by rw [hpcSh]; exact hPreTail 0 (by simp)) hFitB1 (by omega)
  have et1 : ramExec (spec := spec_out) w p maxTime t1 = ramExec (spec := spec_out) w p maxTime t2 :=
    exec_copy t1 (hPreTail 1 (by simp))
      (by simp [t1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regTmp1), hSBSh]) (by dsimp [t1]; omega)
  have et2 : ramExec (spec := spec_out) w p maxTime t2 = ramExec (spec := spec_out) w p maxTime t3 :=
    exec_const t2 (hPreTail 2 (by simp)) hFitB2 (by dsimp [t2, t1]; omega)
  have et3 : ramExec (spec := spec_out) w p maxTime t3 = ramExec (spec := spec_out) w p maxTime c_d :=
    exec_jump t3 (hPreTail 3 (by simp)) (by dsimp [t3, t2, t1]; omega)
  have hFrT : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regTmp1, regALen, regTmp2] : List _) → c_d.data.regs rg = c_sh.data.regs rg := by
    intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [c_d, t3, t2, t1, RAMData.set, Function.update_of_ne hrg.2.2, Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]
  have hCdT1 : c_d.data.regs regTmp1 = hubBuf1Addr w := by
    simp [c_d, t3, t2, t1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp2),
      Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regALen)]
  have hCdT2 : c_d.data.regs regTmp2 = hubBuf2Addr w := by simp [c_d, t3, RAMData.set]
  have hCdAL : c_d.data.regs regALen = qRawLen := by
    simp [c_d, t3, t2, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp2)]
  have hSavedCd : ∀ rg : Fin (linkRegs rChain r_A), IsHubSavedReg hrChain 0 rg → c_d.data.regs rg = c₁.data.regs rg := by
    intro rg hS
    refine (hFrT rg fun hm => hS ?_).trans (hSavedSh rg hS)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> simp
  obtain ⟨nextM, hSimM, hPropsM⟩ :=
    hubExec_of_pre_post hMode hCaller H ⟨0, by decide⟩ hCls hPred
      (fun ans => BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q'))
      (fun ans => c_sh.time + 18 + 2 * (callerID + 1) + wordsFor w qRawLen +
        (packBits w (BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q'))).length)
      c₁ c_d hZ1 hO1 hHC1 hCapPos hCapFit
      (hsPre1.trans (et0.trans (et1.trans (et2.trans et3)))) rfl
      ((hFrT (regHubWrap hrChain) (by simp [regHubWrap, (sysReg_ne_fR _ _ _).symm])).trans hHWSh)
      ((hSavedCd regZero (isHubSavedReg_regZero hrChain 0)).trans hZ1)
      ((hSavedCd regOne (isHubSavedReg_regOne hrChain 0)).trans hO1)
      ((hFrT (capReg 0) (by simp [capReg_ne_sys])).trans hCapSh)
      hSavedCd
      (by rw [hCdAL]; exact hLenFit)
      (by rw [hCdT1, hCdAL]; have := H.hFitBuf1End; unfold Fits at this ⊢; omega)
      hMemFitsSh hMemOutSh (by rw [hCdT1, hCdAL]; exact hDecSh) hqSh hTcSh
      (by rw [hCdAL]; dsimp [c_d, t3, t2, t1]; omega)
      (fun ans => by
        obtain ⟨hF1, hFB, hAT⟩ := hAnsFitSh ans
        refine ⟨hF1, ?_, ?_⟩
        · rw [hCdT2]; have := H.hFitBuf2End; unfold Fits at this ⊢; omega
        · rw [hCdAL]; dsimp [c_d, t3, t2, t1]; omega)
      (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
        obtain ⟨_, hFB, hAT⟩ := hAnsFitSh ans
        have hAOW : c_w.data.regs regAOut = c₁.data.regs regAOut :=
          (hFrW regAOut (by simp [sysReg_ne, (capReg_ne_sys 0 (k := 12) (by decide) (by decide) (by decide) (by decide)).symm])).trans
            ((hFrT regAOut (by simp [sysReg_ne])).trans hAOSh)
        refine ⟨c_w, rfl, by simpa [hubPostTargets] using hpcW, hOLW, hAOW, hCapW,
          fun rg hS => (hFrW rg fun hm => hS (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)).trans (hSavedCd rg hS),
          fun j hj => by rw [hMemW, hCdT2, hAO1]; exact writeWords_in _ _ _ j hj,
          fun a hOutH _ => by
            rw [hMemW, hCdT2, writeWords_out _ _ _ a (by
              have := H.hBufDisj; rcases hOutH with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))]
            exact hMemOutSh a hOutH,
          hMemFitsW, hqW,
          fun x hx => by
            have hx' := hTcW hx; rw [hCdT1, hCdAL, hCdT2] at hx'; dsimp [c_d, t3, t2, t1] at hx'
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx' ⊢
            have := H.hBufPos; have := H.hBufDisj
            rcases hx' with ((rfl | hx0) | hx1) | hx2
            · exact Or.inr ⟨le_rfl, by omega⟩
            · have hxSh := hTcSh hx0
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hxSh
              rcases hxSh with ((rfl | hxc1) | hxi) | hxh
              · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
              · exact Or.inl (Or.inl (Or.inl (Or.inr hxc1)))
              · exact Or.inl (Or.inl (Or.inr hxi))
              · exact Or.inr hxh
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩,
          by rw [hCdAL] at htW; dsimp [c_d, t3, t2, t1] at htW; omega⟩)
  refine ⟨nextM, hSimM, fun ans => ?_⟩
  obtain ⟨hpcM, hOLM, _, hCapM, hSavedM, hMemAnsM, hMemOutM, hMemFitsM, hqM, hTcM, htM⟩ := hPropsM ans
  obtain ⟨_, hFB, _⟩ := hAnsFitSh ans
  refine ⟨hpcM, hOLM, hCapM, hSavedM, fun j hj => by rw [← hAO1]; exact hMemAnsM j hj,
    fun a hOut => hMemOutM a hOut (by
      rw [hAO1]; unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf2Addr
      rcases hOut with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)),
    hMemFitsM, hqM, fun a ha => ?_, htM⟩
  have h1 := hTcM ha
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
  have hPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  rcases h1 with (((rfl | ha0) | ha1) | ha2) | ha3
  · unfold hubBuf1Addr at hAPEnd1; omega
  · exact hTc1 a ha0
  · unfold hubBuf1Addr at hAPEnd1; omega
  · rw [hAO1] at ha2; unfold hubBuf2Addr at ha2; omega
  · unfold hubBuf1Addr hubBuf2Addr at ha3; omega

private theorem flatHyb_s3_prefix {r_A w maxTime primCallPC callerID : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hP03 : ProgAt p primCallPC [ .copy fcHybSaveOut regAOut, .const (regHubWrap hrChain) 0, .const regAOut (hubBuf2Addr w) ])
    (hFit0 : Fits w 0) (hFitB2 : Fits w (hubBuf2Addr w))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hGInv : GlobalStateInv w c)
    (hpc : c.pc = primCallPC) (hCallerR : c.data.regs (regHubCaller hrChain) = callerID)
    (hTime : c.time + 3 ≤ maxTime) :
    let s3 := straightCfgRun [ .copy fcHybSaveOut regAOut, .const (regHubWrap hrChain) 0, .const regAOut (hubBuf2Addr w) ] c
    DetNonQuery w p maxTime c s3 ∧
    s3.pc = primCallPC + 3 ∧ s3.time = c.time + 3 ∧ s3.data.mem = c.data.mem ∧
    s3.queries = c.queries ∧ s3.touched = c.touched ∧
    s3.data.regs regAOut = hubBuf2Addr w ∧ s3.data.regs (regHubWrap hrChain) = 0 ∧
    s3.data.regs regZero = 0 ∧ s3.data.regs regOne = 1 ∧ s3.data.regs regW = w ∧
    s3.data.regs (regHubCaller hrChain) = callerID ∧ s3.data.regs (capReg 0) = c.data.regs (capReg 0) ∧
    s3.data.regs regAPtr = c.data.regs regAPtr ∧ s3.data.regs regALen = c.data.regs regALen ∧
    ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → s3.data.regs rg = if rg = fcHybSaveOut then c.data.regs regAOut else c.data.regs rg := by
  dsimp only
  refine ⟨straightCfgRun_dnq (w := w) (maxTime := maxTime) _ c hP03 hpc (by simp; omega) ⟨trivial, hFit0, hFitB2, trivial⟩,
    by simp [straightCfgRun, straightCfgStep, hpc], by simp [straightCfgRun, straightCfgStep], rfl, rfl, rfl,
    by fsp_simp_regs, by fsp_simp_regs, by fsp_simp_regs; exact hGInv.hZero,
    by fsp_simp_regs; exact hGInv.hOne, by fsp_simp_regs; exact hGInv.hW,
    by fsp_simp_regs; exact hCallerR, by fsp_simp_regs, by fsp_simp_regs, by fsp_simp_regs, fun rg hS => ?_⟩
  have hne1 : rg ≠ regAOut := fun h => hS (by subst h; simp)
  have hne2 : rg ≠ regHubWrap hrChain := fun h => hS (by subst h; simp)
  simp only [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne hne1, Function.update_of_ne hne2]
  by_cases hSO : rg = fcHybSaveOut <;> simp [hSO]

private theorem flatHyb_copyWordsRegs {r_A : ℕ} :
    CopyWordsRegs (r := linkRegs rChain (flatRShift + r_A))
      regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 :=
  ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
   sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
   sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
   sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩

private theorem flatHyb_mkGEnd {r_A w : ℕ} {c c_end : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hGInv : GlobalStateInv w c)
    (hEndCap0 : c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1)
    (hFrEnd : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → c_end.data.regs rg = c.data.regs rg)
    (hMemFits : ∀ a, c_end.data.mem a < 2 ^ w) (hTouched : ∀ a ∈ c_end.touched, a < 15 * bankSz w) :
    GlobalStateInv w c_end :=
  { hZero := (hFrEnd regZero (isHubSavedReg_regZero hrChain 0) (flatCtrl_ne_sys 0 (by decide) 0 (by decide)).symm).trans hGInv.hZero
    hOne := (hFrEnd regOne (isHubSavedReg_regOne hrChain 0) (flatCtrl_ne_sys 0 (by decide) 1 (by decide)).symm).trans hGInv.hOne
    hW := (hFrEnd regW (isHubSavedReg_regW hrChain 0) (flatCtrl_ne_sys 0 (by decide) 2 (by decide)).symm).trans hGInv.hW
    hMemFits := hMemFits
    hTouched := hTouched
    hCapsFit := fun cls => by
      by_cases h0 : cls = 0
      · subst h0; rw [hEndCap0]; have := hGInv.hCapsFit 0; unfold Fits at this ⊢; omega
      · rw [hFrEnd (capReg cls) (isHubSavedReg_otherCap hrChain h0) (capReg_ne_fA cls _)]; exact hGInv.hCapsFit cls }

set_option maxHeartbeats 1200000 in
/-- Challenger-mode (`.twoSum`, `isCoin = false`) `FlatHybMPrimEnv` for `HybS0 w ℓ Pt + W_leaf`. -/
@[expose] def flatHybMPrimEnv_adv {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    FlatHybMPrimEnv (Pt := Pt) w ℓ (HybS0 w ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal) .twoSum clsPredTwoSum where
  isCoin := false
  simMPrim pq :=
    let qH : (HybS0 w ℓ Pt + W_leaf).Domain := .inl (.inl ⟨pq⟩)
    (fun (ans : { a : (HybS0 w ℓ Pt + W_leaf).Range qH //
        ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal) qH a }) =>
      ⟨ans.1, (shortAnsAt_hybAdv_inl_inl_iff pq ans.1).1 ans.2⟩) <$>
      (OracleSpec.query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (.inr qH) :
        OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
          { a : (HybS0 w ℓ Pt + W_leaf).Range qH //
            ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal) qH a })
  hSimQB pq K cap0 cap1 h0 h1 := by
    let qH : (HybS0 w ℓ Pt + W_leaf).Domain := .inl (.inl ⟨pq⟩)
    dsimp only at h0 h1; rw [map_eq_bind_pure_comp, bind_assoc] at h0 h1
    obtain ⟨hPos0, hN0⟩ := isQueryBoundP_inr_step (spec := specAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (liftPred (clsPredTwoSum 0)) qH _ cap0 h0
    obtain ⟨_, hN1⟩ := isQueryBoundP_inr_step (spec := specAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (liftPred (clsPredTwoSum 1)) qH _ cap1 h1
    have hT0 : liftPred (clsPredTwoSum 0) (.inr qH) = true := rfl
    have hT1 : liftPred (clsPredTwoSum 1) (.inr qH) = false := rfl
    simp only [hT0, ↓reduceIte, Function.comp_def, pure_bind] at hPos0 hN0
    simp only [hT1, Bool.false_eq_true, ↓reduceIte, Function.comp_def, pure_bind] at hN1
    exact ⟨hPos0 trivial, fun a => ⟨hN0 ⟨a.1, (shortAnsAt_hybAdv_inl_inl_iff pq a.1).2 a.2⟩, hN1 ⟨a.1, (shortAnsAt_hybAdv_inl_inl_iff pq a.1).2 a.2⟩⟩⟩
  exec_mprim := fun {_} {G_other} {_} {_} {r_A slotWords maxTime abortPC dPC faultPC callerID primCallPC retPC}
      {retTargets p} G_geom hMode hCaller hRetTarget H hProgCall pq rem c hGInv hpc hCallerR hCapPos
      hInEnd hFitWLen hInWords hDec hAnsOK hPreTime => by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hw1 : 1 ≤ w := by omega
    have hPow := G_geom.pow_eq
    have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    obtain ⟨tl, hBsEq, hDecMP⟩ := head_false_of_decode_inl_f hDec
    have hLenPos : 1 ≤ c.data.regs regALen := by
      have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
      rw [hBsEq] at h1; simp at h1; omega
    have hNW : (c.data.regs regALen - 1) / w + 1 = wordsFor w (c.data.regs regALen) := by
      have h := wordsFor_succ hw0 (c.data.regs regALen - 1); rw [Nat.sub_add_cancel hLenPos] at h; exact h.symm
    have hFitB1 : Fits w (hubBuf1Addr w) := by unfold Fits hubBuf1Addr; omega
    have hFitB1p : Fits w (hubBuf1Addr w + 1) := by unfold Fits hubBuf1Addr; omega
    have hFitB2 : Fits w (hubBuf2Addr w) := by unfold Fits hubBuf2Addr; omega
    have hFitB2p : Fits w (hubBuf2Addr w + 1) := by unfold Fits hubBuf2Addr; omega
    have hFit0 : Fits w 0 := Nat.two_pow_pos w
    have hFitNW : Fits w (wordsFor w (c.data.regs regALen)) := by have := wordsFor_le_self w (c.data.regs regALen); unfold Fits at hFitWLen ⊢; omega
    have hFitSub : Fits w (c.data.regs regALen - 1) := by unfold Fits at hFitWLen ⊢; omega
    have hFitDiv : Fits w ((c.data.regs regALen - 1) / w) := by have := Nat.div_le_self (c.data.regs regALen - 1) w; unfold Fits at hFitSub ⊢; omega
    dsimp only [flatHybCallCode] at hProgCall; simp only [Bool.false_eq_true, ↓reduceIte] at hProgCall
    obtain ⟨hP06, _⟩ := ProgAt.split_append hProgCall
    obtain ⟨hP05, hP6⟩ := ProgAt.split_append hP06
    obtain ⟨hP04, hP5⟩ := ProgAt.split_append hP05
    obtain ⟨hP03, hP4⟩ := ProgAt.split_append hP04
    obtain ⟨hP02, _⟩ := ProgAt.split_append hP03
    obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
    obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
    let bPre0 : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
      [ .copy fcHybSaveOut regAOut, .const (regHubWrap hrChain) 0, .const regAOut (hubBuf2Addr w) ]
    let bPre1 : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
      [ .const regTmp1 (hubBuf1Addr w), .store regTmp1 regZero, .const regOutPtr (hubBuf1Addr w + 1),
        .bin .add regSrcB regALen regW, .bin .sub regALen regALen regOne,
        .bin .div regALen regALen regW, .bin .add regALen regALen regOne, .copy regStage regAPtr ]
    obtain ⟨hP0a, hP0b⟩ := ProgAt.split_append (s₁ := bPre0) (by simpa [bPre0, bPre1] using hP0)
    have hP1' : ProgAt p (primCallPC + 11) (copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 11)) := by simpa using hP1
    have hP2' : ProgAt p (primCallPC + 19) [.jump (dPC + queryDispatchLen .twoSum + 45)] := by simpa [copyWordsCode_length, Nat.add_assoc] using hP2
    let bPost : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
      [ .bin .sub regOutLen regOutLen regW, .const regStage (hubBuf2Addr w + 1),
        .copy regOutPtr fcHybSaveOut, .copy regAOut fcHybSaveOut, .const fcHybSaveOut 0,
        .bin .sub regALen regOutLen regOne, .bin .div regALen regALen regW, .bin .add regALen regALen regOne ]
    have hP4' : ProgAt p (primCallPC + 34) bPost := by simpa [bPost, copyWordsCode_length, List.length_replicate, Nat.add_assoc] using hP4
    have hP5' : ProgAt p (primCallPC + 42) (copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 42)) := by
      simpa [copyWordsCode_length, List.length_replicate, Nat.add_assoc] using hP5
    have hP6' : ProgAt p (primCallPC + 50) [.jump retPC] := by simpa [copyWordsCode_length, List.length_replicate, Nat.add_assoc] using hP6
    obtain ⟨d03, hpc3, ht3, hmem3, hq3, htc3, hS3_AO, hS3_HW, hS3_Z, hS3_O, hS3_W, hS3_HC, hS3_Cap0, hS3_AP, hS3_AL, hFrS3⟩ :=
      flatHyb_s3_prefix (maxTime := maxTime) hP0a hFit0 hFitB2 c hGInv hpc hCallerR (by omega)
    set s3 := straightCfgRun bPre0 c
    have d311 := straightCfgRun_dnq (w := w) (maxTime := maxTime) bPre1 s3 hP0b hpc3 (by dsimp [bPre1]; omega)
      (by dsimp [bPre1, straightRunOK, straightStepOK]; fsp_simp_regs
          rw [hS3_AL, hS3_W, hS3_O, hNW]; exact ⟨hFitB1, trivial, hFitB1p, by simpa [Nat.add_comm] using hFitWLen, hFitSub, hFitDiv, hFitNW, trivial, trivial⟩)
    set s11 := straightCfgRun bPre1 s3
    have hS11_pc : s11.pc = primCallPC + 11 := by simp [s11, bPre1, straightCfgRun, straightCfgStep, hpc3]
    have hS11_t : s11.time = c.time + 11 := by simp [s11, bPre1, straightCfgRun, straightCfgStep, ht3]
    have hS11_St : s11.data.regs regStage = c.data.regs regAPtr := by dsimp [s11, bPre1]; fsp_simp_regs; exact hS3_AP
    have hS11_OP : s11.data.regs regOutPtr = hubBuf1Addr w + 1 := by dsimp [s11, bPre1]; fsp_simp_regs
    have hS11_AL : s11.data.regs regALen = wordsFor w (c.data.regs regALen) := by dsimp [s11, bPre1]; fsp_simp_regs; rw [hS3_AL, hS3_O, hS3_W, hNW]
    have hS11_One : s11.data.regs regOne = 1 := by dsimp [s11, bPre1]; fsp_simp_regs; exact hS3_O
    have hS11_mem : s11.data.mem = Function.update c.data.mem (hubBuf1Addr w) 0 := by
      dsimp [s11, bPre1]; simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte, hS3_Z, hmem3]
    have hS11_tc : s11.touched = insert (hubBuf1Addr w) c.touched := by
      dsimp [s11, bPre1]; simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte, htc3]
    obtain ⟨s19, eCopy1, hpc19, hmem19, hq19, htc19, ht19, hFr19⟩ :=
      copyWordsCode_exec (spec := HybS0 w ℓ Pt + W_leaf) (w := w) (maxTime := maxTime) flatHyb_copyWordsRegs hP1' s11 hS11_pc hS11_One
        (by rw [hS11_St, hS11_OP, hS11_AL]; left; unfold hubBuf1Addr; omega)
        (by rw [hS11_St, hS11_AL]; unfold Fits; omega) (by rw [hS11_OP, hS11_AL]; unfold Fits hubBuf1Addr; omega)
        (by rw [hS11_AL, hS11_t]; omega)
    let c_sh := RAMCfg.mk (dPC + queryDispatchLen .twoSum + 45) s19.data (s19.time + 1) s19.queries s19.touched
    have eJump : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s19 = ramExec w p maxTime c_sh :=
      (dnq_jump (w := w) (maxTime := maxTime) s19 (by rw [hpc19]; exact hP2' 0 (by simp)) (by rw [hS11_AL, hS11_t] at ht19; omega)).ramExec_eq
    have hPreEq : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s3 = ramExec w p maxTime c_sh :=
      d311.ramExec_eq.trans (eCopy1.trans eJump)
    have hSavedSh : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), IsHubSavedReg hrChain 0 rg → c_sh.data.regs rg = s3.data.regs rg := fun rg hS => by
      change s19.data.regs rg = s3.data.regs rg
      rw [hFr19 rg (fun h => hS (by subst h; simp)) (fun h => hS (by subst h; simp)) (fun h => hS (by subst h; simp))]
      exact straightCfgRun_reg_frame bPre1 s3 rg (by
        simp only [bPre1, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs,
          List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        intro h; exact hS (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    have hMemOutSh : ∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_sh.data.mem a = s3.data.mem a := fun a hOut => by
      change s19.data.mem a = s3.data.mem a; rw [hmem19, hS11_St, hS11_OP, hS11_AL, hS11_mem, hmem3]
      have hne1 : ¬ (hubBuf1Addr w + 1 ≤ a ∧ a < hubBuf1Addr w + 1 + wordsFor w (c.data.regs regALen)) := by unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf1Addr; omega
      have hne0 : a ≠ hubBuf1Addr w := by unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf1Addr; omega
      simp only [copyWordsMem, hne1, ↓reduceIte, Function.update_of_ne hne0]
    have hMemFitsSh : ∀ a, c_sh.data.mem a < 2 ^ w := fun a => by
      change s19.data.mem a < 2 ^ w; rw [hmem19, hS11_St, hS11_OP, hS11_AL, hS11_mem]; dsimp [copyWordsMem]
      split_ifs <;> (simp only [Function.update_apply]; split_ifs; exact Nat.two_pow_pos w; exact hGInv.hMemFits _)
    have hDecSh : BitCodec.decode (α := (HybS0 w ℓ Pt + W_leaf).Domain)
        (unpackWords w c_sh.data.mem (hubBuf1Addr w) (w + c.data.regs regALen)) = some (.inl (.inl ⟨pq⟩), rem) := by
      have h0 : c_sh.data.mem (hubBuf1Addr w) = 0 := by
        change s19.data.mem (hubBuf1Addr w) = 0; rw [hmem19, hS11_OP, hS11_mem]; simp [copyWordsMem]
      rw [unpackWords_zero_word_cons hw0 _ _ _ h0]
      have hUnp1 : unpackWords w c_sh.data.mem (hubBuf1Addr w + 1) (c.data.regs regALen) =
          unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) := by
        unfold unpackWords; congr 1; refine List.flatMap_congr fun j hj => ?_; rw [List.mem_range] at hj; congr 1
        change s19.data.mem (hubBuf1Addr w + 1 + j) = c.data.mem (c.data.regs regAPtr + j)
        rw [hmem19, hS11_St, hS11_OP, hS11_AL, hS11_mem]
        have hIn : hubBuf1Addr w + 1 ≤ hubBuf1Addr w + 1 + j ∧ hubBuf1Addr w + 1 + j < hubBuf1Addr w + 1 + wordsFor w (c.data.regs regALen) := ⟨by omega, by omega⟩
        simp only [copyWordsMem, hIn, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        exact Function.update_of_ne (by unfold hubBuf1Addr; omega) _ _
      rw [hUnp1, hBsEq, decode_hybAdv_zero_word_false hw1 tl, hDecMP]; rfl
    have hCSh_T : c_sh.time ≤ c.time + 19 + 8 * wordsFor w (c.data.regs regALen) := by
      rw [hS11_AL, hS11_t] at ht19; dsimp [c_sh]; omega
    obtain ⟨nextM, hSimM, hPropsM⟩ :=
      flatHybHubMid_exec (ansOut := ansBudgetSum (hybS0CapBudget w ℓ) bChal)
        hMode hCaller H (by decide : (0 : Fin 4).val < modeNumClasses .twoSum) rfl
        s3 c_sh hPreEq hS3_Z hS3_O hS3_HC hS3_AO
        (by rw [hS3_AP, hS3_AL]; unfold hubBuf1Addr; omega)
        (by rw [htc3]; exact hGInv.hTouched) (by rw [hS3_Cap0]; exact hCapPos) (by rw [hS3_Cap0]; exact hGInv.hCapsFit 0)
        rfl
        (by change s19.data.regs (regHubWrap hrChain) = 0
            rw [hFr19 (regHubWrap hrChain) (sysReg_ne_fR _ _ _).symm (sysReg_ne_fR _ _ _).symm (sysReg_ne_fR _ _ _).symm]; dsimp [s11, bPre1]; fsp_simp_regs; exact hS3_HW)
        (by change s19.data.regs regSrcB = w + c.data.regs regALen; rw [hFr19 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))]; dsimp [s11, bPre1]; fsp_simp_regs; rw [hS3_AL, hS3_W, Nat.add_comm])
        (by change s19.data.regs regAOut = s3.data.regs regAOut; rw [hFr19 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))]; dsimp [s11, bPre1]; fsp_simp_regs)
        (by change s19.data.regs (capReg 0) = s3.data.regs (capReg 0); rw [hFr19 _ (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))]; dsimp [s11, bPre1]; fsp_simp_regs)
        hSavedSh hFitWLen (by rw [wordsFor_add_w hw0]; exact hInWords) hMemFitsSh hMemOutSh hDecSh
        (by dsimp [c_sh]; rw [hq19]; exact rfl)
        (by intro x hx; have hx' := htc19 hx; rw [hS11_St, hS11_OP, hS11_AL, hS11_tc] at hx'
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx' ⊢
            rcases hx' with ((rfl | hx0) | hx1) | hx2
            · exact Or.inr ⟨le_rfl, by unfold hubBuf1Addr hubBuf2Addr; omega⟩
            · exact Or.inl (Or.inl (Or.inr (by rw [htc3]; exact hx0)))
            · exact Or.inl (Or.inr (by rw [hS3_AP, hS3_AL]; exact hx1))
            · exact Or.inr ⟨by omega, by unfold hubBuf1Addr at hx2; unfold hubBuf2Addr; omega⟩)
        (by rw [wordsFor_add_w hw0]; omega)
        (fun ans => by
          have hShMP := (shortAnsAt_hybAdv_inl_inl_iff pq ans.1).1 ans.2
          obtain ⟨hFWB, hPB, _, hAT⟩ := hAnsOK ans.1 hShMP
          have hRawEq : BitCodec.encode (⟨.inl (.inl ⟨pq⟩), ans.1⟩ : Σ q' : (HybS0 w ℓ Pt + W_leaf).Domain, (HybS0 w ℓ Pt + W_leaf).Range q') =
              List.replicate w false ++ BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q') := by
            simpa [BitCodec.encode] using encode_hybAdv_sigma_inl_inl (W_leaf := W_leaf) hw1 pq ans.1
          dsimp only; rw [hRawEq, List.length_append, List.length_replicate, packBits_replicate_false_append hw0, List.length_cons, wordsFor_add_w hw0]
          exact ⟨hFWB, by omega, by omega⟩)
    have hPost : ∀ (ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }),
        ∃ c_end : RAMCfg (linkRegs rChain (flatRShift + r_A)),
          let aHyb : { a : (HybS0 w ℓ Pt + W_leaf).Range (.inl (.inl ⟨pq⟩)) // ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal) (.inl (.inl ⟨pq⟩)) a } :=
            ⟨ans.1, (shortAnsAt_hybAdv_inl_inl_iff pq ans.1).2 ans.2⟩
          let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q')
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime (nextM aHyb) = ramExec w p maxTime c_end ∧
          GlobalStateInv w c_end ∧ c_end.pc = retPC ∧ c_end.data.regs regOutLen = bits.length ∧
          c_end.data.regs regAOut = c.data.regs regAOut ∧ c_end.data.regs fcHybSaveOut = 0 ∧
          c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
          (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → c_end.data.regs rg = c.data.regs rg) ∧
          (∀ j (hj : j < (packBits w bits).length), c_end.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
          (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) → c_end.data.mem a = c.data.mem a) ∧
          c_end.queries = c.queries + 1 ∧
          c_end.time ≤ c.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length := by
      intro ans
      let aHyb : { a : (HybS0 w ℓ Pt + W_leaf).Range (.inl (.inl ⟨pq⟩)) // ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal) (.inl (.inl ⟨pq⟩)) a } :=
        ⟨ans.1, (shortAnsAt_hybAdv_inl_inl_iff pq ans.1).2 ans.2⟩
      let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q')
      have hRawEq : BitCodec.encode (⟨.inl (.inl ⟨pq⟩), aHyb.1⟩ : Σ q' : (HybS0 w ℓ Pt + W_leaf).Domain, (HybS0 w ℓ Pt + W_leaf).Range q') = List.replicate w false ++ bits := by
        simpa [aHyb, bits, BitCodec.encode] using encode_hybAdv_sigma_inl_inl (W_leaf := W_leaf) hw1 pq ans.1
      obtain ⟨hFWB, hPB, hOutEnd, hAT⟩ := hAnsOK ans.1 ans.2
      change Fits w (w + bits.length) at hFWB; change 1 + (packBits w bits).length ≤ bankSz w at hPB
      change c.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w at hOutEnd
      change c.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length ≤ maxTime at hAT
      obtain ⟨hpcM, hOLM, hCapM, hSavedM, hMemAnsM, hMemOutM, hMemFitsM, hqM, hTcM, htM⟩ := hPropsM aHyb
      rw [hRetTarget] at hpcM; rw [hRawEq, List.length_append, List.length_replicate] at hOLM
      rw [hRawEq, packBits_replicate_false_append hw0] at hMemAnsM htM; simp only [List.length_cons, wordsFor_add_w hw0] at htM
      have hPL : (packBits w bits).length = wordsFor w bits.length := packBits_length hw0 bits
      have hBitsPos : 1 ≤ bits.length := by change 1 ≤ (false :: _).length; simp
      have hNW_B : (bits.length - 1) / w + 1 = (packBits w bits).length := by
        rw [hPL]; have h := wordsFor_succ hw0 (bits.length - 1); rw [Nat.sub_add_cancel hBitsPos] at h; exact h.symm
      have hM_W : (nextM aHyb).data.regs regW = w := (hSavedM regW (isHubSavedReg_regW hrChain 0)).trans hS3_W
      have hM_O : (nextM aHyb).data.regs regOne = 1 := (hSavedM regOne (isHubSavedReg_regOne hrChain 0)).trans hS3_O
      have hM_SO : (nextM aHyb).data.regs fcHybSaveOut = c.data.regs regAOut :=
        (hSavedM fcHybSaveOut (isHubSavedReg_flatCtrl 0 0 (by decide))).trans (by rw [hFrS3 fcHybSaveOut (isHubSavedReg_flatCtrl 0 0 (by decide))]; simp)
      let m := nextM aHyb
      have dPost := straightCfgRun_dnq (w := w) (maxTime := maxTime) bPost m hP4' hpcM (by dsimp [bPost, m]; omega)
        (by dsimp [bPost, straightRunOK, straightStepOK]; fsp_simp_regs
            rw [hOLM, hM_W, hM_O, Nat.add_sub_cancel_left, hNW_B]
            exact ⟨by unfold Fits at hFWB ⊢; omega, hFitB2p, trivial, trivial, hFit0,
              by unfold Fits at hFWB ⊢; omega, by have := Nat.div_le_self (bits.length - 1) w; unfold Fits at hFWB ⊢; omega,
              by unfold Fits; omega, trivial⟩)
      set p8 := straightCfgRun bPost m
      have hP8_pc : p8.pc = primCallPC + 42 := by
        simp only [p8, bPost, straightCfgRun, straightCfgStep]; change m.pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = _; rw [hpcM]
      have hP8_t : p8.time = m.time + 8 := by simp [p8, bPost, straightCfgRun, straightCfgStep]
      have hP8_St : p8.data.regs regStage = hubBuf2Addr w + 1 := by dsimp [p8, bPost]; fsp_simp_regs
      have hP8_OP : p8.data.regs regOutPtr = c.data.regs regAOut := by dsimp [p8, bPost]; fsp_simp_regs; exact hM_SO
      have hP8_AL : p8.data.regs regALen = (packBits w bits).length := by dsimp [p8, bPost]; fsp_simp_regs; rw [hOLM, hM_W, hM_O, Nat.add_sub_cancel_left, hNW_B]
      have hP8_One : p8.data.regs regOne = 1 := by dsimp [p8, bPost]; fsp_simp_regs; exact hM_O
      obtain ⟨p16, eCopy2, hpc50, hmem50, hq50, htc50, ht50, hFr50⟩ :=
        copyWordsCode_exec (spec := HybS0 w ℓ Pt + W_leaf) (w := w) (maxTime := maxTime) flatHyb_copyWordsRegs hP5' p8 hP8_pc hP8_One
          (by rw [hP8_St, hP8_OP, hP8_AL]; right; unfold hubBuf2Addr; omega)
          (by rw [hP8_St, hP8_AL]; unfold Fits hubBuf2Addr; omega) (by rw [hP8_OP, hP8_AL]; unfold Fits; omega)
          (by rw [hP8_AL, hP8_t]; dsimp [m]; omega)
      let c_end := RAMCfg.mk retPC p16.data (p16.time + 1) p16.queries p16.touched
      have eRet : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p16 = ramExec w p maxTime c_end :=
        (dnq_jump (w := w) (maxTime := maxTime) p16 (by rw [hpc50]; exact hP6' 0 (by simp)) (by rw [hP8_AL, hP8_t] at ht50; dsimp [m] at ht50; omega)).ramExec_eq
      have hFrEnd : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → c_end.data.regs rg = c.data.regs rg := fun rg hS hneSO => by
        change p16.data.regs rg = c.data.regs rg
        rw [hFr50 rg (fun h => hS (by subst h; simp)) (fun h => hS (by subst h; simp)) (fun h => hS (by subst h; simp))]
        rw [straightCfgRun_reg_frame bPost m rg (by
          simp only [bPost, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs,
            List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
          intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hS (by simp)
          · exact hS (by simp)
          · exact hS (by simp)
          · exact hS (by simp)
          · exact hneSO rfl
          · exact hS (by simp)
          · exact hS (by simp)
          · exact hS (by simp))]
        rw [hSavedM rg hS, hFrS3 rg hS]; simp [hneSO]
      have hEndCap0 : c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 := by
        change p16.data.regs (capReg 0) = _
        rw [hFr50 _ (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))]
        dsimp [p8, bPost]; fsp_simp_regs; rw [hCapM, hS3_Cap0]
      have hGEnd := flatHyb_mkGEnd hGInv hEndCap0 hFrEnd
        (fun a => by change p16.data.mem a < 2 ^ w; rw [hmem50, hP8_St, hP8_OP, hP8_AL]; dsimp [copyWordsMem]; split_ifs <;> exact hMemFitsM _)
        (fun a ha => by have h1 := htc50 ha; rw [hP8_St, hP8_OP, hP8_AL] at h1; simp only [Finset.mem_union, Finset.mem_Ico] at h1
                        rcases h1 with (ha0 | ha1) | ha2; exact hTcM a ha0; (unfold hubBuf2Addr at ha1; omega); omega)
      refine ⟨c_end, dPost.ramExec_eq.trans (eCopy2.trans eRet), hGEnd, rfl,
        by change p16.data.regs regOutLen = bits.length; rw [hFr50 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))]; dsimp [p8, bPost]; fsp_simp_regs; rw [hOLM, hM_W, Nat.add_sub_cancel_left],
        by change p16.data.regs regAOut = c.data.regs regAOut; rw [hFr50 _ (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))]; dsimp [p8, bPost]; fsp_simp_regs; exact hM_SO,
        by change p16.data.regs fcHybSaveOut = 0; rw [hFr50 fcHybSaveOut (flatCtrl_ne_sys 0 (by decide) 19 (by decide)) (flatCtrl_ne_sys 0 (by decide) 16 (by decide)) (flatCtrl_ne_sys 0 (by decide) 17 (by decide))]; dsimp [p8, bPost]; fsp_simp_regs,
        hEndCap0, hFrEnd,
        fun j hj => by
          change j < (packBits w bits).length at hj
          change p16.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]
          rw [hmem50, hP8_St, hP8_OP, hP8_AL]
          have hIn : c.data.regs regAOut ≤ c.data.regs regAOut + j ∧ c.data.regs regAOut + j < c.data.regs regAOut + (packBits w bits).length := ⟨by omega, by omega⟩
          simp only [copyWordsMem, hIn, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          have hm := hMemAnsM (j + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at hm
          change m.data.mem (hubBuf2Addr w + 1 + j) = (packBits w bits)[j]
          rw [show hubBuf2Addr w + 1 + j = hubBuf2Addr w + (j + 1) by omega]; exact hm,
        fun a hOutH hOutA => by
          change a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a at hOutA
          change p16.data.mem a = c.data.mem a; rw [hmem50, hP8_St, hP8_OP, hP8_AL]
          have hNA : ¬ (c.data.regs regAOut ≤ a ∧ a < c.data.regs regAOut + (packBits w bits).length) := by omega
          simp only [copyWordsMem, hNA, ↓reduceIte]; exact hMemOutM a hOutH,
        by dsimp [c_end]; rw [hq50, show p8.queries = m.queries from rfl, hqM, hq3],
        by change c_end.time ≤ c.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length
           rw [hP8_AL, hP8_t] at ht50; dsimp [c_end, m] at ht50 ⊢; omega⟩
    let nextC := fun ans => Classical.choose (hPost ans)
    refine ⟨nextC, ?_, fun ans => (Classical.choose_spec (hPost ans)).2⟩
    rw [d03.ramExec_eq, hSimM, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun aHyb => ?_
    simp only [Function.comp_def, pure_bind]
    exact congrArg (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)))
      (Classical.choose_spec (hPost ⟨aHyb.1, (shortAnsAt_hybAdv_inl_inl_iff pq aHyb.1).1 aHyb.2⟩)).1

set_option maxHeartbeats 1200000 in
/-- PRG-coin-mode (`.one`, `isCoin = true`) `FlatHybMPrimEnv` for `HybS0 w ℓ Pt`. -/
@[expose] def flatHybMPrimEnv_coin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) :
    FlatHybMPrimEnv (Pt := Pt) w ℓ (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne where
  isCoin := true
  simMPrim pq :=
    let qH : (HybS0 w ℓ Pt).Domain := .inl ⟨pq⟩
    (fun (ans : { a : (HybS0 w ℓ Pt).Range qH // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) qH a }) =>
      ⟨ans.1, (shortAnsAt_hybCoin_inl_iff pq ans.1).1 ans.2⟩) <$>
      (OracleSpec.query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (.inr qH) :
        OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          { a : (HybS0 w ℓ Pt).Range qH // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) qH a })
  hSimQB pq K cap0 cap1 h0 h1 := by
    let qH : (HybS0 w ℓ Pt).Domain := .inl ⟨pq⟩
    dsimp only at h0 h1; rw [map_eq_bind_pure_comp, bind_assoc] at h0 h1
    obtain ⟨hPos0, hN0⟩ := isQueryBoundP_inr_step (spec := specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (liftPred (clsPredOne 0)) qH _ cap0 h0
    obtain ⟨_, hN1⟩ := isQueryBoundP_inr_step (spec := specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (liftPred (clsPredOne 1)) qH _ cap1 h1
    have hT0 : liftPred (clsPredOne 0) (.inr qH) = true := rfl
    have hT1 : liftPred (clsPredOne 1) (.inr qH) = false := rfl
    simp only [hT0, ↓reduceIte, Function.comp_def, pure_bind] at hPos0 hN0
    simp only [hT1, Bool.false_eq_true, ↓reduceIte, Function.comp_def, pure_bind] at hN1
    exact ⟨hPos0 trivial, fun a => ⟨hN0 ⟨a.1, (shortAnsAt_hybCoin_inl_iff pq a.1).2 a.2⟩, hN1 ⟨a.1, (shortAnsAt_hybCoin_inl_iff pq a.1).2 a.2⟩⟩⟩
  exec_mprim := fun {_} {G_other} {_} {_} {r_A slotWords maxTime abortPC dPC faultPC callerID primCallPC retPC}
      {retTargets p} G_geom hMode hCaller hRetTarget H hProgCall pq rem c hGInv hpc hCallerR hCapPos
      hInEnd hFitWLen hInWords hDec hAnsOK hPreTime => by
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hw1 : 1 ≤ w := by omega
    have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
    have hPow := G_geom.pow_eq
    have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    obtain ⟨tl, hBsEq, hDecMP⟩ := head_false_of_decode_inl_f hDec
    have hLenEq : c.data.regs regALen = tl.length + 1 := by
      have h1 := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
      rw [hBsEq] at h1; simp at h1; omega
    have hDivLe : (c.data.regs regALen - 1) / w + 1 = wordsFor w (c.data.regs regALen) := by
      have h := wordsFor_succ hw0 tl.length; rw [hLenEq, Nat.add_sub_cancel]; exact h.symm
    have hFitB1 : Fits w (hubBuf1Addr w) := by unfold Fits hubBuf1Addr; omega
    have hFitB1p : Fits w (hubBuf1Addr w + 1) := by unfold Fits hubBuf1Addr; omega
    have hFitB2 : Fits w (hubBuf2Addr w) := by unfold Fits hubBuf2Addr; omega
    have hFitB2p : Fits w (hubBuf2Addr w + 1) := by unfold Fits hubBuf2Addr; omega
    have hFit0 : Fits w 0 := Nat.two_pow_pos w
    dsimp only [flatHybCallCode] at hProgCall; simp only [↓reduceIte] at hProgCall
    obtain ⟨hP03, hP4⟩ := ProgAt.split_append hProgCall
    obtain ⟨hP02, hP3⟩ := ProgAt.split_append hP03
    obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP02
    obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
    let bPre0 : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
      [ .copy fcHybSaveOut regAOut, .const (regHubWrap hrChain) 0, .const regAOut (hubBuf2Addr w) ]
    let bPre1 : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
      [ .const regTmp1 (hubBuf1Addr w), .store regTmp1 regZero,
        .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (hubBuf1Addr w + 1) ]
    obtain ⟨hP0a, hP0b⟩ := ProgAt.split_append (s₁ := bPre0) (by simpa [bPre0, bPre1] using hP0)
    have hP1' : ProgAt p (primCallPC + 8) (wordShiftRight1PackCode (primCallPC + 8)) := by simpa using hP1
    let bPost : RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
      [ .const regOutPtr (hubBuf2Addr w + 1), .bin .sub regOutLen regOutLen regW,
        .copy regStage fcHybSaveOut, .copy regAOut fcHybSaveOut, .const fcHybSaveOut 0, .const regPaused 0 ]
    have hP2' : ProgAt p (primCallPC + 32) ([ .bin .add regSrcB regSrcB regW, .jump (dPC + queryDispatchLen .one + 45) ] ++ bPost) := by
      simpa [bPost, wordShiftRight1PackCode_length, Nat.add_assoc] using hP2
    obtain ⟨hP2a, hP2b⟩ := ProgAt.split_append hP2'
    have hP3' : ProgAt p (primCallPC + 40) (wordShiftLeft1Code (primCallPC + 40)) := by
      simpa [wordShiftRight1PackCode_length, Nat.add_assoc] using hP3
    have hP4' : ProgAt p (primCallPC + 66) ([.copy regOutLen regSrcB] ++ [.jump retPC]) := by
      simpa [wordShiftRight1PackCode_length, wordShiftLeft1Code_length, Nat.add_assoc] using hP4
    obtain ⟨d03, hpc3, ht3, hmem3, hq3, htc3, hS3_AO, hS3_HW, hS3_Z, hS3_O, hS3_W, hS3_HC, hS3_Cap0, hS3_AP, hS3_AL, hFrS3⟩ :=
      flatHyb_s3_prefix (maxTime := maxTime) hP0a hFit0 hFitB2 c hGInv hpc hCallerR (by omega)
    set s3 := straightCfgRun bPre0 c
    have d38 := straightCfgRun_dnq (w := w) (maxTime := maxTime) bPre1 s3 hP0b hpc3 (by dsimp [bPre1]; omega)
      ⟨hFitB1, trivial, trivial, trivial, hFitB1p, trivial⟩
    set s8 := straightCfgRun bPre1 s3
    have hS8_pc : s8.pc = primCallPC + 8 := by simp [s8, bPre1, straightCfgRun, straightCfgStep, hpc3]
    have hS8_t : s8.time = c.time + 8 := by simp [s8, bPre1, straightCfgRun, straightCfgStep, ht3]
    have hS8_Z : s8.data.regs regZero = 0 := by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3_Z
    have hS8_O : s8.data.regs regOne = 1 := by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3_O
    have hS8_W : s8.data.regs regW = w := by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3_W
    have hS8_OP : s8.data.regs regOutPtr = c.data.regs regAPtr := by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3_AP
    have hS8_OL : s8.data.regs regOutLen = c.data.regs regALen := by dsimp [s8, bPre1]; fsp_simp_regs; exact hS3_AL
    have hS8_St : s8.data.regs regStage = hubBuf1Addr w + 1 := by dsimp [s8, bPre1]; fsp_simp_regs
    have hS8_mem : s8.data.mem = Function.update c.data.mem (hubBuf1Addr w) 0 := by
      dsimp [s8, bPre1]; simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte, hS3_Z, hmem3]
    have hS8_tc : s8.touched = insert (hubBuf1Addr w) c.touched := by
      dsimp [s8, bPre1]; simp only [straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte, htc3]
    have hS8_Unp : unpackWords w s8.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = false :: tl := by
      rw [← hBsEq, hS8_mem]; exact unpackWords_congr w _ _ fun j _ => Function.update_of_ne (by unfold hubBuf1Addr; omega) _ _
    have hS8_MF : ∀ a, s8.data.mem a < 2 ^ w := fun a => by
      rw [hS8_mem]; simp only [Function.update_apply]; split_ifs; exact Nat.two_pow_pos w; exact hGInv.hMemFits _
    have hWFTlLe : wordsFor w tl.length ≤ wordsFor w (c.data.regs regALen) := wordsFor_mono w (by omega)
    obtain ⟨s32, eShr, hpc32, hSt32, hSB32, hmem32, hq32, htc32, ht32, hFr32⟩ :=
      wordShiftRight1PackCode_exec (spec := HybS0 w ℓ Pt) (maxTime := maxTime) hw2 hP1' s8 hS8_pc hS8_Z hS8_O hS8_W
        (by rw [hS8_OL, hLenEq]; omega) (by rw [hS8_OL]; unfold Fits at hFitWLen ⊢; omega) (fun j _ => hS8_MF _)
        (by rw [hS8_OP, hS8_OL, hS8_St]; left; unfold hubBuf1Addr; omega) (by rw [hS8_OP, hS8_OL]; unfold Fits; omega)
        (by rw [hS8_St, hS8_OL]; unfold Fits hubBuf1Addr; have : wordsFor w (c.data.regs regALen - 1) ≤ wordsFor w (c.data.regs regALen) := wordsFor_mono w (by omega); omega)
        (by rw [hS8_OL, hS8_t]; omega)
    rw [hS8_St] at hSt32; rw [hS8_OL] at hSB32 ht32; rw [hS8_OP, hS8_OL, hS8_St, hS8_Unp] at hmem32; rw [hS8_OP, hS8_OL, hS8_St] at htc32
    simp only [List.drop_succ_cons, List.drop_zero] at hmem32; rw [hLenEq, Nat.add_sub_cancel] at hSB32
    have hW32 : s32.data.regs regW = w := (hFr32 regW (by simp [sysReg_ne])).trans hS8_W
    have dAddJ := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.bin .add regSrcB regSrcB regW] s32
      (by simpa using hP2a) hpc32 (by simp; rw [hS8_t] at ht32; omega)
      ⟨by dsimp [straightStepOK, RAMBinOp.eval]; rw [hSB32, hW32]; unfold Fits at hFitWLen ⊢; omega, trivial⟩
    set c_sh := RAMCfg.mk (dPC + queryDispatchLen .one + 45) (straightCfgRun [.bin .add regSrcB regSrcB regW] s32).data
      ((straightCfgRun [.bin .add regSrcB regSrcB regW] s32).time + 1) (straightCfgRun [.bin .add regSrcB regSrcB regW] s32).queries
      (straightCfgRun [.bin .add regSrcB regSrcB regW] s32).touched
    have hPreEq : ramExec (spec := HybS0 w ℓ Pt) w p maxTime s3 = ramExec w p maxTime c_sh :=
      d38.ramExec_eq.trans (eShr.trans dAddJ.ramExec_eq)
    have hSavedSh : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), IsHubSavedReg hrChain 0 rg → c_sh.data.regs rg = s3.data.regs rg := fun rg hS => by
      dsimp [c_sh]; simp only [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne (fun h => hS (by subst h; simp) : rg ≠ regSrcB)]
      rw [hFr32 rg (by intro hm; exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))]
      exact straightCfgRun_reg_frame bPre1 s3 rg (by
        simp only [bPre1, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs,
          List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        intro h; exact hS (by rcases h with rfl | rfl | rfl | rfl <;> simp))
    have hMemOutSh : ∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_sh.data.mem a = s3.data.mem a := fun a hOut => by
      change s32.data.mem a = s3.data.mem a
      rw [hmem32, writeWords_out _ _ _ a (by rw [packBits_length hw0]; unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf1Addr; omega), hS8_mem, hmem3]
      exact Function.update_of_ne (by unfold hubBuf1Addr hubBuf2Addr at hOut; unfold hubBuf1Addr; omega) _ _
    have hMemFitsSh : ∀ a, c_sh.data.mem a < 2 ^ w := fun a => by change s32.data.mem a < 2 ^ w; rw [hmem32]; exact writeWords_packBits_lt hS8_MF _ _ a
    have hDecSh : BitCodec.decode (α := (HybS0 w ℓ Pt).Domain) (unpackWords w c_sh.data.mem (hubBuf1Addr w) (w + tl.length)) = some (.inl ⟨pq⟩, rem) := by
      have h0 : c_sh.data.mem (hubBuf1Addr w) = 0 := by
        change s32.data.mem (hubBuf1Addr w) = 0; rw [hmem32, writeWords_out _ _ _ _ (Or.inl (by omega)), hS8_mem]; simp
      rw [unpackWords_zero_word_cons hw0 _ _ _ h0, show unpackWords w c_sh.data.mem (hubBuf1Addr w + 1) tl.length = tl by change unpackWords w s32.data.mem _ _ = _; rw [hmem32]; exact unpackWords_writeWords_packBits hw0 _ _ tl, decode_hybCoin_zero_word hw1 tl, hDecMP]; rfl
    have hCSh_T : c_sh.time ≤ c.time + 22 + 11 * wordsFor w (c.data.regs regALen) := by
      dsimp [c_sh, straightCfgRun, straightCfgStep]; rw [hS8_t] at ht32; omega
    obtain ⟨nextM, hSimM, hPropsM⟩ :=
      flatHybHubMid_exec (ansOut := hybS0CapBudget w ℓ)
        hMode hCaller H (by decide : (0 : Fin 4).val < modeNumClasses .one) rfl
        s3 c_sh hPreEq hS3_Z hS3_O hS3_HC hS3_AO
        (by rw [hS3_AP, hS3_AL]; unfold hubBuf1Addr; omega)
        (by rw [htc3]; exact hGInv.hTouched) (by rw [hS3_Cap0]; exact hCapPos) (by rw [hS3_Cap0]; exact hGInv.hCapsFit 0)
        rfl
        (by dsimp [c_sh]; fsp_simp_regs; rw [hFr32 (regHubWrap hrChain) (by simp [regHubWrap, sysReg, fR, Fin.ext_iff])]; dsimp [s8, bPre1]; fsp_simp_regs; exact hS3_HW)
        (by dsimp [c_sh]; fsp_simp_regs; rw [hSB32, hW32, Nat.add_comm])
        (by dsimp [c_sh]; fsp_simp_regs; rw [hFr32 regAOut (by simp [sysReg_ne])]; dsimp [s8, bPre1]; fsp_simp_regs)
        (by dsimp [c_sh]; fsp_simp_regs; rw [hFr32 (capReg 0) (by simp [capReg_ne_sys])]; dsimp [s8, bPre1]; fsp_simp_regs)
        hSavedSh (by unfold Fits at hFitWLen ⊢; omega) (by rw [wordsFor_add_w hw0]; omega)
        hMemFitsSh hMemOutSh hDecSh (by dsimp [c_sh, straightCfgRun, straightCfgStep]; rw [hq32]; exact rfl)
        (by intro x hx; have hx' := htc32 hx; rw [hS8_tc] at hx'
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx' ⊢
            rcases hx' with ((rfl | hx0) | hx1) | hx2
            · exact Or.inr ⟨le_rfl, by unfold hubBuf1Addr hubBuf2Addr; omega⟩
            · exact Or.inl (Or.inl (Or.inr (by rw [htc3]; exact hx0)))
            · exact Or.inl (Or.inr (by rw [hS3_AP, hS3_AL]; exact hx1))
            · rw [hLenEq, Nat.add_sub_cancel] at hx2; exact Or.inr ⟨by omega, by unfold hubBuf1Addr at hx2; unfold hubBuf2Addr; omega⟩)
        (by rw [wordsFor_add_w hw0]; omega)
        (fun ans => by
          have hShMP := (shortAnsAt_hybCoin_inl_iff pq ans.1).1 ans.2
          obtain ⟨hFWB, hPB, _, hAT⟩ := hAnsOK ans.1 hShMP
          let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q')
          change Fits w (w + bits.length) at hFWB; change 1 + (packBits w bits).length ≤ bankSz w at hPB
          change c.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length ≤ maxTime at hAT
          let ansTail := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')
          have hBitsEq : bits = false :: ansTail := rfl
          have hRawEq : BitCodec.encode (⟨.inl ⟨pq⟩, ans.1⟩ : Σ q' : (HybS0 w ℓ Pt).Domain, (HybS0 w ℓ Pt).Range q') = List.replicate w false ++ ansTail :=
            encode_hybCoin_sigma_inl hw1 pq ans.1
          have hPLLe : (packBits w ansTail).length ≤ (packBits w bits).length := by rw [packBits_length hw0, packBits_length hw0, hBitsEq]; exact wordsFor_mono w (by simp)
          dsimp only; rw [hRawEq, List.length_append, List.length_replicate, packBits_replicate_false_append hw0, List.length_cons, wordsFor_add_w hw0]
          have hLenLe : ansTail.length ≤ bits.length := by rw [hBitsEq]; simp
          exact ⟨by unfold Fits at hFWB ⊢; omega, by omega, by omega⟩)
    have hPost : ∀ (ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }),
        ∃ c_end : RAMCfg (linkRegs rChain (flatRShift + r_A)),
          let aHyb : { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (.inl ⟨pq⟩) a } :=
            ⟨ans.1, (shortAnsAt_hybCoin_inl_iff pq ans.1).2 ans.2⟩
          let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q')
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime (nextM aHyb) = ramExec w p maxTime c_end ∧
          GlobalStateInv w c_end ∧ c_end.pc = retPC ∧ c_end.data.regs regOutLen = bits.length ∧
          c_end.data.regs regAOut = c.data.regs regAOut ∧ c_end.data.regs fcHybSaveOut = 0 ∧
          c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
          (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → c_end.data.regs rg = c.data.regs rg) ∧
          (∀ j (hj : j < (packBits w bits).length), c_end.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
          (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) → c_end.data.mem a = c.data.mem a) ∧
          c_end.queries = c.queries + 1 ∧
          c_end.time ≤ c.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length := by
      intro ans
      let aHyb : { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (.inl ⟨pq⟩) a } :=
        ⟨ans.1, (shortAnsAt_hybCoin_inl_iff pq ans.1).2 ans.2⟩
      let ansTail := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')
      let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G_other).Domain, (MPrimGA ℓ Pt + G_other).Range q')
      have hBitsEq : bits = false :: ansTail := rfl
      have hRawEq : BitCodec.encode (⟨.inl ⟨pq⟩, aHyb.1⟩ : Σ q' : (HybS0 w ℓ Pt).Domain, (HybS0 w ℓ Pt).Range q') = List.replicate w false ++ ansTail :=
        encode_hybCoin_sigma_inl hw1 pq ans.1
      have hDivP1 : ansTail.length / w + 1 = (packBits w bits).length := by
        rw [packBits_length hw0, hBitsEq, List.length_cons]; exact (wordsFor_succ hw0 ansTail.length).symm
      obtain ⟨hFWB, hPB, hOutEnd, hAT⟩ := hAnsOK ans.1 ans.2
      change Fits w (w + bits.length) at hFWB; change 1 + (packBits w bits).length ≤ bankSz w at hPB
      change c.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w at hOutEnd
      change c.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length ≤ maxTime at hAT
      obtain ⟨hpcM, hOLM, hCapM, hSavedM, hMemAnsM, hMemOutM, hMemFitsM, hqM, hTcM, htM⟩ := hPropsM aHyb
      rw [hRetTarget] at hpcM; rw [hRawEq, List.length_append, List.length_replicate] at hOLM
      rw [hRawEq, packBits_replicate_false_append hw0] at hMemAnsM htM; simp only [List.length_cons, wordsFor_add_w hw0] at htM
      have hPLLe : (packBits w ansTail).length ≤ (packBits w bits).length := by rw [packBits_length hw0, packBits_length hw0, hBitsEq]; exact wordsFor_mono w (by simp)
      have hM_W : (nextM aHyb).data.regs regW = w := (hSavedM regW (isHubSavedReg_regW hrChain 0)).trans hS3_W
      have hM_Z : (nextM aHyb).data.regs regZero = 0 := (hSavedM regZero (isHubSavedReg_regZero hrChain 0)).trans hS3_Z
      have hM_O : (nextM aHyb).data.regs regOne = 1 := (hSavedM regOne (isHubSavedReg_regOne hrChain 0)).trans hS3_O
      have hM_SO : (nextM aHyb).data.regs fcHybSaveOut = c.data.regs regAOut :=
        (hSavedM fcHybSaveOut (isHubSavedReg_flatCtrl 0 0 (by decide))).trans (by rw [hFrS3 fcHybSaveOut (isHubSavedReg_flatCtrl 0 0 (by decide))]; simp)
      let m := nextM aHyb
      have hP2b' : ProgAt p (primCallPC + 34) bPost := by simpa [Nat.add_assoc] using hP2b
      have dPost := straightCfgRun_dnq (w := w) (maxTime := maxTime) bPost m hP2b' hpcM (by dsimp [bPost, m]; omega)
        (by dsimp [bPost, straightRunOK, straightStepOK]; fsp_simp_regs; rw [hOLM, hM_W, Nat.add_sub_cancel_left]
            exact ⟨hFitB2p, by have : ansTail.length ≤ bits.length := by rw [hBitsEq]; simp
                               unfold Fits at hFWB ⊢; omega, trivial, trivial, hFit0, hFit0, trivial⟩)
      set p6 := straightCfgRun bPost m
      have hP6_pc : p6.pc = primCallPC + 40 := by
        simp only [p6, bPost, straightCfgRun, straightCfgStep]; change m.pc + 1 + 1 + 1 + 1 + 1 + 1 = _; rw [hpcM]
      have hP6_t : p6.time = m.time + 6 := by simp [p6, bPost, straightCfgRun, straightCfgStep]
      have hP6_Z : p6.data.regs regZero = 0 := by dsimp [p6, bPost]; fsp_simp_regs; exact hM_Z
      have hP6_O : p6.data.regs regOne = 1 := by dsimp [p6, bPost]; fsp_simp_regs; exact hM_O
      have hP6_W : p6.data.regs regW = w := by dsimp [p6, bPost]; fsp_simp_regs; exact hM_W
      have hP6_OP : p6.data.regs regOutPtr = hubBuf2Addr w + 1 := by dsimp [p6, bPost]; fsp_simp_regs
      have hP6_OL : p6.data.regs regOutLen = ansTail.length := by dsimp [p6, bPost]; fsp_simp_regs; rw [hOLM, hM_W, Nat.add_sub_cancel_left]
      have hP6_St : p6.data.regs regStage = c.data.regs regAOut := by dsimp [p6, bPost]; fsp_simp_regs; exact hM_SO
      have hP6_Pa : p6.data.regs regPaused = 0 := by dsimp [p6, bPost]; fsp_simp_regs
      have hP6_Unp : unpackWords w p6.data.mem (hubBuf2Addr w + 1) ansTail.length = ansTail :=
        (unpackWords_congr w _ _ fun j hj => by
          have hj' : j < (packBits w ansTail).length := by rw [packBits_length hw0]; exact hj
          rw [writeWords_in _ _ _ j hj']
          have hm := hMemAnsM (j + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at hm
          change m.data.mem (hubBuf2Addr w + 1 + j) = (packBits w ansTail)[j]
          rw [show hubBuf2Addr w + 1 + j = hubBuf2Addr w + (j + 1) by omega]; exact hm).trans
          (unpackWords_writeWords_packBits hw0 (fun _ => 0) (hubBuf2Addr w + 1) ansTail)
      obtain ⟨p32, eShl, hpc66, hSt66, hSB66, hmem66, hq66, htc66, ht66, hFr66⟩ :=
        wordShiftLeft1Code_exec (spec := HybS0 w ℓ Pt) (maxTime := maxTime) hw2 hP3' false p6 hP6_pc hP6_Z hP6_O hP6_W hP6_Pa
          (by rw [hP6_OL]; have : ansTail.length + 1 = bits.length := by rw [hBitsEq]; simp
              unfold Fits at hFWB ⊢; omega) (fun j _ => hMemFitsM _)
          (by rw [hP6_OP, hP6_OL, hP6_St, hDivP1]; right; unfold hubBuf2Addr; omega)
          (by rw [hP6_OP, hP6_OL, ← packBits_length hw0]; unfold Fits hubBuf2Addr; omega)
          (by rw [hP6_St, hP6_OL, hDivP1]; unfold Fits; omega) (by rw [hP6_OL, hP6_t]; dsimp [m]; omega)
      rw [hP6_St] at hSt66; rw [hP6_OL] at hSB66 ht66; rw [hP6_OP, hP6_OL, hP6_St, hP6_Unp] at hmem66; rw [hP6_OP, hP6_OL, hP6_St] at htc66
      have dEnd := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.copy regOutLen regSrcB] p32 hP4' hpc66
        (by simp; rw [hP6_t] at ht66; dsimp [m] at ht66; omega) ⟨trivial, trivial⟩
      set c_end := RAMCfg.mk retPC (straightCfgRun [.copy regOutLen regSrcB] p32).data
        ((straightCfgRun [.copy regOutLen regSrcB] p32).time + 1) (straightCfgRun [.copy regOutLen regSrcB] p32).queries
        (straightCfgRun [.copy regOutLen regSrcB] p32).touched
      have hFrEnd : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → c_end.data.regs rg = c.data.regs rg := fun rg hS hneSO => by
        dsimp [c_end]; simp only [straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne (fun h => hS (by subst h; simp) : rg ≠ regOutLen)]
        rw [hFr66 rg (by intro hm; exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))]
        rw [straightCfgRun_reg_frame bPost m rg (by
          simp only [bPost, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs,
            List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
          intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hS (by simp)
          · exact hS (by simp)
          · exact hS (by simp)
          · exact hS (by simp)
          · exact hneSO rfl
          · exact hS (by simp))]
        rw [hSavedM rg hS, hFrS3 rg hS]; simp [hneSO]
      have hEndCap0 : c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 := by
        dsimp [c_end]; fsp_simp_regs; rw [hFr66 (capReg 0) (by simp [capReg_ne_sys])]; dsimp [p6, bPost]; fsp_simp_regs; rw [hCapM, hS3_Cap0]
      have hGEnd := flatHyb_mkGEnd hGInv hEndCap0 hFrEnd
        (fun a => by change p32.data.mem a < 2 ^ w; rw [hmem66]; exact writeWords_packBits_lt hMemFitsM _ _ a)
        (fun a ha => by have h1 := htc66 ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
                        rcases h1 with (ha0 | ha1) | ha2; exact hTcM a ha0; (rw [← packBits_length hw0] at ha1; unfold hubBuf2Addr at ha1; omega); (rw [hDivP1] at ha2; omega))
      refine ⟨c_end, dPost.ramExec_eq.trans (eShl.trans dEnd.ramExec_eq), hGEnd, rfl,
        by dsimp [c_end]; fsp_simp_regs; rw [hSB66]; change ansTail.length + 1 = (false :: ansTail).length; simp,
        by dsimp [c_end]; fsp_simp_regs; rw [hFr66 regAOut (by simp [sysReg_ne])]; dsimp [p6, bPost]; fsp_simp_regs; exact hM_SO,
        by dsimp [c_end]; fsp_simp_regs; rw [hFr66 fcHybSaveOut (by simp [fcHybSaveOut, flatCtrl, sysReg, fA, Fin.ext_iff])]; dsimp [p6, bPost]; fsp_simp_regs,
        hEndCap0, hFrEnd,
        fun j hj => by change p32.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]; rw [hmem66, ← hBitsEq]; exact writeWords_in _ _ _ j hj,
        fun a hOutH hOutA => by change p32.data.mem a = c.data.mem a; rw [hmem66, ← hBitsEq, writeWords_out _ _ _ a hOutA]; exact hMemOutM a hOutH,
        by dsimp [c_end, straightCfgRun, straightCfgStep]; rw [hq66, show p6.queries = m.queries from rfl, hqM, hq3],
        by change c_end.time ≤ c.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length
           dsimp [c_end, straightCfgRun, straightCfgStep]; rw [hP6_t] at ht66; dsimp [m] at ht66; omega⟩
    let nextC := fun ans => Classical.choose (hPost ans)
    refine ⟨nextC, ?_, fun ans => (Classical.choose_spec (hPost ans)).2⟩
    rw [d03.ramExec_eq, hSimM, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun aHyb => ?_
    simp only [Function.comp_def, pure_bind]
    exact congrArg (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)))
      (Classical.choose_spec (hPost ⟨aHyb.1, (shortAnsAt_hybCoin_inl_iff pq aHyb.1).1 aHyb.2⟩)).1

end FlatHybCallShim

/-! ## §4. Bank-`0..3` Shared Glue Gadgets & Tight `step2AdvSubSharedTight` -/

section SharedGadgetsAndStep2

/-- `2`-instruction empty-input loader for `ramLoad w snap []`: sets `mem[bankBase] := 0`. -/
@[expose] def flatLoadEmptyCode {r_A : ℕ} (bankBase : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  [ .const regTmp1 bankBase,
    .store regTmp1 regZero ]

@[simp] theorem flatLoadEmptyCode_length {r_A : ℕ} (bankBase : ℕ) :
    (flatLoadEmptyCode (r_A := r_A) bankBase).length = 2 := rfl

theorem flatLoadEmptyCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (bankBase : ℕ) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (flatLoadEmptyCode bankBase) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [flatLoadEmptyCode, ProgAllowed, InstrAllowed, p16]

theorem flatLoadEmptyCode_progSmallC {r_A bankBase : ℕ} (hB : bankBase < immCapC) :
    ProgSmallC (flatLoadEmptyCode (r_A := r_A) bankBase) := by
  simp [flatLoadEmptyCode, ProgSmallC, InstrSmallC, regSmall_sys, hB]

theorem flatLoadEmptyCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime bankBase basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hProg : ProgAt p basePC (flatLoadEmptyCode bankBase))
    (hFitB : Fits w bankBase)
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = basePC) (hZero : c.data.regs regZero = 0)
    (hTime : c.time + 2 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 2 ∧ c'.data.mem = Function.update c.data.mem bankBase 0 ∧
      c'.queries = c.queries ∧ c'.touched = insert bankBase c.touched ∧ c'.time = c.time + 2 ∧
      ∀ rg, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  have d := straightCfgRun_dnq (w := w) (maxTime := maxTime) (flatLoadEmptyCode bankBase) c hProg hpc (by simp; omega) ⟨hFitB, trivial, trivial⟩
  exact ⟨_, d.ramExec_eq, by simp [flatLoadEmptyCode, straightCfgRun, straightCfgStep, hpc],
    by simp only [flatLoadEmptyCode, straightCfgRun, straightCfgStep, RAMData.set, reg_update_apply, sysReg_val, Nat.reduceEqDiff, ↓reduceIte, hZero],
    rfl, by simp [flatLoadEmptyCode, straightCfgRun, straightCfgStep, RAMData.set], by simp [flatLoadEmptyCode, straightCfgRun, straightCfgStep],
    fun rg hne => straightCfgRun_reg_frame _ c rg (by simp [flatLoadEmptyCode, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, hne])⟩

/-- `5`-instruction 1-bit static-`flip` loader for `R_pref.resumeP`: sets `mem[bankBase] := 1`,
`mem[bankBase + 1] := if flip then 1 else 0` (`packBits w [flip]`). -/
@[expose] def flatLoadFlipCode {r_A : ℕ} (bankBase : ℕ) (flip : Bool) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .const regTmp1 bankBase,
    .store regTmp1 regOne,
    .bin .add regTmp1 regTmp1 regOne,
    .const regTmp2 (if flip then 1 else 0),
    .store regTmp1 regTmp2 ]

@[simp] theorem flatLoadFlipCode_length {r_A : ℕ} (bankBase : ℕ) (flip : Bool) :
    (flatLoadFlipCode (r_A := r_A) bankBase flip).length = 5 := rfl

theorem flatLoadFlipCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (bankBase : ℕ) (flip : Bool) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (flatLoadFlipCode bankBase flip) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [flatLoadFlipCode, ProgAllowed, InstrAllowed, p16, p17]

theorem flatLoadFlipCode_progSmallC {r_A bankBase : ℕ} (flip : Bool) (hB : bankBase < immCapC) :
    ProgSmallC (flatLoadFlipCode (r_A := r_A) bankBase flip) := by
  have cF : (if flip then 1 else 0) < immCapC := by cases flip <;> (unfold immCapC; decide)
  simp [flatLoadFlipCode, ProgSmallC, InstrSmallC, regSmall_sys, hB, cF]

theorem flatLoadFlipCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime bankBase basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (flip : Bool) (hw : 1 ≤ w)
    (hProg : ProgAt p basePC (flatLoadFlipCode bankBase flip))
    (hFitB1 : Fits w (bankBase + 1))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = basePC) (hOne : c.data.regs regOne = 1)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 5 ∧ c'.data.mem = writeWords c.data.mem bankBase (1 :: packBits w [flip]) ∧
      c'.queries = c.queries ∧ c'.touched = insert (bankBase + 1) (insert bankBase c.touched) ∧
      c'.time = c.time + 5 ∧ ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg := by
  have hFitB : Fits w bankBase := by unfold Fits at hFitB1 ⊢; omega
  have hFitF : Fits w (if flip then 1 else 0) := by
    have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
    cases flip <;> (simp only [↓reduceIte, Bool.false_eq_true]; unfold Fits; omega)
  have d := straightCfgRun_dnq (w := w) (maxTime := maxTime) (flatLoadFlipCode bankBase flip) c hProg hpc (by simp; omega)
    (by dsimp [flatLoadFlipCode, straightRunOK, straightStepOK]; fsp_simp_regs; rw [hOne]; exact ⟨hFitB, trivial, hFitB1, hFitF, trivial, trivial⟩)
  exact ⟨_, d.ramExec_eq, by simp [flatLoadFlipCode, straightCfgRun, straightCfgStep, hpc],
    by rw [packBits_singleton_bool hw flip]; dsimp [flatLoadFlipCode]; fsp_simp_regs; simp only [hOne, writeWords_cons, writeWords_nil],
    rfl, by dsimp [flatLoadFlipCode]; fsp_simp_regs; rw [hOne], by simp [flatLoadFlipCode, straightCfgRun, straightCfgStep],
    fun rg n1 n2 => straightCfgRun_reg_frame _ c rg (by simp [flatLoadFlipCode, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, n1, n2])⟩

/-- `7`-instruction 2-bit `[b, flip]` loader for `R_pref.finishP`: writes `mem[bankBase] := 2`,
`mem[bankBase + 1] := regs bReg + (if flip then 2 else 0)` (`packBits w [b, flip]`). -/
@[expose] def flatLoadBoolPairCode {r_A : ℕ} (bankBase : ℕ) (bReg : Fin (linkRegs rChain r_A))
    (flip : Bool) : RAMProgram (linkRegs rChain r_A) :=
  [ .const regTmp1 bankBase,
    .const regTmp2 2,
    .store regTmp1 regTmp2,
    .bin .add regTmp1 regTmp1 regOne,
    .const regTmp2 (if flip then 2 else 0),
    .bin .add regTmp2 bReg regTmp2,
    .store regTmp1 regTmp2 ]

@[simp] theorem flatLoadBoolPairCode_length {r_A : ℕ} (bankBase : ℕ)
    (bReg : Fin (linkRegs rChain r_A)) (flip : Bool) :
    (flatLoadBoolPairCode bankBase bReg flip).length = 7 := rfl

theorem flatLoadBoolPairCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (bankBase : ℕ)
    (bReg : Fin (linkRegs rChain r_A)) (flip : Bool) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (flatLoadBoolPairCode bankBase bReg flip) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [flatLoadBoolPairCode, ProgAllowed, InstrAllowed, p16, p17]

theorem flatLoadBoolPairCode_progSmallC {r_A bankBase : ℕ}
    (bReg : Fin (linkRegs rChain r_A)) (hBReg : RegSmall bReg = true) (flip : Bool)
    (hB : bankBase < immCapC) :
    ProgSmallC (flatLoadBoolPairCode bankBase bReg flip) := by
  have c2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have cF : (if flip then 2 else 0) < immCapC := by cases flip <;> (unfold immCapC; decide)
  simp [flatLoadBoolPairCode, ProgSmallC, InstrSmallC, regSmall_sys, hBReg, hB, c2, cF]

private theorem packBits_two_bools {w : ℕ} (hw : 2 ≤ w) (b flip : Bool) :
    packBits w [b, flip] = [(if b then 1 else 0) + (if flip then 2 else 0)] := by
  have hw0 : 0 < w := by omega
  have hLen : (packBits w [b, flip]).length = 1 := by
    rw [packBits_length hw0]; unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte, List.length_cons, List.length_nil]
    have h1 : (2 + w - 1) / w = 1 := by
      have : 2 + w - 1 = 1 + w := by omega
      rw [this, Nat.add_div_right 1 hw0, Nat.div_eq_of_lt (by omega)]
    exact h1
  apply List.ext_getElem (by rw [hLen]; rfl)
  intro j hj1 hj2
  have hj0 : j = 0 := by simp at hj2; exact hj2
  subst hj0
  rw [packBits_getElem [b, flip] 0 hj1]
  simp only [Nat.zero_mul, List.drop_zero, List.take_of_length_le (show ([b, flip] : List Bool).length ≤ w by simp; omega),
    List.getElem_singleton]
  cases b <;> cases flip <;> simp [bitsToNat]

theorem flatLoadBoolPairCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime bankBase basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (bReg : Fin (linkRegs rChain r_A)) (hNe1 : bReg ≠ regTmp1) (hNe2 : bReg ≠ regTmp2)
    (b flip : Bool) (hw : 2 ≤ w)
    (hProg : ProgAt p basePC (flatLoadBoolPairCode bankBase bReg flip))
    (hFitB1 : Fits w (bankBase + 1))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = basePC)
    (hOne : c.data.regs regOne = 1) (hBVal : c.data.regs bReg = if b then 1 else 0)
    (hTime : c.time + 7 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 7 ∧ c'.data.mem = writeWords c.data.mem bankBase (2 :: packBits w [b, flip]) ∧
      c'.queries = c.queries ∧ c'.touched = insert (bankBase + 1) (insert bankBase c.touched) ∧
      c'.time = c.time + 7 ∧ ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg := by
  have h2pow : 4 ≤ 2 ^ w := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
  have hFitB : Fits w bankBase := by unfold Fits at hFitB1 ⊢; omega
  have hFit2 : Fits w 2 := by unfold Fits; omega
  have hFitF : Fits w (if flip then 2 else 0) := by cases flip <;> (simp only [↓reduceIte, Bool.false_eq_true]; unfold Fits; omega)
  have hFitSum : Fits w ((if b then 1 else 0) + (if flip then 2 else 0)) := by cases b <;> cases flip <;> (simp only [↓reduceIte, Bool.false_eq_true]; unfold Fits; omega)
  have hb1 : bReg.val ≠ 16 := fun h => hNe1 (Fin.ext h)
  have hb2 : bReg.val ≠ 17 := fun h => hNe2 (Fin.ext h)
  have d := straightCfgRun_dnq (w := w) (maxTime := maxTime) (flatLoadBoolPairCode bankBase bReg flip) c hProg hpc (by simp; omega)
    (by dsimp [flatLoadBoolPairCode, straightRunOK, straightStepOK]; fsp_simp_regs; simp only [hb1, hb2, ↓reduceIte, hOne, hBVal]
        exact ⟨hFitB, hFit2, trivial, hFitB1, hFitF, hFitSum, trivial, trivial⟩)
  exact ⟨_, d.ramExec_eq, by simp [flatLoadBoolPairCode, straightCfgRun, straightCfgStep, hpc],
    by rw [packBits_two_bools hw b flip]; dsimp [flatLoadBoolPairCode]; fsp_simp_regs; simp only [hb1, hb2, ↓reduceIte, hOne, hBVal, writeWords_cons, writeWords_nil],
    rfl, by dsimp [flatLoadBoolPairCode]; fsp_simp_regs; rw [hOne], by simp [flatLoadBoolPairCode, straightCfgRun, straightCfgStep],
    fun rg n1 n2 => straightCfgRun_reg_frame _ c rg (by simp [flatLoadBoolPairCode, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, n1, n2])⟩

/-- `26`-instruction `768`-bit `PrefixCtx` extractor: given `(regAPtr, regALen)` with
`768 ≤ regALen` and `unpackWords w mem regAPtr regALen` decoding to `(ctx, rem)`, packs
`BitCodec.encode ctx` (`768` bits) into `ctxSlotAddr w slotWords` in `≤ 16136` steps (`0` `.query`s). -/
@[expose] def flatExtractCtx768Code {r_A : ℕ} (w slotWords basePC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .copy regStage regAPtr,
    .const regALen 768,
    .const regOutPtr (ctxSlotAddr w slotWords),
    .const regSrcB 0 ] ++
  streamAppendCode regStage regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (basePC + 4)

@[simp] theorem flatExtractCtx768Code_length {r_A : ℕ} (w slotWords basePC : ℕ) :
    (flatExtractCtx768Code (r_A := r_A) w slotWords basePC).length = 26 := rfl

theorem flatExtractCtx768Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords basePC : ℕ)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 26 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (flatExtractCtx768Code w slotWords basePC) := by
  have p5  : isProtectedCapReg (regStage  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p20 : isProtectedCapReg (regSrcB   (r_R := rChain) (r_A := r_A)) = false := rfl
  refine progAllowed_append (by simp [ProgAllowed, InstrAllowed, p5, p11, p14, p20])
    (streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 4) rfl rfl rfl rfl rfl
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)))

theorem flatExtractCtx768Code_progSmallC {r_A w slotWords basePC : ℕ}
    (G_geom : BankGeom w slotWords) (hEnd : basePC + 28 < immCapC) :
    ProgSmallC (flatExtractCtx768Code (r_A := r_A) w slotWords basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c768 : (768 : ℕ) < immCapC := by unfold immCapC; decide
  have hCtx : ctxSlotAddr w slotWords < immCapC := by
    have := G_geom.bank_lt_immCap (k := 15) (by decide)
    have := G_geom.hSlot_fit
    unfold ctxSlotAddr slotBase; omega
  exact progSmallC_append
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, c0, c768, hCtx])
    (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (basePC + 4)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (by omega))

theorem flatExtractCtx768Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hProg : ProgAt p basePC (flatExtractCtx768Code w slotWords basePC))
    (c : RAMCfg (linkRegs rChain r_A)) (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC)
    (hSrcLt : c.data.regs regAPtr + wordsFor w 768 ≤ 4 * bankSz w)
    (ctx : PrefixCtx) (rem : List Bool) (nLen : ℕ)
    (hDec : BitCodec.decode (α := PrefixCtx) (unpackWords w c.data.mem (c.data.regs regAPtr) nLen) =
      some (ctx, rem))
    (hTime : c.time + 16136 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 26 ∧
      c'.data.mem = writeWords c.data.mem (ctxSlotAddr w slotWords) (packBits w (BitCodec.encode ctx)) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 16136 ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit768 : Fits w 768 := by
    have : 768 < 2 ^ 64 := by decide
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo
    unfold Fits; omega
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hCtxEnd : ctxSlotAddr w slotWords + wordsFor w 768 ≤ 15 * bankSz w := by
    have := G_geom.hSlot_fit; unfold ctxSlotAddr slotBase; omega
  have hFitCtx : Fits w (ctxSlotAddr w slotWords) := by unfold Fits; omega
  have hFitCtxEnd : Fits w (ctxSlotAddr w slotWords + wordsFor w 768) := by unfold Fits; omega
  obtain ⟨hGe768, hEncEq⟩ := encode_prefixCtx_eq_take_768 hDec
  have hUnp768 : unpackWords w c.data.mem (c.data.regs regAPtr) 768 = BitCodec.encode ctx := by
    rw [hEncEq]
    apply List.ext_getElem
    · rw [unpackWords_length hw0, List.length_take_of_le hGe768]
    · intro i hi1 hi2
      have hi768 : i < 768 := by rw [unpackWords_length hw0] at hi1; exact hi1
      have hiN : i < nLen := by
        have := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) nLen; omega
      rw [unpackWords_getElem hw0 _ _ _ i hi768, List.getElem_take,
        unpackWords_getElem hw0 _ _ _ i hiN]
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hProg
  have hP1' : ProgAt p (basePC + 4) (streamAppendCode regStage regALen regOutPtr regSrcB
      regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (basePC + 4)) := by simpa using hP1
  let b0 : RAMProgram (linkRegs rChain r_A) :=
    [ .copy regStage regAPtr, .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0 ]
  have d0 := straightCfgRun_dnq (w := w) (maxTime := maxTime) b0 c hP0 hpc (by dsimp [b0]; omega) ⟨trivial, hFit768, hFitCtx, hFit0, trivial⟩
  set s4 := straightCfgRun b0 c
  have hS4_pc : s4.pc = basePC + 4 := by simp [s4, b0, straightCfgRun, straightCfgStep, hpc]
  have hS4_t : s4.time = c.time + 4 := by simp [s4, b0, straightCfgRun, straightCfgStep]
  have hSAR : StreamAppendRegs (r := linkRegs rChain r_A)
      regStage regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
    ⟨by simp [sysReg_ne], by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysReg_ne]⟩
  have hS4_St : s4.data.regs regStage = c.data.regs regAPtr := by dsimp [s4, b0]; fsp_simp_regs
  have hS4_AL : s4.data.regs regALen = 768 := by dsimp [s4, b0]; fsp_simp_regs
  have hS4_OP : s4.data.regs regOutPtr = ctxSlotAddr w slotWords := by dsimp [s4, b0]; fsp_simp_regs
  have hS4_SB : s4.data.regs regSrcB = 0 := by dsimp [s4, b0]; fsp_simp_regs
  obtain ⟨c', eSA, hpc', _, hmem', hq', htc', ht', hFr'⟩ :=
    streamAppendCode_exec (spec := spec) (maxTime := maxTime) hw0 hSAR hP1' c.data.mem [] s4 hS4_pc
      (by dsimp [s4, b0]; fsp_simp_regs; exact hGInv.hZero)
      (by dsimp [s4, b0]; fsp_simp_regs; exact hGInv.hOne)
      (by dsimp [s4, b0]; fsp_simp_regs; exact hGInv.hW)
      (by simp [hS4_SB]) (by simp [s4, b0, straightCfgRun, straightCfgStep, RAMData.set, packBits_nil, writeWords_nil])
      (by rw [hS4_St, hS4_AL, hS4_OP]; left; unfold ctxSlotAddr slotBase; omega)
      (by rw [hS4_AL]; exact hFit768) (by rw [hS4_St, hS4_AL]; unfold Fits; omega)
      (by rw [hS4_AL]; simpa using hFit768) (by rw [hS4_OP, hS4_AL]; simpa using hFitCtxEnd)
      (by rw [hS4_AL, hS4_t]; omega)
  have hBsEq : unpackWords w s4.data.mem (s4.data.regs regStage) (s4.data.regs regALen) = BitCodec.encode ctx := by
    rw [hS4_St, hS4_AL]; exact hUnp768
  rw [hS4_OP, List.nil_append, hBsEq] at hmem'
  rw [hS4_St, hS4_AL, hS4_OP] at htc'; rw [hS4_AL, hS4_t] at ht'
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nSt, nAL, nOP, nSB, nCu, nT1, nT2, nT3⟩
    rw [hFr' rg (by simp [nSB, nCu, nT1, nT2, nT3])]
    exact straightCfgRun_reg_frame b0 c rg (by simp [b0, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, nSt, nAL, nOP, nSB])
  have hG' : GlobalStateInv w c' :=
    { hZero := (hFrAll regZero (by simp [sysReg_ne])).trans hGInv.hZero
      hOne := (hFrAll regOne (by simp [sysReg_ne])).trans hGInv.hOne
      hW := (hFrAll regW (by simp [sysReg_ne])).trans hGInv.hW
      hMemFits := fun a => by rw [hmem']; exact writeWords_packBits_lt hGInv.hMemFits _ _ a
      hTouched := fun a ha => by
        have h1 := htc' ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
        rcases h1 with (ha0 | ha1) | ha2
        · exact hGInv.hTouched a ha0
        · omega
        · simp only [List.length_nil, Nat.zero_add] at ha2; omega
      hCapsFit := fun cls => by rw [hFrAll (capReg cls) (by simp [capReg_ne_sys])]; exact hGInv.hCapsFit cls }
  exact ⟨c', d0.ramExec_eq.trans eSA, hG', by omega, hmem', hq', by omega, hFrAll⟩

/-- Tight-description-budget wrapper around `BankedChainStages.step2AdvSubShared`: identical
machine code and execution semantics, with `instrBitsBound` sharpened via
`RelocTight.step2MkCodeG_instrBits_tight` from `11500 * len` to `relocTransducer2BitsTight R`. -/
@[expose] def step2AdvSubSharedTight {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA}
    {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 6 < immCapC)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool)
    (outInLen : ℕ) (toIn : outIn → In)
    (inMode : StageInMode) (paMode : PassAInMode)
    (qFuel : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  advSubWhere_withTightBits
    (step2AdvSubShared j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S)
    (sub.instrBitsBound + relocTransducer2BitsTight R +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 200000)
    (fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      step2MkCodeG_instrBits_tight true j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits R hr₀
        inMode paMode qFuel qFuel S.hQFuel1Small S.hQFuel2Small S.hInSmall basePC qUpPC hDonePC
        midPrimPC faultPC hEnd hQUp hHD hMid hFlt)

/-- Optional `17`-instruction top-input saver (`saveTopSlot28 = true`): copies the `wordsFor w inBitLen`
packed input words from Bank `0` (`mem[1..1+nw)`) into `topSlot28 w slotWords` (`slotBase w slotWords 28`),
then zeroes `mem[0..1+nw)` so Banks `0..11` start completely zeroed. Empty (`0` instructions) when
`saveTopSlot28 = false`. -/
@[expose] def flatProlPreCode {r_A : ℕ} (w slotWords inBitLen basePC : ℕ) (saveTopSlot28 : Bool) :
    RAMProgram (linkRegs rChain r_A) :=
  if saveTopSlot28 then
    [ .const regAPtr 1,
      .const regOutPtr (slotBase w slotWords 28),
      .const regALen (wordsFor w inBitLen) ] ++
    copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
    zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11)
  else
    []

@[simp] theorem flatProlPreCode_length {r_A : ℕ} (w slotWords inBitLen basePC : ℕ)
    (saveTopSlot28 : Bool) :
    (flatProlPreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28).length =
      if saveTopSlot28 then 17 else 0 := by
  cases saveTopSlot28 <;> simp [flatProlPreCode, copyWordsCode_length, zeroWordsCode_length]

theorem flatProlPreCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords inBitLen basePC : ℕ) (saveTopSlot28 : Bool)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + (if saveTopSlot28 then 17 else 0) → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (flatProlPreCode w slotWords inBitLen basePC saveTopSlot28) := by
  cases saveTopSlot28 with
  | false => simp [flatProlPreCode, ProgAllowed]
  | true =>
      dsimp only [flatProlPreCode]; simp only [↓reduceIte] at hIn ⊢
      have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
      have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
      have p11 : isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false := rfl
      have p19 : isProtectedCapReg (regCur (r_R := rChain) (r_A := r_A)) = false := rfl
      have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
      have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
      refine progAllowed_append (progAllowed_append ?_ ?_) ?_
      · simp [ProgAllowed, InstrAllowed, p10, p14, p11]
      · simp [copyWordsCode, ProgAllowed, InstrAllowed, p19, p16, p17,
          hIn (basePC + 4) (by omega) (by omega), hIn (basePC + 11) (by omega) (by omega)]
      · exact zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11)
          (by simp [p16]) (by simp [p17])
          (hIn (basePC + 11 + 2) (by omega) (by omega))
          (hIn (basePC + 11 + 6) (by omega) (by omega))

theorem flatProlPreCode_progSmallC {r_A w slotWords inBitLen basePC : ℕ}
    (G_geom : BankGeom w slotWords) (saveTopSlot28 : Bool)
    (hNw : 1 + wordsFor w inBitLen < immCapC) (hEnd : basePC + 18 < immCapC) :
    ProgSmallC (flatProlPreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28) := by
  cases saveTopSlot28 with
  | false => simp [flatProlPreCode, ProgSmallC]
  | true =>
      dsimp only [flatProlPreCode]; simp only [↓reduceIte]
      have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
      have hT28 : slotBase w slotWords 28 < immCapC := G_geom.slot_lt_immCap (by decide)
      refine progSmallC_append (progSmallC_append ?_ ?_) ?_
      · simp [ProgSmallC, InstrSmallC, regSmall_sys, c1, hT28, show wordsFor w inBitLen < immCapC by omega]
      · exact copyWordsCode_progSmallC regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)
      · exact zeroWordsCode_progSmallC regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega) (by omega)

theorem flatProlPreCode_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords inBitLen maxTime basePC cap0 cap1 : ℕ}
    {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hProgPre : ProgAt p basePC (flatProlPreCode w slotWords inBitLen basePC saveTopSlot28))
    (x : In_top) (hInEq : (BitCodec.encode x).length = inBitLen)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (c_prol : RAMCfg (linkRegs rChain r_A))
    (hGProl : GlobalStateInv w c_prol)
    (hpcProl : c_prol.pc = basePC)
    (hCap0Prol : c_prol.data.regs (capReg 0) = cap0)
    (hCap1Prol : c_prol.data.regs (capReg 1) = cap1)
    (hFR0 : ∀ i : Fin rChain, c_prol.data.regs (fR i) = 0)
    (hFA0 : ∀ k : Fin r_A, c_prol.data.regs (fA k) = 0)
    (hM0 : c_prol.data.mem 0 = inBitLen)
    (hMIn : ∀ j (hj : j < (packBits w (BitCodec.encode x)).length),
      c_prol.data.mem (1 + j) = (packBits w (BitCodec.encode x))[j])
    (hMZero : ∀ a, 1 + wordsFor w inBitLen ≤ a → c_prol.data.mem a = 0)
    (hQ0 : c_prol.queries = 0)
    (hTimePre : c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) ≤ maxTime) :
    ∃ c_p1 : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_prol =
        ramExec (spec := spec_out) w p maxTime c_p1 ∧
      GlobalStateInv w c_p1 ∧
      c_p1.pc = basePC + (if saveTopSlot28 then 17 else 0) ∧
      c_p1.data.regs (capReg 0) = cap0 ∧
      c_p1.data.regs (capReg 1) = cap1 ∧
      (∀ i : Fin rChain, c_p1.data.regs (fR i) = 0) ∧
      (∀ k : Fin r_A, c_p1.data.regs (fA k) = 0) ∧
      (∀ a < 12 * bankSz w, c_p1.data.mem a = 0) ∧
      (saveTopSlot28 = true →
        unpackWords w c_p1.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) ∧
      c_p1.queries = 0 ∧
      c_p1.time ≤ c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  cases saveTopSlot28 with
  | false =>
      have hIB0 : inBitLen = 0 := hInZeroFalse rfl
      refine ⟨c_prol, rfl, hGProl, by simp [hpcProl], hCap0Prol, hCap1Prol, hFR0, hFA0,
        fun a _ => by
          by_cases ha0 : a = 0
          · subst ha0; rw [hM0, hIB0]
          · exact hMZero a (by rw [hIB0, wordsFor_zero]; omega),
        fun h => Bool.noConfusion h, hQ0, by simp⟩
  | true =>
      dsimp only [flatProlPreCode] at hProgPre
      simp only [↓reduceIte] at hProgPre hTimePre
      obtain ⟨hPre01, hPreZero0⟩ := ProgAt.split_append hProgPre
      obtain ⟨hPreConsts, hPreCopy0⟩ := ProgAt.split_append hPre01
      let nw := wordsFor w inBitLen
      have hNwEq : nw = wordsFor w inBitLen := rfl
      have hNwSlot : nw ≤ 2 * slotWords := hInSlot rfl
      have hPreCopy : ProgAt p (basePC + 3)
          (copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3)) := by
        simpa [Nat.add_assoc] using hPreCopy0
      have hPreZero : ProgAt p (basePC + 11)
          (zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + nw) (basePC + 11)) := by
        simpa [copyWordsCode_length, Nat.add_assoc] using hPreZero0
      let t28 := slotBase w slotWords 28
      have hT28Ge : 14 * bankSz w + 28 * slotWords ≤ t28 := by unfold t28 slotBase; omega
      have hT28End : t28 + nw ≤ 15 * bankSz w := by have := G_geom.hSlot_fit; unfold t28 slotBase; omega
      let b0 : RAMProgram (linkRegs rChain r_A) := [.const regAPtr 1, .const regOutPtr t28, .const regALen nw]
      have d0 := straightCfgRun_dnq (w := w) (maxTime := maxTime) b0 c_prol hPreConsts hpcProl (by dsimp [b0]; omega)
        (by dsimp [b0, straightRunOK, straightStepOK]
            exact ⟨by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega, by unfold Fits; omega, by unfold Fits; rw [hNwEq]; omega, trivial⟩)
      set s3 := straightCfgRun b0 c_prol
      have hS3_pc : s3.pc = basePC + 3 := by simp [s3, b0, straightCfgRun, straightCfgStep, hpcProl]
      have hS3_t : s3.time = c_prol.time + 3 := by simp [s3, b0, straightCfgRun, straightCfgStep]
      have hCWR : CopyWordsRegs (r := linkRegs rChain r_A) regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 :=
        ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩
      have hAP3 : s3.data.regs regAPtr = 1 := by dsimp [s3, b0]; fsp_simp_regs
      have hOP3 : s3.data.regs regOutPtr = t28 := by dsimp [s3, b0]; fsp_simp_regs
      have hAL3 : s3.data.regs regALen = nw := by dsimp [s3, b0]; fsp_simp_regs
      have hO3 : s3.data.regs regOne = 1 := by dsimp [s3, b0]; fsp_simp_regs; exact hGProl.hOne
      obtain ⟨s4, e3, hpc4, hmem4, hq4, htc4, ht4, hfr4⟩ :=
        copyWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) hCWR hPreCopy s3 hS3_pc hO3
          (by rw [hAP3, hAL3, hOP3, hNwEq]; exact Or.inl (by omega))
          (by rw [hAP3, hAL3, hNwEq]; unfold Fits; omega) (by rw [hOP3, hAL3]; unfold Fits; omega)
          (by rw [hAL3, hNwEq, hS3_t]; omega)
      rw [hAP3, hOP3, hAL3] at hmem4 htc4; rw [hAL3, hS3_t] at ht4
      have hZ4 : s4.data.regs regZero = 0 := (hfr4 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans (by dsimp [s3, b0]; fsp_simp_regs; exact hGProl.hZero)
      have hO4 : s4.data.regs regOne = 1 := (hfr4 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hO3
      have hNodupZ : List.Nodup ([regZero, regOne, regTmp1, regTmp2] : List (Fin (linkRegs rChain r_A))) := by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩, ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩
      obtain ⟨s5, e4, hpc5, hmem5, hq5, htc5, ht5, hfr5⟩ :=
        zeroWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime)
          regZero regOne regTmp1 regTmp2 hNodupZ 0 (1 + nw) (basePC + 11)
          (by unfold Fits; rw [Nat.zero_add, hNwEq]; omega) hPreZero s4 (by omega) hZ4 hO4 (by rw [hNwEq] at ht4 ⊢; omega)
      have hFr5 : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List _) →
          s5.data.regs rg = c_prol.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nAP, nOP, nAL, nCu, nT1, nT2⟩
        rw [hfr5 rg nT1 nT2, hfr4 rg nCu nT1 nT2]
        exact straightCfgRun_reg_frame b0 c_prol rg (by simp [b0, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, nAP, nOP, nAL])
      have hG5 : GlobalStateInv w s5 :=
        { hZero := (hFr5 regZero (by simp [sysReg_ne])).trans hGProl.hZero
          hOne := (hFr5 regOne (by simp [sysReg_ne])).trans hGProl.hOne
          hW := (hFr5 regW (by simp [sysReg_ne])).trans hGProl.hW
          hMemFits := fun a => by
            rw [hmem5]; unfold zeroMemRange; split_ifs; exact Nat.two_pow_pos w
            rw [hmem4]; dsimp [s3, b0, straightCfgRun, straightCfgStep, RAMData.set]; unfold copyWordsMem; split_ifs <;> exact hGProl.hMemFits _
          hTouched := fun a ha => by
            rw [htc5] at ha
            rcases Finset.mem_union.1 ha with ha4 | haZ
            · rcases Finset.mem_union.1 (htc4 ha4) with ha0S | haD
              · rcases Finset.mem_union.1 ha0S with ha0 | haS
                · exact hGProl.hTouched a ha0
                · simp only [Finset.mem_Ico] at haS; rw [hNwEq] at haS; omega
              · simp only [Finset.mem_Ico] at haD; omega
            · simp only [Finset.mem_Ico] at haZ; rw [hNwEq] at haZ; omega
          hCapsFit := fun cls => by rw [hFr5 (capReg cls) (by simp [capReg_ne_sys])]; exact hGProl.hCapsFit cls }
      have hUnpT28 : unpackWords w s5.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x := by
        change unpackWords w s5.data.mem t28 inBitLen = BitCodec.encode x
        rw [← hInEq]
        refine (unpackWords_congr w t28 _ fun j hj => ?_).trans (unpackWords_writeWords_packBits hw0 (fun _ => 0) t28 (BitCodec.encode x))
        rw [hInEq] at hj
        have hjP : j < (packBits w (BitCodec.encode x)).length := by rw [packBits_length hw0, hInEq]; exact hj
        rw [hmem5]; unfold zeroMemRange; simp only [show ¬ (0 ≤ t28 + j ∧ t28 + j < 0 + (1 + nw)) by omega, ↓reduceIte]
        rw [hmem4]; dsimp [s3, b0, straightCfgRun, straightCfgStep, RAMData.set]; unfold copyWordsMem
        simp only [show t28 ≤ t28 + j ∧ t28 + j < t28 + nw by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [hMIn j hjP, writeWords_in _ _ _ j hjP]
      refine ⟨s5, d0.ramExec_eq.trans (e3.trans e4), hG5, by simp only [↓reduceIte]; omega,
        (hFr5 (capReg 0) (by simp [capReg_ne_sys])).trans hCap0Prol, (hFr5 (capReg 1) (by simp [capReg_ne_sys])).trans hCap1Prol,
        fun i => (hFr5 (fR i) (by simp [(sysReg_ne_fR _ _ _).symm])).trans (hFR0 i),
        fun k => (hFr5 (fA k) (by simp [(sysReg_ne_fA _ _ _).symm])).trans (hFA0 k),
        fun a ha => by
          rw [hmem5]; unfold zeroMemRange; split_ifs with hZ; rfl
          rw [hmem4]; dsimp [s3, b0, straightCfgRun, straightCfgStep, RAMData.set]; unfold copyWordsMem
          simp only [show ¬ (t28 ≤ a ∧ a < t28 + nw) by omega, ↓reduceIte]; exact hMZero a (by rw [← hNwEq]; omega),
        fun _ => hUnpT28, by rw [hq5, hq4]; exact hQ0, by simp only [↓reduceIte]; rw [hNwEq] at ht4 ht5; omega⟩

end SharedGadgetsAndStep2

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore

