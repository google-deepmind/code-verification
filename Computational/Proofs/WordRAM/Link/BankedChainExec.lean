/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainLink -- proof-setup: allow-public-import HubCtx, IsHubSavedReg, CapMode, OracleRAMTransducer, TwoStageRAMTransducer appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

/-!
# Banked Multi-Stage Chain Execution & Native L2 Leaf Linkers (`BankedChainExec`)

Untrusted companion module to `BankedChainLink` (`0` `ReductionDsl/` or `Session/` imports;
`std3` axioms only) providing:

1. **§1. Register Map (`rChain = 2176`), Bank-`4..14` Address Geometry, & `ProgSmallC` Glue Lemmas.**
2. **§2. Unified `PrimEnv` Interface & Its 4 Concrete Instances (`l2Adv`, `l2Coin`, `l3Adv`, `l3Coin`).**
3. **§3. CPS `foldSub` Coroutine Semantics, `AdvSub` Block Interface, & Base Case (`advSubOfGameAdv`).**
4. **§4. Inductive Bank-`4..11` Stage Wrappers (`step1AdvSub` & `step2AdvSub`).**
5. **§5. Top-Level Single-Hub Closers & Master L2 Native Linkers (`linkGameAdv1`, `linkGameCoin1`).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.BankedChainExec

open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK
  RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec WireCodec ansBudgetSum bitsToNat capQ decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma linkOverhead natFieldBits natToBits
  nativeWire packBits ramComposeD ramInstrBits ramLinkFactor ramLoad ramProgramBits
  ramRunHaltsAt ramRunPhase ramRunWithin restrictAnsAt specAnsAt stepFuel supportAnsAt
  unifBridge unpackWords wordBits wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  liftPred natFieldBits_le_of_lt_pow natFieldBits_mono ramExec ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec RAMDataFits
  ShortAnsNonemptyAt StreamAppendRegs ValidCapTarget capLeafCode capReg capReg_ne_fA capReg_ne_fR
  capReg_ne_sys clsPredOne clsPredTwoSum concatPackToACode concatPackToACode_exec
  concatPackToACode_length constBootHeader constBootHeader_exec constBootHeader_length
  copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_copy exec_jump exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA
  isProtectedCapReg leafBitTag linkRegs modeNumClasses modeSpec_one modeSpec_twoSum
  not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_length
  packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length queryDispatchLen
  ramDataFits_empty ramDataFits_ramLoad ramLoadAtBankCode ramLoadAtBankCode_exec
  ramLoadAtBankCode_length regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2
  regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero streamAppendCode streamAppendCode_exec streamAppendCode_length sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_bank_eq unpackWords_congr unpackWords_getElem
  unpackWords_length writeWords_bank_eq writeWords_cons writeWords_in writeWords_nil
  writeWords_out wordsFor_ge wordsFor_le_self wordsFor_mono wordsFor_succ wordsFor_zero)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt AllQueriesFitShortAt
  CoupPure InstrAllowed ProgAllowed advDispBasePC advDispFuel advDispLeaves advHaltSitesAux
  advQuerySitesAux adv_step_classify_at allQueriesFitShortAt_of_allQueriesFit compileAdvBodyAux
  compileAdvBodyAux_length compileAdvUnit compileAdvUnit_length_le compileAdvUnit_progAllowed
  compileAdvUnit_ramInstrBits_le compileHaltStubs compileHaltStubs_length compileQueryStubsAux
  compileQueryStubsAux_length coupPure_simulateQ_of_ansAt eqOnAnsAt_pure_left
  eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left exec_advHaltStub exec_advQueryStub
  le_two_pow_advDispFuel np_ramRunHaltsAt_iff progAllowed_append progAllowed_cons progAllowed_nil
  ramLoadAtBankCode_progAllowed streamAppendCode_progAllowed unpackWords_writeWords_packBits
  writeConstWordsCode writeConstWordsCode_exec writeConstWordsCode_length
  writeConstWordsCode_progAllowed zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed
  halts_and_eqOnAnsAt_of_coup hubFlipTagEntryPC hubFlipTagPairCode hubLiftInr2EntryPC
  hubLiftInr2PostSubCode hubLiftInr2PreSubCode hubLiftInrRawEntryPC hubLiftInrRawPairCode
  hubPassEntryCode hubPassEntryPC hubRetTreePC hubStripFalseEntryPC hubStripFalsePairCode
  idxTableCode idxTableCode_exec idxTableCode_length idxTableCode_progAllowed liftCoin1 liftCoin2
  liftCoinHandleLoop liftCoinStage1Loop liftEval1 liftEval2 liftHandleLoop liftStage1Loop
  loadBoolAtBankCode loadBoolAtBankCode_exec loadBoolAtBankCode_length
  loadBoolAtBankCode_progAllowed packBits_singleton_bool primHubTailCode primHubTailCode_length
  primHubTailCode_progAllowed qRouter2Code qRouter2Code_exec qRouter2Code_length
  qRouter2Code_progAllowed ramLoadCtxCode ramLoadCtxCode_exec ramLoadCtxCode_length
  ramLoadCtxCode_progAllowed regHubCaller regHubSaveOut regHubWrap relocCallDispPC relocCallUnit
  relocCallUnit_length_le relocCallUnit_progAllowed
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff simPrimAdv
  simPrimCoin simulateQ_simPrimAdv_liftEval1 simulateQ_simPrimAdv_liftEval2
  simulateQ_simPrimCoin_liftCoin1 simulateQ_simPrimCoin_liftCoin2 singleHub_isQueryBoundP_one
  singleHub_isQueryBoundP_twoSum_inl singleHub_isQueryBoundP_twoSum_inr wordShiftLeft1Code
  wordShiftLeft1Code_exec wordShiftLeft1Code_length wordShiftLeft1Code_progAllowed
  wordShiftRight1PackCode wordShiftRight1PackCode_exec wordShiftRight1PackCode_length
  wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_flipTag hubExec_liftInr2 hubExec_liftInrRaw hubExec_pass hubExec_stripFalse
  isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap
  isHubSavedReg_regOne isHubSavedReg_regRetIdx
  isHubSavedReg_regW isHubSavedReg_regZero regSmall_cap regSmall_fR regSmall_sys
  unpackWords_update_out writeWords_packBits_lt)

/-! ## §1. Register Map (`rChain = 2176`), Bank-`4..14` Address Geometry, & `ProgSmallC` Lemmas -/

section LayoutAndGlue

/-- Total reduction-side register pool (`< 4074`, supporting `PrimHub`, bank-0 caller saves, and up
to `8` banked transducer stages with `r₀ ≤ 256` local registers each). -/
abbrev rChain : ℕ := 2176

theorem hrChain : 3 ≤ rChain := by decide

/-- Bank-0 adversary caller-save registers (`fR 3..6`). -/
@[expose] def regAdvSaveOut {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨3, by decide⟩
@[expose] def regAdvSaveRet {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨4, by decide⟩
@[expose] def regAdvSaveQLen {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨5, by decide⟩
@[expose] def regChainInLen {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨6, by decide⟩

/-- Per-stage control registers (`fR (16 + 12 * j + 0..7)`) for stage `j : Fin 8`. -/
@[expose] def sFuel1 {r_A : ℕ} (j : Fin 8) : Fin (linkRegs rChain r_A) :=
  fR ⟨16 + 12 * j.val + 0, by unfold rChain; omega⟩
@[expose] def sFuel2 {r_A : ℕ} (j : Fin 8) : Fin (linkRegs rChain r_A) :=
  fR ⟨16 + 12 * j.val + 1, by unfold rChain; omega⟩
@[expose] def sMode {r_A : ℕ} (j : Fin 8) : Fin (linkRegs rChain r_A) :=
  fR ⟨16 + 12 * j.val + 2, by unfold rChain; omega⟩
@[expose] def sSaveOut {r_A : ℕ} (j : Fin 8) : Fin (linkRegs rChain r_A) :=
  fR ⟨16 + 12 * j.val + 3, by unfold rChain; omega⟩
@[expose] def sSaveRet {r_A : ℕ} (j : Fin 8) : Fin (linkRegs rChain r_A) :=
  fR ⟨16 + 12 * j.val + 4, by unfold rChain; omega⟩
@[expose] def sSavePh {r_A : ℕ} (j : Fin 8) : Fin (linkRegs rChain r_A) :=
  fR ⟨16 + 12 * j.val + 5, by unfold rChain; omega⟩
@[expose] def sSaveQLen {r_A : ℕ} (j : Fin 8) : Fin (linkRegs rChain r_A) :=
  fR ⟨16 + 12 * j.val + 6, by unfold rChain; omega⟩
@[expose] def sBit {r_A : ℕ} (j : Fin 8) : Fin (linkRegs rChain r_A) :=
  fR ⟨16 + 12 * j.val + 7, by unfold rChain; omega⟩

/-- Local register embedding for stage `j : Fin 8` (`r₀ ≤ 256`) into `128 + 256 * j .. 383 + 256 * j`. -/
@[expose] def embStage (j : Fin 8) {r₀ : ℕ} (hr₀ : r₀ ≤ 256) (i : Fin r₀) : Fin rChain :=
  ⟨128 + 256 * j.val + i.val, by unfold rChain; omega⟩

theorem embStage_injective (j : Fin 8) {r₀ : ℕ} (hr₀ : r₀ ≤ 256) :
    Function.Injective (embStage j hr₀) := by
  intro i₁ i₂ h
  simp only [embStage, Fin.ext_iff] at h
  exact Fin.ext (by omega)

theorem regSmall_fR_chain {r_A : ℕ} (i : Fin rChain) :
    RegSmall (fR (r_A := r_A) i) = true :=
  regSmall_fR i (by have := i.isLt; unfold rChain at this; omega)

/-- Every register belonging to stages `≥ depth` (plus `regZero`, `regOne`, `regW`, and non-`primCls`
cap registers) is preserved by all stages `< depth`, bank-0 `p_A`, and `PrimHub` calls. -/
@[expose] def IsSavedAbove {r_A : ℕ} (primCls : Fin 4) (depth : ℕ)
    (rg : Fin (linkRegs rChain r_A)) : Prop :=
  rg = regZero ∨ rg = regOne ∨ rg = regW ∨
  (∃ cls : Fin 4, cls ≠ primCls ∧ rg = capReg cls) ∨
  (∃ i : Fin rChain,
    ((16 + 12 * depth ≤ i.val ∧ i.val < 112) ∨ 128 + 256 * depth ≤ i.val) ∧ rg = fR i)

theorem isSavedAbove_mono {r_A : ℕ} {primCls : Fin 4} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedAbove primCls d₂ rg) :
    IsSavedAbove primCls d₁ rg := by
  rcases h with rfl | rfl | rfl | ⟨cls, hne, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cls, hne, rfl⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i, ?_, rfl⟩)))
    rcases hi with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (by omega)

theorem isHubSavedReg_of_isSavedAbove {r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedAbove primCls depth rg) :
    IsHubSavedReg hrChain primCls rg := by
  rcases h with rfl | rfl | rfl | ⟨cls, hne, rfl⟩ | ⟨i, hi, rfl⟩
  · exact isHubSavedReg_regZero hrChain primCls
  · exact isHubSavedReg_regOne hrChain primCls
  · exact isHubSavedReg_regW hrChain primCls
  · exact isHubSavedReg_otherCap hrChain hne
  · exact isHubSavedReg_fR hrChain primCls i (by omega) (by omega)

theorem isSavedAbove_ne_fA {r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedAbove primCls depth rg) (k : Fin r_A) :
    rg ≠ fA k := by
  rcases h with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact sysReg_ne_fA 0 (by decide) k
  · exact sysReg_ne_fA 1 (by decide) k
  · exact sysReg_ne_fA 2 (by decide) k
  · exact capReg_ne_fA cls k
  · exact fR_ne_fA i k

theorem isSavedAbove_ne_sys_work {r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedAbove primCls depth rg)
    {k : ℕ} (hk : k < 22) (hNot012 : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2)
    (hNot69 : k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) :
    rg ≠ sysReg k hk := by
  rcases h with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact sysReg_ne hNot012.1.symm
  · exact sysReg_ne hNot012.2.1.symm
  · exact sysReg_ne hNot012.2.2.symm
  · exact capReg_ne_sys cls hNot69.1 hNot69.2.1 hNot69.2.2.1 hNot69.2.2.2
  · exact (sysReg_ne_fR k hk i).symm

theorem isSavedAbove_ne_embStage {r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedAbove primCls depth rg)
    (j : Fin 8) (hj : j.val < depth) {r₀ : ℕ} (hr₀ : r₀ ≤ 256) (idx : Fin r₀) :
    rg ≠ fR (embStage j hr₀ idx) := by
  rcases h with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, hi, rfl⟩
  · exact sysReg_ne_fR 0 (by decide) _
  · exact sysReg_ne_fR 1 (by decide) _
  · exact sysReg_ne_fR 2 (by decide) _
  · exact capReg_ne_fR cls _
  · intro hEq
    have hVal : i.val = 128 + 256 * j.val + idx.val := congrArg Fin.val (fR_injective hEq)
    have hIdx := idx.isLt
    rcases hi with ⟨_, h2⟩ | h1 <;> omega

theorem isSavedAbove_ne_low_fR {r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedAbove primCls depth rg)
    (m : Fin rChain) (hm : m.val < 16 + 12 * depth) :
    rg ≠ fR m := by
  rcases h with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, hi, rfl⟩
  · exact sysReg_ne_fR 0 (by decide) _
  · exact sysReg_ne_fR 1 (by decide) _
  · exact sysReg_ne_fR 2 (by decide) _
  · exact capReg_ne_fR cls _
  · intro hEq
    have hVal : i.val = m.val := congrArg Fin.val (fR_injective hEq)
    have hd8 : depth ≤ 8 ∨ 8 < depth := le_or_gt depth 8
    rcases hi with ⟨h1, _⟩ | h1 <;> omega

/-- Bank geometry for `16` equal `2 ^ (w - 4)`-word banks (`w ∈ [64, 192]`) and `32` Bank-`14` slots. -/
@[expose] def bankSz (w : ℕ) : ℕ := 2 ^ (w - 4)
@[expose] def stageBank (w : ℕ) (j : Fin 8) : ℕ := (4 + j.val) * bankSz w
@[expose] def hubBuf1Addr (w : ℕ) : ℕ := 12 * bankSz w
@[expose] def hubBuf2Addr (w : ℕ) : ℕ := 13 * bankSz w
@[expose] def slotBase (w slotWords s : ℕ) : ℕ := 14 * bankSz w + s * slotWords

@[expose] def advQSaveSlot (w slotWords : ℕ) : ℕ := slotBase w slotWords 0
@[expose] def ctxSlotAddr (w slotWords : ℕ) : ℕ := slotBase w slotWords 1
@[expose] def sGQSlot (w slotWords : ℕ) (j : Fin 8) : ℕ := slotBase w slotWords (3 + 3 * j.val)
@[expose] def sRawQSlot (w slotWords : ℕ) (j : Fin 8) : ℕ := slotBase w slotWords (4 + 3 * j.val)

structure BankGeom (w slotWords : ℕ) : Prop where
  hw_lo : 64 ≤ w
  hw_hi : w ≤ 192
  hSlot_lo : 4 ≤ slotWords
  hSlot_fit : 32 * slotWords ≤ bankSz w

theorem BankGeom.pow_eq {w slotWords : ℕ} (G : BankGeom w slotWords) :
    16 * bankSz w = 2 ^ w := by
  unfold bankSz
  have := G.hw_lo
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]

theorem BankGeom.bank_ge_four {w slotWords : ℕ} (G : BankGeom w slotWords) :
    4 ≤ bankSz w := by
  have := G.hSlot_lo; have := G.hSlot_fit; omega

/-- Exposed `2 ^ 195` immediate ceiling for `ProgSmallC` glue instruction bit bounds
(`8 * 2 ^ 192`, covering `D_A < 2 ^ 192` compiled adversary units at `w = 192` inside `≤ 500` bits). -/
@[expose] def immCapC : ℕ := 2 ^ 195

theorem BankGeom.bank_lt_immCap {w slotWords : ℕ} (G : BankGeom w slotWords)
    {k : ℕ} (hk : k ≤ 15) :
    k * bankSz w < immCapC := by
  have h16 := G.pow_eq
  have hPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G.hw_hi
  have hPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hMul : k * bankSz w ≤ 15 * bankSz w := Nat.mul_le_mul_right (bankSz w) hk
  unfold immCapC
  omega

theorem BankGeom.slot_lt_immCap {w slotWords : ℕ} (G : BankGeom w slotWords)
    {s : ℕ} (hs : s ≤ 32) :
    slotBase w slotWords s < immCapC := by
  have h16 := G.pow_eq
  have hPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G.hw_hi
  have hMul : s * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right slotWords hs
  have hSF := G.hSlot_fit
  have hPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  unfold slotBase immCapC
  omega

/-- Memory preserved across all activity of stages `< depth`: stage banks `depth..7`, `ctxSlot`, and
Bank-`14` slots strictly above `sGQSlot ⟨depth, _⟩` (`slot 4 + 3 * depth .. 31`). -/
@[expose] def IsSavedMemAbove (w slotWords depth a : ℕ) : Prop :=
  ((4 + depth) * bankSz w ≤ a ∧ a < 12 * bankSz w) ∨
  (slotBase w slotWords 1 ≤ a ∧ a < slotBase w slotWords 2) ∨
  (slotBase w slotWords (4 + 3 * depth) ≤ a ∧ a < 15 * bankSz w)

theorem isSavedMemAbove_mono {w slotWords d₁ d₂ a : ℕ} (hle : d₁ ≤ d₂)
    (h : IsSavedMemAbove w slotWords d₂ a) :
    IsSavedMemAbove w slotWords d₁ a := by
  rcases h with ⟨h1, h2⟩ | hCtx | ⟨h1, h2⟩
  · have hMul : (4 + d₁) * bankSz w ≤ (4 + d₂) * bankSz w :=
      Nat.mul_le_mul_right _ (by omega)
    exact Or.inl ⟨by omega, h2⟩
  · exact Or.inr (Or.inl hCtx)
  · have hMul : (4 + 3 * d₁) * slotWords ≤ (4 + 3 * d₂) * slotWords :=
      Nat.mul_le_mul_right _ (by omega)
    unfold IsSavedMemAbove
    right; right
    unfold slotBase at h1 ⊢
    exact ⟨by omega, h2⟩

theorem isSavedMemAbove_not_hub {w slotWords depth a : ℕ} (G : BankGeom w slotWords)
    (h : IsSavedMemAbove w slotWords depth a) :
    a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a := by
  have hSF := G.hSlot_fit
  unfold hubBuf1Addr hubBuf2Addr
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h2
  · unfold slotBase at h1; exact Or.inr (by omega)
  · unfold slotBase at h1; exact Or.inr (by omega)

/-- Exposed glue instruction predicate (`ramInstrBits ins ≤ 500` independent of `r_A`). -/
@[expose] def InstrSmallC {r : ℕ} : RAMInstr r → Prop
  | .const d v => RegSmall d = true ∧ v < immCapC
  | .copy d s => RegSmall d = true ∧ RegSmall s = true
  | .bin _ d i j => RegSmall d = true ∧ RegSmall i = true ∧ RegSmall j = true
  | .load d a => RegSmall d = true ∧ RegSmall a = true
  | .store a s => RegSmall a = true ∧ RegSmall s = true
  | .jump t => t < immCapC
  | .branch (.eq i j) t => RegSmall i = true ∧ RegSmall j = true ∧ t < immCapC
  | .branch (.lt i j) t => RegSmall i = true ∧ RegSmall j = true ∧ t < immCapC
  | .rand d s => RegSmall d = true ∧ RegSmall s = true
  | .query p l o n => RegSmall p = true ∧ RegSmall l = true ∧ RegSmall o = true ∧ RegSmall n = true
  | .«macro» m p l o n =>
      m < immCapC ∧ RegSmall p = true ∧ RegSmall l = true ∧ RegSmall o = true ∧ RegSmall n = true
  | .halt p l => RegSmall p = true ∧ RegSmall l = true

@[expose] def ProgSmallC {r : ℕ} (p : RAMProgram r) : Prop :=
  ∀ ins ∈ p, InstrSmallC ins

theorem progSmallC_append {r : ℕ} {p₁ p₂ : RAMProgram r}
    (h₁ : ProgSmallC p₁) (h₂ : ProgSmallC p₂) : ProgSmallC (p₁ ++ p₂) := by
  intro ins hm
  rcases List.mem_append.1 hm with hm | hm
  · exact h₁ ins hm
  · exact h₂ ins hm

theorem ramInstrBits_le_of_instrSmallC {r : ℕ} {ins : RAMInstr r} (h : InstrSmallC ins) :
    ramInstrBits ins ≤ 500 := by
  have hReg : ∀ {rg : Fin r}, RegSmall rg = true → natFieldBits rg.val ≤ 26 := fun hR => by
    simp only [RegSmall, decide_eq_true_eq] at hR
    exact le_trans (natFieldBits_le_of_lt_pow hR) (by decide)
  have hImm : ∀ {v : ℕ}, v < immCapC → natFieldBits v ≤ 392 := fun hV => by
    unfold immCapC at hV
    exact le_trans (natFieldBits_le_of_lt_pow hV) (by decide)
  cases ins with
  | const d v => have := hReg h.1; have := hImm h.2; simp only [ramInstrBits]; omega
  | copy d s => have := hReg h.1; have := hReg h.2; simp only [ramInstrBits]; omega
  | bin _ d i j =>
      have := hReg h.1; have := hReg h.2.1; have := hReg h.2.2; simp only [ramInstrBits]; omega
  | load d a => have := hReg h.1; have := hReg h.2; simp only [ramInstrBits]; omega
  | store a s => have := hReg h.1; have := hReg h.2; simp only [ramInstrBits]; omega
  | jump t => have := hImm h; simp only [ramInstrBits]; omega
  | branch cond t =>
      cases cond <;>
        (have := hReg h.1; have := hReg h.2.1; have := hImm h.2.2; simp only [ramInstrBits]; omega)
  | rand d s => have := hReg h.1; have := hReg h.2; simp only [ramInstrBits]; omega
  | query p l o n =>
      have := hReg h.1; have := hReg h.2.1; have := hReg h.2.2.1; have := hReg h.2.2.2
      simp only [ramInstrBits]; omega
  | «macro» m p l o n =>
      have := hImm h.1; have := hReg h.2.1; have := hReg h.2.2.1
      have := hReg h.2.2.2.1; have := hReg h.2.2.2.2
      simp only [ramInstrBits]; omega
  | halt p l => have := hReg h.1; have := hReg h.2; simp only [ramInstrBits]; omega

theorem ramInstrBits_sum_le_of_progSmallC {r : ℕ} :
    ∀ {p : RAMProgram r}, ProgSmallC p → (p.map ramInstrBits).sum ≤ 500 * p.length
  | [], _ => by simp
  | ins :: rest, h => by
      have h1 := ramInstrBits_le_of_instrSmallC (h ins (List.mem_cons_self ..))
      have h2 := ramInstrBits_sum_le_of_progSmallC (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem idxTableCode_progSmallC {r : ℕ} (regKey regTmp : Fin r)
    (hK : RegSmall regKey = true) (hT : RegSmall regTmp = true) :
    ∀ (startIdx : ℕ) (tgts : List ℕ) (faultPC : ℕ),
      startIdx + tgts.length < immCapC →
      faultPC < immCapC →
      (∀ t ∈ tgts, t < immCapC) →
      ProgSmallC (idxTableCode regKey regTmp startIdx tgts faultPC)
  | _, [], faultPC, _, hF, _ => by simp [ProgSmallC, idxTableCode, InstrSmallC, hF]
  | idx, tgt :: rest, faultPC, hIdx, hF, hTgts => by
      simp only [idxTableCode]
      simp only [List.length_cons] at hIdx
      have h0 : idx < immCapC := by omega
      have hTgt := hTgts tgt (List.mem_cons_self ..)
      exact progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, hK, hT, h0, hTgt])
        (idxTableCode_progSmallC regKey regTmp hK hT (idx + 1) rest faultPC
          (by omega) hF fun t ht => hTgts t (List.mem_cons_of_mem _ ht))

theorem wordShiftLeft1Code_progSmallC {r_R r_A basePC : ℕ} (hPC : basePC + 26 < immCapC) :
    ProgSmallC (wordShiftLeft1Code (r_R := r_R) (r_A := r_A) basePC) := by
  have h5 : basePC + 5 < immCapC := by omega
  have h16 : basePC + 16 < immCapC := by omega
  have h24 : basePC + 24 < immCapC := by omega
  simp [ProgSmallC, wordShiftLeft1Code, InstrSmallC, regSmall_sys, h5, h16, h24]

theorem wordShiftRight1PackCode_progSmallC {r_R r_A basePC : ℕ} (hPC : basePC + 24 < immCapC) :
    ProgSmallC (wordShiftRight1PackCode (r_R := r_R) (r_A := r_A) basePC) := by
  have h5 : basePC + 5 < immCapC := by omega
  have h16 : basePC + 16 < immCapC := by omega
  have h24 : basePC + 24 < immCapC := by omega
  simp [ProgSmallC, wordShiftRight1PackCode, InstrSmallC, regSmall_sys, h5, h16, h24]

theorem queryDispatchCode_progSmallC {r_R r_A w n_q : ℕ} (mode : CapMode)
    (rLen rOutLen : Fin (linkRegs r_R r_A)) (abortPC dPC : ℕ)
    (hw : w ≤ 192) (hL : RegSmall rLen = true) (hOL : RegSmall rOutLen = true)
    (hAb : abortPC < immCapC) (hD : dPC + 30 < immCapC) :
    ProgSmallC (queryDispatchCode w n_q mode rLen rOutLen abortPC dPC) := by
  have hMin : min n_q (2 ^ w - 1) < immCapC := by
    unfold immCapC; have := Nat.pow_le_pow_right (n := 2) (by decide) hw; have := Nat.one_le_two_pow (n := w); omega
  have h2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have hLeaf : ∀ (cls : Fin 4) (donePC : ℕ), donePC < immCapC →
      ProgSmallC (capLeafCode rLen rOutLen cls abortPC donePC) := fun _ _ hDone => by
    simp [ProgSmallC, capLeafCode, InstrSmallC, regSmall_cap, regSmall_sys, hL, hOL, hAb, hDone]
  cases mode <;> (dsimp only [queryDispatchCode]; repeat' (with_reducible apply progSmallC_append)) <;>
    first
    | exact hLeaf _ _ (by omega)
    | (simp [ProgSmallC, InstrSmallC, regSmall_sys, hL, hOL, hMin, hAb, h2]; repeat' (first | apply And.intro | omega))

theorem primHubTailCode_progSmallC {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) (retTargets : List ℕ) (faultPC : ℕ)
    (hB1 : hubBuf1 < immCapC) (hB2 : hubBuf2 < immCapC)
    (hD : dPC < immCapC) (hAfter : afterDPC + 460 < immCapC)
    (hFl : faultPC < immCapC)
    (hRLen : retTargets.length < 2 ^ 64)
    (hRets : ∀ t ∈ retTargets, t < immCapC) :
    ProgSmallC (primHubTailCode (r_A := r_A) hr hubBuf1 hubBuf2 dPC afterDPC retTargets faultPC) := by
  have rsHC : RegSmall (regHubCaller (r_A := r_A) hr) = true := regSmall_fR _ (by simp)
  have rsHW : RegSmall (regHubWrap (r_A := r_A) hr) = true := regSmall_fR _ (by simp)
  have rsSO : RegSmall (regHubSaveOut (r_A := r_A) hr) = true := regSmall_fR _ (by simp)
  have hRetPC : hubRetTreePC afterDPC < immCapC := by unfold hubRetTreePC; omega
  have cLt : ∀ k ≤ 4, k < immCapC := fun k hk => lt_of_le_of_lt hk (by unfold immCapC; decide)
  dsimp only [primHubTailCode, hubPassEntryCode, hubStripFalsePairCode, hubLiftInr2PreSubCode,
    hubLiftInr2PostSubCode, hubLiftInrRawPairCode, hubFlipTagPairCode]
  repeat' (with_reducible apply progSmallC_append)
  all_goals first
    | exact wordShiftRight1PackCode_progSmallC (by omega)
    | exact wordShiftLeft1Code_progSmallC (by omega)
    | exact idxTableCode_progSmallC (regHubWrap hr) regTmp1 rsHW (regSmall_sys (by decide)) 0 _ faultPC
        (by simp; omega) hFl (fun t ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega)
    | exact idxTableCode_progSmallC (regHubCaller hr) regTmp1 rsHC (regSmall_sys _) 0 retTargets faultPC
        (by simpa [Nat.zero_add, immCapC] using Nat.lt_trans hRLen (by decide : 2 ^ 64 < 2 ^ 195)) hFl hRets
    | simp [ProgSmallC, InstrSmallC, rsSO, rsHW, regSmall_sys, hB1, hB2, hD, hRetPC, cLt 0 (by decide), cLt 1 (by decide), cLt 2 (by decide), cLt 3 (by decide), cLt 4 (by decide)]

theorem streamAppendCode_progSmallC {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (basePC : ℕ)
    (hSB : RegSmall rSrcBase = true) (hSL : RegSmall rSrcLen = true)
    (hDB : RegSmall rDstBase = true) (hDL : RegSmall rDstLen = true)
    (hZ : RegSmall rZero = true) (hO : RegSmall rOne = true) (hW : RegSmall rW = true)
    (hI : RegSmall rIdx = true) (h1 : RegSmall rTmp1 = true)
    (h2 : RegSmall rTmp2 = true) (h3 : RegSmall rTmp3 = true)
    (hPC : basePC + 23 < immCapC) :
    ProgSmallC (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW
      rIdx rTmp1 rTmp2 rTmp3 basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have p1 : basePC + 1 < immCapC := by omega
  have p15 : basePC + 2 + 13 < immCapC := by omega
  have p16 : basePC + 2 + 14 < immCapC := by omega
  have p22 : basePC + 22 < immCapC := by omega
  simp [ProgSmallC, streamAppendCode, InstrSmallC, hSB, hSL, hDB, hDL, hZ, hO, hW,
    hI, h1, h2, h3, c0, p1, p15, p16, p22]

theorem concatPackToACode_progSmallC {r_R r_A basePC : ℕ} (hPC : basePC + 46 < immCapC) :
    ProgSmallC (concatPackToACode (r_R := r_R) (r_A := r_A) basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  dsimp only [concatPackToACode]
  refine progSmallC_append (progSmallC_append ?_ ?_) ?_
  · simp [ProgSmallC, InstrSmallC, regSmall_sys, c0]
  · exact streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (basePC + 1)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)
  · exact streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (basePC + 23)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)

theorem ramLoadAtBankCode_progSmallC {r_R r_A : ℕ}
    (rSrcBase rSrcLen : Fin (linkRegs r_R r_A)) (basePC : ℕ)
    (hSB : RegSmall rSrcBase = true) (hSL : RegSmall rSrcLen = true)
    (hPC : basePC + 26 < immCapC) :
    ProgSmallC (ramLoadAtBankCode rSrcBase rSrcLen basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  dsimp only [ramLoadAtBankCode]
  refine progSmallC_append ?_
    (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (basePC + 3)
      hSB hSL (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega))
  simp [ProgSmallC, InstrSmallC, regSmall_sys, hSL, c0]

theorem ramLoadCtxCode_progSmallC {r_R r_A ctxPtr ctxLen basePC : ℕ}
    (hCP : ctxPtr < immCapC) (hCL : ctxLen < immCapC) (hPC : basePC + 51 < immCapC) :
    ProgSmallC (ramLoadCtxCode (r_R := r_R) (r_A := r_A) ctxPtr ctxLen basePC) := by
  dsimp only [ramLoadCtxCode]
  exact progSmallC_append
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hCP, hCL])
    (concatPackToACode_progSmallC (by omega))

theorem copyWordsCode_progSmallC {r : ℕ}
    (rSrc rDst rCnt rOne rIdx rAddr rVal : Fin r) (basePC : ℕ)
    (hS : RegSmall rSrc = true) (hD : RegSmall rDst = true) (hC : RegSmall rCnt = true)
    (hO : RegSmall rOne = true) (hI : RegSmall rIdx = true)
    (hA : RegSmall rAddr = true) (hV : RegSmall rVal = true)
    (hPC : basePC + 9 < immCapC) :
    ProgSmallC (copyWordsCode rSrc rDst rCnt rOne rIdx rAddr rVal basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have p1 : basePC + 1 < immCapC := by omega
  have p8 : basePC + 8 < immCapC := by omega
  simp [ProgSmallC, copyWordsCode, InstrSmallC, hS, hD, hC, hO, hI, hA, hV, c0, p1, p8]

theorem writeConstWordsCode_progSmallC {r : ℕ} (regAddr regVal : Fin r)
    (hA : RegSmall regAddr = true) (hV : RegSmall regVal = true) :
    ∀ (dstCur : ℕ) (ws : List ℕ),
      dstCur + ws.length < immCapC →
      (∀ v ∈ ws, v < immCapC) →
      ProgSmallC (writeConstWordsCode regAddr regVal dstCur ws)
  | _, [], _, _ => by simp [ProgSmallC, writeConstWordsCode]
  | dstCur, v :: rest, hEnd, hWs => by
      simp only [writeConstWordsCode]
      simp only [List.length_cons] at hEnd
      have hd : dstCur < immCapC := by omega
      have hv : v < immCapC := hWs v (List.mem_cons_self ..)
      exact progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, hA, hV, hd, hv])
        (writeConstWordsCode_progSmallC regAddr regVal hA hV (dstCur + 1) rest
          (by omega) fun u hu => hWs u (List.mem_cons_of_mem _ hu))

theorem zeroWordsCode_progSmallC {r : ℕ} (rZero rOne rDA rEnd : Fin r)
    (dstBase nWords basePC : ℕ)
    (hZ : RegSmall rZero = true) (hO : RegSmall rOne = true)
    (hDA : RegSmall rDA = true) (hE : RegSmall rEnd = true)
    (hDst : dstBase + nWords < immCapC) (hPC : basePC + 7 < immCapC) :
    ProgSmallC (zeroWordsCode rZero rOne rDA rEnd dstBase nWords basePC) := by
  have d0 : dstBase < immCapC := by omega
  have p2 : basePC + 2 < immCapC := by omega
  have p6 : basePC + 6 < immCapC := by omega
  simp [ProgSmallC, zeroWordsCode, InstrSmallC, hZ, hO, hDA, hE, d0, hDst, p2, p6]

theorem extractBoolBitCode_progSmallC {r_R r_A : ℕ}
    (regBit : Fin (linkRegs r_R r_A)) (basePC : ℕ)
    (hB : RegSmall regBit = true) (hPC : basePC + 6 < immCapC) :
    ProgSmallC (extractBoolBitCode regBit basePC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have p5 : basePC + 5 < immCapC := by omega
  simp [ProgSmallC, extractBoolBitCode, InstrSmallC, regSmall_sys, hB, c0, p5]

theorem loadBoolAtBankCode_progSmallC {r_R r_A : ℕ}
    (regBit : Fin (linkRegs r_R r_A)) (hB : RegSmall regBit = true) :
    ProgSmallC (loadBoolAtBankCode regBit) := by
  simp [ProgSmallC, loadBoolAtBankCode, InstrSmallC, regSmall_sys, hB]

theorem qRouter2Code_progSmallC {r_R r_A : ℕ}
    (rHC : Fin (linkRegs r_R r_A)) (callerID primCallPC chalCallPC : ℕ)
    (hHC : RegSmall rHC = true) (hID : callerID < immCapC)
    (hP : primCallPC < immCapC) (hC : chalCallPC < immCapC) :
    ProgSmallC (qRouter2Code rHC callerID primCallPC chalCallPC) := by
  simp [ProgSmallC, qRouter2Code, InstrSmallC, regSmall_sys, hHC, hID, hP, hC]

theorem constBootHeader_progSmallC {r_R r_A w cap0 cap1 cap2 cap3 : ℕ} (hw : w ≤ 192) :
    ProgSmallC (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3) := by
  have hPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw
  have hPos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have m0 : min cap0 (2 ^ w - 1) < immCapC := by unfold immCapC; omega
  have m1 : min cap1 (2 ^ w - 1) < immCapC := by unfold immCapC; omega
  have m2 : min cap2 (2 ^ w - 1) < immCapC := by unfold immCapC; omega
  have m3 : min cap3 (2 ^ w - 1) < immCapC := by unfold immCapC; omega
  simp [ProgSmallC, constBootHeader, InstrSmallC, regSmall_sys, c0, c1, m0, m1, m2, m3]

end LayoutAndGlue

/-! ## §2. Unified `PrimEnv` Interface & Its 4 Concrete Instances (`l2Adv`, `l2Coin`, `l3Adv`, `l3Coin`) -/

section PrimEnvDefs

/-- Unified global machine state invariant maintained across all stage & hub transitions. -/
structure GlobalStateInv {r_A : ℕ} (w : ℕ) (c : RAMCfg (linkRegs rChain r_A)) : Prop where
  hZero : c.data.regs regZero = 0
  hOne : c.data.regs regOne = 1
  hW : c.data.regs regW = w
  hMemFits : ∀ a, c.data.mem a < 2 ^ w
  hTouched : ∀ a ∈ c.touched, a < 15 * bankSz w
  hCapsFit : ∀ cls : Fin 4, Fits w (c.data.regs (capReg cls))

/-- Abstract `PrimHub` environment decoupling `BankedChain` stages from the ambient target oracle
(`Prim + W` in L2 `Adv`, `Prim` in L2 `Coin`, `(Base + Prim) + W` in L3 `Adv`, `Base + Prim` in L3 `Coin`). -/
structure PrimEnv {ιP ιOut : Type} (Prim : OracleSpec ιP) (bPrim : Prim.Domain → ℕ)
    (spec_out : OracleSpec ιOut) (ansOut : spec_out.Domain → ℕ)
    (mode : CapMode) (clsPred : Fin 4 → spec_out.Domain → Bool)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)] where
  primCls : Fin 4
  hClsLt : primCls.val < modeNumClasses mode
  midPrimHubPC : ℕ → ℕ
  hMidHubOff : ∀ afterDPC, afterDPC ≤ midPrimHubPC afterDPC ∧ midPrimHubPC afterDPC ≤ afterDPC + 447
  simPrim : (pq : Prim.Domain) →
    OracleComp (unifSpec + specAnsAt spec_out ansOut)
      { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a }
  exec_midPrim : ∀ {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w slotWords maxTime abortPC dPC faultPC callerID : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hMode : ModeSpec mode spec_out w clsPred)
    (hCaller : callerID < retTargets.length)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    {pq : Prim.Domain} {rem : List Bool}
    (c : RAMCfg (linkRegs rChain r_A))
    (hGInv : GlobalStateInv w c)
    (hpc : c.pc = midPrimHubPC (dPC + queryDispatchLen mode))
    (hHC : c.data.regs (regHubCaller hrChain) = callerID)
    (hCapPos : 0 < c.data.regs (capReg primCls))
    (hInBank : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bankSz w)
    (hDec : BitCodec.decode (α := (Prim + G).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem))
    (_hAnsFit : ∀ a : Prim.Range pq, ShortAnsAt Prim bPrim pq a →
      let callerAns := BitCodec.encode (⟨.inl pq, a⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
      Fits w (callerAns.length + 1) ∧
      wordsFor w (callerAns.length + 1) ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w callerAns).length ≤ 12 * bankSz w ∧
      c.time + 150 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) +
        34 * (packBits w callerAns).length ≤ maxTime)
    (_hPreTime : c.time + 85 + 34 * wordsFor w (c.data.regs regALen) ≤ maxTime),
    ∃ nextC : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c) =
        (simPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
        GlobalStateInv w (nextC ans) ∧
        (nextC ans).pc = retTargets[callerID]'hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg primCls) = c.data.regs (capReg primCls) - 1 ∧
        (∀ rg : Fin (linkRegs rChain r_A),
          IsHubSavedReg hrChain primCls rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).time ≤ c.time + 150 + 2 * (callerID + 1) +
          34 * wordsFor w (c.data.regs regALen) + 34 * (packBits w bits).length

private theorem decode_inl_retag {α β γ : Type} [BitCodec α] [BitCodec β] [BitCodec γ]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    BitCodec.decode (α := α ⊕ γ) bs = some (.inl a, rem) := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨a', r'⟩, ha, heq⟩ := h
      cases heq
      exact ⟨(a', r'), ha, rfl⟩
    · simp [BitCodec.decode] at h

theorem globalStateInv_of_hubNext {r_A w slotWords : ℕ} (G_geom : BankGeom w slotWords)
    {primCls : Fin 4} {c c' : RAMCfg (linkRegs rChain r_A)} {nOut : ℕ}
    (hG : GlobalStateInv w c)
    (hSaved : ∀ rg, IsHubSavedReg hrChain primCls rg → c'.data.regs rg = c.data.regs rg)
    (hCapDec : c'.data.regs (capReg primCls) = c.data.regs (capReg primCls) - 1)
    (hMemFits : ∀ a, c'.data.mem a < 2 ^ w)
    (hAP_lt : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hOutLt : c.data.regs regAOut + nOut ≤ 12 * bankSz w)
    (hTc : c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
      Finset.Ico (c.data.regs regAPtr)
        (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
      Finset.Ico (c.data.regs regAOut) (c.data.regs regAOut + nOut) ∪
      Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w)) :
    GlobalStateInv w c' := by
  have hB4 : 4 ≤ bankSz w := G_geom.bank_ge_four
  have hAP0 : c.data.regs regAPtr < 15 * bankSz w := by omega
  refine
    { hZero := (hSaved regZero (isHubSavedReg_regZero hrChain primCls)).trans hG.hZero
      hOne := (hSaved regOne (isHubSavedReg_regOne hrChain primCls)).trans hG.hOne
      hW := (hSaved regW (isHubSavedReg_regW hrChain primCls)).trans hG.hW
      hMemFits := hMemFits
      hTouched := fun a ha => by
        have ha' := hTc ha
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'
        unfold hubBuf2Addr at ha'
        rcases ha' with (((rfl | hOld) | hIn) | hOut) | hHub
        · exact hAP0
        · exact hG.hTouched a hOld
        · omega
        · omega
        · omega
      hCapsFit := fun cls => by
        by_cases hEq : cls = primCls
        · subst hEq
          rw [hCapDec]
          have hCF := hG.hCapsFit cls
          unfold Fits at hCF ⊢; omega
        · rw [hSaved (capReg cls) (isHubSavedReg_otherCap hrChain hEq)]
          exact hG.hCapsFit cls }

/-- **Instance 1 (`primEnv_l2Adv`):** L2 `Adv` chains (`spec_out = Prim + W_leaf`, `CapMode.twoSum`,
`.inl pq` routed via `hubPassEntryPC`). -/
@[expose] def primEnv_l2Adv {ιP ιW : Type} (Prim : OracleSpec ιP) (W_leaf : OracleSpec ιW)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    PrimEnv Prim bPrim (Prim + W_leaf) (ansBudgetSum bPrim bChal) .twoSum clsPredTwoSum where
  primCls := 0
  hClsLt := by decide
  midPrimHubPC := hubPassEntryPC
  hMidHubOff afterDPC := by unfold hubPassEntryPC; omega
  simPrim pq :=
    (fun ans : { a : (Prim + W_leaf).Range (.inl pq) //
        ShortAnsAt (Prim + W_leaf) (ansBudgetSum bPrim bChal) (.inl pq) a } =>
      (⟨ans.1, (shortAnsAt_sum_inl_iff bPrim bChal pq ans.1).1 ans.2⟩ :
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })) <$>
    (OracleSpec.query
      (spec := unifSpec + specAnsAt (Prim + W_leaf) (ansBudgetSum bPrim bChal))
      (.inr (.inl pq)) :
      OracleComp (unifSpec + specAnsAt (Prim + W_leaf) (ansBudgetSum bPrim bChal)) _)
  exec_midPrim := by
    intro ιG G _ _ r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit1 _hInBuf1 hDec
      hAnsFit hPreTime
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    have hLenFit : Fits w (c.data.regs regALen) := by unfold Fits at hLenFit1 ⊢; omega
    have hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) := by
      unfold Fits; omega
    have hDecW : BitCodec.decode (α := (Prim + W_leaf).Domain)
        (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) =
        some (.inl pq, rem) := decode_inl_retag hDec
    obtain ⟨nextW, hSimW, hPropsW⟩ :=
      hubExec_pass (spec := Prim + W_leaf) (ansBudget := ansBudgetSum bPrim bChal)
        hMode hCaller H (clsL := 0) (by decide) (q := .inl pq) rfl c hpc
        hGInv.hZero hGInv.hOne hHC hCapPos (hGInv.hCapsFit 0) hLenFit hInFit hGInv.hMemFits hDecW
        (fun ans => by
          have hSh : ShortAnsAt Prim bPrim pq ans.1 :=
            (shortAnsAt_sum_inl_iff bPrim bChal pq ans.1).1 ans.2
          obtain ⟨hF1, _, hOutB, hT⟩ := hAnsFit ans.1 hSh
          have hBitsEq : BitCodec.encode (⟨.inl pq, ans.1⟩ :
              Σ q' : (Prim + W_leaf).Domain, (Prim + W_leaf).Range q') =
            BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') := rfl
          rw [hBitsEq]
          refine ⟨by unfold Fits at hF1 ⊢; omega, by unfold Fits; omega, ?_⟩
          have h1 : wordsFor w (c.data.regs regALen) ≤ 34 * wordsFor w (c.data.regs regALen) :=
            Nat.le_mul_of_pos_left _ (by decide)
          have h2 : (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ :
              Σ q' : (Prim + G).Domain, (Prim + G).Range q'))).length ≤
            34 * (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ :
              Σ q' : (Prim + G).Domain, (Prim + G).Range q'))).length :=
            Nat.le_mul_of_pos_left _ (by decide)
          omega)
        (by
          have h1 : wordsFor w (c.data.regs regALen) ≤ 34 * wordsFor w (c.data.regs regALen) :=
            Nat.le_mul_of_pos_left _ (by decide)
          omega)
    let liftAns : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
        { a : (Prim + W_leaf).Range (.inl pq) //
          ShortAnsAt (Prim + W_leaf) (ansBudgetSum bPrim bChal) (.inl pq) a } :=
      fun a => ⟨a.1, (shortAnsAt_sum_inl_iff bPrim bChal pq a.1).2 a.2⟩
    refine ⟨fun a => nextW (liftAns a), ?_, fun a => ?_⟩
    · rw [hSimW, map_eq_bind_pure_comp, bind_assoc]
      refine bind_congr fun ansW => ?_
      simp [Function.comp, liftAns]
    · obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ :=
        hPropsW (liftAns a)
      obtain ⟨_, _, hOutB, _⟩ := hAnsFit a.1 a.2
      have hBitsEq : BitCodec.encode (⟨.inl pq, a.1⟩ :
          Σ q' : (Prim + W_leaf).Domain, (Prim + W_leaf).Range q') =
        BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') := rfl
      have hGNext : GlobalStateInv w (nextW (liftAns a)) :=
        globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN (by omega)
          (by rw [hBitsEq]; omega) hTcN
      refine ⟨hGNext, hpcN, ?_, hAON, hCapN, hSavedN, ?_, ?_, hqN, ?_⟩
      · simpa [liftAns, hBitsEq] using hOLN
      · intro j hj; simpa [liftAns, hBitsEq] using hInN j (by simpa [liftAns, hBitsEq] using hj)
      · intro addr hH hO; exact hOutN addr hH (by simpa [liftAns, hBitsEq] using hO)
      · dsimp only [liftAns] at htN ⊢
        rw [hBitsEq] at htN
        have h1 : wordsFor w (c.data.regs regALen) ≤ 34 * wordsFor w (c.data.regs regALen) :=
          Nat.le_mul_of_pos_left _ (by decide)
        have h2 : (packBits w (BitCodec.encode (⟨.inl pq, a.1⟩ :
            Σ q' : (Prim + G).Domain, (Prim + G).Range q'))).length ≤
          34 * (packBits w (BitCodec.encode (⟨.inl pq, a.1⟩ :
            Σ q' : (Prim + G).Domain, (Prim + G).Range q'))).length :=
          Nat.le_mul_of_pos_left _ (by decide)
        omega

/-- **Instance 2 (`primEnv_l2Coin`):** L2 `Coin` chains (`spec_out = Prim`, `CapMode.one`,
`.inl pq` routed via `hubStripFalseEntryPC`). -/
@[expose] def primEnv_l2Coin {ιP : Type} (Prim : OracleSpec ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) :
    PrimEnv Prim bPrim Prim bPrim .one clsPredOne where
  primCls := 0
  hClsLt := by decide
  midPrimHubPC := hubStripFalseEntryPC
  hMidHubOff afterDPC := by unfold hubStripFalseEntryPC; omega
  simPrim pq :=
    OracleSpec.query (spec := unifSpec + specAnsAt Prim bPrim) (.inr pq)
  exec_midPrim := by
    intro ιG G _ _ r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit1 hInBuf1 hDec
      hAnsFit hPreTime
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hLenFit : Fits w (c.data.regs regALen) := by unfold Fits at hLenFit1 ⊢; omega
    have hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) := by
      unfold Fits; omega
    have hInBuf : wordsFor w (c.data.regs regALen) ≤ bankSz w :=
      le_trans (wordsFor_mono w (Nat.le_succ _)) hInBuf1
    obtain ⟨nextC, hSim, hProps⟩ :=
      hubExec_stripFalse (spec := Prim) (G := G) (ansBudget := bPrim)
        hMode hCaller H (clsL := 0) (by decide) (pq := pq) rfl c hpc
        hGInv.hZero hGInv.hOne hGInv.hW hHC hCapPos (hGInv.hCapsFit 0)
        hLenFit hInFit hInBuf (Or.inl (by unfold hubBuf1Addr; omega)) hGInv.hMemFits hDec
        (fun ans => by
          obtain ⟨hF1, hWB1, hOutB, hT⟩ := hAnsFit ans.1 ans.2
          refine ⟨by unfold Fits at hF1 ⊢; omega, ?_, by unfold Fits; omega,
            Or.inl (by unfold hubBuf1Addr; omega), by omega⟩
          rw [packBits_length hw0]
          exact le_trans (wordsFor_mono w (Nat.le_succ _)) hWB1)
        (by omega)
    refine ⟨nextC, hSim, fun ans => ?_⟩
    obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ := hProps ans
    obtain ⟨_, _, hOutB, _⟩ := hAnsFit ans.1 ans.2
    have hGNext : GlobalStateInv w (nextC ans) :=
      globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN (by omega) (by omega) hTcN
    exact ⟨hGNext, hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hqN, by omega⟩

/-- **Instance 3 (`primEnv_l3Adv`):** L3/Main `Adv` chains (`spec_out = (Base + Prim) + W_leaf`,
`CapMode.twoSum`, `.inl pq` routed via `hubLiftInr2EntryPC`). -/
@[expose] def primEnv_l3Adv {ιB ιP ιW : Type} (Base : OracleSpec ιB) (Prim : OracleSpec ιP)
    (W_leaf : OracleSpec ιW)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    PrimEnv Prim bPrim ((Base + Prim) + W_leaf)
      (ansBudgetSum (ansBudgetSum bBase bPrim) bChal) .twoSum clsPredTwoSum where
  primCls := 0
  hClsLt := by decide
  midPrimHubPC := hubLiftInr2EntryPC
  hMidHubOff afterDPC := by unfold hubLiftInr2EntryPC; omega
  simPrim pq :=
    (fun ans : { a : ((Base + Prim) + W_leaf).Range (.inl (.inr pq)) //
        ShortAnsAt ((Base + Prim) + W_leaf)
          (ansBudgetSum (ansBudgetSum bBase bPrim) bChal) (.inl (.inr pq)) a } =>
      (⟨ans.1, (shortAnsAt_sum_inr_iff bBase bPrim pq ans.1).1
          ((shortAnsAt_sum_inl_iff (ansBudgetSum bBase bPrim) bChal (.inr pq) ans.1).1 ans.2)⟩ :
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })) <$>
    (OracleSpec.query
      (spec := unifSpec + specAnsAt ((Base + Prim) + W_leaf)
        (ansBudgetSum (ansBudgetSum bBase bPrim) bChal))
      (.inr (.inl (.inr pq))) :
      OracleComp (unifSpec + specAnsAt ((Base + Prim) + W_leaf)
        (ansBudgetSum (ansBudgetSum bBase bPrim) bChal)) _)
  exec_midPrim := by
    intro ιG G _ _ r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit1 hInBuf1 hDec
      hAnsFit hPreTime
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    have hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) := by
      unfold Fits; omega
    obtain ⟨nextW, hSimW, hPropsW⟩ :=
      hubExec_liftInr2 (Base := Base) (Prim := Prim) (W := W_leaf) (G := G)
        (ansBudget := ansBudgetSum (ansBudgetSum bBase bPrim) bChal)
        hMode hCaller H (clsL := 0) (by decide) (pq := pq) rfl c hpc
        hGInv.hZero hGInv.hOne hGInv.hW hHC hCapPos (hGInv.hCapsFit 0)
        hLenFit1 hInFit hInBuf1 (Or.inl (by unfold hubBuf1Addr; omega)) hGInv.hMemFits hDec
        (fun ans => by
          have hSh : ShortAnsAt Prim bPrim pq ans.1 :=
            (shortAnsAt_sum_inr_iff bBase bPrim pq ans.1).1
              ((shortAnsAt_sum_inl_iff (ansBudgetSum bBase bPrim) bChal (.inr pq) ans.1).1 ans.2)
          obtain ⟨hF1, hWB1, hOutB, hT⟩ := hAnsFit ans.1 hSh
          exact ⟨hF1, hWB1, by unfold Fits; omega,
            Or.inl (by unfold hubBuf1Addr; omega), hT⟩)
        hPreTime
    let liftAns : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
        { a : ((Base + Prim) + W_leaf).Range (.inl (.inr pq)) //
          ShortAnsAt ((Base + Prim) + W_leaf)
            (ansBudgetSum (ansBudgetSum bBase bPrim) bChal) (.inl (.inr pq)) a } :=
      fun a => ⟨a.1, (shortAnsAt_sum_inl_iff (ansBudgetSum bBase bPrim) bChal (.inr pq) a.1).2
        ((shortAnsAt_sum_inr_iff bBase bPrim pq a.1).2 a.2)⟩
    refine ⟨fun a => nextW (liftAns a), ?_, fun a => ?_⟩
    · rw [hSimW, map_eq_bind_pure_comp, bind_assoc]
      refine bind_congr fun ansW => ?_
      simp [Function.comp, liftAns]
    · obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ :=
        hPropsW (liftAns a)
      obtain ⟨_, _, hOutB, _⟩ := hAnsFit a.1 a.2
      have hGNext : GlobalStateInv w (nextW (liftAns a)) :=
        globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN (by omega) (by omega) hTcN
      exact ⟨hGNext, hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hqN,
        by dsimp only [liftAns] at htN ⊢; omega⟩

/-- **Instance 4 (`primEnv_l3Coin`):** L3/Main `Coin` chains (`spec_out = Base + Prim`, `CapMode.one`,
`.inl pq` routed via `hubFlipTagEntryPC`). -/
@[expose] def primEnv_l3Coin {ιB ιP : Type} (Base : OracleSpec ιB) (Prim : OracleSpec ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    PrimEnv Prim bPrim (Base + Prim) (ansBudgetSum bBase bPrim) .one clsPredOne where
  primCls := 0
  hClsLt := by decide
  midPrimHubPC := hubFlipTagEntryPC
  hMidHubOff afterDPC := by unfold hubFlipTagEntryPC; omega
  simPrim pq :=
    (fun ans : { a : (Base + Prim).Range (.inr pq) //
        ShortAnsAt (Base + Prim) (ansBudgetSum bBase bPrim) (.inr pq) a } =>
      (⟨ans.1, (shortAnsAt_sum_inr_iff bBase bPrim pq ans.1).1 ans.2⟩ :
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })) <$>
    (OracleSpec.query (spec := unifSpec + specAnsAt (Base + Prim) (ansBudgetSum bBase bPrim))
      (.inr (.inr pq)) :
      OracleComp (unifSpec + specAnsAt (Base + Prim) (ansBudgetSum bBase bPrim)) _)
  exec_midPrim := by
    intro ιG G _ _ r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit1 hInBuf1 hDec
      hAnsFit hPreTime
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    have hw0 : 0 < w := by have := G_geom.hw_lo; omega
    have hLenFit : Fits w (c.data.regs regALen) := by unfold Fits at hLenFit1 ⊢; omega
    have hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) := by
      unfold Fits; omega
    have hInBuf : wordsFor w (c.data.regs regALen) ≤ bankSz w :=
      le_trans (wordsFor_mono w (Nat.le_succ _)) hInBuf1
    obtain ⟨nextW, hSimW, hPropsW⟩ :=
      hubExec_flipTag (Base := Base) (Prim := Prim) (G := G)
        (ansBudget := ansBudgetSum bBase bPrim)
        hMode hCaller H (clsL := 0) (by decide) (pq := pq) rfl c hpc
        hGInv.hZero hGInv.hOne hGInv.hW hHC hCapPos (hGInv.hCapsFit 0)
        hLenFit hInFit hInBuf (Or.inl (by unfold hubBuf1Addr; omega)) hGInv.hMemFits hDec
        (fun ans => by
          have hSh : ShortAnsAt Prim bPrim pq ans.1 :=
            (shortAnsAt_sum_inr_iff bBase bPrim pq ans.1).1 ans.2
          obtain ⟨hF1, hWB1, hOutB, hT⟩ := hAnsFit ans.1 hSh
          refine ⟨by unfold Fits at hF1 ⊢; omega, ?_, by unfold Fits; omega,
            Or.inl (by unfold hubBuf1Addr; omega), by omega⟩
          rw [packBits_length hw0]
          exact le_trans (wordsFor_mono w (Nat.le_succ _)) hWB1)
        (by omega)
    let liftAns : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
        { a : (Base + Prim).Range (.inr pq) //
          ShortAnsAt (Base + Prim) (ansBudgetSum bBase bPrim) (.inr pq) a } :=
      fun a => ⟨a.1, (shortAnsAt_sum_inr_iff bBase bPrim pq a.1).2 a.2⟩
    refine ⟨fun a => nextW (liftAns a), ?_, fun a => ?_⟩
    · rw [hSimW, map_eq_bind_pure_comp, bind_assoc]
      refine bind_congr fun ansW => ?_
      simp [Function.comp, liftAns]
    · obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ :=
        hPropsW (liftAns a)
      obtain ⟨_, _, hOutB, _⟩ := hAnsFit a.1 a.2
      have hGNext : GlobalStateInv w (nextW (liftAns a)) :=
        globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN (by omega) (by omega) hTcN
      exact ⟨hGNext, hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hqN,
        by dsimp only [liftAns] at htN ⊢; omega⟩

end PrimEnvDefs

/-! ## §3. CPS `foldSub` Coroutine Semantics & Bank-0 `advSubOfGameAdv` Base Case -/

section FoldSubAndBase

/-- Lift a pure game computation `OracleComp (unifSpec + G)` into `unifSpec + (Prim + G)`. -/
@[expose] def liftGameToPrim {ιP ιG : Type} (Prim : OracleSpec ιP) (G : OracleSpec ιG) :
    QueryImpl (unifSpec + G) (OracleComp (unifSpec + (Prim + G)))
  | .inl u => (OracleSpec.query (spec := unifSpec + (Prim + G)) (.inl u) :
      OracleComp (unifSpec + (Prim + G)) (unifSpec.Range u))
  | .inr gq => (OracleSpec.query (spec := unifSpec + (Prim + G)) (.inr (.inr gq)) :
      OracleComp (unifSpec + (Prim + G)) (G.Range gq))

theorem simulateQ_simPrimAdv_liftGameToPrim {ιP ιG : Type} {Prim : OracleSpec ιP}
    {G : OracleSpec ιG} {α : Type} (primImpl : QueryImpl Prim ProbComp)
    (oa : OracleComp (unifSpec + G) α) :
    simulateQ (simPrimAdv primImpl G) (simulateQ (liftGameToPrim Prim G) oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | gq <;>
        simp only [simulateQ_bind, simulateQ_spec_query, liftGameToPrim, simPrimAdv] <;>
        exact bind_congr fun r => ih r

theorem eqOnAnsAt_liftGameToPrim {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (bPrim : Prim.Domain → ℕ) {ansG : G.Domain → ℕ} {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + G) α}
    (h : eqOnAnsAt (spec := G) ansG oa₁ oa₂) :
    eqOnAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)
      (simulateQ (liftGameToPrim Prim G) oa₁)
      (simulateQ (liftGameToPrim Prim G) oa₂) := by
  let S_PG := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)
  let emb : QueryImpl (unifSpec + specAnsAt G ansG) (OracleComp S_PG) := fun q =>
    match q with
    | .inl u => (OracleSpec.query (spec := S_PG) (.inl u) : OracleComp S_PG (unifSpec.Range u))
    | .inr gq =>
        (fun a : { x : (Prim + G).Range (.inr gq) //
            ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) (.inr gq) x } =>
          (⟨a.1, (shortAnsAt_sum_inr_iff bPrim ansG gq a.1).1 a.2⟩ :
            { x : G.Range gq // ShortAnsAt G ansG gq x })) <$>
        (OracleSpec.query (spec := S_PG) (.inr (.inr gq)) :
          OracleComp S_PG ((specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)).Range (.inr gq)))
  have hComm : ∀ X : OracleComp (unifSpec + G) α,
      simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
          (simulateQ (liftGameToPrim Prim G) X) =
        simulateQ emb (simulateQ (restrictAnsAt (spec := G) ansG) X) := by
    intro X
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_spec_query, liftGameToPrim, restrictAnsAt, emb]
          exact bind_congr fun r => ih r
        · simp only [simulateQ_bind, simulateQ_spec_query, liftGameToPrim, restrictAnsAt, emb,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
          exact bind_congr fun a =>
            ih (a : { x : (Prim + G).Range (.inr gq) //
              ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) (.inr gq) x }).1
  unfold eqOnAnsAt at h ⊢
  rw [hComm oa₁, hComm oa₂, h]

/-- CPS fold of a `ShortAnsAt (Prim + G)` computation tree against an outer stateful handler
(`stepGame` may either resume its continuation `K_resume` or short-circuit directly to `β`). -/
@[expose] def foldSub {ιP ιG ιOut : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α σ β : Type}
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : (gq : G.Domain) → σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (tree : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α) :
    σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
  OracleComp.construct
    (C := fun _ => σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (fun x st => K_halt x st)
    (fun q _ rec st =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
          fun r => rec r st
      | .inr (.inl pq) =>
          simPrim pq >>= fun ans =>
          rec ⟨ans.1, (shortAnsAt_sum_inl_iff bPrim ansG pq ans.1).2 ans.2⟩ st
      | .inr (.inr gq) =>
          stepGame gq st (fun ans st' =>
            rec ⟨ans.1, (shortAnsAt_sum_inr_iff bPrim ansG gq ans.1).2 ans.2⟩ st'))
    tree

/-- Game-query bit-length bound along `ShortAnsAt (Prim + G)` branches. -/
@[expose] def AllGameQueriesShortAt {ιP ιG : Type} (Prim : OracleSpec ιP) (G : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (bPrim : Prim.Domain → ℕ) (ansG : G.Domain → ℕ) (n_G : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + (Prim + G)) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr (.inl pq) => ∀ a, ShortAnsAt Prim bPrim pq a → r a
      | .inr (.inr gq) => (BitCodec.encode gq).length ≤ n_G ∧ ∀ a, ShortAnsAt G ansG gq a → r a)
    oa

theorem allGameQueriesShortAt_liftGameToPrim {ιP ιG : Type} (Prim : OracleSpec ιP)
    (G : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (bPrim : Prim.Domain → ℕ) (ansG : G.Domain → ℕ) {n_G : ℕ} {α : Type}
    {oa : OracleComp (unifSpec + G) α}
    (h : AllQueriesFitShortAt G n_G ansG oa) :
    AllGameQueriesShortAt Prim G bPrim ansG n_G (simulateQ (liftGameToPrim Prim G) oa) := by
  induction oa with
  | pure _ => trivial
  | queryBind q mx ih =>
      rcases q with u | gq
      · change AllGameQueriesShortAt Prim G bPrim ansG n_G
          (OracleComp.queryBind (.inl u) fun r => simulateQ (liftGameToPrim Prim G) (mx r))
        exact fun r => ih r (h r)
      · change AllGameQueriesShortAt Prim G bPrim ansG n_G
          (OracleComp.queryBind (.inr (.inr gq)) fun a => simulateQ (liftGameToPrim Prim G) (mx a))
        exact ⟨h.1, fun a ha => ih a (h.2 a ha)⟩

/-- Initial memory/register condition below `depth`: `initP0` holds on `[0, 4 * B)` + `fA`, while
banks `4 .. 4 + depth - 1` and stage local registers `0 .. depth - 1` are zeroed (`RAMSnapshot.empty`). -/
@[expose] def InitBelow {r_A : ℕ} (w : ℕ)
    (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (depth : ℕ) (c : RAMCfg (linkRegs rChain r_A)) : Prop :=
  initP0 (fun a => c.data.mem a) (fun k => c.data.regs (fA k)) ∧
  (∀ a, 4 * bankSz w ≤ a → a < (4 + depth) * bankSz w → c.data.mem a = 0) ∧
  (∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c.data.regs (fR i) = 0)

/-- Bank-0 query bridge + return unpacker placed immediately after `compileAdvUnit` (`84` instructions):
* `qBridge` (`31` instructions at `qBridgePC`): saves `(regAOut, regRetIdx, regALen)`, packs raw
  `qBits` into `advQSaveSlot`, copies `qBits` into `sGQSlot 0`, sets `(regOutPtr, regOutLen)`, and
  jumps to `qUpPC`.
* `qRet` (`53` instructions at `qBridgePC + 31`): concatenates `advQSaveSlot` + `(regAPtr, regALen)`
  into `regAdvSaveOut` via `concatPackToACode`, restores `(regOutLen, regRetIdx)`, and jumps to
  `advDispPC`. -/
@[expose] def advQBridgeAndRetCode {r_A : ℕ} (w slotWords qBridgePC qUpPC advDispPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let qSave := advQSaveSlot w slotWords
  let gq0 := sGQSlot w slotWords ⟨0, by decide⟩
  let qRetPC := qBridgePC + 31
  ( [ .copy regAdvSaveOut regAOut,
      .copy regAdvSaveRet regRetIdx,
      .copy regAdvSaveQLen regALen,
      .const regOutPtr qSave,
      .const regSrcB 0 ] ++
    streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (qBridgePC + 5) ++
    [ .const regOutPtr gq0,
      .const regSrcB 0 ] ++
    streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (qBridgePC + 29) ++
    [ .copy regOutLen regAdvSaveQLen,
      .jump qUpPC ] ) ++
  ( [ .copy regOutPtr regAPtr,
      .copy regOutLen regALen,
      .const regStage qSave,
      .copy regALen regAdvSaveQLen,
      .copy regAOut regAdvSaveOut ] ++
    concatPackToACode (qBridgePC + 53 + 5) ++
    [ .copy regOutLen regSrcB,
      .copy regRetIdx regAdvSaveRet,
      .jump advDispPC ] )

@[simp] theorem advQBridgeAndRetCode_length {r_A : ℕ} (w slotWords qBridgePC qUpPC advDispPC : ℕ) :
    (advQBridgeAndRetCode (r_A := r_A) w slotWords qBridgePC qUpPC advDispPC).length = 106 := by
  simp [advQBridgeAndRetCode]

theorem advQBridgeAndRetCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords qBridgePC qUpPC advDispPC : ℕ)
    (hQUp : tgtOK qUpPC) (hDisp : tgtOK advDispPC)
    (hIn : ∀ t, qBridgePC ≤ t → t ≤ qBridgePC + 106 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (advQBridgeAndRetCode w slotWords qBridgePC qUpPC advDispPC) := by
  have pSO : isProtectedCapReg (regAdvSaveOut (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pSR : isProtectedCapReg (regAdvSaveRet (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pSL : isProtectedCapReg (regAdvSaveQLen (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  dsimp only [advQBridgeAndRetCode, concatPackToACode]
  repeat' (with_reducible apply progAllowed_append)
  all_goals first
    | exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
        (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
        (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
    | simp [ProgAllowed, InstrAllowed, pSO, pSR, pSL, hQUp, hDisp,
        show isProtectedCapReg (regStage (r_R := rChain) (r_A := r_A)) = false from rfl,
        show isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false from rfl,
        show isProtectedCapReg (regAOut (r_R := rChain) (r_A := r_A)) = false from rfl,
        show isProtectedCapReg (regRetIdx (r_R := rChain) (r_A := r_A)) = false from rfl,
        show isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false from rfl,
        show isProtectedCapReg (regOutLen (r_R := rChain) (r_A := r_A)) = false from rfl,
        show isProtectedCapReg (regSrcB (r_R := rChain) (r_A := r_A)) = false from rfl]

theorem advQBridgeAndRetCode_progSmallC {r_A w slotWords qBridgePC qUpPC advDispPC : ℕ}
    (G_geom : BankGeom w slotWords)
    (hPC : qBridgePC + 110 < immCapC) (hQUp : qUpPC < immCapC) (hDisp : advDispPC < immCapC) :
    ProgSmallC (advQBridgeAndRetCode (r_A := r_A) w slotWords qBridgePC qUpPC advDispPC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hQS : advQSaveSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  have hGQ : sGQSlot w slotWords ⟨0, by decide⟩ < immCapC := G_geom.slot_lt_immCap (by decide)
  dsimp only [advQSaveSlot, sGQSlot] at hQS hGQ
  have rsSO : RegSmall (regAdvSaveOut (r_A := r_A)) = true := regSmall_fR_chain _
  have rsSR : RegSmall (regAdvSaveRet (r_A := r_A)) = true := regSmall_fR_chain _
  have rsSL : RegSmall (regAdvSaveQLen (r_A := r_A)) = true := regSmall_fR_chain _
  dsimp only [advQBridgeAndRetCode, advQSaveSlot, sGQSlot]
  repeat' (with_reducible apply progSmallC_append)
  all_goals first
    | exact streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ _
        (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
        (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
        (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)
    | exact concatPackToACode_progSmallC (by omega)
    | simp [ProgSmallC, InstrSmallC, rsSO, rsSR, rsSL, regSmall_sys, hQS, hGQ, c0, hQUp, hDisp]

end FoldSubAndBase

end Computational.Proofs.WordRAM.Link.BankedChainExec
