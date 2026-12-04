/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import linkRegs, CapMode, ProgAt, CoupPure, OracleRAMTransducer appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import HubCtx, BankedChain, linkGameAdv1, linkPrefixAdv2 build on TransducerCompose
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec

/-!
# Banked Multi-Stage Word-RAM Chain & Native Leaf Linkers (`BankedChainLink`)

Untrusted companion module to `TransducerCompose` (`0` `ReductionDsl/` or `Session/` imports;
`std3` axioms only) providing:

1. **§1. 5-Way `O(words)` `PrimHub` Execution Specifications (`hubExec_*`):**
   * `hubExec_of_pre_post` + `hubExec_pass` (`wrapIdx = 0`), `hubExec_stripFalse` (`wrapIdx = 1`),
     `hubExec_liftInr2` (`wrapIdx = 2`), `hubExec_liftInrRaw` (`wrapIdx = 3`), and
     `hubExec_flipTag` (`wrapIdx = 4`), all sharing a single `queryDispatchCode` +
     `primHubTailCode` instance with `≤ 150 + 2 * (callerID + 1) + 34 * nw_q + 34 * nw_ans`
     worst-case steps, exact memory framing outside `[hubBuf1, hubBuf2 + bufWords)` and
     `[outDst, outDst + ws.length)`, and preservation of all `IsHubSavedReg` registers; plus
     `InstrSmall` / `ramInstrBits_sum_le_of_instrSmall` for `O(length)` glue bit-size bounds.
2. **§2. Banked Multi-Stage Chain (`BankedChain`) & Single-Relocation Size Bounds.**
3. **§3. Master L2 (`linkGameAdv1`) & L3/Main (`linkPrefixAdv2`) Native Linkers.**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.BankedChainLink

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
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (straightOk straightData
  straightTouched straightWrittenRegs straightHasStore straightHasMem
  straightData_regs_of_not_mem straightData_mem_of_no_store straightTouched_of_no_mem
  ramExec_straight ramExec_straight_jump)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt natFieldBits_le_of_lt_pow
  natFieldBits_mono ramExec ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits capLeafCode
  capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredOne clsPredTwoSum concatPackToACode
  concatPackToACode_exec exec_bin exec_branch_eq_false exec_branch_eq_true exec_const exec_copy
  exec_jump exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA isProtectedCapReg
  leafBitTag linkRegs modeNumClasses modeSpec_one modeSpec_twoSum not_isProtectedCapReg_fR
  not_isProtectedCapReg_sys packBits_length packBits_mem_lt packBits_nil queryDispatchCode
  queryDispatchCode_length queryDispatchLen ramDataFits_empty ramDataFits_ramLoad regALen regAOut
  regAPtr regBank regBankSz regCap0 regCap1 regCap2 regCap3 regCur regOne regOutLen regOutPtr
  regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne
  sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length
  unpackWords_zero wordsFor_ge wordsFor_le wordsFor_le_self wordsFor_mono wordsFor_succ
  wordsFor_zero writeWords_cons writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispBasePC advDispFuel advDispLeaves advHaltSitesAux advQuerySitesAux adv_step_classify_at
  compileAdvUnit compileAdvUnit_length_le compileAdvUnit_progAllowed compileAdvUnit_ramInstrBits_le
  copyWordsCode copyWordsCode_exec copyWordsCode_length coupPure_simulateQ_of_ansAt embA2
  embA2_injective embA2_ne_abortLen embA2_ne_abortPtr progAllowed_append regAbortLen regAbortPtr
  unpackWords_writeWords_packBits writeConstWordsCode writeConstWordsCode_exec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed
  halts_and_eqOnAnsAt_of_coup hubFlipTagEntryPC hubFlipTagPairCode hubFlipTagPairCode_length
  hubLiftInr2EntryPC hubLiftInr2PostSubCode hubLiftInr2PostSubCode_length hubLiftInr2PreSubCode
  hubLiftInr2PreSubCode_length hubLiftInrRawEntryPC hubLiftInrRawPairCode
  hubLiftInrRawPairCode_length hubPassEntryCode hubPassEntryCode_length hubPassEntryPC
  hubRetTreePC hubStripFalseEntryPC hubStripFalsePairCode hubStripFalsePairCode_length
  idxTableCode idxTableCode_exec idxTableCode_length idxTableCode_progAllowed liftCoin1 liftCoin2
  liftEval1 liftEval2 loadBoolAtBankCode loadBoolAtBankCode_exec loadBoolAtBankCode_length
  loadBoolAtBankCode_progAllowed primHubTailCode primHubTailCode_length
  primHubTailCode_progAllowed qRouter2Code qRouter2Code_exec qRouter2Code_length
  qRouter2Code_progAllowed queryDispatch_exec_short ramLoadCtxCode ramLoadCtxCode_exec
  ramLoadCtxCode_length ramLoadCtxCode_progAllowed regHubCaller regHubSaveOut regHubWrap
  relocCallDispPC relocCallUnit relocCallUnit_length_le
  relocCallUnit_progAllowed simPrimAdv simPrimCoin
  simulateQ_simPrimAdv_liftEval1 simulateQ_simPrimAdv_liftEval2 simulateQ_simPrimCoin_liftCoin1
  simulateQ_simPrimCoin_liftCoin2 singleHub_isQueryBoundP_one singleHub_isQueryBoundP_twoSum_inl
  singleHub_isQueryBoundP_twoSum_inr wordShiftLeft1Code wordShiftLeft1Code_exec
  wordShiftLeft1Code_length wordShiftLeft1Code_progAllowed wordShiftRight1PackCode
  wordShiftRight1PackCode_exec wordShiftRight1PackCode_length wordShiftRight1PackCode_progAllowed)

/-! ## §1. 5-Way `O(words)` `PrimHub` Execution Specifications & Glue Bit Bounds -/

section PrimHubExec

/-- Register preservation predicate across any `PrimHub` invocation (with `clsL` decremented). -/
@[expose] def IsHubSavedReg {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4)
    (rg : Fin (linkRegs r_R r_A)) : Prop :=
  rg ∉ ([regHubWrap hr, regHubSaveOut hr, capReg clsL, regStage, regALen, regAOut,
    regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused] : List _)

theorem isHubSavedReg_sys {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4)
    {k : ℕ} (hk : k < 22)
    (hNot69 : k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9)
    (hNotSc : k ≠ 5 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧
      k ≠ 18 ∧ k ≠ 19 ∧ k ≠ 20 ∧ k ≠ 21) :
    IsHubSavedReg (r_A := r_A) hr clsL (sysReg k hk) := by
  have hCap : sysReg (r_R := r_R) (r_A := r_A) k hk ≠ capReg clsL :=
    (capReg_ne_sys clsL hNot69.1 hNot69.2.1 hNot69.2.2.1 hNot69.2.2.2).symm
  have hW1 : sysReg (r_R := r_R) (r_A := r_A) k hk ≠ regHubWrap hr := sysReg_ne_fR k hk _
  have hW2 : sysReg (r_R := r_R) (r_A := r_A) k hk ≠ regHubSaveOut hr := sysReg_ne_fR k hk _
  simp only [IsHubSavedReg, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨hW1, hW2, hCap, ?_⟩
  rcases hNotSc with ⟨h5, h11, h12, h14, h15, h16, h17, h18, h19, h20, h21⟩
  exact ⟨sysReg_ne h5, sysReg_ne h11, sysReg_ne h12, sysReg_ne h14, sysReg_ne h15,
    sysReg_ne h16, sysReg_ne h17, sysReg_ne h18, sysReg_ne h19, sysReg_ne h20, sysReg_ne h21⟩

theorem isHubSavedReg_regZero {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    IsHubSavedReg (r_A := r_A) hr clsL regZero :=
  isHubSavedReg_sys hr clsL (by decide) (by decide) (by decide)

theorem isHubSavedReg_regOne {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    IsHubSavedReg (r_A := r_A) hr clsL regOne :=
  isHubSavedReg_sys hr clsL (by decide) (by decide) (by decide)

theorem isHubSavedReg_regW {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    IsHubSavedReg (r_A := r_A) hr clsL regW :=
  isHubSavedReg_sys hr clsL (by decide) (by decide) (by decide)

theorem isHubSavedReg_regRetIdx {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    IsHubSavedReg (r_A := r_A) hr clsL regRetIdx :=
  isHubSavedReg_sys hr clsL (by decide) (by decide) (by decide)

theorem isHubSavedReg_fR {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) (j : Fin r_R)
    (hj1 : j.val ≠ 1) (hj2 : j.val ≠ 2) :
    IsHubSavedReg (r_A := r_A) hr clsL (fR j) := by
  have hCap : fR (r_A := r_A) j ≠ capReg clsL := (capReg_ne_fR clsL j).symm
  have hSys : ∀ {k : ℕ} {hk : k < 22}, fR (r_A := r_A) j ≠ sysReg k hk :=
    fun {k hk} => (sysReg_ne_fR k hk j).symm
  have hw1 : fR (r_A := r_A) j ≠ regHubWrap hr := fun h => hj1 (Fin.ext_iff.1 (fR_injective h))
  have hw2 : fR (r_A := r_A) j ≠ regHubSaveOut hr := fun h => hj2 (Fin.ext_iff.1 (fR_injective h))
  simp [IsHubSavedReg, hw1, hw2, hCap, hSys]

theorem isHubSavedReg_fA {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) (j : Fin r_A) :
    IsHubSavedReg hr clsL (fA j) := by
  have hCap : fA (r_R := r_R) j ≠ capReg clsL := (capReg_ne_fA clsL j).symm
  have hSys : ∀ {k : ℕ} {hk : k < 22}, fA (r_R := r_R) j ≠ sysReg k hk :=
    fun {k hk} => (sysReg_ne_fA k hk j).symm
  have hFR : ∀ i : Fin r_R, fA j ≠ fR i := fun i => (fR_ne_fA i j).symm
  simp [IsHubSavedReg, regHubWrap, regHubSaveOut, hFR, hCap, hSys]

theorem isHubSavedReg_otherCap {r_R r_A : ℕ} (hr : 3 ≤ r_R) {clsL c' : Fin 4} (hNe : c' ≠ clsL) :
    IsHubSavedReg (r_A := r_A) hr clsL (capReg c') := by
  have hCapNe : capReg (r_R := r_R) (r_A := r_A) c' ≠ capReg clsL := by
    intro h
    rcases c' with ⟨_ | _ | _ | _ | _, h1⟩ <;> rcases clsL with ⟨_ | _ | _ | _ | _, h2⟩ <;>
      try omega
    all_goals simp [capReg, sysReg, Fin.ext_iff] at h hNe
  have hFR : ∀ i : Fin r_R, capReg (r_A := r_A) c' ≠ fR i := capReg_ne_fR c'
  simp only [IsHubSavedReg, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨hFR _, hFR _, hCapNe,
    capReg_ne_sys c' (k := 5)  (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 11) (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 12) (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 14) (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 15) (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 16) (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 17) (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 18) (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 19) (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 20) (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys c' (k := 21) (by decide) (by decide) (by decide) (by decide)⟩

private theorem not_mem_post_mid_fR {r_R r_A : ℕ} (i : Fin r_R) (clsL : Fin 4) :
    fR (r_A := r_A) i ∉
      ([regOutLen, capReg clsL, regCur, regTmp1, regTmp3] : List _) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨(sysReg_ne_fR _ _ _).symm, (capReg_ne_fR clsL i).symm,
    (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm⟩

private theorem not_mem_shr_fR {r_R r_A : ℕ} (i : Fin r_R) :
    fR (r_A := r_A) i ∉
      ([regSrcB, regTmp3, regPaused, regCur, regOutPtr, regTmp1, regTmp2] : List _) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
    (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
    (sysReg_ne_fR _ _ _).symm⟩

private theorem not_mem_shl_fR {r_R r_A : ℕ} (i : Fin r_R) :
    fR (r_A := r_A) i ∉
      ([regTmp3, regSrcB, regCur, regOutPtr, regPaused, regTmp1, regTmp2] : List _) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
    (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
    (sysReg_ne_fR _ _ _).symm⟩

/-- Writing `packBits w bs` preserves `< 2 ^ w` on every memory cell. -/
theorem writeWords_packBits_lt {w : ℕ} {mem : ℕ → ℕ}
    (hMem : ∀ a, mem a < 2 ^ w) (dst : ℕ) (bs : List Bool) :
    ∀ a, writeWords mem dst (packBits w bs) a < 2 ^ w := by
  intro a
  by_cases ha : dst ≤ a ∧ a < dst + (packBits w bs).length
  · have hlt : a - dst < (packBits w bs).length := by omega
    have ha_eq : a = dst + (a - dst) := by omega
    rw [ha_eq, writeWords_in mem dst _ (a - dst) hlt]
    exact packBits_mem_lt bs (List.getElem_mem hlt)
  · rw [writeWords_out mem dst _ a (by omega)]
    exact hMem a

theorem unpackWords_update_out {w : ℕ} (m : ℕ → ℕ) (addr v src len : ℕ)
    (hOut : addr < src ∨ src + wordsFor w len ≤ addr) :
    unpackWords w (Function.update m addr v) src len = unpackWords w m src len := by
  refine unpackWords_congr w src len fun j hj => ?_
  rw [Function.update_of_ne (by omega)]

/-- Sum-codec decode helper: `false :: rest` decodes `.inl q₁` iff `rest` decodes `q₁`. -/
theorem decode_sum_inl_cons {α β : Type} [BitCodec α] [BitCodec β]
    {rest rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α) rest = some (a, rem)) :
    BitCodec.decode (α := α ⊕ β) (false :: rest) = some (.inl a, rem) := by
  simp [BitCodec.decode, h]

/-- Sum-codec decode helper: `true :: rest` decodes `.inr b` iff `rest` decodes `b`. -/
theorem decode_sum_inr_cons {α β : Type} [BitCodec α] [BitCodec β]
    {rest rem : List Bool} {b : β}
    (h : BitCodec.decode (α := β) rest = some (b, rem)) :
    BitCodec.decode (α := α ⊕ β) (true :: rest) = some (.inr b, rem) := by
  simp [BitCodec.decode, h]

/-- Extract `(false :: qBits)` from `BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)`. -/
theorem decode_sum_eq_inl {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    1 ≤ bs.length ∧ bs.head? = some false ∧
      BitCodec.decode (α := α) (bs.drop 1) = some (a, rem) := by
  rcases bs with _ | ⟨b0, rest⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨a', tail⟩, ha, heq⟩ := h
      cases heq
      exact ⟨by simp, rfl, ha⟩
    · simp [BitCodec.decode] at h

/-- Validated static context for a unified `queryDispatchCode` + `primHubTailCode` instance. -/
structure HubCtx {r_R r_A : ℕ} (hr : 3 ≤ r_R) (w maxTime abortPC dPC : ℕ)
    (mode : CapMode) (hubBuf1 hubBuf2 bufWords : ℕ)
    (retTargets : List ℕ) (faultPC : ℕ)
    (p : RAMProgram (linkRegs r_R r_A)) : Prop where
  hw : 3 ≤ w
  hNotU : mode ≠ .uncapped
  hDisp : ProgAt p dPC (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC dPC)
  hTail : ProgAt p (dPC + queryDispatchLen mode)
    (primHubTailCode hr hubBuf1 hubBuf2 dPC (dPC + queryDispatchLen mode) retTargets faultPC)
  hBufPos : 4 ≤ bufWords
  hBufDisj : hubBuf1 + bufWords ≤ hubBuf2
  hFitBuf1End : Fits w (hubBuf1 + bufWords)
  hFitBuf2End : Fits w (hubBuf2 + bufWords)
  hFitDPC : Fits w dPC
  hRetsFit : retTargets.length < 2 ^ w

/-- Extract all 8 sub-program `ProgAt` certificates from `HubCtx.hTail`. -/
theorem HubCtx.subProgs {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p) :
    let afterDPC := dPC + queryDispatchLen mode
    ProgAt p afterDPC
      (idxTableCode (regHubWrap hr) regTmp1 0
        [hubRetTreePC afterDPC, afterDPC + 49, afterDPC + 174, afterDPC + 296, afterDPC + 388]
        faultPC) ∧
    ProgAt p (afterDPC + 11) (hubPassEntryCode hr dPC) ∧
    ProgAt p (afterDPC + 15) (hubStripFalsePairCode hr hubBuf1 hubBuf2 dPC afterDPC) ∧
    ProgAt p (afterDPC + 81) (hubLiftInr2PreSubCode hr hubBuf1 hubBuf2 dPC afterDPC) ∧
    ProgAt p (afterDPC + 174) (hubLiftInr2PostSubCode hr hubBuf1 hubBuf2 afterDPC) ∧
    ProgAt p (afterDPC + 260) (hubLiftInrRawPairCode hr hubBuf1 hubBuf2 dPC afterDPC) ∧
    ProgAt p (afterDPC + 325) (hubFlipTagPairCode hr hubBuf1 hubBuf2 dPC afterDPC) ∧
    ProgAt p (afterDPC + 447) (idxTableCode (regHubCaller hr) regTmp1 0 retTargets faultPC) := by
  dsimp only
  set afterDPC := dPC + queryDispatchLen mode
  have hAll : ProgAt p afterDPC
      (primHubTailCode hr hubBuf1 hubBuf2 dPC afterDPC retTargets faultPC) := H.hTail
  unfold primHubTailCode at hAll
  obtain ⟨h06, h70⟩ := ProgAt.split_append hAll
  obtain ⟨h05, h60⟩ := ProgAt.split_append h06
  obtain ⟨h04, h50⟩ := ProgAt.split_append h05
  obtain ⟨h03, h40⟩ := ProgAt.split_append h04
  obtain ⟨h02, h30⟩ := ProgAt.split_append h03
  obtain ⟨h01, h20⟩ := ProgAt.split_append h02
  obtain ⟨h0, h10⟩ := ProgAt.split_append h01
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [idxTableCode_length] using h10
  · simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length, Nat.add_assoc] using h20
  · simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
      hubStripFalsePairCode_length, Nat.add_assoc] using h30
  · simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
      hubStripFalsePairCode_length, hubLiftInr2PreSubCode_length, Nat.add_assoc] using h40
  · simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
      hubStripFalsePairCode_length, hubLiftInr2PreSubCode_length,
      hubLiftInr2PostSubCode_length, Nat.add_assoc] using h50
  · simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
      hubStripFalsePairCode_length, hubLiftInr2PreSubCode_length,
      hubLiftInr2PostSubCode_length, hubLiftInrRawPairCode_length, Nat.add_assoc] using h60
  · simpa [List.length_append, idxTableCode_length, hubPassEntryCode_length,
      hubStripFalsePairCode_length, hubLiftInr2PreSubCode_length,
      hubLiftInr2PostSubCode_length, hubLiftInrRawPairCode_length,
      hubFlipTagPairCode_length, Nat.add_assoc] using h70

/-- Post-dispatch jump-table targets indexed by `wrapIdx : Fin 5`. -/
@[expose] def hubPostTargets (afterDPC : ℕ) : List ℕ :=
  [hubRetTreePC afterDPC, afterDPC + 49, afterDPC + 174, afterDPC + 296, afterDPC + 388]

/-- Generic factored `PrimHub` execution combinator: combines any deterministic pre-shim
(`c → c_d`), the shared `queryDispatch_exec_short` at `dPC`, the `wrapIdx` post-dispatch table,
any deterministic post-shim (`c_w ans → c_ret`), and the `callerID` return table (`retTargets`). -/
theorem hubExec_of_pre_post {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    (hMode : ModeSpec mode spec w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    (wrapIdx : Fin 5) {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {q : spec.Domain} {rem : List Bool} (hPred : clsPred clsL q = true)
    {ansBudget : spec.Domain → ℕ}
    (callerBits : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → List Bool)
    (stepBound : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → ℕ)
    (c c_d : RAMCfg (linkRegs r_R r_A))
    (_ : c.data.regs regZero = 0) (_ : c.data.regs regOne = 1)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hsPre : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_d)
    (hpcPre : c_d.pc = dPC)
    (hHWPre : c_d.data.regs (regHubWrap hr) = wrapIdx.val)
    (hZPre : c_d.data.regs regZero = 0) (hOPre : c_d.data.regs regOne = 1)
    (hCapPre : c_d.data.regs (capReg clsL) = c.data.regs (capReg clsL))
    (_ : ∀ rg : Fin (linkRegs r_R r_A),
      IsHubSavedReg hr clsL rg → c_d.data.regs rg = c.data.regs rg)
    (hLenFitPre : Fits w (c_d.data.regs regALen))
    (hInFitPre : Fits w (c_d.data.regs regTmp1 + wordsFor w (c_d.data.regs regALen)))
    (hMemFitsPre : ∀ a, c_d.data.mem a < 2 ^ w)
    (_ : ∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) → c_d.data.mem a = c.data.mem a)
    (hDecPre : BitCodec.decode (α := spec.Domain)
      (unpackWords w c_d.data.mem (c_d.data.regs regTmp1) (c_d.data.regs regALen)) = some (q, rem))
    (hqPre : c_d.queries = c.queries)
    (_ : c_d.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
      Finset.Ico (c.data.regs regAPtr)
        (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
      Finset.Ico hubBuf1 (hubBuf2 + bufWords))
    (hDispPreTime : c_d.time + 12 + wordsFor w (c_d.data.regs regALen) ≤ maxTime)
    (hDispAnsFit : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let rawBits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      Fits w rawBits.length ∧ Fits w (c_d.data.regs regTmp2 + (packBits w rawBits).length) ∧
      c_d.time + 12 + 2 * (wrapIdx.val + 1) + wordsFor w (c_d.data.regs regALen) +
        (packBits w rawBits).length ≤ maxTime)
    (hPostStep : ∀ (ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a })
        (c_w : RAMCfg (linkRegs r_R r_A)),
      let rawBits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let afterDPC := dPC + queryDispatchLen mode
      c_w.pc = (hubPostTargets afterDPC)[wrapIdx.val]'(by simp [hubPostTargets]) →
      c_w.data.regs regOutLen = rawBits.length →
      c_w.data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 →
      (∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regOutLen, capReg clsL, regCur, regTmp1, regTmp3] : List _) →
        c_w.data.regs rg = c_d.data.regs rg) →
      c_w.data.mem = writeWords c_d.data.mem (c_d.data.regs regTmp2) (packBits w rawBits) →
      (∀ a, c_w.data.mem a < 2 ^ w) →
      c_w.queries = c.queries + 1 →
      c_w.touched ⊆ insert (c_d.data.regs regTmp1) c_d.touched ∪
        Finset.Ico (c_d.data.regs regTmp1)
          (c_d.data.regs regTmp1 + wordsFor w (c_d.data.regs regALen)) ∪
        Finset.Ico (c_d.data.regs regTmp2)
          (c_d.data.regs regTmp2 + (packBits w rawBits).length) →
      c_w.time ≤ c_d.time + 12 + 2 * (wrapIdx.val + 1) +
        wordsFor w (c_d.data.regs regALen) + (packBits w rawBits).length →
      ∃ c_ret : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime c_w = ramExec (spec := spec) w p maxTime c_ret ∧
        c_ret.pc = hubRetTreePC afterDPC ∧
        c_ret.data.regs regOutLen = (callerBits ans).length ∧
        c_ret.data.regs regAOut = c.data.regs regAOut ∧
        c_ret.data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          IsHubSavedReg hr clsL rg → c_ret.data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w (callerBits ans)).length),
          c_ret.data.mem (c.data.regs regAOut + j) = (packBits w (callerBits ans))[j]) ∧
        (∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) →
          (a < c.data.regs regAOut ∨
            c.data.regs regAOut + (packBits w (callerBits ans)).length ≤ a) →
          c_ret.data.mem a = c.data.mem a) ∧
        (∀ a, c_ret.data.mem a < 2 ^ w) ∧
        c_ret.queries = c.queries + 1 ∧
        c_ret.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
          Finset.Ico (c.data.regs regAPtr)
            (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
          Finset.Ico (c.data.regs regAOut)
            (c.data.regs regAOut + (packBits w (callerBits ans)).length) ∪
          Finset.Ico hubBuf1 (hubBuf2 + bufWords) ∧
        c_ret.time + 2 * (callerID + 1) ≤ maxTime ∧
        c_ret.time + 2 * (callerID + 1) ≤ stepBound ans) :
    ∃ nextC : { a : spec.Range q // ShortAnsAt spec ansBudget q a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
        let bits := callerBits ans
        (nextC ans).pc = retTargets[callerID]'hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          IsHubSavedReg hr clsL rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (∀ a, (nextC ans).data.mem a < 2 ^ w) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
          Finset.Ico (c.data.regs regAPtr)
            (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
          Finset.Ico (c.data.regs regAOut)
            (c.data.regs regAOut + (packBits w bits).length) ∪
          Finset.Ico hubBuf1 (hubBuf2 + bufWords) ∧
        (nextC ans).time ≤ stepBound ans := by
  obtain ⟨hWrapTbl, -, -, -, -, -, -, hRetTbl⟩ := H.subProgs
  set afterDPC := dPC + queryDispatchLen mode
  have hTagPre : leafBitTag mode clsL (c_d.data.mem (c_d.data.regs regTmp1)) :=
    hMode.decode_tag hCls hDecPre hPred
  obtain ⟨midC, hSimQ, hMid⟩ :=
    queryDispatch_exec_short (spec := spec) (ansBudget := ansBudget) (maxTime := maxTime)
      (by have := H.hw; omega) H.hNotU hCls H.hDisp c_d hpcPre hZPre hOPre
      (by rw [hCapPre]; exact hCapPos) (by rw [hCapPre]; exact hCapFit)
      hLenFitPre hInFitPre (hMemFitsPre _) hTagPre hDecPre
      (fun ans => by
        obtain ⟨h1, h2, h3⟩ := hDispAnsFit ans
        exact ⟨h1, h2, by omega⟩)
      hDispPreTime
  have hPreSim : simulateQ (restrictAnsAt (spec := spec) ansBudget)
      (ramExec (spec := spec) w p maxTime c) =
      simulateQ (restrictAnsAt (spec := spec) ansBudget)
        (ramExec (spec := spec) w p maxTime c_d) := by
    rw [hsPre]
  have hAll : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := callerBits ans
      ∃ c_end : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime (midC ans) =
          ramExec (spec := spec) w p maxTime c_end ∧
        c_end.pc = retTargets[callerID]'hCaller ∧
        c_end.data.regs regOutLen = bits.length ∧
        c_end.data.regs regAOut = c.data.regs regAOut ∧
        c_end.data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          IsHubSavedReg hr clsL rg → c_end.data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          c_end.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          c_end.data.mem a = c.data.mem a) ∧
        (∀ a, c_end.data.mem a < 2 ^ w) ∧
        c_end.queries = c.queries + 1 ∧
        c_end.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
          Finset.Ico (c.data.regs regAPtr)
            (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
          Finset.Ico (c.data.regs regAOut)
            (c.data.regs regAOut + (packBits w bits).length) ∪
          Finset.Ico hubBuf1 (hubBuf2 + bufWords) ∧
        c_end.time ≤ stepBound ans := by
    intro ans
    dsimp only
    obtain ⟨hpcM, hOLM, hCapM, hFrM, hMemM, hqM, hTcM, htM⟩ := hMid ans
    obtain ⟨_, _, hTAns⟩ := hDispAnsFit ans
    have hHWM : (midC ans).data.regs (regHubWrap hr) = wrapIdx.val := by
      rw [hFrM (regHubWrap hr) ?_]
      · exact hHWPre
      · simp [regHubWrap, (sysReg_ne_fR _ _ _).symm, (capReg_ne_fR clsL _).symm]
    have hFitW : Fits w wrapIdx.val := by
      unfold Fits
      have hPow3 : 8 ≤ 2 ^ w :=
        le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) H.hw)
      omega
    obtain ⟨c_w, hsW, hpcW, hFrW, hMemW, hqW, hTcW, htW⟩ :=
      idxTableCode_exec (spec := spec) (maxTime := maxTime)
        (sysReg_ne_fR _ _ _).symm 0 wrapIdx.val afterDPC faultPC
        (hubPostTargets afterDPC) (by simp [hubPostTargets]) hWrapTbl (midC ans) hpcM
        (by simpa [regHubWrap] using hHWM) (by simpa using hFitW) (by omega)
    have hT1NeOL : regOutLen (r_R := r_R) (r_A := r_A) ≠ regTmp1 := sysReg_ne (by decide)
    have hT1NeAO : regAOut (r_R := r_R) (r_A := r_A) ≠ regTmp1 := sysReg_ne (by decide)
    have hT1NeCap : capReg (r_R := r_R) (r_A := r_A) clsL ≠ regTmp1 :=
      capReg_ne_sys clsL (k := 16) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c_ret, hsPost, hpcRet, hOLRet, hAORet, hCapRet, hSavedRet,
        hMemInRet, hMemOutRet, hMemFitsRet, hqRet, hTcRet, hTRetMax, hTRetBnd⟩ :=
      hPostStep ans c_w hpcW
        ((hFrW regOutLen hT1NeOL).trans hOLM)
        ((hFrW (capReg clsL) hT1NeCap).trans (hCapM.trans (by rw [hCapPre])))
        (fun rg hNot => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
          exact (hFrW rg hNot.2.2.2.1).trans
            (hFrM rg (by simp [hNot.1, hNot.2.1, hNot.2.2.1, hNot.2.2.2.2])))
        (by rw [hMemW, hMemM])
        (fun a => by rw [hMemW, hMemM]; exact writeWords_packBits_lt hMemFitsPre _ _ a)
        (by rw [hqW, hqM, hqPre])
        (by rw [hTcW]; exact hTcM)
        (by rw [htW]; omega)
    have hHCRet : c_ret.data.regs (regHubCaller hr) = callerID :=
      (hSavedRet (regHubCaller hr) (isHubSavedReg_fR hr clsL ⟨0, by omega⟩ (by simp) (by simp))).trans hHC
    have hFitCID : Fits w callerID := by unfold Fits; have := H.hRetsFit; omega
    obtain ⟨c_end, hsR, hpcR, hFrR, hMemR, hqR, hTcR, htR⟩ :=
      idxTableCode_exec (spec := spec) (maxTime := maxTime)
        (sysReg_ne_fR _ _ _).symm 0 callerID (afterDPC + 447) faultPC retTargets hCaller
        hRetTbl c_ret (by simpa [hubRetTreePC] using hpcRet) (by simpa [regHubCaller] using hHCRet)
        (by simpa using hFitCID) hTRetMax
    refine ⟨c_end, hsW.trans (hsPost.trans hsR), hpcR,
      (hFrR regOutLen hT1NeOL).trans hOLRet,
      (hFrR regAOut hT1NeAO).trans hAORet,
      (hFrR (capReg clsL) hT1NeCap).trans hCapRet,
      fun rg hSaved => (hFrR rg (fun h => hSaved (by simp [h]))).trans (hSavedRet rg hSaved),
      fun j hj => by rw [hMemR]; exact hMemInRet j hj,
      fun a hOutH hOutO => by rw [hMemR]; exact hMemOutRet a hOutH hOutO,
      fun a => by rw [hMemR]; exact hMemFitsRet a,
      by rw [hqR]; exact hqRet,
      by rw [hTcR]; exact hTcRet,
      by rw [htR]; exact hTRetBnd⟩
  classical
  let nextC := fun ans => (hAll ans).choose
  refine ⟨nextC, ?_, fun ans => (hAll ans).choose_spec.2⟩
  rw [hPreSim, hSimQ]
  refine bind_congr fun ans => ?_
  rw [(hAll ans).choose_spec.1]

/-! ### Shared Hub Scratch Frame & Atomic Shift/Tail Primitives -/

private abbrev hubScratchMid {r_R r_A : ℕ} : List (Fin (linkRegs r_R r_A)) :=
  [regStage, regALen, regAOut, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
    regCur, regSrcB, regPaused]

private abbrev hubScratchAll {r_R r_A : ℕ} (hr : 3 ≤ r_R) : List (Fin (linkRegs r_R r_A)) :=
  regHubWrap hr :: regHubSaveOut hr :: hubScratchMid

private theorem hub_not_mid_of_not_all {r_R r_A : ℕ} {hr : 3 ≤ r_R}
    {rg : Fin (linkRegs r_R r_A)} (h : rg ∉ hubScratchAll hr) : rg ∉ hubScratchMid :=
  fun hm => h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))

private theorem hub_saved_not_all {r_R r_A : ℕ} {hr : 3 ≤ r_R} {clsL : Fin 4}
    {rg : Fin (linkRegs r_R r_A)} (h : IsHubSavedReg hr clsL rg) : rg ∉ hubScratchAll hr := by
  intro hm; apply h
  simp only [hubScratchAll, hubScratchMid, List.mem_cons, List.not_mem_nil,
    or_false] at hm ⊢
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem hub_saved_not_mid {r_R r_A : ℕ} {hr : 3 ≤ r_R} {clsL : Fin 4}
    {rg : Fin (linkRegs r_R r_A)} (h : IsHubSavedReg hr clsL rg) : rg ∉ hubScratchMid :=
  hub_not_mid_of_not_all (hub_saved_not_all h)

private theorem hub_cap_not_all {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    capReg (r_R := r_R) (r_A := r_A) clsL ∉ hubScratchAll hr := by
  simp only [hubScratchAll, hubScratchMid, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨capReg_ne_fR clsL _, capReg_ne_fR clsL _,
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide),
    capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide)⟩

private theorem hub_cap_not_mid {r_R r_A : ℕ} (hr : 3 ≤ r_R) (clsL : Fin 4) :
    capReg (r_R := r_R) (r_A := r_A) clsL ∉ hubScratchMid :=
  hub_not_mid_of_not_all (hub_cap_not_all hr clsL)

private theorem hub_sys_not_all {r_R r_A : ℕ} (hr : 3 ≤ r_R) {k : ℕ} (hk : k < 5) :
    sysReg (r_R := r_R) (r_A := r_A) k (by omega) ∉ hubScratchAll hr := by
  simp only [hubScratchAll, hubScratchMid, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _,
    sysReg_ne (by omega), sysReg_ne (by omega), sysReg_ne (by omega), sysReg_ne (by omega),
    sysReg_ne (by omega), sysReg_ne (by omega), sysReg_ne (by omega), sysReg_ne (by omega),
    sysReg_ne (by omega), sysReg_ne (by omega), sysReg_ne (by omega)⟩

private theorem hub_fR_not_mid {r_R r_A : ℕ} (i : Fin r_R) :
    fR (r_A := r_A) i ∉ hubScratchMid := by
  simp only [hubScratchMid, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
    (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
    (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
    (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm⟩

private theorem hub_fr_subset {r : ℕ} {d₁ d₂ : RAMData r} {L₁ L₂ : List (Fin r)}
    (hFr : ∀ rg, rg ∉ L₁ → d₂.regs rg = d₁.regs rg) (hSub : ∀ x ∈ L₁, x ∈ L₂) :
    ∀ rg, rg ∉ L₂ → d₂.regs rg = d₁.regs rg :=
  fun rg hNot => hFr rg (fun hm => hNot (hSub rg hm))

private theorem hub_fr_postMid {r_R r_A : ℕ} {hr : 3 ≤ r_R} {clsL : Fin 4}
    {d₁ d₂ : RAMData (linkRegs r_R r_A)}
    (hFr : ∀ rg, rg ∉ ([regOutLen, capReg clsL, regCur, regTmp1, regTmp3] : List _) →
      d₂.regs rg = d₁.regs rg) :
    ∀ rg, IsHubSavedReg hr clsL rg → d₂.regs rg = d₁.regs rg :=
  fun rg hS => hFr rg fun hm => hS (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem hub_mem_out_write {w : ℕ} {m : ℕ → ℕ} {hubBuf1 hubBuf2 bufWords dst a : ℕ}
    {bs : List Bool} (hOut : a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a)
    (hLo : hubBuf1 ≤ dst) (hHi : dst + (packBits w bs).length ≤ hubBuf2 + bufWords) :
    writeWords m dst (packBits w bs) a = m a :=
  writeWords_out m dst (packBits w bs) a (by omega)

/-- Pre-tail 4 instructions (`[.const regTmp1 qBuf, .copy regALen regSrcB, .const regTmp2 aBuf, .jump dPC]`). -/
private theorem hubStep_preTail {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime basePC qBuf aBuf dPC : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (hFitQ : Fits w qBuf) (hFitA : Fits w aBuf)
    (hProg : ProgAt p basePC
      [.const regTmp1 qBuf, .copy regALen regSrcB, .const regTmp2 aBuf, .jump dPC])
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC) (hTime : c.time + 4 ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_d ∧
      c_d.pc = dPC ∧
      c_d.data.regs regTmp1 = qBuf ∧
      c_d.data.regs regALen = c.data.regs regSrcB ∧
      c_d.data.regs regTmp2 = aBuf ∧
      c_d.data.mem = c.data.mem ∧
      c_d.queries = c.queries ∧
      c_d.touched = c.touched ∧
      c_d.time = c.time + 4 ∧
      ∀ rg, rg ∉ hubScratchMid → c_d.data.regs rg = c.data.regs rg := by
  let is : List (RAMInstr (linkRegs r_R r_A)) :=
    [.const regTmp1 qBuf, .copy regALen regSrcB, .const regTmp2 aBuf]
  have hs := ramExec_straight_jump (spec := spec) (maxTime := maxTime) (is := is) (target := dPC)
    hProg hpc ⟨hFitQ, hFitA, trivial⟩ hTime
  refine ⟨_, hs, rfl, ?_, ?_, ?_,
    straightData_mem_of_no_store is c.data rfl, rfl,
    straightTouched_of_no_mem is c.data c.touched rfl, rfl,
    hub_fr_subset (straightData_regs_of_not_mem is c.data) (by simp [is, straightWrittenRegs, hubScratchMid])⟩
  · simp [is, straightData, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp2),
      Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regALen)]
  · simp [is, straightData, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp2),
      Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regTmp1)]
  · simp [is, straightData, RAMData.set]

/-- Entry setup + `wordShiftRight1PackCode` (`zeroFirst = false`: 5-instr head, `stripFalse`: `zeroFirst = true` with `.store regStage regZero`). -/
private theorem hubStep_entryShr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime basePC hubBuf1 bufWords wIdx : ℕ}
    (zeroFirst : Bool) {p : RAMProgram (linkRegs r_R r_A)}
    (hw : 3 ≤ w) (hWIdx : wIdx ≤ 4) (hBufPos : 1 ≤ bufWords)
    (hFitBuf1End : Fits w (hubBuf1 + bufWords))
    (hProg : ProgAt p basePC
      (([.copy (regHubSaveOut hr) regAOut, .const (regHubWrap hr) wIdx,
         .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage hubBuf1] ++
        if zeroFirst then [.store regStage regZero] else []) ++
       wordShiftRight1PackCode (basePC + (if zeroFirst then 6 else 5))))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hbs1 : 1 ≤ c.data.regs regALen) (hLenFit : Fits w (c.data.regs regALen))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf : wordsFor w (c.data.regs regALen) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨
      hubBuf1 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTime : c.time + (if zeroFirst then 20 else 19) + 11 * ((c.data.regs regALen - 1) / w) ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + (if zeroFirst then 30 else 29) ∧
      c'.data.regs (regHubSaveOut hr) = c.data.regs regAOut ∧
      c'.data.regs (regHubWrap hr) = wIdx ∧
      c'.data.regs regSrcB = c.data.regs regALen - 1 ∧
      c'.data.mem = writeWords
        (if zeroFirst then Function.update c.data.mem hubBuf1 0 else c.data.mem)
        hubBuf1 (packBits w (bs.drop 1)) ∧
      (∀ a, c'.data.mem a < 2 ^ w) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regAPtr)
          (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico hubBuf1 (hubBuf1 + bufWords) ∧
      c'.time ≤ c.time + (if zeroFirst then 20 else 19) + 11 * ((c.data.regs regALen - 1) / w) ∧
      ∀ rg, rg ∉ hubScratchAll hr → c'.data.regs rg = c.data.regs rg := by
  dsimp only
  let hd : List (RAMInstr (linkRegs r_R r_A)) :=
    [.copy (regHubSaveOut hr) regAOut, .const (regHubWrap hr) wIdx,
     .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage hubBuf1] ++
    if zeroFirst then [.store regStage regZero] else []
  have hHdLen : hd.length = if zeroFirst then 6 else 5 := by cases zeroFirst <;> rfl
  obtain ⟨hHd, hShr0⟩ := ProgAt.split_append hProg
  have hShr : ProgAt p (basePC + hd.length) (wordShiftRight1PackCode (basePC + hd.length)) := by
    cases zeroFirst <;> simpa [hd, Nat.add_assoc] using hShr0
  have hPow3 : 8 ≤ 2 ^ w := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw)
  have hFitWIdx : Fits w wIdx := by unfold Fits; omega
  have hFitB1 : Fits w hubBuf1 := by unfold Fits at hFitBuf1End ⊢; omega
  have hOk : straightOk w hd c.data := by
    cases zeroFirst <;> exact ⟨hFitWIdx, hFitB1, trivial⟩
  let s : RAMCfg (linkRegs r_R r_A) :=
    ⟨basePC + hd.length, straightData hd c.data, c.time + hd.length,
      c.queries, straightTouched hd c.data c.touched⟩
  have hsHd := ramExec_straight (spec := spec) (maxTime := maxTime) hHd hpc hOk
    (by rw [hHdLen]; cases zeroFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢ <;> omega)
  have hFrHd : ∀ rg, rg ∉ hubScratchAll hr → s.data.regs rg = c.data.regs rg :=
    hub_fr_subset (straightData_regs_of_not_mem hd c.data)
      (by cases zeroFirst <;> simp [hd, straightWrittenRegs, hubScratchAll, hubScratchMid])
  have hNeHW_SO : regHubSaveOut (r_A := r_A) hr ≠ regHubWrap hr := by
    simp [regHubSaveOut, regHubWrap, fR, Fin.ext_iff]
  have hSSO : s.data.regs (regHubSaveOut hr) = c.data.regs regAOut := by
    cases zeroFirst <;> simp [s, hd, straightData, RAMData.set, regHubSaveOut, regHubWrap,
      Function.update_of_ne (sysReg_ne_fR _ _ _).symm,
      Function.update_of_ne (by simp [fR, Fin.ext_iff] : fR (r_A := r_A) ⟨2, hr⟩ ≠ fR ⟨1, by omega⟩)]
  have hSHW : s.data.regs (regHubWrap hr) = wIdx := by
    cases zeroFirst <;> simp [s, hd, straightData, RAMData.set, regHubWrap,
      Function.update_of_ne (sysReg_ne_fR _ _ _).symm]
  have hSOP : s.data.regs regOutPtr = c.data.regs regAPtr := by
    cases zeroFirst <;> simp [s, hd, straightData, RAMData.set, regHubSaveOut, regHubWrap,
      Function.update_of_ne (sysReg_ne_fR _ _ _),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hSOL : s.data.regs regOutLen = c.data.regs regALen := by
    cases zeroFirst <;> simp [s, hd, straightData, RAMData.set, regHubSaveOut, regHubWrap,
      Function.update_of_ne (sysReg_ne_fR _ _ _),
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr),
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage)]
  have hSSt : s.data.regs regStage = hubBuf1 := by
    cases zeroFirst <;> simp [s, hd, straightData, RAMData.set]
  have hSZ : s.data.regs regZero = 0 := (hFrHd regZero (hub_sys_not_all hr (by decide))).trans hZero
  have hS1 : s.data.regs regOne = 1 := (hFrHd regOne (hub_sys_not_all hr (by decide))).trans hOne
  have hSW : s.data.regs regW = w := (hFrHd regW (hub_sys_not_all hr (by decide))).trans hW
  have hSMem : s.data.mem = if zeroFirst then Function.update c.data.mem hubBuf1 0 else c.data.mem := by
    cases zeroFirst
    · exact straightData_mem_of_no_store _ c.data rfl
    · have hFr5 := straightData_regs_of_not_mem
        [.copy (regHubSaveOut hr) regAOut, .const (regHubWrap hr) wIdx,
         .copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage hubBuf1] c.data regZero
        (by simp [straightWrittenRegs, regHubSaveOut, regHubWrap, sysReg_ne_fR,
          (sysReg_ne (by decide) : regZero ≠ regOutPtr),
          (sysReg_ne (by decide) : regZero ≠ regOutLen),
          (sysReg_ne (by decide) : regZero ≠ regStage)])
      dsimp only [s, hd, List.cons_append, List.nil_append, straightData, RAMData.set] at hFr5 ⊢
      simp only [↓reduceIte, straightData]
      rw [Function.update_self, hFr5, hZero]
  have hSMemFits : ∀ a, s.data.mem a < 2 ^ w := by
    intro a; rw [hSMem]; cases zeroFirst
    · exact hMemFits a
    · simp only [↓reduceIte]; by_cases ha : a = hubBuf1
      · subst ha; rw [Function.update_self]; exact Nat.two_pow_pos w
      · rw [Function.update_of_ne ha]; exact hMemFits a
  have hSUnp : unpackWords w s.data.mem (s.data.regs regOutPtr) (s.data.regs regOutLen) =
      unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) := by
    rw [hSOP, hSOL, hSMem]; cases zeroFirst
    · rfl
    · exact unpackWords_update_out c.data.mem hubBuf1 0 _ _ (by
        rcases hInDisj with hd | hd <;> [right; left] <;> omega)
  have hSTc : s.touched ⊆ c.touched ∪ Finset.Ico hubBuf1 (hubBuf1 + bufWords) := by
    cases zeroFirst
    · intro x hx; rw [show s.touched = c.touched from straightTouched_of_no_mem _ c.data c.touched rfl] at hx
      exact Finset.mem_union_left _ hx
    · intro x hx
      simp only [s, hd, ↓reduceIte, List.cons_append, List.nil_append, straightTouched, RAMData.set,
        Function.update_self, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      · exact Finset.mem_union_left _ hx
  have hWfSubLe : wordsFor w (c.data.regs regALen - 1) ≤ bufWords :=
    le_trans (wordsFor_mono w (Nat.sub_le _ 1)) hInBuf
  obtain ⟨c_sh, hsSh, hpcSh, _, hSBSh, hMemSh, hqSh, hTcSh, htSh, hFrSh⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) (by omega) hShr s rfl
      hSZ hS1 hSW (by rw [hSOL]; exact hbs1) (by rw [hSOL]; exact hLenFit)
      (fun _ _ => hSMemFits _)
      (by rw [hSOP, hSOL, hSSt]; rcases hInDisj with hd | hd <;> [left; right] <;> omega)
      (by rw [hSOP, hSOL]; exact hInFit)
      (by rw [hSSt, hSOL]; unfold Fits at hFitBuf1End ⊢; omega)
      (by rw [hSOL]; dsimp [s]; rw [hHdLen]; cases zeroFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢ <;> omega)
  refine ⟨c_sh, hsHd.trans hsSh,
    by rw [hpcSh, hHdLen]; cases zeroFirst <;> rfl,
    (hFrSh _ (not_mem_shr_fR _)).trans hSSO,
    (hFrSh _ (not_mem_shr_fR _)).trans hSHW,
    by rw [hSBSh, hSOL],
    by rw [hMemSh, hSSt, hSUnp, hSMem],
    fun a => by rw [hMemSh]; exact writeWords_packBits_lt hSMemFits _ _ a,
    hqSh,
    fun x hx => by
      have hx' := hTcSh hx; rw [hSOP, hSOL, hSSt] at hx'
      simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
      rcases hx' with (h0 | h1) | h2
      · rcases Finset.mem_union.1 (hSTc h0) with hc0 | hb0
        · exact Or.inl (Or.inl hc0)
        · exact Or.inr (Finset.mem_Ico.1 hb0)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨h2.1, by omega⟩,
    by rw [hSOL] at htSh; dsimp [s] at htSh; rw [hHdLen] at htSh; cases zeroFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at htSh ⊢ <;> omega,
    fun rg hNot => (hub_fr_subset hFrSh (by simp [hubScratchAll, hubScratchMid]) rg hNot).trans
      (hFrHd rg hNot)⟩

/-- Entry setup + `wordShiftLeft1Code` (6-instr head, used by `hubExec_liftInrRaw`). -/
private theorem hubStep_entryShl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime basePC dstBuf bufWords wIdx : ℕ}
    (tagBit : Bool) {p : RAMProgram (linkRegs r_R r_A)}
    (hw : 3 ≤ w) (hWIdx : wIdx ≤ 4) (hFitDstEnd : Fits w (dstBuf + bufWords))
    (hProg : ProgAt p basePC
      ([.copy (regHubSaveOut hr) regAOut, .const (regHubWrap hr) wIdx,
        .copy regOutPtr regAPtr, .copy regOutLen regALen,
        .const regStage dstBuf, .const regPaused (if tagBit then 1 else 0)] ++
       wordShiftLeft1Code (basePC + 6)))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ dstBuf ∨
      dstBuf + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTime : c.time + 22 + 11 * (c.data.regs regALen / w) ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 32 ∧
      c'.data.regs (regHubSaveOut hr) = c.data.regs regAOut ∧
      c'.data.regs (regHubWrap hr) = wIdx ∧
      c'.data.regs regSrcB = c.data.regs regALen + 1 ∧
      c'.data.mem = writeWords c.data.mem dstBuf (packBits w (tagBit :: bs)) ∧
      (∀ a, c'.data.mem a < 2 ^ w) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regAPtr)
          (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico dstBuf (dstBuf + bufWords) ∧
      c'.time ≤ c.time + 22 + 11 * (c.data.regs regALen / w) ∧
      ∀ rg, rg ∉ hubScratchAll hr → c'.data.regs rg = c.data.regs rg := by
  dsimp only
  let hd : List (RAMInstr (linkRegs r_R r_A)) :=
    [.copy (regHubSaveOut hr) regAOut, .const (regHubWrap hr) wIdx,
     .copy regOutPtr regAPtr, .copy regOutLen regALen,
     .const regStage dstBuf, .const regPaused (if tagBit then 1 else 0)]
  obtain ⟨hHd, hShl0⟩ := ProgAt.split_append hProg
  have hShl : ProgAt p (basePC + 6) (wordShiftLeft1Code (basePC + 6)) := by
    simpa [Nat.add_assoc] using hShl0
  have hw0 : 0 < w := by omega
  have hPow3 : 8 ≤ 2 ^ w := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw)
  have hFitTag : Fits w (if tagBit then 1 else 0) := by
    unfold Fits; cases tagBit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  let s : RAMCfg (linkRegs r_R r_A) :=
    ⟨basePC + 6, straightData hd c.data, c.time + 6, c.queries, straightTouched hd c.data c.touched⟩
  have hsHd := ramExec_straight (spec := spec) (maxTime := maxTime) hHd hpc
    ⟨by unfold Fits; omega, by unfold Fits at hFitDstEnd ⊢; omega, hFitTag, trivial⟩ (by dsimp; omega)
  have hFrHd : ∀ rg, rg ∉ hubScratchAll hr → s.data.regs rg = c.data.regs rg :=
    hub_fr_subset (straightData_regs_of_not_mem hd c.data)
      (by simp [hd, straightWrittenRegs, hubScratchAll, hubScratchMid])
  have hSMem : s.data.mem = c.data.mem := straightData_mem_of_no_store hd c.data rfl
  have hSTc : s.touched = c.touched := straightTouched_of_no_mem hd c.data c.touched rfl
  have hSSO : s.data.regs (regHubSaveOut hr) = c.data.regs regAOut := by
    simp [s, hd, straightData, RAMData.set, regHubSaveOut, regHubWrap,
      Function.update_of_ne (sysReg_ne_fR _ _ _).symm,
      Function.update_of_ne (by simp [fR, Fin.ext_iff] : fR (r_A := r_A) ⟨2, hr⟩ ≠ fR ⟨1, by omega⟩)]
  have hSHW : s.data.regs (regHubWrap hr) = wIdx := by
    simp [s, hd, straightData, RAMData.set, regHubWrap, Function.update_of_ne (sysReg_ne_fR _ _ _).symm]
  have hSOP : s.data.regs regOutPtr = c.data.regs regAPtr := by
    simp [s, hd, straightData, RAMData.set, regHubSaveOut, regHubWrap,
      Function.update_of_ne (sysReg_ne_fR _ _ _),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regPaused),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hSOL : s.data.regs regOutLen = c.data.regs regALen := by
    simp [s, hd, straightData, RAMData.set, regHubSaveOut, regHubWrap,
      Function.update_of_ne (sysReg_ne_fR _ _ _),
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr),
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regPaused),
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage)]
  have hSSt : s.data.regs regStage = dstBuf := by
    simp [s, hd, straightData, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regPaused)]
  have hSPa : s.data.regs regPaused = if tagBit then 1 else 0 := by simp [s, hd, straightData, RAMData.set]
  have hDiv1 : c.data.regs regALen / w + 1 = wordsFor w (c.data.regs regALen + 1) :=
    (wordsFor_succ hw0 _).symm
  obtain ⟨c_sl, hsSl, hpcSl, _, hSBSl, hMemSl, hqSl, hTcSl, htSl, hFrSl⟩ :=
    wordShiftLeft1Code_exec (spec := spec) (maxTime := maxTime) (by omega) hShl tagBit s rfl
      ((hFrHd regZero (hub_sys_not_all hr (by decide))).trans hZero)
      ((hFrHd regOne (hub_sys_not_all hr (by decide))).trans hOne)
      ((hFrHd regW (hub_sys_not_all hr (by decide))).trans hW)
      hSPa (by rw [hSOL]; exact hLenFit1) (fun _ _ => by rw [hSMem]; exact hMemFits _)
      (by rw [hSOP, hSOL, hSSt, hDiv1]; rcases hInDisj with hd | hd <;> [left; right] <;> omega)
      (by rw [hSOP, hSOL]; exact hInFit)
      (by rw [hSSt, hSOL, hDiv1]; unfold Fits at hFitDstEnd ⊢; omega)
      (by rw [hSOL]; dsimp [s]; omega)
  refine ⟨c_sl, hsHd.trans hsSl, by omega,
    (hFrSl _ (not_mem_shl_fR _)).trans hSSO,
    (hFrSl _ (not_mem_shl_fR _)).trans hSHW,
    by rw [hSBSl, hSOL],
    by rw [hMemSl, hSMem, hSOP, hSOL, hSSt],
    fun a => by rw [hMemSl, hSMem]; exact writeWords_packBits_lt hMemFits _ _ a,
    hqSl,
    fun x hx => by
      have hx' := hTcSl hx; rw [hSTc, hSOP, hSOL, hSSt, hDiv1] at hx'
      simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
      rcases hx' with (h0 | h1) | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨h2.1, by omega⟩,
    by rw [hSOL] at htSl; dsimp [s] at htSl; omega,
    fun rg hNot => (hub_fr_subset hFrSl (by simp [hubScratchAll, hubScratchMid]) rg hNot).trans
      (hFrHd rg hNot)⟩

/-- Mid 4-instr setup + `wordShiftLeft1Code` (`30` instrs, `≤ 20 + 11 * (bs.length / w)` steps). -/
private theorem hubStep_midShl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime basePC srcBuf dstBuf bufWords : ℕ}
    {p : RAMProgram (linkRegs r_R r_A)} (hw : 3 ≤ w) (tagBit : Bool)
    (hFitSrcEnd : Fits w (srcBuf + bufWords)) (hFitDstEnd : Fits w (dstBuf + bufWords))
    (hDisjBuf : srcBuf + bufWords ≤ dstBuf ∨ dstBuf + bufWords ≤ srcBuf)
    (hProg : ProgAt p basePC
      ([.const regOutPtr srcBuf, .copy regOutLen regSrcB,
        .const regStage dstBuf, .const regPaused (if tagBit then 1 else 0)] ++
       wordShiftLeft1Code (basePC + 4)))
    (bs : List Bool) (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hSB : c.data.regs regSrcB = bs.length)
    (hUnp : unpackWords w c.data.mem srcBuf bs.length = bs)
    (hFitLen1 : Fits w (bs.length + 1)) (hBuf1 : bs.length / w + 1 ≤ bufWords)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTime : c.time + 20 + 11 * (bs.length / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 30 ∧
      c'.data.regs regSrcB = bs.length + 1 ∧
      c'.data.mem = writeWords c.data.mem dstBuf (packBits w (tagBit :: bs)) ∧
      (∀ a, c'.data.mem a < 2 ^ w) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBuf (srcBuf + bufWords) ∪
        Finset.Ico dstBuf (dstBuf + bufWords) ∧
      c'.time ≤ c.time + 20 + 11 * (bs.length / w) ∧
      ∀ rg, rg ∉ hubScratchMid → c'.data.regs rg = c.data.regs rg := by
  let hd : List (RAMInstr (linkRegs r_R r_A)) :=
    [.const regOutPtr srcBuf, .copy regOutLen regSrcB,
     .const regStage dstBuf, .const regPaused (if tagBit then 1 else 0)]
  obtain ⟨hHd, hShl0⟩ := ProgAt.split_append hProg
  have hShl : ProgAt p (basePC + 4) (wordShiftLeft1Code (basePC + 4)) := by
    simpa [Nat.add_assoc] using hShl0
  have hw0 : 0 < w := by omega
  have hPow3 : 8 ≤ 2 ^ w := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw)
  have hWfLe : wordsFor w bs.length ≤ bufWords := le_trans (wordsFor_le hw0 bs.length) hBuf1
  let s : RAMCfg (linkRegs r_R r_A) :=
    ⟨basePC + 4, straightData hd c.data, c.time + 4, c.queries, straightTouched hd c.data c.touched⟩
  have hsHd := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) hHd hpc
    ⟨by unfold Fits at hFitSrcEnd ⊢; omega, by unfold Fits at hFitDstEnd ⊢; omega,
     by unfold Fits; cases tagBit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega, trivial⟩ (by dsimp; omega)
  have hFrHd : ∀ rg, rg ∉ hubScratchMid → s.data.regs rg = c.data.regs rg :=
    hub_fr_subset (straightData_regs_of_not_mem hd c.data)
      (by simp [hd, straightWrittenRegs, hubScratchMid])
  have hSMem : s.data.mem = c.data.mem := straightData_mem_of_no_store hd c.data rfl
  have hSTc : s.touched = c.touched := straightTouched_of_no_mem hd c.data c.touched rfl
  have hSOP : s.data.regs regOutPtr = srcBuf := by
    simp [s, hd, straightData, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regPaused),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hSOL : s.data.regs regOutLen = bs.length := by
    simp [s, hd, straightData, RAMData.set, hSB,
      Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regOutPtr),
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regPaused),
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage)]
  have hSSt : s.data.regs regStage = dstBuf := by
    simp [s, hd, straightData, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regPaused)]
  have hSPa : s.data.regs regPaused = if tagBit then 1 else 0 := by simp [s, hd, straightData, RAMData.set]
  obtain ⟨c_sl, hsSl, hpcSl, _, hSBSl, hMemSl, hqSl, hTcSl, htSl, hFrSl⟩ :=
    wordShiftLeft1Code_exec (spec := spec) (maxTime := maxTime) (by omega) hShl tagBit s rfl
      ((hFrHd regZero (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hZero)
      ((hFrHd regOne (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hOne)
      ((hFrHd regW (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hW)
      hSPa (by rw [hSOL]; exact hFitLen1) (fun _ _ => by rw [hSMem]; exact hMemFits _)
      (by rw [hSOP, hSOL, hSSt]; rcases hDisjBuf with hd | hd <;> [left; right] <;> omega)
      (by rw [hSOP, hSOL]; unfold Fits at hFitSrcEnd ⊢; omega)
      (by rw [hSSt, hSOL]; unfold Fits at hFitDstEnd ⊢; omega)
      (by rw [hSOL]; dsimp [s]; omega)
  refine ⟨c_sl, hsHd.trans hsSl, by omega, by rw [hSBSl, hSOL],
    by rw [hMemSl, hSMem, hSOP, hSOL, hSSt, hUnp],
    fun a => by rw [hMemSl, hSMem]; exact writeWords_packBits_lt hMemFits _ _ a,
    hqSl,
    fun x hx => by
      have hx' := hTcSl hx; rw [hSTc, hSOP, hSOL, hSSt] at hx'
      simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
      rcases hx' with (h0 | h1) | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr ⟨h1.1, by omega⟩)
      · exact Or.inr ⟨h2.1, by omega⟩,
    by rw [hSOL] at htSl; dsimp [s] at htSl; omega,
    fun rg hNot => (hub_fr_subset hFrSl (by simp [hubScratchMid]) rg hNot).trans (hFrHd rg hNot)⟩

/-- Mid setup (`copySB = false`: 2 instrs, `copySB = true`: 3 instrs copying `regSrcB` to `regOutLen`)
+ `wordShiftRight1PackCode`. -/
private theorem hubStep_midShr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime basePC srcBuf dstBuf bufWords : ℕ}
    (copySB : Bool) {p : RAMProgram (linkRegs r_R r_A)} (hw : 3 ≤ w)
    (hFitSrcEnd : Fits w (srcBuf + bufWords)) (hFitDstEnd : Fits w (dstBuf + bufWords))
    (hDisjBuf : srcBuf + bufWords ≤ dstBuf ∨ dstBuf + bufWords ≤ srcBuf)
    (hProg : ProgAt p basePC
      ((if copySB then [.const regOutPtr srcBuf, .copy regOutLen regSrcB, .const regStage dstBuf]
        else [.const regOutPtr srcBuf, .const regStage dstBuf]) ++
       wordShiftRight1PackCode (basePC + (if copySB then 3 else 2))))
    (bs : List Bool) (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hLen : (if copySB then c.data.regs regSrcB else c.data.regs regOutLen) = bs.length)
    (hPos : 1 ≤ bs.length) (hFitLen : Fits w bs.length) (hBuf : wordsFor w bs.length ≤ bufWords)
    (hUnp : unpackWords w c.data.mem srcBuf bs.length = bs)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTime : c.time + (if copySB then 17 else 16) + 11 * ((bs.length - 1) / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + (if copySB then 27 else 26) ∧
      c'.data.regs regSrcB = bs.length - 1 ∧
      c'.data.mem = writeWords c.data.mem dstBuf (packBits w (bs.drop 1)) ∧
      (∀ a, c'.data.mem a < 2 ^ w) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBuf (srcBuf + bufWords) ∪
        Finset.Ico dstBuf (dstBuf + bufWords) ∧
      c'.time ≤ c.time + (if copySB then 17 else 16) + 11 * ((bs.length - 1) / w) ∧
      ∀ rg, rg ∉ hubScratchMid → c'.data.regs rg = c.data.regs rg := by
  let hd : List (RAMInstr (linkRegs r_R r_A)) :=
    if copySB then [.const regOutPtr srcBuf, .copy regOutLen regSrcB, .const regStage dstBuf]
    else [.const regOutPtr srcBuf, .const regStage dstBuf]
  have hHdLen : hd.length = if copySB then 3 else 2 := by cases copySB <;> rfl
  obtain ⟨hHd, hShr0⟩ := ProgAt.split_append hProg
  have hShr : ProgAt p (basePC + hd.length) (wordShiftRight1PackCode (basePC + hd.length)) := by
    cases copySB <;> simpa [hd, Nat.add_assoc] using hShr0
  have hFitSrc : Fits w srcBuf := by unfold Fits at hFitSrcEnd ⊢; omega
  have hFitDst : Fits w dstBuf := by unfold Fits at hFitDstEnd ⊢; omega
  have hOk : straightOk w hd c.data := by cases copySB <;> exact ⟨hFitSrc, hFitDst, trivial⟩
  let s : RAMCfg (linkRegs r_R r_A) :=
    ⟨basePC + hd.length, straightData hd c.data, c.time + hd.length,
      c.queries, straightTouched hd c.data c.touched⟩
  have hsHd := ramExec_straight (spec := spec) (maxTime := maxTime) hHd hpc hOk
    (by rw [hHdLen]; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢ <;> omega)
  have hFrHd : ∀ rg, rg ∉ hubScratchMid → s.data.regs rg = c.data.regs rg :=
    hub_fr_subset (straightData_regs_of_not_mem hd c.data)
      (by cases copySB <;> simp [hd, straightWrittenRegs, hubScratchMid])
  have hSMem : s.data.mem = c.data.mem := by
    cases copySB <;> exact straightData_mem_of_no_store _ c.data rfl
  have hSTc : s.touched = c.touched := by
    cases copySB <;> exact straightTouched_of_no_mem _ c.data c.touched rfl
  have hSOP : s.data.regs regOutPtr = srcBuf := by
    cases copySB <;> simp [s, hd, straightData, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hSOL : s.data.regs regOutLen = bs.length := by
    cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hLen
    · simp [s, hd, straightData, RAMData.set, hLen,
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regOutPtr)]
    · simp [s, hd, straightData, RAMData.set, hLen,
        Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regOutPtr),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage)]
  have hSSt : s.data.regs regStage = dstBuf := by cases copySB <;> simp [s, hd, straightData, RAMData.set]
  have hWfSub : wordsFor w (bs.length - 1) ≤ bufWords :=
    le_trans (wordsFor_mono w (Nat.sub_le _ 1)) hBuf
  obtain ⟨c_sh, hsSh, hpcSh, _, hSBSh, hMemSh, hqSh, hTcSh, htSh, hFrSh⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) (by omega) hShr s rfl
      ((hFrHd regZero (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hZero)
      ((hFrHd regOne (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hOne)
      ((hFrHd regW (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hW)
      (by rw [hSOL]; exact hPos) (by rw [hSOL]; exact hFitLen)
      (fun _ _ => by rw [hSMem]; exact hMemFits _)
      (by rw [hSOP, hSOL, hSSt]; rcases hDisjBuf with hd | hd <;> [left; right] <;> omega)
      (by rw [hSOP, hSOL]; unfold Fits at hFitSrcEnd ⊢; omega)
      (by rw [hSSt, hSOL]; unfold Fits at hFitDstEnd ⊢; omega)
      (by rw [hSOL]; dsimp [s]; rw [hHdLen]; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢ <;> omega)
  refine ⟨c_sh, hsHd.trans hsSh, by rw [hpcSh, hHdLen]; cases copySB <;> rfl,
    by rw [hSBSh, hSOL], by rw [hMemSh, hSMem, hSOP, hSOL, hSSt, hUnp],
    fun a => by rw [hMemSh, hSMem]; exact writeWords_packBits_lt hMemFits _ _ a,
    hqSh,
    fun x hx => by
      have hx' := hTcSh hx; rw [hSTc, hSOP, hSOL, hSSt] at hx'
      simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
      rcases hx' with (h0 | h1) | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr ⟨h1.1, by omega⟩)
      · exact Or.inr ⟨h2.1, by omega⟩,
    by rw [hSOL] at htSh; dsimp [s] at htSh; rw [hHdLen] at htSh; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at htSh ⊢ <;> omega,
    fun rg hNot => (hub_fr_subset hFrSh (by simp [hubScratchMid]) rg hNot).trans (hFrHd rg hNot)⟩

/-- Exit `wordShiftLeft1Code` (`tagBit = false`) + 3-instr return tail (`copySB = false` for
`stripFalse`, `copySB = true` for `flipTag`/`liftInr2`). -/
private theorem hubStep_exitShl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime basePC hubBuf1 hubBuf2 bufWords outDst retPC : ℕ}
    (copySB : Bool) {p : RAMProgram (linkRegs r_R r_A)} (hw : 3 ≤ w)
    (hBufDisj : hubBuf1 + bufWords ≤ hubBuf2) (hFitBuf2End : Fits w (hubBuf2 + bufWords))
    (hProg : ProgAt p basePC
      ((if copySB then
          [.const regOutPtr hubBuf2, .copy regOutLen regSrcB,
           .copy regStage (regHubSaveOut hr), .const regPaused 0]
        else
          [.const regOutPtr hubBuf2, .copy regStage (regHubSaveOut hr), .const regPaused 0]) ++
       wordShiftLeft1Code (basePC + (if copySB then 4 else 3)) ++
       [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump retPC]))
    (inner : List Bool) (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hSO : c.data.regs (regHubSaveOut hr) = outDst)
    (hLen : (if copySB then c.data.regs regSrcB else c.data.regs regOutLen) = inner.length)
    (hUnp : unpackWords w c.data.mem hubBuf2 inner.length = inner)
    (hFitLen1 : Fits w (inner.length + 1))
    (hBuf1 : (packBits w (false :: inner)).length ≤ bufWords)
    (hFitOut : Fits w (outDst + (packBits w (false :: inner)).length))
    (hOutDisj : outDst + (packBits w (false :: inner)).length ≤ hubBuf1 ∨
      hubBuf2 + bufWords ≤ outDst)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTime : c.time + (if copySB then 23 else 22) + 11 * (inner.length / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = retPC ∧
      c'.data.regs regOutLen = (false :: inner).length ∧
      c'.data.regs regAOut = outDst ∧
      c'.data.mem = writeWords c.data.mem outDst (packBits w (false :: inner)) ∧
      (∀ a, c'.data.mem a < 2 ^ w) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico hubBuf2 (hubBuf2 + bufWords) ∪
        Finset.Ico outDst (outDst + (packBits w (false :: inner)).length) ∧
      c'.time ≤ c.time + (if copySB then 23 else 22) + 11 * (inner.length / w) ∧
      ∀ rg, rg ∉ hubScratchMid → c'.data.regs rg = c.data.regs rg := by
  let hd : List (RAMInstr (linkRegs r_R r_A)) :=
    if copySB then
      [.const regOutPtr hubBuf2, .copy regOutLen regSrcB,
       .copy regStage (regHubSaveOut hr), .const regPaused 0]
    else [.const regOutPtr hubBuf2, .copy regStage (regHubSaveOut hr), .const regPaused 0]
  have hHdLen : hd.length = if copySB then 4 else 3 := by cases copySB <;> rfl
  obtain ⟨h01, hTail0⟩ := ProgAt.split_append hProg
  obtain ⟨hHd, hShl0⟩ := ProgAt.split_append h01
  have hShl : ProgAt p (basePC + hd.length) (wordShiftLeft1Code (basePC + hd.length)) := by
    cases copySB <;> simpa [hd, Nat.add_assoc] using hShl0
  have hTail : ProgAt p (basePC + hd.length + 26)
      ([.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr)] ++ [.jump retPC]) := by
    cases copySB <;> simpa [hd, List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hTail0
  have hw0 : 0 < w := by omega
  have hFitB2 : Fits w hubBuf2 := by unfold Fits at hFitBuf2End ⊢; omega
  have hOk : straightOk w hd c.data := by
    cases copySB <;> exact ⟨hFitB2, Nat.two_pow_pos w, trivial⟩
  have hDivWf : inner.length / w + 1 = (packBits w (false :: inner)).length := by
    rw [packBits_length hw0, List.length_cons, wordsFor_succ hw0]
  have hWfIn : wordsFor w inner.length ≤ bufWords := le_trans (wordsFor_le hw0 inner.length) (by omega)
  let s : RAMCfg (linkRegs r_R r_A) :=
    ⟨basePC + hd.length, straightData hd c.data, c.time + hd.length,
      c.queries, straightTouched hd c.data c.touched⟩
  have hsHd := ramExec_straight (spec := spec) (maxTime := maxTime) hHd hpc hOk
    (by rw [hHdLen]; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢ <;> omega)
  have hFrHd : ∀ rg, rg ∉ hubScratchMid → s.data.regs rg = c.data.regs rg :=
    hub_fr_subset (straightData_regs_of_not_mem hd c.data)
      (by cases copySB <;> simp [hd, straightWrittenRegs, hubScratchMid])
  have hSMem : s.data.mem = c.data.mem := by
    cases copySB <;> exact straightData_mem_of_no_store _ c.data rfl
  have hSTc : s.touched = c.touched := by
    cases copySB <;> exact straightTouched_of_no_mem _ c.data c.touched rfl
  have hSOP : s.data.regs regOutPtr = hubBuf2 := by
    cases copySB <;> simp [s, hd, straightData, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regPaused),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hSOL : s.data.regs regOutLen = inner.length := by
    cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hLen
    · simp [s, hd, straightData, RAMData.set, hLen,
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regPaused),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regOutPtr)]
    · simp [s, hd, straightData, RAMData.set, hLen,
        Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regOutPtr),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regPaused),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage)]
  have hSSt : s.data.regs regStage = outDst := by
    cases copySB <;>
      simp [s, hd, straightData, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regPaused),
        Function.update_of_ne (show regHubSaveOut (r_A := r_A) hr ≠ regOutLen from (sysReg_ne_fR _ _ _).symm),
        Function.update_of_ne (show regHubSaveOut (r_A := r_A) hr ≠ regOutPtr from (sysReg_ne_fR _ _ _).symm),
        hSO]
  have hSPa : s.data.regs regPaused = 0 := by cases copySB <;> simp [s, hd, straightData, RAMData.set]
  obtain ⟨c_sl, hsSl, hpcSl, _, hSBSl, hMemSl, hqSl, hTcSl, htSl, hFrSl⟩ :=
    wordShiftLeft1Code_exec (spec := spec) (maxTime := maxTime) (by omega) hShl false s rfl
      ((hFrHd regZero (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hZero)
      ((hFrHd regOne (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hOne)
      ((hFrHd regW (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hW)
      hSPa (by rw [hSOL]; exact hFitLen1) (fun _ _ => by rw [hSMem]; exact hMemFits _)
      (by rw [hSOP, hSOL, hSSt, hDivWf]; rcases hOutDisj with hd | hd <;> [right; left] <;> omega)
      (by rw [hSOP, hSOL]; unfold Fits at hFitBuf2End ⊢; omega)
      (by rw [hSSt, hSOL, hDivWf]; exact hFitOut)
      (by rw [hSOL]; dsimp [s]; rw [hHdLen]; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢ <;> omega)
  let tl : List (RAMInstr (linkRegs r_R r_A)) := [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr)]
  have hsTl := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := tl) (target := retPC)
    hTail hpcSl trivial (by dsimp [tl]; rw [hSOL] at htSl; dsimp [s] at htSl; rw [hHdLen] at htSl; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at htSl hTime ⊢ <;> omega)
  have hSOSl : c_sl.data.regs (regHubSaveOut hr) = outDst :=
    (hFrSl _ (not_mem_shl_fR _)).trans ((hFrHd _ (hub_fR_not_mid _)).trans hSO)
  refine ⟨_, hsHd.trans (hsSl.trans hsTl), rfl,
    by simp [tl, straightData, RAMData.set, hSBSl, hSOL,
         Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regAOut)],
    by simp [tl, straightData, RAMData.set,
         Function.update_of_ne (show regHubSaveOut (r_A := r_A) hr ≠ regOutLen from (sysReg_ne_fR _ _ _).symm), hSOSl],
    (straightData_mem_of_no_store tl c_sl.data rfl).trans (by rw [hMemSl, hSMem, hSOP, hSOL, hSSt, hUnp]),
    fun a => by rw [straightData_mem_of_no_store tl c_sl.data rfl, hMemSl, hSMem]; exact writeWords_packBits_lt hMemFits _ _ a,
    hqSl,
    fun x hx => by
      rw [straightTouched_of_no_mem tl c_sl.data c_sl.touched rfl] at hx
      have hx' := hTcSl hx; rw [hSTc, hSOP, hSOL, hSSt, hDivWf] at hx'
      simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
      rcases hx' with (h0 | h1) | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr ⟨h1.1, by omega⟩)
      · exact Or.inr h2,
    by dsimp [tl]; rw [hSOL] at htSl; dsimp [s] at htSl; rw [hHdLen] at htSl; cases copySB <;> simp only [Bool.false_eq_true, ↓reduceIte] at htSl ⊢ <;> omega,
    fun rg hNot =>
      (hub_fr_subset (straightData_regs_of_not_mem tl c_sl.data) (by simp [tl, straightWrittenRegs, hubScratchMid]) rg hNot).trans
        ((hub_fr_subset hFrSl (by simp [hubScratchMid]) rg hNot).trans (hFrHd rg hNot))⟩

/-- Exit `wordShiftRight1PackCode` + 3-instr return tail (used by `hubExec_liftInrRaw`). -/
private theorem hubStep_exitShr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime basePC hubBuf1 hubBuf2 bufWords outDst retPC : ℕ}
    {p : RAMProgram (linkRegs r_R r_A)} (hw : 3 ≤ w)
    (hBufDisj : hubBuf1 + bufWords ≤ hubBuf2) (hFitBuf1End : Fits w (hubBuf1 + bufWords))
    (hProg : ProgAt p basePC
      ([.const regOutPtr hubBuf1, .copy regStage (regHubSaveOut hr)] ++
       wordShiftRight1PackCode (basePC + 2) ++
       [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump retPC]))
    (tagBit : Bool) (callerAns : List Bool) (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hSO : c.data.regs (regHubSaveOut hr) = outDst)
    (hOL : c.data.regs regOutLen = callerAns.length + 1)
    (hUnp : unpackWords w c.data.mem hubBuf1 (callerAns.length + 1) = tagBit :: callerAns)
    (hFitLen1 : Fits w (callerAns.length + 1))
    (hBuf1 : wordsFor w (callerAns.length + 1) ≤ bufWords)
    (hFitOut : Fits w (outDst + (packBits w callerAns).length))
    (hOutDisj : outDst + (packBits w callerAns).length ≤ hubBuf1 ∨ hubBuf2 + bufWords ≤ outDst)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hTime : c.time + 19 + 11 * (callerAns.length / w) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = retPC ∧
      c'.data.regs regOutLen = callerAns.length ∧
      c'.data.regs regAOut = outDst ∧
      c'.data.mem = writeWords c.data.mem outDst (packBits w callerAns) ∧
      (∀ a, c'.data.mem a < 2 ^ w) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico hubBuf1 (hubBuf1 + bufWords) ∪
        Finset.Ico outDst (outDst + (packBits w callerAns).length) ∧
      c'.time ≤ c.time + 19 + 11 * (callerAns.length / w) ∧
      ∀ rg, rg ∉ hubScratchMid → c'.data.regs rg = c.data.regs rg := by
  let hd : List (RAMInstr (linkRegs r_R r_A)) :=
    [.const regOutPtr hubBuf1, .copy regStage (regHubSaveOut hr)]
  obtain ⟨h01, hTail0⟩ := ProgAt.split_append hProg
  obtain ⟨hHd, hShr0⟩ := ProgAt.split_append h01
  have hShr : ProgAt p (basePC + 2) (wordShiftRight1PackCode (basePC + 2)) := by
    simpa [Nat.add_assoc] using hShr0
  have hTail : ProgAt p (basePC + 2 + 24)
      ([.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr)] ++ [.jump retPC]) := by
    simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hTail0
  have hw0 : 0 < w := by omega
  let s : RAMCfg (linkRegs r_R r_A) :=
    ⟨basePC + 2, straightData hd c.data, c.time + 2, c.queries, straightTouched hd c.data c.touched⟩
  have hsHd := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) hHd hpc
    ⟨by unfold Fits at hFitBuf1End ⊢; omega, trivial⟩ (by dsimp; omega)
  have hFrHd : ∀ rg, rg ∉ hubScratchMid → s.data.regs rg = c.data.regs rg :=
    hub_fr_subset (straightData_regs_of_not_mem hd c.data)
      (by simp [hd, straightWrittenRegs, hubScratchMid])
  have hSMem : s.data.mem = c.data.mem := straightData_mem_of_no_store hd c.data rfl
  have hSTc : s.touched = c.touched := straightTouched_of_no_mem hd c.data c.touched rfl
  have hSOP : s.data.regs regOutPtr = hubBuf1 := by
    simp [s, hd, straightData, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage)]
  have hSOL : s.data.regs regOutLen = callerAns.length + 1 := by
    simp [s, hd, straightData, RAMData.set, hOL,
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regOutPtr)]
  have hSSt : s.data.regs regStage = outDst := by
    simp [s, hd, straightData, RAMData.set,
      Function.update_of_ne (show regHubSaveOut (r_A := r_A) hr ≠ regOutPtr from (sysReg_ne_fR _ _ _).symm), hSO]
  obtain ⟨c_sh, hsSh, hpcSh, _, hSBSh, hMemSh, hqSh, hTcSh, htSh, hFrSh⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) (by omega) hShr s rfl
      ((hFrHd regZero (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hZero)
      ((hFrHd regOne (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hOne)
      ((hFrHd regW (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hW)
      (by rw [hSOL]; omega) (by rw [hSOL]; exact hFitLen1)
      (fun _ _ => by rw [hSMem]; exact hMemFits _)
      (by rw [hSOP, hSOL, hSSt, Nat.add_sub_cancel, ← packBits_length hw0]
          rcases hOutDisj with hd | hd <;> [right; left] <;> omega)
      (by rw [hSOP, hSOL]; unfold Fits at hFitBuf1End ⊢; omega)
      (by rw [hSSt, hSOL, Nat.add_sub_cancel, ← packBits_length hw0]; exact hFitOut)
      (by rw [hSOL, Nat.add_sub_cancel]; dsimp [s]; omega)
  let tl : List (RAMInstr (linkRegs r_R r_A)) := [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr)]
  have hsTl := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := tl) (target := retPC)
    hTail hpcSh trivial (by dsimp [tl]; rw [hSOL, Nat.add_sub_cancel] at htSh; dsimp [s] at htSh; omega)
  have hSOSl : c_sh.data.regs (regHubSaveOut hr) = outDst :=
    (hFrSh _ (not_mem_shr_fR _)).trans ((hFrHd _ (hub_fR_not_mid _)).trans hSO)
  refine ⟨_, hsHd.trans (hsSh.trans hsTl), rfl,
    by simp [tl, straightData, RAMData.set, hSBSh, hSOL,
         Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regAOut)],
    by simp [tl, straightData, RAMData.set,
         Function.update_of_ne (show regHubSaveOut (r_A := r_A) hr ≠ regOutLen from (sysReg_ne_fR _ _ _).symm), hSOSl],
    (straightData_mem_of_no_store tl c_sh.data rfl).trans
      (by rw [hMemSh, hSMem, hSOP, hSOL, hSSt, hUnp]; rfl),
    fun a => by rw [straightData_mem_of_no_store tl c_sh.data rfl, hMemSh, hSMem]; exact writeWords_packBits_lt hMemFits _ _ a,
    hqSh,
    fun x hx => by
      rw [straightTouched_of_no_mem tl c_sh.data c_sh.touched rfl] at hx
      have hx' := hTcSh hx; rw [hSTc, hSOP, hSOL, hSSt, Nat.add_sub_cancel, ← packBits_length hw0] at hx'
      simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
      rcases hx' with (h0 | h1) | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr ⟨h1.1, by omega⟩)
      · exact Or.inr h2,
    by dsimp [tl]; rw [hSOL, Nat.add_sub_cancel] at htSh; dsimp [s] at htSh; omega,
    fun rg hNot =>
      (hub_fr_subset (straightData_regs_of_not_mem tl c_sh.data) (by simp [tl, straightWrittenRegs, hubScratchMid]) rg hNot).trans
        ((hub_fr_subset hFrSh (by simp [hubScratchMid]) rg hNot).trans (hFrHd rg hNot))⟩


private theorem hub_tc_buf_step {S₁ S₂ A : Finset ℕ} {hB1 hB2 bW a₁ a₂ b₁ b₂ : ℕ}
    (h₁ : S₁ ⊆ A ∪ Finset.Ico hB1 (hB2 + bW))
    (h₂ : S₂ ⊆ S₁ ∪ Finset.Ico a₁ a₂ ∪ Finset.Ico b₁ b₂)
    (ha1 : hB1 ≤ a₁) (ha2 : a₂ ≤ hB2 + bW) (hb1 : hB1 ≤ b₁) (hb2 : b₂ ≤ hB2 + bW) :
    S₂ ⊆ A ∪ Finset.Ico hB1 (hB2 + bW) := by
  intro x hx; have hx' := h₂ hx; simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
  rcases hx' with (h0 | hA) | hB
  · exact (Finset.mem_union.1 (h₁ h0)).imp_right Finset.mem_Ico.1
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem hub_tc_entry (hB1 hB2 bW : ℕ) {S₀ S₁ : Finset ℕ} {aPtr aLen b₁ b₂ : ℕ}
    (h₁ : S₁ ⊆ S₀ ∪ Finset.Ico aPtr aLen ∪ Finset.Ico b₁ b₂)
    (hb1 : hB1 ≤ b₁) (hb2 : b₂ ≤ hB2 + bW) :
    S₁ ⊆ insert aPtr S₀ ∪ Finset.Ico aPtr aLen ∪ Finset.Ico hB1 (hB2 + bW) := by
  intro x hx; have hx' := h₁ hx; simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
  rcases hx' with (h0 | hI) | hB
  · exact Or.inl (Or.inl (Finset.mem_insert_of_mem h0))
  · exact Or.inl (Or.inr hI)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem hub_tc_midW {S₁ S₂ A : Finset ℕ} {hB1 hB2 bW p₁ a₁ a₂ b₁ b₂ : ℕ}
    (h₁ : S₁ ⊆ A ∪ Finset.Ico hB1 (hB2 + bW))
    (h₂ : S₂ ⊆ insert p₁ (S₁ ∪ (Finset.Ico a₁ a₂ ∪ Finset.Ico b₁ b₂)))
    (hp1 : hB1 ≤ p₁ ∧ p₁ < hB2 + bW) (ha1 : hB1 ≤ a₁) (ha2 : a₂ ≤ hB2 + bW)
    (hb1 : hB1 ≤ b₁) (hb2 : b₂ ≤ hB2 + bW) :
    S₂ ⊆ A ∪ Finset.Ico hB1 (hB2 + bW) := by
  intro x hx; have hx' := h₂ hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx' ⊢
  rcases hx' with rfl | h0 | hA | hB
  · exact Or.inr hp1
  · exact (Finset.mem_union.1 (h₁ h0)).imp_right Finset.mem_Ico.1
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem hub_tc_exit {S₁ S₂ A Out : Finset ℕ} {hB1 hB2 bW b₁ b₂ : ℕ}
    (h₁ : S₁ ⊆ A ∪ Finset.Ico hB1 (hB2 + bW))
    (h₂ : S₂ ⊆ S₁ ∪ Finset.Ico b₁ b₂ ∪ Out)
    (hb1 : hB1 ≤ b₁) (hb2 : b₂ ≤ hB2 + bW) :
    S₂ ⊆ A ∪ Out ∪ Finset.Ico hB1 (hB2 + bW) := by
  intro x hx; have hx' := h₂ hx; simp only [Finset.mem_union, Finset.mem_Ico] at hx' ⊢
  rcases hx' with (h0 | hB) | hO
  · rcases Finset.mem_union.1 (h₁ h0) with hA | hBuf
    · exact Or.inl (Or.inl hA)
    · exact Or.inr (Finset.mem_Ico.1 hBuf)
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl (Or.inr hO)

theorem hubExec_pass {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    (hMode : ModeSpec mode spec w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {q : spec.Domain} {rem : List Bool} (hPred : clsPred clsL q = true)
    {ansBudget : spec.Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubPassEntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit : Fits w (c.data.regs regALen))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (q, rem))
    (hAnsFit : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      Fits w bits.length ∧ Fits w (c.data.regs regAOut + (packBits w bits).length) ∧
      c.time + 20 + 2 * (callerID + 1) + wordsFor w (c.data.regs regALen) +
        (packBits w bits).length ≤ maxTime)
    (hPreTime : c.time + 20 + wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : spec.Range q // ShortAnsAt spec ansBudget q a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
        (nextC ans).pc = retTargets[callerID]'hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          IsHubSavedReg hr clsL rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (∀ a, (nextC ans).data.mem a < 2 ^ w) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
          Finset.Ico (c.data.regs regAPtr)
            (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
          Finset.Ico (c.data.regs regAOut)
            (c.data.regs regAOut + (packBits w bits).length) ∪
          Finset.Ico hubBuf1 (hubBuf2 + bufWords) ∧
        (nextC ans).time ≤ c.time + 18 + 2 * (callerID + 1) +
          wordsFor w (c.data.regs regALen) + (packBits w bits).length := by
  obtain ⟨-, hPass, -, -, -, -, -, -⟩ := H.subProgs
  set afterDPC := dPC + queryDispatchLen mode
  let is : List (RAMInstr (linkRegs r_R r_A)) :=
    [.const (regHubWrap hr) 0, .copy regTmp1 regAPtr, .copy regTmp2 regAOut]
  let c_d : RAMCfg (linkRegs r_R r_A) :=
    ⟨dPC, straightData is c.data, c.time + 4, c.queries, straightTouched is c.data c.touched⟩
  have hsPre := ramExec_straight_jump (spec := spec) (maxTime := maxTime) (is := is) (target := dPC)
    (by simpa [hubPassEntryCode, is] using hPass) (by simpa [hubPassEntryPC, afterDPC] using hpc)
    ⟨Nat.two_pow_pos w, trivial⟩ (by simp [is]; omega)
  have hFrPre : ∀ rg, rg ∉ hubScratchAll hr → c_d.data.regs rg = c.data.regs rg :=
    hub_fr_subset (straightData_regs_of_not_mem is c.data)
      (by simp [is, straightWrittenRegs, hubScratchAll, hubScratchMid])
  have hSMem : c_d.data.mem = c.data.mem := straightData_mem_of_no_store is c.data rfl
  have hSTc : c_d.touched = c.touched := straightTouched_of_no_mem is c.data c.touched rfl
  have hCdHW : c_d.data.regs (regHubWrap hr) = 0 := by
    simp [c_d, is, straightData, RAMData.set, regHubWrap, Function.update_of_ne (sysReg_ne_fR _ _ _).symm]
  have hCdT1 : c_d.data.regs regTmp1 = c.data.regs regAPtr := by
    simp [c_d, is, straightData, RAMData.set, regHubWrap, Function.update_of_ne (sysReg_ne_fR _ _ _),
      Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp2)]
  have hCdT2 : c_d.data.regs regTmp2 = c.data.regs regAOut := by
    simp [c_d, is, straightData, RAMData.set, regHubWrap, Function.update_of_ne (sysReg_ne_fR _ _ _),
      Function.update_of_ne (sysReg_ne (by decide) : regAOut ≠ regTmp1)]
  have hCdAL : c_d.data.regs regALen = c.data.regs regALen :=
    straightData_regs_of_not_mem is c.data regALen
      (by simp [is, straightWrittenRegs, regHubWrap, sysReg_ne_fR,
        (sysReg_ne (by decide) : regALen ≠ regTmp1), (sysReg_ne (by decide) : regALen ≠ regTmp2)])
  have hCdAO : c_d.data.regs regAOut = c.data.regs regAOut :=
    straightData_regs_of_not_mem is c.data regAOut
      (by simp [is, straightWrittenRegs, regHubWrap, sysReg_ne_fR,
        (sysReg_ne (by decide) : regAOut ≠ regTmp1), (sysReg_ne (by decide) : regAOut ≠ regTmp2)])
  exact hubExec_of_pre_post hMode hCaller H ⟨0, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q'))
    (fun ans => c.time + 18 + 2 * (callerID + 1) + wordsFor w (c.data.regs regALen) +
      (packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q'))).length)
    c c_d hZero hOne hHC hCapPos hCapFit hsPre rfl hCdHW
    ((hFrPre regZero (hub_sys_not_all hr (by decide))).trans hZero)
    ((hFrPre regOne (hub_sys_not_all hr (by decide))).trans hOne)
    (hFrPre (capReg clsL) (hub_cap_not_all hr clsL))
    (fun rg hS => hFrPre rg (hub_saved_not_all hS))
    (by rw [hCdAL]; exact hLenFit) (by rw [hCdT1, hCdAL]; exact hInFit)
    (by rw [hSMem]; exact hMemFits) (fun _ _ => by rw [hSMem])
    (by rw [hSMem, hCdT1, hCdAL]; exact hDec) rfl
    (by rw [hSTc]; exact fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hx)))
    (by rw [hCdAL]; dsimp [c_d]; omega)
    (fun ans => by obtain ⟨h1, h2, h3⟩ := hAnsFit ans; exact ⟨h1, by rwa [hCdT2], by rw [hCdAL]; dsimp [c_d]; omega⟩)
    (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
      obtain ⟨_, _, hTAns⟩ := hAnsFit ans
      have hAOW : c_w.data.regs regAOut = c.data.regs regAOut :=
        (hFrW regAOut (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨sysReg_ne (by decide), (capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide)).symm,
            sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans hCdAO
      refine ⟨c_w, rfl, by simpa [hubPostTargets] using hpcW, hOLW, hAOW, hCapW,
        fun rg hS => (hub_fr_postMid hFrW rg hS).trans (hFrPre rg (hub_saved_not_all hS)),
        fun j hj => by rw [hMemW, hCdT2]; exact writeWords_in _ _ _ j hj,
        fun a _ hOutO => by rw [hMemW, hSMem, hCdT2]; exact writeWords_out _ _ _ a hOutO,
        hMemFitsW, hqW,
        fun x hx => by have hx' := hTcW hx; rw [hSTc, hCdT1, hCdAL, hCdT2] at hx'; exact Finset.mem_union_left _ hx',
        by rw [hCdAL] at htW; dsimp [c_d] at htW; omega,
        by rw [hCdAL] at htW; dsimp [c_d] at htW; omega⟩)

theorem hubExec_stripFalse {ι ιG : Type} {spec : OracleSpec ι} {G : OracleSpec ιG}
    [BitCodec spec.Domain] [BitCodec G.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    (hMode : ModeSpec mode spec w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {pq : spec.Domain} {rem : List Bool} (hPred : clsPred clsL pq = true)
    {ansBudget : spec.Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubStripFalseEntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit : Fits w (c.data.regs regALen))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf : wordsFor w (c.data.regs regALen) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨
      hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := (spec + G).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem))
    (hAnsFit : ∀ ans : { a : spec.Range pq // ShortAnsAt spec ansBudget pq a },
      let callerAns := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q')
      Fits w callerAns.length ∧
      (packBits w callerAns).length ≤ bufWords ∧
      Fits w (c.data.regs regAOut + (packBits w callerAns).length) ∧
      (c.data.regs regAOut + (packBits w callerAns).length ≤ hubBuf1 ∨
        hubBuf2 + bufWords ≤ c.data.regs regAOut) ∧
      c.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
        12 * (packBits w callerAns).length ≤ maxTime)
    (hPreTime : c.time + 40 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : spec.Range pq // ShortAnsAt spec ansBudget pq a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr pq) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range pq // ShortAnsAt spec ansBudget pq a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec.Range pq // ShortAnsAt spec ansBudget pq a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q')
        (nextC ans).pc = retTargets[callerID]'hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          IsHubSavedReg hr clsL rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (∀ a, (nextC ans).data.mem a < 2 ^ w) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
          Finset.Ico (c.data.regs regAPtr)
            (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
          Finset.Ico (c.data.regs regAOut)
            (c.data.regs regAOut + (packBits w bits).length) ∪
          Finset.Ico hubBuf1 (hubBuf2 + bufWords) ∧
        (nextC ans).time ≤ c.time + 62 + 2 * (callerID + 1) +
          12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length := by
  have hw0 : 0 < w := by have := H.hw; omega
  have ⟨hbs1, _, hDecDrop⟩ := decode_sum_eq_inl hDec
  rw [unpackWords_length hw0] at hbs1
  obtain ⟨-, -, hPair, -, -, -, -, -⟩ := H.subProgs
  set afterDPC := dPC + queryDispatchLen mode
  unfold hubStripFalsePairCode at hPair
  obtain ⟨hPreAll, hPostAll0⟩ := ProgAt.split_append hPair
  obtain ⟨hPre01, hPreTail0⟩ := ProgAt.split_append hPreAll
  have hPreTail : ProgAt p (afterDPC + 45)
      [.const regTmp1 hubBuf1, .copy regALen regSrcB, .const regTmp2 hubBuf2, .jump dPC] := by
    simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPreTail0
  have hPostAll : ProgAt p (afterDPC + 49)
      ([.const regOutPtr hubBuf2, .copy regStage (regHubSaveOut hr), .const regPaused 0] ++
        wordShiftLeft1Code (afterDPC + 52) ++
        [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump (hubRetTreePC afterDPC)]) := by
    simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPostAll0
  have hDivLeWf : (c.data.regs regALen - 1) / w ≤ wordsFor w (c.data.regs regALen) :=
    le_trans (wordsFor_ge hw0 _) (wordsFor_mono w (Nat.sub_le _ 1))
  obtain ⟨c_sh, hsSh, hpcSh, hSOSh, hHWSh, hSBSh, hMemSh, hMemFitsSh, hqSh, hTcSh, htSh, hFrSh⟩ :=
    hubStep_entryShr (spec := spec) (maxTime := maxTime) (wIdx := 1) true H.hw (by decide) (by have := H.hBufPos; omega)
      H.hFitBuf1End (by simpa [List.append_assoc, Nat.add_assoc] using hPre01)
      c (by simpa [hubStripFalseEntryPC, afterDPC] using hpc) hZero hOne hW hbs1 hLenFit hInFit hInBuf
      (by rcases hInDisj with hd | hd <;> [left; right] <;> [exact hd; (have := H.hBufDisj; omega)])
      hMemFits (by simp only [↓reduceIte]; omega)
  simp only [↓reduceIte] at hpcSh hMemSh htSh
  obtain ⟨c_d, hsTl, hpcD, hCdT1, hCdAL, hCdT2, hMemD, hqD, hTcD, htD, hFrTl⟩ :=
    hubStep_preTail (spec := spec) (w := w) (maxTime := maxTime)
      (by have := H.hFitBuf1End; unfold Fits at this ⊢; omega)
      (by have := H.hFitBuf2End; unfold Fits at this ⊢; omega)
      hPreTail c_sh (by omega) (by omega)
  have hFrPreAll : ∀ rg, rg ∉ hubScratchAll hr → c_d.data.regs rg = c.data.regs rg :=
    fun rg hNot => (hFrTl rg (hub_not_mid_of_not_all hNot)).trans (hFrSh rg hNot)
  have hCdAL' : c_d.data.regs regALen = c.data.regs regALen - 1 := hCdAL.trans hSBSh
  have hCdSO : c_d.data.regs (regHubSaveOut hr) = c.data.regs regAOut :=
    (hFrTl _ (hub_fR_not_mid _)).trans hSOSh
  have hCdHW : c_d.data.regs (regHubWrap hr) = 1 := (hFrTl _ (hub_fR_not_mid _)).trans hHWSh
  have hMemOutPre : ∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) → c_d.data.mem a = c.data.mem a := by
    intro a ha; rw [hMemD, hMemSh, hub_mem_out_write ha le_rfl (by
      rw [packBits_length hw0, List.length_drop, unpackWords_length hw0]
      have := wordsFor_mono w (Nat.sub_le (c.data.regs regALen) 1); have := H.hBufDisj; omega)]
    rw [Function.update_of_ne (by have := H.hBufPos; have := H.hBufDisj; omega)]
  have hDecPre : BitCodec.decode (α := spec.Domain)
      (unpackWords w c_d.data.mem (c_d.data.regs regTmp1) (c_d.data.regs regALen)) = some (pq, rem) := by
    rw [hCdT1, hCdAL', hMemD, hMemSh]
    have hL : ((unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).drop 1).length =
        c.data.regs regALen - 1 := by rw [List.length_drop, unpackWords_length hw0]
    rw [← hL, unpackWords_writeWords_packBits hw0]; exact hDecDrop
  exact hubExec_of_pre_post hMode hCaller H ⟨1, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q'))
    (fun ans => c.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
      12 * (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q'))).length)
    c c_d hZero hOne hHC hCapPos hCapFit (hsSh.trans hsTl) hpcD hCdHW
    ((hFrPreAll regZero (hub_sys_not_all hr (by decide))).trans hZero)
    ((hFrPreAll regOne (hub_sys_not_all hr (by decide))).trans hOne)
    (hFrPreAll (capReg clsL) (hub_cap_not_all hr clsL))
    (fun rg hS => hFrPreAll rg (hub_saved_not_all hS))
    (by rw [hCdAL']; unfold Fits at hLenFit ⊢; omega)
    (by rw [hCdT1, hCdAL']; have hB1 := H.hFitBuf1End; have := wordsFor_mono w (Nat.sub_le (c.data.regs regALen) 1)
        unfold Fits at hB1 ⊢; omega)
    (by rw [hMemD]; exact hMemFitsSh) hMemOutPre hDecPre (hqD.trans hqSh)
    (by rw [hTcD]; exact hub_tc_entry hubBuf1 hubBuf2 bufWords hTcSh le_rfl (by have := H.hBufDisj; omega))
    (by rw [hCdAL']; have := wordsFor_mono w (Nat.sub_le (c.data.regs regALen) 1); omega)
    (fun ans => by
      obtain ⟨hAF1, hAFB, _, _, hAT⟩ := hAnsFit ans
      set rawBits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      have hCEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q') =
          false :: rawBits := rfl
      have hRLen : (packBits w rawBits).length ≤ (packBits w (false :: rawBits)).length := by
        rw [packBits_length hw0, packBits_length hw0]; exact wordsFor_mono w (by simp)
      refine ⟨by rw [hCEq, List.length_cons] at hAF1; unfold Fits at hAF1 ⊢; omega,
        by rw [hCdT2]; rw [hCEq] at hAFB; have := H.hFitBuf2End; unfold Fits at this ⊢; omega,
        by rw [hCdAL']; rw [hCEq] at hAT; have := wordsFor_mono w (Nat.sub_le (c.data.regs regALen) 1); omega⟩)
    (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
      obtain ⟨hAF1, hAFB, hAFOut, hADisj, hAT⟩ := hAnsFit ans
      set rawBits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      have hCEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (spec + G).Domain, (spec + G).Range q') =
          false :: rawBits := rfl
      have hRLen : (packBits w rawBits).length ≤ (packBits w (false :: rawBits)).length := by
        rw [packBits_length hw0, packBits_length hw0]; exact wordsFor_mono w (by simp)
      have hRDiv : rawBits.length / w + 1 = (packBits w (false :: rawBits)).length := by
        rw [packBits_length hw0, List.length_cons, wordsFor_succ hw0]
      have hCwTime : c_w.time ≤ c.time + 40 + 12 * wordsFor w (c.data.regs regALen) +
          (packBits w (false :: rawBits)).length := by
        rw [hCdAL'] at htW; dsimp only at htW; have := wordsFor_mono w (Nat.sub_le (c.data.regs regALen) 1); omega
      obtain ⟨c_ret, hsRet, hpcRet, hOLRet, hAORet, hMemRet, hMemFitsRet, hqRet, hTcRet, htRet, hFrRet⟩ :=
        hubStep_exitShl (spec := spec) (maxTime := maxTime) false H.hw H.hBufDisj H.hFitBuf2End
          hPostAll rawBits c_w (by simpa [hubPostTargets] using hpcW)
          ((hub_fr_postMid hFrW regZero (isHubSavedReg_regZero hr clsL)).trans
            ((hFrPreAll regZero (hub_sys_not_all hr (by decide))).trans hZero))
          ((hub_fr_postMid hFrW regOne (isHubSavedReg_regOne hr clsL)).trans
            ((hFrPreAll regOne (hub_sys_not_all hr (by decide))).trans hOne))
          ((hub_fr_postMid hFrW regW (isHubSavedReg_regW hr clsL)).trans
            ((hFrPreAll regW (hub_sys_not_all hr (by decide))).trans hW))
          ((hFrW _ (not_mem_post_mid_fR _ clsL)).trans hCdSO)
          hOLW (by rw [hMemW, hCdT2]; exact unpackWords_writeWords_packBits hw0 _ _ rawBits)
          (by simpa [hCEq] using hAF1) (by simpa [hCEq] using hAFB) (by simpa [hCEq] using hAFOut)
          (by simpa [hCEq] using hADisj) hMemFitsW (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hCEq] at hAT; omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at htRet
      refine ⟨c_ret, hsRet, hpcRet, by simpa [hCEq] using hOLRet, hAORet,
        (hFrRet (capReg clsL) (hub_cap_not_mid hr clsL)).trans hCapW,
        fun rg hS => (hFrRet rg (hub_saved_not_mid hS)).trans
          ((hub_fr_postMid hFrW rg hS).trans (hFrPreAll rg (hub_saved_not_all hS))),
        fun j hj => by rw [hMemRet]; exact writeWords_in _ _ _ j (by simpa [hCEq] using hj),
        fun a hOutH hOutO => by
          rw [hMemRet, writeWords_out _ _ _ a (by simpa [hCEq] using hOutO), hMemW, hCdT2,
            hub_mem_out_write hOutH (by have := H.hBufDisj; omega) (by rw [hCEq] at hAFB; omega)]
          exact hMemOutPre a hOutH,
        hMemFitsRet, hqRet.trans hqW,
        by have := H.hBufDisj; have := H.hBufPos; rw [hCEq] at hAFB
           have := wordsFor_mono w (Nat.sub_le (c.data.regs regALen) 1)
           have hW' := hub_tc_midW (hub_tc_entry hubBuf1 hubBuf2 bufWords hTcSh le_rfl (by omega)) (by simpa [hCdT1, hCdAL', hCdT2, hTcD] using hTcW) ⟨le_rfl, by omega⟩ le_rfl (by omega) (by omega) (by omega)
           simpa [hCEq] using hub_tc_exit hW' hTcRet (by omega) le_rfl,
        by rw [hCEq] at hAT; omega, by rw [hCEq]; omega⟩)

theorem hubExec_liftInrRaw {ι₀ ιP : Type} {Base : OracleSpec ι₀} {Prim : OracleSpec ιP}
    [BitCodec Base.Domain] [BitCodec Prim.Domain]
    [BitCodec (Σ q : Base.Domain, Base.Range q)] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → (Base + Prim).Domain → Bool}
    (hMode : ModeSpec mode (Base + Prim) w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {pq : Prim.Domain} {rem : List Bool} (hPred : clsPred clsL (.inr pq) = true)
    {ansBudget : (Base + Prim).Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubLiftInrRawEntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨
      hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := Prim.Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (pq, rem))
    (hAnsFit : ∀ ans : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a },
      let callerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      Fits w (callerAns.length + 1) ∧
      wordsFor w (callerAns.length + 1) ≤ bufWords ∧
      Fits w (c.data.regs regAOut + (packBits w callerAns).length) ∧
      (c.data.regs regAOut + (packBits w callerAns).length ≤ hubBuf1 ∨
        hubBuf2 + bufWords ≤ c.data.regs regAOut) ∧
      c.time + 75 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
        12 * (packBits w callerAns).length ≤ maxTime)
    (hPreTime : c.time + 45 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := Base + Prim) ansBudget)
          (ramExec (spec := Base + Prim) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Base + Prim) ansBudget) (.inr (.inr pq)) :
          OracleComp (unifSpec + specAnsAt (Base + Prim) ansBudget)
            { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := Base + Prim) ansBudget)
            (ramExec (spec := Base + Prim) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a },
        let bits := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
        (nextC ans).pc = retTargets[callerID]'hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          IsHubSavedReg hr clsL rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (∀ a, (nextC ans).data.mem a < 2 ^ w) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
          Finset.Ico (c.data.regs regAPtr)
            (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
          Finset.Ico (c.data.regs regAOut)
            (c.data.regs regAOut + (packBits w bits).length) ∪
          Finset.Ico hubBuf1 (hubBuf2 + bufWords) ∧
        (nextC ans).time ≤ c.time + 67 + 2 * (callerID + 1) +
          12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length := by
  have hw0 : 0 < w := by have := H.hw; omega
  obtain ⟨-, -, -, -, -, hPair, -, -⟩ := H.subProgs
  set afterDPC := dPC + queryDispatchLen mode
  unfold hubLiftInrRawPairCode at hPair
  obtain ⟨hPreAll, hPostAll0⟩ := ProgAt.split_append hPair
  obtain ⟨hPre01, hPreTail0⟩ := ProgAt.split_append hPreAll
  have hPreTail : ProgAt p (afterDPC + 292)
      [.const regTmp1 hubBuf2, .copy regALen regSrcB, .const regTmp2 hubBuf1, .jump dPC] := by
    simpa [List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hPreTail0
  have hPostAll : ProgAt p (afterDPC + 296)
      ([.const regOutPtr hubBuf1, .copy regStage (regHubSaveOut hr)] ++
        wordShiftRight1PackCode (afterDPC + 298) ++
        [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump (hubRetTreePC afterDPC)]) := by
    simpa [List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hPostAll0
  have hQDivLeWf : c.data.regs regALen / w ≤ wordsFor w (c.data.regs regALen) := wordsFor_ge hw0 _
  have hQSuccLe : wordsFor w (c.data.regs regALen + 1) ≤ wordsFor w (c.data.regs regALen) + 1 := by
    rw [wordsFor_succ hw0]; omega
  obtain ⟨c_sl, hsSl, hpcSl, hSOSl, hHWSl, hSBSl, hMemSl, hMemFitsSl, hqSl, hTcSl, htSl, hFrSl⟩ :=
    hubStep_entryShl (spec := Base + Prim) (maxTime := maxTime) (wIdx := 3) true H.hw (by decide) H.hFitBuf2End
      (by simpa [Nat.add_assoc] using hPre01) c (by simpa [hubLiftInrRawEntryPC, afterDPC] using hpc)
      hZero hOne hW hLenFit1 hInFit hInBuf1
      (by rcases hInDisj with hd | hd <;> [left; right] <;> [(have := H.hBufDisj; omega); exact hd])
      hMemFits (by omega)
  obtain ⟨c_d, hsTl, hpcD, hCdT1, hCdAL, hCdT2, hMemD, hqD, hTcD, htD, hFrTl⟩ :=
    hubStep_preTail (spec := Base + Prim) (w := w) (maxTime := maxTime)
      (by have := H.hFitBuf2End; unfold Fits at this ⊢; omega)
      (by have := H.hFitBuf1End; unfold Fits at this ⊢; omega)
      hPreTail c_sl (by omega) (by omega)
  have hFrPreAll : ∀ rg, rg ∉ hubScratchAll hr → c_d.data.regs rg = c.data.regs rg :=
    fun rg hNot => (hFrTl rg (hub_not_mid_of_not_all hNot)).trans (hFrSl rg hNot)
  have hCdAL' : c_d.data.regs regALen = c.data.regs regALen + 1 := hCdAL.trans hSBSl
  have hCdSO : c_d.data.regs (regHubSaveOut hr) = c.data.regs regAOut :=
    (hFrTl _ (hub_fR_not_mid _)).trans hSOSl
  have hCdHW : c_d.data.regs (regHubWrap hr) = 3 := (hFrTl _ (hub_fR_not_mid _)).trans hHWSl
  have hMemOutPre : ∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) → c_d.data.mem a = c.data.mem a := by
    intro a ha; rw [hMemD, hMemSl]
    exact hub_mem_out_write ha (by have := H.hBufDisj; omega)
      (by rw [packBits_length hw0, List.length_cons, unpackWords_length hw0]; omega)
  have hDecPre : BitCodec.decode (α := (Base + Prim).Domain)
      (unpackWords w c_d.data.mem (c_d.data.regs regTmp1) (c_d.data.regs regALen)) = some (.inr pq, rem) := by
    rw [hCdT1, hCdAL', hMemD, hMemSl]
    have hL : (true :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).length =
        c.data.regs regALen + 1 := by rw [List.length_cons, unpackWords_length hw0]
    rw [← hL, unpackWords_writeWords_packBits hw0]; exact decode_sum_inr_cons hDec
  exact hubExec_of_pre_post hMode hCaller H ⟨3, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q'))
    (fun ans => c.time + 67 + 2 * (callerID + 1) + 12 * wordsFor w (c.data.regs regALen) +
      12 * (packBits w (BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q'))).length)
    c c_d hZero hOne hHC hCapPos hCapFit (hsSl.trans hsTl) hpcD hCdHW
    ((hFrPreAll regZero (hub_sys_not_all hr (by decide))).trans hZero)
    ((hFrPreAll regOne (hub_sys_not_all hr (by decide))).trans hOne)
    (hFrPreAll (capReg clsL) (hub_cap_not_all hr clsL))
    (fun rg hS => hFrPreAll rg (hub_saved_not_all hS))
    (by rw [hCdAL']; exact hLenFit1)
    (by rw [hCdT1, hCdAL']; have := H.hFitBuf2End; unfold Fits at this ⊢; omega)
    (by rw [hMemD]; exact hMemFitsSl) hMemOutPre hDecPre (hqD.trans hqSl)
    (by rw [hTcD]; exact hub_tc_entry hubBuf1 hubBuf2 bufWords hTcSl (by have := H.hBufDisj; omega) le_rfl)
    (by rw [hCdAL']; omega)
    (fun ans => by
      obtain ⟨hAF1, hAFB, _, _, hAT⟩ := hAnsFit ans
      set callerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inr pq, ans.1⟩ : Σ q' : (Base + Prim).Domain, (Base + Prim).Range q') =
          true :: callerAns := rfl
      have hRawPackLe : (packBits w (true :: callerAns)).length ≤ (packBits w callerAns).length + 1 := by
        rw [packBits_length hw0, packBits_length hw0, List.length_cons, wordsFor_succ hw0]
        have := wordsFor_ge hw0 callerAns.length; omega
      refine ⟨by rw [hRawEq, List.length_cons]; exact hAF1,
        by rw [hCdT2, hRawEq, packBits_length hw0, List.length_cons]; have := H.hFitBuf1End; unfold Fits at this ⊢; omega,
        by rw [hCdAL', hRawEq]; omega⟩)
    (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
      obtain ⟨hAF1, hAFB, hAFOut, hADisj, hAT⟩ := hAnsFit ans
      set callerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inr pq, ans.1⟩ : Σ q' : (Base + Prim).Domain, (Base + Prim).Range q') =
          true :: callerAns := rfl
      have hRawPackLe : (packBits w (true :: callerAns)).length ≤ (packBits w callerAns).length + 1 := by
        rw [packBits_length hw0, packBits_length hw0, List.length_cons, wordsFor_succ hw0]
        have := wordsFor_ge hw0 callerAns.length; omega
      have hCDiv : callerAns.length / w ≤ (packBits w callerAns).length := by
        rw [packBits_length hw0]; exact wordsFor_ge hw0 _
      have hCwTime : c_w.time ≤ c.time + 48 + 12 * wordsFor w (c.data.regs regALen) +
          (packBits w callerAns).length := by rw [hCdAL', hRawEq] at htW; dsimp only at htW; omega
      obtain ⟨c_ret, hsRet, hpcRet, hOLRet, hAORet, hMemRet, hMemFitsRet, hqRet, hTcRet, htRet, hFrRet⟩ :=
        hubStep_exitShr (spec := Base + Prim) (maxTime := maxTime) H.hw H.hBufDisj H.hFitBuf1End
          hPostAll true callerAns c_w (by simpa [hubPostTargets] using hpcW)
          ((hub_fr_postMid hFrW regZero (isHubSavedReg_regZero hr clsL)).trans
            ((hFrPreAll regZero (hub_sys_not_all hr (by decide))).trans hZero))
          ((hub_fr_postMid hFrW regOne (isHubSavedReg_regOne hr clsL)).trans
            ((hFrPreAll regOne (hub_sys_not_all hr (by decide))).trans hOne))
          ((hub_fr_postMid hFrW regW (isHubSavedReg_regW hr clsL)).trans
            ((hFrPreAll regW (hub_sys_not_all hr (by decide))).trans hW))
          ((hFrW _ (not_mem_post_mid_fR _ clsL)).trans hCdSO)
          (by simpa [hRawEq] using hOLW)
          (by rw [hMemW, hCdT2, hRawEq]; exact unpackWords_writeWords_packBits hw0 _ _ (true :: callerAns))
          hAF1 hAFB hAFOut hADisj hMemFitsW (by omega)
      refine ⟨c_ret, hsRet, hpcRet, hOLRet, hAORet,
        (hFrRet (capReg clsL) (hub_cap_not_mid hr clsL)).trans hCapW,
        fun rg hS => (hFrRet rg (hub_saved_not_mid hS)).trans
          ((hub_fr_postMid hFrW rg hS).trans (hFrPreAll rg (hub_saved_not_all hS))),
        fun j hj => by rw [hMemRet]; exact writeWords_in _ _ _ j hj,
        fun a hOutH hOutO => by
          rw [hMemRet, writeWords_out _ _ _ a hOutO, hMemW, hCdT2, hRawEq,
            hub_mem_out_write hOutH le_rfl (by rw [packBits_length hw0, List.length_cons]; have := H.hBufDisj; omega)]
          exact hMemOutPre a hOutH,
        hMemFitsRet, hqRet.trans hqW,
        by have := H.hBufDisj; have := H.hBufPos
           have hW' := hub_tc_midW (hub_tc_entry hubBuf1 hubBuf2 bufWords hTcSl (by omega) le_rfl)
             (by simpa [hCdT1, hCdAL', hCdT2, hTcD, hRawEq, packBits_length hw0, List.length_cons] using hTcW)
             ⟨by omega, by omega⟩ (by omega) (by omega) le_rfl (by omega)
           exact hub_tc_exit hW' hTcRet le_rfl (by omega),
        by omega, by omega⟩)

theorem hubExec_flipTag {ι₀ ιP ιG : Type}
    {Base : OracleSpec ι₀} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Base.Domain] [BitCodec Prim.Domain] [BitCodec G.Domain]
    [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → (Base + Prim).Domain → Bool}
    (hMode : ModeSpec mode (Base + Prim) w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {pq : Prim.Domain} {rem : List Bool} (hPred : clsPred clsL (.inr pq) = true)
    {ansBudget : (Base + Prim).Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubFlipTagEntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit : Fits w (c.data.regs regALen))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf : wordsFor w (c.data.regs regALen) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨
      hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := (Prim + G).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem))
    (hAnsFit : ∀ ans : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a },
      let callerAns := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
      Fits w callerAns.length ∧
      (packBits w callerAns).length ≤ bufWords ∧
      Fits w (c.data.regs regAOut + (packBits w callerAns).length) ∧
      (c.data.regs regAOut + (packBits w callerAns).length ≤ hubBuf1 ∨
        hubBuf2 + bufWords ≤ c.data.regs regAOut) ∧
      c.time + 112 + 2 * (callerID + 1) + 23 * wordsFor w (c.data.regs regALen) +
        23 * (packBits w callerAns).length ≤ maxTime)
    (hPreTime : c.time + 60 + 23 * wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := Base + Prim) ansBudget)
          (ramExec (spec := Base + Prim) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt (Base + Prim) ansBudget) (.inr (.inr pq)) :
          OracleComp (unifSpec + specAnsAt (Base + Prim) ansBudget)
            { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := Base + Prim) ansBudget)
            (ramExec (spec := Base + Prim) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (Base + Prim).Range (.inr pq) // ShortAnsAt (Base + Prim) ansBudget (.inr pq) a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
        (nextC ans).pc = retTargets[callerID]'hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          IsHubSavedReg hr clsL rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (∀ a, (nextC ans).data.mem a < 2 ^ w) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
          Finset.Ico (c.data.regs regAPtr)
            (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
          Finset.Ico (c.data.regs regAOut)
            (c.data.regs regAOut + (packBits w bits).length) ∪
          Finset.Ico hubBuf1 (hubBuf2 + bufWords) ∧
        (nextC ans).time ≤ c.time + 104 + 2 * (callerID + 1) +
          23 * wordsFor w (c.data.regs regALen) + 23 * (packBits w bits).length := by
  have hw0 : 0 < w := by have := H.hw; omega
  have ⟨hbs1, _, hDecDrop⟩ := decode_sum_eq_inl hDec
  rw [unpackWords_length hw0] at hbs1
  obtain ⟨-, -, -, -, -, -, hPair, -⟩ := H.subProgs
  set afterDPC := dPC + queryDispatchLen mode
  unfold hubFlipTagPairCode at hPair
  obtain ⟨hPreAll, hPostAll0⟩ := ProgAt.split_append hPair
  obtain ⟨hPre1, hPre2All0⟩ := ProgAt.split_append hPreAll
  have hPre2All : ProgAt p (afterDPC + 354)
      (([.const regOutPtr hubBuf1, .copy regOutLen regSrcB, .const regStage hubBuf2, .const regPaused 1] ++
        wordShiftLeft1Code (afterDPC + 358)) ++
        [.const regTmp1 hubBuf2, .copy regALen regSrcB, .const regTmp2 hubBuf1, .jump dPC]) := by
    simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPre2All0
  obtain ⟨hPre2, hPreTail0⟩ := ProgAt.split_append hPre2All
  have hPreTail : ProgAt p (afterDPC + 384)
      [.const regTmp1 hubBuf2, .copy regALen regSrcB, .const regTmp2 hubBuf1, .jump dPC] := by
    simpa [List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hPreTail0
  have hPostAll : ProgAt p (afterDPC + 388)
      (([.const regOutPtr hubBuf1, .const regStage hubBuf2] ++
          wordShiftRight1PackCode (afterDPC + 390)) ++
        ([.const regOutPtr hubBuf2, .copy regOutLen regSrcB, .copy regStage (regHubSaveOut hr), .const regPaused 0] ++
          wordShiftLeft1Code (afterDPC + 418) ++
          [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump (hubRetTreePC afterDPC)])) := by
    simpa [List.length_append, wordShiftRight1PackCode_length, wordShiftLeft1Code_length, Nat.add_assoc] using hPostAll0
  obtain ⟨hPost1, hPost20⟩ := ProgAt.split_append hPostAll
  have hPost2 : ProgAt p (afterDPC + 414)
      ([.const regOutPtr hubBuf2, .copy regOutLen regSrcB, .copy regStage (regHubSaveOut hr), .const regPaused 0] ++
        wordShiftLeft1Code (afterDPC + 418) ++
        [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump (hubRetTreePC afterDPC)]) := by
    simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPost20
  set qDrop := (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).drop 1
  have hQDropLen : qDrop.length = c.data.regs regALen - 1 := by rw [List.length_drop, unpackWords_length hw0]
  have hQSubDivLe : (c.data.regs regALen - 1) / w ≤ wordsFor w (c.data.regs regALen) :=
    le_trans (wordsFor_ge hw0 _) (wordsFor_mono w (Nat.sub_le _ 1))
  have hQSubDiv1Eq : (c.data.regs regALen - 1) / w + 1 = wordsFor w (c.data.regs regALen) := by
    rw [← wordsFor_succ hw0, Nat.sub_add_cancel hbs1]
  obtain ⟨c_p1, hsP1, hpcP1, hSOP1, hHWP1, hSBP1, hMemP1, hMemFitsP1, hqP1, hTcP1, htP1, hFrP1⟩ :=
    hubStep_entryShr (spec := Base + Prim) (maxTime := maxTime) (wIdx := 4) false H.hw (by decide) (by have := H.hBufPos; omega)
      H.hFitBuf1End (by simpa [List.append_nil, Nat.add_assoc] using hPre1)
      c (by simpa [hubFlipTagEntryPC, afterDPC] using hpc) hZero hOne hW hbs1 hLenFit hInFit hInBuf
      (by rcases hInDisj with hd | hd <;> [left; right] <;> [exact hd; (have := H.hBufDisj; omega)])
      hMemFits (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hpcP1 hMemP1 htP1
  obtain ⟨c_p2, hsP2, hpcP2, hSBP2, hMemP2, hMemFitsP2, hqP2, hTcP2, htP2, hFrP2⟩ :=
    hubStep_midShl (spec := Base + Prim) (maxTime := maxTime) H.hw true H.hFitBuf1End H.hFitBuf2End
      (Or.inl H.hBufDisj) hPre2 qDrop c_p1 (by omega)
      ((hFrP1 regZero (hub_sys_not_all hr (by decide))).trans hZero)
      ((hFrP1 regOne (hub_sys_not_all hr (by decide))).trans hOne)
      ((hFrP1 regW (hub_sys_not_all hr (by decide))).trans hW)
      (by rw [hSBP1, hQDropLen]) (by rw [hMemP1]; exact unpackWords_writeWords_packBits hw0 _ _ qDrop)
      (by rw [hQDropLen, Nat.sub_add_cancel hbs1]; exact hLenFit)
      (by rw [hQDropLen, hQSubDiv1Eq]; exact hInBuf) hMemFitsP1 (by rw [hQDropLen]; omega)
  obtain ⟨c_d, hsTl, hpcD, hCdT1, hCdAL, hCdT2, hMemD, hqD, hTcD, htD, hFrTl⟩ :=
    hubStep_preTail (spec := Base + Prim) (w := w) (maxTime := maxTime)
      (by have := H.hFitBuf2End; unfold Fits at this ⊢; omega)
      (by have := H.hFitBuf1End; unfold Fits at this ⊢; omega)
      hPreTail c_p2 (by omega) (by rw [hQDropLen] at htP2; omega)
  have hFrPreAll : ∀ rg, rg ∉ hubScratchAll hr → c_d.data.regs rg = c.data.regs rg :=
    fun rg hNot => (hFrTl rg (hub_not_mid_of_not_all hNot)).trans
      ((hFrP2 rg (hub_not_mid_of_not_all hNot)).trans (hFrP1 rg hNot))
  have hCdAL' : c_d.data.regs regALen = c.data.regs regALen := by
    rw [hCdAL, hSBP2, hQDropLen, Nat.sub_add_cancel hbs1]
  have hCdSO : c_d.data.regs (regHubSaveOut hr) = c.data.regs regAOut :=
    (hFrTl _ (hub_fR_not_mid _)).trans ((hFrP2 _ (hub_fR_not_mid _)).trans hSOP1)
  have hCdHW : c_d.data.regs (regHubWrap hr) = 4 :=
    (hFrTl _ (hub_fR_not_mid _)).trans ((hFrP2 _ (hub_fR_not_mid _)).trans hHWP1)
  have hMemOutPre : ∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) → c_d.data.mem a = c.data.mem a := by
    intro a ha; rw [hMemD, hMemP2,
      hub_mem_out_write ha (by have := H.hBufDisj; omega)
        (by rw [packBits_length hw0, List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]; omega),
      hMemP1, hub_mem_out_write ha le_rfl
        (by rw [packBits_length hw0, hQDropLen]; have := wordsFor_mono w (Nat.sub_le (c.data.regs regALen) 1); have := H.hBufDisj; omega)]
  have hDecPre : BitCodec.decode (α := (Base + Prim).Domain)
      (unpackWords w c_d.data.mem (c_d.data.regs regTmp1) (c_d.data.regs regALen)) = some (.inr pq, rem) := by
    rw [hCdT1, hCdAL', hMemD, hMemP2]
    have hL : (true :: qDrop).length = c.data.regs regALen := by rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]
    rw [← hL, unpackWords_writeWords_packBits hw0]; exact decode_sum_inr_cons hDecDrop
  exact hubExec_of_pre_post hMode hCaller H ⟨4, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q'))
    (fun ans => c.time + 104 + 2 * (callerID + 1) + 23 * wordsFor w (c.data.regs regALen) +
      23 * (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q'))).length)
    c c_d hZero hOne hHC hCapPos hCapFit (hsP1.trans (hsP2.trans hsTl)) hpcD hCdHW
    ((hFrPreAll regZero (hub_sys_not_all hr (by decide))).trans hZero)
    ((hFrPreAll regOne (hub_sys_not_all hr (by decide))).trans hOne)
    (hFrPreAll (capReg clsL) (hub_cap_not_all hr clsL))
    (fun rg hS => hFrPreAll rg (hub_saved_not_all hS))
    (by rw [hCdAL']; exact hLenFit)
    (by rw [hCdT1, hCdAL']; have := H.hFitBuf2End; unfold Fits at this ⊢; omega)
    (by rw [hMemD]; exact hMemFitsP2) hMemOutPre hDecPre (hqD.trans (hqP2.trans hqP1))
    (by have := H.hBufDisj; rw [hTcD]
        exact hub_tc_buf_step (hub_tc_entry hubBuf1 hubBuf2 bufWords hTcP1 le_rfl (by omega)) hTcP2 le_rfl (by omega) (by omega) le_rfl)
    (by rw [hCdAL']; rw [hQDropLen] at htP2; omega)
    (fun ans => by
      obtain ⟨hAF1, hAFB, _, _, hAT⟩ := hAnsFit ans
      set innerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inr pq, ans.1⟩ : Σ q' : (Base + Prim).Domain, (Base + Prim).Range q') =
          true :: innerAns := rfl
      have hCallerEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') =
          false :: innerAns := rfl
      have hPackEq : (packBits w (true :: innerAns)).length = (packBits w (false :: innerAns)).length := by
        rw [packBits_length hw0, packBits_length hw0, List.length_cons, List.length_cons]
      refine ⟨by rw [hRawEq, List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; exact hAF1,
        by rw [hCdT2, hRawEq, hPackEq, ← hCallerEq]; have := H.hFitBuf1End; unfold Fits at this ⊢; omega,
        by rw [hCdAL', hRawEq, hPackEq, ← hCallerEq]; rw [hQDropLen] at htP2; omega⟩)
    (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
      obtain ⟨hAF1, hAFB, hAFOut, hADisj, hAT⟩ := hAnsFit ans
      set innerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inr pq, ans.1⟩ : Σ q' : (Base + Prim).Domain, (Base + Prim).Range q') =
          true :: innerAns := rfl
      have hCallerEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') =
          false :: innerAns := rfl
      have hPackEq : (packBits w (true :: innerAns)).length = (packBits w (false :: innerAns)).length := by
        rw [packBits_length hw0, packBits_length hw0, List.length_cons, List.length_cons]
      have hIDiv : innerAns.length / w + 1 = (packBits w (false :: innerAns)).length := by
        rw [packBits_length hw0, List.length_cons, wordsFor_succ hw0]
      have hZW : c_w.data.regs regZero = 0 :=
        (hub_fr_postMid hFrW regZero (isHubSavedReg_regZero hr clsL)).trans
          ((hFrPreAll regZero (hub_sys_not_all hr (by decide))).trans hZero)
      have hOW : c_w.data.regs regOne = 1 :=
        (hub_fr_postMid hFrW regOne (isHubSavedReg_regOne hr clsL)).trans
          ((hFrPreAll regOne (hub_sys_not_all hr (by decide))).trans hOne)
      have hWW : c_w.data.regs regW = w :=
        (hub_fr_postMid hFrW regW (isHubSavedReg_regW hr clsL)).trans
          ((hFrPreAll regW (hub_sys_not_all hr (by decide))).trans hW)
      have hSOW : c_w.data.regs (regHubSaveOut hr) = c.data.regs regAOut :=
        (hFrW _ (not_mem_post_mid_fR _ clsL)).trans hCdSO
      have hCwTime : c_w.time ≤ c.time + 65 + 23 * wordsFor w (c.data.regs regALen) +
          (packBits w (false :: innerAns)).length := by
        rw [hCdAL', hRawEq, hPackEq] at htW; rw [hQDropLen] at htP2; omega
      obtain ⟨c_q1, hsQ1, hpcQ1, hSBQ1, hMemQ1, hMemFitsQ1, hqQ1, hTcQ1, htQ1, hFrQ1⟩ :=
        hubStep_midShr (spec := Base + Prim) (maxTime := maxTime) false H.hw H.hFitBuf1End H.hFitBuf2End
          (Or.inl H.hBufDisj) hPost1 (true :: innerAns) c_w (by simpa [hubPostTargets] using hpcW)
          hZW hOW hWW (by simpa [hRawEq] using hOLW) (by simp)
          (by rw [List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; exact hAF1)
          (by rw [← packBits_length hw0, hPackEq, ← hCallerEq]; exact hAFB)
          (by rw [hMemW, hCdT2, hRawEq]; exact unpackWords_writeWords_packBits hw0 _ _ (true :: innerAns))
          hMemFitsW (by simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]; rw [hCallerEq] at hAT; omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at hpcQ1 htQ1
      obtain ⟨c_ret, hsRet, hpcRet, hOLRet, hAORet, hMemRet, hMemFitsRet, hqRet, hTcRet, htRet, hFrRet⟩ :=
        hubStep_exitShl (spec := Base + Prim) (maxTime := maxTime) true H.hw H.hBufDisj H.hFitBuf2End
          hPost2 innerAns c_q1 (by omega)
          ((hFrQ1 regZero (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hZW)
          ((hFrQ1 regOne (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hOW)
          ((hFrQ1 regW (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hWW)
          ((hFrQ1 _ (hub_fR_not_mid _)).trans hSOW) (by simpa using hSBQ1)
          (by rw [hMemQ1]; exact unpackWords_writeWords_packBits hw0 _ _ innerAns)
          (by simpa [hCallerEq] using hAF1) (by simpa [hCallerEq] using hAFB)
          (by simpa [hCallerEq] using hAFOut) (by simpa [hCallerEq] using hADisj)
          hMemFitsQ1 (by simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel] at htQ1 ⊢; rw [hCallerEq] at hAT; omega)
      simp only [↓reduceIte] at htRet
      refine ⟨c_ret, hsQ1.trans hsRet, hpcRet, by simpa [hCallerEq] using hOLRet, hAORet,
        (hFrRet (capReg clsL) (hub_cap_not_mid hr clsL)).trans
          ((hFrQ1 (capReg clsL) (hub_cap_not_mid hr clsL)).trans hCapW),
        fun rg hS => (hFrRet rg (hub_saved_not_mid hS)).trans
          ((hFrQ1 rg (hub_saved_not_mid hS)).trans
            ((hub_fr_postMid hFrW rg hS).trans (hFrPreAll rg (hub_saved_not_all hS)))),
        fun j hj => by rw [hMemRet]; exact writeWords_in _ _ _ j (by simpa [hCallerEq] using hj),
        fun a hOutH hOutO => by
          rw [hMemRet, writeWords_out _ _ _ a (by simpa [hCallerEq] using hOutO), hMemQ1,
            hub_mem_out_write hOutH (by have := H.hBufDisj; omega)
              (by rw [List.drop_succ_cons, List.drop_zero, packBits_length hw0]
                  have h1 : wordsFor w innerAns.length ≤ wordsFor w (innerAns.length + 1) :=
                    wordsFor_mono w (Nat.le_succ _)
                  rw [hCallerEq, packBits_length hw0, List.length_cons] at hAFB; omega),
            hMemW, hCdT2, hRawEq,
            hub_mem_out_write hOutH le_rfl (by rw [hPackEq, ← hCallerEq]; have := H.hBufDisj; omega)]
          exact hMemOutPre a hOutH,
        hMemFitsRet, hqRet.trans (hqQ1.trans hqW),
        by have := H.hBufDisj; have := H.hBufPos
           have hP := hub_tc_buf_step (hub_tc_entry hubBuf1 hubBuf2 bufWords hTcP1 le_rfl (by omega)) hTcP2 le_rfl (by omega) (by omega) le_rfl
           have hW' := hub_tc_midW hP (by simpa [hCdT1, hCdAL', hCdT2, hTcD, hRawEq, hPackEq, ← hCallerEq] using hTcW)
             ⟨by omega, by omega⟩ (by omega) (by omega) le_rfl (by omega)
           simpa [hCallerEq] using hub_tc_exit (hub_tc_buf_step hW' hTcQ1 le_rfl (by omega) (by omega) le_rfl) hTcRet (by omega) le_rfl,
        by simp only [List.length_cons, Nat.add_sub_cancel] at htQ1; rw [hCallerEq] at hAT; omega,
        by simp only [List.length_cons, Nat.add_sub_cancel] at htQ1; rw [hCallerEq]; omega⟩)

theorem hubExec_liftInr2 {ι₀ ιP ιW ιG : Type}
    {Base : OracleSpec ι₀} {Prim : OracleSpec ιP} {W : OracleSpec ιW} {G : OracleSpec ιG}
    [BitCodec Base.Domain] [BitCodec Prim.Domain] [BitCodec W.Domain] [BitCodec G.Domain]
    [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec (Σ q : W.Domain, W.Range q)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} {hr : 3 ≤ r_R} {w maxTime abortPC dPC : ℕ}
    {mode : CapMode} {clsPred : Fin 4 → ((Base + Prim) + W).Domain → Bool}
    (hMode : ModeSpec mode ((Base + Prim) + W) w clsPred)
    {hubBuf1 hubBuf2 bufWords : ℕ}
    {retTargets : List ℕ} {faultPC callerID : ℕ} (hCaller : callerID < retTargets.length)
    {p : RAMProgram (linkRegs r_R r_A)}
    (H : HubCtx hr w maxTime abortPC dPC mode hubBuf1 hubBuf2 bufWords retTargets faultPC p)
    {clsL : Fin 4} (hCls : clsL.val < modeNumClasses mode)
    {pq : Prim.Domain} {rem : List Bool} (hPred : clsPred clsL (.inl (.inr pq)) = true)
    {ansBudget : ((Base + Prim) + W).Domain → ℕ}
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = hubLiftInr2EntryPC (dPC + queryDispatchLen mode))
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hHC : c.data.regs (regHubCaller hr) = callerID)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bufWords)
    (hInDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hubBuf1 ∨
      hubBuf2 + bufWords ≤ c.data.regs regAPtr)
    (hMemFits : ∀ a, c.data.mem a < 2 ^ w)
    (hDec : BitCodec.decode (α := (Prim + G).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem))
    (hAnsFit : ∀ ans : { a : ((Base + Prim) + W).Range (.inl (.inr pq)) //
          ShortAnsAt ((Base + Prim) + W) ansBudget (.inl (.inr pq)) a },
      let callerAns := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
      Fits w (callerAns.length + 1) ∧
      wordsFor w (callerAns.length + 1) ≤ bufWords ∧
      Fits w (c.data.regs regAOut + (packBits w callerAns).length) ∧
      (c.data.regs regAOut + (packBits w callerAns).length ≤ hubBuf1 ∨
        hubBuf2 + bufWords ≤ c.data.regs regAOut) ∧
      c.time + 150 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) +
        34 * (packBits w callerAns).length ≤ maxTime)
    (hPreTime : c.time + 85 + 34 * wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : ((Base + Prim) + W).Range (.inl (.inr pq)) //
          ShortAnsAt ((Base + Prim) + W) ansBudget (.inl (.inr pq)) a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := (Base + Prim) + W) ansBudget)
          (ramExec (spec := (Base + Prim) + W) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt ((Base + Prim) + W) ansBudget)
            (.inr (.inl (.inr pq))) :
          OracleComp (unifSpec + specAnsAt ((Base + Prim) + W) ansBudget)
            { a : ((Base + Prim) + W).Range (.inl (.inr pq)) //
                ShortAnsAt ((Base + Prim) + W) ansBudget (.inl (.inr pq)) a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := (Base + Prim) + W) ansBudget)
            (ramExec (spec := (Base + Prim) + W) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : ((Base + Prim) + W).Range (.inl (.inr pq)) //
            ShortAnsAt ((Base + Prim) + W) ansBudget (.inl (.inr pq)) a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q')
        (nextC ans).pc = retTargets[callerID]'hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          IsHubSavedReg hr clsL rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (∀ a, (nextC ans).data.mem a < 2 ^ w) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
          Finset.Ico (c.data.regs regAPtr)
            (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
          Finset.Ico (c.data.regs regAOut)
            (c.data.regs regAOut + (packBits w bits).length) ∪
          Finset.Ico hubBuf1 (hubBuf2 + bufWords) ∧
        (nextC ans).time ≤ c.time + 139 + 2 * (callerID + 1) +
          34 * wordsFor w (c.data.regs regALen) + 34 * (packBits w bits).length := by
  have hw0 : 0 < w := by have := H.hw; omega
  have ⟨hbs1, _, hDecDrop⟩ := decode_sum_eq_inl hDec
  rw [unpackWords_length hw0] at hbs1
  obtain ⟨-, -, -, hPreAll, hPostAll, -, -, -⟩ := H.subProgs
  set afterDPC := dPC + queryDispatchLen mode
  unfold hubLiftInr2PreSubCode at hPreAll
  obtain ⟨hPre12, hPre3All0⟩ := ProgAt.split_append hPreAll
  obtain ⟨hPre1, hPre20⟩ := ProgAt.split_append hPre12
  have hPre2 : ProgAt p (afterDPC + 110)
      ([.const regOutPtr hubBuf1, .copy regOutLen regSrcB, .const regStage hubBuf2, .const regPaused 1] ++
        wordShiftLeft1Code (afterDPC + 114)) := by
    simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPre20
  have hPre3All : ProgAt p (afterDPC + 140)
      (([.const regOutPtr hubBuf2, .copy regOutLen regSrcB, .const regStage hubBuf1, .const regPaused 0] ++
        wordShiftLeft1Code (afterDPC + 144)) ++
        [.const regTmp1 hubBuf1, .copy regALen regSrcB, .const regTmp2 hubBuf2, .jump dPC]) := by
    simpa [List.length_append, wordShiftRight1PackCode_length, wordShiftLeft1Code_length, Nat.add_assoc] using hPre3All0
  obtain ⟨hPre3, hPreTail0⟩ := ProgAt.split_append hPre3All
  have hPreTail : ProgAt p (afterDPC + 170)
      [.const regTmp1 hubBuf1, .copy regALen regSrcB, .const regTmp2 hubBuf2, .jump dPC] := by
    simpa [List.length_append, wordShiftLeft1Code_length, Nat.add_assoc] using hPreTail0
  unfold hubLiftInr2PostSubCode at hPostAll
  obtain ⟨hPost12, hPost30⟩ := ProgAt.split_append hPostAll
  obtain ⟨hPost1, hPost20⟩ := ProgAt.split_append hPost12
  have hPost2 : ProgAt p (afterDPC + 200)
      ([.const regOutPtr hubBuf1, .copy regOutLen regSrcB, .const regStage hubBuf2] ++
        wordShiftRight1PackCode (afterDPC + 203)) := by
    simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPost20
  have hPost3 : ProgAt p (afterDPC + 227)
      ([.const regOutPtr hubBuf2, .copy regOutLen regSrcB, .copy regStage (regHubSaveOut hr), .const regPaused 0] ++
        wordShiftLeft1Code (afterDPC + 231) ++
        [.copy regOutLen regSrcB, .copy regAOut (regHubSaveOut hr), .jump (hubRetTreePC afterDPC)]) := by
    simpa [List.length_append, wordShiftRight1PackCode_length, Nat.add_assoc] using hPost30
  have hLenFit : Fits w (c.data.regs regALen) := by unfold Fits at hLenFit1 ⊢; omega
  have hInBuf : wordsFor w (c.data.regs regALen) ≤ bufWords :=
    le_trans (wordsFor_mono w (Nat.le_succ _)) hInBuf1
  set qDrop := (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).drop 1
  have hQDropLen : qDrop.length = c.data.regs regALen - 1 := by rw [List.length_drop, unpackWords_length hw0]
  have hQSubDivLe : (c.data.regs regALen - 1) / w ≤ wordsFor w (c.data.regs regALen) :=
    le_trans (wordsFor_ge hw0 _) (wordsFor_mono w (Nat.sub_le _ 1))
  have hQSubDiv1Eq : (c.data.regs regALen - 1) / w + 1 = wordsFor w (c.data.regs regALen) := by
    rw [← wordsFor_succ hw0, Nat.sub_add_cancel hbs1]
  have hQDivLe : c.data.regs regALen / w ≤ wordsFor w (c.data.regs regALen) := wordsFor_ge hw0 _
  have hQDiv1Eq : c.data.regs regALen / w + 1 = wordsFor w (c.data.regs regALen + 1) :=
    (wordsFor_succ hw0 _).symm
  have hQSuccLe : wordsFor w (c.data.regs regALen + 1) ≤ wordsFor w (c.data.regs regALen) + 1 := by
    rw [← hQDiv1Eq]; omega
  obtain ⟨c_p1, hsP1, hpcP1, hSOP1, hHWP1, hSBP1, hMemP1, hMemFitsP1, hqP1, hTcP1, htP1, hFrP1⟩ :=
    hubStep_entryShr (spec := (Base + Prim) + W) (maxTime := maxTime) (wIdx := 2) false H.hw (by decide)
      (by have := H.hBufPos; omega) H.hFitBuf1End (by simpa [List.append_nil, Nat.add_assoc] using hPre1)
      c (by simpa [hubLiftInr2EntryPC, afterDPC] using hpc) hZero hOne hW hbs1 hLenFit hInFit hInBuf
      (by rcases hInDisj with hd | hd <;> [left; right] <;> [exact hd; (have := H.hBufDisj; omega)])
      hMemFits (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hpcP1 hMemP1 htP1
  obtain ⟨c_p2, hsP2, hpcP2, hSBP2, hMemP2, hMemFitsP2, hqP2, hTcP2, htP2, hFrP2⟩ :=
    hubStep_midShl (spec := (Base + Prim) + W) (maxTime := maxTime) H.hw true H.hFitBuf1End H.hFitBuf2End
      (Or.inl H.hBufDisj) hPre2 qDrop c_p1 (by omega)
      ((hFrP1 regZero (hub_sys_not_all hr (by decide))).trans hZero)
      ((hFrP1 regOne (hub_sys_not_all hr (by decide))).trans hOne)
      ((hFrP1 regW (hub_sys_not_all hr (by decide))).trans hW)
      (by rw [hSBP1, hQDropLen]) (by rw [hMemP1]; exact unpackWords_writeWords_packBits hw0 _ _ qDrop)
      (by rw [hQDropLen, Nat.sub_add_cancel hbs1]; exact hLenFit)
      (by rw [hQDropLen, hQSubDiv1Eq]; exact hInBuf) hMemFitsP1 (by rw [hQDropLen]; omega)
  obtain ⟨c_p3, hsP3, hpcP3, hSBP3, hMemP3, hMemFitsP3, hqP3, hTcP3, htP3, hFrP3⟩ :=
    hubStep_midShl (spec := (Base + Prim) + W) (maxTime := maxTime) H.hw false H.hFitBuf2End H.hFitBuf1End
      (Or.inr H.hBufDisj) hPre3 (true :: qDrop) c_p2 (by omega)
      ((hFrP2 regZero (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans
        ((hFrP1 regZero (hub_sys_not_all hr (by decide))).trans hZero))
      ((hFrP2 regOne (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans
        ((hFrP1 regOne (hub_sys_not_all hr (by decide))).trans hOne))
      ((hFrP2 regW (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans
        ((hFrP1 regW (hub_sys_not_all hr (by decide))).trans hW))
      (by rw [hSBP2]; simp) (by rw [hMemP2]; exact unpackWords_writeWords_packBits hw0 _ _ (true :: qDrop))
      (by rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]; exact hLenFit1)
      (by rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1, hQDiv1Eq]; exact hInBuf1)
      hMemFitsP2 (by rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]; rw [hQDropLen] at htP2; omega)
  obtain ⟨c_d, hsTl, hpcD, hCdT1, hCdAL, hCdT2, hMemD, hqD, hTcD, htD, hFrTl⟩ :=
    hubStep_preTail (spec := (Base + Prim) + W) (w := w) (maxTime := maxTime)
      (by have := H.hFitBuf1End; unfold Fits at this ⊢; omega)
      (by have := H.hFitBuf2End; unfold Fits at this ⊢; omega)
      hPreTail c_p3 (by omega)
      (by rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1] at htP3; rw [hQDropLen] at htP2; omega)
  have hFrPreAll : ∀ rg, rg ∉ hubScratchAll hr → c_d.data.regs rg = c.data.regs rg :=
    fun rg hNot => (hFrTl rg (hub_not_mid_of_not_all hNot)).trans
      ((hFrP3 rg (hub_not_mid_of_not_all hNot)).trans
        ((hFrP2 rg (hub_not_mid_of_not_all hNot)).trans (hFrP1 rg hNot)))
  have hCdAL' : c_d.data.regs regALen = c.data.regs regALen + 1 := by
    rw [hCdAL, hSBP3, List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]
  have hCdSO : c_d.data.regs (regHubSaveOut hr) = c.data.regs regAOut :=
    (hFrTl _ (hub_fR_not_mid _)).trans ((hFrP3 _ (hub_fR_not_mid _)).trans
      ((hFrP2 _ (hub_fR_not_mid _)).trans hSOP1))
  have hCdHW : c_d.data.regs (regHubWrap hr) = 2 :=
    (hFrTl _ (hub_fR_not_mid _)).trans ((hFrP3 _ (hub_fR_not_mid _)).trans
      ((hFrP2 _ (hub_fR_not_mid _)).trans hHWP1))
  have hMemOutPre : ∀ a, (a < hubBuf1 ∨ hubBuf2 + bufWords ≤ a) → c_d.data.mem a = c.data.mem a := by
    intro a ha; have := H.hBufDisj
    rw [hMemD, hMemP3,
      hub_mem_out_write ha le_rfl (by rw [packBits_length hw0, List.length_cons, List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]; omega),
      hMemP2,
      hub_mem_out_write ha (by omega) (by rw [packBits_length hw0, List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]; omega),
      hMemP1,
      hub_mem_out_write ha le_rfl (by rw [packBits_length hw0, hQDropLen]; have := wordsFor_mono w (Nat.sub_le (c.data.regs regALen) 1); omega)]
  have hDecPre : BitCodec.decode (α := ((Base + Prim) + W).Domain)
      (unpackWords w c_d.data.mem (c_d.data.regs regTmp1) (c_d.data.regs regALen)) = some (.inl (.inr pq), rem) := by
    rw [hCdT1, hCdAL', hMemD, hMemP3]
    have hL : (false :: true :: qDrop).length = c.data.regs regALen + 1 := by
      rw [List.length_cons, List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1]
    rw [← hL, unpackWords_writeWords_packBits hw0]; exact decode_sum_inl_cons (decode_sum_inr_cons hDecDrop)
  have hCdTime : c_d.time ≤ c.time + 63 + 33 * wordsFor w (c.data.regs regALen) := by
    rw [List.length_cons, hQDropLen, Nat.sub_add_cancel hbs1] at htP3; rw [hQDropLen] at htP2; omega
  exact hubExec_of_pre_post hMode hCaller H ⟨2, by decide⟩ hCls hPred
    (fun ans => BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q'))
    (fun ans => c.time + 139 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) +
      34 * (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q'))).length)
    c c_d hZero hOne hHC hCapPos hCapFit (hsP1.trans (hsP2.trans (hsP3.trans hsTl))) hpcD hCdHW
    ((hFrPreAll regZero (hub_sys_not_all hr (by decide))).trans hZero)
    ((hFrPreAll regOne (hub_sys_not_all hr (by decide))).trans hOne)
    (hFrPreAll (capReg clsL) (hub_cap_not_all hr clsL))
    (fun rg hS => hFrPreAll rg (hub_saved_not_all hS))
    (by rw [hCdAL']; exact hLenFit1)
    (by rw [hCdT1, hCdAL']; have := H.hFitBuf1End; unfold Fits at this ⊢; omega)
    (by rw [hMemD]; exact hMemFitsP3) hMemOutPre hDecPre (hqD.trans (hqP3.trans (hqP2.trans hqP1)))
    (by have := H.hBufDisj; rw [hTcD]
        exact hub_tc_buf_step (hub_tc_buf_step (hub_tc_entry hubBuf1 hubBuf2 bufWords hTcP1 le_rfl (by omega)) hTcP2 le_rfl (by omega) (by omega) le_rfl)
          hTcP3 (by omega) le_rfl le_rfl (by omega))
    (by rw [hCdAL']; omega)
    (fun ans => by
      obtain ⟨hAF1, hAFB, _, _, hAT⟩ := hAnsFit ans
      set innerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inl (.inr pq), ans.1⟩ :
          Σ q' : ((Base + Prim) + W).Domain, ((Base + Prim) + W).Range q') = false :: true :: innerAns := rfl
      have hCallerEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') =
          false :: innerAns := rfl
      have hRawPackLe : (packBits w (false :: true :: innerAns)).length ≤
          (packBits w (false :: innerAns)).length + 1 := by
        rw [packBits_length hw0, packBits_length hw0, List.length_cons, List.length_cons,
          List.length_cons, wordsFor_succ hw0]
        exact Nat.add_le_add_right (wordsFor_ge hw0 (innerAns.length + 1)) 1
      refine ⟨by rw [hRawEq, List.length_cons, List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; exact hAF1,
        by rw [hCdT2, hRawEq, packBits_length hw0, List.length_cons, List.length_cons]
           rw [hCallerEq, List.length_cons] at hAFB; have := H.hFitBuf2End; unfold Fits at this ⊢; omega,
        by rw [hCdAL', hRawEq]; rw [hCallerEq] at hAT; omega⟩)
    (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
      obtain ⟨hAF1, hAFB, hAFOut, hADisj, hAT⟩ := hAnsFit ans
      set innerAns := BitCodec.encode (⟨pq, ans.1⟩ : Σ q' : Prim.Domain, Prim.Range q')
      have hRawEq : BitCodec.encode (⟨.inl (.inr pq), ans.1⟩ :
          Σ q' : ((Base + Prim) + W).Domain, ((Base + Prim) + W).Range q') = false :: true :: innerAns := rfl
      have hCallerEq : BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q' : (Prim + G).Domain, (Prim + G).Range q') =
          false :: innerAns := rfl
      have hRawPackLe : (packBits w (false :: true :: innerAns)).length ≤
          (packBits w (false :: innerAns)).length + 1 := by
        rw [packBits_length hw0, packBits_length hw0, List.length_cons, List.length_cons,
          List.length_cons, wordsFor_succ hw0]
        exact Nat.add_le_add_right (wordsFor_ge hw0 (innerAns.length + 1)) 1
      have hIDiv : innerAns.length / w + 1 = (packBits w (false :: innerAns)).length := by
        rw [packBits_length hw0, List.length_cons, wordsFor_succ hw0]
      have hT1Div : (innerAns.length + 1) / w ≤ (packBits w (false :: innerAns)).length := by
        rw [packBits_length hw0, List.length_cons]; exact wordsFor_ge hw0 _
      have hZW : c_w.data.regs regZero = 0 :=
        (hub_fr_postMid hFrW regZero (isHubSavedReg_regZero hr clsL)).trans
          ((hFrPreAll regZero (hub_sys_not_all hr (by decide))).trans hZero)
      have hOW : c_w.data.regs regOne = 1 :=
        (hub_fr_postMid hFrW regOne (isHubSavedReg_regOne hr clsL)).trans
          ((hFrPreAll regOne (hub_sys_not_all hr (by decide))).trans hOne)
      have hWW : c_w.data.regs regW = w :=
        (hub_fr_postMid hFrW regW (isHubSavedReg_regW hr clsL)).trans
          ((hFrPreAll regW (hub_sys_not_all hr (by decide))).trans hW)
      have hSOW : c_w.data.regs (regHubSaveOut hr) = c.data.regs regAOut :=
        (hFrW _ (not_mem_post_mid_fR _ clsL)).trans hCdSO
      have hCwTime : c_w.time ≤ c.time + 83 + 34 * wordsFor w (c.data.regs regALen) +
          (packBits w (false :: innerAns)).length := by rw [hCdAL', hRawEq] at htW; dsimp only at htW; omega
      obtain ⟨c_q1, hsQ1, hpcQ1, hSBQ1, hMemQ1, hMemFitsQ1, hqQ1, hTcQ1, htQ1, hFrQ1⟩ :=
        hubStep_midShr (spec := (Base + Prim) + W) (maxTime := maxTime) false H.hw H.hFitBuf2End H.hFitBuf1End
          (Or.inr H.hBufDisj) hPost1 (false :: true :: innerAns) c_w (by simpa [hubPostTargets] using hpcW)
          hZW hOW hWW (by simpa [hRawEq] using hOLW) (by simp)
          (by rw [List.length_cons, List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; exact hAF1)
          (by rw [List.length_cons, List.length_cons]; rw [hCallerEq, List.length_cons] at hAFB; exact hAFB)
          (by rw [hMemW, hCdT2, hRawEq]; exact unpackWords_writeWords_packBits hw0 _ _ (false :: true :: innerAns))
          hMemFitsW (by simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]; rw [hCallerEq] at hAT; omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at hpcQ1 htQ1
      obtain ⟨c_q2, hsQ2, hpcQ2, hSBQ2, hMemQ2, hMemFitsQ2, hqQ2, hTcQ2, htQ2, hFrQ2⟩ :=
        hubStep_midShr (spec := (Base + Prim) + W) (maxTime := maxTime) true H.hw H.hFitBuf1End H.hFitBuf2End
          (Or.inl H.hBufDisj) hPost2 (true :: innerAns) c_q1 (by omega)
          ((hFrQ1 regZero (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hZW)
          ((hFrQ1 regOne (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hOW)
          ((hFrQ1 regW (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hWW)
          (by simpa using hSBQ1) (by simp)
          (by rw [List.length_cons]; rw [hCallerEq, List.length_cons] at hAF1; unfold Fits at hAF1 ⊢; omega)
          (by rw [List.length_cons]; rw [hCallerEq, List.length_cons] at hAFB
              exact le_trans (wordsFor_mono w (Nat.le_succ _)) hAFB)
          (by rw [hMemQ1]; exact unpackWords_writeWords_packBits hw0 _ _ (true :: innerAns))
          hMemFitsQ1 (by simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel] at htQ1 ⊢; rw [hCallerEq] at hAT; omega)
      simp only [↓reduceIte] at hpcQ2 htQ2
      obtain ⟨c_ret, hsRet, hpcRet, hOLRet, hAORet, hMemRet, hMemFitsRet, hqRet, hTcRet, htRet, hFrRet⟩ :=
        hubStep_exitShl (spec := (Base + Prim) + W) (maxTime := maxTime) true H.hw H.hBufDisj H.hFitBuf2End
          hPost3 innerAns c_q2 (by omega)
          ((hFrQ2 regZero (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans
            ((hFrQ1 regZero (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hZW))
          ((hFrQ2 regOne (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans
            ((hFrQ1 regOne (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hOW))
          ((hFrQ2 regW (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans
            ((hFrQ1 regW (by simp [hubScratchMid, sysReg, Fin.ext_iff])).trans hWW))
          ((hFrQ2 _ (hub_fR_not_mid _)).trans ((hFrQ1 _ (hub_fR_not_mid _)).trans hSOW))
          (by simpa using hSBQ2)
          (by rw [hMemQ2]; exact unpackWords_writeWords_packBits hw0 _ _ innerAns)
          (by rw [hCallerEq, List.length_cons] at hAF1; unfold Fits at hAF1 ⊢; omega)
          (by rw [packBits_length hw0, List.length_cons]; rw [hCallerEq, List.length_cons] at hAFB
              exact le_trans (wordsFor_mono w (Nat.le_succ _)) hAFB)
          (by simpa [hCallerEq] using hAFOut) (by simpa [hCallerEq] using hADisj)
          hMemFitsQ2 (by simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel] at htQ1 htQ2 ⊢; rw [hCallerEq] at hAT; omega)
      simp only [↓reduceIte] at htRet
      refine ⟨c_ret, hsQ1.trans (hsQ2.trans hsRet), hpcRet, by simpa [hCallerEq] using hOLRet, hAORet,
        (hFrRet (capReg clsL) (hub_cap_not_mid hr clsL)).trans
          ((hFrQ2 (capReg clsL) (hub_cap_not_mid hr clsL)).trans
            ((hFrQ1 (capReg clsL) (hub_cap_not_mid hr clsL)).trans hCapW)),
        fun rg hS => (hFrRet rg (hub_saved_not_mid hS)).trans
          ((hFrQ2 rg (hub_saved_not_mid hS)).trans
            ((hFrQ1 rg (hub_saved_not_mid hS)).trans
              ((hub_fr_postMid hFrW rg hS).trans (hFrPreAll rg (hub_saved_not_all hS))))),
        fun j hj => by rw [hMemRet]; exact writeWords_in _ _ _ j (by simpa [hCallerEq] using hj),
        fun a hOutH hOutO => by
          have := H.hBufDisj
          rw [hMemRet, writeWords_out _ _ _ a (by simpa [hCallerEq] using hOutO), hMemQ2,
            hub_mem_out_write hOutH (by omega)
              (by rw [List.drop_succ_cons, List.drop_zero, packBits_length hw0]
                  rw [hCallerEq, List.length_cons] at hAFB
                  have := wordsFor_mono w (show innerAns.length ≤ innerAns.length + 1 + 1 by omega); omega),
            hMemQ1,
            hub_mem_out_write hOutH le_rfl
              (by rw [List.drop_succ_cons, List.drop_zero, packBits_length hw0, List.length_cons]
                  rw [hCallerEq, List.length_cons] at hAFB
                  have := wordsFor_mono w (show innerAns.length + 1 ≤ innerAns.length + 1 + 1 by omega); omega),
            hMemW, hCdT2, hRawEq,
            hub_mem_out_write hOutH (by omega)
              (by rw [packBits_length hw0, List.length_cons, List.length_cons]
                  rw [hCallerEq, List.length_cons] at hAFB; omega)]
          exact hMemOutPre a hOutH,
        hMemFitsRet, hqRet.trans (hqQ2.trans (hqQ1.trans hqW)),
        by have := H.hBufDisj; have := H.hBufPos; rw [hCallerEq, List.length_cons] at hAFB
           have hP := hub_tc_buf_step (hub_tc_buf_step (hub_tc_entry hubBuf1 hubBuf2 bufWords hTcP1 le_rfl (by omega)) hTcP2 le_rfl (by omega) (by omega) le_rfl)
             hTcP3 (by omega) le_rfl le_rfl (by omega)
           have hW' := hub_tc_midW hP (by simpa [hCdT1, hCdAL', hCdT2, hTcD, hRawEq, packBits_length hw0, List.length_cons] using hTcW)
             ⟨le_rfl, by omega⟩ le_rfl (by omega) (by omega) (by omega)
           have hQ := hub_tc_buf_step (hub_tc_buf_step hW' hTcQ1 (by omega) le_rfl le_rfl (by omega)) hTcQ2 le_rfl (by omega) (by omega) le_rfl
           simpa [hCallerEq] using hub_tc_exit hQ hTcRet (by omega) le_rfl,
        by simp only [List.length_cons, Nat.add_sub_cancel] at htQ1 htQ2; rw [hCallerEq] at hAT; omega,
        by simp only [List.length_cons, Nat.add_sub_cancel] at htQ1 htQ2; rw [hCallerEq]; omega⟩)

/-! ### Glue Register-Index Bounds (`RegSmall`) -/

/-- Register-index bound (`< 2 ^ 12`) satisfied by `sysReg 0..21`, `fR 0..2079`, and `fA 0..1`. -/
@[expose] def RegSmall {r : ℕ} (rg : Fin r) : Bool := decide (rg.val < 2 ^ 12)

theorem regSmall_sys {r_R r_A k : ℕ} (hk : k < 22) :
    RegSmall (sysReg (r_R := r_R) (r_A := r_A) k hk) = true :=
  decide_eq_true (by dsimp [sysReg]; omega)

theorem regSmall_cap {r_R r_A : ℕ} (cls : Fin 4) :
    RegSmall (capReg (r_R := r_R) (r_A := r_A) cls) = true := by
  rcases cls with ⟨_ | _ | _ | _ | _, h⟩ <;> first | omega | exact regSmall_sys (by decide)

theorem regSmall_fR {r_R r_A : ℕ} (i : Fin r_R) (hi : i.val < 4074) :
    RegSmall (fR (r_A := r_A) i) = true :=
  decide_eq_true (by dsimp [fR]; omega)

end PrimHubExec

end Computational.Proofs.WordRAM.Link.BankedChainLink
