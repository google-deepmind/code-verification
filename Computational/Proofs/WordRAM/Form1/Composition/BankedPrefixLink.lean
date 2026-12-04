/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker -- proof-setup: allow-public-import PrefixSessMPrimRAMWithin, SessionPrefixChainInLeafClasses, SessLeafMPrimBoundB, PrefixCtx appear in public definitions and theorems
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import AdvSub, AmbEnv, BankGeom, GlobalStateInv, InitBelow, rChain appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompExecCodecsRAM
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Mathlib.Tactic.Linarith

/-!
# Dynamic-Context Bank-`0..3` Prefix Prologues, Stage-2 `AdvSub`, & `#67` Witnesses (`BankedPrefixLink`, SC5)

Untrusted, proofs only (`Computational/Proofs/`, zero `Form1/Cli/` imports, `std3` axioms only).
Provides the bank-`0..3` dynamic-`PrefixCtx` linker infrastructure for `#67 COMP-SESS-1`
(`SessLeafMPrimBoundB`):

1. **§1. Dynamic Bank-`14` Slot Geometry (`prefixChainSlotWords`), `PrefixCtx` `768`-Bit Prefix
   Codec (`encode_prefixCtx_eq_take_768`), `PrefixSessMPrimRAMWithinSlack`, & Real-Hook Regime A
   (`w = 64, n = 2 ^ 20`) / Regime B (`w = 192, n = 2 ^ 130`) Witnesses:**
   * Sizes `prefixChainSlotWords w nIO := wordsFor w (2 * nIO + 4096) + 4` dynamically from `nIO`
     so `wordsFor w (nIO + nAns + 1) ≤ slotWords` holds across `sessionAnsSlack`'s `2 ^ 28`
     skipped-key bits while `32 * slotWords ≤ bankSz w` holds universally from
     `RAMWidthOK w (16 * sessionTimeH …) nIO`.
   * Proves `encode_prefixCtx_eq_take_768`: whenever `BitCodec.decode bs = some (ctx, rem)` for
     `ctx : PrefixCtx`, `768 ≤ bs.length` and `BitCodec.encode ctx = bs.take 768`, enabling
     direct `768`-bit `streamAppendCode` extraction into `ctxSlotAddr w slotWords`.
   * Defines `PrefixSessMPrimRAMWithinSlack` & `SessionPrefixChainInLeafClassesSlack` carrying
     `(T_exec, c_exec, W_mp)` with `T_exec + 600 * c_exec + 12 * W_mp + 20000 ≤ T_ki`, and proves
     real-hook Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`, no
     `n ≤ ramWireMax` cap) satisfiability and `4×`-headroom witnesses on `X25519Pt`.
2. **§2. Unified `MPrimHubEnv` & Dynamic Stage-1 Prologues (`l3AdvPrologue` & `l3CoinPrologue`).**
3. **§3. Bank-`0..3` Stage-2 Coroutine Block (`advSubOfPrefixStage2 : AdvSub … 0`).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond
  RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  RAMStep RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma instBitCodecBitVec instBitCodecBool
  instBitCodecIdentityKey instBitCodecProd instBitCodecPublicKey instBitCodecSum instBitCodecUnit
  instBitCodecVector linkOverhead packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost
  ramLinkFactor ramLoad ramProgramBits ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt specAnsAt supportAnsAt unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (ramTime)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup primSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAdviceBudget
  primAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes SessAdv stageOneAsProbComp)
open CryptoVerification.E2E.RAM (PrefixCtx SessPrimArgs SessionRAMFamily modelWireMin
  sessionWireMin)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA SessPrimBundle
  SessionGroupAndKemOK modelAddrBudget modelAdvKMPrimCap modelAdviceBudget modelSessMPrimCap
  modelTimeKi modelTimeSess mprimAnsBudget sessPrimAnsBudget sessionAdviceBudget sessionAnsSlack
  sessionCostSum sessionDescH sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax
  sessionTimeH simMPrimAdv)
open _root_.SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow lawfulBitCodec_bitVec
  lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt
  ramMPrimWordsAt sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompExecCodecsRAM (StraightSafe
  ramExec_of_straightExec straightExec straightExec_mem_of_noStore straightExec_pc
  straightExec_queries straightExec_reg_of_not_mem straightExec_time straightExec_touched_of_noMem
  straightStep1 writtenRegs)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (PrefixSessMPrimRAMWithin
  RAMPhaseHaltsStepAtTimed SessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (decode_prefixCtx_take_768
  encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_identityKey lawful_publicKey
  lawful_sessG_domain)
open Computational.Proofs.WordRAM.Session.AbstractBridge (slotMultiWireAnsFit)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW Classes WFits)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt binTreeAux
  binTreeAux_exec isQueryBoundP_evalRAMPhase_of_cfgBudget isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow ramExec ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_pass hubExec_stripFalse IsHubSavedReg isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap
  isHubSavedReg_regRetIdx regSmall_sys writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (AllGameQueriesShortAt BankGeom
  GlobalStateInv InitBelow InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC advQSaveSlot bankSz
  concatPackToACode_progSmallC copyWordsCode_progSmallC ctxSlotAddr foldSub
  globalStateInv_of_hubNext hrChain hubBuf1Addr hubBuf2Addr immCapC isHubSavedReg_of_isSavedAbove
  isSavedAbove_ne_fA isSavedAbove_ne_low_fR isSavedAbove_ne_sys_work isSavedMemAbove_not_hub
  primEnv_l2Adv primEnv_l2Coin
  progSmallC_append qRouter2Code_progSmallC rChain ramInstrBits_sum_le_of_progSmallC regAdvSaveOut
  regAdvSaveQLen regAdvSaveRet regSmall_fR_chain slotBase streamAppendCode_progSmallC
  wordShiftRight1PackCode_progSmallC zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AdvSub AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow PrimEnvQB ambEnv_l3Adv ambEnv_l3Coin compileAdvUnit_instrSum_le_chain
  foldSub_bind foldSub_pure isHubSavedReg_of_isSavedBelow isQueryBoundP_inr_step
  isSavedBelow_ne_cap isSavedBelow_ne_sys primEnvQB_l2Adv primEnvQB_l2Coin upGQSlot)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec
  RAMDataFits StreamAppendRegs capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredOne
  clsPredTwoSum concatPackToACode concatPackToACode_exec concatPackToACode_length copyWordsCode
  copyWordsCode_exec copyWordsCode_length copyWordsMem exec_const exec_copy exec_jump exec_store
  fA fA_injective fR fR_injective fR_ne_fA isProtectedCapReg linkRegs modeNumClasses
  not_isProtectedCapReg_fA not_isProtectedCapReg_fR packBits_length
  packBits_mem_lt packBits_nil queryDispatchLen ramDataFits_empty ramDataFits_ramLoad
  ramDataFits_ramStep regALen
  regAOut regAPtr regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1
  regTmp2 regTmp3 regW regZero streamAppendCode streamAppendCode_exec streamAppendCode_length
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr
  unpackWords_getElem unpackWords_length wordsFor_le_self wordsFor_mono wordsFor_zero
  writeWords_cons writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispBasePC advDispFuel advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux
  advQuerySitesAux adv_step_classify_at compileAdvBodyAux compileAdvBodyAux_length compileAdvUnit
  compileAdvUnit_progAllowed compileHaltStub compileHaltStubs compileHaltStubs_length
  compileQueryStub compileQueryStubsAux compileQueryStubsAux_length
  concatPackToACode_progAllowed le_two_pow_advDispFuel progAllowed_append progAllowed_cons
  progAllowed_nil ramCanonQueriesBufAt_of_det ramCanonQueriesBufAt_of_rand
  streamAppendCode_progAllowed unpackWords_writeWords_packBits zeroMemRange
  zeroWordsCode zeroWordsCode_exec zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (hubFlipTagEntryPC hubLiftInr2EntryPC
  hubPassEntryPC hubStripFalseEntryPC qRouter2Code qRouter2Code_exec qRouter2Code_length
  qRouter2Code_progAllowed regHubCaller shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff
  wordShiftRight1PackCode wordShiftRight1PackCode_exec wordShiftRight1PackCode_length
  wordShiftRight1PackCode_progAllowed)

/-! ## §1. Dynamic Bank-`14` Geometry, `PrefixCtx` `768`-Bit Codec, Slack Interface, & Witnesses -/

section GeometryAndWitnesses

/-- Dynamic Bank-`14` slot capacity (in `w`-bit words) sized for `nIO = sessionIOBound ℓ qep n`:
covers `wordsFor w (nIO + nAns + 1)`, `wordsFor w 768` (`PrefixCtx`), and `wordsFor w 512` (`rc`)
across all `w ∈ [64, 192]` and unbounded `n`, while fitting `32` slots comfortably inside
`bankSz w = 2 ^ (w - 4)` under `RAMWidthOK w (16 * sessionTimeH …) nIO`. -/
@[expose] def prefixChainSlotWords (w nIO : ℕ) : ℕ :=
  wordsFor w (2 * nIO + 4096) + 4

/-- `sessionStepTimeMax ℓ qep qInst n` dominates `3072 * (sessionIOBound ℓ qep n + 1)`. -/
theorem sessionStepTimeMax_ge_nIO (ℓ qep qInst n : ℕ) :
    3072 * (sessionIOBound ℓ qep n + 1) ≤ sessionStepTimeMax ℓ qep qInst n := by
  unfold sessionStepTimeMax ramTime
  have hQ : 3 * (sessionIOBound ℓ qep n + 1) ≤
      (qInst + 2 + 1) * (sessionIOBound ℓ qep n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h1024 : 3072 * (sessionIOBound ℓ qep n + 1) ≤
      1024 * ((qInst + 2 + 1) * (sessionIOBound ℓ qep n + 1)) := by
    calc 3072 * (sessionIOBound ℓ qep n + 1)
        = 1024 * (3 * (sessionIOBound ℓ qep n + 1)) := by ring
      _ ≤ 1024 * ((qInst + 2 + 1) * (sessionIOBound ℓ qep n + 1)) :=
          Nat.mul_le_mul_left 1024 hQ
  exact le_trans h1024 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

/-- Universal Bank-`14` geometry and slot-fit bounds derived directly from
`RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n)`. -/
theorem prefixChainBankGeom_of_widthOK {w ℓ qep qInst T_ki n : ℕ}
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n)) :
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let slotWords := prefixChainSlotWords w nIO
    BankGeom w slotWords ∧
    wordsFor w (nIO + nAns + 1) ≤ slotWords ∧
    wordsFor w 768 ≤ slotWords ∧
    wordsFor w 512 ≤ 2 * slotWords ∧
    1 + wordsFor w 512 ≤ 4 * bankSz w ∧
    Fits w (nIO + nAns + 1) := by
  intro nAns nIO slotWords
  obtain ⟨hw64, hw192⟩ := hWin
  have hTwoW : 2 ^ w = 16 * bankSz w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]
    congr 1; omega
  have hAddrLt : (16 * sessionTimeH ℓ qep qInst T_ki n + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hW
    exact lt_of_lt_of_le
      (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _)
      (Nat.pow_le_pow_right (by norm_num) hW)
  have hTH_lt_bank : sessionTimeH ℓ qep qInst T_ki n < bankSz w := by
    have h1 : 16 * sessionTimeH ℓ qep qInst T_ki n ≤
        (16 * sessionTimeH ℓ qep qInst T_ki n + nIO + 1) * (w + 1) := by
      have : 1 ≤ w + 1 := by omega
      nlinarith
    omega
  have hStepGe := sessionStepTimeMax_ge_nIO ℓ qep qInst n
  have hTH_ge : 24576 * (nIO + 1) ≤ sessionTimeH ℓ qep qInst T_ki n := by
    unfold sessionTimeH
    dsimp only
    have h8 : 24576 * (nIO + 1) ≤ 8 * sessionStepTimeMax ℓ qep qInst n := by
      dsimp only [nIO] at hStepGe ⊢; omega
    exact le_trans h8
      (le_trans (Nat.le_add_left _ T_ki)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hnIO_ge : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hWF_le : wordsFor w (2 * nIO + 4096) ≤ 2 * nIO + 4096 :=
    wordsFor_le_self w (2 * nIO + 4096)
  have h32Slot : 32 * slotWords ≤ bankSz w := by
    dsimp only [slotWords, prefixChainSlotWords]
    omega
  have hGeom : BankGeom w slotWords :=
    { hw_lo := hw64
      hw_hi := hw192
      hSlot_lo := by dsimp [slotWords, prefixChainSlotWords]; omega
      hSlot_fit := h32Slot }
  have hnAns_le : nAns ≤ nIO := by
    dsimp only [nAns, nIO]; unfold sessionIOBound; omega
  have hSlotTot : wordsFor w (nIO + nAns + 1) ≤ slotWords := by
    dsimp only [slotWords, prefixChainSlotWords]
    exact le_trans (wordsFor_mono w (by omega : nIO + nAns + 1 ≤ 2 * nIO + 4096)) (by omega)
  have hSlot768 : wordsFor w 768 ≤ slotWords := by
    dsimp only [slotWords, prefixChainSlotWords]
    exact le_trans (wordsFor_mono w (by omega : 768 ≤ 2 * nIO + 4096)) (by omega)
  have hSlot512 : wordsFor w 512 ≤ 2 * slotWords := by
    have := wordsFor_mono w (by decide : 512 ≤ 768)
    omega
  have hBank512 : 1 + wordsFor w 512 ≤ 4 * bankSz w := by
    have := wordsFor_le_self w 512
    omega
  have hFitTot : Fits w (nIO + nAns + 1) := by
    unfold Fits
    omega
  exact ⟨hGeom, hSlotTot, hSlot768, hSlot512, hBank512, hFitTot⟩

private theorem testBit_bitsToNat : ∀ (bs : List Bool) (i : ℕ) (hi : i < bs.length), (bitsToNat bs).testBit i = bs[i]
  | [], _, hi => by simp at hi
  | b :: _, 0, _ => by cases b <;> simp [bitsToNat]
  | b :: tl, i + 1, hi => by
      have hi' : i < tl.length := by simp at hi; omega
      have hDiv : ((if b then 1 else 0) + 2 * bitsToNat tl) / 2 = bitsToNat tl := by cases b <;> (simp; try omega)
      rw [Nat.testBit_succ]; change (((if b then 1 else 0) + 2 * bitsToNat tl) / 2).testBit i = tl[i]'hi'
      rw [hDiv]; exact testBit_bitsToNat tl i hi'

private theorem encode_of_decode_bitVec (m : ℕ) {bs rem : List Bool} {v : BitVec m}
    (h : BitCodec.decode (α := BitVec m) bs = some (v, rem)) :
    BitCodec.encode v = bs.take m ∧ rem = bs.drop m := by
  unfold BitCodec.decode instBitCodecBitVec at h; dsimp only at h
  split at h
  · simp at h
  · rename_i hlt; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hsLen : (bs.take m).length = m := List.length_take_of_le (Nat.le_of_not_lt hlt)
    refine ⟨?_, rfl⟩
    change (List.ofFn fun i : Fin m => (BitVec.ofNat m (bitsToNat (bs.take m))).getLsbD i.val) = bs.take m
    apply List.ext_getElem (by simp [hsLen]) fun i hi1 _ => by
      have hiM : i < m := by simpa using hi1
      simp only [List.getElem_ofFn, BitVec.getLsbD_ofNat, hiM, decide_true, Bool.true_and]
      exact testBit_bitsToNat (bs.take m) i (by omega)

private theorem encode_of_decode_vector_bitVec8 :
    ∀ (m : ℕ) {bs rem : List Bool} {v : List.Vector (BitVec 8) m},
      instBitCodecVector.decodeVector (α := BitVec 8) m bs = some (v, rem) →
      BitCodec.encode v = bs.take (8 * m) ∧ rem = bs.drop (8 * m)
  | 0, bs, _, _, h => by
      simp only [instBitCodecVector.decodeVector, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  | m + 1, bs, _, _, h => by
      simp only [instBitCodecVector.decodeVector] at h
      rcases hx : BitCodec.decode (α := BitVec 8) bs with _ | ⟨x, r1⟩
      · simp [hx] at h
      rw [hx] at h; dsimp only [Bind.bind, Option.bind] at h
      rcases hxs : instBitCodecVector.decodeVector (α := BitVec 8) m r1 with _ | ⟨xs, r2⟩
      · simp [hxs] at h
      rw [hxs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      obtain ⟨hEx, rfl⟩ := encode_of_decode_bitVec 8 hx
      obtain ⟨hExs, rfl⟩ := encode_of_decode_vector_bitVec8 m hxs
      have hMul : 8 * (m + 1) = 8 + 8 * m := by omega
      refine ⟨?_, by rw [List.drop_drop, hMul, Nat.add_comm 8]⟩
      change (x ::ᵥ xs).toList.flatMap BitCodec.encode = bs.take (8 * (m + 1))
      rw [List.Vector.toList_cons, List.flatMap_cons, hEx, hMul, List.take_add]
      exact congrArg (bs.take 8 ++ ·) hExs

private theorem encode_of_decode_identityKey {bs rem : List Bool} {ik : IdentityKey}
    (h : BitCodec.decode (α := IdentityKey) bs = some (ik, rem)) :
    BitCodec.encode ik = bs.take 256 ∧ rem = bs.drop 256 := by
  simp only [BitCodec.decode, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨_, _⟩, ⟨⟨_, _⟩, hv, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩ := h
  exact encode_of_decode_vector_bitVec8 32 hv

private theorem encode_of_decode_prod {α β : Type} [BitCodec α] [BitCodec β] {n m : ℕ}
    (hα : ∀ {bs rem : List Bool} {a : α}, BitCodec.decode bs = some (a, rem) → BitCodec.encode a = bs.take n ∧ rem = bs.drop n)
    (hβ : ∀ {bs rem : List Bool} {b : β}, BitCodec.decode bs = some (b, rem) → BitCodec.encode b = bs.take m ∧ rem = bs.drop m)
    {bs rem : List Bool} {p : α × β} (h : BitCodec.decode bs = some (p, rem)) :
    BitCodec.encode p = bs.take (n + m) ∧ rem = bs.drop (n + m) := by
  unfold BitCodec.decode instBitCodecProd at h; dsimp only at h
  rcases h1 : BitCodec.decode (α := α) bs with _ | ⟨a, r1⟩
  · simp [h1] at h
  rw [h1] at h; dsimp only [Bind.bind, Option.bind] at h
  rcases h2 : BitCodec.decode (α := β) r1 with _ | ⟨b, r2⟩
  · simp [h2] at h
  rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  obtain ⟨hEa, rfl⟩ := hα h1; obtain ⟨hEb, rfl⟩ := hβ h2
  exact ⟨by change BitCodec.encode a ++ BitCodec.encode b = bs.take (n + m); rw [hEa, hEb, List.take_add],
    by rw [List.drop_drop]⟩

/-- Any bitstring `bs` that decodes to `(ctx : PrefixCtx, rem)` has length `≥ 768` and its
`768`-bit prefix `bs.take 768` is bit-for-bit identical to `BitCodec.encode ctx`. -/
theorem encode_prefixCtx_eq_take_768 {bs rem : List Bool} {ctx : PrefixCtx}
    (h : BitCodec.decode (α := PrefixCtx) bs = some (ctx, rem)) :
    768 ≤ bs.length ∧ BitCodec.encode ctx = bs.take 768 :=
  ⟨(decode_prefixCtx_take_768 h).1,
   (encode_of_decode_prod encode_of_decode_identityKey
      (encode_of_decode_prod encode_of_decode_identityKey (encode_of_decode_bitVec 256)) h).1⟩

/-- Step-inductive halting certificate extending `ramRunHaltsStepAtTimed` with cumulative
`false :: _` (`MPrimGA`) `.query` I/O words `wAcc` (`c'.time - c.time - 1`), so Stage 1 + Stage 2
share a single `12 * W_mp` word budget (`w₁ + W₂ ≤ W_mp`) alongside `t₁ + T₂ ≤ T_exec` and
`q₁ + c₂ ≤ c_exec`. -/
@[expose] def ramRunHaltsTimedWords {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop) :
    ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _ => False
  | fuel + 1, wAcc, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' =>
            let dw :=
              match p[c.pc]? with
              | some (.query ptr len _ _) =>
                  if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? =
                      some false then
                    c'.time - c.time - 1
                  else 0
              | _ => 0
            ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel (wAcc + dw) c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩ c'.time c'.queries wAcc

/-- Phase-level counterpart of `ramRunHaltsTimedWords` starting at `wAcc = 0`. -/
@[expose] def RAMPhaseHaltsTimedWords {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHaltsTimedWords spec w p T Q S ansBudget memOK post T 0 c₀

theorem ramRunHaltsTimedWords_to_ramRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {p : RAMProgram r} {maxTime Q S : ℕ}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel wAcc c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK
        (fun out snap => ∃ t₁ q₁ w₁, post out snap t₁ q₁ w₁) fuel c
  | 0, _, _, hf => False.elim hf
  | fuel + 1, _, c, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsTimedWords_to_ramRunHaltsAt spec h
        | halt out c' =>
            obtain ⟨ht', hq', htc', hm', hp⟩ := h
            exact ⟨ht', hq', htc', hm', c'.time, c'.queries, _, hp⟩⟩

/-- **Slack-aware 2-stage native prefix predicate (`PrefixSessMPrimRAMWithinSlack`):**
refines `PrefixSessMPrimRAMWithin` (`ModelSessLeafLink.lean:1409`) by retaining the native
execution step/call/word budgets `(T_exec, c_exec, W_mp)` satisfying
`T_exec + 600 * c_exec + 12 * W_mp + 20000 ≤ T_ki` and `c_exec ≤ c_pref`, analogous to
`KeyIndMPrimRAMWithinWords` in `Composition/AbstractBridge.lean`. -/
@[expose] def PrefixSessMPrimRAMWithinSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (w n_sess nAns T_ki D_B q_sm c_pref : ℕ) {St : Type}
    (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ) : Prop :=
  (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) q_sm) ∧
  (∀ o ∈ support oa_ram, AllGameQueriesFit n_sess (A_sm_ram o)) ∧
  ∃ (r T_exec c_exec W_mp : ℕ) (p₁ p₂ : RAMProgram r) (encSt : St → RAMSnapshot r) (Sp : ℕ),
    ramProgramBits p₁ + ramProgramBits p₂ + 769 ≤ D_B ∧
    T_exec + 600 * c_exec + 12 * W_mp + 20000 ≤ T_ki ∧
    c_exec ≤ c_pref ∧
    RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r) [] ∧
    RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ,
          t₁ + T₂ ≤ T_exec ∧
          q₁ + c₂ ≤ c_exec ∧
          w₁ + W₂ ≤ W_mp ∧
          RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
            snap₁ [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            snap₁ [])
      (RAMSnapshot.empty r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false)
      p₁ T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (RAMSnapshot.empty r) [] ∧
    (∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref) ∧
    (∃ (ctx₀ : PrefixCtx)
        (g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × St))
        (g₂ : PrefixCtx × St → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool),
      IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0 ∧
      (∀ o ∈ support g₁, IsQueryBoundP (g₂ o) (fun q => q matches .inr (.inr _)) q_sm) ∧
      IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inl _)) c_pref ∧
      eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        ((fun p : List Bool × RAMSnapshot r => (decodeOrDefault ctx₀ p.1, p.2)) <$>
          evalRAMPhase w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r) [])
        (Prod.map id encSt <$> g₁) ∧
      stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) =ᵈ oa_ram ∧
      (∀ o ∈ support g₁,
        eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          (Prod.fst <$> evalRAMPhase w RAMMacros.none p₂ T_exec (encSt o.2) [] >>=
            fun out => pure (decodeOrDefault false out))
          (g₂ o)) ∧
      (∀ o ∈ support oa_ram,
        eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
          (A_sm_ram o) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o))))

/-- Slack-aware counterpart of `SessionPrefixChainInLeafClasses` (`ModelSessLeafLink.lean:1538`). -/
@[expose] def SessionPrefixChainInLeafClassesSlack {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ)
    (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_ki D_B c_pref : ℕ),
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
    Fits w D_B →
    ∀ {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
      PrefixSessMPrimRAMWithinSlack ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
        w nIO nAns T_ki D_B q c_pref oa_ram A_sm_ram →
      let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let T_H := sessionTimeH ℓ qep qInst T_ki n
      let D_H := sessionDescH D_sess D_B
      let c_H := c_pref + sessionPrimCap ℓ qep qInst
      SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
        (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H)
        (fun o => (D w nIO hWin C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep q).toMaps
          P_args w q qep)
        A_sm_ram ∧
      ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
        SessionRAMLinkWAbs ℓ w nIO WF (D w nIO hWin) Kc ∧
        slotMultiWireAnsFit ℓ (WF C qep q).slot ∧
        ∀ X, (Kc C qep q).slot X →
          ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ nIO) X₀

/-! ### Real-Hook Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

/-- Canonical zero `PrefixCtx` (`768` zero bits). -/
def witZeroPrefixCtx : PrefixCtx :=
  let pk0 : PublicKey := ⟨List.Vector.replicate 32 0⟩
  let ik0 : IdentityKey := ⟨pk0⟩
  (ik0, ik0, 0)

private theorem encode_zero_bitVec (m : ℕ) :
    BitCodec.encode (0 : BitVec m) = List.replicate m false := by
  change (List.ofFn fun i : Fin m => (0 : BitVec m).getLsbD i.val) = List.replicate m false
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp

private theorem flatMap_replicate_zero_bv8 :
    ∀ k : ℕ, (List.replicate k (0 : BitVec 8)).flatMap BitCodec.encode = List.replicate (8 * k) false
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ, List.flatMap_cons, encode_zero_bitVec 8,
        flatMap_replicate_zero_bv8 k, ← List.replicate_add]
      exact congrArg (List.replicate · false) (by omega)

theorem encode_witZeroPrefixCtx :
    BitCodec.encode witZeroPrefixCtx = List.replicate 768 false := by
  have hPk0 : BitCodec.encode (⟨List.Vector.replicate 32 (0 : BitVec 8)⟩ : PublicKey) =
      List.replicate 256 false :=
    flatMap_replicate_zero_bv8 32
  change BitCodec.encode (⟨List.Vector.replicate 32 (0 : BitVec 8)⟩ : PublicKey) ++
    (BitCodec.encode (⟨List.Vector.replicate 32 (0 : BitVec 8)⟩ : PublicKey) ++
      BitCodec.encode (0 : BitVec 256)) = List.replicate 768 false
  rw [hPk0, encode_zero_bitVec 256, ← List.replicate_add, ← List.replicate_add]

theorem decode_replicate_768_false :
    BitCodec.decode (α := PrefixCtx) (List.replicate 768 false) = some (witZeroPrefixCtx, []) := by
  have hLaw : LawfulBitCodec PrefixCtx :=
    lawfulBitCodec_prod lawful_identityKey
      (lawfulBitCodec_prod lawful_identityKey (lawfulBitCodec_bitVec 256))
  have h := hLaw witZeroPrefixCtx []
  rwa [encode_witZeroPrefixCtx, List.append_nil] at h

/-- `2`-instruction native Stage-1 witness program outputting `768` zero bits (`witZeroPrefixCtx`). -/
def witPrefProg1 : RAMProgram 2 :=
  [ .const ⟨1, by decide⟩ 768,
    .halt ⟨0, by decide⟩ ⟨1, by decide⟩ ]

/-- `3`-instruction native Stage-2 witness program outputting `1` zero bit (`false`). -/
def witPrefProg2 : RAMProgram 2 :=
  [ .const ⟨0, by decide⟩ 0,
    .const ⟨1, by decide⟩ 1,
    .halt ⟨0, by decide⟩ ⟨1, by decide⟩ ]

private theorem unpackWords_zero_mem (w addr len : ℕ) (hw : 0 < w) :
    unpackWords w (fun _ => 0) addr len = List.replicate len false := by
  apply List.ext_getElem
  · rw [unpackWords_length hw, List.length_replicate]
  · intro i hi1 _
    rw [unpackWords_length hw] at hi1
    rw [unpackWords_getElem hw (fun _ => 0) addr len i hi1, List.getElem_replicate]
    simp

private theorem ramMPrimWordsAt_of_noQuery {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T W_mp : ℕ) (ansB : spec.Domain → ℕ)
    (hNoQ : ∀ (pc : ℕ) (ptr len out outLen : Fin r),
      p[pc]? ≠ some (RAMInstr.query ptr len out outLen)) :
    ∀ fuel c, ramMPrimWordsAt spec w p T ansB fuel W_mp c
  | 0, _ => trivial
  | fuel + 1, c => fun st _ => by
      cases st with
      | halt _ _ => trivial
      | fault => trivial
      | next c' =>
          dsimp only [ramMPrimWordsAt]
          cases hp : p[c.pc]? with
          | none => exact ramMPrimWordsAt_of_noQuery spec w p T W_mp ansB hNoQ fuel c'
          | some ins =>
              cases ins with
              | query ptr len out outLen => exact absurd hp (hNoQ c.pc ptr len out outLen)
              | _ => exact ramMPrimWordsAt_of_noQuery spec w p T W_mp ansB hNoQ fuel c'

private theorem ramCanonQueriesWhere_of_noQuery_local {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r) (T : ℕ)
    (ansB : spec.Domain → ℕ)
    (hNoQ : ∀ (pc : ℕ) (ptr len out outLen : Fin r),
      p[pc]? ≠ some (RAMInstr.query ptr len out outLen)) :
    ∀ fuel c, ramCanonQueriesWhere spec w qBufOK p T ansB fuel c
  | 0, _ => trivial
  | fuel + 1, c => by
      unfold ramCanonQueriesWhere
      cases hp : p[c.pc]? with
      | none =>
          refine ⟨trivial, fun st _ => ?_⟩
          cases st with
          | next c' =>
              exact ramCanonQueriesWhere_of_noQuery_local spec w qBufOK p T ansB hNoQ fuel c'
          | _ => trivial
      | some ins =>
          cases ins with
          | query ptr len out outLen => exact absurd hp (hNoQ c.pc ptr len out outLen)
          | _ =>
              refine ⟨trivial, fun st _ => ?_⟩
              cases st with
              | next c' =>
                  exact ramCanonQueriesWhere_of_noQuery_local spec w qBufOK p T ansB hNoQ fuel c'
              | _ => trivial

private theorem isQueryBoundP_mono_pred_local {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q] {n : ℕ}
    (hImp : ∀ i, P i → Q i) (hQ : IsQueryBoundP X Q n) :
    IsQueryBoundP X P n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind i mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hQ ⊢
      refine ⟨hQ.1.imp_left fun hNot hp => hNot (hImp i hp), fun u => ?_⟩
      by_cases hp : P i
      · have hq : Q i := hImp i hp
        simpa [hp, hq] using ih u (by simpa [hq] using hQ.2 u)
      · by_cases hq : Q i
        · have hu := ih u (by simpa [hq] using hQ.2 u)
          simpa [hp] using isQueryBoundP_mono_nat hu (Nat.sub_le n 1)
        · simpa [hp, hq] using ih u (by simpa [hq] using hQ.2 u)

private theorem isQueryBoundP_evalRAMPhase_of_noQuery {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r)
    (P : (unifSpec + spec).Domain → Prop) [DecidablePred P]
    (hNoU : ∀ u, ¬ P (.inl u))
    (hNoQ : ∀ (pc : ℕ) (ptr len out outLen : Fin r),
      p[pc]? ≠ some (RAMInstr.query ptr len out outLen))
    (maxTime : ℕ) (snap : RAMSnapshot r) (bs : List Bool) :
    IsQueryBoundP (evalRAMPhase (spec := spec) w RAMMacros.none p maxTime snap bs) P 0 := by
  have hB : CfgQueryBudget spec w p maxTime (fun q => decide (P (.inr q))) (fun _ => True)
      (fun _ => 0) :=
    { inv_next := fun _ _ => trivial
      budget_mono := fun _ _ => le_rfl
      query_dec := fun _ hp => absurd hp (hNoQ _ _ _ _ _) }
  have hCfg := isQueryBoundP_evalRAMPhase_of_cfgBudget (cap := 0) hB
    (fun _ _ => ⟨trivial, le_rfl⟩) (snap := snap) (bs := bs)
  refine isQueryBoundP_mono_pred_local (fun q hq => ?_) hCfg
  rcases q with u | sq
  · exact absurd hq (hNoU u)
  · simp [liftPred, hq]

private theorem ramRunHaltsTimedWords_to_stepAtTimed {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop}
    {post' : List Bool → RAMSnapshot r → ℕ → ℕ → Prop}
    (hImp : ∀ out sn t₁ q₁ w₁, post out sn t₁ q₁ w₁ → post' out sn t₁ q₁) :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      ramRunHaltsTimedWords spec w p maxTime Q S ansBudget memOK post fuel wAcc c →
      ModelSessLeafLink.ramRunHaltsStepAtTimed spec w p maxTime Q S ansBudget memOK post' fuel c
  | 0, _, _, hf => False.elim hf
  | fuel + 1, _, c, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' => exact ramRunHaltsTimedWords_to_stepAtTimed spec hImp h
        | halt out c' => obtain ⟨ht', hq', htc', hm', hp⟩ := h; exact ⟨ht', hq', htc', hm', hImp _ _ _ _ _ hp⟩⟩

/-- Constructive inhabitedness and `4×` headroom witness for `PrefixSessMPrimRAMWithinSlack`
(and `PrefixSessMPrimRAMWithin`) at arbitrary `(w, n_sess, nAns, T_ki, D_B, q_sm, c_pref)` with
`64 ≤ w`, `80040 ≤ T_ki`, and `16384 ≤ D_B`. -/
theorem prefixSessMPrimRAMWithinSlack_witness {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    {w n_sess nAns T_ki D_B q_sm c_pref : ℕ}
    (hw64 : 64 ≤ w) (hTKi : 4 * 20010 ≤ T_ki) (hDB : 4 * 4096 ≤ D_B) :
    ∃ (oa_ram : ProbComp (PrefixCtx × RAMSnapshot 2))
      (A_sm_ram : PrefixCtx × RAMSnapshot 2 → SessAdv ℓ),
      4 * (ramProgramBits witPrefProg1 + ramProgramBits witPrefProg2 + 769) ≤ D_B ∧
      PrefixSessMPrimRAMWithinSlack ℓ MP w n_sess nAns T_ki D_B q_sm c_pref oa_ram A_sm_ram ∧
      PrefixSessMPrimRAMWithin ℓ MP w n_sess nAns T_ki D_B q_sm c_pref oa_ram A_sm_ram := by
  have hw0 : 0 < w := by omega
  have hPow60 : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have f0 : Fits w 0 := Nat.two_pow_pos w
  have f1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) hPow64
  have hBits : ramProgramBits witPrefProg1 + ramProgramBits witPrefProg2 + 769 ≤ 4096 := by
    have hb1 : (witPrefProg1.map ramInstrBits).sum ≤ 500 * 2 :=
      ramInstrBits_sum_le_of_progSmallC (by simp [witPrefProg1, ProgSmallC, InstrSmallC, RegSmall, immCapC])
    have hb2 : (witPrefProg2.map ramInstrBits).sum ≤ 500 * 3 :=
      ramInstrBits_sum_le_of_progSmallC (by simp [witPrefProg2, ProgSmallC, InstrSmallC, RegSmall, immCapC])
    have hn2 : MainSecurity.natFieldBits 2 ≤ 8 := natFieldBits_le_of_lt_pow (by decide : 2 < 2 ^ 3)
    have hn3 : MainSecurity.natFieldBits 3 ≤ 8 := natFieldBits_le_of_lt_pow (by decide : 3 < 2 ^ 3)
    have hl1 : witPrefProg1.length = 2 := rfl; have hl2 : witPrefProg2.length = 3 := rfl
    calc ramProgramBits witPrefProg1 + ramProgramBits witPrefProg2 + 769
        = (MainSecurity.natFieldBits 2 + MainSecurity.natFieldBits 2 + (witPrefProg1.map ramInstrBits).sum) +
          (MainSecurity.natFieldBits 2 + MainSecurity.natFieldBits 3 + (witPrefProg2.map ramInstrBits).sum) + 769 := by
            simp only [ramProgramBits, hl1, hl2]
      _ ≤ (8 + 8 + 500 * 2) + (8 + 8 + 500 * 3) + 769 := by gcongr
      _ ≤ 4096 := by decide
  have hNoQ1 : ∀ (pc : ℕ) ptr len out outLen, witPrefProg1[pc]? ≠ some (RAMInstr.query ptr len out outLen) :=
    fun pc _ _ _ _ => by rcases pc with _ | _ | pc <;> simp [witPrefProg1]
  have hNoQ2 : ∀ (pc : ℕ) ptr len out outLen, witPrefProg2[pc]? ≠ some (RAMInstr.query ptr len out outLen) :=
    fun pc _ _ _ _ => by rcases pc with _ | _ | _ | pc <;> simp [witPrefProg2]
  have hWW0 : writeWords (fun _ : ℕ => 0) 0 [0] = (fun _ => 0) :=
    funext fun a => by
      by_cases ha : a = 0
      · subst ha; rfl
      · exact writeWords_out _ 0 [0] a (by simp; omega)
  let c1_0 : RAMCfg 2 := ⟨0, ⟨fun _ => 0, fun _ => 0⟩, 0, 0, Finset.range 1⟩
  have hLoad1 : ramLoad w (RAMSnapshot.empty 2) ([] : List Bool) = some c1_0 := by
    simp [ramLoad, RAMSnapshot.empty, RAMData.zero, packBits_nil, f0, f1, hWW0, c1_0]
  let c1_1 : RAMCfg 2 := ⟨1, c1_0.data.set ⟨1, by decide⟩ 768, 1, 0, Finset.range 1⟩
  let tc1 : Finset ℕ := Finset.range 1 ∪ Finset.Ico 0 (wordsFor w 768)
  let snap₁ : RAMSnapshot 2 := ⟨c1_1.data, tc1⟩
  have hWF768 : wordsFor w 768 ≤ 12 := by
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have hStep1_0 : ∀ T ≥ 20, ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T witPrefProg1 c1_0 = pure (.next c1_1) :=
    fun T hT => by
      have f768 : Fits w 768 := lt_of_lt_of_le (by decide : 768 < 2 ^ 64) hPow64
      simp [ramStepWithin, ramStep, c1_0, c1_1, witPrefProg1, ramInstrPreCost, f768, show 1 ≤ T by omega]
  let c1_end : RAMCfg 2 := { c1_1 with time := 1 + 1 + wordsFor w 768, touched := tc1 }
  have hStep1_1 : ∀ T ≥ 20, ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T witPrefProg1 c1_1 =
      pure (.halt (List.replicate 768 false) c1_end) := fun T hT => by
    have fW : Fits w (wordsFor w 768) := by unfold Fits; omega
    unfold ramStepWithin ramStep
    have hpc1 : c1_1.pc = 1 := rfl; have hT1 : c1_1.time = 1 := rfl
    have hR0 : c1_1.data.regs ⟨0, by decide⟩ = 0 := rfl; have hR1 : c1_1.data.regs ⟨1, by decide⟩ = 768 := rfl
    have hM0 : c1_1.data.mem = (fun _ => 0) := rfl
    simp only [hpc1, hT1, witPrefProg1, List.getElem?_cons_succ, List.getElem?_cons_zero, ramInstrPreCost, hR0, hR1, hM0,
      Nat.zero_add, ← Nat.add_assoc, show 1 + 1 + wordsFor w 768 ≤ T by omega, fW, ↓reduceIte, unpackWords_zero_mem w 0 768 hw0, pure_bind]; rfl
  have hEval1 : ∀ T ≥ 20, evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg1 T
      (RAMSnapshot.empty 2) [] = pure (List.replicate 768 false, snap₁) := fun T hT => by
    unfold evalRAMPhase ramRunPhase; rw [hLoad1]; dsimp only
    have hRun : ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg1 T T c1_0 =
        pure (some (List.replicate 768 false, c1_end)) := by
      have hStep2 : ∀ f, ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg1 T (f + 1 + 1) c1_0 =
          pure (some (List.replicate 768 false, c1_end)) := fun f => by
        unfold ramRunWithin; rw [hStep1_0 T hT, pure_bind]; dsimp only; unfold ramRunWithin; rw [hStep1_1 T hT, pure_bind]
      have hEq : (T - 2) + 1 + 1 = T := by omega
      exact hEq ▸ hStep2 (T - 2)
    rw [hRun, pure_bind]
  have hEval2 : ∀ (s : RAMSnapshot 2), s.data.mem = (fun _ => 0) → (∀ a ∈ s.touched, a < 16) → ∀ T ≥ 5,
      (∃ c2_0, ramLoad w s ([] : List Bool) = some c2_0 ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg2 T (q_sm + 0) 20
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
          (fun out₂ _ => ∃ bOut rem, BitCodec.decode (α := Bool) out₂ = some (bOut, rem)) T c2_0) ∧
      (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg2 T s [] >>=
        fun out => pure (decodeOrDefault false out)) = pure false := fun s hsMem hsTc T hT => by
    let c2_0 : RAMCfg 2 := ⟨0, ⟨s.data.regs, fun _ => 0⟩, 0, 0, s.touched ∪ Finset.range 1⟩
    have hL2 : ramLoad w s ([] : List Bool) = some c2_0 := by
      simp only [ramLoad, hsMem, List.length_nil, Nat.zero_add, packBits_nil, f0, f1, and_self, ↓reduceIte, hWW0]; rfl
    let c2_1 : RAMCfg 2 := ⟨1, c2_0.data.set ⟨0, by decide⟩ 0, 1, 0, c2_0.touched⟩
    let c2_2 : RAMCfg 2 := ⟨2, c2_1.data.set ⟨1, by decide⟩ 1, 2, 0, c2_0.touched⟩
    let c2_end : RAMCfg 2 := { c2_2 with time := 4, touched := c2_0.touched ∪ Finset.Ico 0 1 }
    have hWF1 : wordsFor w 1 = 1 := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have hS0 : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T witPrefProg2 c2_0 = pure (.next c2_1) := by
      simp [ramStepWithin, ramStep, c2_0, c2_1, witPrefProg2, ramInstrPreCost, f0, show 1 ≤ T by omega]
    have hS1 : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T witPrefProg2 c2_1 = pure (.next c2_2) := by
      simp [ramStepWithin, ramStep, c2_1, c2_2, witPrefProg2, ramInstrPreCost, f1, show 2 ≤ T by omega]
    have hS2 : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T witPrefProg2 c2_2 = pure (.halt [false] c2_end) := by
      unfold ramStepWithin ramStep
      have hpc2 : c2_2.pc = 2 := rfl; have hT2 : c2_2.time = 2 := rfl
      have hR0 : c2_2.data.regs ⟨0, by decide⟩ = 0 := rfl; have hR1 : c2_2.data.regs ⟨1, by decide⟩ = 1 := rfl
      have hM0 : c2_2.data.mem = (fun _ => 0) := rfl
      simp only [hpc2, hT2, witPrefProg2, List.getElem?_cons_succ, List.getElem?_cons_zero, ramInstrPreCost, hR0, hR1, hM0,
        hWF1, Nat.zero_add, show 2 + (1 + 1) ≤ T by omega, f1, ↓reduceIte, unpackWords_zero_mem w 0 1 hw0, pure_bind]; rfl
    have hTcBound : ∀ a ∈ c2_0.touched ∪ Finset.Ico 0 1, a < 16 := fun a ha => by
      simp only [c2_0, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ha
      rcases ha with (hs | _) | _ <;> [exact hsTc a hs; omega; omega]
    have hCard20 : (c2_0.touched ∪ Finset.Ico 0 1).card ≤ 20 :=
      le_trans (Finset.card_le_card fun a ha => Finset.mem_range.2 (hTcBound a ha)) (by simp)
    have hTc0_2 : c2_0.touched.card ≤ 20 := le_trans (Finset.card_le_card Finset.subset_union_left) hCard20
    have hMemOK2_0 : ∀ a ∈ c2_0.touched, a < 4 * 2 ^ (w - 4) := fun a ha =>
      lt_of_lt_of_le (hTcBound a (Finset.mem_union_left _ ha)) (by omega)
    have hHalts2 : ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg2 T (q_sm + 0) 20
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
        (fun out₂ _ => ∃ bOut rem, BitCodec.decode (α := Bool) out₂ = some (bOut, rem)) T c2_0 := by
      have hF : ∀ f, ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg2 T (q_sm + 0) 20
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
          (fun out₂ _ => ∃ bOut rem, BitCodec.decode (α := Bool) out₂ = some (bOut, rem)) (f + 1 + 1 + 1) c2_0 := fun f => by
        refine ⟨Nat.zero_le _, Nat.zero_le _, hTc0_2, hMemOK2_0, trivial, fun st hst => ?_⟩
        rw [hS0] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst
        refine ⟨by dsimp [c2_1]; omega, Nat.zero_le _, hTc0_2, hMemOK2_0, trivial, fun st hst => ?_⟩
        rw [hS1] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst
        refine ⟨by dsimp [c2_2]; omega, Nat.zero_le _, hTc0_2, hMemOK2_0, trivial, fun st hst => ?_⟩
        rw [hS2] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst
        exact ⟨by dsimp [c2_end]; omega, Nat.zero_le _, hCard20, fun a ha => lt_of_lt_of_le (hTcBound a ha) (by omega), ⟨false, [], rfl⟩⟩
      have hEq : (T - 3) + 1 + 1 + 1 = T := by omega
      exact hEq ▸ hF (T - 3)
    have hRun2 : ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg2 T T c2_0 = pure (some ([false], c2_end)) := by
      have hF : ∀ f, ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg2 T (f + 1 + 1 + 1) c2_0 =
          pure (some ([false], c2_end)) := fun f => by
        unfold ramRunWithin; rw [hS0, pure_bind]; dsimp only; unfold ramRunWithin; rw [hS1, pure_bind]; dsimp only
        unfold ramRunWithin; rw [hS2, pure_bind]
      have hEq : (T - 3) + 1 + 1 + 1 = T := by omega
      exact hEq ▸ hF (T - 3)
    refine ⟨⟨c2_0, hL2, hHalts2⟩, ?_⟩; unfold evalRAMPhase ramRunPhase; rw [hL2]; dsimp only; rw [hRun2, pure_bind]; rfl
  have hSnap1Tc : ∀ a ∈ snap₁.touched, a < 16 := fun a ha => by
    simp only [snap₁, tc1, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ha; rcases ha with _ | ⟨_, _⟩ <;> omega
  have hCardSnap1 : snap₁.touched.card ≤ 20 :=
    le_trans (Finset.card_le_card fun a ha => Finset.mem_range.2 (hSnap1Tc a ha)) (by simp)
  let oa_ram : ProbComp (PrefixCtx × RAMSnapshot 2) := pure (witZeroPrefixCtx, snap₁)
  let A_sm_ram : PrefixCtx × RAMSnapshot 2 → SessAdv ℓ := fun _ => (pure false : OracleComp (unifSpec + SessGA ℓ) Bool)
  let g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × RAMSnapshot 2) := pure (witZeroPrefixCtx, snap₁)
  let g₂ : PrefixCtx × RAMSnapshot 2 → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool := fun _ => pure false
  let ansB := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hHaltsTimed : ∀ T Q, 20 ≤ T →
      RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg1 T Q 20 ansB
        (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
        (fun out s₁ t₁ q₁ w₁ =>
          (∃ ctx rem, BitCodec.decode (α := PrefixCtx) out = some (ctx, rem)) ∧
          ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T ∧ q₁ + c₂ ≤ Q ∧ w₁ + W₂ ≤ 0 ∧
            RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg2 T₂ W₂ ansB s₁ [] ∧
            RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg2 T₂ (q_sm + c₂) 20 ansB
              (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
              (fun out₂ _ => ∃ bOut rem, BitCodec.decode (α := Bool) out₂ = some (bOut, rem)) s₁ [] ∧
            RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
              (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
              witPrefProg2 T₂ ansB s₁ [])
        (RAMSnapshot.empty 2) [] := fun T Q hT => by
    refine ⟨c1_0, hLoad1, ?_⟩
    have hTc0_1 : c1_0.touched.card ≤ 20 := by simp [c1_0]
    have hMemOK1_0 : ∀ a ∈ c1_0.touched, a < 4 * 2 ^ (w - 4) := fun a ha => by simp only [c1_0, Finset.mem_range] at ha; omega
    let postT : List Bool → RAMSnapshot 2 → ℕ → ℕ → ℕ → Prop := fun out s₁ t₁ q₁ w₁ =>
      (∃ ctx rem, BitCodec.decode (α := PrefixCtx) out = some (ctx, rem)) ∧
      ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T ∧ q₁ + c₂ ≤ Q ∧ w₁ + W₂ ≤ 0 ∧
        RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg2 T₂ W₂ ansB s₁ [] ∧
        RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg2 T₂ (q_sm + c₂) 20 ansB
          (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
          (fun out₂ _ => ∃ bOut rem, BitCodec.decode (α := Bool) out₂ = some (bOut, rem)) s₁ [] ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
          (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
          witPrefProg2 T₂ ansB s₁ []
    suffices hF : ∀ f, ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg1 T Q 20 ansB
        (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4)) postT (f + 1 + 1) 0 c1_0 by
      have hGoal := hF (T - 2)
      rw [show (T - 2) + 1 + 1 = T by omega] at hGoal
      exact hGoal
    intro f
    refine ⟨Nat.zero_le _, Nat.zero_le _, hTc0_1, hMemOK1_0, trivial, fun st hst => ?_⟩
    rw [hStep1_0 T hT] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst
    refine ⟨by dsimp [c1_1]; omega, Nat.zero_le _, hTc0_1, hMemOK1_0, trivial, fun st hst => ?_⟩
    rw [hStep1_1 T hT] at hst; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst
    exact ⟨by dsimp [c1_end]; omega, Nat.zero_le _, hCardSnap1, fun a ha => lt_of_lt_of_le (hSnap1Tc a ha) (by omega),
      ⟨witZeroPrefixCtx, [], decode_replicate_768_false⟩, 5, 0, 0, by dsimp [c1_end]; omega, Nat.zero_le _, le_rfl,
      fun c₀ _ => ramMPrimWordsAt_of_noQuery _ w witPrefProg2 5 0 _ hNoQ2 5 c₀,
      (hEval2 snap₁ rfl hSnap1Tc 5 le_rfl).1,
      fun c₀ _ => ramCanonQueriesWhere_of_noQuery_local _ w _ witPrefProg2 5 _ hNoQ2 5 c₀⟩
  have hSyntQ : ∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg1 maxTime₁ (RAMSnapshot.empty 2) [])
        (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg1 maxTime₁ (RAMSnapshot.empty 2) [] >>=
          fun res => evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg2 maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg1 maxTime₁ (RAMSnapshot.empty 2) [] >>=
          fun res => evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none witPrefProg2 maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref := fun m₁ m₂ => by
    have h1_s := isQueryBoundP_evalRAMPhase_of_noQuery (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg1
      (fun q => q matches .inr (.inr _)) (fun _ h => by simp at h) hNoQ1 m₁ (RAMSnapshot.empty 2) []
    have h1_m := isQueryBoundP_evalRAMPhase_of_noQuery (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg1
      (fun q => q matches .inr (.inl _)) (fun _ h => by simp at h) hNoQ1 m₁ (RAMSnapshot.empty 2) []
    exact ⟨h1_s,
      isQueryBoundP_mono_nat (isQueryBoundP_bind (n := 0) (m := 0) h1_s fun res _ =>
        isQueryBoundP_evalRAMPhase_of_noQuery _ w witPrefProg2 _ (fun _ h => by simp at h) hNoQ2 m₂ res.2 []) (Nat.zero_le _),
      isQueryBoundP_mono_nat (isQueryBoundP_bind (n := 0) (m := 0) h1_m fun res _ =>
        isQueryBoundP_evalRAMPhase_of_noQuery _ w witPrefProg2 _ (fun _ h => by simp at h) hNoQ2 m₂ res.2 []) (Nat.zero_le _)⟩
  have hDecZero : decodeOrDefault witZeroPrefixCtx (List.replicate 768 false) = witZeroPrefixCtx := by
    unfold decodeOrDefault; rw [decode_replicate_768_false]
  have hEq1 : ∀ T ≥ 20, eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansB
      ((fun p : List Bool × RAMSnapshot 2 => (decodeOrDefault witZeroPrefixCtx p.1, p.2)) <$>
        evalRAMPhase w RAMMacros.none witPrefProg1 T (RAMSnapshot.empty 2) []) (Prod.map id id <$> g₁) := fun T hT => by
    unfold eqOnAnsAt; rw [hEval1 T hT]; dsimp only [g₁]; simp only [map_pure, simulateQ_pure, hDecZero, Prod.map_apply, id_eq]
  have hEq2 : ∀ T ≥ 20, ∀ o ∈ support g₁, eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansB
      (Prod.fst <$> evalRAMPhase w RAMMacros.none witPrefProg2 T o.2 [] >>= fun out => pure (decodeOrDefault false out)) (g₂ o) :=
    fun T hT o ho => by
      simp only [g₁, support_pure, Set.mem_singleton_iff] at ho; subst ho
      unfold eqOnAnsAt; rw [(hEval2 snap₁ rfl hSnap1Tc T (by omega)).2]
  have hHaltsBase : RAMPhaseHaltsStepAtTimed (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg1 T_ki c_pref 20 ansB
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out s₁ t₁ q₁ =>
        (∃ ctx rem, BitCodec.decode (α := PrefixCtx) out = some (ctx, rem)) ∧
        ∃ T₂ c₂ : ℕ, t₁ + T₂ ≤ T_ki ∧ q₁ + c₂ ≤ c_pref ∧
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w witPrefProg2 T₂ (q_sm + c₂) 20 ansB
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out₂ _ => ∃ bOut rem, BitCodec.decode (α := Bool) out₂ = some (bOut, rem)) s₁ [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
            witPrefProg2 T₂ ansB s₁ [])
      (RAMSnapshot.empty 2) [] := by
    obtain ⟨c₀, hL0, hRun⟩ := hHaltsTimed T_ki c_pref (by omega)
    exact ⟨c₀, hL0, ramRunHaltsTimedWords_to_stepAtTimed _ (fun _ _ _ _ _ ⟨hC, T₂, c₂, _, h1, h2, _, _, h3, h4⟩ => ⟨hC, T₂, c₂, h1, h2, h3, h4⟩) hRun⟩
  exact ⟨oa_ram, A_sm_ram, le_trans (Nat.mul_le_mul_left 4 hBits) hDB,
    ⟨fun _ _ => by simp [MakesAtMostQueries, A_sm_ram], fun _ _ => by simp [AllGameQueriesFit, A_sm_ram],
      2, 20, 0, 0, witPrefProg1, witPrefProg2, id, 20, le_trans hBits (by omega), by omega, Nat.zero_le _,
      fun c₀ _ => ramMPrimWordsAt_of_noQuery _ w witPrefProg1 20 0 _ hNoQ1 20 c₀,
      hHaltsTimed 20 0 le_rfl,
      fun c₀ _ => ramCanonQueriesWhere_of_noQuery_local _ w _ witPrefProg1 20 _ hNoQ1 20 c₀,
      hSyntQ, witZeroPrefixCtx, g₁, g₂, by simp [g₁], fun _ _ => by simp [g₂], by simp [g₁, g₂],
      hEq1 20 le_rfl, by simp [g₁, oa_ram, stageOneAsProbComp], hEq2 20 le_rfl, fun _ _ => by simp [eqOnAnsAt, A_sm_ram, g₂]⟩,
    ⟨fun _ _ => by simp [MakesAtMostQueries, A_sm_ram], fun _ _ => by simp [AllGameQueriesFit, A_sm_ram],
      2, witPrefProg1, witPrefProg2, id, 20, le_trans hBits (by omega), hHaltsBase,
      fun c₀ _ => ramCanonQueriesWhere_of_noQuery_local _ w _ witPrefProg1 T_ki _ hNoQ1 T_ki c₀,
      hSyntQ, witZeroPrefixCtx, g₁, g₂, by simp [g₁], fun _ _ => by simp [g₂], by simp [g₁, g₂],
      hEq1 T_ki (by omega), by simp [g₁, oa_ram, stageOneAsProbComp], hEq2 T_ki (by omega), fun _ _ => by simp [eqOnAnsAt, A_sm_ram, g₂]⟩⟩

private theorem ramWidthOK_of_mul_lt_pow_local {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

end GeometryAndWitnesses

/-! ## §2A. Snapshot `initP0` & Unified `12 * W`-Slope `MPrimHubEnv` (`.twoSum` & `.one`) -/

section HubEnvAndSessBridge

/-- Bank-`0..3` + `fA` snapshot predicate passed from Stage-1 `p₁` to Stage-2 `p₂` (`depth = 0`). -/
@[expose] def snapInitP0 {r_A : ℕ} (w : ℕ) (snap₁ : RAMSnapshot r_A)
    (mem : ℕ → ℕ) (regsA : Fin r_A → ℕ) : Prop :=
  (∀ a < 4 * bankSz w, mem a = snap₁.data.mem a) ∧
  (∀ k : Fin r_A, regsA k = snap₁.data.regs k)

theorem snapInitP0_pres {r_A w : ℕ} {snap₁ : RAMSnapshot r_A} :
    ∀ (m₁ m₂ : ℕ → ℕ) (regsA : Fin r_A → ℕ),
      (∀ addr < 4 * bankSz w, m₂ addr = m₁ addr) →
      snapInitP0 w snap₁ m₁ regsA →
      snapInitP0 w snap₁ m₂ regsA := by
  intro m₁ m₂ regsA hEq ⟨hM, hR⟩
  exact ⟨fun a ha => (hEq a ha).trans (hM a ha), hR⟩

private theorem decode_inl_retag_local {α β γ : Type} [BitCodec α] [BitCodec β] [BitCodec γ]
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

/-- Unified `12 * W`-slope `MPrimGA ℓ Pt` hub interface shared by Stage-1 (`l3AdvPrologue` /
`l3CoinPrologue`) and Stage-2 (`advSubOfPrefixStage2`) across `CapMode.twoSum` (`hubExec_pass`) and
`CapMode.one` (`hubExec_stripFalse`). -/
structure MPrimHubEnv {Pt : Type} [BitCodec Pt] (ℓ : ℕ)
    {ιOut : Type} (spec_out : OracleSpec ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode)
    (clsP : Fin 4 → spec_out.Domain → Bool) where
  hubOff : ℕ
  hHubOff : hubOff ≤ 447
  midHubPC : ℕ → ℕ
  midMinus : ℕ
  hMidHubEq : ∀ dPC,
    max 21 (midHubPC (dPC + queryDispatchLen mode) - midMinus) =
      (dPC + queryDispatchLen mode) + hubOff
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
  exec_mprim : ∀ {r_A w slotWords maxTime abortPC dPC faultPC callerID : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (_G_geom : BankGeom w slotWords)
    (_hMode : ModeSpec mode spec_out w clsP)
    (_hCaller : callerID < retTargets.length)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (c : RAMCfg (linkRegs rChain r_A)),
    GlobalStateInv w c →
    c.pc = (dPC + queryDispatchLen mode) + hubOff →
    c.data.regs (regHubCaller hrChain) = callerID →
    0 < c.data.regs (capReg 0) →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w →
    Fits w (c.data.regs regALen) →
    wordsFor w (c.data.regs regALen) ≤ bankSz w →
    BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem) →
    (∀ a : (MPrimGA ℓ Pt).Range pq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w bits.length ∧
      (packBits w bits).length ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w ∧
      c.time + 70 + 2 * (callerID + 1) +
        12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length ≤ maxTime) →
    c.time + 40 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime →
    ∃ nextC : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c) =
        (simMPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
        let bits := BitCodec.encode
          (⟨.inl pq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain,
            (MPrimGA ℓ Pt + SessGA ℓ).Range q')
        GlobalStateInv w (nextC ans) ∧
        (nextC ans).pc = retTargets[callerID]'_hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg : Fin (linkRegs rChain r_A),
          IsHubSavedReg hrChain 0 rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).time ≤ c.time + 62 + 2 * (callerID + 1) +
          12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length

/-- **Challenger `MPrimHubEnv` (`mprimHubEnv_adv`):** `CapMode.twoSum` (`spec_out = MPrimGA ℓ Pt + W_leaf`),
stepping via `hubExec_pass` at `hubPassEntryPC` (`afterDPC + 11 = max 21 (midPrimPC - 70)`). -/
@[expose] def mprimHubEnv_adv {Pt : Type} [BitCodec Pt] (ℓ : ℕ)
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    MPrimHubEnv (Pt := Pt) ℓ (MPrimGA ℓ Pt + W_leaf)
      (ansBudgetSum (mprimAnsBudget ℓ) bChal) .twoSum clsPredTwoSum where
  hubOff := 11
  hHubOff := by decide
  midHubPC := hubLiftInr2EntryPC
  midMinus := 70
  hMidHubEq dPC := by
    have h1 : queryDispatchLen .twoSum = 13 := rfl
    have h2 : hubLiftInr2EntryPC (dPC + 13) = dPC + 94 := rfl
    rw [h1, h2]; omega
  simMPrim := (primEnv_l2Adv (MPrimGA ℓ Pt) W_leaf (mprimAnsBudget ℓ) bChal).simPrim
  hSimQB := (primEnvQB_l2Adv (MPrimGA ℓ Pt) W_leaf (mprimAnsBudget ℓ) bChal).hSimQB
  exec_mprim := by
    intro r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit _hInBuf hDec
      hAnsFit hPreTime
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    have hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) := by
      unfold Fits; omega
    have hDecW : BitCodec.decode (α := (MPrimGA ℓ Pt + W_leaf).Domain)
        (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) =
        some (.inl pq, rem) := decode_inl_retag_local hDec
    obtain ⟨nextW, hSimW, hPropsW⟩ :=
      hubExec_pass (spec := MPrimGA ℓ Pt + W_leaf)
        (ansBudget := ansBudgetSum (mprimAnsBudget ℓ) bChal)
        hMode hCaller H (clsL := 0) (by decide) (q := .inl pq) rfl c
        (by simpa [hubPassEntryPC] using hpc)
        hGInv.hZero hGInv.hOne hHC hCapPos (hGInv.hCapsFit 0) hLenFit hInFit hGInv.hMemFits hDecW
        (fun ans => by
          have hSh : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq ans.1 :=
            (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) bChal pq ans.1).1 ans.2
          obtain ⟨hF1, _, hOutB, hT⟩ := hAnsFit ans.1 hSh
          have hBitsEq : BitCodec.encode (⟨.inl pq, ans.1⟩ :
              Σ q' : (MPrimGA ℓ Pt + W_leaf).Domain, (MPrimGA ℓ Pt + W_leaf).Range q') =
            BitCodec.encode (⟨.inl pq, ans.1⟩ :
              Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q') := rfl
          rw [hBitsEq]
          refine ⟨hF1, by unfold Fits; omega, ?_⟩
          have h1 : wordsFor w (c.data.regs regALen) ≤ 12 * wordsFor w (c.data.regs regALen) :=
            Nat.le_mul_of_pos_left _ (by decide)
          have h2 : (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ :
              Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain,
                (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length ≤
            12 * (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ :
              Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain,
                (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length :=
            Nat.le_mul_of_pos_left _ (by decide)
          omega)
        (by
          have h1 : wordsFor w (c.data.regs regALen) ≤ 12 * wordsFor w (c.data.regs regALen) :=
            Nat.le_mul_of_pos_left _ (by decide)
          omega)
    let liftAns : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        { a : (MPrimGA ℓ Pt + W_leaf).Range (.inl pq) //
          ShortAnsAt (MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAnsBudget ℓ) bChal) (.inl pq) a } :=
      fun a => ⟨a.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) bChal pq a.1).2 a.2⟩
    refine ⟨fun a => nextW (liftAns a), ?_, fun a => ?_⟩
    · rw [hSimW]
      dsimp only [primEnv_l2Adv]
      rw [map_eq_bind_pure_comp, bind_assoc]
      refine bind_congr fun ansW => ?_
      simp [Function.comp, liftAns]
    · obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ :=
        hPropsW (liftAns a)
      obtain ⟨_, _, hOutB, _⟩ := hAnsFit a.1 a.2
      have hBitsEq : BitCodec.encode (⟨.inl pq, a.1⟩ :
          Σ q' : (MPrimGA ℓ Pt + W_leaf).Domain, (MPrimGA ℓ Pt + W_leaf).Range q') =
        BitCodec.encode (⟨.inl pq, a.1⟩ :
          Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q') := rfl
      have hGNext : GlobalStateInv w (nextW (liftAns a)) :=
        globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN (by omega)
          (by rw [hBitsEq]; omega) hTcN
      refine ⟨hGNext, hpcN, ?_, hAON, hCapN, hSavedN, ?_, ?_, hqN, ?_⟩
      · simpa [liftAns, hBitsEq] using hOLN
      · intro j hj; simpa [liftAns, hBitsEq] using hInN j (by simpa [liftAns, hBitsEq] using hj)
      · intro addr hH hO; exact hOutN addr hH (by simpa [liftAns, hBitsEq] using hO)
      · dsimp only [liftAns] at htN ⊢
        rw [hBitsEq] at htN
        have h1 : wordsFor w (c.data.regs regALen) ≤ 12 * wordsFor w (c.data.regs regALen) :=
          Nat.le_mul_of_pos_left _ (by decide)
        have h2 : (packBits w (BitCodec.encode (⟨.inl pq, a.1⟩ :
            Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain,
              (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length ≤
          12 * (packBits w (BitCodec.encode (⟨.inl pq, a.1⟩ :
            Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain,
              (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length :=
          Nat.le_mul_of_pos_left _ (by decide)
        omega

/-- **PRG Distinguisher `MPrimHubEnv` (`mprimHubEnv_coin`):** `CapMode.one` (`spec_out = MPrimGA ℓ Pt`),
stepping via `hubExec_stripFalse` at `hubStripFalseEntryPC` (`afterDPC + 15 = max 21 (midPrimPC - 310)`). -/
@[expose] def mprimHubEnv_coin {Pt : Type} [BitCodec Pt] (ℓ : ℕ) :
    MPrimHubEnv (Pt := Pt) ℓ (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) .one clsPredOne where
  hubOff := 15
  hHubOff := by decide
  midHubPC := hubFlipTagEntryPC
  midMinus := 310
  hMidHubEq dPC := by
    have h1 : queryDispatchLen .one = 6 := rfl
    have h2 : hubFlipTagEntryPC (dPC + 6) = dPC + 331 := rfl
    rw [h1, h2]; omega
  simMPrim := (primEnv_l2Coin (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).simPrim
  hSimQB := (primEnvQB_l2Coin (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).hSimQB
  exec_mprim := by
    intro r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p
      G_geom hMode hCaller H pq rem c hGInv hpc hHC hCapPos hInBank hLenFit hInBuf hDec
      hAnsFit hPreTime
    have hPow := G_geom.pow_eq
    have hB4 := G_geom.bank_ge_four
    have hInFit : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) := by
      unfold Fits; omega
    obtain ⟨nextC, hSim, hProps⟩ :=
      hubExec_stripFalse (spec := MPrimGA ℓ Pt) (G := SessGA ℓ) (ansBudget := mprimAnsBudget ℓ)
        hMode hCaller H (clsL := 0) (by decide) (pq := pq) rfl c
        (by simpa [hubStripFalseEntryPC] using hpc)
        hGInv.hZero hGInv.hOne hGInv.hW hHC hCapPos (hGInv.hCapsFit 0)
        hLenFit hInFit hInBuf (Or.inl (by unfold hubBuf1Addr; omega)) hGInv.hMemFits hDec
        (fun ans => by
          obtain ⟨hF1, hWB, hOutB, hT⟩ := hAnsFit ans.1 ans.2
          exact ⟨hF1, hWB, by unfold Fits; omega,
            Or.inl (by unfold hubBuf1Addr; omega), hT⟩)
        hPreTime
    refine ⟨nextC, hSim, fun ans => ?_⟩
    obtain ⟨hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hFitsN, hqN, hTcN, htN⟩ := hProps ans
    obtain ⟨_, _, hOutB, _⟩ := hAnsFit ans.1 ans.2
    have hGNext : GlobalStateInv w (nextC ans) :=
      globalStateInv_of_hubNext G_geom hGInv hSavedN hCapN hFitsN (by omega) (by omega) hTcN
    exact ⟨hGNext, hpcN, hOLN, hAON, hCapN, hSavedN, hInN, hOutN, hqN, htN⟩

/-! ## §3A. Prefix-Stripping Stage-2 `SessGA` Bridge & Return Gadget (`sessQBridgeAndRetCode`) -/

/-- **`sessQBridgeAndRetCode` (`110` instructions: forward bridge `0..56`, return `57..109`):**
* **Forward (`qBridgePC + 0`, `57` instrs):** saves `(regAOut, regRetIdx, regALen)` into
  `(regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen)`, copies `qRaw = true :: qBits` (`regALen` bits)
  into `advQSaveSlot w slotWords`, strips the leading `true` bit into `upGQSlot w slotWords 0` via
  `wordShiftRight1PackCode`, sets `regOutPtr := upGQSlot w slotWords 0`, `regOutLen := qBits.length`,
  and jumps to `qUpPC`.
* **Return (`qBridgePC + 57`, `53` instrs):** concatenates `advQSaveSlot` (`true :: qBits`) with
  `ansBits` (`(regAPtr, regALen)`) into `regAdvSaveOut` via `concatPackToACode`, restores
  `regOutLen := (true :: qBits ++ ansBits).length` and `regRetIdx := regAdvSaveRet`, and jumps to
  `advDispPC`. -/
@[expose] def sessQBridgeAndRetCode {r_A : ℕ} (w slotWords qBridgePC qUpPC advDispPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let qSave := advQSaveSlot w slotWords
  let gq0 := upGQSlot w slotWords 0
  ( [ .copy regAdvSaveOut regAOut,
      .copy regAdvSaveRet regRetIdx,
      .copy regAdvSaveQLen regALen,
      .const regOutPtr qSave,
      .const regSrcB 0 ] ++
    streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (qBridgePC + 5) ++
    [ .const regOutPtr qSave,
      .copy regOutLen regAdvSaveQLen,
      .const regStage gq0 ] ++
    wordShiftRight1PackCode (qBridgePC + 30) ++
    [ .const regOutPtr gq0,
      .copy regOutLen regSrcB,
      .jump qUpPC ] ) ++
  ( [ .copy regOutPtr regAPtr,
      .copy regOutLen regALen,
      .const regStage qSave,
      .copy regALen regAdvSaveQLen,
      .copy regAOut regAdvSaveOut ] ++
    concatPackToACode (qBridgePC + 57 + 5) ++
    [ .copy regOutLen regSrcB,
      .copy regRetIdx regAdvSaveRet,
      .jump advDispPC ] )

@[simp] theorem sessQBridgeAndRetCode_length {r_A : ℕ} (w slotWords qBridgePC qUpPC advDispPC : ℕ) :
    (sessQBridgeAndRetCode (r_A := r_A) w slotWords qBridgePC qUpPC advDispPC).length = 110 := by
  simp [sessQBridgeAndRetCode]

theorem sessQBridgeAndRetCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords qBridgePC qUpPC advDispPC : ℕ)
    (hQUp : tgtOK qUpPC) (hDisp : tgtOK advDispPC)
    (hIn : ∀ t, qBridgePC ≤ t → t ≤ qBridgePC + 110 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (sessQBridgeAndRetCode w slotWords qBridgePC qUpPC advDispPC) := by
  have p5  : isProtectedCapReg (regStage   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p6  : isProtectedCapReg (regPaused  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen    (r_R := rChain) (r_A := r_A)) = false := rfl
  have p12 : isProtectedCapReg (regAOut    (r_R := rChain) (r_A := r_A)) = false := rfl
  have p13 : isProtectedCapReg (regRetIdx  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p14 : isProtectedCapReg (regOutPtr  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p15 : isProtectedCapReg (regOutLen  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p16 : isProtectedCapReg (regTmp1    (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2    (r_R := rChain) (r_A := r_A)) = false := rfl
  have p18 : isProtectedCapReg (regTmp3    (r_R := rChain) (r_A := r_A)) = false := rfl
  have p19 : isProtectedCapReg (regCur     (r_R := rChain) (r_A := r_A)) = false := rfl
  have p20 : isProtectedCapReg (regSrcB    (r_R := rChain) (r_A := r_A)) = false := rfl
  have pSO : isProtectedCapReg (regAdvSaveOut  (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pSR : isProtectedCapReg (regAdvSaveRet  (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have pSL : isProtectedCapReg (regAdvSaveQLen (r_A := r_A)) = false := not_isProtectedCapReg_fR _
  have r16 : (!isProtectedCapReg (regTmp1   (r_R := rChain) (r_A := r_A))) = true := rfl
  have r17 : (!isProtectedCapReg (regTmp2   (r_R := rChain) (r_A := r_A))) = true := rfl
  have r18 : (!isProtectedCapReg (regTmp3   (r_R := rChain) (r_A := r_A))) = true := rfl
  have r19 : (!isProtectedCapReg (regCur    (r_R := rChain) (r_A := r_A))) = true := rfl
  have r20 : (!isProtectedCapReg (regSrcB   (r_R := rChain) (r_A := r_A))) = true := rfl
  dsimp only [sessQBridgeAndRetCode]
  refine progAllowed_append ?_ ?_
  · refine progAllowed_append
      (progAllowed_append
        (progAllowed_append
          (progAllowed_append ?_
            (streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (qBridgePC + 5)
              r20 r19 r16 r17 r18
              (hIn _ (by omega) (by omega))
              (hIn _ (by omega) (by omega))
              (hIn _ (by omega) (by omega))
              (hIn _ (by omega) (by omega))))
          ?_)
        (wordShiftRight1PackCode_progAllowed (qBridgePC + 30)
          (hIn _ (by omega) (by omega))
          (hIn _ (by omega) (by omega))
          (hIn _ (by omega) (by omega))))
      ?_
    · simp [ProgAllowed, InstrAllowed, pSO, pSR, pSL, p14, p20]
    · simp [ProgAllowed, InstrAllowed, p14, p15, p5]
    · simp [ProgAllowed, InstrAllowed, p14, p15, hQUp]
  · refine progAllowed_append
      (progAllowed_append ?_
        (concatPackToACode_progAllowed (qBridgePC + 57 + 5) r20 r19 r16 r17 r18
          (fun t ht1 ht2 => hIn t (by omega) (by omega))))
      ?_
    · simp [ProgAllowed, InstrAllowed, p14, p15, p5, p11, p12]
    · simp [ProgAllowed, InstrAllowed, p15, p13, hDisp]

theorem sessQBridgeAndRetCode_progSmallC {r_A w slotWords qBridgePC qUpPC advDispPC : ℕ}
    (G_geom : BankGeom w slotWords)
    (hPC : qBridgePC + 111 < immCapC) (hQUp : qUpPC < immCapC) (hDisp : advDispPC < immCapC) :
    ProgSmallC (sessQBridgeAndRetCode (r_A := r_A) w slotWords qBridgePC qUpPC advDispPC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hQS : advQSaveSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  have hGQ : upGQSlot w slotWords 0 < immCapC := G_geom.slot_lt_immCap (by decide)
  have rsSO : RegSmall (regAdvSaveOut  (r_A := r_A)) = true := regSmall_fR_chain _
  have rsSR : RegSmall (regAdvSaveRet  (r_A := r_A)) = true := regSmall_fR_chain _
  have rsSL : RegSmall (regAdvSaveQLen (r_A := r_A)) = true := regSmall_fR_chain _
  dsimp only [sessQBridgeAndRetCode]
  refine progSmallC_append ?_ ?_
  · exact progSmallC_append
      (progSmallC_append
        (progSmallC_append
          (progSmallC_append
            (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, rsSR, rsSL, hQS, c0])
            (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (qBridgePC + 5)
              (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
              (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
              (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
          (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSL, hQS, hGQ]))
        (wordShiftRight1PackCode_progSmallC (by omega)))
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hGQ, hQUp])
  · exact progSmallC_append
      (progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, rsSL, hQS])
        (concatPackToACode_progSmallC (by omega)))
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSR, hDisp])

private def IsLinkWorkSys {r_A : ℕ} (rg : Fin (linkRegs rChain r_A)) : Prop :=
  rg ∈ ([regStage, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
    regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused] : List _)

private def IsLinkWorkOrLowFR {r_A : ℕ} (rg : Fin (linkRegs rChain r_A)) : Prop :=
  IsLinkWorkSys rg ∨ rg = regHubCaller hrChain ∨ rg = regAdvSaveOut ∨
    rg = regAdvSaveRet ∨ rg = regAdvSaveQLen

private theorem link_capReg_ne_wl {r_A : ℕ} (cls : Fin 4) {rg : Fin (linkRegs rChain r_A)}
    (h : IsLinkWorkOrLowFR rg) : capReg cls ≠ rg := by
  rcases h with h | rfl | rfl | rfl | rfl
  · simp only [IsLinkWorkSys, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)
  all_goals exact capReg_ne_fR cls _

private theorem link_savedAbove_ne_wl {r_A : ℕ} {s rg : Fin (linkRegs rChain r_A)}
    (hS : IsSavedAbove 0 0 s) (h : IsLinkWorkOrLowFR rg) : s ≠ rg := by
  rcases h with h | rfl | rfl | rfl | rfl
  · simp only [IsLinkWorkSys, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isSavedAbove_ne_sys_work hS (by decide) ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide⟩
  all_goals exact isSavedAbove_ne_low_fR hS _ (by decide)

private theorem link_fA_ne_wl {r_A : ℕ} (k : Fin r_A) {rg : Fin (linkRegs rChain r_A)}
    (h : IsLinkWorkOrLowFR rg) : fA k ≠ rg := by
  rcases h with h | rfl | rfl | rfl | rfl
  · simp only [IsLinkWorkSys, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (sysReg_ne_fA _ (by decide) k).symm
  all_goals exact (fR_ne_fA _ k).symm

private theorem link_fR_ne_work {r_A : ℕ} (i : Fin rChain) {rg : Fin (linkRegs rChain r_A)}
    (h : IsLinkWorkSys rg) : fR i ≠ rg := by
  simp only [IsLinkWorkSys, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (sysReg_ne_fR _ (by decide) i).symm

private theorem link_constSys_ne_wl {r_A : ℕ} (k : ℕ) (hk : k < 22) (hk3 : k < 3)
    {rg : Fin (linkRegs rChain r_A)} (h : IsLinkWorkOrLowFR rg) : sysReg k hk ≠ rg := by
  rcases h with h | rfl | rfl | rfl | rfl
  · simp only [IsLinkWorkSys, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sysReg_ne (by omega)
  all_goals exact sysReg_ne_fR k hk _

private theorem link_not_mem_of_wl {r_A : ℕ} {x : Fin (linkRegs rChain r_A)}
    {L : List (Fin (linkRegs rChain r_A))}
    (hSub : ∀ y ∈ L, IsLinkWorkOrLowFR y) (hX : ∀ y, IsLinkWorkOrLowFR y → x ≠ y) : x ∉ L :=
  fun hx => hX x (hSub x hx) rfl

private theorem link_not_mem_of_work {r_A : ℕ} {x : Fin (linkRegs rChain r_A)}
    {L : List (Fin (linkRegs rChain r_A))}
    (hSub : ∀ y ∈ L, IsLinkWorkSys y) (hX : ∀ y, IsLinkWorkSys y → x ≠ y) : x ∉ L :=
  fun hx => hX x (hSub x hx) rfl

private theorem fR_ne_of_val {r_A : ℕ} {i j : Fin rChain} (h : i.val ≠ j.val) :
    fR (r_A := r_A) i ≠ fR j := fun he => h (congrArg Fin.val (fR_injective he))

private theorem globalStateInv_of_fr_wl_fA {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain r_A)}
    {L : List (Fin (linkRegs rChain r_A))} (hG : GlobalStateInv w c)
    (hSub : ∀ y ∈ L, IsLinkWorkOrLowFR y)
    (hFr : ∀ rg, rg ∉ L → (∀ j : Fin r_A, rg ≠ fA j) → c'.data.regs rg = c.data.regs rg)
    (hMemFits : ∀ a, c'.data.mem a < 2 ^ w)
    (hTouched : ∀ a ∈ c'.touched, a < 15 * bankSz w) : GlobalStateInv w c' :=
  { hZero := (hFr regZero (link_not_mem_of_wl hSub (fun _ => link_constSys_ne_wl 0 (by decide) (by decide))) (fun j => sysReg_ne_fA 0 (by decide) j)).trans hG.hZero
    hOne  := (hFr regOne  (link_not_mem_of_wl hSub (fun _ => link_constSys_ne_wl 1 (by decide) (by decide))) (fun j => sysReg_ne_fA 1 (by decide) j)).trans hG.hOne
    hW    := (hFr regW    (link_not_mem_of_wl hSub (fun _ => link_constSys_ne_wl 2 (by decide) (by decide))) (fun j => sysReg_ne_fA 2 (by decide) j)).trans hG.hW
    hMemFits := hMemFits, hTouched := hTouched
    hCapsFit := fun cls => by rw [hFr (capReg cls) (link_not_mem_of_wl hSub (fun _ => link_capReg_ne_wl cls)) (fun j => capReg_ne_fA cls j)]; exact hG.hCapsFit cls }

private theorem globalStateInv_of_fr_wl {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain r_A)}
    {L : List (Fin (linkRegs rChain r_A))} (hG : GlobalStateInv w c)
    (hSub : ∀ y ∈ L, IsLinkWorkOrLowFR y) (hFr : ∀ rg, rg ∉ L → c'.data.regs rg = c.data.regs rg)
    (hMemFits : ∀ a, c'.data.mem a < 2 ^ w) (hTouched : ∀ a ∈ c'.touched, a < 15 * bankSz w) : GlobalStateInv w c' :=
  globalStateInv_of_fr_wl_fA hG hSub (fun rg h _ => hFr rg h) hMemFits hTouched

private theorem globalStateInv_of_fr_fA {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain r_A)}
    (hG : GlobalStateInv w c)
    (hFr : ∀ rg : Fin (linkRegs rChain r_A), (∀ j : Fin r_A, rg ≠ fA j) → c'.data.regs rg = c.data.regs rg)
    (hMemFits : ∀ a, c'.data.mem a < 2 ^ w) (hTouched : ∀ a ∈ c'.touched, a < 15 * bankSz w) : GlobalStateInv w c' :=
  globalStateInv_of_fr_wl_fA (L := []) hG (by simp) (fun rg _ hA => hFr rg hA) hMemFits hTouched

private theorem bankLink_sub_q4 {r_A : ℕ} :
    ∀ y ∈ ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))), IsLinkWorkOrLowFR y := by
  simp [IsLinkWorkOrLowFR, IsLinkWorkSys]

private theorem bankLink_sub_h2 {r_A : ℕ} :
    ∀ y ∈ ([regAPtr, regALen] : List (Fin (linkRegs rChain r_A))), IsLinkWorkOrLowFR y := by
  simp [IsLinkWorkOrLowFR, IsLinkWorkSys]

private theorem bankLink_sub_hub5 {r_A : ℕ} :
    ∀ y ∈ ([regHubCaller hrChain, regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))), IsLinkWorkOrLowFR y := by
  simp [IsLinkWorkOrLowFR, IsLinkWorkSys]

private theorem bankLink_sub_halt8 {r_A : ℕ} :
    ∀ y ∈ ([regAPtr, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List (Fin (linkRegs rChain r_A))), IsLinkWorkSys y := by
  simp [IsLinkWorkSys]

private theorem isSavedMemAbove_ge_4B {w slotWords addr : ℕ} (hM : IsSavedMemAbove w slotWords 0 addr) : 4 * bankSz w ≤ addr := by
  rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> [omega; (unfold slotBase at h1; omega); (unfold slotBase at h1; omega)]

private theorem ramMPrimWordsAt_of_det_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {r w T fuel wRem : ℕ} {p : RAMProgram r}
    {ansB : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → ℕ} {c c' : RAMCfg r}
    (hW : ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p T ansB (fuel + 1) wRem c)
    (hSW : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c = pure (.next c'))
    (hts : c'.time = c.time + 1) :
    ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p T ansB fuel wRem c' := by
  have hWStep := hW (.next c') (by rw [hSW]; simp [supportAnsAt])
  have hDiff0 : c'.time - c.time - 1 = 0 := by omega
  dsimp only [ramMPrimWordsAt] at hWStep
  rcases hp : p[c.pc]? with _ | ins
  · simp only [hp] at hWStep; exact hWStep
  · simp only [hp] at hWStep
    cases ins with
    | query p1 l1 o1 ol1 =>
        by_cases hHd : (unpackWords w c.data.mem (c.data.regs p1) (c.data.regs l1)).head? = some false
        · simp only [hHd, ↓reduceIte, hDiff0, Nat.sub_zero] at hWStep; exact hWStep.2
        · simp only [hHd, ↓reduceIte] at hWStep; exact hWStep
    | _ => exact hWStep

private theorem ramStepWithin_rand_mem_eq_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {d s : Fin r} {c : RAMCfg r}
    {c_next : Fin (c.data.regs s + 1) → RAMCfg r}
    (hpA : p[c.pc]? = some (.rand d s)) (hPreT : c.time + 1 ≤ T)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T p c =
      (OracleSpec.query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
        OracleComp (unifSpec + spec) (Fin (c.data.regs s + 1))) >>= fun u => pure (.next (c_next u)))
    (v : Fin (c.data.regs s + 1)) : (c_next v).data.mem = c.data.mem := by
  unfold ramStepWithin ramStep at hSW
  simp only [hpA, ramInstrPreCost, hPreT, ↓reduceIte, bind_assoc] at hSW
  have hMemS : RAMStep.next (c_next v) ∈
      support (((OracleSpec.query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
        OracleComp (unifSpec + spec) (Fin (c.data.regs s + 1))) >>= fun u => pure (.next (c_next u)))) := by
    rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
  rw [← hSW, mem_support_bind_iff] at hMemS
  obtain ⟨u, _, hPure⟩ := hMemS
  by_cases hFitU : Fits w u.val
  · simp [hFitU, hPreT, RAMData.set] at hPure; rw [hPure]
  · simp [hFitU] at hPure

private theorem ramExec_rand_sim_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {n : ℕ} {c : RAMCfg r}
    {c_next : Fin (n + 1) → RAMCfg r}
    (hExec : ramExec (spec := spec) w p T c =
      (OracleSpec.query (spec := unifSpec + spec) (.inl n) :
        OracleComp (unifSpec + spec) (Fin (n + 1))) >>= fun v =>
        ramExec (spec := spec) w p T (c_next v)) :
    simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T c) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inl n) :
        OracleComp (unifSpec + specAnsAt spec ansB) (Fin (n + 1))) >>= fun v =>
        simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T (c_next v))) := by
  rw [hExec, simulateQ_bind]
  change (restrictAnsAt (spec := spec) ansB (.inl n) >>= _) = _
  simp [restrictAnsAt]

private theorem ramStepWithin_query_eq_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ptr len outR outLen : Fin r} {c : RAMCfg r}
    {q : spec.Domain} {rem : List Bool}
    (hpA : p[c.pc]? = some (.query ptr len outR outLen))
    (hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFitInA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) =
      some (q, rem)) :
    ramStepWithin (spec := spec) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= fun a =>
        let b := BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')
        let ws := packBits w b
        let nxt : RAMCfg r :=
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen b.length, writeWords c.data.mem (c.data.regs outR) ws⟩
            time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
            queries := c.queries + 1
            touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
              Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
        if Fits w b.length ∧ Fits w (c.data.regs outR + ws.length) then
          if nxt.time ≤ T then pure (.next nxt) else pure .fault
        else pure .fault) := by
  have hPreT' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T := by omega
  unfold ramStepWithin ramStep
  simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitInA, hDec, bind_assoc]
  refine bind_congr fun a => ?_
  by_cases h1 : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')).length ∧
      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q''))).length)
  · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q''))).length ≤ T
    · simp [h1, h2, Finset.union_assoc]
    · simp [h1, h2]
  · simp [h1]

private theorem ramExec_query_sim_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {outR : Fin r} {c : RAMCfg r}
    {q : spec.Domain} {nextA : spec.Range q → RAMCfg r}
    (hcAT_lt : c.time < T)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
        fun a =>
          let b := BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')
          if Fits w b.length ∧ Fits w (c.data.regs outR + (packBits w b).length) then
            if (nextA a).time ≤ T then pure (.next (nextA a)) else pure .fault
          else pure .fault))
    (hGood : ∀ a, ShortAnsAt spec ansB q a →
      let b := BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')
      Fits w b.length ∧ Fits w (c.data.regs outR + (packBits w b).length) ∧ (nextA a).time ≤ T) :
    simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T c) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec ansB) { a : spec.Range q // ShortAnsAt spec ansB q a }) >>=
        fun ans => simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T (nextA ans.1))) := by
  rw [ramExec_step w p T c hcAT_lt, hSW, bind_assoc, simulateQ_bind]
  simp only [simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
  refine bind_congr fun ans => ?_
  obtain ⟨h1, h2, h3⟩ := hGood ans.1 ans.2
  simp [h1, h2, h3]

private theorem ramStepWithin_query_mem_supportAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {outR : Fin r} {c : RAMCfg r}
    {q : spec.Domain} {nextA : spec.Range q → RAMCfg r} {a : spec.Range q}
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
        fun a =>
          let b := BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')
          if Fits w b.length ∧ Fits w (c.data.regs outR + (packBits w b).length) then
            if (nextA a).time ≤ T then pure (.next (nextA a)) else pure .fault
          else pure .fault))
    (hS : ShortAnsAt spec ansB q a)
    (hFB : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q'')).length)
    (hFO : Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q'', spec.Range q''))).length))
    (hTA : (nextA a).time ≤ T) :
    RAMStep.next (nextA a) ∈ supportAnsAt (spec := spec) ansB (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
  unfold supportAnsAt; rw [hSW, simulateQ_bind, mem_support_bind_iff]
  refine ⟨a, by simp [restrictAnsAt]; exact hS, ?_⟩; simp [hFB, hFO, hTA]

private theorem bankLink_streamAppendRegs {r_A : ℕ} :
    StreamAppendRegs (r := linkRegs rChain r_A)
      regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 := by
  refine ⟨?_, ?_⟩
  · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
      sysReg_ne (by decide)⟩, ⟨sysReg_ne (by decide), sysReg_ne (by decide),
      sysReg_ne (by decide)⟩, ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩,
      sysReg_ne (by decide)⟩
  · intro x hx hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hm
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hm with h | h | h | h | h <;> exact sysReg_ne (by decide) h

private theorem bankLink_nodup_q4 {r_A : ℕ} :
    List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))) := by
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
    or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
  exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
    ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩

private theorem bankLink_fA_not_mem_q4 {r_A : ℕ} (j : Fin r_A) :
    fA (r_R := rChain) j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) :=
  link_not_mem_of_wl bankLink_sub_q4 (fun _ => link_fA_ne_wl j)

theorem sessQBridge_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime qBridgePC qUpPC advDispPC : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)} (qBits : List Bool)
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p qBridgePC (sessQBridgeAndRetCode w slotWords qBridgePC qUpPC advDispPC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = qBridgePC) (hGInv : GlobalStateInv w c)
    (hQLen : c.data.regs regALen = (true :: qBits).length)
    (hQUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (true :: qBits).length = true :: qBits)
    (hFitSrc : Fits w (c.data.regs regAPtr + wordsFor w (true :: qBits).length))
    (hSrcBank : ∀ x ∈ Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (true :: qBits).length), x < 4 * bankSz w)
    (hFitQL : Fits w (true :: qBits).length) (hSlotQ : wordsFor w (true :: qBits).length ≤ slotWords)
    (hTime : c.time + (21 * (true :: qBits).length + 11 * (qBits.length / w) + 30) ≤ maxTime) :
    let qRaw := true :: qBits
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = qUpPC ∧
      c'.data.regs regAdvSaveOut = c.data.regs regAOut ∧ c'.data.regs regAdvSaveRet = c.data.regs regRetIdx ∧
      c'.data.regs regAdvSaveQLen = qRaw.length ∧ c'.data.regs regOutPtr = upGQSlot w slotWords 0 ∧
      c'.data.regs regOutLen = qBits.length ∧
      unpackWords w c'.data.mem (advQSaveSlot w slotWords) qRaw.length = qRaw ∧
      unpackWords w c'.data.mem (upGQSlot w slotWords 0) qBits.length = qBits ∧
      (∀ addr, (addr < advQSaveSlot w slotWords ∨ advQSaveSlot w slotWords + slotWords ≤ addr) →
        (addr < upGQSlot w slotWords 0 ∨ upGQSlot w slotWords 0 + slotWords ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (21 * qRaw.length + 11 * (qBits.length / w) + 30) ∧
      (∀ k : Fin r_A, c'.data.regs (fA k) = c.data.regs (fA k)) ∧
      (∀ rg : Fin (linkRegs rChain r_A), IsSavedAbove 0 0 rg → c'.data.regs rg = c.data.regs rg) ∧
      ∀ cls : Fin 4, c'.data.regs (capReg cls) = c.data.regs (capReg cls) := by
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  let qRaw := true :: qBits; let qSave := advQSaveSlot w slotWords; let gq0 := upGQSlot w slotWords 0
  have hQSGe : 14 * bankSz w ≤ qSave := by unfold qSave advQSaveSlot slotBase; omega
  have hQSEnd : qSave + slotWords ≤ 14 * bankSz w + slotWords := by unfold qSave advQSaveSlot slotBase; omega
  have hGQGe : 14 * bankSz w + 3 * slotWords ≤ gq0 := by unfold gq0 upGQSlot slotBase; omega
  have hGQEnd : gq0 + slotWords ≤ 15 * bankSz w := by
    unfold gq0 upGQSlot slotBase; have : 4 * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right _ (by decide); omega
  have hSlotSub : wordsFor w qBits.length ≤ slotWords := le_trans (wordsFor_mono w (Nat.le_succ _)) hSlotQ
  dsimp only [sessQBridgeAndRetCode] at hProg
  obtain ⟨hBr, _⟩ := ProgAt.split_append hProg
  obtain ⟨hB0123, hB40⟩ := ProgAt.split_append hBr; obtain ⟨hB012, hB30⟩ := ProgAt.split_append hB0123
  obtain ⟨hB01, hB20⟩ := ProgAt.split_append hB012; obtain ⟨hB0, hB1⟩ := ProgAt.split_append hB01
  let seg0 : RAMProgram (linkRegs rChain r_A) :=
    [.copy regAdvSaveOut regAOut, .copy regAdvSaveRet regRetIdx, .copy regAdvSaveQLen regALen, .const regOutPtr qSave, .const regSrcB 0]
  have hSafe0 : StraightSafe w seg0 c := ⟨trivial, trivial, trivial, by change Fits w qSave; unfold Fits; omega, Nat.two_pow_pos w, trivial⟩
  let s5 := straightExec seg0 c
  have e04 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s5 :=
    ramExec_of_straightExec (hpc ▸ hB0) hSafe0 (by simp [seg0]; omega)
  have hpc5 : s5.pc = qBridgePC + 5 := by rw [straightExec_pc hSafe0, hpc]; rfl
  have ht5 : s5.time = c.time + 5 := straightExec_time hSafe0
  have hq5 : s5.queries = c.queries := straightExec_queries hSafe0
  have hmem5 : s5.data.mem = c.data.mem := straightExec_mem_of_noStore hSafe0 rfl
  have htc5 : s5.touched = c.touched := straightExec_touched_of_noMem hSafe0 rfl
  have hFr5 : ∀ rg, rg ∉ ([regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regSrcB] : List _) → s5.data.regs rg = c.data.regs rg :=
    fun rg h => straightExec_reg_of_not_mem hSafe0 h
  have hSub5 : ∀ y ∈ ([regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regSrcB] : List (Fin (linkRegs rChain r_A))), IsLinkWorkOrLowFR y := by
    simp [IsLinkWorkOrLowFR, IsLinkWorkSys]
  have hAP5 : s5.data.regs regAPtr = c.data.regs regAPtr := hFr5 regAPtr (by simp [regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sysReg, fR, Fin.ext_iff])
  have hAL5 : s5.data.regs regALen = qRaw.length := (hFr5 regALen (by simp [regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sysReg, fR, Fin.ext_iff])).trans hQLen
  have hOP5 : s5.data.regs regOutPtr = qSave := by simp [s5, seg0, straightExec, straightStep1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regSrcB)]
  have hSB5 : s5.data.regs regSrcB = 0 := by simp [s5, seg0, straightExec, straightStep1, RAMData.set]
  have hSO5 : s5.data.regs regAdvSaveOut = c.data.regs regAOut := by
    simp [s5, seg0, straightExec, straightStep1, RAMData.set, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sysReg, fR, Function.update, Fin.ext_iff]
  have hSR5 : s5.data.regs regAdvSaveRet = c.data.regs regRetIdx := by
    simp [s5, seg0, straightExec, straightStep1, RAMData.set, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sysReg, fR, Function.update, Fin.ext_iff]
  have hSL5 : s5.data.regs regAdvSaveQLen = qRaw.length :=
    (by simp [s5, seg0, straightExec, straightStep1, RAMData.set, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sysReg, fR, Function.update, Fin.ext_iff] : s5.data.regs regAdvSaveQLen = c.data.regs regALen).trans hQLen
  obtain ⟨s6, e5, hpc6, _, hmem6, hq6, htc6, ht6, hfr6⟩ :=
    streamAppendCode_exec (spec := spec) (maxTime := maxTime) hw0 bankLink_streamAppendRegs hB1
      c.data.mem [] s5 hpc5
      ((hFr5 regZero (link_not_mem_of_wl hSub5 (fun _ => link_constSys_ne_wl 0 (by decide) (by decide)))).trans hGInv.hZero)
      ((hFr5 regOne  (link_not_mem_of_wl hSub5 (fun _ => link_constSys_ne_wl 1 (by decide) (by decide)))).trans hGInv.hOne)
      ((hFr5 regW    (link_not_mem_of_wl hSub5 (fun _ => link_constSys_ne_wl 2 (by decide) (by decide)))).trans hGInv.hW)
      hSB5 (by rw [hmem5, packBits_nil, writeWords_nil])
      (by rw [hAP5, hAL5, hOP5]; dsimp only [qRaw]
          have hPosW : 0 < wordsFor w (true :: qBits).length := by unfold wordsFor; simp [show ¬ w = 0 by omega]; omega
          have hIn := hSrcBank (c.data.regs regAPtr + wordsFor w (true :: qBits).length - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          exact Or.inl (by omega))
      (by rw [hAL5]; exact hFitQL) (by rw [hAP5, hAL5]; exact hFitSrc)
      (by rw [List.length_nil, Nat.zero_add, hAL5]; exact hFitQL)
      (by rw [hOP5, List.length_nil, Nat.zero_add, hAL5]; dsimp only [qRaw]; unfold Fits; omega)
      (by rw [hAL5, ht5]; dsimp only [qRaw, List.length_cons] at hTime ⊢; omega)
  rw [hOP5, hAP5, hAL5, hmem5, List.nil_append, hQUnp] at hmem6
  have hB2 : ProgAt p (qBridgePC + 27) [.const regOutPtr qSave, .copy regOutLen regAdvSaveQLen, .const regStage gq0] := by
    simpa [streamAppendCode_length, Nat.add_assoc] using hB20
  have hB3 : ProgAt p (qBridgePC + 30) (wordShiftRight1PackCode (qBridgePC + 30)) := by simpa [streamAppendCode_length, Nat.add_assoc] using hB30
  have hB4 : ProgAt p (qBridgePC + 54) [.const regOutPtr gq0, .copy regOutLen regSrcB, .jump qUpPC] := by
    simpa [streamAppendCode_length, wordShiftRight1PackCode_length, Nat.add_assoc] using hB40
  have hSubSA : ∀ y ∈ ([regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List (Fin (linkRegs rChain r_A))), IsLinkWorkSys y := by simp [IsLinkWorkSys]
  have hSubSh : ∀ y ∈ ([regSrcB, regTmp3, regPaused, regCur, regOutPtr, regTmp1, regTmp2] : List (Fin (linkRegs rChain r_A))), IsLinkWorkSys y := by simp [IsLinkWorkSys]
  have hSub2 : ∀ y ∈ ([regOutPtr, regOutLen, regStage] : List (Fin (linkRegs rChain r_A))), IsLinkWorkSys y := by simp [IsLinkWorkSys]
  have hSL6 : s6.data.regs regAdvSaveQLen = qRaw.length := (hfr6 regAdvSaveQLen (link_not_mem_of_work hSubSA (fun _ => link_fR_ne_work _))).trans hSL5
  let seg2 : RAMProgram (linkRegs rChain r_A) := [.const regOutPtr qSave, .copy regOutLen regAdvSaveQLen, .const regStage gq0]
  have hSafe2 : StraightSafe w seg2 s6 := ⟨by change Fits w qSave; unfold Fits; omega, trivial, by change Fits w gq0; unfold Fits; omega, trivial⟩
  let s9 := straightExec seg2 s6
  have hTime6 : s6.time + (11 * (qBits.length / w) + 23) ≤ maxTime := by rw [hAL5, ht5] at ht6; dsimp only [qRaw, List.length_cons] at ht6 hTime; omega
  have e68 : ramExec (spec := spec) w p maxTime s6 = ramExec (spec := spec) w p maxTime s9 :=
    ramExec_of_straightExec ((by omega : s6.pc = qBridgePC + 27) ▸ hB2) hSafe2 (by simp [seg2]; omega)
  have hpc9 : s9.pc = qBridgePC + 30 := by rw [straightExec_pc hSafe2]; simp [seg2]; omega
  have ht9 : s9.time = s6.time + 3 := straightExec_time hSafe2
  have hq9 : s9.queries = s6.queries := straightExec_queries hSafe2
  have hmem9 : s9.data.mem = s6.data.mem := straightExec_mem_of_noStore hSafe2 rfl
  have htc9 : s9.touched = s6.touched := straightExec_touched_of_noMem hSafe2 rfl
  have hFr9_6 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage] : List _) → s9.data.regs rg = s6.data.regs rg :=
    fun rg h => straightExec_reg_of_not_mem hSafe2 h
  have hOP9 : s9.data.regs regOutPtr = qSave := by
    simp [s9, seg2, straightExec, straightStep1, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hOL9 : s9.data.regs regOutLen = qRaw.length :=
    (by simp [s9, seg2, straightExec, straightStep1, RAMData.set, regAdvSaveQLen, sysReg, fR, Function.update, Fin.ext_iff] : s9.data.regs regOutLen = s6.data.regs regAdvSaveQLen).trans hSL6
  have hSt9 : s9.data.regs regStage = gq0 := by simp [s9, seg2, straightExec, straightStep1, RAMData.set]
  have hMem6Fits : ∀ a, s6.data.mem a < 2 ^ w := fun a => by rw [hmem6]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a
  obtain ⟨s10, e9, hpc10, _, hSB10, hmem10, hq10, htc10, ht10, hfr10⟩ :=
    wordShiftRight1PackCode_exec (spec := spec) (maxTime := maxTime) hw2 hB3 s9 hpc9
      ((hFr9_6 regZero (by simp [sysReg, Fin.ext_iff])).trans ((hfr6 regZero (by simp [sysReg, Fin.ext_iff])).trans
        ((hFr5 regZero (link_not_mem_of_wl hSub5 (fun _ => link_constSys_ne_wl 0 (by decide) (by decide)))).trans hGInv.hZero)))
      ((hFr9_6 regOne (by simp [sysReg, Fin.ext_iff])).trans ((hfr6 regOne (by simp [sysReg, Fin.ext_iff])).trans
        ((hFr5 regOne (link_not_mem_of_wl hSub5 (fun _ => link_constSys_ne_wl 1 (by decide) (by decide)))).trans hGInv.hOne)))
      ((hFr9_6 regW (by simp [sysReg, Fin.ext_iff])).trans ((hfr6 regW (by simp [sysReg, Fin.ext_iff])).trans
        ((hFr5 regW (link_not_mem_of_wl hSub5 (fun _ => link_constSys_ne_wl 2 (by decide) (by decide)))).trans hGInv.hW)))
      (by rw [hOL9]; simp [qRaw]) (by rw [hOL9]; exact hFitQL) (fun j _ => by rw [hmem9]; exact hMem6Fits _)
      (by rw [hOP9, hOL9, hSt9]; dsimp only [qRaw, List.length_cons] at hSlotQ ⊢; exact Or.inl (by omega))
      (by rw [hOP9, hOL9]; dsimp only [qRaw, List.length_cons] at hSlotQ ⊢; unfold Fits; omega)
      (by rw [hSt9, hOL9]; dsimp only [qRaw, List.length_cons]; simp only [Nat.add_sub_cancel]; unfold Fits; omega)
      (by rw [hOL9, ht9]; dsimp only [qRaw, List.length_cons]; simp only [Nat.add_sub_cancel]; omega)
  have hUnpS9 : unpackWords w s9.data.mem (s9.data.regs regOutPtr) (s9.data.regs regOutLen) = qRaw := by
    rw [hOP9, hOL9, hmem9, hmem6]; exact unpackWords_writeWords_packBits hw0 c.data.mem qSave qRaw
  rw [hSt9, hUnpS9, show qRaw.drop 1 = qBits from rfl, hmem9] at hmem10
  rw [hOL9, show qRaw.length - 1 = qBits.length from rfl] at hSB10
  have hTime10 : s10.time + 3 ≤ maxTime := by
    rw [hOL9, ht9] at ht10; dsimp only [qRaw, List.length_cons] at ht10; simp only [Nat.add_sub_cancel] at ht10; omega
  let seg4 : RAMProgram (linkRegs rChain r_A) := [.const regOutPtr gq0, .copy regOutLen regSrcB]
  have hSafe4 : StraightSafe w seg4 s10 := ⟨by change Fits w gq0; unfold Fits; omega, trivial, trivial⟩
  let s12 := straightExec seg4 s10
  have e1011 : ramExec (spec := spec) w p maxTime s10 = ramExec (spec := spec) w p maxTime s12 :=
    ramExec_of_straightExec ((by omega : s10.pc = qBridgePC + 54) ▸ fun i hi => by
      have : i = 0 ∨ i = 1 := by simp [seg4] at hi; omega
      rcases this with rfl | rfl <;> [simpa [seg4] using hB4 0 (by simp); simpa [seg4] using hB4 1 (by simp)])
      hSafe4 (by simp [seg4]; omega)
  let s13 := RAMCfg.mk qUpPC s12.data (s12.time + 1) s12.queries s12.touched
  have e12 : ramExec (spec := spec) w p maxTime s12 = ramExec (spec := spec) w p maxTime s13 :=
    exec_jump s12 (by rw [straightExec_pc hSafe4]; simpa [seg4, show s10.pc + 2 = qBridgePC + 56 by omega] using hB4 2 (by simp))
      (by rw [straightExec_time hSafe4]; simp [seg4]; omega)
  have hFr12 : ∀ rg, rg ∉ ([regOutPtr, regOutLen] : List _) → s13.data.regs rg = s10.data.regs rg :=
    fun rg h => straightExec_reg_of_not_mem hSafe4 h
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regOutLen,
        regStage, regPaused, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      s13.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nSO, nSR, nSL, nOP, nOL, nSt, nPa, nSB, nCu, nT1, nT2, nT3⟩
    rw [hFr12 rg (by simp [nOP, nOL]), hfr10 rg (by simp [nSB, nT3, nPa, nCu, nOP, nT1, nT2]),
      hFr9_6 rg (by simp [nOP, nOL, nSt]), hfr6 rg (by simp [nSB, nCu, nT1, nT2, nT3]), hFr5 rg (by simp [nSO, nSR, nSL, nOP, nSB])]
  have hSubAll : ∀ y ∈ ([regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, regOutPtr, regOutLen,
      regStage, regPaused, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List (Fin (linkRegs rChain r_A))),
      IsLinkWorkOrLowFR y := by simp [IsLinkWorkOrLowFR, IsLinkWorkSys]
  have hmem13 : s13.data.mem = writeWords s6.data.mem gq0 (packBits w qBits) := (straightExec_mem_of_noStore hSafe4 rfl).trans hmem10
  have hG13 : GlobalStateInv w s13 :=
    globalStateInv_of_fr_wl hGInv hSubAll hFrAll (fun a => by rw [hmem13]; exact writeWords_packBits_lt hMem6Fits _ _ a)
      (fun addr ha => by
        dsimp only [s13] at ha; rw [straightExec_touched_of_noMem hSafe4 rfl] at ha
        have ha10 := htc10 ha; rw [hOP9, hOL9, hSt9, htc9] at ha10
        dsimp only [qRaw, List.length_cons] at hSlotQ ha10
        simp only [Nat.add_sub_cancel, Finset.mem_union, Finset.mem_Ico] at ha10
        rcases ha10 with (ha6 | _) | _
        · have ha6' := htc6 ha6; rw [hAP5, hAL5, hOP5, htc5] at ha6'
          dsimp only [qRaw, List.length_cons] at ha6'; simp only [List.length_nil, Nat.zero_add, Finset.mem_union, Finset.mem_Ico] at ha6'
          rcases ha6' with (ha0 | hJ1) | _
          · exact hGInv.hTouched addr ha0
          · have hIn := hSrcBank addr (Finset.mem_Ico.2 hJ1); omega
          · omega
        all_goals omega)
  have hPackQLen : (packBits w qRaw).length ≤ slotWords := by rw [packBits_length hw0]; exact hSlotQ
  have hPackSubLen : (packBits w qBits).length ≤ slotWords := by rw [packBits_length hw0]; exact hSlotSub
  have hFR13 : ∀ i : Fin rChain, s13.data.regs (fR i) = s5.data.regs (fR i) := fun i => by
    rw [hFr12 (fR i) (by simp [(sysReg_ne_fR 14 (by decide) i).symm, (sysReg_ne_fR 15 (by decide) i).symm]),
      hfr10 (fR i) (link_not_mem_of_work hSubSh (fun _ => link_fR_ne_work i)),
      hFr9_6 (fR i) (link_not_mem_of_work hSub2 (fun _ => link_fR_ne_work i)),
      hfr6 (fR i) (link_not_mem_of_work hSubSA (fun _ => link_fR_ne_work i))]
  refine ⟨s13, e04.trans (e5.trans (e68.trans (e9.trans (e1011.trans e12)))), hG13, rfl,
    (hFR13 _).trans hSO5, (hFR13 _).trans hSR5, (hFR13 _).trans hSL5,
    by simp [s13, s12, seg4, straightExec, straightStep1, gq0, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)],
    by simp [s13, s12, seg4, straightExec, straightStep1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regOutPtr), hSB10],
    by rw [hmem13, unpackWords_congr w qSave qRaw.length fun k hk => writeWords_out _ _ _ _ (by have := lt_of_lt_of_le hk hSlotQ; omega), hmem6]
       exact unpackWords_writeWords_packBits hw0 c.data.mem qSave qRaw,
    by rw [hmem13]; exact unpackWords_writeWords_packBits hw0 s6.data.mem gq0 qBits,
    fun addr hOutQS hOutGQ => by
      have h1 : addr < qSave ∨ qSave + slotWords ≤ addr := hOutQS
      have h2 : addr < gq0 ∨ gq0 + slotWords ≤ addr := hOutGQ
      rw [hmem13, writeWords_out _ _ _ _ (by rcases h2 with h | h; exact Or.inl h; exact Or.inr (by omega)),
        hmem6, writeWords_out _ _ _ _ (by dsimp only [qRaw] at hPackQLen; rcases h1 with h | h; exact Or.inl h; exact Or.inr (by omega))],
    by dsimp only [s13]; rw [straightExec_queries hSafe4, hq10, hq9, hq6, hq5],
    by dsimp only [s13]; rw [straightExec_time hSafe4]; rw [hAL5, ht5] at ht6; rw [hOL9, ht9] at ht10
       simp only [seg4, List.length_cons, List.length_nil] at ht6 ht10 hTime ⊢
       dsimp only [qRaw, List.length_cons] at ht6 ht10 hTime ⊢; simp only [Nat.add_sub_cancel] at ht10; omega,
    fun k => hFrAll (fA k) (link_not_mem_of_wl hSubAll (fun _ => link_fA_ne_wl k)),
    fun rg hS => hFrAll rg (link_not_mem_of_wl hSubAll (fun _ => link_savedAbove_ne_wl hS)),
    fun cls => hFrAll (capReg cls) (link_not_mem_of_wl hSubAll (fun _ => link_capReg_ne_wl cls))⟩

theorem sessQRet_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime qBridgePC qUpPC advDispPC : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)} (qRaw ansBits : List Bool)
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p qBridgePC (sessQBridgeAndRetCode w slotWords qBridgePC qUpPC advDispPC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = qBridgePC + 57) (hGInv : GlobalStateInv w c)
    (hSaveQ : unpackWords w c.data.mem (advQSaveSlot w slotWords) qRaw.length = qRaw)
    (hSaveQL : c.data.regs regAdvSaveQLen = qRaw.length) (hAnsLen : c.data.regs regALen = ansBits.length)
    (hAnsUnp : unpackWords w c.data.mem (c.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : 4 * bankSz w ≤ c.data.regs regAPtr ∧
      (c.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords 4 ≤ c.data.regs regAPtr ∧ c.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)))
    (hFitOut : Fits w (c.data.regs regAdvSaveOut + wordsFor w (qRaw.length + ansBits.length)))
    (hOutDest : ∀ x ∈ Finset.Ico (c.data.regs regAdvSaveOut) (c.data.regs regAdvSaveOut + wordsFor w (qRaw.length + ansBits.length)), x < 4 * bankSz w)
    (hSlotQ : wordsFor w qRaw.length ≤ slotWords) (hFitTot : Fits w (qRaw.length + ansBits.length))
    (hTime : c.time + (21 * (qRaw.length + ansBits.length) + 14) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = advDispPC ∧
      c'.data.regs regSrcB = (qRaw ++ ansBits).length ∧ c'.data.regs regOutLen = (qRaw ++ ansBits).length ∧
      c'.data.regs regRetIdx = c.data.regs regAdvSaveRet ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs regAdvSaveOut) (packBits w (qRaw ++ ansBits)) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (21 * (qRaw.length + ansBits.length) + 14) ∧
      (∀ k : Fin r_A, c'.data.regs (fA k) = c.data.regs (fA k)) ∧
      (∀ rg : Fin (linkRegs rChain r_A), IsSavedAbove 0 0 rg → c'.data.regs rg = c.data.regs rg) ∧
      ∀ cls : Fin 4, c'.data.regs (capReg cls) = c.data.regs (capReg cls) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  let qSave := advQSaveSlot w slotWords
  have hQSGe : 14 * bankSz w ≤ qSave := by unfold qSave advQSaveSlot slotBase; omega
  have hQSEnd : qSave + slotWords ≤ 14 * bankSz w + slotWords := by unfold qSave advQSaveSlot slotBase; omega
  dsimp only [sessQBridgeAndRetCode] at hProg
  obtain ⟨_, hRet0⟩ := ProgAt.split_append hProg
  have hRet : ProgAt p (qBridgePC + 57)
      ([.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage qSave, .copy regALen regAdvSaveQLen, .copy regAOut regAdvSaveOut] ++
       concatPackToACode (qBridgePC + 57 + 5) ++ [.copy regOutLen regSrcB, .copy regRetIdx regAdvSaveRet, .jump advDispPC]) := by
    simpa [streamAppendCode_length, wordShiftRight1PackCode_length, qSave] using hRet0
  obtain ⟨hR01, hR20⟩ := ProgAt.split_append hRet; obtain ⟨hR0, hR10⟩ := ProgAt.split_append hR01
  have hR1 : ProgAt p (qBridgePC + 62) (concatPackToACode (qBridgePC + 62)) := by simpa [Nat.add_assoc] using hR10
  have hR2 : ProgAt p (qBridgePC + 107) [.copy regOutLen regSrcB, .copy regRetIdx regAdvSaveRet, .jump advDispPC] := by
    simpa [concatPackToACode_length, Nat.add_assoc] using hR20
  let seg0 : RAMProgram (linkRegs rChain r_A) :=
    [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage qSave, .copy regALen regAdvSaveQLen, .copy regAOut regAdvSaveOut]
  have hSafe0 : StraightSafe w seg0 c := ⟨trivial, trivial, by change Fits w qSave; unfold Fits; omega, trivial, trivial, trivial⟩
  let r5 := straightExec seg0 c
  have e04 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime r5 :=
    ramExec_of_straightExec (hpc ▸ hR0) hSafe0 (by simp [seg0]; omega)
  have hpc5 : r5.pc = qBridgePC + 62 := by rw [straightExec_pc hSafe0, hpc]; rfl
  have ht5 : r5.time = c.time + 5 := straightExec_time hSafe0
  have hq5 : r5.queries = c.queries := straightExec_queries hSafe0
  have hmem5 : r5.data.mem = c.data.mem := straightExec_mem_of_noStore hSafe0 rfl
  have htc5 : r5.touched = c.touched := straightExec_touched_of_noMem hSafe0 rfl
  have hFr5 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut] : List _) → r5.data.regs rg = c.data.regs rg :=
    fun rg h => straightExec_reg_of_not_mem hSafe0 h
  have hSt5 : r5.data.regs regStage = qSave := by
    simp [r5, seg0, straightExec, straightStep1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regAOut),
      Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regALen)]
  have hAL5 : r5.data.regs regALen = qRaw.length :=
    (by simp [r5, seg0, straightExec, straightStep1, RAMData.set, regAdvSaveQLen, sysReg, fR, Function.update, Fin.ext_iff] : r5.data.regs regALen = c.data.regs regAdvSaveQLen).trans hSaveQL
  have hAO5 : r5.data.regs regAOut = c.data.regs regAdvSaveOut := by
    simp [r5, seg0, straightExec, straightStep1, RAMData.set, regAdvSaveOut, sysReg, fR, Function.update, Fin.ext_iff]
  have hOP5 : r5.data.regs regOutPtr = c.data.regs regAPtr := by
    simp [r5, seg0, straightExec, straightStep1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regAOut),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regALen), Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
  have hOL5 : r5.data.regs regOutLen = ansBits.length := by
    simp [r5, seg0, straightExec, straightStep1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regAOut),
      Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regALen), Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage),
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr), hAnsLen]
  have hWQL : wordsFor w qRaw.length ≤ wordsFor w (qRaw.length + ansBits.length) := wordsFor_mono w (Nat.le_add_right _ _)
  have hAnsEnd : c.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w := by rcases hAnsLoc.2 with _ | ⟨_, _⟩ <;> omega
  obtain ⟨r6, e5, hpc6, hSB6, hmem6, hq6, htc6, ht6, hfr6⟩ :=
    concatPackToACode_exec (spec := spec) (maxTime := maxTime) hw0 hR1 r5 hpc5
      ((hFr5 regZero (by simp [sysReg, Fin.ext_iff])).trans hGInv.hZero)
      ((hFr5 regOne  (by simp [sysReg, Fin.ext_iff])).trans hGInv.hOne)
      ((hFr5 regW    (by simp [sysReg, Fin.ext_iff])).trans hGInv.hW)
      (by rw [hSt5, hAL5, hAO5]
          by_cases hW0 : wordsFor w (qRaw.length + ansBits.length) = 0
          · omega
          · have hIn := hOutDest (c.data.regs regAdvSaveOut + wordsFor w (qRaw.length + ansBits.length) - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            exact Or.inr (by omega))
      (by rw [hAO5, hAL5, hOL5, hOP5]
          by_cases hWT0 : wordsFor w (qRaw.length + ansBits.length) = 0
          · have := wordsFor_mono w (Nat.le_add_left ansBits.length qRaw.length); omega
          · have hIn := hOutDest (c.data.regs regAdvSaveOut + wordsFor w (qRaw.length + ansBits.length) - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            have := hAnsLoc.1; exact Or.inr (by omega))
      (by rw [hAL5]; unfold Fits at hFitTot ⊢; omega) (by rw [hSt5, hAL5]; unfold Fits; omega)
      (by rw [hOL5]; unfold Fits at hFitTot ⊢; omega) (by rw [hOP5, hOL5]; unfold Fits; omega)
      (by rw [hAL5, hOL5]; exact hFitTot) (by rw [hAO5, hAL5, hOL5]; exact hFitOut) (by rw [hAL5, hOL5, ht5]; omega)
  have hUnpQ5 : unpackWords w r5.data.mem (r5.data.regs regStage) (r5.data.regs regALen) = qRaw := by rw [hmem5, hSt5, hAL5]; exact hSaveQ
  have hUnpO5 : unpackWords w r5.data.mem (r5.data.regs regOutPtr) (r5.data.regs regOutLen) = ansBits := by rw [hmem5, hOP5, hOL5]; exact hAnsUnp
  rw [hUnpQ5, hUnpO5] at hSB6 hmem6; rw [hAO5, hmem5] at hmem6
  have hSubAllWL : ∀ y ∈ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx,
      regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List (Fin (linkRegs rChain r_A))), IsLinkWorkOrLowFR y := by simp [IsLinkWorkOrLowFR, IsLinkWorkSys]
  have hSubR5 : ∀ y ∈ ([regOutPtr, regOutLen, regStage, regALen, regAOut] : List (Fin (linkRegs rChain r_A))), IsLinkWorkSys y := by simp [IsLinkWorkSys]
  have hSubSA : ∀ y ∈ ([regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List (Fin (linkRegs rChain r_A))), IsLinkWorkSys y := by simp [IsLinkWorkSys]
  have hSR6 : r6.data.regs regAdvSaveRet = c.data.regs regAdvSaveRet :=
    (hfr6 regAdvSaveRet (link_not_mem_of_work hSubSA (fun _ => link_fR_ne_work _))).trans (hFr5 regAdvSaveRet (link_not_mem_of_work hSubR5 (fun _ => link_fR_ne_work _)))
  have hTime6 : r6.time + 3 ≤ maxTime := by rw [hAL5, hOL5, ht5] at ht6; omega
  let seg2 : RAMProgram (linkRegs rChain r_A) := [.copy regOutLen regSrcB, .copy regRetIdx regAdvSaveRet]
  have hSafe2 : StraightSafe w seg2 r6 := ⟨trivial, trivial, trivial⟩
  let r8 := straightExec seg2 r6
  have e67 : ramExec (spec := spec) w p maxTime r6 = ramExec (spec := spec) w p maxTime r8 :=
    ramExec_of_straightExec ((by omega : r6.pc = qBridgePC + 107) ▸ fun i hi => by
      have : i = 0 ∨ i = 1 := by simp [seg2] at hi; omega
      rcases this with rfl | rfl <;> [simpa [seg2] using hR2 0 (by simp); simpa [seg2] using hR2 1 (by simp)])
      hSafe2 (by simp [seg2]; omega)
  let r9 := RAMCfg.mk advDispPC r8.data (r8.time + 1) r8.queries r8.touched
  have e8 : ramExec (spec := spec) w p maxTime r8 = ramExec (spec := spec) w p maxTime r9 :=
    exec_jump r8 (by rw [straightExec_pc hSafe2]; simpa [seg2, show r6.pc + 2 = qBridgePC + 109 by omega] using hR2 2 (by simp))
      (by rw [straightExec_time hSafe2]; simp [seg2]; omega)
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      r9.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nOP, nOL, nSt, nAL, nAO, nRI, nSB, nCu, nT1, nT2, nT3⟩
    dsimp only [r9, r8, seg2, straightExec, straightStep1, RAMData.set]
    rw [Function.update_of_ne nRI, Function.update_of_ne nOL, hfr6 rg (by simp [nSB, nCu, nT1, nT2, nT3]), hFr5 rg (by simp [nOP, nOL, nSt, nAL, nAO])]
  have hmem9 : r9.data.mem = writeWords c.data.mem (c.data.regs regAdvSaveOut) (packBits w (qRaw ++ ansBits)) :=
    (straightExec_mem_of_noStore hSafe2 rfl).trans hmem6
  have hG9 : GlobalStateInv w r9 :=
    globalStateInv_of_fr_wl hGInv hSubAllWL hFrAll (fun a => by rw [hmem9]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a)
      (fun addr ha => by
        dsimp only [r9] at ha; rw [straightExec_touched_of_noMem hSafe2 rfl] at ha
        have ha6 := htc6 ha; rw [hSt5, hAL5, hOP5, hOL5, hAO5, htc5] at ha6; simp only [Finset.mem_union, Finset.mem_Ico] at ha6
        rcases ha6 with ((ha0 | _) | _) | hD
        · exact hGInv.hTouched addr ha0
        · omega
        · omega
        · have hIn := hOutDest addr (Finset.mem_Ico.2 hD); omega)
  exact ⟨r9, e04.trans (e5.trans (e67.trans e8)), hG9, rfl,
    by simp [r9, r8, seg2, straightExec, straightStep1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regRetIdx),
        Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regOutLen), hSB6],
    by simp [r9, r8, seg2, straightExec, straightStep1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regRetIdx), hSB6],
    (by simp [r9, r8, seg2, straightExec, straightStep1, RAMData.set, regAdvSaveRet, sysReg, fR, Function.update, Fin.ext_iff] : r9.data.regs regRetIdx = r6.data.regs regAdvSaveRet).trans hSR6,
    hmem9, by dsimp only [r9]; rw [straightExec_queries hSafe2, hq6, hq5],
    by dsimp only [r9]; rw [straightExec_time hSafe2]; rw [hAL5, hOL5, ht5] at ht6; simp [seg2]; omega,
    fun k => hFrAll (fA k) (link_not_mem_of_wl hSubAllWL (fun _ => link_fA_ne_wl k)),
    fun rg hS => hFrAll rg (link_not_mem_of_wl hSubAllWL (fun _ => link_savedAbove_ne_wl hS)),
    fun cls => hFrAll (capReg cls) (link_not_mem_of_wl hSubAllWL (fun _ => link_capReg_ne_wl cls))⟩

end HubEnvAndSessBridge

/-! ## §3B. Stage-2 Coroutine Code & `CoupPureQB` Execution Engine (`stage2Sub_exec_foldQB`) -/

section Stage2SubEngine

private theorem ramDataFits_of_stepWithin_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data := by
  unfold ramStepWithin at hMem
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hMem
  · rw [hp] at hMem
    dsimp only at hMem
    split_ifs at hMem with hPre
    · rw [mem_support_bind_iff] at hMem
      obtain ⟨st, hst, hPost⟩ := hMem
      cases st with
      | fault => simp at hPost
      | halt _ _ =>
          dsimp only at hPost
          split_ifs at hPost <;> simp at hPost
      | next c₁ =>
          dsimp only at hPost
          split_ifs at hPost with hT
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hPost
            subst hPost
            exact (ramDataFits_ramStep hFits hst).1 _ rfl
          · simp at hPost
    · simp at hMem

private theorem ramDataFits_of_halt_stepWithin_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {out : List Bool}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.halt out c' ∈
      support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data := by
  unfold ramStepWithin at hMem
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hMem
  · rw [hp] at hMem
    dsimp only at hMem
    split_ifs at hMem with hPre
    · rw [mem_support_bind_iff] at hMem
      obtain ⟨st, hst, hPost⟩ := hMem
      cases st with
      | fault => simp at hPost
      | next _ =>
          dsimp only at hPost
          split_ifs at hPost <;> simp at hPost
      | halt o₁ c₁ =>
          dsimp only at hPost
          split_ifs at hPost with hT
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hPost
            rcases hPost with ⟨rfl, rfl⟩
            exact (ramDataFits_ramStep hFits hst).2 _ _ rfl
          · simp at hPost
    · simp at hMem

private theorem getElem_advDispLeaves_local {r_A r : ℕ} (embA : Fin r_A → Fin r) (advBasePC : ℕ)
    (qSites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A))
    {k : ℕ} (hk : k < qSites.length)
    {pc : ℕ} {ptr len outR outLen : Fin r_A}
    (hSite : qSites[k] = (pc, ptr, len, outR, outLen)) :
    (advDispLeaves embA advBasePC qSites)[k]'(by simp [advDispLeaves, hk]) =
      (embA outLen, advBasePC + pc + 1) := by
  simp [advDispLeaves, List.getElem_map, hSite]

theorem compileAdvUnit_length_indep {r_A : ℕ} (p_A : RAMProgram r_A)
    (basePC qB hD flt : ℕ) :
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1
      regSrcB basePC qB hD flt p_A).length =
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1
      regSrcB 0 0 0 0 p_A).length := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  have hBT : ∀ (f idx d1 d2 : ℕ) (ls1 ls2 : List (Fin (linkRegs rChain r_A) × ℕ)), ls1.length = ls2.length →
      (binTreeAux regRetIdx regTmp1 regSrcB f idx d1 ls1).length =
      (binTreeAux regRetIdx regTmp1 regSrcB f idx d2 ls2).length := by
    intro f; induction f with
    | zero => intro idx d1 d2 ls1 ls2 hlen; rcases ls1 with _ | ⟨_, _ | _⟩ <;> rcases ls2 with _ | ⟨_, _ | _⟩ <;> simp [binTreeAux] at hlen ⊢
    | succ f ih =>
        intro idx d1 d2 ls1 ls2 hlen
        rcases ls1 with _ | ⟨a1, _ | ⟨b1, t1⟩⟩ <;> rcases ls2 with _ | ⟨a2, _ | ⟨b2, t2⟩⟩
        all_goals try (simp at hlen; done)
        all_goals try rfl
        have htLen : t1.length = t2.length := by simpa using hlen
        have hEq : (a1 :: b1 :: t1).length = (a2 :: b2 :: t2).length := hlen
        have h1 := ih (idx + (a1 :: b1 :: t1).length / 2) (d1 + 2) (d2 + 2)
          ((a1 :: b1 :: t1).drop ((a1 :: b1 :: t1).length / 2)) ((a2 :: b2 :: t2).drop ((a2 :: b2 :: t2).length / 2)) (by simp [hEq])
        have h2 := ih idx
          (d1 + 2 + (binTreeAux regRetIdx regTmp1 regSrcB f (idx + (a1 :: b1 :: t1).length / 2) (d1 + 2) ((a1 :: b1 :: t1).drop ((a1 :: b1 :: t1).length / 2))).length)
          (d2 + 2 + (binTreeAux regRetIdx regTmp1 regSrcB f (idx + (a2 :: b2 :: t2).length / 2) (d2 + 2) ((a2 :: b2 :: t2).drop ((a2 :: b2 :: t2).length / 2))).length)
          ((a1 :: b1 :: t1).take ((a1 :: b1 :: t1).length / 2)) ((a2 :: b2 :: t2).take ((a2 :: b2 :: t2).length / 2)) (by simp [hEq])
        simp only [binTreeAux, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h1 h2 ⊢
        rw [htLen] at h1 h2 ⊢; rw [h2, h1]
  dsimp only [compileAdvUnit]
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]
  exact congrArg _ (hBT _ 0 _ _ _ _ (by simp [advDispLeaves]))

private theorem head_false_of_decode_inl {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    ∃ tl : List Bool, bs = false :: tl := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · exact ⟨tl, rfl⟩
    · simp [BitCodec.decode] at h

private theorem tail_of_decode_inr {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {b : β}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inr b, rem)) :
    ∃ tl : List Bool, bs = true :: tl ∧ BitCodec.decode (α := β) tl = some (b, rem) := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp [BitCodec.decode] at h
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', r'⟩, hb, heq⟩ := h
      cases heq
      exact ⟨tl, rfl, hb⟩

theorem isQueryBoundP_of_ansAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ) {α : Type}
    (X : OracleComp (unifSpec + W) α)
    (P : (unifSpec + W).Domain → Prop) [DecidablePred P] :
    ∀ {m : ℕ},
      IsQueryBoundP X P m →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansB) X) P m := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i mx ih =>
      intro m hB
      rw [isQueryBoundP_query_bind_iff] at hB
      rw [simulateQ_bind, simulateQ_spec_query]
      rcases i with u | q
      · dsimp only [restrictAnsAt]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansB).query (.inl u)) >>= _) P m
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨hB.1, fun v => ih v (hB.2 v)⟩
      · dsimp only [restrictAnsAt]
        rw [bind_map_left]
        change IsQueryBoundP
          (liftM ((unifSpec + specAnsAt W ansB).query (Sum.inr q)) >>= _) P m
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨hB.1, fun a => ih a.1 (hB.2 a.1)⟩

private theorem isQueryBoundP_fst_of_bind_local {ι : Type} {spec : OracleSpec ι}
    {α β : Type} {x : OracleComp spec α} {f : α → OracleComp spec β}
    {P : ι → Prop} [DecidablePred P] :
    ∀ {m : ℕ}, IsQueryBoundP (x >>= f) P m → IsQueryBoundP x P m := by
  induction x using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i mx ih =>
      intro m h
      rw [bind_assoc] at h
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

private theorem isQueryBoundP_bind_zero_local {ι : Type} {spec : OracleSpec ι}
    {α β : Type} {x : OracleComp spec α} {f : α → OracleComp spec β}
    {P : ι → Prop} [DecidablePred P]
    (hx : IsQueryBoundP x P 0)
    (hf : ∀ a ∈ support x, IsQueryBoundP (f a) P 0) :
    IsQueryBoundP (x >>= f) P 0 := by
  induction x using OracleComp.inductionOn with
  | pure a =>
      rw [pure_bind]
      exact hf a (by simp)
  | query_bind i mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hx
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      have hNP : ¬ P i := hx.1.resolve_right (by omega)
      refine ⟨Or.inl hNP, fun u => ?_⟩
      simp only [hNP, ↓reduceIte]
      exact ih u (by simpa [hNP] using hx.2 u) fun a ha =>
        hf a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)

private theorem restrictAnsAt_ramStepWithin_eq_of_halts_local {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S fuel : ℕ} {p : RAMProgram r}
    {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (hH : ramRunHaltsAt W w p T Q S ansB memOK post (fuel + 1) c)
    (hT : T ≤ T') :
    c.time < T ∧
    simulateQ (restrictAnsAt (spec := W) ansB)
      (ramStepWithin (spec := W) w RAMMacros.none T' p c) =
    simulateQ (restrictAnsAt (spec := W) ansB)
      (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
  have hNoFault : RAMStep.fault ∉
      supportAnsAt (spec := W) ansB (ramStepWithin (spec := W) w RAMMacros.none T p c) :=
    fun hf => hH.2.2.2.2.2 .fault hf
  rcases hp : p[c.pc]? with _ | instr
  · exfalso; apply hNoFault
    unfold supportAnsAt
    simp [ramStepWithin, hp]
  · by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
    · have hPosPre : 0 < ramInstrPreCost w RAMMacros.none instr c.data.regs := by
        cases instr <;> (dsimp [ramInstrPreCost]; omega)
      have hPre' : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T' :=
        le_trans hPre hT
      refine ⟨by omega, ?_⟩
      simp only [ramStepWithin, hp, hPre, hPre', ↓reduceIte, simulateQ_bind]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
      cases st with
      | fault => rfl
      | next c' =>
          dsimp only
          by_cases hPost : c'.time ≤ T
          · have hPost' : c'.time ≤ T' := le_trans hPost hT
            simp [hPost, hPost']
          · exfalso; apply hNoFault
            unfold supportAnsAt
            simp only [ramStepWithin, hp, hPre, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]
            exact ⟨.next c', hst, by simp [hPost]⟩
      | halt out c' =>
          dsimp only
          by_cases hPost : c'.time ≤ T
          · have hPost' : c'.time ≤ T' := le_trans hPost hT
            simp [hPost, hPost']
          · exfalso; apply hNoFault
            unfold supportAnsAt
            simp only [ramStepWithin, hp, hPre, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]
            exact ⟨.halt out c', hst, by simp [hPost]⟩
    · exfalso; apply hNoFault
      unfold supportAnsAt
      simp [ramStepWithin, hp, hPre]

theorem restrictAnsAt_ramExec_eq_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S : ℕ} {p : RAMProgram r}
    {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    (hT : T ≤ T') :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansB memOK post fuel c →
      simulateQ (restrictAnsAt (spec := W) ansB) (ramExec (spec := W) w p T' c) =
      simulateQ (restrictAnsAt (spec := W) ansB) (ramExec (spec := W) w p T c)
  | 0, _, hH => False.elim hH
  | fuel + 1, c, hH => by
      obtain ⟨hLtT, hStepEq⟩ := restrictAnsAt_ramStepWithin_eq_of_halts_local hH hT
      have hLtT' : c.time < T' := lt_of_lt_of_le hLtT hT
      rw [ramExec_step w p T' c hLtT', ramExec_step w p T c hLtT,
        simulateQ_bind, simulateQ_bind, hStepEq]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
      have hNext := hH.2.2.2.2.2 st hst
      cases st with
      | fault => exact False.elim hNext
      | halt _ _ => rfl
      | next c' => exact restrictAnsAt_ramExec_eq_of_halts_le hT hNext

/-- Per-query step glue for `.query` instructions in Stage-1 / Stage-2 (`≤ 595` steps, plus `12 * dw`
words on `MPrimGA` queries and `stage2SessExtraGlue` on `SessGA` queries). -/
@[expose] def stage2PrimQueryGlue : ℕ := 595

/-- Additional per-`SessGA`-query bit-copy glue in Stage-2 (`54 * (n_sess + 1) + 21 * nAns + 10`). -/
@[expose] def stage2SessExtraGlue (n_sess nAns : ℕ) : ℕ :=
  54 * (n_sess + 1) + 21 * nAns + 10

/-- Context-independent Stage-2 coroutine code (`1 + unitLen + 117` instructions):
1. `[ .store regZero regZero ]` at `basePC` (`entryOff = 0`): sets `mem[0] := 0` to match
   `ramLoad w (encSt o.2) []` on top of `snapInitP0 w (encSt o.2)`.
2. `compileAdvUnit` on `p₂` at `basePC + 1` (`qStubPC := qRouterPC`, `haltStubPC := hDonePC`).
3. `qRouter2Code (regHubCaller hrChain) 0 (max 21 (midPrimPC - midMinus)) sessBridgePC` (`5` instrs).
4. `[ .copy regSrcB regOutLen, .jump dispPC ]` at `primRetPC = qRouterPC + 5` (`callerID = 0`).
5. `sessQBridgeAndRetCode w slotWords sessBridgePC qUpPC dispPC` (`110` instrs; `qRetOff` at `+57`). -/
@[expose] def stage2SubCode {r_A : ℕ}
    (w slotWords midMinus : ℕ) (p₂ : RAMProgram r_A)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitBasePC := basePC + 1
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₂).length
  let qRouterPC := unitBasePC + unitLen
  let sessBridgePC := qRouterPC + 7
  let dispPC := advDispBasePC unitBasePC p₂
  [ .store regZero regZero ] ++
  compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    unitBasePC qRouterPC hDonePC faultPC p₂ ++
  qRouter2Code (regHubCaller hrChain) 0 (max 21 (midPrimPC - midMinus)) sessBridgePC ++
  [ .copy regSrcB regOutLen,
    .jump dispPC ] ++
  sessQBridgeAndRetCode w slotWords sessBridgePC qUpPC dispPC

theorem stage2SubCode_length {r_A : ℕ}
    (w slotWords midMinus : ℕ) (p₂ : RAMProgram r_A)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    let embA := fA (r_R := rChain) (r_A := r_A)
    let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      0 0 0 0 p₂).length
    (stage2SubCode w slotWords midMinus p₂ basePC qUpPC hDonePC midPrimPC faultPC).length =
      unitLen + 118 := by
  intro embA unitLen
  dsimp only [stage2SubCode]
  have hUL := compileAdvUnit_length_indep p₂ (basePC + 1)
    (basePC + 1 + unitLen) hDonePC faultPC
  simp only [List.length_append, List.length_cons, List.length_nil,
    qRouter2Code_length, sessQBridgeAndRetCode_length]
  dsimp only [embA, unitLen] at hUL ⊢
  omega

theorem stage2SubCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords midMinus : ℕ) (p₂ : RAMProgram r_A)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hHD : tgtOK hDonePC) (hFlt : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t)
    (hGe21 : ∀ t, 21 ≤ t → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (stage2SubCode w slotWords midMinus p₂ basePC qUpPC hDonePC midPrimPC faultPC) := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitBasePC := basePC + 1
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₂).length
  let qRouterPC := unitBasePC + unitLen
  let sessBridgePC := qRouterPC + 7
  let dispPC := advDispBasePC unitBasePC p₂
  have p20 : isProtectedCapReg (regSrcB (r_R := rChain) (r_A := r_A)) = false := rfl
  have pHC : (!isProtectedCapReg (regHubCaller (r_A := r_A) hrChain)) = true := by
    simp [regHubCaller, not_isProtectedCapReg_fR]
  have hDispGe : basePC ≤ dispPC := by unfold dispPC advDispBasePC; omega
  dsimp only [stage2SubCode]
  refine progAllowed_append
    (progAllowed_append
      (progAllowed_append
        (progAllowed_append ?_ ?_)
        ?_)
      ?_)
    ?_
  · simp [ProgAllowed, InstrAllowed]
  · exact compileAdvUnit_progAllowed embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      unitBasePC qRouterPC hDonePC faultPC p₂
      (fun k => by simp [embA, not_isProtectedCapReg_fA])
      rfl rfl rfl rfl rfl
      (hGe _ (by omega)) hHD hFlt (fun t ht => hGe t (by omega))
  · exact qRouter2Code_progAllowed _ 0 (max 21 (midPrimPC - midMinus)) sessBridgePC
      pHC (hGe21 _ (Nat.le_max_left _ _)) (hGe _ (by omega))
  · have hDispTgt : tgtOK (advDispBasePC (basePC + 1) p₂) := hGe dispPC hDispGe
    simp [ProgAllowed, InstrAllowed, p20, hDispTgt]
  · exact sessQBridgeAndRetCode_progAllowed w slotWords sessBridgePC qUpPC dispPC
      hQUp (hGe dispPC hDispGe) (fun t ht1 _ => hGe t (by omega))

theorem stage2SubCode_instrBits_le {r_A w slotWords midMinus : ℕ}
    (G_geom : BankGeom w slotWords) (p₂ : RAMProgram r_A)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + ((compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 118) + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFlt : faultPC < immCapC) :
    ((stage2SubCode w slotWords midMinus p₂ basePC qUpPC hDonePC midPrimPC faultPC).map
      ramInstrBits).sum ≤
    512 * (p₂.map ramInstrBits).sum + 62000 := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitBasePC := basePC + 1
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₂).length
  let qRouterPC := unitBasePC + unitLen
  let sessBridgePC := qRouterPC + 7
  let dispPC := advDispBasePC unitBasePC p₂
  have h198 : immCapC ≤ 2 ^ 198 := by unfold immCapC; decide
  have hUL := compileAdvUnit_length_indep p₂ unitBasePC qRouterPC hDonePC faultPC
  have hU := compileAdvUnit_instrSum_le_chain unitBasePC qRouterPC hDonePC faultPC p₂
    (by dsimp only [embA, unitBasePC, qRouterPC, unitLen] at hUL hEnd ⊢; rw [hUL]; omega)
    (by dsimp only [qRouterPC, unitBasePC, unitLen, embA] at hEnd ⊢; omega)
    (by omega) (by omega)
  have hDispLe : dispPC ≤ unitBasePC + unitLen := by
    have hUL0 : unitLen = (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        unitBasePC qRouterPC hDonePC faultPC p₂).length := hUL.symm
    rw [hUL0]
    unfold dispPC advDispBasePC compileAdvUnit
    simp only [List.length_append, compileAdvBodyAux_length,
      compileQueryStubsAux_length, compileHaltStubs_length]
    omega
  have hDispLt : dispPC < immCapC := by
    dsimp only [unitBasePC, unitLen, embA] at hDispLe hEnd
    omega
  have h21Lt : (21 : ℕ) < immCapC := by unfold immCapC; decide
  have hMaxLt : max 21 (midPrimPC - midMinus) < immCapC :=
    max_lt h21Lt (lt_of_le_of_lt (Nat.sub_le _ _) hMid)
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hSmStore : ProgSmallC ([ .store regZero regZero ] : RAMProgram (linkRegs rChain r_A)) := by
    simp [ProgSmallC, InstrSmallC, regSmall_sys]
  have hSmRtr : ProgSmallC
      (qRouter2Code (regHubCaller (r_A := r_A) hrChain) 0
        (max 21 (midPrimPC - midMinus)) sessBridgePC) :=
    qRouter2Code_progSmallC _ 0 _ _ (regSmall_fR_chain _) c0 hMaxLt
      (by dsimp only [sessBridgePC, qRouterPC, unitBasePC, unitLen, embA] at hEnd ⊢; omega)
  have hSmRet : ProgSmallC
      ([ .copy regSrcB regOutLen, .jump dispPC ] : RAMProgram (linkRegs rChain r_A)) := by
    simp [ProgSmallC, InstrSmallC, regSmall_sys, hDispLt]
  have hSmBr : ProgSmallC (sessQBridgeAndRetCode (r_A := r_A) w slotWords sessBridgePC qUpPC dispPC) :=
    sessQBridgeAndRetCode_progSmallC G_geom
      (by dsimp only [sessBridgePC, qRouterPC, unitBasePC, unitLen, embA] at hEnd ⊢; omega)
      hQUp hDispLt
  have hBStore := ramInstrBits_sum_le_of_progSmallC hSmStore
  have hBRtr := ramInstrBits_sum_le_of_progSmallC hSmRtr
  have hBRet := ramInstrBits_sum_le_of_progSmallC hSmRet
  have hBBr := ramInstrBits_sum_le_of_progSmallC hSmBr
  rw [qRouter2Code_length] at hBRtr
  rw [sessQBridgeAndRetCode_length] at hBBr
  dsimp only [List.length] at hBStore hBRet
  dsimp only [stage2SubCode]
  simp only [List.map_append, List.sum_append]
  dsimp only [embA, unitBasePC, qRouterPC, sessBridgePC, dispPC, unitLen] at hU hBStore hBRtr hBRet hBBr ⊢
  omega

private theorem allGameQueriesShortAt_bind_local {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {n_G : ℕ} {α β : Type}
    {x : OracleComp (unifSpec + (Prim + G)) α}
    {f : α → OracleComp (unifSpec + (Prim + G)) β}
    (hx : AllGameQueriesShortAt Prim G bPrim ansG n_G x)
    (hf : ∀ a ∈ supportAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG) x,
      AllGameQueriesShortAt Prim G bPrim ansG n_G (f a)) :
    AllGameQueriesShortAt Prim G bPrim ansG n_G (x >>= f) := by
  induction x using OracleComp.inductionOn with
  | pure a =>
      rw [pure_bind]
      exact hf a (by simp [supportAnsAt])
  | query_bind q mx ih =>
      rw [bind_assoc]
      rcases q with u | (pq | gq)
      · change AllGameQueriesShortAt Prim G bPrim ansG n_G
          (OracleComp.queryBind (.inl u) fun r => mx r >>= f)
        exact fun r => ih r (hx r) fun a ha => hf a (by
          unfold supportAnsAt at ha ⊢
          rw [simulateQ_bind, mem_support_bind_iff]
          exact ⟨r, by simp [restrictAnsAt], ha⟩)
      · change AllGameQueriesShortAt Prim G bPrim ansG n_G
          (OracleComp.queryBind (.inr (.inl pq)) fun r => mx r >>= f)
        exact fun r hr => ih r (hx r hr) fun a ha => hf a (by
          unfold supportAnsAt at ha ⊢
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictAnsAt]
          rw [bind_map_left, mem_support_bind_iff]
          exact ⟨⟨r, (shortAnsAt_sum_inl_iff bPrim ansG pq r).2 hr⟩, by simp, ha⟩)
      · change AllGameQueriesShortAt Prim G bPrim ansG n_G
          (OracleComp.queryBind (.inr (.inr gq)) fun r => mx r >>= f)
        exact ⟨hx.1, fun r hr => ih r (hx.2 r hr) fun a ha => hf a (by
          unfold supportAnsAt at ha ⊢
          rw [simulateQ_bind, simulateQ_spec_query]
          dsimp only [restrictAnsAt]
          rw [bind_map_left, mem_support_bind_iff]
          exact ⟨⟨r, (shortAnsAt_sum_inr_iff bPrim ansG gq r).2 hr⟩, by simp, ha⟩)⟩

theorem allGameQueriesShortAt_evalPhase2 {Pt : Type} [BitCodec Pt]
    {r_A ℓ w T₂ Q_A Sp n_sess nAns : ℕ}
    (hw0 : 0 < w)
    (p₂ : RAMProgram r_A) (snap₁ : RAMSnapshot r_A) (dOut : Bool)
    (hHalts₂ : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ Q_A Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      snap₁ [])
    (hCanon₂ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
      p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      snap₁ []) :
    AllGameQueriesShortAt (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) n_sess
      (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ snap₁ [] >>=
        fun out => pure (decodeOrDefault dOut out)) := by
  obtain ⟨c₀, hLoad₀, hH₀⟩ := hHalts₂
  have hC₀ := hCanon₂ c₀ hLoad₀
  have hLoop : ∀ (fuel : ℕ) (c : RAMCfg r_A),
      ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ Q_A Sp
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        (fun touched => ∀ a ∈ touched, a < 4 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (fun rawLen bs =>
          match bs with
          | false :: _ => True
          | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
        p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) fuel c →
      AllGameQueriesShortAt (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) n_sess
        (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c) := by
    intro fuel
    induction fuel with
    | zero => intro _ hH; exact False.elim hH
    | succ fuel ih =>
        intro c hH ⟨hCHere, hCNext⟩
        obtain ⟨hLt, _⟩ := restrictAnsAt_ramStepWithin_eq_of_halts_local hH le_rfl
        rw [ramExec_step w p₂ T₂ c hLt]
        have hStepShort : AllGameQueriesShortAt (MPrimGA ℓ Pt) (SessGA ℓ)
            (mprimAnsBudget ℓ) (fun _ => nAns) n_sess
            (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₂ p₂ c) := by
          unfold ramStepWithin
          rcases hp : p₂[c.pc]? with _ | instr
          · simp [AllGameQueriesShortAt]
          · simp only [hp] at hCHere ⊢
            split_ifs with hPre
            · unfold ramStep
              simp only [hp]
              cases instr with
              | rand d s =>
                  rw [bind_assoc]
                  exact allGameQueriesShortAt_bind_local (fun _ => trivial) fun _ _ => by
                    repeat' split_ifs <;> simp [AllGameQueriesShortAt]
              | query ptr len outR outLen =>
                  dsimp only
                  split_ifs with hFitIn
                  · rcases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                        _ | ⟨q_sum, rem⟩
                    · trivial
                    · rcases q_sum with pq | sq
                      · rw [bind_assoc]
                        exact allGameQueriesShortAt_bind_local (fun _ _ => trivial) fun _ _ => by
                          repeat' split_ifs <;> simp [AllGameQueriesShortAt]
                      · obtain ⟨tl, hBsEq, hDecSq⟩ := tail_of_decode_inr hDec
                        simp only [ramInstrPreCost] at hPre
                        have hQB := hCHere (by omega)
                        rw [hBsEq] at hQB
                        obtain ⟨hRawLe, sq', hConsEq⟩ := hQB
                        injection hConsEq with _ hTlEq
                        rw [hTlEq, ← List.append_nil (BitCodec.encode sq'),
                          (lawful_sessG_domain ℓ) sq' []] at hDecSq
                        simp only [Option.some.injEq, Prod.mk.injEq] at hDecSq
                        rcases hDecSq with ⟨rfl, _⟩
                        have hRawLen : (unpackWords w c.data.mem (c.data.regs ptr)
                            (c.data.regs len)).length = c.data.regs len :=
                          unpackWords_length hw0 _ _ _
                        rw [hBsEq, hTlEq, List.length_cons] at hRawLen
                        rw [bind_assoc]
                        exact allGameQueriesShortAt_bind_local
                          ⟨by omega, fun _ _ => trivial⟩
                          fun _ _ => by repeat' split_ifs <;> simp [AllGameQueriesShortAt]
                  · trivial
              | «macro» _ _ _ _ _ =>
                  simp only [RAMMacros.none, simulateQ_pure, pure_bind]
                  repeat' split_ifs <;> simp [AllGameQueriesShortAt]
              | _ =>
                  try simp only [pure_bind]
                  repeat' split_ifs <;> simp [AllGameQueriesShortAt]
            · trivial
        exact allGameQueriesShortAt_bind_local hStepShort fun st hst => by
          have hN := hH.2.2.2.2.2 st hst
          have hCN := hCNext st hst
          cases st with
          | fault => exact False.elim hN
          | halt _ _ => trivial
          | next c' => exact ih c' hN hCN
  have hExEq : (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        p₂ T₂ snap₁ [] >>= fun out => pure (decodeOrDefault dOut out)) =
      (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c₀ >>= fun res =>
        match res with
        | some (out, _) => pure (decodeOrDefault dOut out)
        | none => pure (decodeOrDefault dOut [])) := by
    unfold evalRAMPhase
    rw [ramRunPhase_eq_ramExec, hLoad₀]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
    refine bind_congr fun res => ?_
    cases res <;> rfl
  rw [hExEq]
  exact allGameQueriesShortAt_bind_local (hLoop T₂ c₀ hH₀ hC₀) fun res _ => by
    cases res <;> trivial

private theorem compileAdvUnit_progDisp {r_A : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    {unitBasePC qPC hPC faultPC : ℕ} {p_A : RAMProgram r_A}
    (hProgUnit : ProgAt p unitBasePC
      (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        unitBasePC qPC hPC faultPC p_A)) :
    ProgAt p (advDispBasePC unitBasePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length)
        0 (advDispBasePC unitBasePC p_A) (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC (advQuerySitesAux 0 p_A))) := by
  dsimp only [compileAdvUnit] at hProgUnit
  obtain ⟨_, hP3⟩ := ProgAt.split_append hProgUnit
  simpa [advDispBasePC, List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length, Nat.add_assoc] using hP3

private theorem stage2Sub_prog_split
    {r_A w slotWords midMinus basePC qUpPC hDonePC midPrimPC faultPC : ℕ}
    {p₂ : RAMProgram r_A} {p : RAMProgram (linkRegs rChain r_A)}
    (hProg : ProgAt p basePC (stage2SubCode w slotWords midMinus p₂ basePC qUpPC hDonePC midPrimPC faultPC)) :
    let embA := fA (r_R := rChain) (r_A := r_A)
    let unitBasePC := basePC + 1
    let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length
    let qRouterPC := unitBasePC + unitLen
    let primRetPC := qRouterPC + 5
    let sessBridgePC := qRouterPC + 7
    let dispPC := advDispBasePC unitBasePC p₂
    ProgAt p basePC [.store regZero regZero] ∧
    ProgAt p unitBasePC (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB unitBasePC qRouterPC hDonePC faultPC p₂) ∧
    ProgAt p qRouterPC (qRouter2Code (regHubCaller hrChain) 0 (max 21 (midPrimPC - midMinus)) sessBridgePC) ∧
    ProgAt p primRetPC [.copy regSrcB regOutLen, .jump dispPC] ∧
    ProgAt p sessBridgePC (sessQBridgeAndRetCode w slotWords sessBridgePC qUpPC dispPC) ∧
    ProgAt p dispPC (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p₂).length)
      0 dispPC (advDispLeaves embA unitBasePC (advQuerySitesAux 0 p₂))) := by
  let embA := fA (r_R := rChain) (r_A := r_A); let unitBasePC := basePC + 1
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length
  let qRouterPC := unitBasePC + unitLen; let primRetPC := qRouterPC + 5; let sessBridgePC := qRouterPC + 7
  have hUL := compileAdvUnit_length_indep p₂ unitBasePC qRouterPC hDonePC faultPC
  dsimp only [stage2SubCode] at hProg
  obtain ⟨hP0123, hProgBr0⟩ := ProgAt.split_append hProg; obtain ⟨hP012, hProgPR0⟩ := ProgAt.split_append hP0123
  obtain ⟨hP01, hProgRtr0⟩ := ProgAt.split_append hP012; obtain ⟨hProgStore, hProgUnit0⟩ := ProgAt.split_append hP01
  have hProgUnit : ProgAt p unitBasePC
      (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB unitBasePC qRouterPC hDonePC faultPC p₂) := by
    simpa [unitBasePC] using hProgUnit0
  dsimp only [unitBasePC, qRouterPC, unitLen, embA] at hUL
  simp only [List.length_append, List.length_cons, List.length_nil, qRouter2Code_length, hUL] at hProgRtr0 hProgPR0 hProgBr0
  exact ⟨hProgStore, hProgUnit,
    by convert hProgRtr0 using 1; dsimp [qRouterPC, unitBasePC, unitLen, embA]; omega,
    by convert hProgPR0 using 1; dsimp [primRetPC, qRouterPC, unitBasePC, unitLen, embA]; omega,
    by convert hProgBr0 using 1; dsimp [sessBridgePC, qRouterPC, unitBasePC, unitLen, embA]; omega,
    compileAdvUnit_progDisp hProgUnit⟩

private theorem ramDataFits_queryNext_local {r_A w : ℕ} {d : RAMData r_A}
    (hFits : RAMDataFits w d) (outLen outR : Fin r_A) (bits : List Bool)
    (hFB : Fits w bits.length) :
    RAMDataFits w ⟨Function.update d.regs outLen bits.length,
      writeWords d.mem (d.regs outR) (packBits w bits)⟩ := by
  refine ⟨fun j => ?_, fun addr => ?_⟩
  · dsimp only
    by_cases hj : j = outLen
    · subst hj; rw [Function.update_self]; exact hFB
    · rw [Function.update_of_ne hj]; exact hFits.1 j
  · dsimp only
    by_cases ha : d.regs outR ≤ addr ∧ addr < d.regs outR + (packBits w bits).length
    · have hk' : addr - d.regs outR < (packBits w bits).length := by omega
      have hEqA : addr = d.regs outR + (addr - d.regs outR) := by omega
      rw [hEqA, writeWords_in _ _ _ _ hk']
      exact packBits_mem_lt bits (List.getElem_mem hk')
    · rw [writeWords_out _ _ _ _ (by omega)]
      exact hFits.2 addr

private theorem stage2Sub_postHub_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w maxTime primRetPC dispPC unitBasePC k nextPC : ℕ}
    {outLen : Fin r_A}
    {p₂ : RAMProgram r_A} {p : RAMProgram (linkRegs rChain r_A)}
    (hw1 : 1 ≤ w)
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (hk : k < (advQuerySitesAux 0 p₂).length)
    (hLeafK : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
      (advQuerySitesAux 0 p₂))[k]'(by simp [advDispLeaves, hk]) =
        (fA (r_R := rChain) (r_A := r_A) outLen, nextPC))
    (hProgPR : ProgAt p primRetPC [ .copy regSrcB regOutLen, .jump dispPC ])
    (hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p₂).length)
        0 dispPC (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
          (advQuerySitesAux 0 p₂))))
    (c_nh : RAMCfg (linkRegs rChain r_A)) (bitsLen : ℕ)
    (hGL_nh : GlobalStateInv w c_nh)
    (hpc_nh : c_nh.pc = primRetPC)
    (hOL_nh : c_nh.data.regs regOutLen = bitsLen)
    (hRI_nh : c_nh.data.regs regRetIdx = k)
    (hTime_nh : c_nh.time + (2 * w + 6) ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_nh =
        ramExec (spec := spec_out) w p maxTime c_d ∧
      GlobalStateInv w c_d ∧
      c_d.pc = nextPC ∧
      c_d.data.mem = c_nh.data.mem ∧
      c_d.queries = c_nh.queries ∧
      c_d.data.regs (fA outLen) = bitsLen ∧
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → rg ≠ regSrcB → rg ≠ fA outLen →
        c_d.data.regs rg = c_nh.data.regs rg) ∧
      c_d.time ≤ c_nh.time + 2 * advDispFuel (advQuerySitesAux 0 p₂).length + 4 := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let leaves := advDispLeaves embA unitBasePC (advQuerySitesAux 0 p₂)
  have hkL : k < leaves.length := by simp [leaves, advDispLeaves, hk]
  have hPowF : leaves.length ≤ 2 ^ advDispFuel (advQuerySitesAux 0 p₂).length := by
    simpa [leaves, advDispLeaves] using le_two_pow_advDispFuel (advQuerySitesAux 0 p₂).length
  have hFuelLeW : advDispFuel (advQuerySitesAux 0 p₂).length ≤ w :=
    advDispFuel_le_of_lt_pow hw1 hSitesLt
  have hpPR0 : p[primRetPC]? = some (.copy regSrcB regOutLen) := hProgPR 0 (by simp)
  have hpPR1 : p[primRetPC + 1]? = some (.jump dispPC) := hProgPR 1 (by simp)
  let c_pr1 := RAMCfg.mk (primRetPC + 1) (c_nh.data.set regSrcB bitsLen)
    (c_nh.time + 1) c_nh.queries c_nh.touched
  let c_pr2 := RAMCfg.mk dispPC c_pr1.data (c_pr1.time + 1) c_pr1.queries c_pr1.touched
  have ePR0 : ramExec (spec := spec_out) w p maxTime c_nh =
      ramExec (spec := spec_out) w p maxTime c_pr1 := by
    simpa [c_pr1, hpc_nh] using exec_copy (spec := spec_out) c_nh
      (by rw [hpc_nh]; exact hpPR0) hOL_nh (by omega)
  have ePR1 : ramExec (spec := spec_out) w p maxTime c_pr1 =
      ramExec (spec := spec_out) w p maxTime c_pr2 :=
    exec_jump c_pr1 hpPR1 (by dsimp only [c_pr1]; omega)
  have hRI_pr2 : c_pr2.data.regs regRetIdx = k := by
    dsimp only [c_pr2, c_pr1, RAMData.set]
    rw [Function.update_of_ne (sysReg_ne (by decide) : regRetIdx ≠ regSrcB)]
    exact hRI_nh
  obtain ⟨c_d, hExDisp, hpcD, hmemD, hqD, htcD, htD, hValD, hFrD⟩ :=
    binTreeAux_exec (spec := spec_out) (maxTime := maxTime) regRetIdx regTmp1 regSrcB
      (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel (advQuerySitesAux 0 p₂).length) 0 dispPC leaves k
      hkL hPowF (by unfold Fits; simpa [leaves, advDispLeaves] using hSitesLt)
      hProgDisp c_pr2 rfl (by rw [hRI_pr2, Nat.zero_add])
      (by dsimp only [c_pr2, c_pr1]; omega)
  rw [hLeafK] at hpcD hValD hFrD
  dsimp only at hpcD hValD
  have hSB_pr2 : c_pr2.data.regs regSrcB = bitsLen := by simp [c_pr2, c_pr1, RAMData.set]
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
      rg ≠ regTmp1 → rg ≠ regSrcB → rg ≠ fA outLen →
      c_d.data.regs rg = c_nh.data.regs rg := by
    intro rg nT1 nSB nOut
    rw [hFrD rg nT1 nOut]
    dsimp only [c_pr2, c_pr1, RAMData.set]
    exact Function.update_of_ne nSB _ _
  have hGL_d : GlobalStateInv w c_d :=
    globalStateInv_of_fr_wl_fA hGL_nh (L := [regTmp1, regSrcB])
      (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> exact Or.inl (by simp [IsLinkWorkSys]))
      (fun rg hNot hA => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot; exact hFrAll rg hNot.1 hNot.2 (hA outLen))
      (fun a => by rw [hmemD]; exact hGL_nh.hMemFits a)
      (fun a ha => by rw [htcD] at ha; exact hGL_nh.hTouched a ha)
  exact ⟨c_d, ePR0.trans (ePR1.trans hExDisp), hGL_d, hpcD, hmemD, hqD,
    hValD.trans hSB_pr2, hFrAll,
    by dsimp only [c_pr2, c_pr1] at htD; omega⟩

private theorem stage2Sub_postSessRet_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime sessBridgePC qUpPC dispPC unitBasePC k nextPC : ℕ}
    {outLen : Fin r_A}
    {p₂ : RAMProgram r_A} {p : RAMProgram (linkRegs rChain r_A)}
    (qBits ansBits : List Bool)
    (G_geom : BankGeom w slotWords)
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (hk : k < (advQuerySitesAux 0 p₂).length)
    (hLeafK : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
      (advQuerySitesAux 0 p₂))[k]'(by simp [advDispLeaves, hk]) =
        (fA (r_R := rChain) (r_A := r_A) outLen, nextPC))
    (hProgBr : ProgAt p sessBridgePC (sessQBridgeAndRetCode w slotWords sessBridgePC qUpPC dispPC))
    (hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p₂).length)
        0 dispPC (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
          (advQuerySitesAux 0 p₂))))
    (cRet : RAMCfg (linkRegs rChain r_A))
    (hpcRet : cRet.pc = sessBridgePC + 57)
    (hGL_ret : GlobalStateInv w cRet)
    (hSaveQ_ret : unpackWords w cRet.data.mem (advQSaveSlot w slotWords)
      (true :: qBits).length = true :: qBits)
    (hSL_ret : cRet.data.regs regAdvSaveQLen = (true :: qBits).length)
    (hSR_ret : cRet.data.regs regAdvSaveRet = k)
    (hAL_ret : cRet.data.regs regALen = ansBits.length)
    (hUnp_ret : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAP_bounds : 4 * bankSz w ≤ cRet.data.regs regAPtr ∧
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords 4 ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)))
    (hFitOutRet : Fits w (cRet.data.regs regAdvSaveOut +
      wordsFor w ((true :: qBits).length + ansBits.length)))
    (hIcoOutRet : ∀ x ∈ Finset.Ico (cRet.data.regs regAdvSaveOut)
      (cRet.data.regs regAdvSaveOut + wordsFor w ((true :: qBits).length + ansBits.length)),
      x < 4 * bankSz w)
    (hSlotQ : wordsFor w (true :: qBits).length ≤ slotWords)
    (hFitTotQA : Fits w ((true :: qBits).length + ansBits.length))
    (hTimeRet : cRet.time + (21 * (qBits.length + 1 + ansBits.length) + 2 * w + 30) ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime cRet =
        ramExec (spec := spec_out) w p maxTime c_d ∧
      GlobalStateInv w c_d ∧
      c_d.pc = nextPC ∧
      c_d.data.mem = writeWords cRet.data.mem (cRet.data.regs regAdvSaveOut)
        (packBits w ((true :: qBits) ++ ansBits)) ∧
      c_d.data.regs (fA outLen) = ((true :: qBits) ++ ansBits).length ∧
      (∀ j : Fin r_A, j ≠ outLen → c_d.data.regs (fA j) = cRet.data.regs (fA j)) ∧
      (∀ rg : Fin (linkRegs rChain r_A), IsSavedAbove 0 0 rg →
        c_d.data.regs rg = cRet.data.regs rg) ∧
      (∀ cls : Fin 4, c_d.data.regs (capReg cls) = cRet.data.regs (capReg cls)) ∧
      c_d.time ≤ cRet.time + (21 * (qBits.length + 1 + ansBits.length) + 2 * w + 30) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  let embA := fA (r_R := rChain) (r_A := r_A)
  let leaves := advDispLeaves embA unitBasePC (advQuerySitesAux 0 p₂)
  have hkL : k < leaves.length := by simp [leaves, advDispLeaves, hk]
  have hPowF : leaves.length ≤ 2 ^ advDispFuel (advQuerySitesAux 0 p₂).length := by
    simpa [leaves, advDispLeaves] using le_two_pow_advDispFuel (advQuerySitesAux 0 p₂).length
  have hFuelLeW : advDispFuel (advQuerySitesAux 0 p₂).length ≤ w :=
    advDispFuel_le_of_lt_pow hw1 hSitesLt
  obtain ⟨r9, hExRet, hGL_r9, hpcR9, hSB_r9, _, hRI_r9, hmemR9, _, htR9,
    hFA_r9, hSavedA_r9, hCaps_r9⟩ :=
    sessQRet_exec (spec := spec_out) (maxTime := maxTime) (true :: qBits) ansBits G_geom
      hProgBr cRet hpcRet hGL_ret hSaveQ_ret hSL_ret hAL_ret hUnp_ret hAP_bounds
      hFitOutRet hIcoOutRet hSlotQ hFitTotQA
      (by simp only [List.length_cons]; clear * - hTimeRet; omega)
  obtain ⟨c_d, hExDisp, hpcD, hmemD, _, htcD, htD, hValD, hFrD⟩ :=
    binTreeAux_exec (spec := spec_out) (maxTime := maxTime) regRetIdx regTmp1 regSrcB
      (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel (advQuerySitesAux 0 p₂).length) 0 dispPC leaves k
      hkL hPowF (by unfold Fits; simpa [leaves, advDispLeaves] using hSitesLt)
      hProgDisp r9 hpcR9 (by rw [hRI_r9, hSR_ret, Nat.zero_add])
      (by simp only [List.length_cons] at htR9
          clear * - hTimeRet htR9 hFuelLeW; omega)
  rw [hLeafK] at hpcD hValD hFrD
  dsimp only at hpcD hValD
  have hGL_d : GlobalStateInv w c_d :=
    globalStateInv_of_fr_wl_fA hGL_r9 (L := [regTmp1])
      (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact Or.inl (by simp [IsLinkWorkSys]))
      (fun rg hNot hA => by simp only [List.mem_singleton] at hNot; exact hFrD rg hNot (hA outLen))
      (fun a => by rw [hmemD]; exact hGL_r9.hMemFits a)
      (fun a ha => by rw [htcD] at ha; exact hGL_r9.hTouched a ha)
  have hInjA : Function.Injective embA := fA_injective
  exact ⟨c_d, hExRet.trans hExDisp, hGL_d, hpcD, hmemD.trans hmemR9,
    hValD.trans hSB_r9,
    fun j hj => (hFrD (embA j) (sysReg_ne_fA 16 (by decide) j).symm (fun hEq => hj (hInjA hEq))).trans (hFA_r9 j),
    fun rg hS0 => (hFrD rg (link_savedAbove_ne_wl hS0 (Or.inl (by simp [IsLinkWorkSys]))) (isSavedAbove_ne_fA hS0 _)).trans (hSavedA_r9 rg hS0),
    fun cls => (hFrD (capReg cls) (link_capReg_ne_wl cls (Or.inl (by simp [IsLinkWorkSys]))) (capReg_ne_fA cls _)).trans (hCaps_r9 cls),
    by simp only [List.length_cons] at htR9; clear * - htD htR9 hFuelLeW; omega⟩

private theorem glue_step_split {qA qc g : ℕ} (hQ : qA + 1 ≤ qc) :
    (qc - qA) * g = (qc - (qA + 1)) * g + g := by
  rw [show qc - qA = (qc - (qA + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]

private theorem ico4B_end_le {w outA pb : ℕ} (hPos : 0 < pb)
    (hIco : ∀ x ∈ Finset.Ico outA (outA + pb), x < 4 * bankSz w) :
    outA + pb ≤ 4 * bankSz w := by
  have := hIco (outA + pb - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega

private theorem out_ico4B_of_ge_4B {w outA pb a : ℕ} (h4 : 4 * bankSz w ≤ a)
    (hIco : ∀ x ∈ Finset.Ico outA (outA + pb), x < 4 * bankSz w) :
    a < outA ∨ outA + pb ≤ a := by
  rcases Nat.eq_zero_or_pos pb with rfl | hPos
  · exact Nat.lt_or_ge _ _
  · exact Or.inr (by have := ico4B_end_le hPos hIco; omega)

private theorem isSavedMemAbove_disj_ico4B {w slotWords outA pb addr : ℕ}
    (_G_geom : BankGeom w slotWords)
    (hIco : ∀ x ∈ Finset.Ico outA (outA + pb), x < 4 * bankSz w)
    (hM : IsSavedMemAbove w slotWords 0 addr) :
    addr < outA ∨ outA + pb ≤ addr :=
  out_ico4B_of_ge_4B (isSavedMemAbove_ge_4B hM) hIco

private theorem qRouter2_exec_from_q {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w maxTime qRouterPC mprimPC sessPC ptr len outR k : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (hw1 : 1 ≤ w) (hProgRtr : ProgAt p qRouterPC (qRouter2Code (regHubCaller hrChain) 0 mprimPC sessPC))
    {c_L c_q : RAMCfg (linkRegs rChain r_A)} (hGL_q : GlobalStateInv w c_q)
    (hpcQ : c_q.pc = qRouterPC) (hAPQ : c_q.data.regs regAPtr = ptr)
    (hALQ : c_q.data.regs regALen = len) (hAOQ : c_q.data.regs regAOut = outR)
    (hRIQ : c_q.data.regs regRetIdx = k) (hPtrLt4B : ptr < 4 * bankSz w)
    {b : Bool} {tl : List Bool}
    (hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = b :: tl)
    (hFrQ : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) → c_q.data.regs rg = c_L.data.regs rg)
    (hTime : c_q.time + 5 ≤ maxTime) :
    ∃ c_rtr : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_q = ramExec (spec := spec_out) w p maxTime c_rtr ∧
      GlobalStateInv w c_rtr ∧
      c_rtr.pc = (if b then sessPC else mprimPC) ∧
      c_rtr.data.regs (regHubCaller hrChain) = 0 ∧
      c_rtr.data.regs regAPtr = ptr ∧ c_rtr.data.regs regALen = len ∧
      c_rtr.data.regs regAOut = outR ∧ c_rtr.data.regs regRetIdx = k ∧
      (∀ rg, rg ≠ regHubCaller hrChain → rg ≠ regTmp1 → c_rtr.data.regs rg = c_q.data.regs rg) ∧
      (∀ cls : Fin 4, c_rtr.data.regs (capReg cls) = c_L.data.regs (capReg cls)) ∧
      c_rtr.data.mem = c_q.data.mem ∧ c_rtr.queries = c_q.queries ∧ c_rtr.time ≤ c_q.time + 5 := by
  have hHC_AP : regAPtr ≠ regHubCaller (r_A := r_A) hrChain := sysReg_ne_fR 10 (by decide) _
  obtain ⟨c_rtr, hEx, hpc, hHC, hFr, hmem, hq, htc, ht⟩ :=
    qRouter2Code_exec (spec := spec_out) (maxTime := maxTime) hw1
      (sysReg_ne_fR 0 (by decide) _) (sysReg_ne_fR 1 (by decide) _) hHC_AP
      (sysReg_ne_fR 16 (by decide) _).symm (Nat.two_pow_pos w) hProgRtr c_q hpcQ
      hGL_q.hZero hGL_q.hOne hUnpQ hTime
  have hGL_rtr : GlobalStateInv w c_rtr :=
    globalStateInv_of_fr_wl (L := [regHubCaller hrChain, regTmp1]) hGL_q
      (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> simp [IsLinkWorkOrLowFR, IsLinkWorkSys])
      (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hFr rg hrg.1 hrg.2)
      (fun a => by rw [hmem]; exact hGL_q.hMemFits a)
      (fun a ha => by rw [htc] at ha; rcases Finset.mem_insert.1 ha with rfl | ha0; { rw [hAPQ]; omega }; { exact hGL_q.hTouched a ha0 })
  exact ⟨c_rtr, hEx, hGL_rtr, hpc, hHC,
    (hFr regAPtr hHC_AP (sysReg_ne (by decide))).trans hAPQ,
    (hFr regALen (sysReg_ne_fR 11 (by decide) _) (sysReg_ne (by decide))).trans hALQ,
    (hFr regAOut (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))).trans hAOQ,
    (hFr regRetIdx (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))).trans hRIQ,
    hFr,
    fun cls => (hFr (capReg cls) (capReg_ne_fR cls _) (link_capReg_ne_wl cls (Or.inl (by simp [IsLinkWorkSys])))).trans
      (hFrQ (capReg cls) (link_not_mem_of_wl bankLink_sub_q4 (fun _ => link_capReg_ne_wl cls))),
    hmem, hq, ht⟩

private theorem mprim_hub_and_disp_exec {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    {r_A w slotWords T_A nAns maxTime abortPC dPC faultPC unitBasePC primRetPC dispPC callerID k c0 c1 : ℕ}
    {rets : List ℕ} {p_A : RAMProgram r_A} {p : RAMProgram (linkRegs rChain r_A)}
    {ptr len outR outLen : Fin r_A}
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hCallerLt : callerID < rets.length) (hRetEq : rets[callerID]'hCallerLt = primRetPC)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w) rets faultPC p)
    (hTLtBank : T_A ≤ bankSz w) (hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hk : k < (advQuerySitesAux 0 p_A).length)
    (c_A : RAMCfg r_A)
    (hSite : (advQuerySitesAux 0 p_A)[k] = (c_A.pc, ptr, len, outR, outLen))
    (hProgPR : ProgAt p primRetPC [ .copy regSrcB regOutLen, .jump dispPC ])
    (hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length)
        0 dispPC (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC (advQuerySitesAux 0 p_A))))
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (c_L c_hub : RAMCfg (linkRegs rChain r_A))
    (hFitsA : RAMDataFits w c_A.data)
    (hPreT : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A)
    (hIcoIn : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < 4 * bankSz w)
    (hUnpL : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
      unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (.inl pq, rem))
    (hAnsA : ∀ (a : (MPrimGA ℓ Pt + SessGA ℓ).Range (.inl pq)),
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (.inl pq) a →
      let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) ∧
        c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length ≤ T_A ∧
        ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < 4 * bankSz w)
    (hMem : ∀ a < 4 * bankSz w, c_L.data.mem a = c_A.data.mem a)
    (hGL_hub : GlobalStateInv w c_hub) (hpcHub : c_hub.pc = dPC + queryDispatchLen mode + HE.hubOff)
    (hHCHub : c_hub.data.regs (regHubCaller hrChain) = callerID)
    (hPos0 : 0 < c0)
    (hAPHub : c_hub.data.regs regAPtr = c_A.data.regs ptr)
    (hALHub : c_hub.data.regs regALen = c_A.data.regs len)
    (hAOHub : c_hub.data.regs regAOut = c_A.data.regs outR)
    (hRIHub : c_hub.data.regs regRetIdx = k)
    (hC0Hub : c_hub.data.regs (capReg 0) = c0) (hC1Hub : c_hub.data.regs (capReg 1) = c1)
    (hFAHub : ∀ j : Fin r_A, c_hub.data.regs (fA j) = c_A.data.regs j)
    (hmemHub : c_hub.data.mem = c_L.data.mem)
    (hPre1 : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      c_hub.time + 70 + 2 * (callerID + 1) + 12 * wordsFor w (c_A.data.regs len) +
        12 * (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ maxTime)
    (hPre2 : c_hub.time + 40 + 12 * wordsFor w (c_A.data.regs len) ≤ maxTime)
    (hPostT : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a → ∀ tNh,
      tNh ≤ c_hub.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c_A.data.regs len) +
        12 * (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length →
      tNh + (2 * w + 6) ≤ maxTime) :
    ∃ nextH : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_hub) =
        (HE.simMPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime (nextH ans))) ∧
      ∀ ans₁,
        let bits := BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
        ∃ c_d : RAMCfg (linkRegs rChain r_A),
          ramExec (spec := spec_out) w p maxTime (nextH ans₁) = ramExec (spec := spec_out) w p maxTime c_d ∧
          GlobalStateInv w c_d ∧
          c_d.pc = unitBasePC + (c_A.pc + 1) ∧
          c_d.data.regs (capReg 0) = c0 - 1 ∧
          c_d.data.regs (capReg 1) = c1 ∧
          (∀ j : Fin r_A, c_d.data.regs (fA j) = Function.update c_A.data.regs outLen bits.length j) ∧
          (∀ a < 4 * bankSz w, c_d.data.mem a = writeWords c_A.data.mem (c_A.data.regs outR) (packBits w bits) a) ∧
          (∀ a, (a < 12 * bankSz w ∨ 14 * bankSz w ≤ a) →
            (a < c_A.data.regs outR ∨ c_A.data.regs outR + (packBits w bits).length ≤ a) →
            c_d.data.mem a = c_L.data.mem a) ∧
          (∀ rg, IsHubSavedReg hrChain 0 rg → rg ≠ regTmp1 → rg ≠ regSrcB → rg ≠ fA outLen →
            c_d.data.regs rg = c_hub.data.regs rg) ∧
          c_d.queries = c_hub.queries + 1 ∧
          c_d.time ≤ c_hub.time + 62 + 2 * (callerID + 1) + 12 * wordsFor w (c_A.data.regs len) +
            12 * (packBits w bits).length + 2 * advDispFuel (advQuerySitesAux 0 p_A).length + 4 := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  obtain ⟨tl, hBsFalse⟩ := head_false_of_decode_inl hDec
  have hPosWIn : 0 < wordsFor w (c_A.data.regs len) := by
    have hUL := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [hBsFalse, List.length_cons] at hUL; unfold wordsFor; simp [Nat.ne_of_gt hw0]; omega
  obtain ⟨nextH, hSimH, hPropsH⟩ :=
    HE.exec_mprim G_geom hMode hCallerLt H pq rem c_hub hGL_hub hpcHub hHCHub
      (by rw [hC0Hub]; exact hPos0)
      (by rw [hAPHub, hALHub]; exact ico4B_end_le hPosWIn hIcoIn)
      (by rw [hALHub]; exact hFitsA.1 len)
      (by rw [hALHub]; omega)
      (by rw [hmemHub, hAPHub, hALHub, hUnpL]; exact hDec)
      (fun a ha => by
        obtain ⟨hFB, _, hTA, hIcoOut⟩ := hAnsA a ((shortAnsAt_sum_inl_iff _ _ pq a).2 ha)
        refine ⟨hFB, by omega, ?_, by rw [hALHub]; exact hPre1 a ha⟩
        rw [hAOHub]; refine ico4B_end_le ?_ hIcoOut
        rw [packBits_length hw0]
        change 0 < wordsFor w (false :: BitCodec.encode (⟨pq, a⟩ : Σ q', (MPrimGA ℓ Pt).Range q')).length
        unfold wordsFor; simp [Nat.ne_of_gt hw0]; omega)
      (by rw [hALHub]; exact hPre2)
  refine ⟨nextH, hSimH, fun ans₁ => ?_⟩
  obtain ⟨hGL_nh, hpc_nh, hOL_nh, _, hC0_nh, hSaved_nh, hMemIn_nh, hMemOut_nh, hq_nh, ht_nh⟩ := hPropsH ans₁
  rw [hRetEq] at hpc_nh; rw [hALHub] at ht_nh
  let bits := BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
  have hLeafK := getElem_advDispLeaves_local (fA (r_R := rChain) (r_A := r_A)) unitBasePC (advQuerySitesAux 0 p_A) hk hSite
  obtain ⟨c_d, hExPost, hGL_d, hpcD, hmemD, hqD, hValD, hFrAll, htD⟩ :=
    stage2Sub_postHub_exec (spec_out := spec_out) hw1 hSitesLt hk hLeafK hProgPR hProgDisp
      (nextH ans₁) bits.length hGL_nh hpc_nh hOL_nh
      ((hSaved_nh regRetIdx (isHubSavedReg_regRetIdx hrChain 0)).trans hRIHub)
      (hPostT ans₁.1 ans₁.2 _ ht_nh)
  refine ⟨c_d, hExPost, hGL_d, by omega,
    by rw [hFrAll (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))
        (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fA 0 _), hC0_nh, hC0Hub],
    by rw [hFrAll (capReg 1) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))
        (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fA 1 _),
        hSaved_nh (capReg 1) (isHubSavedReg_otherCap hrChain (by decide)), hC1Hub],
    fun j => by
      by_cases hj : j = outLen
      · subst hj; rw [Function.update_self, hValD]
      · rw [Function.update_of_ne hj,
          hFrAll (fA j) (sysReg_ne_fA 16 (by decide) j).symm (sysReg_ne_fA 20 (by decide) j).symm (fun h => hj (fA_injective h)),
          hSaved_nh (fA j) (isHubSavedReg_fA hrChain 0 j), hFAHub j],
    fun a ha => by
      by_cases hIn : c_A.data.regs outR ≤ a ∧ a < c_A.data.regs outR + (packBits w bits).length
      · have hk' : a - c_A.data.regs outR < (packBits w bits).length := by omega
        rw [hmemD]
        conv_lhs => rw [show a = c_hub.data.regs regAOut + (a - c_A.data.regs outR) by rw [hAOHub]; omega, hMemIn_nh _ hk']
        conv_rhs => rw [show a = c_A.data.regs outR + (a - c_A.data.regs outR) by omega, writeWords_in _ _ _ _ hk']
      · dsimp only [bits] at hIn ⊢
        rw [hmemD, hMemOut_nh a (Or.inl (by unfold hubBuf1Addr; omega)) (by rw [hAOHub]; omega),
          hmemHub, writeWords_out _ _ _ _ (by omega), hMem a ha],
    fun a hOutHub hOutAns => by
      rw [hmemD, hMemOut_nh a (by unfold hubBuf1Addr hubBuf2Addr; omega) (by rw [hAOHub]; exact hOutAns), hmemHub],
    fun rg hS n1 n2 n3 => (hFrAll rg n1 n2 n3).trans (hSaved_nh rg hS),
    hqD.trans hq_nh, by omega⟩

/-- **Universal Stage-2 `CoupPureQB` Execution Engine (`stage2Sub_exec_foldQB`):**
couples `ramExec` on `stage2SubCode` (running `p₂` in banks `0..3` from `snapInitP0 w snap₁`)
against CPS `foldSub HE.simMPrim stepGame K_halt`, dispatching `false :: _` (`MPrimGA`) queries
through `HE.exec_mprim` (`callerID = 0`, `12 * W₂` slope) and `true :: _` (`SessGA`) queries
through `sessQBridge_exec` / `sessQRet_exec`. -/
theorem stage2Sub_exec_foldQB {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A w slotWords T₂ c₂ W₂ q_sm Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords)
    (p₂ : RAMProgram r_A) (snap₁ : RAMSnapshot r_A) (dOut : Bool)
    (hFitsSnap₁ : RAMDataFits w snap₁.data)
    (hT₂LtBank : T₂ ≤ bankSz w)
    (hSlotG : wordsFor w (n_sess + nAns + 2) ≤ slotWords)
    (hFitTot : Fits w (n_sess + nAns + 2))
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (hWords₂ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
    (hHalts₂ : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      snap₁ [])
    (hCanon₂ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun rawLen bs =>
        match bs with
        | false :: _ => True
        | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
      p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
    (hQB_sm : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ snap₁ []))
      (fun q => q matches .inr (.inr _)) q_sm)
    {σ_ext β : Type}
    {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ([basePC + 1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 5] ++ extraRets)
      faultPC p)
    (hProg : ProgAt p basePC
      (stage2SubCode w slotWords HE.midMinus p₂ basePC qUpPC hDonePC
        (HE.midHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      parentInv st c₁ →
      (∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) (fun _ => nAns) sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hStepGame : ∀ (sq : (SessGA ℓ).Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ)
      (c_up : RAMCfg (linkRegs rChain r_A))
      (K_after : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) (fun _ => nAns) sq a } →
        σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      (BitCodec.encode sq).length ≤ n_sess →
      GlobalStateInv w c_up →
      parentInv st c_up →
      c_up.data.regs (capReg 0) = cap0 →
      c_up.data.regs (capReg 1) = cap1 →
      c_up.pc = qUpPC →
      c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
      c_up.data.regs regOutLen = (BitCodec.encode sq).length →
      unpackWords w c_up.data.mem (upGQSlot w slotWords 0) (BitCodec.encode sq).length =
        BitCodec.encode sq →
      c_up.time + bRem + parentReserve st ≤ maxTime →
      qUsed ≤ c₂ →
      (∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) (fun _ => nAns) sq a })
         (ansBits : List Bool) (st' : σ_ext) (cap0' cap1' qParent : ℕ)
         (cRet : RAMCfg (linkRegs rChain r_A)),
        BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') =
          BitCodec.encode sq ++ ansBits →
        ansBits.length ≤ nAns →
        GlobalStateInv w cRet →
        parentInv st' cRet →
        cRet.data.regs (capReg 0) = cap0' →
        cRet.data.regs (capReg 1) = cap1' →
        cRet.pc = basePC + (1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 64) →
        cRet.data.regs regALen = ansBits.length →
        unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
        4 * bankSz w ≤ cRet.data.regs regAPtr →
        (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
          (slotBase w slotWords 4 ≤ cRet.data.regs regAPtr ∧
            cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
        (∀ rg, IsSavedBelow 0 rg → cRet.data.regs rg = c_up.data.regs rg) →
        (∀ addr, IsSavedMemBelow w slotWords 0 addr → cRet.data.mem addr = c_up.data.mem addr) →
        cRet.time + bRem + parentReserve st' ≤ maxTime →
        cRet.queries = c_up.queries + qParent →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime cRet))
          (K_after ans st')) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_up))
        (stepGame sq st K_after))
    (hExit : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ)
      (c_done : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_done →
      parentInv st c_done →
      c_done.data.regs (capReg 0) = cap0 →
      c_done.data.regs (capReg 1) = cap1 →
      c_done.pc = hDonePC →
      Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
      (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
        (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)),
        x < 4 * bankSz w) →
      decodeOrDefault false
        (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
      c_done.time + parentReserve st ≤ maxTime →
      qUsed ≤ c₂ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_done))
        (K_halt b st))
    (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain r_A))
    (hGIn : GlobalStateInv w c_in)
    (hSnapIn : snapInitP0 w snap₁ c_in.data.mem (fun k => c_in.data.regs (fA k)))
    (hPIn : parentInv st₀ c_in)
    (hCap0In : c_in.data.regs (capReg 0) = cap0)
    (hCap1In : c_in.data.regs (capReg 1) = cap1)
    (hpcIn : c_in.pc = basePC)
    (hTimeIn : c_in.time + (T₂ + (q_sm + c₂) * stage2PrimQueryGlue +
      q_sm * stage2SessExtraGlue n_sess nAns + 12 * W₂ + 11) + parentReserve st₀ ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub HE.simMPrim stepGame K_halt
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
          (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            p₂ T₂ snap₁ [] >>= fun out => pure (decodeOrDefault dOut out)))
        st₀) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitBasePC := basePC + 1
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length
  let qRouterPC := unitBasePC + unitLen; let primRetPC := qRouterPC + 5
  let ansMPS := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  obtain ⟨hProgStore, hProgUnit, hProgRtr, hProgPR, hProgBr, hProgDisp⟩ := stage2Sub_prog_split hProg
  let c_start : RAMCfg (linkRegs rChain r_A) :=
    ⟨unitBasePC, ⟨c_in.data.regs, Function.update c_in.data.mem 0 0⟩, c_in.time + 1, c_in.queries, insert 0 c_in.touched⟩
  have hEx0 : ramExec (spec := spec_out) w p maxTime c_in = ramExec (spec := spec_out) w p maxTime c_start := by
    simpa [c_start, unitBasePC, hpcIn] using
      exec_store (spec := spec_out) c_in (by rw [hpcIn]; exact hProgStore 0 (by simp)) hGIn.hZero hGIn.hZero (by omega)
  have hGStart : GlobalStateInv w c_start :=
    ⟨hGIn.hZero, hGIn.hOne, hGIn.hW,
     fun a => by dsimp only [c_start]; by_cases ha : a = 0; { subst ha; exact Nat.two_pow_pos w }; { rw [Function.update_of_ne ha]; exact hGIn.hMemFits a },
     fun a ha => by rcases Finset.mem_insert.1 ha with rfl | ha0; { omega }; { exact hGIn.hTouched a ha0 }, hGIn.hCapsFit⟩
  have hPStart : parentInv st₀ c_start :=
    hParentPres hPIn (fun _ _ => rfl) fun addr hM => by
      dsimp only [c_start]; rw [Function.update_of_ne (by have := isSavedMemAbove_ge_4B hM; omega)]
  let c_A₀ : RAMCfg r_A := ⟨0, ⟨snap₁.data.regs, writeWords snap₁.data.mem 0 [0]⟩, 0, 0, snap₁.touched ∪ Finset.range 1⟩
  have hLoad0 : ramLoad w snap₁ ([] : List Bool) = some c_A₀ := by
    unfold ramLoad; have hF0 : Fits w 0 := Nat.two_pow_pos w
    have hF1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
    simp [c_A₀, packBits_nil, hF0, hF1]
  have hEvalEq : (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        p₂ T₂ snap₁ [] >>= fun out => pure (decodeOrDefault dOut out)) =
      (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A₀ >>= fun res =>
        match res with | some (out, _) => pure (decodeOrDefault dOut out) | none => pure (decodeOrDefault dOut [])) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad0]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
    exact bind_congr fun res => by cases res <;> rfl
  have hQB_exec0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
        (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A₀))
      (fun q => q matches .inr (.inr _)) q_sm := by
    have hPB : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ snap₁ []) =
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
        (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A₀) >>= fun res =>
        match res with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r_A)) := by
      unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad0, simulateQ_bind]
      exact bind_congr fun res => by cases res <;> simp
    rw [hPB] at hQB_sm; exact isQueryBoundP_fst_of_bind_local hQB_sm
  obtain ⟨c_A₀_raw, hLoadRaw, hH₀_raw⟩ := hHalts₂
  obtain rfl : c_A₀_raw = c_A₀ := by rw [hLoad0] at hLoadRaw; exact (Option.some.inj hLoadRaw).symm
  rw [hEx0, hEvalEq, simulateQ_bind, foldSub_bind]
  suffices hLoop : ∀ (fuel : ℕ) (c_A : RAMCfg r_A)
      (c_L : RAMCfg (linkRegs rChain r_A)) (st : σ_ext) (c0 c1 qSmRem wRem qMpUsed : ℕ),
      RAMDataFits w c_A.data →
      ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp ansMPS
        (fun s => ∀ a ∈ s, a < 4 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
        p₂ T₂ ansMPS fuel c_A →
      ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ ansMPS fuel wRem c_A →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
        (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A)) (fun q => q matches .inr (.inr _)) qSmRem →
      qMpUsed ≤ c₂ → GlobalStateInv w c_L → parentInv st c_L →
      c_L.data.regs (capReg 0) = c0 → c_L.data.regs (capReg 1) = c1 → c_L.pc = unitBasePC + c_A.pc →
      (∀ j : Fin r_A, c_L.data.regs (embA j) = c_A.data.regs j) →
      (∀ a < 4 * bankSz w, c_L.data.mem a = c_A.data.mem a) →
      c_L.time + ((T₂ - c_A.time) + (q_sm + c₂ - c_A.queries) * stage2PrimQueryGlue +
        qSmRem * stage2SessExtraGlue n_sess nAns + 12 * wRem + 10) + parentReserve st ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final c0 c1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub HE.simMPrim stepGame
          (fun res st' => foldSub HE.simMPrim stepGame K_halt
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (match res with | some (out, _) => pure (decodeOrDefault dOut out) | none => pure (decodeOrDefault dOut []))) st')
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A)) st) by
    exact hLoop T₂ c_A₀ c_start st₀ cap0 cap1 q_sm W₂ 0 (ramDataFits_ramLoad hFitsSnap₁ hLoad0) hH₀_raw
      (hCanon₂ c_A₀ hLoad0) (hWords₂ c_A₀ hLoad0) hQB_exec0 (Nat.zero_le _) hGStart hPStart hCap0In hCap1In
      (by simp [c_start, c_A₀]) (fun j => hSnapIn.2 j)
      (fun a ha => by
        dsimp only [c_start, c_A₀]
        by_cases ha0 : a = 0; { subst ha0; rfl }
        · rw [Function.update_of_ne ha0, writeWords_out _ 0 [0] a (by simp; omega)]; exact hSnapIn.1 a ha)
      (by dsimp only [c_start, c_A₀]; simp only [Nat.sub_zero]; omega)
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c_A c_L st c0 c1 qSmRem wRem qMpUsed hFitsA hH hC hW hQB hMpLe hGL hPL
        hC0 hC1 hpcL hRegs hMem hTime
      have hTime10 : c_L.time + 10 ≤ maxTime := by omega
      rcases adv_step_classify_at (MPrimGA ℓ Pt + SessGA ℓ) spec_out embA fA_injective
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (bankLink_nodup_q4 (r_A := r_A)) bankLink_fA_not_mem_q4
          (maxTime_L := maxTime) (faultPC := faultPC) hProgUnit hH hpcL hRegs hMem with
        ⟨c_A', hSW, hH', hts, hqs, hStepL⟩ |
        ⟨d, s, c_A_next, hpA, hPreT, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_sum, rem, hpA, ⟨hk, hSite⟩, hPreQ, hPreT, hFitInA,
          hIcoIn, hUnpL, hDec, hAnsA, hStubL⟩ |
        ⟨ptr, len, outBits, c_A', hpA, hSW, hts, hUnpH, hPreT, hFitH, hIcoH, hPost, hStubL⟩
      · -- `detStep`
        have hcAT_lt : c_A.time < T₂ := by cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; omega
        obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', _, hTcL'⟩ := hStepL (by omega)
        have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A =
            ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A' := by rw [ramExec_step w p₂ T₂ c_A hcAT_lt, hSW, pure_bind]
        have hFitsA' : RAMDataFits w c_A'.data := ramDataFits_of_stepWithin_local hFitsA (by rw [hSW]; simp)
        rw [hExL, hExA]
        exact ih c_A' c_L' st c0 c1 qSmRem wRem qMpUsed hFitsA' hH' (ramCanonQueriesBufAt_of_det hC hSW)
          (ramMPrimWordsAt_of_det_local hW hSW hts) (by rwa [← hExA]) hMpLe
          (globalStateInv_of_fr_fA hGL hFrR
            (fun a => by by_cases ha : a < 4 * bankSz w; { rw [hMem' a ha]; exact hFitsA'.2 a }; { rw [hMemO a (by omega)]; exact hGL.hMemFits a })
            (fun a ha => by rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI; { exact hGL.hTouched a ha0 }; { rw [Finset.mem_Ico] at haI; omega }))
          (hParentPres hPL (fun rg hS => hFrR rg fun j => isSavedAbove_ne_fA hS j) (fun addr hM => hMemO addr (isSavedMemAbove_ge_4B hM)))
          ((hFrR (capReg 0) fun j => capReg_ne_fA 0 j).trans hC0) ((hFrR (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
          hpcL' hRegs' hMem' (by rw [hts, hqs]; omega)
      · -- `randStep`
        have hcAT_lt : c_A.time < T₂ := by omega
        obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
        have hSimL := ramExec_rand_sim_local (ansB := ansOut) hExL
        have hSimR := ramExec_rand_sim_local (ansB := ansMPS) (by rw [ramExec_step w p₂ T₂ c_A hcAT_lt, hSW, bind_assoc]; rfl)
        have hQBr : ∀ v, IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (c_A_next v))) (fun q => q matches .inr (.inr _)) qSmRem := by
          rw [hSimR, isQueryBoundP_query_bind_iff] at hQB; intro v; simpa using hQB.2 v
        rw [hSimL, hSimR, foldSub_bind]
        change CoupPureQB _ _ _ c0 c1 _
          (((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c_A.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (c_A.data.regs s + 1))) >>= fun v => _))
        refine CoupPureQB.query_inl (P0 := liftPred (clsP 0)) (P1 := liftPred (clsP 1)) (c_A.data.regs s) rfl rfl _ _ fun v => ?_
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htv, _, hTcv⟩ := hBrL v
        exact ih (c_A_next v) (c_L_next v) st c0 c1 qSmRem wRem qMpUsed
          (ramDataFits_of_stepWithin_local hFitsA (by rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩))
          (hHv v) (ramCanonQueriesBufAt_of_rand hC hSW v)
          (by simpa [hpA] using hW (.next (c_A_next v)) (by unfold supportAnsAt; rw [hSW, simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], by simp⟩))
          (hQBr v) hMpLe
          (globalStateInv_of_fr_fA hGL hFrv (fun a => by rw [hMemv]; exact hGL.hMemFits a) (fun a ha => by rw [hTcv] at ha; exact hGL.hTouched a ha))
          (hParentPres hPL (fun rg hS => hFrv rg fun j => isSavedAbove_ne_fA hS j) (fun addr _ => congrFun hMemv addr))
          ((hFrv (capReg 0) fun j => capReg_ne_fA 0 j).trans hC0) ((hFrv (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
          hpcLv hRegsv (fun a ha => by rw [hMemv, ramStepWithin_rand_mem_eq_local hpA hPreT hSW v, hMem a ha])
          (by rw [(hTQv v).1, (hTQv v).2]; omega)
      · -- `querySite` (`q_sum = .inl pq` vs `.inr sq`)
        have hcAT_lt : c_A.time < T₂ := by omega
        have hTimeQ := hTime; rw [glue_step_split hPreQ] at hTimeQ; unfold stage2PrimQueryGlue at hTimeQ
        obtain ⟨c_q, hExStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRIQ, hFrQ⟩ :=
          hStubL (lt_trans hk hSitesLt) (by omega)
        have hGL_q : GlobalStateInv w c_q :=
          globalStateInv_of_fr_wl hGL bankLink_sub_q4 hFrQ
            (fun a => by rw [hmemQ]; exact hGL.hMemFits a) (fun a ha => by rw [htcQ] at ha; exact hGL.hTouched a ha)
        let nextA : (q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q' → RAMCfg r_A := fun q' a =>
          let bits := BitCodec.encode (⟨q', a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
          let ws := packBits w bits
          ⟨c_A.pc + 1, ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩,
            c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length, c_A.queries + 1,
            c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length)⟩
        have hSW_q := ramStepWithin_query_eq_local hpA hPreT hFitInA hDec
        have hSimQ := ramExec_query_sim_local (ansB := ansMPS) (nextA := nextA q_sum) hcAT_lt hSW_q
          (fun a ha => let ⟨h1, h2, h3, _, _⟩ := hAnsA a ha; ⟨h1, h2, h3⟩)
        have hFuelLeW : advDispFuel (advQuerySitesAux 0 p₂).length ≤ w := advDispFuel_le_of_lt_pow hw1 hSitesLt
        have hLeafK := getElem_advDispLeaves_local embA unitBasePC (advQuerySitesAux 0 p₂) hk hSite
        rcases q_sum with pq | sq
        · -- Subcase `.inl pq` (`MPrimGA` query via `mprim_hub_and_disp_exec`)
          obtain ⟨tl, hBsFalse⟩ := head_false_of_decode_inl hDec
          have hPosWIn : 0 < wordsFor w (c_A.data.regs len) := by
            have hUL := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
            rw [hBsFalse, List.length_cons] at hUL; unfold wordsFor; simp [Nat.ne_of_gt hw0]; omega
          have hPtrLt4B := hIcoIn (c_A.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          obtain ⟨c_rtr, hExRtr, hGL_rtr, hpcRtr, hHCRtr, hAPRtr, hALRtr, hAORtr, hRIRtr, hFrRtr, hCapRtr, hmemRtr, _, htRtr⟩ :=
            qRouter2_exec_from_q (spec_out := spec_out) (maxTime := maxTime) hw1 hProgRtr hGL_q hpcQ hAPQ hALQ hAOQ hRIQ hPtrLt4B
              (by rw [hmemQ, hAPQ, hALQ, hUnpL, hBsFalse]) hFrQ (by omega)
          simp only [Bool.false_eq_true, ↓reduceIte] at hpcRtr
          have hQB_pq : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
              IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (nextA (.inl pq) a))) (fun q => q matches .inr (.inr _)) qSmRem := by
            rw [hSimQ, isQueryBoundP_query_bind_iff] at hQB; intro a ha
            simpa using hQB.2 ⟨a, (shortAnsAt_sum_inl_iff _ _ pq a).2 ha⟩
          have hW_pq : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
              let dw := wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length
              dw ≤ wRem ∧ ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ ansMPS fuel (wRem - dw) (nextA (.inl pq) a) := fun a ha => by
            have hS := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) pq a).2 ha
            obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA a hS
            have hWStep := hW (.next (nextA (.inl pq) a)) (ramStepWithin_query_mem_supportAnsAt (nextA := nextA (.inl pq)) hSW_q hS hFB hFO hTA)
            simp only [hpA, hBsFalse, List.head?_cons, ↓reduceIte] at hWStep
            rwa [show (nextA (.inl pq) a).time - c_A.time - 1 = wordsFor w (c_A.data.regs len) +
              (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length by dsimp [nextA]; omega] at hWStep
          rw [hExStub, hExRtr, hSimQ, foldSub_bind]
          change CoupPureQB _ _ _ c0 c1 _
            (HE.simMPrim pq >>= fun ans => foldSub HE.simMPrim stepGame _
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (nextA (.inl pq) ans.1))) st)
          intro hB0 hB1
          obtain ⟨hPos0, hNextQB⟩ := HE.hSimQB pq _ c0 c1 hB0 hB1
          obtain ⟨⟨a_ne, ha_ne⟩⟩ := hMpNE pq
          have hDwLe_ne := (hW_pq a_ne ha_ne).1
          obtain ⟨nextH, hSimH, hPostH⟩ :=
            mprim_hub_and_disp_exec HE G_geom hMode (by simp : 0 < ([primRetPC] ++ extraRets).length) rfl H
              hT₂LtBank hSitesLt hk c_A hSite hProgPR hProgDisp pq rem c_L c_rtr hFitsA (by omega) hIcoIn hUnpL hDec
              (fun a ha => let ⟨h1, h2, h3, h4, _⟩ := hAnsA a ha; ⟨h1, h2, h3, h4⟩) hMem hGL_rtr
              (hpcRtr.trans (HE.hMidHubEq dPC)) hHCRtr hPos0 hAPRtr hALRtr hAORtr hRIRtr
              ((hCapRtr 0).trans hC0) ((hCapRtr 1).trans hC1)
              (fun j => (hFrRtr (embA j) (fR_ne_fA _ j).symm (sysReg_ne_fA 16 (by decide) j).symm).trans
                ((hFrQ (embA j) (bankLink_fA_not_mem_q4 j)).trans (hRegs j)))
              (hmemRtr.trans hmemQ)
              (fun a ha => by have := (hW_pq a ha).1; omega) (by omega)
              (fun a ha tNh htNh => by have := (hW_pq a ha).1; have := G_geom.hw_hi; omega)
          rw [hSimH]
          refine CoupPure.bind (CoupPure.refl (HE.simMPrim pq)) fun ans₁ ans₂ hAnsEq => ?_
          subst hAnsEq
          have hS := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) pq ans₁.1).2 ans₁.2
          obtain ⟨hFB, hFO, hTA, hIcoOut, hHNext⟩ := hAnsA ans₁.1 hS
          obtain ⟨hDwLe, hWNext⟩ := hW_pq ans₁.1 ans₁.2
          obtain ⟨c_d, hExPost, hGL_d, hpcD, hC0D, hC1D, hRegsD, hMemD, hMemOut, hSavedD, _, htD⟩ := hPostH ans₁
          rw [hExPost]
          exact ih (nextA (.inl pq) ans₁.1) c_d st (c0 - 1) c1 qSmRem
            (wRem - (wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length))
            (min c₂ (qMpUsed + 1)) (ramDataFits_queryNext_local hFitsA outLen outR _ hFB) hHNext
            (hC.2 (.next (nextA (.inl pq) ans₁.1)) (ramStepWithin_query_mem_supportAnsAt (nextA := nextA (.inl pq)) hSW_q hS hFB hFO hTA))
            hWNext (hQB_pq ans₁.1 ans₁.2) (Nat.min_le_left _ _) hGL_d
            (hParentPres hPL
              (fun rg hS0 => (hSavedD rg (isHubSavedReg_of_isSavedAbove hS0) (link_savedAbove_ne_wl hS0 (Or.inl (by simp [IsLinkWorkSys])))
                (link_savedAbove_ne_wl hS0 (Or.inl (by simp [IsLinkWorkSys]))) (isSavedAbove_ne_fA hS0 _)).trans
                ((hFrRtr rg (link_savedAbove_ne_wl hS0 (Or.inr (Or.inl rfl))) (link_savedAbove_ne_wl hS0 (Or.inl (by simp [IsLinkWorkSys])))).trans
                  (hFrQ rg (link_not_mem_of_wl bankLink_sub_q4 (fun _ => link_savedAbove_ne_wl hS0)))))
              (fun addr hM => hMemOut addr
                (by have h := isSavedMemAbove_not_hub G_geom hM; unfold hubBuf1Addr hubBuf2Addr at h; rcases h with h | h <;> [left; right] <;> omega)
                (isSavedMemAbove_disj_ico4B G_geom hIcoOut hM)))
            hC0D hC1D hpcD hRegsD hMemD
            (by dsimp only [nextA] at hTA ⊢; unfold stage2PrimQueryGlue; have := G_geom.hw_hi; omega)
            (hNextQB ans₁).1 (hNextQB ans₁).2
        · -- Subcase `.inr sq` (`SessGA` query via `sessQBridge_exec` / `sessQRet_exec`)
          obtain ⟨tl, hBsTrue, hDecSq⟩ := tail_of_decode_inr hDec
          have hCHere := hC.1; simp only [hpA] at hCHere
          obtain ⟨hRawLenLe, sq', hConsEq⟩ := hBsTrue ▸ hCHere hPreT
          injection hConsEq with _ hTlEq
          rw [hTlEq, ← List.append_nil (BitCodec.encode sq'), (lawful_sessG_domain ℓ) sq' []] at hDecSq
          obtain ⟨hSqEq, rfl⟩ := Prod.mk.inj (Option.some.inj hDecSq); rw [hSqEq] at hTlEq
          let qBits := BitCodec.encode sq
          have hRawEq : unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = true :: qBits := hBsTrue.trans (congrArg (true :: ·) hTlEq)
          have hQLenEq : c_A.data.regs len = (true :: qBits).length := by
            have := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len); rw [hRawEq] at this; exact this.symm
          have hQBitsLe : qBits.length ≤ n_sess := by rw [hQLenEq, List.length_cons] at hRawLenLe; omega
          have hQB_sq_pos : 0 < qSmRem ∧ ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) sq a →
              IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (nextA (.inr sq) a))) (fun q => q matches .inr (.inr _)) (qSmRem - 1) := by
            rw [hSimQ, isQueryBoundP_query_bind_iff] at hQB
            exact ⟨hQB.1.resolve_left (by simp), fun a ha => by simpa using hQB.2 ⟨a, (shortAnsAt_sum_inr_iff _ _ sq a).2 ha⟩⟩
          have hPosWIn : 0 < wordsFor w (c_A.data.regs len) := by unfold wordsFor; simp [Nat.ne_of_gt hw0, hQLenEq]; omega
          have hPtrLt4B := hIcoIn (c_A.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          obtain ⟨c_rtr, hExRtr, hGL_rtr, hpcRtr, _, hAPRtr, hALRtr0, hAORtr, hRIRtr, hFrRtr, hCapRtr, hmemRtr, _, htRtr⟩ :=
            qRouter2_exec_from_q (spec_out := spec_out) (maxTime := maxTime) hw1 hProgRtr hGL_q hpcQ hAPQ hALQ hAOQ hRIQ hPtrLt4B
              (by rw [hmemQ, hAPQ, hALQ, hUnpL, hRawEq]) hFrQ (by omega)
          simp only [↓reduceIte] at hpcRtr
          have hTimeQS := hTimeQ
          rw [show qSmRem = (qSmRem - 1) + 1 by omega, Nat.add_mul, Nat.one_mul] at hTimeQS
          unfold stage2SessExtraGlue at hTimeQS
          have hDiv : qBits.length / w ≤ qBits.length := Nat.div_le_self _ _
          obtain ⟨c_up, hExBr, hGL_up, hpcUp, hSO_up, hSR_up, hSL_up, hOP_up, hOL_up,
            hSaveQ_up, hGQ_up, hMemO_up, _, htUp, hFA_up, hSavedA_up, hCaps_up⟩ :=
            sessQBridge_exec (spec := spec_out) (maxTime := maxTime) qBits G_geom hProgBr c_rtr
              hpcRtr hGL_rtr (hALRtr0.trans hQLenEq)
              (by rw [hmemRtr, hAPRtr, hmemQ, ← hQLenEq, hUnpL, hRawEq])
              (by rw [hAPRtr, ← hQLenEq]; exact hFitInA)
              (fun x hx => by rw [hAPRtr, ← hQLenEq] at hx; exact hIcoIn x hx)
              (by unfold Fits at hFitTot ⊢; simp only [List.length_cons]; omega)
              (le_trans (wordsFor_mono w (by simp only [List.length_cons]; omega)) hSlotG)
              (by simp only [List.length_cons]; omega)
          have hPL_up : parentInv st c_up :=
            hParentPres hPL
              (fun rg hS0 => (hSavedA_up rg hS0).trans
                ((hFrRtr rg (link_savedAbove_ne_wl hS0 (Or.inr (Or.inl rfl))) (link_savedAbove_ne_wl hS0 (Or.inl (by simp [IsLinkWorkSys])))).trans
                  (hFrQ rg (link_not_mem_of_wl bankLink_sub_q4 (fun _ => link_savedAbove_ne_wl hS0)))))
              (fun addr hM => by
                have h1 : addr < advQSaveSlot w slotWords ∨ advQSaveSlot w slotWords + slotWords ≤ addr := by
                  unfold advQSaveSlot; rcases hM with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> unfold slotBase at * <;> have := G_geom.hSlot_fit <;> [left; right; right] <;> omega
                have h2 : addr < upGQSlot w slotWords 0 ∨ upGQSlot w slotWords 0 + slotWords ≤ addr := by
                  unfold upGQSlot; rcases hM with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> unfold slotBase at * <;> have := G_geom.hSlot_fit <;> [left; left; right] <;> omega
                rw [hMemO_up addr h1 h2, hmemRtr, hmemQ])
          rw [hExStub, hExRtr, hExBr, hSimQ, foldSub_bind]
          change CoupPureQB _ _ _ c0 c1 _
            (stepGame sq st (fun ans st' => foldSub HE.simMPrim stepGame _
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (nextA (.inr sq) ans.1))) st'))
          let bRem := (T₂ - (c_A.time + 1)) + (q_sm + c₂ - (c_A.queries + 1)) * stage2PrimQueryGlue +
            (qSmRem - 1) * stage2SessExtraGlue n_sess nAns + 12 * wRem + (21 * (qBits.length + 1 + nAns) + 2 * w + 40)
          refine hStepGame sq st c0 c1 bRem qMpUsed c_up _ hQBitsLe hGL_up hPL_up
            ((hCaps_up 0).trans ((hCapRtr 0).trans hC0)) ((hCaps_up 1).trans ((hCapRtr 1).trans hC1))
            hpcUp hOP_up hOL_up hGQ_up
            (by dsimp only [bRem]; simp only [List.length_cons] at htUp; unfold stage2PrimQueryGlue stage2SessExtraGlue; have := G_geom.hw_hi; omega)
            hMpLe fun ans ansBits st' c0' c1' _ cRet hCatAns hAnsLe
              hGL_ret hPL_ret hC0_ret hC1_ret hpcRet hAL_ret hUnp_ret hAP_ge hAP_loc hSavedB_ret hSavedMB_ret hTime_ret _ => ?_
          have hS := (shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) sq ans.1).2 ans.2
          obtain ⟨hFB, hFO, hTA, hIcoOut, hHNext⟩ := hAnsA ans.1 hS
          have hInSupp := ramStepWithin_query_mem_supportAnsAt (nextA := nextA (.inr sq)) hSW_q hS hFB hFO hTA
          let bits := BitCodec.encode (⟨.inr sq, ans.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
          have hBitsEq : bits = (true :: qBits) ++ ansBits := by
            change true :: BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') = _; rw [hCatAns, List.cons_append]
          have hBitsLen : bits.length = (true :: qBits).length + ansBits.length := by rw [hBitsEq, List.length_append]
          have hSO_ret : cRet.data.regs regAdvSaveOut = c_A.data.regs outR :=
            (hSavedB_ret regAdvSaveOut (Or.inr ⟨⟨3, by decide⟩, Or.inl ⟨by decide, by decide⟩, rfl⟩)).trans (hSO_up.trans hAORtr)
          have hSR_ret : cRet.data.regs regAdvSaveRet = k :=
            (hSavedB_ret regAdvSaveRet (Or.inr ⟨⟨4, by decide⟩, Or.inl ⟨by decide, by decide⟩, rfl⟩)).trans (hSR_up.trans hRIRtr)
          have hSL_ret : cRet.data.regs regAdvSaveQLen = (true :: qBits).length :=
            (hSavedB_ret regAdvSaveQLen (Or.inr ⟨⟨5, by decide⟩, Or.inl ⟨by decide, by decide⟩, rfl⟩)).trans hSL_up
          have hSlotQ' : wordsFor w (true :: qBits).length ≤ slotWords := le_trans (wordsFor_mono w (by simp only [List.length_cons]; omega)) hSlotG
          obtain ⟨c_d, hExPostRet, hGL_d, hpcD, hmemD, hValD, hFA_d, hSavedA_d, hCaps_d, htD⟩ :=
            stage2Sub_postSessRet_exec (spec_out := spec_out) (maxTime := maxTime) qBits ansBits G_geom hSitesLt hk hLeafK hProgBr hProgDisp cRet
              (by rw [hpcRet]; ring) hGL_ret
              ((unpackWords_congr w (advQSaveSlot w slotWords) (true :: qBits).length fun idx hidx =>
                hSavedMB_ret _ (Or.inr ⟨by unfold advQSaveSlot slotBase; omega, by unfold advQSaveSlot slotBase; omega⟩)).trans hSaveQ_up)
              hSL_ret hSR_ret hAL_ret hUnp_ret ⟨by simpa using hAP_ge, by simpa using hAP_loc⟩
              (by rw [hSO_ret, ← hBitsLen, ← packBits_length hw0]; exact hFO)
              (fun x hx => by rw [hSO_ret, ← hBitsLen, ← packBits_length hw0] at hx; exact hIcoOut x hx)
              hSlotQ' (by unfold Fits at hFitTot ⊢; simp only [List.length_cons]; omega)
              (by dsimp only [bRem] at hTime_ret; omega)
          rw [hExPostRet]
          exact ih (nextA (.inr sq) ans.1) c_d st' c0' c1' (qSmRem - 1) wRem qMpUsed
            (ramDataFits_queryNext_local hFitsA outLen outR bits hFB) hHNext (hC.2 _ hInSupp)
            (by simpa [hpA, hRawEq] using hW _ hInSupp) (hQB_sq_pos.2 ans.1 ans.2) hMpLe hGL_d
            (hParentPres hPL_ret hSavedA_d fun addr hM => by
              rw [hmemD, writeWords_out _ _ _ _ (by rw [hSO_ret, ← hBitsEq]; exact isSavedMemAbove_disj_ico4B G_geom hIcoOut hM)])
            ((hCaps_d 0).trans hC0_ret) ((hCaps_d 1).trans hC1_ret) (by dsimp [nextA]; omega)
            (fun j => by
              dsimp only [nextA]; by_cases hj : j = outLen
              · subst hj; rw [Function.update_self, hValD, ← hBitsEq]
              · rw [Function.update_of_ne hj, hFA_d j hj, hSavedB_ret (embA j) (Or.inl ⟨j, rfl⟩), hFA_up j,
                  hFrRtr (embA j) (fR_ne_fA _ j).symm (sysReg_ne_fA 16 (by decide) j).symm, hFrQ (embA j) (bankLink_fA_not_mem_q4 j), hRegs j])
            (fun a ha => by
              dsimp only [nextA]; rw [hmemD, hSO_ret, ← hBitsEq]
              by_cases hIn : c_A.data.regs outR ≤ a ∧ a < c_A.data.regs outR + (packBits w bits).length
              · have hk' : a - c_A.data.regs outR < (packBits w bits).length := by omega
                rw [show a = c_A.data.regs outR + (a - c_A.data.regs outR) by omega, writeWords_in _ _ _ _ hk', writeWords_in _ _ _ _ hk']
              · dsimp only [bits] at hIn ⊢
                rw [writeWords_out _ _ _ _ (by omega), writeWords_out _ _ _ _ (by omega),
                  hSavedMB_ret a (Or.inl (by omega)),
                  hMemO_up a (Or.inl (by unfold advQSaveSlot slotBase; omega)) (Or.inl (by unfold upGQSlot slotBase; omega)),
                  hmemRtr, hmemQ, hMem a ha])
            (by dsimp only [nextA]; dsimp only [bRem] at hTime_ret; omega)
      · -- `haltSite`
        have hcAT_lt : c_A.time < T₂ := by omega
        obtain ⟨c_done, hExH, hpcDone, hmemDone, _, htcDone, htDone, hAPDone, hALDone, hFrDone⟩ := hStubL (by omega)
        have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A = pure (some (outBits, c_A')) := by
          rw [ramExec_step w p₂ T₂ c_A hcAT_lt, hSW, pure_bind]
        obtain ⟨y, remB, hDecB⟩ := hPost
        rw [hExH, hExA]; simp only [simulateQ_pure, foldSub_pure]
        rw [show decodeOrDefault dOut outBits = decodeOrDefault false outBits by unfold decodeOrDefault; rw [hDecB]]
        exact hExit (decodeOrDefault false outBits) st c0 c1 qMpUsed c_done
          (globalStateInv_of_fr_wl hGL bankLink_sub_h2 hFrDone
            (fun a => by rw [hmemDone]; exact hGL.hMemFits a) (fun a ha => by rw [htcDone] at ha; exact hGL.hTouched a ha))
          (hParentPres hPL (fun rg hS0 => hFrDone rg (link_not_mem_of_wl bankLink_sub_h2 (fun _ => link_savedAbove_ne_wl hS0)))
            (fun addr _ => congrFun hmemDone addr))
          ((hFrDone (capReg 0) (link_not_mem_of_wl bankLink_sub_h2 (fun _ => link_capReg_ne_wl 0))).trans hC0)
          ((hFrDone (capReg 1) (link_not_mem_of_wl bankLink_sub_h2 (fun _ => link_capReg_ne_wl 1))).trans hC1)
          hpcDone (by rw [hAPDone, hALDone]; exact hFitH) (fun x hx => by rw [hAPDone, hALDone] at hx; exact hIcoH x hx)
          (by rw [hmemDone, hAPDone, hALDone, hUnpH]) (by omega) hMpLe

end Stage2SubEngine

/-! ## §2B. Dynamic Stage-1 Prologue Code & `CoupPureQB` Execution Engine (`l3Prologue_exec_coupQB`) -/

section Stage1PrologueEngine

private theorem unpackWords_eq_take_of_le (w : ℕ) (hw0 : 0 < w) (mem : ℕ → ℕ) (addr m n : ℕ)
    (hle : m ≤ n) :
    unpackWords w mem addr m = (unpackWords w mem addr n).take m := by
  apply List.ext_getElem
  · rw [unpackWords_length hw0, List.length_take, unpackWords_length hw0, Nat.min_eq_left hle]
  · intro i hi1 hi2
    rw [unpackWords_length hw0] at hi1
    rw [List.getElem_take, unpackWords_getElem hw0 mem addr m i hi1,
      unpackWords_getElem hw0 mem addr n i (lt_of_lt_of_le hi1 hle)]

/-- Map an `OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS)` whose `SessGA`
queries are unreachable (`0` budget) into `OracleComp (unifSpec + specAnsAt spec_out ansOut)` via
`HE.simMPrim`, falling back to `pure dflt` if a dead `.inr (.inr _)` node were ever encountered. -/
@[expose] def liftStage1AnsComp {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    {nAns : ℕ} {α : Type} (dflt : α) :
    OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) α →
    OracleComp (unifSpec + specAnsAt spec_out ansOut) α :=
  OracleComp.construct
    (C := fun _ => OracleComp (unifSpec + specAnsAt spec_out ansOut) α)
    (fun a => pure a)
    (fun q _ rec =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>= rec
      | .inr (.inl pq) =>
          HE.simMPrim pq >>= fun ans =>
            rec ⟨ans.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ => nAns) pq ans.1).2 ans.2⟩
      | .inr (.inr _) => pure dflt)

@[simp] theorem liftStage1AnsComp_pure {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    {nAns : ℕ} {α : Type} (dflt a : α) :
    liftStage1AnsComp (nAns := nAns) HE dflt (pure a) = pure a := rfl

theorem liftStage1AnsComp_bind_of_noInr {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    {nAns : ℕ} {α β : Type} (dflt₁ : α) (dflt₂ : β)
    (t₁ : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) α)
    (t₂ : α → OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) β)
    (hZeroSm : IsQueryBoundP t₁ (fun q => q matches .inr (.inr _)) 0) :
    liftStage1AnsComp HE dflt₂ (t₁ >>= t₂) =
      (liftStage1AnsComp HE dflt₁ t₁ >>= fun x => liftStage1AnsComp HE dflt₂ (t₂ x)) := by
  induction t₁ using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hZeroSm
      rw [bind_assoc]
      rcases q with u | (pq | sq)
      · change ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>=
            fun v => liftStage1AnsComp HE dflt₂ (mx v >>= t₂)) =
          (((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>=
            fun v => liftStage1AnsComp HE dflt₁ (mx v)) >>= _)
        rw [bind_assoc]
        exact bind_congr fun v => ih v (by simpa using hZeroSm.2 v)
      · change (HE.simMPrim pq >>= fun ans =>
            liftStage1AnsComp HE dflt₂ (mx ⟨ans.1, _⟩ >>= t₂)) =
          ((HE.simMPrim pq >>= fun ans =>
            liftStage1AnsComp HE dflt₁ (mx ⟨ans.1, _⟩)) >>= _)
        rw [bind_assoc]
        exact bind_congr fun ans => ih _ (by simpa using hZeroSm.2 _)
      · exfalso
        rcases hZeroSm.1 with hF | hLt
        · simp at hF
        · omega

/-- Dynamic Stage-1 prologue code (`(if saveTopSlot28 then 17 else 0) + unitLen + 30` instructions):
1. Optional `17`-instruction `saveTopSlot28` prefix copying `inBitLen` bits from `mem[1..]` into
   `slotBase w slotWords 28` (`topSlot28`) and zeroing `mem[0 .. 1 + wordsFor w inBitLen]`.
2. `compileAdvUnit` on `p₁` (`qStubPC := p1QStubPC`, `haltStubPC := p1HaltPC`).
3. `4`-instruction `p1QStub` (`callerBase`, jumping to `afterDPC + hubOff`, returning at `+2`).
4. `26`-instruction `p1Halt` copying the `768`-bit `PrefixCtx` prefix (`encode_prefixCtx_eq_take_768`)
   into `ctxSlotAddr w slotWords` and jumping to `nextPC`. -/
@[expose] def l3ProloguePreCode {r_A : ℕ} (w slotWords inBitLen basePC : ℕ)
    (saveTopSlot28 : Bool) : RAMProgram (linkRegs rChain r_A) :=
  if saveTopSlot28 then
    let nw := wordsFor w inBitLen
    [ .const regAPtr 1,
      .const regOutPtr (slotBase w slotWords 28),
      .const regALen nw ] ++
    copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
    zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + nw) (basePC + 11)
  else []

@[simp] theorem l3ProloguePreCode_length {r_A : ℕ} (w slotWords inBitLen basePC : ℕ)
    (saveTopSlot28 : Bool) :
    (l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28).length =
      if saveTopSlot28 then 17 else 0 := by
  cases saveTopSlot28 <;> simp [l3ProloguePreCode, copyWordsCode_length, zeroWordsCode_length]

@[expose] def l3PrologueCode {r_A : ℕ}
    (w slotWords inBitLen callerBase hubOff : ℕ) (saveTopSlot28 : Bool)
    (p₁ : RAMProgram r_A)
    (basePC nextPC afterDPC faultPC : ℕ) : RAMProgram (linkRegs rChain r_A) :=
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0
  let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen
  let p1HaltPC := p1QStubPC + 4
  let dispPC := advDispBasePC p1BasePC p₁
  l3ProloguePreCode w slotWords inBitLen basePC saveTopSlot28 ++
  compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    p1BasePC p1QStubPC p1HaltPC faultPC p₁ ++
  [ .const (regHubCaller hrChain) callerBase,
    .jump (afterDPC + hubOff),
    .copy regSrcB regOutLen,
    .jump dispPC ] ++
  [ .const regALen 768,
    .const regOutPtr (ctxSlotAddr w slotWords),
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3) ++
  [ .jump nextPC ]

theorem l3PrologueCode_length {r_A : ℕ}
    (w slotWords inBitLen callerBase hubOff : ℕ) (saveTopSlot28 : Bool)
    (p₁ : RAMProgram r_A)
    (basePC nextPC afterDPC faultPC : ℕ) :
    let embA := fA (r_R := rChain) (r_A := r_A)
    let preLen := if saveTopSlot28 then 17 else 0
    let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      0 0 0 0 p₁).length
    (l3PrologueCode w slotWords inBitLen callerBase hubOff saveTopSlot28 p₁
      basePC nextPC afterDPC faultPC).length = preLen + unitLen + 30 := by
  intro embA preLen unitLen
  dsimp only [l3PrologueCode]
  have hUL := compileAdvUnit_length_indep p₁ (basePC + preLen)
    (basePC + preLen + unitLen) (basePC + preLen + unitLen + 4) faultPC
  simp only [List.length_append, List.length_cons, List.length_nil,
    l3ProloguePreCode_length, streamAppendCode_length]
  dsimp only [embA, preLen, unitLen] at hUL ⊢
  omega

private theorem binTreeAux_progAllowed_inRange {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regRet regTmp regVal : Fin r) (hTmp : regOK regTmp = true) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      (∀ p ∈ leaves, regOK p.1 = true ∧ tgtOK p.2) →
      (∀ t, basePC ≤ t → t ≤ basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length → tgtOK t) →
      ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves)
  | _, _, _, [], _, _ | 0, _, _, _ :: _ :: _, _, _ => by simp [binTreeAux, InstrAllowed]
  | _, _, _, [(outR, retPC)], hL, _ => by obtain ⟨ho, hr⟩ := hL (outR, retPC) (by simp); simp [binTreeAux, InstrAllowed, ho, hr]
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, hL, hIn => by
      let ls := l₁ :: l₂ :: rest
      let rTree := binTreeAux regRet regTmp regVal fuel (idxBase + ls.length / 2) (basePC + 2) (ls.drop (ls.length / 2))
      let lTree := binTreeAux regRet regTmp regVal fuel idxBase (basePC + 2 + rTree.length) (ls.take (ls.length / 2))
      have hTotLen : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC (l₁ :: l₂ :: rest)).length = 2 + rTree.length + lTree.length := by
        dsimp only [ls, rTree, lTree, binTreeAux]; simp; omega
      refine progAllowed_append (progAllowed_append
        (progAllowed_cons.2 ⟨by simp [InstrAllowed, hTmp], progAllowed_cons.2 ⟨hIn (basePC + 2 + rTree.length) (by omega) (by omega), progAllowed_nil _ _⟩⟩)
        (binTreeAux_progAllowed_inRange regRet regTmp regVal hTmp fuel _ (basePC + 2) _ (fun p hp => hL p (List.mem_of_mem_drop hp))
          (fun t ht1 ht2 => hIn t (by omega) (by change t ≤ basePC + 2 + rTree.length at ht2; omega))))
        (binTreeAux_progAllowed_inRange regRet regTmp regVal hTmp fuel idxBase _ _ (fun p hp => hL p (List.mem_of_mem_take hp))
          (fun t ht1 ht2 => hIn t (by omega) (by change t ≤ basePC + 2 + rTree.length + lTree.length at ht2; omega)))

private theorem advQuerySitesAux_len_add {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advQuerySitesAux pc xs).length = (advQuerySitesAux 0 xs).length
  | _, [] => rfl
  | pc, i :: rest => by cases i <;> simp [advQuerySitesAux, advQuerySitesAux_len_add (pc + 1) rest, advQuerySitesAux_len_add 1 rest]

private theorem advHaltSitesAux_len_add {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advHaltSitesAux pc xs).length = (advHaltSitesAux 0 xs).length
  | _, [] => rfl
  | pc, i :: rest => by cases i <;> simp [advHaltSitesAux, advHaltSitesAux_len_add (pc + 1) rest, advHaltSitesAux_len_add 1 rest]

private theorem mem_advQuerySitesAux_lt {r_A : ℕ} :
    ∀ (pc₀ : ℕ) (xs : List (RAMInstr r_A)) {s}, s ∈ advQuerySitesAux pc₀ xs → s.1 < pc₀ + xs.length
  | _, [], _, h => by simp [advQuerySitesAux] at h
  | pc₀, i :: rest, s, h => by
      cases i with
      | query _ _ _ _ =>
          rcases List.mem_cons.1 h with rfl | hR; { simp }; { have := mem_advQuerySitesAux_lt (pc₀ + 1) rest hR; simp; omega }
      | _ => have := mem_advQuerySitesAux_lt (pc₀ + 1) rest h; simp; omega

private theorem compileAdvBodyAux_progAllowed_inRange {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r) (hEmb : ∀ j, regOK (embA j) = true)
    (advBasePC qStubsBase hStubsBase faultPC L_A maxPC : ℕ)
    (hLA : advBasePC + L_A ≤ maxPC) (hQGe : advBasePC ≤ qStubsBase) (hHGe : advBasePC ≤ hStubsBase)
    (hFault : tgtOK faultPC) (hIn : ∀ t, advBasePC ≤ t → t ≤ maxPC → tgtOK t) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      qStubsBase + 5 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ maxPC →
      hStubsBase + 3 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ maxPC →
      ProgAllowed regOK tgtOK (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs)
  | _, _, [], _, _ => by simp [compileAdvBodyAux, InstrAllowed, hFault]
  | qOrd, hOrd, instr :: rest, hQBnd, hHBnd => by
      simp only [compileAdvBodyAux, progAllowed_cons]
      cases instr with
      | const d _ | copy d _ | bin _ d _ _ | load d _ | rand d _ =>
          simp only [advQuerySitesAux, advHaltSitesAux, advQuerySitesAux_len_add 1 rest, advHaltSitesAux_len_add 1 rest] at hQBnd hHBnd
          exact ⟨by simp [InstrAllowed, hEmb d], compileAdvBodyAux_progAllowed_inRange embA hEmb advBasePC qStubsBase hStubsBase faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd hOrd rest (by omega) (by omega)⟩
      | store _ _ =>
          simp only [advQuerySitesAux, advHaltSitesAux, advQuerySitesAux_len_add 1 rest, advHaltSitesAux_len_add 1 rest] at hQBnd hHBnd
          exact ⟨by simp [InstrAllowed], compileAdvBodyAux_progAllowed_inRange embA hEmb advBasePC qStubsBase hStubsBase faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd hOrd rest (by omega) (by omega)⟩
      | jump t | branch _ t =>
          simp only [advQuerySitesAux, advHaltSitesAux, advQuerySitesAux_len_add 1 rest, advHaltSitesAux_len_add 1 rest] at hQBnd hHBnd
          exact ⟨by dsimp [InstrAllowed]; split_ifs; { exact hIn (advBasePC + t) (by omega) (by omega) }; { exact hFault }, compileAdvBodyAux_progAllowed_inRange embA hEmb advBasePC qStubsBase hStubsBase faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd hOrd rest (by omega) (by omega)⟩
      | «macro» _ _ _ _ _ =>
          simp only [advQuerySitesAux, advHaltSitesAux, advQuerySitesAux_len_add 1 rest, advHaltSitesAux_len_add 1 rest] at hQBnd hHBnd
          exact ⟨hFault, compileAdvBodyAux_progAllowed_inRange embA hEmb advBasePC qStubsBase hStubsBase faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd hOrd rest (by omega) (by omega)⟩
      | query _ _ _ _ =>
          simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, advQuerySitesAux_len_add 1 rest, advHaltSitesAux_len_add 1 rest] at hQBnd hHBnd
          exact ⟨hIn (qStubsBase + 5 * qOrd) (by omega) (by omega), compileAdvBodyAux_progAllowed_inRange embA hEmb advBasePC qStubsBase hStubsBase faultPC L_A maxPC hLA hQGe hHGe hFault hIn (qOrd + 1) hOrd rest (by omega) (by omega)⟩
      | halt _ _ =>
          simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, advQuerySitesAux_len_add 1 rest, advHaltSitesAux_len_add 1 rest] at hQBnd hHBnd
          exact ⟨hIn (hStubsBase + 3 * hOrd) (by omega) (by omega), compileAdvBodyAux_progAllowed_inRange embA hEmb advBasePC qStubsBase hStubsBase faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd (hOrd + 1) rest (by omega) (by omega)⟩

private theorem compileQueryStubsAux_progAllowed_local {r_A r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r) (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC : ℕ)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true) (hO : regOK regAOut = true) (hR : regOK regRetIdx = true) (hQH : tgtOK qHandlerPC) :
    ∀ (k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      ProgAllowed regOK tgtOK (Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites)
  | _, [] => progAllowed_nil _ _
  | k₀, ⟨_, _, _, _, _⟩ :: rest => progAllowed_append
      (by simp [Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStub, InstrAllowed, hP, hL, hO, hR, hQH])
      (compileQueryStubsAux_progAllowed_local embA regAPtr regALen regAOut regRetIdx qHandlerPC hP hL hO hR hQH (k₀ + 1) rest)

private theorem compileHaltStubs_progAllowed_local {r_A r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r) (regAPtr regALen : Fin r) (hHandlerPC : ℕ)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true) (hHH : tgtOK hHandlerPC) :
    ∀ (sites : List (ℕ × Fin r_A × Fin r_A)),
      ProgAllowed regOK tgtOK (Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStubs embA regAPtr regALen hHandlerPC sites)
  | [] => progAllowed_nil _ _
  | ⟨_, _, _⟩ :: rest => progAllowed_append
      (by simp [Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStub, InstrAllowed, hP, hL, hHH])
      (compileHaltStubs_progAllowed_local embA regAPtr regALen hHandlerPC hP hL hHH rest)

private theorem compileAdvUnit_progAllowed_inRange {r_A r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r) (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A)
    (hEmb : ∀ j, regOK (embA j) = true) (hP : regOK regAPtr = true) (hL : regOK regALen = true)
    (hO : regOK regAOut = true) (hR : regOK regRetIdx = true) (hTmp : regOK regTmp = true)
    (hQH : tgtOK qHandlerPC) (hHH : tgtOK hHandlerPC) (hFault : tgtOK faultPC)
    (hIn : ∀ t, advBasePC ≤ t → t ≤ advBasePC + (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal advBasePC qHandlerPC hHandlerPC faultPC p_A).length → tgtOK t) :
    ProgAllowed regOK tgtOK (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal advBasePC qHandlerPC hHandlerPC faultPC p_A) := by
  let totLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal advBasePC qHandlerPC hHandlerPC faultPC p_A).length
  have hTotGe : p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length + 3 * (advHaltSitesAux 0 p_A).length +
      (binTreeAux regRetIdx regTmp regVal (advDispFuel (advQuerySitesAux 0 p_A).length) 0
        (advBasePC + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length + 3 * (advHaltSitesAux 0 p_A).length)
        (advDispLeaves embA advBasePC (advQuerySitesAux 0 p_A))).length = totLen := by
    simp only [totLen, compileAdvUnit, List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]
  dsimp only [compileAdvUnit]
  refine progAllowed_append (progAllowed_append (progAllowed_append
    (compileAdvBodyAux_progAllowed_inRange embA hEmb advBasePC _ _ faultPC p_A.length (advBasePC + totLen) (by omega) (by omega) (by omega) hFault hIn 0 0 p_A (by omega) (by omega))
    (compileQueryStubsAux_progAllowed_local embA regAPtr regALen regAOut regRetIdx qHandlerPC hP hL hO hR hQH 0 _))
    (compileHaltStubs_progAllowed_local embA regAPtr regALen hHandlerPC hP hL hHH _))
    (binTreeAux_progAllowed_inRange regRetIdx regTmp regVal hTmp _ 0 _ _
      (fun p hp => by
        simp only [advDispLeaves, List.mem_map] at hp; obtain ⟨s, hs, rfl⟩ := hp
        have := mem_advQuerySitesAux_lt 0 p_A hs; exact ⟨hEmb s.2.2.2.2, hIn (advBasePC + s.1 + 1) (by omega) (by omega)⟩)
      (fun t ht1 ht2 => hIn t (by omega) (by omega)))

theorem l3PrologueCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords inBitLen callerBase hubOff : ℕ) (hHubOff : hubOff ≤ 447)
    (saveTopSlot28 : Bool) (p₁ : RAMProgram r_A)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hNext : tgtOK nextPC) (hAfter : ∀ off, off ≤ 447 → tgtOK (afterDPC + off)) (hFlt : tgtOK faultPC)
    (hIn : ∀ t, basePC ≤ t →
      t ≤ basePC + ((if saveTopSlot28 then 17 else 0) +
        (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 30) →
      tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (l3PrologueCode w slotWords inBitLen callerBase hubOff saveTopSlot28 p₁ basePC nextPC afterDPC faultPC) := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0; let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen; let p1HaltPC := p1QStubPC + 4; let dispPC := advDispBasePC p1BasePC p₁
  have hUL := compileAdvUnit_length_indep p₁ p1BasePC p1QStubPC p1HaltPC faultPC
  have hDispLe : dispPC ≤ p1BasePC + unitLen := by
    rw [show unitLen = (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB p1BasePC p1QStubPC p1HaltPC faultPC p₁).length from hUL.symm]
    unfold dispPC advDispBasePC compileAdvUnit
    simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]; omega
  have hIn' : ∀ t, basePC ≤ t → t ≤ p1HaltPC + 26 → tgtOK t := fun t h1 h2 =>
    hIn t h1 (by dsimp [p1HaltPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at h2 ⊢; omega)
  dsimp only [l3PrologueCode]
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_)
    (by simp [ProgAllowed, InstrAllowed, hNext])
  · cases saveTopSlot28 with
    | false => simp [l3ProloguePreCode, ProgAllowed]
    | true =>
        dsimp only [l3ProloguePreCode]; simp only [↓reduceIte]
        have hGe17 : basePC + 17 ≤ p1HaltPC + 26 := by dsimp [p1HaltPC, p1QStubPC, p1BasePC, preLen]; omega
        refine progAllowed_append (progAllowed_append
          (by simp [ProgAllowed, InstrAllowed, isProtectedCapReg, sysReg])
          (by simp [copyWordsCode, ProgAllowed, InstrAllowed, isProtectedCapReg, sysReg,
                hIn' (basePC + 3 + 8) (by omega) (by omega), hIn' (basePC + 3 + 1) (by omega) (by omega)]))
          (zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11) rfl rfl
            (hIn' (basePC + 11 + 2) (by omega) (by omega)) (hIn' (basePC + 11 + 6) (by omega) (by omega)))
  · exact compileAdvUnit_progAllowed_inRange embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB p1BasePC p1QStubPC p1HaltPC faultPC p₁
      (fun k => by simp [embA, not_isProtectedCapReg_fA]) rfl rfl rfl rfl rfl
      (hIn' p1QStubPC (by dsimp [p1QStubPC, p1BasePC]; omega) (by omega))
      (hIn' p1HaltPC (by dsimp [p1HaltPC, p1QStubPC, p1BasePC]; omega) (by omega))
      hFlt (fun t ht1 ht2 => by rw [hUL] at ht2; exact hIn' t (by dsimp [p1BasePC] at ht1; omega) (by dsimp [p1HaltPC, p1QStubPC, unitLen, embA] at ht2 ⊢; omega))
  · have hDispIn : tgtOK dispPC := hIn' dispPC (by unfold dispPC advDispBasePC; dsimp [p1BasePC]; omega) (by omega)
    dsimp only [dispPC, p1BasePC, preLen] at hDispIn
    have hNotHC : isProtectedCapReg (regHubCaller (r_A := r_A) hrChain) = false := not_isProtectedCapReg_fR (r_A := r_A) 0
    simp only [ProgAllowed, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by simp [InstrAllowed, hNotHC], hAfter hubOff hHubOff, by simp [InstrAllowed, isProtectedCapReg, sysReg], hDispIn⟩
  · simp [ProgAllowed, InstrAllowed, isProtectedCapReg, sysReg]
  · exact streamAppendCode_progAllowed regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)
      rfl rfl rfl rfl rfl (hIn' _ (by dsimp [p1HaltPC, p1QStubPC, p1BasePC]; omega) (by omega))
      (hIn' _ (by dsimp [p1HaltPC, p1QStubPC, p1BasePC]; omega) (by omega))
      (hIn' _ (by dsimp [p1HaltPC, p1QStubPC, p1BasePC]; omega) (by omega))
      (hIn' _ (by dsimp [p1HaltPC, p1QStubPC, p1BasePC]; omega) (by omega))

theorem l3PrologueCode_instrBits_le {r_A w slotWords inBitLen callerBase hubOff : ℕ}
    (G_geom : BankGeom w slotWords) (hHubOff : hubOff ≤ 447)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w) (hCallerLt : callerBase < immCapC)
    (saveTopSlot28 : Bool) (p₁ : RAMProgram r_A) (basePC nextPC afterDPC faultPC : ℕ)
    (hEnd : basePC + ((if saveTopSlot28 then 17 else 0) +
      (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 30) + 10 < immCapC)
    (hNext : nextPC < immCapC) (hAfter : afterDPC + 460 < immCapC) (hFlt : faultPC < immCapC) :
    ((l3PrologueCode w slotWords inBitLen callerBase hubOff saveTopSlot28 p₁ basePC nextPC afterDPC faultPC).map ramInstrBits).sum ≤
    512 * (p₁.map ramInstrBits).sum + 26000 := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0; let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen; let p1HaltPC := p1QStubPC + 4; let dispPC := advDispBasePC p1BasePC p₁
  have h198 : immCapC ≤ 2 ^ 198 := by unfold immCapC; decide
  have hUL := compileAdvUnit_length_indep p₁ p1BasePC p1QStubPC p1HaltPC faultPC
  have hU := compileAdvUnit_instrSum_le_chain p1BasePC p1QStubPC p1HaltPC faultPC p₁
    (by dsimp only [embA, p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen] at hUL hEnd ⊢; rw [hUL]; omega)
    (by dsimp only [p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega)
    (by dsimp only [p1HaltPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega) (by omega)
  have hDispLt : dispPC < immCapC := by
    have hD : dispPC ≤ p1BasePC + unitLen := by
      rw [show unitLen = (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB p1BasePC p1QStubPC p1HaltPC faultPC p₁).length from hUL.symm]
      unfold dispPC advDispBasePC compileAdvUnit
      simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]; omega
    dsimp [p1BasePC, preLen, unitLen, embA] at hD hEnd; omega
  have hT28 : slotBase w slotWords 28 < immCapC := G_geom.slot_lt_immCap (by decide)
  have hCtxLt : ctxSlotAddr w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  have hB4 : 4 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have c768 : (768 : ℕ) < immCapC := by unfold immCapC; decide
  have hPreBits : ((l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28).map ramInstrBits).sum ≤ 500 * 17 := by
    cases saveTopSlot28 with
    | false => simp [l3ProloguePreCode]
    | true =>
        dsimp only [l3ProloguePreCode]; simp only [↓reduceIte]
        have hSmPre : ProgSmallC
            (([ .const regAPtr 1, .const regOutPtr (slotBase w slotWords 28), .const regALen (wordsFor w inBitLen) ] : RAMProgram (linkRegs rChain r_A)) ++
              copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
              zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11)) :=
          progSmallC_append (progSmallC_append
            (by simp [ProgSmallC, InstrSmallC, regSmall_sys, c1, hT28, show wordsFor w inBitLen < immCapC by omega])
            (copyWordsCode_progSmallC _ _ _ _ _ _ _ (basePC + 3) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
            (zeroWordsCode_progSmallC _ _ _ _ 0 (1 + wordsFor w inBitLen) (basePC + 11) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega) (by omega))
        have hSum := ramInstrBits_sum_le_of_progSmallC hSmPre
        simp only [List.length_append, List.length_cons, List.length_nil, copyWordsCode_length, zeroWordsCode_length] at hSum; omega
  have rsHC : RegSmall (regHubCaller (r_A := r_A) hrChain) = true := regSmall_fR_chain _
  have hSmTail : ProgSmallC
      (([ .const (regHubCaller hrChain) callerBase, .jump (afterDPC + hubOff), .copy regSrcB regOutLen, .jump dispPC ] : RAMProgram (linkRegs rChain r_A)) ++
        [ .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0 ] ++
        streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3) ++
        [ .jump nextPC ]) :=
    progSmallC_append (progSmallC_append (progSmallC_append
      (by simp [ProgSmallC, InstrSmallC, rsHC, regSmall_sys, hCallerLt, show afterDPC + hubOff < immCapC by omega, hDispLt])
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, c768, hCtxLt, c0]))
      (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ (p1HaltPC + 3) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
        (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
        (by dsimp [p1HaltPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega)))
      (by simp [ProgSmallC, InstrSmallC, hNext])
  have hBTail := ramInstrBits_sum_le_of_progSmallC hSmTail
  simp only [List.length_append, List.length_cons, List.length_nil, streamAppendCode_length, List.map_append, List.sum_append] at hBTail
  dsimp only [l3PrologueCode]; simp only [List.map_append, List.sum_append]
  dsimp only [embA, p1BasePC, p1QStubPC, p1HaltPC, dispPC, preLen, unitLen] at hU hPreBits hBTail ⊢; omega

private theorem zeroSmExec_stage1 {Pt : Type} [BitCodec Pt] {ℓ r_A w T_exec c_exec Sp nAns : ℕ}
    (p₁ : RAMProgram r_A) {post₁ : List Bool → RAMSnapshot r_A → ℕ → ℕ → ℕ → Prop} :
    ∀ (fuel : ℕ) (c : RAMCfg r_A) (wAcc : ℕ),
      ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel wAcc c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (fun _ bs => bs.head? = some false) p₁ T_exec
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) fuel c →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
        (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c)) (fun q => q matches .inr (.inr _)) 0
  | 0, _, _, hHT, _ => False.elim hHT
  | fuel + 1, c, wAcc, hHT, hC => by
      obtain ⟨hLt, _⟩ := restrictAnsAt_ramStepWithin_eq_of_halts_local (ramRunHaltsTimedWords_to_ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) hHT) le_rfl
      rw [ramExec_step w p₁ T_exec c hLt, simulateQ_bind]
      refine isQueryBoundP_bind_zero_local (isQueryBoundP_of_ansAt (W := MPrimGA ℓ Pt + SessGA ℓ) _ _ _ (m := 0) ?_) fun st hst => ?_
      · unfold ramStepWithin; rcases hp : p₁[c.pc]? with _ | instr
        · exact isQueryBoundP_pure _ _ _
        · dsimp only; split_ifs with hPre
          · refine isQueryBoundP_bind_zero_local ?_ fun st _ => by cases st <;> (dsimp only; try split_ifs) <;> exact isQueryBoundP_pure _ _ _
            unfold ramStep; simp only [hp]; cases instr with
            | rand d s =>
                change IsQueryBoundP (liftM ((unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).query (.inl (c.data.regs s))) >>= _) _ 0
                rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun _ => isQueryBoundP_pure _ _ _⟩
            | query ptr len outR outLen =>
                dsimp only; split_ifs with hFitIn
                · rcases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨pq | sq, rem⟩
                  · exact isQueryBoundP_pure _ _ _
                  · change IsQueryBoundP (liftM ((unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).query (.inr (.inl pq))) >>= _) _ 0
                    rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun _ => by dsimp only; split_ifs <;> exact isQueryBoundP_pure _ _ _⟩
                  · exfalso; obtain ⟨_, hBsTrue, _⟩ := tail_of_decode_inr hDec
                    have hHd := hC.1; simp only [hp] at hHd; simp only [ramInstrPreCost] at hPre
                    have hF := hHd (by omega); rw [hBsTrue] at hF; simp at hF
                · exact isQueryBoundP_pure _ _ _
            | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none, isQueryBoundP_pure]
            | _ => dsimp only; (try split_ifs) <;> exact isQueryBoundP_pure _ _ _
          · exact isQueryBoundP_pure _ _ _
      · have hN := hHT.2.2.2.2.2 st hst; have hCN := hC.2 st hst
        cases st with
        | fault => exact False.elim hN
        | halt _ _ => exact isQueryBoundP_pure _ _ _
        | next c' =>
            dsimp only [ramRunHaltsTimedWords] at hN; rcases hp : p₁[c.pc]? with _ | ins
            · simp only [hp] at hN; exact zeroSmExec_stage1 p₁ fuel c' wAcc hN hCN
            · simp only [hp] at hN; cases ins with
              | query p1 l1 _ _ => dsimp only at hN; split_ifs at hN <;> exact zeroSmExec_stage1 p₁ fuel c' _ hN hCN
              | _ => exact zeroSmExec_stage1 p₁ fuel c' wAcc hN hCN

private theorem l3ProloguePre_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords inBitLen maxTime basePC cap0 cap1 : ℕ}
    {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hProgPre : ProgAt p basePC (l3ProloguePreCode w slotWords inBitLen basePC saveTopSlot28))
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
        unpackWords w c_p1.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x) ∧
      c_p1.queries = 0 ∧
      c_p1.time ≤ c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  cases saveTopSlot28 with
  | false =>
      have hIB0 : inBitLen = 0 := hInZeroFalse rfl
      refine ⟨c_prol, rfl, hGProl, ?_, hCap0Prol, hCap1Prol, hFR0, hFA0, ?_,
        fun h => Bool.noConfusion h, hQ0, by simp⟩
      · simp [hpcProl]
      · intro a _
        by_cases ha0 : a = 0
        · subst ha0; rw [hM0, hIB0]
        · exact hMZero a (by rw [hIB0, wordsFor_zero]; omega)
  | true =>
      dsimp only [l3ProloguePreCode] at hProgPre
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
      let segC : RAMProgram (linkRegs rChain r_A) := [.const regAPtr 1, .const regOutPtr t28, .const regALen nw]
      have hSafeC : StraightSafe w segC c_prol :=
        ⟨by change Fits w 1; unfold Fits; have := Nat.lt_two_pow_self (n := w); omega,
         by change Fits w t28; unfold Fits; clear * - hT28End hPow hPosB; omega,
         by change Fits w nw; unfold Fits; rw [hNwEq]; clear * - hInBank0 hPow hPosB; omega, trivial⟩
      let s3 := straightExec segC c_prol
      have e02 : ramExec (spec := spec_out) w p maxTime c_prol = ramExec (spec := spec_out) w p maxTime s3 :=
        ramExec_of_straightExec (hpcProl ▸ hPreConsts) hSafeC (by simp [segC]; clear * - hTimePre; omega)
      have hpc3 : s3.pc = basePC + 3 := by rw [straightExec_pc hSafeC, hpcProl]; rfl
      have ht3 : s3.time = c_prol.time + 3 := straightExec_time hSafeC
      have hq3 : s3.queries = 0 := (straightExec_queries hSafeC).trans hQ0
      have hmem3 : s3.data.mem = c_prol.data.mem := straightExec_mem_of_noStore hSafeC rfl
      have htc3 : s3.touched = c_prol.touched := straightExec_touched_of_noMem hSafeC rfl
      have hFr3 : ∀ rg, rg ∉ ([regAPtr, regOutPtr, regALen] : List _) → s3.data.regs rg = c_prol.data.regs rg :=
        fun rg h => straightExec_reg_of_not_mem hSafeC h
      have hCWR : CopyWordsRegs (r := linkRegs rChain r_A)
          regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 :=
        ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩
      have hAP3 : s3.data.regs regAPtr = 1 := by
        simp [s3, segC, straightExec, straightStep1, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regOutPtr)]
      have hOP3 : s3.data.regs regOutPtr = t28 := by
        simp [s3, segC, straightExec, straightStep1, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regALen)]
      have hAL3 : s3.data.regs regALen = nw := by simp [s3, segC, straightExec, straightStep1, RAMData.set]
      have hO3 : s3.data.regs regOne = 1 := (hFr3 regOne (by simp [sysReg, Fin.ext_iff])).trans hGProl.hOne
      obtain ⟨s4, e3, hpc4, hmem4, hq4, htc4, ht4, hfr4⟩ :=
        copyWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) hCWR hPreCopy s3 hpc3 hO3
          (by rw [hAP3, hAL3, hOP3, hNwEq]; clear * - hInBank0 hT28Ge; exact Or.inl (by omega))
          (by rw [hAP3, hAL3, hNwEq]; unfold Fits; clear * - hInBank0 hPow hPosB; omega)
          (by rw [hOP3, hAL3]; unfold Fits; clear * - hT28End hPow hPosB; omega)
          (by rw [hAL3, hNwEq, ht3]; clear * - hTimePre; omega)
      rw [hAP3, hOP3, hAL3, hmem3] at hmem4
      rw [hAP3, hOP3, hAL3, htc3] at htc4
      rw [hAL3, ht3] at ht4
      have hNodupZ : List.Nodup ([regZero, regOne, regTmp1, regTmp2] : List (Fin (linkRegs rChain r_A))) := by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
          ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩
      obtain ⟨s5, e4, hpc5, hmem5, hq5, htc5, ht5, hfr5⟩ :=
        zeroWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime)
          regZero regOne regTmp1 regTmp2 hNodupZ 0 (1 + nw) (basePC + 11)
          (by unfold Fits; rw [Nat.zero_add, hNwEq]; clear * - hInBank0 hPow hPosB; omega)
          hPreZero s4 (by clear * - hpc4; omega)
          ((hfr4 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans
            ((hFr3 regZero (by simp [sysReg, Fin.ext_iff])).trans hGProl.hZero))
          ((hfr4 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hO3)
          (by rw [hNwEq] at ht4 ⊢; clear * - ht4 hTimePre; omega)
      have hFr5 : ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List _) →
          s5.data.regs rg = c_prol.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nAP, nOP, nAL, nCu, nT1, nT2⟩
        rw [hfr5 rg nT1 nT2, hfr4 rg nCu nT1 nT2, hFr3 rg (by simp [nAP, nOP, nAL])]
      have hSub5 : ∀ y ∈ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List (Fin (linkRegs rChain r_A))),
          IsLinkWorkSys y := fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsLinkWorkSys]
      have hSub5WL : ∀ y ∈ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List (Fin (linkRegs rChain r_A))),
          IsLinkWorkOrLowFR y := fun y hy => Or.inl (hSub5 y hy)
      have hG5 : GlobalStateInv w s5 :=
        globalStateInv_of_fr_wl hGProl hSub5WL hFr5
          (fun a => by
            rw [hmem5]; unfold zeroMemRange; split_ifs
            · exact Nat.two_pow_pos w
            · rw [hmem4]; unfold copyWordsMem; split_ifs <;> exact hGProl.hMemFits _)
          (fun a ha => by
            rw [htc5] at ha; rcases Finset.mem_union.1 ha with ha4 | haZ
            · rcases Finset.mem_union.1 (htc4 ha4) with ha0S | haD
              · rcases Finset.mem_union.1 ha0S with ha0 | haS
                · exact hGProl.hTouched a ha0
                · simp only [Finset.mem_Ico] at haS; rw [hNwEq] at haS; clear * - haS hInBank0 hPow hPosB; omega
              · simp only [Finset.mem_Ico] at haD; clear * - haD hT28End hPow hPosB; omega
            · simp only [Finset.mem_Ico] at haZ; rw [hNwEq] at haZ; clear * - haZ hInBank0 hPow hPosB; omega)
      have hUnpT28 : unpackWords w s5.data.mem t28 inBitLen = BitCodec.encode x := by
        have hEqWW : unpackWords w s5.data.mem t28 (BitCodec.encode x).length =
            unpackWords w (writeWords c_prol.data.mem t28 (packBits w (BitCodec.encode x))) t28 (BitCodec.encode x).length := by
          refine unpackWords_congr w t28 _ fun j hj => ?_
          rw [hInEq] at hj; have hjP : j < (packBits w (BitCodec.encode x)).length := by rw [packBits_length hw0, hInEq]; exact hj
          rw [hmem5]; unfold zeroMemRange; simp only [show ¬ (0 ≤ t28 + j ∧ t28 + j < 0 + (1 + nw)) by omega, ↓reduceIte]
          rw [hmem4]; unfold copyWordsMem; simp only [show t28 ≤ t28 + j ∧ t28 + j < t28 + nw by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [hMIn j hjP, writeWords_in _ _ _ j hjP]
        rw [← hInEq, hEqWW]; exact unpackWords_writeWords_packBits hw0 _ _ _
      refine ⟨s5, e02.trans (e3.trans e4), hG5, by simp only [↓reduceIte]; clear * - hpc5; omega,
        (hFr5 (capReg 0) (link_not_mem_of_wl hSub5WL (fun _ => link_capReg_ne_wl 0))).trans hCap0Prol,
        (hFr5 (capReg 1) (link_not_mem_of_wl hSub5WL (fun _ => link_capReg_ne_wl 1))).trans hCap1Prol,
        fun i => (hFr5 (fR i) (link_not_mem_of_work hSub5 (fun _ => link_fR_ne_work i))).trans (hFR0 i),
        fun k => (hFr5 (fA k) (link_not_mem_of_wl hSub5WL (fun _ => link_fA_ne_wl k))).trans (hFA0 k),
        fun a ha12 => by
          rw [hmem5]; unfold zeroMemRange; split_ifs
          · rfl
          · rw [hmem4]; unfold copyWordsMem; simp only [show ¬ (t28 ≤ a ∧ a < t28 + nw) by omega, ↓reduceIte]; exact hMZero a (by omega),
        fun _ => hUnpT28, by rw [hq5, hq4, hq3],
        by rw [hNwEq] at ht5 ht4; simp only [↓reduceIte]; clear * - ht5 ht4; omega⟩

private theorem l3PrologueHalt_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime p1HaltPC nextPC : ℕ}
    {ptr len : Fin r_A}
    {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hProgHPre : ProgAt p p1HaltPC
      [ .const regALen 768,
        .const regOutPtr (ctxSlotAddr w slotWords),
        .const regSrcB 0 ])
    (hProgApp : ProgAt p (p1HaltPC + 3)
      (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)))
    (hProgEnd : ProgAt p (p1HaltPC + 25) [ .jump nextPC ])
    (c_A : RAMCfg r_A) (c_L c_h0 : RAMCfg (linkRegs rChain r_A))
    (outBits : List Bool) (ctx : PrefixCtx)
    (hGL : GlobalStateInv w c_L)
    (hpcH0 : c_h0.pc = p1HaltPC)
    (hmemH0 : c_h0.data.mem = c_L.data.mem)
    (hqH0 : c_h0.queries = c_L.queries)
    (htcH0 : c_h0.touched = c_L.touched)
    (hAPH0 : c_h0.data.regs regAPtr = c_A.data.regs ptr)
    (hFrH0 : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regAPtr, regALen] : List _) → c_h0.data.regs rg = c_L.data.regs rg)
    (hUnpH : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = outBits)
    (hTake768 : outBits.take 768 = BitCodec.encode ctx)
    (h768LeReg : 768 ≤ c_A.data.regs len)
    (hFitH : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hIcoH : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
      (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < 4 * bankSz w)
    (hTimeH0 : c_h0.time + (21 * 768 + 6) ≤ maxTime) :
    ∃ c_next : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_h0 =
        ramExec (spec := spec_out) w p maxTime c_next ∧
      GlobalStateInv w c_next ∧
      c_next.pc = nextPC ∧
      c_next.data.mem =
        writeWords c_L.data.mem (ctxSlotAddr w slotWords) (packBits w (BitCodec.encode ctx)) ∧
      c_next.queries = c_L.queries ∧
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] :
          List _) →
        c_next.data.regs rg = c_L.data.regs rg) ∧
      (14 * bankSz w + slotWords ≤ ctxSlotAddr w slotWords ∧
        ctxSlotAddr w slotWords + (packBits w (BitCodec.encode ctx)).length ≤
          slotBase w slotWords 28) ∧
      c_next.time ≤ c_h0.time + (21 * 768 + 6) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSLo := G_geom.hSlot_lo
  have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  let ctxSlot := ctxSlotAddr w slotWords
  have hCtxGe : 14 * bankSz w + slotWords ≤ ctxSlot := by unfold ctxSlot ctxSlotAddr slotBase; clear * - hw0; omega
  have hCtxEnd : ctxSlot + wordsFor w 768 ≤ 14 * bankSz w + 5 * slotWords := by
    unfold ctxSlot ctxSlotAddr slotBase wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have h2 : (768 + w - 1) / w ≤ 16 := Nat.div_le_of_le_mul (by have := G_geom.hw_lo; clear * - this; omega)
    clear * - h2 hSLo; omega
  have h768Fits : Fits w 768 := by
    unfold Fits; have h1 : 768 < 2 ^ 64 := by decide
    have h2 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) G_geom.hw_lo; clear * - h1 h2; omega
  let segH : RAMProgram (linkRegs rChain r_A) := [.const regALen 768, .const regOutPtr ctxSlot, .const regSrcB 0]
  have hSafeH : StraightSafe w segH c_h0 :=
    ⟨h768Fits, by change Fits w ctxSlot; unfold Fits; clear * - hCtxEnd hSF hPow hPosB; omega, Nat.two_pow_pos w, trivial⟩
  let h3 := straightExec segH c_h0
  have eh02 : ramExec (spec := spec_out) w p maxTime c_h0 = ramExec (spec := spec_out) w p maxTime h3 :=
    ramExec_of_straightExec (hpcH0 ▸ hProgHPre) hSafeH (by simp [segH]; generalize (21 * 768 : ℕ) = kA at hTimeH0; clear * - hTimeH0; omega)
  have hpc3 : h3.pc = p1HaltPC + 3 := by rw [straightExec_pc hSafeH, hpcH0]; rfl
  have ht3 : h3.time = c_h0.time + 3 := straightExec_time hSafeH
  have hq3 : h3.queries = c_L.queries := (straightExec_queries hSafeH).trans hqH0
  have hmem3 : h3.data.mem = c_L.data.mem := (straightExec_mem_of_noStore hSafeH rfl).trans hmemH0
  have htc3 : h3.touched = c_L.touched := (straightExec_touched_of_noMem hSafeH rfl).trans htcH0
  have hFr3 : ∀ rg, rg ∉ ([regALen, regOutPtr, regSrcB] : List _) → h3.data.regs rg = c_h0.data.regs rg :=
    fun rg h => straightExec_reg_of_not_mem hSafeH h
  have hAP_h3 : h3.data.regs regAPtr = c_A.data.regs ptr := (hFr3 regAPtr (by simp [sysReg, Fin.ext_iff])).trans hAPH0
  have hAL_h3 : h3.data.regs regALen = 768 := by
    simp [h3, segH, straightExec, straightStep1, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regSrcB),
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr)]
  have hOP_h3 : h3.data.regs regOutPtr = ctxSlot := by
    simp [h3, segH, straightExec, straightStep1, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regSrcB)]
  have hSB_h3 : h3.data.regs regSrcB = 0 := by simp [h3, segH, straightExec, straightStep1, RAMData.set]
  have hW768Le : wordsFor w 768 ≤ wordsFor w (c_A.data.regs len) := wordsFor_mono w h768LeReg
  have hPosW768 : 0 < wordsFor w 768 := by unfold wordsFor; simp [show ¬ w = 0 by clear * - hw0; omega]; clear * - hw0; omega
  obtain ⟨h4, eh3, hpcH4, _, hmemH4, hqH4, htcH4, htH4, hfrH4⟩ :=
    streamAppendCode_exec (spec := spec_out) (maxTime := maxTime) hw0 bankLink_streamAppendRegs hProgApp
      c_L.data.mem [] h3 hpc3
      ((hFr3 regZero (by simp [sysReg, Fin.ext_iff])).trans ((hFrH0 regZero (by simp [sysReg, Fin.ext_iff])).trans hGL.hZero))
      ((hFr3 regOne  (by simp [sysReg, Fin.ext_iff])).trans ((hFrH0 regOne  (by simp [sysReg, Fin.ext_iff])).trans hGL.hOne))
      ((hFr3 regW    (by simp [sysReg, Fin.ext_iff])).trans ((hFrH0 regW    (by simp [sysReg, Fin.ext_iff])).trans hGL.hW))
      hSB_h3 (by rw [hmem3, packBits_nil, writeWords_nil])
      (by rw [hAP_h3, hAL_h3, hOP_h3]
          have hIn := hIcoH (c_A.data.regs ptr + wordsFor w 768 - 1)
            (Finset.mem_Ico.2 ⟨by clear * - hPosW768; omega, by clear * - hPosW768 hW768Le; omega⟩)
          clear * - hIn hPosW768 hCtxGe; exact Or.inl (by omega))
      (by rw [hAL_h3]; exact h768Fits)
      (by rw [hAP_h3, hAL_h3]; unfold Fits at hFitH ⊢; clear * - hW768Le hFitH; omega)
      (by rw [List.length_nil, Nat.zero_add, hAL_h3]; exact h768Fits)
      (by rw [hOP_h3, List.length_nil, Nat.zero_add, hAL_h3]; unfold Fits; clear * - hCtxEnd hSF hPow hPosB; omega)
      (by rw [hAL_h3, ht3]; generalize (21 * 768 : ℕ) = kA at hTimeH0 ⊢; clear * - hTimeH0; omega)
  rw [hOP_h3, hAP_h3, hAL_h3, List.nil_append, hmem3,
    unpackWords_eq_take_of_le w hw0 c_L.data.mem (c_A.data.regs ptr) 768 (c_A.data.regs len) h768LeReg,
    hUnpH, hTake768] at hmemH4
  let c_next := RAMCfg.mk nextPC h4.data (h4.time + 1) h4.queries h4.touched
  have eh4 : ramExec (spec := spec_out) w p maxTime h4 = ramExec (spec := spec_out) w p maxTime c_next := by
    have hpcH4' : h4.pc = p1HaltPC + 25 := by clear * - hpcH4; omega
    simpa [c_next, hpcH4'] using exec_jump (spec := spec_out) h4 (by rw [hpcH4']; exact hProgEnd 0 (by simp))
      (by rw [hAL_h3, ht3] at htH4; generalize (21 * 768 : ℕ) = kA at hTimeH0 htH4; clear * - htH4 hTimeH0; omega)
  have hFrNext : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regAPtr, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_next.data.regs rg = c_L.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nAP, nAL, nOP, nSB, nCu, nT1, nT2, nT3⟩
    rw [show c_next.data.regs rg = h4.data.regs rg from rfl, hfrH4 rg (by simp [nSB, nCu, nT1, nT2, nT3]),
      hFr3 rg (by simp [nAL, nOP, nSB]), hFrH0 rg (by simp [nAP, nAL])]
  have hSubNext : ∀ y ∈ ([regAPtr, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List (Fin (linkRegs rChain r_A))),
      IsLinkWorkOrLowFR y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by simp [IsLinkWorkSys])
  have hGL_next : GlobalStateInv w c_next :=
    globalStateInv_of_fr_wl hGL hSubNext hFrNext
      (fun a => by change h4.data.mem a < 2 ^ w; rw [hmemH4]; exact writeWords_packBits_lt hGL.hMemFits _ _ a)
      (fun a ha => by
        have ha4 := htcH4 ha; rw [hAP_h3, hAL_h3, hOP_h3, htc3] at ha4
        simp only [List.length_nil, Nat.zero_add, Finset.mem_union, Finset.mem_Ico] at ha4
        rcases ha4 with (ha0 | hI1) | hI2
        · exact hGL.hTouched a ha0
        · have hIn := hIcoH a (Finset.mem_Ico.2 ⟨hI1.1, lt_of_lt_of_le hI1.2 (by clear * - hW768Le; omega)⟩)
          clear * - hIn hPow hPosB; omega
        · clear * - hI2 hCtxEnd hSF hPow hPosB; omega)
  exact ⟨c_next, eh02.trans (eh3.trans eh4), hGL_next, rfl, hmemH4,
    by dsimp only [c_next]; rw [hqH4, hq3], hFrNext,
    ⟨hCtxGe, by rw [packBits_length hw0, encode_prefixCtx_length]; unfold slotBase; clear * - hCtxEnd; omega⟩,
    by rw [hAL_h3, ht3] at htH4; dsimp only [c_next] at htH4 ⊢; generalize (21 * 768 : ℕ) = kA at htH4 ⊢; clear * - htH4; omega⟩

/-- **Universal Stage-1 Prologue `CoupPureQB` Execution Engine (`l3Prologue_exec_coupQB`):**
executes optional `saveTopSlot28` (`inBitLen` bits → `slotBase w slotWords 28`, zeroing `0..nw`),
runs Stage-1 `p₁` in banks `0..3` dispatching `false :: _` (`MPrimGA`) queries via `HE.exec_mprim`,
and extracts the `768`-bit `PrefixCtx` prefix (`encode_prefixCtx_eq_take_768`) into
`ctxSlotAddr w slotWords` before jumping to `nextPC`! -/
theorem l3Prologue_exec_coupQB {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : MPrimHubEnv (Pt := Pt) ℓ spec_out ansOut mode clsP)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {In_top β : Type} [BitCodec In_top]
    {r_A w slotWords depth inBitLen callerBase T_exec c_exec W_mp Sp nAns : ℕ}
    {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hCallerSmall : callerBase ≤ 64)
    (p₁ : RAMProgram r_A)
    {post₁ : List Bool → RAMSnapshot r_A → ℕ → ℕ → ℕ → Prop}
    (hPostCtx : ∀ out snap₁ t₁ q₁ w₁, post₁ out snap₁ t₁ q₁ w₁ →
      ∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem))
    (hTExecLtBank : T_exec ≤ bankSz w)
    (hSitesLt : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁
      (RAMSnapshot.empty r_A) [])
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (RAMSnapshot.empty r_A) [])
    {maxTime abortPC dPC faultPC basePC nextPC : ℕ}
    {preRets postRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (preRets ++ [basePC + (if saveTopSlot28 then 17 else 0) +
        (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 2] ++ postRets)
      faultPC p)
    (hPreLen : preRets.length = callerBase)
    (hProg : ProgAt p basePC
      (l3PrologueCode w slotWords inBitLen callerBase HE.hubOff saveTopSlot28 p₁
        basePC nextPC (dPC + queryDispatchLen mode) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (postStart : ℕ)
    (K_halt : List Bool × RAMSnapshot r_A → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : In_top) (hInEq : (BitCodec.encode x).length = inBitLen)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (cap0 cap1 : ℕ) (c_prol : RAMCfg (linkRegs rChain r_A))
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
    (hTimeProl : c_prol.time + ((if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
      T_exec + c_exec * stage2PrimQueryGlue + 12 * W_mp + 16200) + postStart ≤ maxTime)
    (hCont : ∀ (out₁ : List Bool) (snap₁ : RAMSnapshot r_A)
        (ctx : PrefixCtx) (rem : List Bool) (t₁ q₁ w₁ : ℕ)
        (c_next : RAMCfg (linkRegs rChain r_A)),
      post₁ out₁ snap₁ t₁ q₁ w₁ →
      BitCodec.decode out₁ = some (ctx, rem) →
      RAMDataFits w snap₁.data →
      t₁ ≤ T_exec →
      q₁ ≤ c_exec →
      w₁ ≤ W_mp →
      GlobalStateInv w c_next →
      snapInitP0 w snap₁ c_next.data.mem (fun k => c_next.data.regs (fA k)) →
      unpackWords w c_next.data.mem (ctxSlotAddr w slotWords) 768 = BitCodec.encode ctx →
      (∀ a, 4 * bankSz w ≤ a → a < (4 + depth) * bankSz w → c_next.data.mem a = 0) →
      (∀ i : Fin rChain,
        ((16 ≤ i.val ∧ i.val < 16 + 12 * depth) ∨
         (128 ≤ i.val ∧ i.val < 128 + 256 * depth)) →
        c_next.data.regs (fR i) = 0) →
      c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0 - q₁ →
      c_next.data.regs (capReg 1) = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x) →
      c_next.time ≤ c_prol.time +
        (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
        t₁ + q₁ * stage2PrimQueryGlue + 12 * w₁ + 16200 →
      c_next.queries = q₁ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - q₁) cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_next))
        (K_halt (out₁, snap₁))) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_prol))
      (liftStage1AnsComp HE ([], RAMSnapshot.empty r_A)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
            (RAMSnapshot.empty r_A) [])) >>= K_halt) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hwHi : w ≤ 192 := G_geom.hw_hi; have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0; let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen; let p1HaltPC := p1QStubPC + 4; let dispPC := advDispBasePC p1BasePC p₁
  let afterDPC := dPC + queryDispatchLen mode
  let ansMPS := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hUL := compileAdvUnit_length_indep p₁ p1BasePC p1QStubPC p1HaltPC faultPC
  have hUL' : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      (basePC + if saveTopSlot28 = true then 17 else 0)
      (basePC + ((if saveTopSlot28 = true then 17 else 0) + unitLen))
      (basePC + ((if saveTopSlot28 = true then 17 else 0) + (unitLen + 4))) faultPC p₁).length = unitLen := by
    simpa [p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen, embA, Nat.add_assoc] using hUL
  dsimp only [l3PrologueCode] at hProg
  obtain ⟨hP01234, hProgEnd0⟩ := ProgAt.split_append hProg
  obtain ⟨hP0123, hProgApp0⟩ := ProgAt.split_append hP01234
  obtain ⟨hP012, hProgHPre0⟩ := ProgAt.split_append hP0123
  obtain ⟨hP01, hProgQS0⟩ := ProgAt.split_append hP012
  obtain ⟨hProgPre, hProgUnit0⟩ := ProgAt.split_append hP01
  have hProgUnit : ProgAt p p1BasePC (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB p1BasePC p1QStubPC p1HaltPC faultPC p₁) := by
    simpa [l3ProloguePreCode_length, p1BasePC, preLen] using hProgUnit0
  have hProgQS : ProgAt p p1QStubPC [.const (regHubCaller hrChain) callerBase, .jump (afterDPC + HE.hubOff), .copy regSrcB regOutLen, .jump dispPC] := by
    simpa [l3ProloguePreCode_length, hUL', p1BasePC, p1QStubPC, dispPC, afterDPC, preLen, unitLen, embA, Nat.add_assoc] using hProgQS0
  have hProgHPre : ProgAt p p1HaltPC [.const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0] := by
    simpa [l3ProloguePreCode_length, hUL', p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen, embA, Nat.add_assoc] using hProgHPre0
  have hProgApp : ProgAt p (p1HaltPC + 3) (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)) := by
    simpa [l3ProloguePreCode_length, hUL', p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen, embA, Nat.add_assoc] using hProgApp0
  have hProgEnd : ProgAt p (p1HaltPC + 25) [.jump nextPC] := by
    simpa [l3ProloguePreCode_length, hUL', streamAppendCode_length, p1BasePC, p1QStubPC, p1HaltPC, preLen, unitLen, embA, Nat.add_assoc] using hProgEnd0
  have hProgDisp := compileAdvUnit_progDisp hProgUnit
  clear hP01234 hProgEnd0 hP0123 hProgApp0 hP012 hProgHPre0 hP01 hProgQS0 hProgUnit0 hProg
  obtain ⟨c_p1, hExPre, hGP1, hpcP1, hCap0P1, hCap1P1, hFR_p1, hFA_p1, hMem12_p1, hUnpT28_p1, hQP1, htP1⟩ :=
    l3ProloguePre_exec (spec_out := spec_out) (maxTime := maxTime) G_geom hInSlot hInBank0 hProgPre x hInEq hInZeroFalse
      c_prol hGProl hpcProl hCap0Prol hCap1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0 (by omega)
  let c_A₀ : RAMCfg r_A := ⟨0, ⟨fun _ => 0, fun _ => 0⟩, 0, 0, Finset.range 1⟩
  have hLoad0 : ramLoad w (RAMSnapshot.empty r_A) ([] : List Bool) = some c_A₀ := by
    unfold ramLoad
    have hF0 : Fits w 0 := Nat.two_pow_pos w
    have hF1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
    have hWW : writeWords (fun _ => 0) 0 [0] = (fun _ => 0) := funext fun a => by
      by_cases ha : a = 0
      · subst ha; rfl
      · exact writeWords_out _ 0 [0] a (by simp; omega)
    simp [c_A₀, RAMSnapshot.empty, RAMData.zero, packBits_nil, hF0, hF1, hWW]
  obtain ⟨c_A₀_raw, hLoadRaw, hHT₀⟩ := hHalts₁
  obtain rfl : c_A₀_raw = c_A₀ := by rw [hLoad0] at hLoadRaw; exact (Option.some.inj hLoadRaw).symm
  have hPhaseEq : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r_A) []) =
    (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS) (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A₀) >>= fun res =>
      match res with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r_A)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad0, simulateQ_bind]
    exact bind_congr fun res => by cases res <;> simp
  rw [hExPre, hPhaseEq,
    liftStage1AnsComp_bind_of_noInr (nAns := nAns) HE (none : Option (List Bool × RAMCfg r_A))
      ([], RAMSnapshot.empty r_A) _ _ (zeroSmExec_stage1 p₁ T_exec c_A₀ 0 hHT₀ (hCanon₁ c_A₀ hLoad0)), bind_assoc]
  let preTime := c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0)
  suffices hLoop : ∀ (fuel : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs rChain r_A)) (wAcc wRem : ℕ),
      RAMDataFits w c_A.data →
      ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel wAcc c_A →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (fun _ bs => bs.head? = some false) p₁ T_exec ansMPS fuel c_A →
      ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec ansMPS fuel wRem c_A →
      wAcc + wRem ≤ W_mp → c_A.queries ≤ cap0 → GlobalStateInv w c_L → c_L.pc = p1BasePC + c_A.pc →
      c_L.data.regs (capReg 0) = cap0 - c_A.queries → c_L.data.regs (capReg 1) = cap1 →
      (∀ j : Fin r_A, c_L.data.regs (embA j) = c_A.data.regs j) →
      (∀ i : Fin rChain, 3 ≤ i.val → c_L.data.regs (fR i) = 0) →
      (∀ a < 4 * bankSz w, c_L.data.mem a = c_A.data.mem a) →
      (∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_L.data.mem a = 0) →
      (saveTopSlot28 = true → unpackWords w c_L.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x) →
      c_L.queries = c_A.queries →
      c_L.time ≤ preTime + c_A.time + c_A.queries * stage2PrimQueryGlue + 12 * wAcc →
      c_L.time + ((T_exec - c_A.time) + (c_exec - c_A.queries) * stage2PrimQueryGlue + 12 * wRem + 16200) + postStart ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - c_A.queries) cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
        (liftStage1AnsComp (nAns := nAns) HE (none : Option (List Bool × RAMCfg r_A))
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS) (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A)) >>=
          fun res => liftStage1AnsComp (nAns := nAns) HE ([], RAMSnapshot.empty r_A)
            (match res with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r_A)) >>= K_halt) by
    simpa [c_A₀] using hLoop T_exec c_A₀ c_p1 0 W_mp (ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoad0) hHT₀ (hCanon₁ c_A₀ hLoad0) (hWords₁ c_A₀ hLoad0)
      (Nat.zero_add W_mp).le (Nat.zero_le _) hGP1 (by simp [c_A₀, hpcP1, p1BasePC, preLen]) (by simp [c_A₀, hCap0P1]) hCap1P1
      (fun j => hFA_p1 j) (fun i _ => hFR_p1 i) (fun a ha => hMem12_p1 a (by omega)) (fun a _ ha12 => hMem12_p1 a ha12)
      hUnpT28_p1 hQP1 (by dsimp [preTime, c_A₀] at htP1 ⊢; omega) (by dsimp [c_A₀]; linarith)
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hHT; exact False.elim hHT
  | succ fuel ih =>
      intro c_A c_L wAcc wRem hFitsA hHT hC hW hWAccRem hQLeCap0 hGL hpcL hC0 hC1
        hRegs hFR3 hMem hMem4_12 hT28 hQL htL_acc hTime
      have hH := ramRunHaltsTimedWords_to_ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) hHT
      have hTime16200 : c_L.time + 16200 ≤ maxTime := by omega
      rcases adv_step_classify_at (MPrimGA ℓ Pt + SessGA ℓ) spec_out embA fA_injective
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (bankLink_nodup_q4 (r_A := r_A)) bankLink_fA_not_mem_q4
          (maxTime_L := maxTime) (faultPC := faultPC) hProgUnit hH hpcL hRegs hMem with
        ⟨c_A', hSW, hH', hts, hqs, hStepL⟩ |
        ⟨d, s, c_A_next, hpA, hPreT, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_sum, rem, hpA, ⟨hk, hSite⟩, hPreQ, hPreT, hFitInA,
          hIcoIn, hUnpL, hDec, hAnsA, hStubL⟩ |
        ⟨ptr, len, outBits, c_A', hpA, hSW, hts, hUnpH, hPreT, hFitH, hIcoH, _, hStubL⟩
      · -- `detStep`
        have hcAT_lt : c_A.time < T_exec := by cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; omega
        obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', hqL', hTcL'⟩ := hStepL (by omega)
        have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A =
            ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A' := by rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW, pure_bind]
        have hFitsA' : RAMDataFits w c_A'.data := ramDataFits_of_stepWithin_local hFitsA (by rw [hSW]; simp)
        have hHT' : ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS
            (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel wAcc c_A' := by
          have hStepT := hHT.2.2.2.2.2 (.next c_A') (by rw [hSW]; simp [supportAnsAt])
          dsimp only [ramRunHaltsTimedWords] at hStepT
          rcases hp : p₁[c_A.pc]? with _ | ins
          · simpa [hp] using hStepT
          · simp only [hp] at hStepT
            cases ins with
            | query _ _ _ _ => dsimp only at hStepT; split_ifs at hStepT <;> simpa [show c_A'.time - c_A.time - 1 = 0 by omega] using hStepT
            | _ => simpa only [Nat.add_zero] using hStepT
        rw [hExL, hExA, ← hqs]
        exact ih c_A' c_L' wAcc wRem hFitsA' hHT' (ramCanonQueriesBufAt_of_det hC hSW) (ramMPrimWordsAt_of_det_local hW hSW hts)
          hWAccRem (by rw [hqs]; exact hQLeCap0)
          (globalStateInv_of_fr_fA hGL hFrR
            (fun a => by by_cases ha : a < 4 * bankSz w; { rw [hMem' a ha]; exact hFitsA'.2 a }; { rw [hMemO a (by omega)]; exact hGL.hMemFits a })
            (fun a ha => by rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI; { exact hGL.hTouched a ha0 }; { rw [Finset.mem_Ico] at haI; omega }))
          hpcL' (by rw [hFrR (capReg 0) fun j => capReg_ne_fA 0 j, hC0, hqs]) ((hFrR (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
          hRegs' (fun i hi => (hFrR (fR i) fun j => fR_ne_fA i j).trans (hFR3 i hi)) hMem'
          (fun a ha4 ha12 => (hMemO a ha4).trans (hMem4_12 a ha4 ha12))
          (fun hSave => (unpackWords_congr w (slotBase w slotWords 28) inBitLen fun _ _ => hMemO _ (by unfold slotBase; omega)).trans (hT28 hSave))
          (by rw [hqL', hQL, hqs]) (by rw [htL', hts, hqs]; clear * - htL_acc; omega) (by rw [htL', hts, hqs]; have := (by clear * - hcAT_lt; omega : T_exec - (c_A.time + 1) + 1 = T_exec - c_A.time); linarith)
      · -- `randStep`
        have hcAT_lt : c_A.time < T_exec := by omega
        obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
        have hSimL := ramExec_rand_sim_local (ansB := ansOut) hExL
        have hSimR := ramExec_rand_sim_local (ansB := ansMPS) (by rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW, bind_assoc]; rfl)
        rw [hSimL, hSimR]
        change CoupPureQB _ _ _ (cap0 - c_A.queries) cap1 _
          (((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c_A.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (c_A.data.regs s + 1))) >>=
            fun v => liftStage1AnsComp (nAns := nAns) HE _ (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec (c_A_next v)))) >>= _)
        rw [bind_assoc]
        refine CoupPureQB.query_inl (P0 := liftPred (clsP 0)) (P1 := liftPred (clsP 1)) (c_A.data.regs s) rfl rfl _ _ fun v => ?_
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htv, hqv, hTcv⟩ := hBrL v
        have hInSuppV : RAMStep.next (c_A_next v) ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
            (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c_A) := by
          unfold supportAnsAt; rw [hSW, simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], by simp⟩
        have hQvEq := (hTQv v).2; rw [← hQvEq]
        exact ih (c_A_next v) (c_L_next v) wAcc wRem
          (ramDataFits_of_stepWithin_local hFitsA (by rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩))
          (by simpa [hpA] using hHT.2.2.2.2.2 (.next (c_A_next v)) hInSuppV)
          (ramCanonQueriesBufAt_of_rand hC hSW v) (by simpa [hpA] using hW (.next (c_A_next v)) hInSuppV)
          hWAccRem (by rw [hQvEq]; exact hQLeCap0)
          (globalStateInv_of_fr_fA hGL hFrv (fun a => by rw [hMemv]; exact hGL.hMemFits a) (fun a ha => by rw [hTcv] at ha; exact hGL.hTouched a ha))
          hpcLv (by rw [hFrv (capReg 0) fun j => capReg_ne_fA 0 j, hC0, hQvEq]) ((hFrv (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
          hRegsv (fun i hi => (hFrv (fR i) fun j => fR_ne_fA i j).trans (hFR3 i hi))
          (fun a ha => by rw [hMemv, ramStepWithin_rand_mem_eq_local hpA hPreT hSW v, hMem a ha])
          (fun a ha4 ha12 => by rw [hMemv]; exact hMem4_12 a ha4 ha12) (fun hSave => by rw [hMemv]; exact hT28 hSave)
          (by rw [hqv, hQL, hQvEq]) (by rw [htv, (hTQv v).1, hQvEq]; clear * - htL_acc; omega) (by rw [htv, (hTQv v).1, hQvEq]; have := (by clear * - hcAT_lt; omega : T_exec - (c_A.time + 1) + 1 = T_exec - c_A.time); linarith)
      · -- `querySite` (`p₁` only makes `.inl pq` `MPrimGA` queries by `hCanon₁`)
        have hcAT_lt : c_A.time < T_exec := by omega
        rcases q_sum with pq | sq
        swap
        · exfalso; obtain ⟨_, hBsTrue, _⟩ := tail_of_decode_inr hDec
          have hHd := hC.1; simp only [hpA] at hHd; have hF := hHd hPreT; rw [hBsTrue] at hF; simp at hF
        obtain ⟨tl, hBsFalse⟩ := head_false_of_decode_inl hDec
        have hTimeQ := hTime; rw [glue_step_split hPreQ] at hTimeQ; unfold stage2PrimQueryGlue at hTimeQ
        obtain ⟨c_q, hExStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRIQ, hFrQ⟩ := hStubL (lt_trans hk hSitesLt) (by omega)
        let c_qs1 := RAMCfg.mk (p1QStubPC + 1) (c_q.data.set (regHubCaller hrChain) callerBase) (c_q.time + 1) c_q.queries c_q.touched
        let c_hub := RAMCfg.mk (afterDPC + HE.hubOff) c_qs1.data (c_qs1.time + 1) c_qs1.queries c_qs1.touched
        have eQS0 : ramExec (spec := spec_out) w p maxTime c_q = ramExec (spec := spec_out) w p maxTime c_qs1 := by
          simpa [c_qs1, hpcQ] using exec_const (spec := spec_out) c_q (by rw [hpcQ]; exact hProgQS 0 (by simp))
            (by unfold Fits; have h64 : 64 < 2 ^ 64 := by decide
                have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) G_geom.hw_lo; omega) (by omega)
        have eQS1 : ramExec (spec := spec_out) w p maxTime c_qs1 = ramExec (spec := spec_out) w p maxTime c_hub :=
          exec_jump c_qs1 (hProgQS 1 (by simp)) (by dsimp [c_qs1]; omega)
        have hFrHub : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regHubCaller hrChain, regAPtr, regALen, regAOut, regRetIdx] : List _) →
            c_hub.data.regs rg = c_L.data.regs rg := fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          dsimp only [c_hub, c_qs1, RAMData.set]; rw [Function.update_of_ne hrg.1]; exact hFrQ rg (by simp [hrg.2])
        have hGL_hub : GlobalStateInv w c_hub :=
          globalStateInv_of_fr_wl hGL bankLink_sub_hub5 hFrHub
            (fun a => by dsimp [c_hub, c_qs1, RAMData.set]; rw [hmemQ]; exact hGL.hMemFits a)
            (fun a ha => by dsimp [c_hub, c_qs1] at ha; rw [htcQ] at ha; exact hGL.hTouched a ha)
        let nextA : (MPrimGA ℓ Pt + SessGA ℓ).Range (.inl pq) → RAMCfg r_A := fun a =>
          let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
          let ws := packBits w bits
          ⟨c_A.pc + 1, ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩,
            c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length, c_A.queries + 1,
            c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length)⟩
        have hSW_q := ramStepWithin_query_eq_local hpA hPreT hFitInA hDec
        have hSimQ := ramExec_query_sim_local (ansB := ansMPS) (nextA := nextA) hcAT_lt hSW_q
          (fun a ha => let ⟨h1, h2, h3, _, _⟩ := hAnsA a ha; ⟨h1, h2, h3⟩)
        have hW_pq : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
            let dw := wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length
            dw ≤ wRem ∧ ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec ansMPS fuel (wRem - dw) (nextA a) ∧
            ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel (wAcc + dw) (nextA a) := fun a ha => by
          have hS := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) pq a).2 ha
          obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA a hS
          have hInSupp := ramStepWithin_query_mem_supportAnsAt (nextA := nextA) hSW_q hS hFB hFO hTA
          have hWStep := hW (.next (nextA a)) hInSupp; have hHTStep := hHT.2.2.2.2.2 (.next (nextA a)) hInSupp
          simp only [hpA, hBsFalse, List.head?_cons, ↓reduceIte] at hWStep hHTStep
          have hDiff : (nextA a).time - c_A.time - 1 = wordsFor w (c_A.data.regs len) +
            (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length := by dsimp [nextA]; omega
          rw [hDiff] at hWStep hHTStep; exact ⟨hWStep.1, hWStep.2, hHTStep⟩
        rw [hExStub, eQS0, eQS1, hSimQ]
        change CoupPureQB _ _ _ (cap0 - c_A.queries) cap1 _
          ((HE.simMPrim pq >>= fun ans => liftStage1AnsComp (nAns := nAns) HE _
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS) (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec (nextA ans.1)))) >>= _)
        rw [bind_assoc]; intro hB0 hB1
        obtain ⟨hPos0, hNextQB⟩ := HE.hSimQB pq _ (cap0 - c_A.queries) cap1 hB0 hB1
        have hCallerLt : callerBase < (preRets ++ [p1QStubPC + 2] ++ postRets).length := by simp [hPreLen]
        have hRetTargetEq : (preRets ++ [p1QStubPC + 2] ++ postRets)[callerBase]'hCallerLt = p1QStubPC + 2 := by
          rw [List.getElem_append_left (by simp [hPreLen]), List.getElem_append_right (by omega)]; simp [hPreLen]
        have hProgPR_s1 : ProgAt p (p1QStubPC + 2) [.copy regSrcB regOutLen, .jump dispPC] := fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi1 | rfl
          · simp at hi1; subst hi1; simpa [Nat.add_zero] using hProgQS 2 (by simp)
          · simpa [Nat.add_assoc] using hProgQS 3 (by simp)
        obtain ⟨⟨a_ne, ha_ne⟩⟩ := hMpNE pq; have hDwLe_ne := (hW_pq a_ne ha_ne).1
        obtain ⟨nextH, hSimH, hPostH⟩ :=
          mprim_hub_and_disp_exec HE G_geom hMode hCallerLt hRetTargetEq H hTExecLtBank hSitesLt hk c_A hSite hProgPR_s1 hProgDisp
            pq rem c_L c_hub hFitsA (by omega) hIcoIn hUnpL hDec
            (fun a ha => let ⟨h1, h2, h3, h4, _⟩ := hAnsA a ha; ⟨h1, h2, h3, h4⟩) hMem hGL_hub rfl (by simp [c_hub, c_qs1, RAMData.set]) hPos0
            (by dsimp [c_hub, c_qs1, RAMData.set, regHubCaller]; rw [Function.update_of_ne (sysReg_ne_fR 10 (by decide) _)]; exact hAPQ)
            (by dsimp [c_hub, c_qs1, RAMData.set, regHubCaller]; rw [Function.update_of_ne (sysReg_ne_fR 11 (by decide) _)]; exact hALQ)
            (by dsimp [c_hub, c_qs1, RAMData.set, regHubCaller]; rw [Function.update_of_ne (sysReg_ne_fR 12 (by decide) _)]; exact hAOQ)
            (by dsimp [c_hub, c_qs1, RAMData.set, regHubCaller]; rw [Function.update_of_ne (sysReg_ne_fR 13 (by decide) _)]; exact hRIQ)
            ((hFrHub (capReg 0) (link_not_mem_of_wl bankLink_sub_hub5 (fun _ => link_capReg_ne_wl 0))).trans hC0)
            ((hFrHub (capReg 1) (link_not_mem_of_wl bankLink_sub_hub5 (fun _ => link_capReg_ne_wl 1))).trans hC1)
            (fun j => (hFrHub (embA j) (link_not_mem_of_wl bankLink_sub_hub5 (fun _ => link_fA_ne_wl j))).trans (hRegs j))
            hmemQ
            (fun a ha => by have := (hW_pq a ha).1; dsimp [c_hub, c_qs1]; omega) (by dsimp [c_hub, c_qs1]; omega)
            (fun a ha tNh htNh => by have := (hW_pq a ha).1; dsimp [c_hub, c_qs1] at htNh; omega)
        rw [hSimH]
        refine CoupPure.bind (CoupPure.refl (HE.simMPrim pq)) fun ans₁ ans₂ hAnsEq => ?_
        subst hAnsEq
        have hS := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) pq ans₁.1).2 ans₁.2
        obtain ⟨hFB, hFO, hTA, hIcoOut, _⟩ := hAnsA ans₁.1 hS
        obtain ⟨hDwLe, hWNext, hHTNext⟩ := hW_pq ans₁.1 ans₁.2
        obtain ⟨c_d, hExPost, hGL_d, hpcD, hC0D, hC1D, hRegsD, hMemD, hMemOutHub, hSavedD, hqD, htD⟩ := hPostH ans₁
        have hFuelLeW := advDispFuel_le_of_lt_pow hw1 hSitesLt
        rw [hExPost]
        have hStepIH := ih (nextA ans₁.1) c_d
          (wAcc + (wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length))
          (wRem - (wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length))
          (ramDataFits_queryNext_local hFitsA outLen outR _ hFB) hHTNext
          (hC.2 (.next (nextA ans₁.1)) (ramStepWithin_query_mem_supportAnsAt (nextA := nextA) hSW_q hS hFB hFO hTA))
          hWNext (by omega) (by dsimp [nextA]; omega) hGL_d hpcD (by dsimp [nextA]; rw [hC0D]; omega) hC1D hRegsD
          (fun i hi3 => (hSavedD (fR i) (isHubSavedReg_fR hrChain 0 i (by omega) (by omega))
            (sysReg_ne_fR 16 (by decide) i).symm (sysReg_ne_fR 20 (by decide) i).symm (fR_ne_fA i _)).trans
            ((hFrHub (fR i) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                                exact ⟨fR_ne_of_val (by dsimp [regHubCaller]; omega), (sysReg_ne_fR 10 (by decide) i).symm,
                                  (sysReg_ne_fR 11 (by decide) i).symm, (sysReg_ne_fR 12 (by decide) i).symm, (sysReg_ne_fR 13 (by decide) i).symm⟩)).trans (hFR3 i hi3)))
          hMemD
          (fun a ha4 ha12 => (hMemOutHub a (Or.inl ha12) (out_ico4B_of_ge_4B ha4 hIcoOut)).trans (hMem4_12 a ha4 ha12))
          (fun hSave => (unpackWords_congr w (slotBase w slotWords 28) inBitLen fun idx _ =>
            hMemOutHub _ (Or.inr (by unfold slotBase; omega)) (out_ico4B_of_ge_4B (by unfold slotBase; omega) hIcoOut)).trans (hT28 hSave))
          (by rw [hqD]; dsimp [c_hub, c_qs1, nextA]; rw [hqQ, hQL])
          (by dsimp [c_hub, c_qs1, nextA] at htD ⊢; rw [Nat.add_mul, Nat.one_mul]; unfold stage2PrimQueryGlue at htL_acc ⊢; clear * - htD htQ htL_acc hCallerSmall hFuelLeW hwHi; omega)
          (by dsimp [c_hub, c_qs1, nextA] at htD hTA ⊢; unfold stage2PrimQueryGlue
              have hS1 : T_exec - (c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) +
                (1 + wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) = T_exec - c_A.time := by clear * - hTA; omega
              have hS2 : wRem - (wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) +
                (wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) = wRem := by clear * - hDwLe; omega
              linarith)
        rw [show cap0 - (nextA ans₁.1).queries = cap0 - c_A.queries - 1 by dsimp [nextA]; omega] at hStepIH
        exact hStepIH (hNextQB ans₁).1 (hNextQB ans₁).2
      · -- `haltSite` (`p1HaltPC`: copy `768` bits of `outBits` into `ctxSlotAddr`, jump `nextPC`)
        have hcAT_lt : c_A.time < T_exec := by omega
        obtain ⟨c_h0, hExH, hpcH0, hmemH0, hqH0, htcH0, htH0, hAPH0, _, hFrH0⟩ := hStubL (by omega)
        have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A = pure (some (outBits, c_A')) := by
          rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW, pure_bind]
        obtain ⟨hCA_t, hCA_q, _, _, hPost₁⟩ := hHT.2.2.2.2.2 (.halt outBits c_A') (by unfold supportAnsAt; rw [hSW]; simp)
        obtain ⟨ctx, remCtx, hDecCtx⟩ := hPostCtx outBits ⟨c_A'.data, c_A'.touched⟩ c_A'.time c_A'.queries wAcc hPost₁
        obtain ⟨h768Le, hTake768⟩ := encode_prefixCtx_eq_take_768 hDecCtx
        have hOutLenEq : c_A.data.regs len = outBits.length := by
          have := unpackWords_length hw0 c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len); rw [hUnpH] at this; exact this.symm
        have hCA'_eq : c_A'.data = c_A.data ∧ c_A'.queries = c_A.queries ∧ c_A.time + 1 ≤ c_A'.time := by
          unfold ramStepWithin ramStep at hSW
          simp [hpA, ramInstrPreCost, show c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_exec by omega, hPreT, hFitH] at hSW
          rw [← hSW.2]; exact ⟨rfl, rfl, by dsimp; omega⟩
        obtain ⟨c_next, hExPostH, hGL_next, hpcNext, hmemNext, hqNext, hFrNext, ⟨hCtxGe, hCtxEnd28⟩, htNext⟩ :=
          l3PrologueHalt_exec (spec_out := spec_out) (maxTime := maxTime) G_geom hProgHPre hProgApp hProgEnd c_A c_L c_h0 outBits ctx
            hGL hpcH0 hmemH0 hqH0 htcH0 hAPH0 hFrH0 hUnpH hTake768.symm (by omega) hFitH hIcoH (by omega)
        rw [hExH, hExPostH, hExA]; simp only [simulateQ_pure, liftStage1AnsComp_pure, pure_bind]
        rw [hCA'_eq.2.1] at hCA_q
        exact hCont outBits ⟨c_A'.data, c_A'.touched⟩ ctx remCtx c_A'.time c_A.queries wAcc c_next
          (hCA'_eq.2.1 ▸ hPost₁) hDecCtx (ramDataFits_of_halt_stepWithin_local (out := outBits) hFitsA (by rw [hSW]; simp))
          hCA_t hCA_q (by omega) hGL_next
          ⟨fun a ha4 => by rw [hmemNext, writeWords_out _ _ _ a (by omega), hCA'_eq.1, hMem a ha4],
           fun j => by dsimp only; rw [hFrNext (fA j) (link_not_mem_of_work bankLink_sub_halt8 (fun _ h => link_fA_ne_wl j (Or.inl h))), hCA'_eq.1]; exact hRegs j⟩
          (by rw [hmemNext, ← encode_prefixCtx_length (ctx := ctx)]; exact unpackWords_writeWords_packBits hw0 _ _ _)
          (fun a ha4 ha4d => by
            have ha12 : a < 12 * bankSz w := lt_of_lt_of_le ha4d (Nat.mul_le_mul_right (bankSz w) (by omega))
            rw [hmemNext, writeWords_out _ _ _ a (by omega)]; exact hMem4_12 a ha4 ha12)
          (fun i hi => by rw [hFrNext (fR i) (link_not_mem_of_work bankLink_sub_halt8 (fun _ => link_fR_ne_work i))]; exact hFR3 i (by omega))
          hpcNext
          ((hFrNext (capReg 0) (link_not_mem_of_work bankLink_sub_halt8 (fun _ h => link_capReg_ne_wl 0 (Or.inl h)))).trans hC0)
          ((hFrNext (capReg 1) (link_not_mem_of_work bankLink_sub_halt8 (fun _ h => link_capReg_ne_wl 1 (Or.inl h)))).trans hC1)
          (fun hSave => (unpackWords_congr w (slotBase w slotWords 28) inBitLen fun _ _ =>
            by rw [hmemNext, writeWords_out _ _ _ _ (by omega)]).trans (hT28 hSave))
          (by dsimp [preTime] at htL_acc; have := hCA'_eq.2.2; omega) (hqNext.trans hQL)

end Stage1PrologueEngine

end Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
