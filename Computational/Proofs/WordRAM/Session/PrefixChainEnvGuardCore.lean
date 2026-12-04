/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink -- proof-setup: allow-public-import PrefixSessMPrimRAMWithinSlack, RAMPhaseHaltsTimedWords, and stage2SessExtraGlue appear in public core definitions and theorems
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub -- proof-setup: allow-public-import Stage1Ctx, l3AdvPrologue, l3CoinPrologue, prefixCtxInitP0, and stage2Comp appear in public core definitions and theorems
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, immCapC, rChain, regALen, regAOut, regAPtr, regRetIdx, regSrcB, and regTmp1 appear in public core definitions and theorems
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import AdvSub and AmbEnv appear in public core definitions and theorems
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, advSubToWhere appear in public core theorems
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import CoinTopEnv, SubMatchesSkel, SubSkel, and TopPrologue appear in public core definitions and theorems
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import CapMode, clsPredOne, and clsPredTwoSum appear in public core definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessChainGuardBridge -- proof-setup: allow-public-import usedRegList appears in public compressedRegs2
public import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch -- proof-setup: allow-public-import sessPrimAllCapBudget appears in public core definitions and theorems
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Hybrid Prefix/Chain Core (`PrefixChainEnvGuardCore`, `#67 COMP-SESS-1`)

**Not trusted.** Supporting core module for `PrefixChainEnvGuard`, containing:

1. **Joint Two-Stage Order-Preserving Register Compression (`§1`)**:
   * Jointly compresses `(p₁, p₂ : RAMProgram r)` and `encSt : St → RAMSnapshot r` onto the shared
     sorted active-register basis `usedRegList (p₁ ++ p₂)` (`compressedRegs2 p₁ p₂`), proving
     `compressedRegs2 p₁ p₂ + 4096 < immCapC` and preserving `PrefixSessMPrimRAMWithinSlack`
     (`prefixSessMPrimRAMWithinSlack_compress2`).
2. **Word-Aligned Hybrid Ambient Specs (`HybDom`, `HybBase`, `HybS0`, `§2A`)**:
   * `HybS0 w ℓ Pt := HybBase (w - 1) ℓ Pt + sessPrimSpec ℓ Pt`, tagging prefix `MPrimGA ℓ Pt`
     queries with a `1`-word all-zero header (`List.replicate w false`) while keeping chain
     `sessPrimSpec ℓ Pt` queries bit-for-bit identical to `MPrimGA ℓ Pt` (`head = true`).
3. **Hybrid `1`-Word Zero-Header Hub Call Shim (`hybCallCode`, `HybMPrimEnv`, `§2B.1`)**:
   * Zero-word prefixing/stripping hub shim (`hybPrimQueryGlue = 580`) with `0` extra query-length
     cap on Stage-1 / Stage-2 `MPrimGA` calls.
4. **Hybrid Stage-2 `SubSkel`/`AdvSub` & Dynamic Stage-1 `TopPrologue` (`§2B.2`)**:
   * `hybSkelOfStage2`, `hybAdvSubOfStage2_{adv,coin}`, `hybAdvPrologue`, `hybCoinPrologue`,
     syntactic `IsQueryBoundP` transfer, real-oracle equivalence to `HaltedPrefixPrologueSub`, and
     exact prefix-query-count bounds (`≤ c_exec + q_sm`) for `PrefixChainEnvGuard`'s `§2C`–`§4`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (SessAdv stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA mprimAnsBudget simMPrimAdv
  simMPrimCoin)
open CryptoVerification.E2E.RAM (PrefixCtx)
open MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData
  RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  ShortAnsAt ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt evalRAMPhase natFieldBits packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt specAnsAt supportAnsAt
  unpackWords wordsFor writeWords)
open SessionPrim (sessPrimSpec)
open SignalPqxdh (primImpl)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt
  ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (PrefixSessMPrimRAMWithinSlack
  RAMPhaseHaltsTimedWords allGameQueriesShortAt_evalPhase2 compileAdvUnit_length_indep
  encode_prefixCtx_eq_take_768 isQueryBoundP_of_ansAt l3ProloguePreCode l3ProloguePreCode_length
  ramRunHaltsTimedWords ramRunHaltsTimedWords_to_ramRunHaltsAt restrictAnsAt_ramExec_eq_of_halts_le
  sessQBridgeAndRetCode sessQBridgeAndRetCode_length sessQBridgeAndRetCode_progAllowed
  sessQBridgeAndRetCode_progSmallC sessQBridge_exec sessQRet_exec snapInitP0 snapInitP0_pres
  stage2SessExtraGlue witZeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (Stage1Ctx Stage2Ready
  l3AdvPrologue l3CoinPrologue liftMP_adv liftMP_coin liftStage1Pair liftStage1Pair_of_not_ready
  liftStage1Pair_of_ready liftStage1ToOut prefixCtxInitP0 ramPhaseHaltsTimedWords_with_ready
  simMPrimAdv_eq_simPrimAdv simMPrimCoin_eq_simPrimCoin stage2Comp stage2Comp_isQueryBoundP_sm)
open Computational.Proofs.WordRAM.Link.BankedChainExec (AllGameQueriesShortAt BankGeom
  GlobalStateInv InitBelow InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC advQSaveSlot bankSz
  copyWordsCode_progSmallC ctxSlotAddr foldSub hrChain hubBuf1Addr hubBuf2Addr immCapC
  isHubSavedReg_of_isSavedAbove isSavedAbove_ne_fA isSavedAbove_ne_low_fR
  isSavedAbove_ne_sys_work isSavedMemAbove_not_hub primEnv_l2Adv primEnv_l2Coin
  progSmallC_append qRouter2Code_progSmallC rChain ramInstrBits_sum_le_of_progSmallC regAdvSaveOut
  regAdvSaveQLen regAdvSaveRet regSmall_fR_chain slotBase streamAppendCode_progSmallC
  wordShiftRight1PackCode_progSmallC zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  hubExec_of_pre_post hubPostTargets isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap
  isHubSavedReg_regOne isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero
  regSmall_sys writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AdvSub AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow ambEnv_l3Adv ambEnv_l3Coin compileAdvUnit_instrSum_le_chain foldSub_bind
  foldSub_pure upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere advSubToWhere)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinTopEnv SubMatchesSkel SubSkel
  TopPrologue coinTopEnv_l3 evalRAMPhase_restrictAnsAt_eq_of_halts_le isQueryBoundP_mono_pred
  ramPhaseHaltsStepAt_mono restrictAnsAt_ramStepWithin_eq_of_halts_le shortAnsNonemptyAt_sum
  topSlot28)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CopyWordsRegs ModeSpec
  RAMDataFits ShortAnsNonemptyAt StreamAppendRegs capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys
  clsPredOne clsPredTwoSum copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem
  exec_bin exec_const exec_copy exec_jump exec_store fA fA_injective fR fR_injective fR_ne_fA
  isProtectedCapReg linkRegs modeNumClasses not_isProtectedCapReg_fA not_isProtectedCapReg_fR
  not_isProtectedCapReg_sys packBits_getElem packBits_length packBits_mem_lt packBits_nil
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep regALen regAOut
  regAPtr regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero streamAppendCode streamAppendCode_exec streamAppendCode_length
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr
  unpackWords_getElem unpackWords_length wordsFor_le_self wordsFor_mono wordsFor_zero
  writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  isQueryBoundP_mono_nat liftPred ramExec ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (hubFlipTagEntryPC hubLiftInr2EntryPC
  hubStripFalsePairCode qRouter2Code qRouter2Code_exec qRouter2Code_length qRouter2Code_progAllowed
  regHubCaller regHubWrap shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff simPrimAdv simPrimCoin
  wordShiftLeft1Code wordShiftLeft1Code_exec wordShiftLeft1Code_length
  wordShiftLeft1Code_progAllowed wordShiftRight1PackCode wordShiftRight1PackCode_exec
  wordShiftRight1PackCode_length wordShiftRight1PackCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispBasePC advDispFuel advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux
  advQuerySitesAux adv_step_classify_at compileAdvBodyAux compileAdvBodyAux_length compileAdvUnit
  compileAdvUnit_progAllowed compileHaltStubs compileHaltStubs_length compileQueryStubsAux
  compileQueryStubsAux_length le_two_pow_advDispFuel progAllowed_append progAllowed_cons
  progAllowed_nil ramCanonQueriesBufAt_of_det ramCanonQueriesBufAt_of_rand
  streamAppendCode_progAllowed unpackWords_writeWords_packBits zeroMemRange zeroWordsCode
  zeroWordsCode_exec zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (compressedRegs
  compressedRegs_le_four_mul compressedRegs_le_r compressedRegs_lt_immCapC instrRegs
  natFieldBits_mono usedRegList)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget_le_mprimAnsBudget
  sessPrimAllCapBudget shortAnsNonemptyAt_mprimAllCapBudget shortAnsNonemptyAt_sessPrimAllCapBudget)

namespace Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore

/-! ## §1. Joint Two-Stage Order-Preserving Register Compression (`compressRAMProgram2`) -/

section JointRegisterCompression

/-- Joint active-register count of a two-stage native program pair `(p₁, p₂ : RAMProgram r)`. -/
abbrev compressedRegs2 {r : ℕ} (p₁ p₂ : RAMProgram r) : ℕ :=
  (usedRegList (p₁ ++ p₂)).length

private theorem pairwise_lt_of_le_of_nodup2 {α : Type} [LinearOrder α] :
    ∀ {l : List α}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | hd :: tl, hle, hnd => by
      obtain ⟨hHdLe, hTlLe⟩ := List.pairwise_cons.1 hle
      obtain ⟨hNotMem, hTlNd⟩ := List.nodup_cons.1 hnd
      exact List.pairwise_cons.2
        ⟨fun x hx => lt_of_le_of_ne (hHdLe x hx) (fun heq => hNotMem (heq ▸ hx)),
         pairwise_lt_of_le_of_nodup2 hTlLe hTlNd⟩

private theorem usedRegList_nodup2 {r : ℕ} (p : RAMProgram r) : (usedRegList p).Nodup :=
  Finset.sort_nodup _ _

private theorem usedRegList_pairwise_lt2 {r : ℕ} (p : RAMProgram r) :
    (usedRegList p).Pairwise (· < ·) :=
  pairwise_lt_of_le_of_nodup2 (Finset.pairwise_sort _ _) (usedRegList_nodup2 p)

private theorem mem_usedRegList_left {r : ℕ} {p₁ p₂ : RAMProgram r} {instr : RAMInstr r}
    {rg : Fin r} (hi : instr ∈ p₁) (hrg : rg ∈ instrRegs instr) :
    rg ∈ usedRegList (p₁ ++ p₂) := by
  unfold usedRegList
  rw [Finset.mem_sort, List.mem_toFinset, List.mem_flatMap]
  exact ⟨instr, List.mem_append_left p₂ hi, hrg⟩

private theorem mem_usedRegList_right {r : ℕ} {p₁ p₂ : RAMProgram r} {instr : RAMInstr r}
    {rg : Fin r} (hi : instr ∈ p₂) (hrg : rg ∈ instrRegs instr) :
    rg ∈ usedRegList (p₁ ++ p₂) := by
  unfold usedRegList
  rw [Finset.mem_sort, List.mem_toFinset, List.mem_flatMap]
  exact ⟨instr, List.mem_append_right p₁ hi, hrg⟩

private theorem pairwise_lt_val_ge2 {r : ℕ} :
    ∀ {l : List (Fin r)} (lb : ℕ),
      (∀ x ∈ l, lb ≤ x.val) → l.Pairwise (· < ·) →
      ∀ (i : Fin l.length), lb + i.val ≤ (l[i.val]).val
  | [], _, _, _, i => Fin.elim0 i
  | hd :: tl, lb, hLb, hPw, ⟨0, _⟩ => by
      simpa using hLb hd List.mem_cons_self
  | hd :: tl, lb, hLb, hPw, ⟨j + 1, hj⟩ => by
      obtain ⟨hHdLt, hTlPw⟩ := List.pairwise_cons.1 hPw
      have hLb' : ∀ x ∈ tl, (lb + 1) ≤ x.val := fun x hx => by
        have h1 := hLb hd List.mem_cons_self
        have h2 : hd.val < x.val := hHdLt x hx
        omega
      have hRec := pairwise_lt_val_ge2 (lb + 1) hLb' hTlPw ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      dsimp only at hRec ⊢
      rw [List.getElem_cons_succ]
      omega

private def idxIn2 {r : ℕ} (us : List (Fin r)) (rg : Fin r) (h : rg ∈ us) : Fin us.length :=
  ⟨us.idxOf rg, List.idxOf_lt_length_of_mem h⟩

private theorem getElem_idxIn2 {r : ℕ} (us : List (Fin r)) (rg : Fin r) (h : rg ∈ us) :
    us[(idxIn2 us rg h).val] = rg :=
  List.getElem_idxOf (idxIn2 us rg h).isLt

private theorem idxIn2_val_le {r : ℕ} {us : List (Fin r)} (hpw : us.Pairwise (· < ·))
    (rg : Fin r) (h : rg ∈ us) : (idxIn2 us rg h).val ≤ rg.val := by
  have h0 := pairwise_lt_val_ge2 0 (fun _ _ => Nat.zero_le _) hpw (idxIn2 us rg h)
  rw [Nat.zero_add, getElem_idxIn2] at h0
  exact h0

private def compressInstr2 {r : ℕ} (us : List (Fin r)) (instr : RAMInstr r)
    (h : ∀ rg ∈ instrRegs instr, rg ∈ us) : RAMInstr us.length :=
  match instr with
  | .const d v => .const (idxIn2 us d (h d (by simp [instrRegs]))) v
  | .copy d s =>
      .copy (idxIn2 us d (h d (by simp [instrRegs])))
            (idxIn2 us s (h s (by simp [instrRegs])))
  | .bin f d i j =>
      .bin f (idxIn2 us d (h d (by simp [instrRegs])))
             (idxIn2 us i (h i (by simp [instrRegs])))
             (idxIn2 us j (h j (by simp [instrRegs])))
  | .load d a =>
      .load (idxIn2 us d (h d (by simp [instrRegs])))
            (idxIn2 us a (h a (by simp [instrRegs])))
  | .store a s =>
      .store (idxIn2 us a (h a (by simp [instrRegs])))
             (idxIn2 us s (h s (by simp [instrRegs])))
  | .jump t => .jump t
  | .branch (.eq i j) t =>
      .branch (.eq (idxIn2 us i (h i (by simp [instrRegs])))
                   (idxIn2 us j (h j (by simp [instrRegs])))) t
  | .branch (.lt i j) t =>
      .branch (.lt (idxIn2 us i (h i (by simp [instrRegs])))
                   (idxIn2 us j (h j (by simp [instrRegs])))) t
  | .rand d s =>
      .rand (idxIn2 us d (h d (by simp [instrRegs])))
            (idxIn2 us s (h s (by simp [instrRegs])))
  | .query p l o n =>
      .query (idxIn2 us p (h p (by simp [instrRegs])))
             (idxIn2 us l (h l (by simp [instrRegs])))
             (idxIn2 us o (h o (by simp [instrRegs])))
             (idxIn2 us n (h n (by simp [instrRegs])))
  | .macro id p l o n =>
      .macro id (idxIn2 us p (h p (by simp [instrRegs])))
                (idxIn2 us l (h l (by simp [instrRegs])))
                (idxIn2 us o (h o (by simp [instrRegs])))
                (idxIn2 us n (h n (by simp [instrRegs])))
  | .halt p l =>
      .halt (idxIn2 us p (h p (by simp [instrRegs])))
            (idxIn2 us l (h l (by simp [instrRegs])))

private theorem ramInstrBits_compressInstr2_le {r : ℕ} {us : List (Fin r)}
    (hpw : us.Pairwise (· < ·)) (instr : RAMInstr r)
    (h : ∀ rg ∈ instrRegs instr, rg ∈ us) :
    ramInstrBits (compressInstr2 us instr h) ≤ ramInstrBits instr := by
  have hb : ∀ (rg : Fin r) (hrg : rg ∈ us),
      natFieldBits (idxIn2 us rg hrg).val ≤ natFieldBits rg.val :=
    fun rg hrg => natFieldBits_mono (idxIn2_val_le hpw rg hrg)
  cases instr with
  | const d v =>
      dsimp only [compressInstr2, ramInstrBits]
      have := hb d (h d (by simp [instrRegs])); omega
  | copy d s =>
      dsimp only [compressInstr2, ramInstrBits]
      have := hb d (h d (by simp [instrRegs]))
      have := hb s (h s (by simp [instrRegs])); omega
  | bin f d i j =>
      dsimp only [compressInstr2, ramInstrBits]
      have := hb d (h d (by simp [instrRegs]))
      have := hb i (h i (by simp [instrRegs]))
      have := hb j (h j (by simp [instrRegs])); omega
  | load d a =>
      dsimp only [compressInstr2, ramInstrBits]
      have := hb d (h d (by simp [instrRegs]))
      have := hb a (h a (by simp [instrRegs])); omega
  | store a s =>
      dsimp only [compressInstr2, ramInstrBits]
      have := hb a (h a (by simp [instrRegs]))
      have := hb s (h s (by simp [instrRegs])); omega
  | jump t => exact le_rfl
  | branch c t =>
      cases c with
      | eq i j =>
          dsimp only [compressInstr2, ramInstrBits]
          have := hb i (h i (by simp [instrRegs]))
          have := hb j (h j (by simp [instrRegs])); omega
      | lt i j =>
          dsimp only [compressInstr2, ramInstrBits]
          have := hb i (h i (by simp [instrRegs]))
          have := hb j (h j (by simp [instrRegs])); omega
  | rand d s =>
      dsimp only [compressInstr2, ramInstrBits]
      have := hb d (h d (by simp [instrRegs]))
      have := hb s (h s (by simp [instrRegs])); omega
  | query p l o n =>
      dsimp only [compressInstr2, ramInstrBits]
      have := hb p (h p (by simp [instrRegs]))
      have := hb l (h l (by simp [instrRegs]))
      have := hb o (h o (by simp [instrRegs]))
      have := hb n (h n (by simp [instrRegs])); omega
  | «macro» id p l o n =>
      dsimp only [compressInstr2, ramInstrBits]
      have := hb p (h p (by simp [instrRegs]))
      have := hb l (h l (by simp [instrRegs]))
      have := hb o (h o (by simp [instrRegs]))
      have := hb n (h n (by simp [instrRegs])); omega
  | halt p l =>
      dsimp only [compressInstr2, ramInstrBits]
      have := hb p (h p (by simp [instrRegs]))
      have := hb l (h l (by simp [instrRegs])); omega

private def compressProgAux2 {r : ℕ} (us : List (Fin r)) :
    (q : RAMProgram r) → (∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) → RAMProgram us.length
  | [], _ => []
  | instr :: tl, h =>
      compressInstr2 us instr (h instr List.mem_cons_self) ::
        compressProgAux2 us tl (fun i hi => h i (List.mem_cons_of_mem _ hi))

private theorem compressProgAux2_length {r : ℕ} (us : List (Fin r)) :
    ∀ (q : RAMProgram r) (h : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us),
      (compressProgAux2 us q h).length = q.length
  | [], _ => rfl
  | _ :: tl, h =>
      congrArg Nat.succ (compressProgAux2_length us tl (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem compressProgAux2_bits_sum_le {r : ℕ} {us : List (Fin r)}
    (hpw : us.Pairwise (· < ·)) :
    ∀ (q : RAMProgram r) (h : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us),
      ((compressProgAux2 us q h).map ramInstrBits).sum ≤ (q.map ramInstrBits).sum
  | [], _ => le_rfl
  | instr :: tl, h =>
      Nat.add_le_add (ramInstrBits_compressInstr2_le hpw instr (h instr List.mem_cons_self))
        (compressProgAux2_bits_sum_le hpw tl (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem getElem?_compressProgAux2 {r : ℕ} (us : List (Fin r)) :
    ∀ (q : RAMProgram r) (h : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) (pc : ℕ),
      (pc ≥ q.length ∧ (compressProgAux2 us q h)[pc]? = none ∧ q[pc]? = none) ∨
      ∃ (instr : RAMInstr r) (hi : ∀ rg ∈ instrRegs instr, rg ∈ us),
        (compressProgAux2 us q h)[pc]? = some (compressInstr2 us instr hi) ∧
        q[pc]? = some instr
  | [], _, pc => Or.inl ⟨Nat.zero_le pc, rfl, rfl⟩
  | instr :: tl, h, 0 => Or.inr ⟨instr, h instr List.mem_cons_self, rfl, rfl⟩
  | _ :: tl, h, pc + 1 => by
      rcases getElem?_compressProgAux2 us tl (fun i hi => h i (List.mem_cons_of_mem _ hi)) pc with
        ⟨hge, hn1, hn2⟩ | ⟨i', hi', hs1, hs2⟩
      · exact Or.inl ⟨Nat.succ_le_succ hge, hn1, hn2⟩
      · exact Or.inr ⟨i', hi', hs1, hs2⟩

/-- Stage-1 compressed copy of `p₁` over the joint active-register basis `usedRegList (p₁ ++ p₂)`. -/
private def compressRAMProgram2_fst {r : ℕ} (p₁ p₂ : RAMProgram r) :
    RAMProgram (compressedRegs2 p₁ p₂) :=
  compressProgAux2 (usedRegList (p₁ ++ p₂)) p₁ (fun _ hi _ hrg => mem_usedRegList_left hi hrg)

/-- Stage-2 compressed copy of `p₂` over the joint active-register basis `usedRegList (p₁ ++ p₂)`. -/
private def compressRAMProgram2_snd {r : ℕ} (p₁ p₂ : RAMProgram r) :
    RAMProgram (compressedRegs2 p₁ p₂) :=
  compressProgAux2 (usedRegList (p₁ ++ p₂)) p₂ (fun _ hi _ hrg => mem_usedRegList_right hi hrg)

private theorem compressRAMProgram2_fst_length {r : ℕ} (p₁ p₂ : RAMProgram r) :
    (compressRAMProgram2_fst p₁ p₂).length = p₁.length :=
  compressProgAux2_length (usedRegList (p₁ ++ p₂)) p₁
    (fun _ hi _ hrg => mem_usedRegList_left hi hrg)

private theorem compressRAMProgram2_snd_length {r : ℕ} (p₁ p₂ : RAMProgram r) :
    (compressRAMProgram2_snd p₁ p₂).length = p₂.length :=
  compressProgAux2_length (usedRegList (p₁ ++ p₂)) p₂
    (fun _ hi _ hrg => mem_usedRegList_right hi hrg)

private theorem compressRAMProgram2_fst_bits_le {r : ℕ} (p₁ p₂ : RAMProgram r) :
    ramProgramBits (compressRAMProgram2_fst p₁ p₂) ≤ ramProgramBits p₁ := by
  unfold ramProgramBits
  rw [compressRAMProgram2_fst_length]
  have hr := natFieldBits_mono (compressedRegs_le_r (p₁ ++ p₂))
  unfold compressRAMProgram2_fst
  exact Nat.add_le_add (Nat.add_le_add_right hr _)
    (compressProgAux2_bits_sum_le (usedRegList_pairwise_lt2 (p₁ ++ p₂)) p₁
      (fun _ hi _ hrg => mem_usedRegList_left hi hrg))

private theorem compressRAMProgram2_snd_bits_le {r : ℕ} (p₁ p₂ : RAMProgram r) :
    ramProgramBits (compressRAMProgram2_snd p₁ p₂) ≤ ramProgramBits p₂ := by
  unfold ramProgramBits
  rw [compressRAMProgram2_snd_length]
  have hr := natFieldBits_mono (compressedRegs_le_r (p₁ ++ p₂))
  unfold compressRAMProgram2_snd
  exact Nat.add_le_add (Nat.add_le_add_right hr _)
    (compressProgAux2_bits_sum_le (usedRegList_pairwise_lt2 (p₁ ++ p₂)) p₂
      (fun _ hi _ hrg => mem_usedRegList_right hi hrg))

private theorem compressedRegs2_lt_immCapC {r D_B : ℕ} (p₁ p₂ : RAMProgram r)
    (hBits : ramProgramBits p₁ + ramProgramBits p₂ + 769 ≤ D_B) (hDB : D_B < 2 ^ 192) :
    compressedRegs2 p₁ p₂ + 4096 < immCapC := by
  refine compressedRegs_lt_immCapC (p₁ ++ p₂) ?_ hDB
  rw [List.map_append, List.sum_append]
  unfold ramProgramBits at hBits
  omega

/-- Project a register bank `Fin r → ℕ` onto `us : List (Fin r)`. -/
private def compressRegs2 {r : ℕ} (us : List (Fin r)) (regs : Fin r → ℕ) (i : Fin us.length) : ℕ :=
  regs us[i.val]

/-- Project a `RAMSnapshot r` onto the joint basis `usedRegList (p₁ ++ p₂)`. -/
private def compressSnap2 {r : ℕ} (p₁ p₂ : RAMProgram r) (s : RAMSnapshot r) :
    RAMSnapshot (compressedRegs2 p₁ p₂) :=
  ⟨⟨compressRegs2 (usedRegList (p₁ ++ p₂)) s.data.regs, s.data.mem⟩, s.touched⟩

private def compressCfg2 {r : ℕ} (us : List (Fin r)) (c : RAMCfg r) : RAMCfg us.length :=
  { pc := c.pc
    data := ⟨compressRegs2 us c.data.regs, c.data.mem⟩
    time := c.time
    queries := c.queries
    touched := c.touched }

private def compressStep2 {r : ℕ} (us : List (Fin r)) : RAMStep r → RAMStep us.length
  | .next c => .next (compressCfg2 us c)
  | .halt out c => .halt out (compressCfg2 us c)
  | .fault => .fault

private theorem compressRegs2_idxIn2 {r : ℕ} (us : List (Fin r)) (regs : Fin r → ℕ)
    (rg : Fin r) (h : rg ∈ us) :
    compressRegs2 us regs (idxIn2 us rg h) = regs rg := by
  unfold compressRegs2
  rw [getElem_idxIn2]

private theorem compressRegs2_update {r : ℕ} {us : List (Fin r)} (hnd : us.Nodup)
    (regs : Fin r → ℕ) (d : Fin r) (hd : d ∈ us) (v : ℕ) :
    Function.update (compressRegs2 us regs) (idxIn2 us d hd) v =
      compressRegs2 us (Function.update regs d v) := by
  funext i
  by_cases hEq : i = idxIn2 us d hd
  · subst hEq
    simp [compressRegs2, getElem_idxIn2]
  · rw [Function.update_of_ne hEq]
    have hNeElem : us[i.val] ≠ d := by
      intro hEl
      apply hEq
      apply Fin.ext
      have h1 := getElem_idxIn2 us d hd
      have hIdxEq := (List.Nodup.getElem_inj_iff hnd).1 (hEl.trans h1.symm)
      exact hIdxEq
    simp [compressRegs2, Function.update_of_ne hNeElem]

private theorem compressSnap2_empty {r : ℕ} (p₁ p₂ : RAMProgram r) :
    compressSnap2 p₁ p₂ (RAMSnapshot.empty r) = RAMSnapshot.empty (compressedRegs2 p₁ p₂) :=
  rfl

private theorem ramLoad_compressSnap2 {r : ℕ} (w : ℕ) (p₁ p₂ : RAMProgram r)
    (s : RAMSnapshot r) (bs : List Bool) :
    ramLoad w (compressSnap2 p₁ p₂ s) bs =
      Option.map (compressCfg2 (usedRegList (p₁ ++ p₂))) (ramLoad w s bs) := by
  unfold ramLoad compressSnap2 compressCfg2
  dsimp only
  split_ifs <;> rfl

private theorem ramStepWithin_compressProgAux2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {us : List (Fin r)} (hnd : us.Nodup)
    (w maxTime : ℕ) (q : RAMProgram r)
    (hq : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) (c : RAMCfg r) :
    ramStepWithin (spec := spec) w RAMMacros.none maxTime (compressProgAux2 us q hq)
        (compressCfg2 us c) =
      compressStep2 us <$> ramStepWithin (spec := spec) w RAMMacros.none maxTime q c := by
  unfold ramStepWithin
  have hpcEq : (compressCfg2 us c).pc = c.pc := rfl
  rw [hpcEq]
  rcases getElem?_compressProgAux2 us q hq c.pc with ⟨_, hn1, hn2⟩ | ⟨instr, hi, hs1, hs2⟩
  · rw [hn1, hn2]; simp [compressStep2]
  · rw [hs1, hs2]
    have hPreEq : ramInstrPreCost w RAMMacros.none (compressInstr2 us instr hi)
          (compressCfg2 us c).data.regs =
        ramInstrPreCost w RAMMacros.none instr c.data.regs := by
      cases instr with
      | query _ len _ _ =>
          simp only [compressInstr2, ramInstrPreCost, compressCfg2,
            compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs]))]
      | «macro» _ _ len _ _ =>
          simp only [compressInstr2, ramInstrPreCost, compressCfg2,
            compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs]))]
      | halt _ len =>
          simp only [compressInstr2, ramInstrPreCost, compressCfg2,
            compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs]))]
      | branch bc _ => cases bc <;> rfl
      | _ => rfl
    have hTimeEq : (compressCfg2 us c).time = c.time := rfl
    dsimp only
    rw [hTimeEq, hPreEq]
    by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime
    · simp only [hPre, ↓reduceIte]
      have hStep : ramStep (spec := spec) w RAMMacros.none (compressProgAux2 us q hq)
            (compressCfg2 us c) =
          compressStep2 us <$> ramStep (spec := spec) w RAMMacros.none q c := by
        unfold ramStep
        rw [hpcEq, hs1, hs2]
        cases instr with
        | const d v =>
            dsimp only [compressInstr2]
            by_cases hF : Fits w v
            · simp [hF, compressStep2, compressCfg2, RAMData.set,
                compressRegs2_update hnd c.data.regs d (hi d (by simp [instrRegs])) v]
            · simp [hF, compressStep2]
        | copy d s =>
            dsimp only [compressInstr2, compressCfg2]
            have hsR := compressRegs2_idxIn2 us c.data.regs s (hi s (by simp [instrRegs]))
            simp [compressStep2, compressCfg2, RAMData.set, hsR,
              compressRegs2_update hnd c.data.regs d (hi d (by simp [instrRegs]))]
        | bin f d i j =>
            dsimp only [compressInstr2, compressCfg2]
            let hi_m := hi i (by simp [instrRegs])
            let hj_m := hi j (by simp [instrRegs])
            have hiR := compressRegs2_idxIn2 us c.data.regs i hi_m
            have hjR := compressRegs2_idxIn2 us c.data.regs j hj_m
            rw [hiR, hjR]
            by_cases hF : Fits w (f.eval (c.data.regs i) (c.data.regs j))
            · simp [hF, compressStep2, compressCfg2, RAMData.set,
                compressRegs2_update hnd c.data.regs d (hi d (by simp [instrRegs]))]
            · simp [hF, compressStep2]
        | load d a =>
            dsimp only [compressInstr2, compressCfg2]
            have haR := compressRegs2_idxIn2 us c.data.regs a (hi a (by simp [instrRegs]))
            simp [compressStep2, compressCfg2, RAMData.set, haR,
              compressRegs2_update hnd c.data.regs d (hi d (by simp [instrRegs]))]
        | store a s =>
            dsimp only [compressInstr2, compressCfg2]
            have haR := compressRegs2_idxIn2 us c.data.regs a (hi a (by simp [instrRegs]))
            have hsR := compressRegs2_idxIn2 us c.data.regs s (hi s (by simp [instrRegs]))
            simp [compressStep2, compressCfg2, haR, hsR]
        | jump t =>
            simp [compressInstr2, compressStep2, compressCfg2]
        | branch bc t =>
            cases bc with
            | eq i j =>
                dsimp only [compressInstr2, compressCfg2]
                have hiR := compressRegs2_idxIn2 us c.data.regs i (hi i (by simp [instrRegs]))
                have hjR := compressRegs2_idxIn2 us c.data.regs j (hi j (by simp [instrRegs]))
                simp [compressStep2, compressCfg2, hiR, hjR]
            | lt i j =>
                dsimp only [compressInstr2, compressCfg2]
                have hiR := compressRegs2_idxIn2 us c.data.regs i (hi i (by simp [instrRegs]))
                have hjR := compressRegs2_idxIn2 us c.data.regs j (hi j (by simp [instrRegs]))
                simp [compressStep2, compressCfg2, hiR, hjR]
        | rand d s =>
            dsimp only [compressInstr2, compressCfg2]
            rw [compressRegs2_idxIn2 us c.data.regs s (hi s (by simp [instrRegs])), map_bind]
            refine bind_congr fun v => ?_
            by_cases hF : Fits w v.val
            · simp [hF, compressStep2, compressCfg2, RAMData.set,
                compressRegs2_update hnd c.data.regs d (hi d (by simp [instrRegs])) v.val]
            · simp [hF, compressStep2]
        | query ptr len out outLen =>
            dsimp only [compressInstr2, compressCfg2]
            rw [compressRegs2_idxIn2 us c.data.regs ptr (hi ptr (by simp [instrRegs])),
                compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs])),
                compressRegs2_idxIn2 us c.data.regs out (hi out (by simp [instrRegs]))]
            by_cases hFA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
            · simp only [hFA, ↓reduceIte]
              cases BitCodec.decode (α := spec.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | none => simp [compressStep2]
              | some qrem =>
                  rw [map_bind]
                  refine bind_congr fun ans => ?_
                  by_cases hFO : Fits w
                      (BitCodec.encode (⟨qrem.1, ans⟩ : Σ q', spec.Range q')).length ∧
                      Fits w (c.data.regs out +
                        (packBits w (BitCodec.encode (⟨qrem.1, ans⟩ : Σ q', spec.Range q'))).length)
                  · simp [hFO, compressStep2, compressCfg2,
                      compressRegs2_update hnd c.data.regs outLen
                        (hi outLen (by simp [instrRegs]))]
                  · simp [hFO, compressStep2]
            · simp [hFA, compressStep2]
        | «macro» id ptr len out outLen =>
            dsimp only [compressInstr2, compressCfg2, RAMMacros.none]
            rw [compressRegs2_idxIn2 us c.data.regs ptr (hi ptr (by simp [instrRegs])),
                compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs]))]
            by_cases hFA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
            · simp [hFA, compressStep2]
            · simp [hFA, compressStep2]
        | halt ptr len =>
            dsimp only [compressInstr2, compressCfg2]
            rw [compressRegs2_idxIn2 us c.data.regs ptr (hi ptr (by simp [instrRegs])),
                compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs]))]
            by_cases hFA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
            · simp [hFA, compressStep2, compressCfg2]
            · simp [hFA, compressStep2]
      rw [hStep, bind_map_left, map_bind]
      refine bind_congr fun st => ?_
      cases st with
      | next c' =>
          dsimp only [compressStep2]
          have ht : (compressCfg2 us c').time = c'.time := rfl
          rw [ht]
          split_ifs <;> simp [compressStep2]
      | halt out c' =>
          dsimp only [compressStep2]
          have ht : (compressCfg2 us c').time = c'.time := rfl
          rw [ht]
          split_ifs <;> simp [compressStep2]
      | fault => simp [compressStep2]
    · simp [hPre, compressStep2]

private theorem supportAnsAt_map2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansB : spec.Domain → ℕ) {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ansB (f <$> oa) = f '' supportAnsAt (spec := spec) ansB oa := by
  unfold supportAnsAt
  rw [simulateQ_map, support_map]

private theorem ramRunWithin_compressProgAux2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {us : List (Fin r)} (hnd : us.Nodup)
    (w maxTime : ℕ) (q : RAMProgram r)
    (hq : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunWithin (spec := spec) w RAMMacros.none (compressProgAux2 us q hq) maxTime fuel
          (compressCfg2 us c) =
        Option.map (Prod.map id (compressCfg2 us)) <$>
          ramRunWithin (spec := spec) w RAMMacros.none q maxTime fuel c
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c => by
      simp only [ramRunWithin]
      rw [ramStepWithin_compressProgAux2 hnd w maxTime q hq c, bind_map_left, map_bind]
      refine bind_congr fun st => ?_
      cases st with
      | next c' => exact ramRunWithin_compressProgAux2 hnd w maxTime q hq fuel c'
      | halt out c' => simp [compressStep2]
      | fault => simp [compressStep2]

private theorem evalRAMPhase_compressProgAux2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (p₁ p₂ : RAMProgram r)
    (w maxTime : ℕ) (q : RAMProgram r)
    (hq : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ usedRegList (p₁ ++ p₂))
    (s : RAMSnapshot r) (bs : List Bool) :
    evalRAMPhase (spec := spec) w RAMMacros.none
        (compressProgAux2 (usedRegList (p₁ ++ p₂)) q hq) maxTime (compressSnap2 p₁ p₂ s) bs =
      Prod.map id (compressSnap2 p₁ p₂) <$>
        evalRAMPhase (spec := spec) w RAMMacros.none q maxTime s bs := by
  let us := usedRegList (p₁ ++ p₂)
  have hnd : us.Nodup := usedRegList_nodup2 (p₁ ++ p₂)
  unfold evalRAMPhase ramRunPhase
  rw [ramLoad_compressSnap2 w p₁ p₂ s bs]
  cases ramLoad w s bs with
  | none => rfl
  | some c₀ =>
      dsimp only [Option.map]
      rw [ramRunWithin_compressProgAux2 hnd w maxTime q hq maxTime c₀,
        bind_map_left, map_bind]
      refine bind_congr fun res => ?_
      cases res with
      | none => rfl
      | some p => rfl

private theorem ramQueryPreOK_compressProgAux2 {r : ℕ} {us : List (Fin r)}
    (w Q S : ℕ) (memOK : Finset ℕ → Prop) (q : RAMProgram r)
    (hq : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) (c : RAMCfg r)
    (hPre : ramQueryPreOK w q Q S memOK c) :
    ramQueryPreOK w (compressProgAux2 us q hq) Q S memOK (compressCfg2 us c) := by
  unfold ramQueryPreOK at hPre ⊢
  have hpcEq : (compressCfg2 us c).pc = c.pc := rfl
  rw [hpcEq]
  rcases getElem?_compressProgAux2 us q hq c.pc with ⟨_, hn1, _⟩ | ⟨instr, hi, hs1, hs2⟩
  · rw [hn1]; trivial
  · rw [hs1]
    rw [hs2] at hPre
    cases instr with
    | query ptr len out outLen =>
        dsimp only [compressInstr2, compressCfg2]
        rwa [compressRegs2_idxIn2 us c.data.regs ptr (hi ptr (by simp [instrRegs])),
             compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs]))]
    | branch bc _ => cases bc <;> trivial
    | «macro» _ _ _ _ _ => trivial
    | _ => trivial

private theorem ramMPrimWordsAt_compressProgAux2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {us : List (Fin r)} (hnd : us.Nodup)
    (w maxTime : ℕ) (ansB : spec.Domain → ℕ) (q : RAMProgram r)
    (hq : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) :
    ∀ (fuel W_mp : ℕ) (c : RAMCfg r),
      ramMPrimWordsAt spec w q maxTime ansB fuel W_mp c →
      ramMPrimWordsAt spec w (compressProgAux2 us q hq) maxTime ansB fuel W_mp (compressCfg2 us c)
  | 0, _, _, _ => trivial
  | fuel + 1, W_mp, c, hW => fun st₁ hst₁ => by
      rw [ramStepWithin_compressProgAux2 hnd w maxTime q hq c, supportAnsAt_map2] at hst₁
      obtain ⟨st, hst, rfl⟩ := hst₁
      have hCont := hW st hst
      cases st with
      | fault => trivial
      | halt _ _ => trivial
      | next c' =>
          dsimp only [compressStep2, ramMPrimWordsAt] at hCont ⊢
          have hpcEq : (compressCfg2 us c).pc = c.pc := rfl
          rw [hpcEq]
          rcases getElem?_compressProgAux2 us q hq c.pc with ⟨_, hn1, hn2⟩ | ⟨instr, hi, hs1, hs2⟩
          · rw [hn1]; rw [hn2] at hCont
            exact ramMPrimWordsAt_compressProgAux2 hnd w maxTime ansB q hq fuel W_mp c' hCont
          · rw [hs1]; rw [hs2] at hCont
            cases instr with
            | query ptr len out outLen =>
                simp only [compressInstr2, compressCfg2,
                  compressRegs2_idxIn2 us c.data.regs ptr (hi ptr (by simp [instrRegs])),
                  compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs]))]
                by_cases hHd : (unpackWords w c.data.mem (c.data.regs ptr)
                    (c.data.regs len)).head? = some false
                · simp only [hHd, ↓reduceIte] at hCont ⊢
                  exact ⟨hCont.1,
                    ramMPrimWordsAt_compressProgAux2 hnd w maxTime ansB q hq fuel _ c' hCont.2⟩
                · simp only [hHd, ↓reduceIte] at hCont ⊢
                  exact ramMPrimWordsAt_compressProgAux2 hnd w maxTime ansB q hq fuel W_mp c' hCont
            | branch bc _ =>
                cases bc <;>
                  exact ramMPrimWordsAt_compressProgAux2 hnd w maxTime ansB q hq fuel W_mp c' hCont
            | «macro» _ _ _ _ _ =>
                exact ramMPrimWordsAt_compressProgAux2 hnd w maxTime ansB q hq fuel W_mp c' hCont
            | _ =>
                exact ramMPrimWordsAt_compressProgAux2 hnd w maxTime ansB q hq fuel W_mp c' hCont

private theorem ramRunHaltsAt_compressProgAux2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (p₁ p₂ : RAMProgram r)
    (w maxTime Q S : ℕ) (ansB : spec.Domain → ℕ) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot (compressedRegs2 p₁ p₂) → Prop)
    (q : RAMProgram r)
    (hq : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ usedRegList (p₁ ++ p₂)) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt spec w q maxTime Q S ansB memOK
        (fun out sn => post out (compressSnap2 p₁ p₂ sn)) fuel c →
      ramRunHaltsAt spec w (compressProgAux2 (usedRegList (p₁ ++ p₂)) q hq) maxTime Q S ansB memOK
        post fuel (compressCfg2 (usedRegList (p₁ ++ p₂)) c)
  | 0, _, h => h
  | fuel + 1, c, ⟨hT, hQ, hSp, hM, hPre, hStep⟩ => by
      let us := usedRegList (p₁ ++ p₂)
      have hnd : us.Nodup := usedRegList_nodup2 (p₁ ++ p₂)
      refine ⟨hT, hQ, hSp, hM, ramQueryPreOK_compressProgAux2 w Q S memOK q hq c hPre,
        fun st₁ hst₁ => ?_⟩
      rw [ramStepWithin_compressProgAux2 hnd w maxTime q hq c, supportAnsAt_map2] at hst₁
      obtain ⟨st, hst, rfl⟩ := hst₁
      have hCont := hStep st hst
      cases st with
      | fault => exact hCont
      | halt out c' => exact hCont
      | next c' =>
          exact ramRunHaltsAt_compressProgAux2 p₁ p₂ w maxTime Q S ansB memOK post q hq fuel c'
            hCont

private theorem ramRunHaltsTimedWords_compressProgAux2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (p₁ p₂ : RAMProgram r)
    (w maxTime Q S : ℕ) (ansB : spec.Domain → ℕ) (memOK : Finset ℕ → Prop)
    (post : List Bool → RAMSnapshot (compressedRegs2 p₁ p₂) → ℕ → ℕ → ℕ → Prop)
    (q : RAMProgram r)
    (hq : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ usedRegList (p₁ ++ p₂)) :
    ∀ (fuel wAcc : ℕ) (c : RAMCfg r),
      ramRunHaltsTimedWords spec w q maxTime Q S ansB memOK
        (fun out sn t₁ q₁ w₁ => post out (compressSnap2 p₁ p₂ sn) t₁ q₁ w₁) fuel wAcc c →
      ramRunHaltsTimedWords spec w (compressProgAux2 (usedRegList (p₁ ++ p₂)) q hq)
        maxTime Q S ansB memOK post fuel wAcc (compressCfg2 (usedRegList (p₁ ++ p₂)) c)
  | 0, _, _, h => h
  | fuel + 1, wAcc, c, ⟨hT, hQ, hSp, hM, hPre, hStep⟩ => by
      let us := usedRegList (p₁ ++ p₂)
      have hnd : us.Nodup := usedRegList_nodup2 (p₁ ++ p₂)
      refine ⟨hT, hQ, hSp, hM, ramQueryPreOK_compressProgAux2 w Q S memOK q hq c hPre,
        fun st₁ hst₁ => ?_⟩
      rw [ramStepWithin_compressProgAux2 hnd w maxTime q hq c, supportAnsAt_map2] at hst₁
      obtain ⟨st, hst, rfl⟩ := hst₁
      have hCont := hStep st hst
      cases st with
      | fault => exact hCont
      | halt out c' => exact hCont
      | next c' =>
          dsimp only [compressStep2]
          dsimp only at hCont
          have hpcEq : (compressCfg2 us c).pc = c.pc := rfl
          rcases getElem?_compressProgAux2 us q hq c.pc with ⟨_, hn1, hn2⟩ | ⟨instr, hi, hs1, hs2⟩
          · rw [hn2] at hCont
            have hRec := ramRunHaltsTimedWords_compressProgAux2 p₁ p₂ w maxTime Q S ansB memOK post
              q hq fuel (wAcc + 0) c' hCont
            dsimp only [us] at hn1 hpcEq ⊢
            rw [hpcEq, hn1]
            exact hRec
          · rw [hs2] at hCont
            cases instr with
            | query ptr len o ol =>
                have hUnpEq :
                    unpackWords w (compressCfg2 us c).data.mem
                      ((compressCfg2 us c).data.regs
                        (idxIn2 us ptr (hi ptr (by simp [instrRegs]))))
                      ((compressCfg2 us c).data.regs
                        (idxIn2 us len (hi len (by simp [instrRegs])))) =
                    unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len) := by
                  dsimp only [compressCfg2]
                  rw [compressRegs2_idxIn2 us c.data.regs ptr (hi ptr (by simp [instrRegs])),
                    compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs]))]
                dsimp only at hCont
                have hRec := ramRunHaltsTimedWords_compressProgAux2 p₁ p₂ w maxTime Q S ansB memOK
                  post q hq fuel _ c' hCont
                dsimp only [compressInstr2] at hs1
                dsimp only [us] at hs1 hpcEq hUnpEq ⊢
                rw [hpcEq, hs1]
                dsimp only
                rw [hUnpEq]
                exact hRec
            | branch bc tgt =>
                dsimp only at hCont
                have hRec := ramRunHaltsTimedWords_compressProgAux2 p₁ p₂ w maxTime Q S ansB memOK
                  post q hq fuel (wAcc + 0) c' hCont
                dsimp only [us] at hs1 hpcEq ⊢
                rw [hpcEq, hs1]
                cases bc <;> exact hRec
            | _ =>
                dsimp only at hCont
                have hRec := ramRunHaltsTimedWords_compressProgAux2 p₁ p₂ w maxTime Q S ansB memOK
                  post q hq fuel (wAcc + 0) c' hCont
                dsimp only [us] at hs1 hpcEq ⊢
                rw [hpcEq, hs1]
                exact hRec

private theorem ramCanonQueriesWhere_compressProgAux2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {us : List (Fin r)} (hnd : us.Nodup)
    (w maxTime : ℕ) (qBufOK : ℕ → List Bool → Prop) (ansB : spec.Domain → ℕ)
    (q : RAMProgram r) (hq : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w qBufOK q maxTime ansB fuel c →
      ramCanonQueriesWhere spec w qBufOK (compressProgAux2 us q hq) maxTime ansB fuel
        (compressCfg2 us c)
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hCur, hStep⟩ => by
      refine ⟨?_, fun st₁ hst₁ => ?_⟩
      · have hpcEq : (compressCfg2 us c).pc = c.pc := rfl
        rw [hpcEq]
        rcases getElem?_compressProgAux2 us q hq c.pc with ⟨_, hn1, _⟩ | ⟨instr, hi, hs1, hs2⟩
        · rw [hn1]; trivial
        · rw [hs1]; rw [hs2] at hCur
          cases instr with
          | query ptr len out outLen =>
              dsimp only [compressInstr2, compressCfg2]
              rwa [compressRegs2_idxIn2 us c.data.regs ptr (hi ptr (by simp [instrRegs])),
                   compressRegs2_idxIn2 us c.data.regs len (hi len (by simp [instrRegs]))]
          | branch bc _ => cases bc <;> trivial
          | «macro» _ _ _ _ _ => trivial
          | _ => trivial
      · rw [ramStepWithin_compressProgAux2 hnd w maxTime q hq c, supportAnsAt_map2] at hst₁
        obtain ⟨st, hst, rfl⟩ := hst₁
        have hCont := hStep st hst
        cases st with
        | next c' =>
            exact ramCanonQueriesWhere_compressProgAux2 hnd w maxTime qBufOK ansB q hq fuel c' hCont
        | _ => trivial

/-- **Joint Two-Stage Register Compression (`prefixSessMPrimRAMWithinSlack_compress2`):**
extracts from any `PrefixSessMPrimRAMWithinSlack` witness `(r, p₁, p₂, encSt, …)` a compressed
witness `(r', p₁', p₂', encSt', …)` with **`r' + 4096 < immCapC`** (`r' = compressedRegs2 p₁ p₂`),
preserving `ramProgramBits p₁' + ramProgramBits p₂' + 769 ≤ D_B` and every execution, word-count,
query-bound, and `eqOnAnsAt` property of `PrefixSessMPrimRAMWithinSlack`. -/
theorem prefixSessMPrimRAMWithinSlack_compress2 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ w n_sess nAns T_ki D_B q_sm c_pref : ℕ}
    {MP : ModelPrimBundle ℓ Pt} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (hDB192 : D_B < 2 ^ 192)
    (h : PrefixSessMPrimRAMWithinSlack ℓ MP w n_sess nAns T_ki D_B q_sm c_pref oa_ram A_sm_ram) :
    (∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) q_sm) ∧
    (∀ o ∈ support oa_ram, AllGameQueriesFit n_sess (A_sm_ram o)) ∧
    ∃ (r' T_exec c_exec W_mp : ℕ) (p₁' p₂' : RAMProgram r') (encSt' : St → RAMSnapshot r')
      (Sp : ℕ),
      r' + 4096 < immCapC ∧
      ramProgramBits p₁' + ramProgramBits p₂' + 769 ≤ D_B ∧
      T_exec + 600 * c_exec + 12 * W_mp + 20000 ≤ T_ki ∧
      c_exec ≤ c_pref ∧
      RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁' T_exec W_mp
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r') [] ∧
      RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁' T_exec c_exec Sp
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
        (fun out snap₁ t₁ q₁ w₁ =>
          (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
          ∃ T₂ c₂ W₂ : ℕ,
            t₁ + T₂ ≤ T_exec ∧
            q₁ + c₂ ≤ c_exec ∧
            w₁ + W₂ ≤ W_mp ∧
            RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂' T₂ W₂
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
            RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂' T₂ (q_sm + c₂) Sp
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
              (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
              (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool),
                BitCodec.decode out₂ = some (bOut, rem))
              snap₁ [] ∧
            RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
              (fun rawLen bs =>
                match bs with
                | false :: _ => True
                | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
              p₂' T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
              snap₁ [])
        (RAMSnapshot.empty r') [] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (fun _ bs => bs.head? = some false)
        p₁' T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        (RAMSnapshot.empty r') [] ∧
      (∀ maxTime₁ maxTime₂ : ℕ,
        IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁' maxTime₁
          (RAMSnapshot.empty r') []) (fun q => q matches .inr (.inr _)) 0 ∧
        IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁' maxTime₁
          (RAMSnapshot.empty r') [] >>= fun res =>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂' maxTime₂ res.2 [])
          (fun q => q matches .inr (.inr _)) q_sm ∧
        IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁' maxTime₁
          (RAMSnapshot.empty r') [] >>= fun res =>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂' maxTime₂ res.2 [])
          (fun q => q matches .inr (.inl _)) c_pref) ∧
      (∃ (ctx₀ : PrefixCtx)
          (g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × St))
          (g₂ : PrefixCtx × St → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool),
        IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0 ∧
        (∀ o ∈ support g₁, IsQueryBoundP (g₂ o) (fun q => q matches .inr (.inr _)) q_sm) ∧
        IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inl _)) c_pref ∧
        eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          ((fun p : List Bool × RAMSnapshot r' => (decodeOrDefault ctx₀ p.1, p.2)) <$>
            evalRAMPhase w RAMMacros.none p₁' T_exec (RAMSnapshot.empty r') [])
          (Prod.map id encSt' <$> g₁) ∧
        stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁) =ᵈ oa_ram ∧
        (∀ o ∈ support g₁,
          eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            (Prod.fst <$> evalRAMPhase w RAMMacros.none p₂' T_exec (encSt' o.2) [] >>=
              fun out => pure (decodeOrDefault false out))
            (g₂ o)) ∧
        (∀ o ∈ support oa_ram,
          eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns)
            (A_sm_ram o) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o)))) := by
  obtain ⟨hMQ, hFit, r, T_exec, c_exec, W_mp, p₁, p₂, encSt, Sp,
    hBits, hSlack, hcLe, hW₁, ⟨c₀, hLoad₀, hRun₁⟩, hC₁, hQBs,
    ctx₀, g₁, g₂, hg1_0, hg2_q, hg12_c, hg1_eq, hg1_deq, hg2_eq, hAsm_eq⟩ := h
  let r' := compressedRegs2 p₁ p₂
  let us := usedRegList (p₁ ++ p₂)
  have hnd : us.Nodup := usedRegList_nodup2 (p₁ ++ p₂)
  let hq₁ : ∀ instr ∈ p₁, ∀ rg ∈ instrRegs instr, rg ∈ us :=
    fun _ hi _ hrg => mem_usedRegList_left hi hrg
  let hq₂ : ∀ instr ∈ p₂, ∀ rg ∈ instrRegs instr, rg ∈ us :=
    fun _ hi _ hrg => mem_usedRegList_right hi hrg
  let p₁' : RAMProgram r' := compressRAMProgram2_fst p₁ p₂
  let p₂' : RAMProgram r' := compressRAMProgram2_snd p₁ p₂
  let encSt' : St → RAMSnapshot r' := fun st => compressSnap2 p₁ p₂ (encSt st)
  have hrLt : r' + 4096 < immCapC := compressedRegs2_lt_immCapC p₁ p₂ hBits hDB192
  have hBits' : ramProgramBits p₁' + ramProgramBits p₂' + 769 ≤ D_B :=
    le_trans (Nat.add_le_add_right
      (Nat.add_le_add (compressRAMProgram2_fst_bits_le p₁ p₂)
        (compressRAMProgram2_snd_bits_le p₁ p₂)) 769) hBits
  have hEval₁ : ∀ maxT,
      evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁' maxT
          (RAMSnapshot.empty r') [] =
        Prod.map id (compressSnap2 p₁ p₂) <$>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxT
            (RAMSnapshot.empty r) [] := fun maxT => by
    rw [← compressSnap2_empty p₁ p₂]
    exact evalRAMPhase_compressProgAux2 (spec := MPrimGA ℓ Pt + SessGA ℓ) p₁ p₂ w maxT p₁ hq₁
      (RAMSnapshot.empty r) []
  have hEval₂ : ∀ maxT (sn : RAMSnapshot r),
      evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂' maxT
          (compressSnap2 p₁ p₂ sn) [] =
        Prod.map id (compressSnap2 p₁ p₂) <$>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxT sn [] :=
    fun maxT sn =>
      evalRAMPhase_compressProgAux2 (spec := MPrimGA ℓ Pt + SessGA ℓ) p₁ p₂ w maxT p₂ hq₂ sn []
  have hLoad₀' : ramLoad w (RAMSnapshot.empty r') ([] : List Bool) = some (compressCfg2 us c₀) := by
    rw [← compressSnap2_empty p₁ p₂, ramLoad_compressSnap2 w p₁ p₂ (RAMSnapshot.empty r) [],
      hLoad₀]
    rfl
  have hW₁' : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁' T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r') [] := by
    intro c₁ hL₁
    rw [hLoad₀', Option.some.injEq] at hL₁
    subst hL₁
    exact ramMPrimWordsAt_compressProgAux2 hnd w T_exec _ p₁ hq₁ T_exec W_mp c₀ (hW₁ c₀ hLoad₀)
  have hC₁' : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁' T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r') [] := by
    intro c₁ hL₁
    rw [hLoad₀', Option.some.injEq] at hL₁
    subst hL₁
    exact ramCanonQueriesWhere_compressProgAux2 hnd w T_exec _ _ p₁ hq₁ T_exec c₀ (hC₁ c₀ hLoad₀)
  have hRun₁' : ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁' T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ,
          t₁ + T₂ ≤ T_exec ∧
          q₁ + c₂ ≤ c_exec ∧
          w₁ + W₂ ≤ W_mp ∧
          RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂' T₂ W₂
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂' T₂ (q_sm + c₂) Sp
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool),
              BitCodec.decode out₂ = some (bOut, rem))
            snap₁ [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
            p₂' T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
            snap₁ [])
      T_exec 0 (compressCfg2 us c₀) := by
    refine ramRunHaltsTimedWords_compressProgAux2 p₁ p₂ w T_exec c_exec Sp _ _ _ p₁ hq₁
      T_exec 0 c₀ ?_
    have hMono : ∀ {fuel wAcc : ℕ} {c : RAMCfg r} {postA postB : _},
        (∀ o sn t qv wv, postA o sn t qv wv → postB o sn t qv wv) →
        ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4)) postA fuel wAcc c →
        ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
          (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4)) postB fuel wAcc c := by
      intro fuel
      induction fuel with
      | zero => intro _ _ _ _ _ hf; exact False.elim hf
      | succ f ih =>
          intro wAcc c postA postB hImp ⟨ht, hq, htc, hm, hpre, hst⟩
          refine ⟨ht, hq, htc, hm, hpre, fun st hmem => ?_⟩
          have hs := hst st hmem
          cases st with
          | fault => exact hs
          | next c' => exact ih hImp hs
          | halt out c' => exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hImp _ _ _ _ _ hs.2.2.2.2⟩
    refine hMono (fun out sn t₁ q₁ w₁ ⟨hDec, T₂, c₂, W₂, ht, hq, hw, hW₂, ⟨c₂₀, hL₂, hH₂⟩, hC₂⟩ => ?_)
      hRun₁
    have hL₂' : ramLoad w (compressSnap2 p₁ p₂ sn) ([] : List Bool) = some (compressCfg2 us c₂₀) := by
      rw [ramLoad_compressSnap2 w p₁ p₂ sn [], hL₂]; rfl
    refine ⟨hDec, T₂, c₂, W₂, ht, hq, hw, ?_, ⟨compressCfg2 us c₂₀, hL₂', ?_⟩, ?_⟩
    · intro c₁ hL₁
      rw [hL₂', Option.some.injEq] at hL₁; subst hL₁
      exact ramMPrimWordsAt_compressProgAux2 hnd w T₂ _ p₂ hq₂ T₂ W₂ c₂₀ (hW₂ c₂₀ hL₂)
    · exact ramRunHaltsAt_compressProgAux2 p₁ p₂ w T₂ (q_sm + c₂) Sp _ _
        (fun out₂ _ => ∃ bOut rem, BitCodec.decode out₂ = some (bOut, rem)) p₂ hq₂ T₂ c₂₀ hH₂
    · intro c₁ hL₁
      rw [hL₂', Option.some.injEq] at hL₁; subst hL₁
      exact ramCanonQueriesWhere_compressProgAux2 hnd w T₂ _ _ p₂ hq₂ T₂ c₂₀ (hC₂ c₂₀ hL₂)
  have hQBs' : ∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁' maxTime₁
        (RAMSnapshot.empty r') []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁' maxTime₁
        (RAMSnapshot.empty r') [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂' maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁' maxTime₁
        (RAMSnapshot.empty r') [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂' maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref := fun m₁ m₂ => by
    have hBindEq :
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁' m₁
          (RAMSnapshot.empty r') [] >>= fun res =>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂' m₂ res.2 []) =
        Prod.map id (compressSnap2 p₁ p₂) <$>
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ m₁
            (RAMSnapshot.empty r) [] >>= fun res =>
              evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ m₂ res.2 []) := by
      rw [hEval₁ m₁, bind_map_left, map_bind]
      exact bind_congr fun res => hEval₂ m₂ res.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hEval₁ m₁, Computational.Proofs.WordRAM.Link.BankedChainLinkers.isQueryBoundP_map_iff]; exact (hQBs m₁ m₂).1
    · rw [hBindEq, Computational.Proofs.WordRAM.Link.BankedChainLinkers.isQueryBoundP_map_iff]; exact (hQBs m₁ m₂).2.1
    · rw [hBindEq, Computational.Proofs.WordRAM.Link.BankedChainLinkers.isQueryBoundP_map_iff]; exact (hQBs m₁ m₂).2.2
  have hg1_eq' : eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      ((fun p : List Bool × RAMSnapshot r' => (decodeOrDefault ctx₀ p.1, p.2)) <$>
        evalRAMPhase w RAMMacros.none p₁' T_exec (RAMSnapshot.empty r') [])
      (Prod.map id encSt' <$> g₁) := by
    unfold eqOnAnsAt at hg1_eq ⊢
    have hL : ((fun p : List Bool × RAMSnapshot r' => (decodeOrDefault ctx₀ p.1, p.2)) <$>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁' T_exec
            (RAMSnapshot.empty r') []) =
        Prod.map id (compressSnap2 p₁ p₂) <$>
          ((fun p : List Bool × RAMSnapshot r => (decodeOrDefault ctx₀ p.1, p.2)) <$>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
              (RAMSnapshot.empty r) []) := by
      rw [hEval₁ T_exec, Functor.map_map, Functor.map_map]
      rfl
    have hR : Prod.map id encSt' <$> g₁ =
        Prod.map id (compressSnap2 p₁ p₂) <$> (Prod.map id encSt <$> g₁) := by
      rw [Functor.map_map]
      rfl
    simp only [hL, hR, simulateQ_map, hg1_eq]
  have hg2_eq' : ∀ o ∈ support g₁,
      eqOnAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        (Prod.fst <$> evalRAMPhase w RAMMacros.none p₂' T_exec (encSt' o.2) [] >>=
          fun out => pure (decodeOrDefault false out))
        (g₂ o) := fun o ho => by
    have hFst : Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          p₂' T_exec (encSt' o.2) [] =
        Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          p₂ T_exec (encSt o.2) [] := by
      dsimp only [encSt']
      rw [hEval₂ T_exec (encSt o.2), Functor.map_map]
      rfl
    rw [hFst]
    exact hg2_eq o ho
  exact ⟨hMQ, hFit, r', T_exec, c_exec, W_mp, p₁', p₂', encSt', Sp, hrLt, hBits', hSlack, hcLe,
    hW₁', ⟨compressCfg2 us c₀, hLoad₀', hRun₁'⟩, hC₁', hQBs',
    ctx₀, g₁, g₂, hg1_0, hg2_q, hg12_c, hg1_eq', hg1_deq, hg2_eq', hAsm_eq⟩

end JointRegisterCompression

/-! ## §2. Word-Aligned Hybrid Prefix/Chain Specs (`HybBase`, `HybS0`) & Hub Envs -/

section HybridSpecs

/-- Tagged domain wrapper distinguishing Stage-1/Stage-2 `MPrimGA ℓ Pt` queries (`pad = w - 1`
leading `false` bits, giving a `1`-word zero header in both `.one` and `.twoSum`) from chain-stage
`sessPrimSpec ℓ Pt` queries inside `HybS0 w ℓ Pt := HybBase (w - 1) ℓ Pt + sessPrimSpec ℓ Pt`. -/
structure HybDom (pad : ℕ) (D : Type) where
  ofVal ::
  val : D
  deriving DecidableEq

instance {pad : ℕ} {D : Type} [Inhabited D] : Inhabited (HybDom pad D) :=
  ⟨⟨default⟩⟩

/-- Prefix-stage `MPrimGA ℓ Pt` oracle spec with `pad`-bit zero header codec. -/
@[expose] def HybBase (pad ℓ : ℕ) (Pt : Type) :
    OracleSpec (HybDom pad (MPrimGA ℓ Pt).Domain) :=
  fun q => (MPrimGA ℓ Pt).Range q.val

instance instBitCodecHybDom {pad : ℕ} {D : Type} [BitCodec D] :
    BitCodec (HybDom pad D) where
  encode q := List.replicate pad false ++ BitCodec.encode q.val
  decode bs :=
    if pad ≤ bs.length ∧ bs.take pad = List.replicate pad false then
      (BitCodec.decode (α := D) (bs.drop pad)).map fun p => (⟨p.1⟩, p.2)
    else
      none

instance instBitCodecHybSigma {pad ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    BitCodec (Σ q : (HybBase pad ℓ Pt).Domain, (HybBase pad ℓ Pt).Range q) where
  encode qa :=
    List.replicate pad false ++
      BitCodec.encode (⟨qa.1.val, qa.2⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')
  decode bs :=
    if pad ≤ bs.length ∧ bs.take pad = List.replicate pad false then
      (BitCodec.decode
        (α := Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')
        (bs.drop pad)).map fun p => (⟨⟨p.1.1⟩, p.1.2⟩, p.2)
    else
      none

theorem encode_hybDom {pad : ℕ} {D : Type} [BitCodec D] (x : D) :
    BitCodec.encode (⟨x⟩ : HybDom pad D) = List.replicate pad false ++ BitCodec.encode x := rfl

theorem encode_hybSigma {pad ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    BitCodec.encode (⟨⟨mpq⟩, a⟩ : Σ q : (HybBase pad ℓ Pt).Domain, (HybBase pad ℓ Pt).Range q) =
      List.replicate pad false ++
        BitCodec.encode (⟨mpq, a⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q') := rfl

theorem decode_hybDom_replicate_append {pad : ℕ} {D : Type} [BitCodec D] (bs : List Bool) :
    BitCodec.decode (α := HybDom pad D) (List.replicate pad false ++ bs) =
      (BitCodec.decode (α := D) bs).map fun p => (⟨p.1⟩, p.2) := by
  change (if pad ≤ (List.replicate pad false ++ bs).length ∧
      (List.replicate pad false ++ bs).take pad = List.replicate pad false then _ else none) = _
  have hTake : (List.replicate pad false ++ bs).take pad = List.replicate pad false := by simp
  have hDrop : (List.replicate pad false ++ bs).drop pad = bs := by simp
  simp [hTake, hDrop]

@[expose] def hybBaseBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt] {pad : ℕ}
    (q : (HybBase pad ℓ Pt).Domain) : ℕ :=
  mprimAnsBudget ℓ q.val

theorem shortAnsAt_hybBase_iff {pad ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    ShortAnsAt (HybBase pad ℓ Pt) (hybBaseBudget ℓ) ⟨mpq⟩ a ↔
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a := by
  unfold ShortAnsAt hybBaseBudget
  rw [encode_hybSigma, encode_hybDom, List.length_append, List.length_append, List.length_replicate]
  dsimp only
  omega

theorem shortAnsNonemptyAt_hybBase {pad ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (HybBase pad ℓ Pt) (hybBaseBudget ℓ) := by
  have hMP := shortAnsNonemptyAt_mprimAllCapBudget (ℓ := ℓ) hPt
  intro ⟨mpq⟩
  obtain ⟨a, ha⟩ := hMP mpq
  have hLe := mprimAllCapBudget_le_mprimAnsBudget ℓ mpq
  exact ⟨a, (shortAnsAt_hybBase_iff mpq a).2
    (le_trans ha (Nat.add_le_add_left hLe _))⟩

/-- Combined L3 hybrid ambient spec: `HybBase (w - 1) ℓ Pt` (Stage-1/2 at full `mprimAnsBudget ℓ`)
summed with `sessPrimSpec ℓ Pt` (chain stages at tight `sessPrimAllCapBudget ℓ`). -/
abbrev HybS0 (w ℓ : ℕ) (Pt : Type) :
    OracleSpec (HybDom (w - 1) (MPrimGA ℓ Pt).Domain ⊕ (sessPrimSpec ℓ Pt).Domain) :=
  HybBase (w - 1) ℓ Pt + sessPrimSpec ℓ Pt

@[expose] def hybS0CapBudget (w ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (HybS0 w ℓ Pt).Domain → ℕ :=
  ansBudgetSum (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ)

theorem shortAnsNonemptyAt_hybS0Cap {w ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) :=
  shortAnsNonemptyAt_sum (shortAnsNonemptyAt_hybBase hPt)
    (shortAnsNonemptyAt_sessPrimAllCapBudget hPt)

/-- Real `ProbComp` implementation of `HybS0 w ℓ Pt`: both `.inl ⟨mpq⟩` and `.inr spq` evaluate the
exact real `ModelPrimBundle` implementation `primImpl + sessPrimImpl`! -/
@[expose] def hybImpl {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) : QueryImpl (HybS0 w ℓ Pt) ProbComp
  | .inl ⟨.inl pq₀⟩ => primImpl MP.P pq₀
  | .inl ⟨.inr spq⟩ =>
      SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
        MP.sP.lam spq
  | .inr spq =>
      SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
        MP.sP.lam spq

/-- Hybrid `AmbEnv` for Challenger leaves (`CapMode.twoSum`) — instantiated directly from
`BankedChainStep.ambEnv_l3Adv` with **zero** custom proof! -/
@[expose] def hybAmbEnv_adv (w ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      .twoSum clsPredTwoSum :=
  ambEnv_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal

/-- Hybrid `CoinTopEnv` for 64-byte PRG leaves (`CapMode.one`) — instantiated directly from
`BankedChainLinkers.coinTopEnv_l3` with **zero** custom proof! -/
@[expose] def hybCoinTopEnv (w ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    CoinTopEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) :=
  coinTopEnv_l3 (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ)

/-! ### Exact `1`-Word Zero-Header `packBits` & `unpackWords` Identities -/

theorem bitsToNat_replicate_false :
    ∀ k : ℕ, bitsToNat (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, bitsToNat, bitsToNat_replicate_false k]

theorem wordsFor_add_w {w : ℕ} (hw : 0 < w) (n : ℕ) :
    wordsFor w (w + n) = 1 + wordsFor w n := by
  unfold wordsFor
  simp only [Nat.ne_of_gt hw, ↓reduceIte]
  have hEq : w + n + w - 1 = (n + w - 1) + w := by omega
  rw [hEq, Nat.add_div_right _ hw]
  omega

theorem packBits_replicate_false_append {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    packBits w (List.replicate w false ++ bs) = 0 :: packBits w bs := by
  apply List.ext_getElem
  · rw [packBits_length hw, List.length_append, List.length_replicate, wordsFor_add_w hw,
      List.length_cons, packBits_length hw]
    omega
  · intro j hj1 hj2
    rw [packBits_getElem _ j hj1]
    cases j with
    | zero =>
        simp [bitsToNat_replicate_false]
    | succ j' =>
        have hj' : j' < (packBits w bs).length := by simp at hj2; exact hj2
        rw [List.getElem_cons_succ, packBits_getElem bs j' hj']
        let rec dropRep : ∀ (k : ℕ) (xs : List Bool) (m : ℕ),
            (List.replicate k false ++ xs).drop (k + m) = xs.drop m
          | 0, xs, m => by simp
          | k + 1, xs, m => by
              rw [List.replicate_succ, List.cons_append, Nat.succ_add, List.drop_succ_cons]
              exact dropRep k xs m
        rw [Nat.succ_mul, Nat.add_comm _ w, dropRep w bs (j' * w)]

theorem unpackWords_zero_word_cons {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (a n : ℕ)
    (h0 : mem a = 0) :
    unpackWords w mem a (w + n) = List.replicate w false ++ unpackWords w mem (a + 1) n := by
  apply List.ext_getElem
  · rw [unpackWords_length hw, List.length_append, List.length_replicate, unpackWords_length hw]
  · intro i hi1 hi2
    rw [unpackWords_getElem hw mem a (w + n) i (by rw [unpackWords_length hw] at hi1; exact hi1)]
    by_cases hlt : i < w
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      have hdiv : i / w = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv, Nat.add_zero, h0, Nat.zero_testBit]
    · have hge : w ≤ i := Nat.le_of_not_lt hlt
      have hi_sub : i - w < n := by rw [unpackWords_length hw] at hi1; omega
      rw [List.getElem_append_right (by simp [hge])]
      simp only [List.length_replicate]
      rw [unpackWords_getElem hw mem (a + 1) n (i - w) hi_sub]
      let d := i - w
      have hd : i = d + w := by omega
      have hdiv : i / w = 1 + d / w := by
        rw [hd, Nat.add_div_right _ hw, Nat.add_comm]
      have hmod : i % w = d % w := by
        rw [hd, Nat.add_mod_right]
      dsimp only [d] at hdiv hmod
      rw [hdiv, hmod, ← Nat.add_assoc]

theorem encode_hybCoin_inl {w ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hw : 1 ≤ w)
    (mpq : (MPrimGA ℓ Pt).Domain) :
    BitCodec.encode (.inl ⟨mpq⟩ : (HybS0 w ℓ Pt).Domain) =
      List.replicate w false ++ BitCodec.encode mpq := by
  change false :: (List.replicate (w - 1) false ++ BitCodec.encode mpq) = _
  rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hw]

theorem encode_hybCoin_sigma_inl {w ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hw : 1 ≤ w)
    (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    BitCodec.encode (⟨.inl ⟨mpq⟩, a⟩ : Σ q : (HybS0 w ℓ Pt).Domain, (HybS0 w ℓ Pt).Range q) =
      List.replicate w false ++
        BitCodec.encode (⟨mpq, a⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q') := by
  change false :: (List.replicate (w - 1) false ++ _) = _
  rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hw]

theorem encode_hybAdv_inl_inl {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W_leaf : OracleSpec ιW} [BitCodec W_leaf.Domain] (hw : 1 ≤ w)
    (mpq : (MPrimGA ℓ Pt).Domain) :
    BitCodec.encode (.inl (.inl ⟨mpq⟩) : (HybS0 w ℓ Pt + W_leaf).Domain) =
      List.replicate w false ++ BitCodec.encode (.inl mpq : (MPrimGA ℓ Pt + W_leaf).Domain) := by
  change false :: false :: (List.replicate (w - 1) false ++ BitCodec.encode mpq) =
    List.replicate w false ++ (false :: BitCodec.encode mpq)
  have hRep : false :: List.replicate (w - 1) false = List.replicate w false := by
    rw [← List.replicate_succ, Nat.sub_add_cancel hw]
  calc false :: false :: (List.replicate (w - 1) false ++ BitCodec.encode mpq)
      = false :: (List.replicate (w - 1) false ++ (false :: BitCodec.encode mpq)) := by
          clear * -
          induction (w - 1) with
          | zero => rfl
          | succ k ih => simp [List.replicate_succ, ih]
    _ = (false :: List.replicate (w - 1) false) ++ (false :: BitCodec.encode mpq) := rfl
    _ = List.replicate w false ++ (false :: BitCodec.encode mpq) := by rw [hRep]

theorem encode_hybAdv_sigma_inl_inl {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (hw : 1 ≤ w)
    (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    BitCodec.encode (⟨.inl (.inl ⟨mpq⟩), a⟩ :
        Σ q : (HybS0 w ℓ Pt + W_leaf).Domain, (HybS0 w ℓ Pt + W_leaf).Range q) =
      List.replicate w false ++
        BitCodec.encode (⟨.inl mpq, a⟩ :
          Σ q' : (MPrimGA ℓ Pt + W_leaf).Domain, (MPrimGA ℓ Pt + W_leaf).Range q') := by
  change false :: false :: (List.replicate (w - 1) false ++ _) =
    List.replicate w false ++ (false :: _)
  have hRep : false :: List.replicate (w - 1) false = List.replicate w false := by
    rw [← List.replicate_succ, Nat.sub_add_cancel hw]
  generalize BitCodec.encode (⟨mpq, a⟩ : Σ q', (MPrimGA ℓ Pt).Range q') = tail
  calc false :: false :: (List.replicate (w - 1) false ++ tail)
      = false :: (List.replicate (w - 1) false ++ (false :: tail)) := by
          clear * -
          induction (w - 1) with
          | zero => rfl
          | succ k ih => simp [List.replicate_succ, ih]
    _ = (false :: List.replicate (w - 1) false) ++ (false :: tail) := rfl
    _ = List.replicate w false ++ (false :: tail) := by rw [hRep]

theorem decode_hybCoin_zero_word {w ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hw : 1 ≤ w)
    (bs : List Bool) :
    BitCodec.decode (α := (HybS0 w ℓ Pt).Domain) (List.replicate w false ++ bs) =
      (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) bs).map fun p => (Sum.inl ⟨p.1⟩, p.2) := by
  have hRep : List.replicate w false ++ bs =
      false :: (List.replicate (w - 1) false ++ bs) := by
    rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hw]
  rw [hRep]
  change (BitCodec.decode (α := HybDom (w - 1) (MPrimGA ℓ Pt).Domain)
      (List.replicate (w - 1) false ++ bs)).map (fun p => (Sum.inl p.1, p.2)) = _
  rw [decode_hybDom_replicate_append, Option.map_map]
  rfl

theorem decode_hybAdv_zero_word_false {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W_leaf : OracleSpec ιW} [BitCodec W_leaf.Domain] (hw : 1 ≤ w)
    (bs : List Bool) :
    BitCodec.decode (α := (HybS0 w ℓ Pt + W_leaf).Domain)
        (List.replicate w false ++ (false :: bs)) =
      (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) bs).map
        fun p => (Sum.inl (Sum.inl ⟨p.1⟩), p.2) := by
  have hSwap : List.replicate w false ++ (false :: bs) =
      false :: false :: (List.replicate (w - 1) false ++ bs) := by
    have hRep : List.replicate w false = false :: List.replicate (w - 1) false := by
      rw [← List.replicate_succ, Nat.sub_add_cancel hw]
    rw [hRep]
    change false :: (List.replicate (w - 1) false ++ (false :: bs)) = _
    congr 1
    clear * -
    induction (w - 1) with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hSwap]
  change ((BitCodec.decode (α := HybDom (w - 1) (MPrimGA ℓ Pt).Domain)
      (List.replicate (w - 1) false ++ bs)).map (fun p => (Sum.inl p.1, p.2))).map
      (fun p => (Sum.inl p.1, p.2)) = _
  rw [decode_hybDom_replicate_append, Option.map_map, Option.map_map]
  rfl

end HybridSpecs

/-! ## §2B. Hybrid `1`-Word Zero-Header Hub Call Shim (`hybCallCode`) & `HybMPrimEnv` -/

section HybCallShim

/-- Per-query step glue for Stage-1 / Stage-2 `MPrimGA` queries via `hybCallCode` (`callerBase ≤ 58`,
`w ≤ 192`: actual max is `577`, leaving `20` steps/query before `hybGuardProg` and `11` steps/query
below `600` after `hybGuardProg`). -/
@[expose] def hybPrimQueryGlue : ℕ := 580

private theorem wordsFor_succ_eq {w : ℕ} (hw : 0 < w) (m : ℕ) :
    wordsFor w (m + 1) = m / w + 1 := by
  unfold wordsFor
  simp only [Nat.ne_of_gt hw, ↓reduceIte]
  have hEq : m + 1 + w - 1 = m + w := by omega
  rw [hEq, Nat.add_div_right _ hw]

private theorem self_le_mul_wordsFor {w : ℕ} (hw : 0 < w) (n : ℕ) :
    n ≤ w * wordsFor w n := by
  by_cases hn : n = 0
  · subst hn; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [wordsFor_succ_eq hw m]
    have h1 := Nat.div_add_mod m w
    have h2 := Nat.mod_lt m hw
    have h3 : w * (m / w + 1) = w * (m / w) + w := Nat.mul_add_one w (m / w)
    omega

/-- `68`-instruction hybrid `MPrimGA` call/return shim (`primRetOff = 34` for both `isCoin = false`
and `isCoin = true`):
* Pre-shim (`0..33`): saves `regAOut` in `regAdvSaveOut`, sets `regHubWrap := 0`, `regAOut := hubBuf2`,
  `mem[hubBuf1] := 0`, writes `packBits w qPayload` into `hubBuf1 + 1` (via `copyWordsCode` when
  `isCoin = false`, or `wordShiftRight1PackCode` when `isCoin = true`), sets `regSrcB := w + qPayload.length`,
  and jumps to `afterDPC + 45` (`[.const regTmp1 hubBuf1, .copy regALen regSrcB, .const regTmp2 hubBuf2, .jump dPC]`).
* Post-shim (`34..67`, entered from `retTargets[callerID]`): extracts `ansPayload` from `hubBuf2 + 1`
  into the saved `outAddr`, restores `regAOut`, resets `regAdvSaveOut := 0`, sets
  `regOutLen := callerBits.length`, and jumps to `retPC`. -/
private def hybCallCode {r_A : ℕ} (isCoin : Bool) (w afterDPC primCallPC retPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  if isCoin then
    [ .copy regAdvSaveOut regAOut,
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
      .copy regStage regAdvSaveOut,
      .copy regAOut regAdvSaveOut,
      .const regAdvSaveOut 0,
      .const regPaused 0 ] ++
    wordShiftLeft1Code (primCallPC + 40) ++
    [ .copy regOutLen regSrcB,
      .jump retPC ]
  else
    [ .copy regAdvSaveOut regAOut,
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
      .copy regOutPtr regAdvSaveOut,
      .copy regAOut regAdvSaveOut,
      .const regAdvSaveOut 0,
      .bin .sub regALen regOutLen regOne,
      .bin .div regALen regALen regW,
      .bin .add regALen regALen regOne ] ++
    copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 42) ++
    [ .jump retPC ] ++
    List.replicate 17 (.const regTmp1 0)

@[simp] private theorem hybCallCode_length {r_A : ℕ} (isCoin : Bool)
    (w afterDPC primCallPC retPC : ℕ) :
    (hybCallCode (r_A := r_A) isCoin w afterDPC primCallPC retPC).length = 68 := by
  cases isCoin <;>
    simp [hybCallCode, wordShiftRight1PackCode_length, wordShiftLeft1Code_length,
      copyWordsCode_length]

private theorem progAllowed_replicate_const {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    {rg : Fin r} (hRg : regOK rg = true) (v : ℕ) :
    ∀ k : ℕ, ProgAllowed regOK tgtOK (List.replicate k (.const rg v))
  | 0 => progAllowed_nil _ _
  | k + 1 => progAllowed_cons.2 ⟨by simp [InstrAllowed, hRg], progAllowed_replicate_const hRg v k⟩

private theorem progSmallC_replicate_const {r : ℕ} {rg : Fin r} (hRg : RegSmall rg = true)
    {v : ℕ} (hv : v < immCapC) :
    ∀ k : ℕ, ProgSmallC (List.replicate k (RAMInstr.const rg v))
  | 0 => by simp [ProgSmallC]
  | k + 1 => by
      have hHead : ProgSmallC ([RAMInstr.const rg v] : RAMProgram r) := by
        simp [ProgSmallC, InstrSmallC, hRg, hv]
      simpa only [List.replicate_succ, List.singleton_append] using
        progSmallC_append hHead (progSmallC_replicate_const hRg hv k)

private theorem wordShiftLeft1Code_progSmallC_local {r_R r_A basePC : ℕ}
    (hPC : basePC + 26 < immCapC) :
    ProgSmallC (wordShiftLeft1Code (r_R := r_R) (r_A := r_A) basePC) := by
  have p5  : basePC + 5  < immCapC := by omega
  have p16 : basePC + 16 < immCapC := by omega
  have p24 : basePC + 24 < immCapC := by omega
  simp [ProgSmallC, wordShiftLeft1Code, InstrSmallC, regSmall_sys, p5, p16, p24]

private theorem hybCallCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (isCoin : Bool) (w afterDPC primCallPC retPC : ℕ)
    (hAfter45 : tgtOK (afterDPC + 45))
    (hRet : tgtOK retPC)
    (hIn : ∀ t, primCallPC ≤ t → t ≤ primCallPC + 68 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (hybCallCode isCoin w afterDPC primCallPC retPC) := by
  have pSO : isProtectedCapReg (regAdvSaveOut (r_A := r_A)) = false := by
    simp [regAdvSaveOut, not_isProtectedCapReg_fR]
  have pHW : isProtectedCapReg (regHubWrap (r_A := r_A) hrChain) = false := by
    simp [regHubWrap, not_isProtectedCapReg_fR]
  have p5  : isProtectedCapReg (regStage  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p12 : isProtectedCapReg (regAOut   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p15 : isProtectedCapReg (regOutLen (r_R := rChain) (r_A := r_A)) = false := rfl
  have p16 : isProtectedCapReg (regTmp1   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p19 : isProtectedCapReg (regCur    (r_R := rChain) (r_A := r_A)) = false := rfl
  have p20 : isProtectedCapReg (regSrcB   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p21 : isProtectedCapReg (regPaused (r_R := rChain) (r_A := r_A)) = false := rfl
  have r16 : (!isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A))) = true := rfl
  cases isCoin with
  | true =>
      dsimp only [hybCallCode]
      simp only [↓reduceIte]
      refine progAllowed_append
        (progAllowed_append
          (progAllowed_append
            (progAllowed_append ?_ ?_)
            ?_)
          ?_)
        ?_
      · simp [ProgAllowed, InstrAllowed, pSO, pHW, p12, p16, p14, p15, p5]
      · exact wordShiftRight1PackCode_progAllowed (primCallPC + 8)
          (hIn (primCallPC + 8 + 5) (by omega) (by omega))
          (hIn (primCallPC + 8 + 16) (by omega) (by omega))
          (hIn (primCallPC + 8 + 24) (by omega) (by omega))
      · simp [ProgAllowed, InstrAllowed, p20, hAfter45, p14, p15, p5, p12, pSO, p21]
      · exact wordShiftLeft1Code_progAllowed (primCallPC + 40)
          (hIn (primCallPC + 40 + 5) (by omega) (by omega))
          (hIn (primCallPC + 40 + 16) (by omega) (by omega))
          (hIn (primCallPC + 40 + 24) (by omega) (by omega))
      · simp [ProgAllowed, InstrAllowed, p15, hRet]
  | false =>
      dsimp only [hybCallCode]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have t11_1 := hIn (primCallPC + 11 + 1) (by omega) (by omega)
      have t11_8 := hIn (primCallPC + 11 + 8) (by omega) (by omega)
      have t42_1 := hIn (primCallPC + 42 + 1) (by omega) (by omega)
      have t42_8 := hIn (primCallPC + 42 + 8) (by omega) (by omega)
      refine progAllowed_append
        (progAllowed_append
          (progAllowed_append
            (progAllowed_append
              (progAllowed_append
                (progAllowed_append
                  (progAllowed_append ?_ ?_)
                  ?_)
                (progAllowed_replicate_const r16 0 14))
              ?_)
            ?_)
          ?_)
        (progAllowed_replicate_const r16 0 17)
      · simp [ProgAllowed, InstrAllowed, pSO, pHW, p12, p16, p14, p20, p11, p5]
      · simp [copyWordsCode, ProgAllowed, InstrAllowed, p19, p16, p17, t11_8, t11_1]
      · simp [ProgAllowed, InstrAllowed, hAfter45]
      · simp [ProgAllowed, InstrAllowed, p15, p5, p14, p12, pSO, p11]
      · simp [copyWordsCode, ProgAllowed, InstrAllowed, p19, p16, p17, t42_8, t42_1]
      · simp [ProgAllowed, InstrAllowed, hRet]

private theorem hybCallCode_progSmallC {r_A w slotWords afterDPC primCallPC retPC : ℕ}
    (G_geom : BankGeom w slotWords)
    (isCoin : Bool)
    (hAfter45 : afterDPC + 45 < immCapC)
    (hEnd : primCallPC + 70 < immCapC)
    (hRet : retPC < immCapC) :
    ProgSmallC (hybCallCode (r_A := r_A) isCoin w afterDPC primCallPC retPC) := by
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hb1 : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hb1p : hubBuf1Addr w + 1 < immCapC := by
    have := G_geom.bank_lt_immCap (by decide : 13 ≤ 15)
    have hPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    unfold hubBuf1Addr; omega
  have hb2 : hubBuf2Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hb2p : hubBuf2Addr w + 1 < immCapC := by
    have := G_geom.bank_lt_immCap (by decide : 14 ≤ 15)
    have hPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    unfold hubBuf2Addr; omega
  have rsSO : RegSmall (regAdvSaveOut (r_A := r_A)) = true := regSmall_fR_chain _
  have rsHW : RegSmall (regHubWrap (r_A := r_A) hrChain) = true := regSmall_fR_chain _
  cases isCoin with
  | true =>
      dsimp only [hybCallCode]
      simp only [↓reduceIte]
      exact progSmallC_append
        (progSmallC_append
          (progSmallC_append
            (progSmallC_append
              (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, rsHW, c0, hb2, hb1, hb1p])
              (wordShiftRight1PackCode_progSmallC (basePC := primCallPC + 8) (by omega)))
            (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, c0, hb2p, hAfter45]))
          (wordShiftLeft1Code_progSmallC_local (basePC := primCallPC + 40) (by omega)))
        (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hRet])
  | false =>
      dsimp only [hybCallCode]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact progSmallC_append
        (progSmallC_append
          (progSmallC_append
            (progSmallC_append
              (progSmallC_append
                (progSmallC_append
                  (progSmallC_append
                    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, rsHW, c0, hb2, hb1, hb1p])
                    (copyWordsCode_progSmallC _ _ _ _ _ _ _ (primCallPC + 11)
                      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
                      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
                  (by simp [ProgSmallC, InstrSmallC, hAfter45]))
                (progSmallC_replicate_const (regSmall_sys _) c0 14))
              (by simp [ProgSmallC, InstrSmallC, regSmall_sys, rsSO, c0, hb2p]))
            (copyWordsCode_progSmallC _ _ _ _ _ _ _ (primCallPC + 42)
              (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
              (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
          (by simp [ProgSmallC, InstrSmallC, hRet]))
        (progSmallC_replicate_const (regSmall_sys _) c0 17)

/-- Unified hybrid `MPrimGA ℓ Pt` call environment over `spec_out` (`HybS0 w ℓ Pt + W_leaf` in
`.twoSum`, `HybS0 w ℓ Pt` in `.one`), sharing a single `hybStage2Sub_exec_foldQB` and
`hybPrologue_exec_coupQB` across Challenger and PRG modes. -/
private structure HybMPrimEnv {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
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
  exec_mprim : ∀ {r_A slotWords maxTime abortPC dPC faultPC callerID primCallPC retPC : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (_G_geom : BankGeom w slotWords)
    (_hMode : ModeSpec mode spec_out w clsP)
    (hCaller : callerID < retTargets.length)
    (_hRetTarget : retTargets[callerID]'hCaller = primCallPC + 34)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (_hProgCall : ProgAt p primCallPC
      (hybCallCode isCoin w (dPC + queryDispatchLen mode) primCallPC retPC))
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    (c : RAMCfg (linkRegs rChain r_A)),
    GlobalStateInv w c →
    c.pc = primCallPC →
    c.data.regs (regHubCaller hrChain) = callerID →
    0 < c.data.regs (capReg 0) →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w →
    Fits w (w + c.data.regs regALen) →
    1 + wordsFor w (c.data.regs regALen) ≤ bankSz w →
    BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl pq, rem) →
    (∀ a : (MPrimGA ℓ Pt).Range pq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧
      1 + (packBits w bits).length ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w bits).length ≤ 4 * bankSz w ∧
      c.time + 70 + 2 * (callerID + 1) +
        12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length ≤ maxTime) →
    c.time + 45 + 12 * wordsFor w (c.data.regs regALen) ≤ maxTime →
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
        (nextC ans).pc = retPC ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs regAdvSaveOut = 0 ∧
        (nextC ans).data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg : Fin (linkRegs rChain r_A),
          IsHubSavedReg hrChain 0 rg → rg ≠ regAdvSaveOut →
          (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).time ≤ c.time + 62 + 2 * (callerID + 1) +
          12 * wordsFor w (c.data.regs regALen) + 12 * (packBits w bits).length

private theorem head_false_of_decode_inl_hyb {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    ∃ tl : List Bool, bs = false :: tl ∧ BitCodec.decode (α := α) tl = some (a, rem) := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨a', r'⟩, ha, heq⟩ := h
      cases heq
      exact ⟨tl, rfl, ha⟩
    · simp [BitCodec.decode] at h

theorem shortAnsAt_hybCoin_inl_iff {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (pq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range pq) :
    ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (.inl ⟨pq⟩) a ↔
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a :=
  (shortAnsAt_sum_inl_iff (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) ⟨pq⟩ a).trans
    (shortAnsAt_hybBase_iff pq a)

theorem shortAnsAt_hybAdv_inl_inl_iff {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (pq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range pq) :
    ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
        (.inl (.inl ⟨pq⟩)) a ↔
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a :=
  (shortAnsAt_sum_inl_iff (hybS0CapBudget w ℓ) bChal (.inl ⟨pq⟩) a).trans
    (shortAnsAt_hybCoin_inl_iff pq a)

/-- Shared mid-hub execution helper: steps from `c_sh` at `afterDPC + 45` (after `c → c₁ → c_sh`,
where `c₁` has `regAOut = hubBuf2Addr w` and `regHubWrap = 0`) through `dPC` and `retTargets[callerID]`
via `hubExec_of_pre_post` with `wrapIdx = 0`. -/
private theorem hybHubMid_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {r_A w maxTime abortPC dPC faultPC callerID qRawLen : ℕ}
    {retTargets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP)
    (hCaller : callerID < retTargets.length)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    {q_hyb : spec_out.Domain} {rem : List Bool}
    (hCls : (0 : Fin 4).val < modeNumClasses mode)
    (hPred : clsP 0 q_hyb = true)
    (c₁ c_sh : RAMCfg (linkRegs rChain r_A))
    (hsPre1 : ramExec (spec := spec_out) w p maxTime c₁ =
      ramExec (spec := spec_out) w p maxTime c_sh)
    (hZ1 : c₁.data.regs regZero = 0) (hO1 : c₁.data.regs regOne = 1)
    (hHC1 : c₁.data.regs (regHubCaller hrChain) = callerID)
    (hAO1 : c₁.data.regs regAOut = hubBuf2Addr w)
    (hAP1 : c₁.data.regs regAPtr < hubBuf1Addr w)
    (hAPEnd1 : c₁.data.regs regAPtr + wordsFor w (c₁.data.regs regALen) ≤ hubBuf1Addr w)
    (hTc1 : ∀ a ∈ c₁.touched, a < 15 * bankSz w)
    (hCapPos : 0 < c₁.data.regs (capReg 0))
    (hCapFit : Fits w (c₁.data.regs (capReg 0)))
    (hpcSh : c_sh.pc = (dPC + queryDispatchLen mode) + 45)
    (hHWSh : c_sh.data.regs (regHubWrap hrChain) = 0)
    (hSBSh : c_sh.data.regs regSrcB = qRawLen)
    (hAOSh : c_sh.data.regs regAOut = c₁.data.regs regAOut)
    (_hZSh : c_sh.data.regs regZero = 0) (_hOSh : c_sh.data.regs regOne = 1)
    (hCapSh : c_sh.data.regs (capReg 0) = c₁.data.regs (capReg 0))
    (hSavedSh : ∀ rg : Fin (linkRegs rChain r_A),
      IsHubSavedReg hrChain 0 rg → c_sh.data.regs rg = c₁.data.regs rg)
    (hLenFit : Fits w qRawLen)
    (hInBuf : wordsFor w qRawLen ≤ bankSz w)
    (hMemFitsSh : ∀ a, c_sh.data.mem a < 2 ^ w)
    (hMemOutSh : ∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
      c_sh.data.mem a = c₁.data.mem a)
    (hDecSh : BitCodec.decode (α := spec_out.Domain)
      (unpackWords w c_sh.data.mem (hubBuf1Addr w) qRawLen) = some (q_hyb, rem))
    (hqSh : c_sh.queries = c₁.queries)
    (hTcSh : c_sh.touched ⊆ insert (c₁.data.regs regAPtr) c₁.touched ∪
      Finset.Ico (c₁.data.regs regAPtr)
        (c₁.data.regs regAPtr + wordsFor w (c₁.data.regs regALen)) ∪
      Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w))
    (hPreTimeSh : c_sh.time + 16 + wordsFor w qRawLen ≤ maxTime)
    (hAnsFitSh : ∀ ans : { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a },
      let rawBits := BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q')
      Fits w rawBits.length ∧
      (packBits w rawBits).length ≤ bankSz w ∧
      c_sh.time + 20 + 2 * (callerID + 1) + wordsFor w qRawLen +
        (packBits w rawBits).length ≤ maxTime) :
    ∃ nextM : { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c₁) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inr q_hyb) :
          OracleComp (unifSpec + specAnsAt spec_out ansOut)
            { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextM ans))) ∧
      ∀ ans : { a : spec_out.Range q_hyb // ShortAnsAt spec_out ansOut q_hyb a },
        let rawBits := BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q')
        (nextM ans).pc = retTargets[callerID]'hCaller ∧
        (nextM ans).data.regs regOutLen = rawBits.length ∧
        (nextM ans).data.regs (capReg 0) = c₁.data.regs (capReg 0) - 1 ∧
        (∀ rg : Fin (linkRegs rChain r_A),
          IsHubSavedReg hrChain 0 rg → (nextM ans).data.regs rg = c₁.data.regs rg) ∧
        (∀ j (hj : j < (packBits w rawBits).length),
          (nextM ans).data.mem (hubBuf2Addr w + j) = (packBits w rawBits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (nextM ans).data.mem a = c₁.data.mem a) ∧
        (∀ a, (nextM ans).data.mem a < 2 ^ w) ∧
        (nextM ans).queries = c₁.queries + 1 ∧
        (∀ a ∈ (nextM ans).touched, a < 15 * bankSz w) ∧
        (nextM ans).time ≤ c_sh.time + 18 + 2 * (callerID + 1) +
          wordsFor w qRawLen + (packBits w rawBits).length := by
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
  let t1 := RAMCfg.mk (afterDPC + 46) (c_sh.data.set regTmp1 (hubBuf1Addr w))
    (c_sh.time + 1) c_sh.queries c_sh.touched
  let t2 := RAMCfg.mk (afterDPC + 47) (t1.data.set regALen qRawLen)
    (t1.time + 1) t1.queries t1.touched
  let t3 := RAMCfg.mk (afterDPC + 48) (t2.data.set regTmp2 (hubBuf2Addr w))
    (t2.time + 1) t2.queries t2.touched
  let c_d := RAMCfg.mk dPC t3.data (t3.time + 1) t3.queries t3.touched
  have et0 : ramExec (spec := spec_out) w p maxTime c_sh =
      ramExec (spec := spec_out) w p maxTime t1 := by
    simpa [t1, hpcSh, afterDPC, Nat.add_assoc] using
      exec_const (spec := spec_out) c_sh (by rw [hpcSh]; exact hPreTail 0 (by simp)) hFitB1
        (by omega)
  have et1 : ramExec (spec := spec_out) w p maxTime t1 =
      ramExec (spec := spec_out) w p maxTime t2 :=
    exec_copy t1 (hPreTail 1 (by simp))
      (by simp [t1, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regTmp1), hSBSh])
      (by dsimp [t1]; omega)
  have et2 : ramExec (spec := spec_out) w p maxTime t2 =
      ramExec (spec := spec_out) w p maxTime t3 :=
    exec_const t2 (hPreTail 2 (by simp)) hFitB2 (by dsimp [t2, t1]; omega)
  have et3 : ramExec (spec := spec_out) w p maxTime t3 =
      ramExec (spec := spec_out) w p maxTime c_d :=
    exec_jump t3 (hPreTail 3 (by simp)) (by dsimp [t3, t2, t1]; omega)
  have hFrT : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regTmp1, regALen, regTmp2] : List _) → c_d.data.regs rg = c_sh.data.regs rg := by
    intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    simp [c_d, t3, t2, t1, RAMData.set, Function.update_of_ne hrg.2.2,
      Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]
  have hCdT1 : c_d.data.regs regTmp1 = hubBuf1Addr w := by
    simp [c_d, t3, t2, t1, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp2),
      Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regALen)]
  have hCdT2 : c_d.data.regs regTmp2 = hubBuf2Addr w := by simp [c_d, t3, RAMData.set]
  have hCdAL : c_d.data.regs regALen = qRawLen := by
    simp [c_d, t3, t2, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp2)]
  have hSavedCd : ∀ rg : Fin (linkRegs rChain r_A),
      IsHubSavedReg hrChain 0 rg → c_d.data.regs rg = c₁.data.regs rg := by
    intro rg hS
    refine (hFrT rg fun hm => hS ?_).trans (hSavedSh rg hS)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> simp
  obtain ⟨nextM, hSimM, hPropsM⟩ :=
    hubExec_of_pre_post hMode hCaller H ⟨0, by decide⟩ hCls hPred
      (fun ans => BitCodec.encode (⟨q_hyb, ans.1⟩ : Σ q' : spec_out.Domain, spec_out.Range q'))
      (fun ans => c_sh.time + 18 + 2 * (callerID + 1) + wordsFor w qRawLen +
        (packBits w (BitCodec.encode (⟨q_hyb, ans.1⟩ :
          Σ q' : spec_out.Domain, spec_out.Range q'))).length)
      c₁ c_d hZ1 hO1 hHC1 hCapPos hCapFit
      (hsPre1.trans (et0.trans (et1.trans (et2.trans et3)))) rfl
      ((hFrT (regHubWrap hrChain) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regHubWrap]
        exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
          (sysReg_ne_fR _ _ _).symm⟩)).trans hHWSh)
      ((hSavedCd regZero (isHubSavedReg_regZero hrChain 0)).trans hZ1)
      ((hSavedCd regOne (isHubSavedReg_regOne hrChain 0)).trans hO1)
      ((hFrT (capReg 0) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
          capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
          capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)).trans hCapSh)
      hSavedCd
      (by rw [hCdAL]; exact hLenFit)
      (by rw [hCdT1, hCdAL]; have := H.hFitBuf1End; unfold Fits at this ⊢; omega)
      hMemFitsSh hMemOutSh
      (by rw [hCdT1, hCdAL]; exact hDecSh)
      hqSh hTcSh
      (by rw [hCdAL]; dsimp [c_d, t3, t2, t1]; omega)
      (fun ans => by
        obtain ⟨hF1, hFB, hAT⟩ := hAnsFitSh ans
        refine ⟨hF1, ?_, ?_⟩
        · rw [hCdT2]; have := H.hFitBuf2End; unfold Fits at this ⊢; omega
        · rw [hCdAL]; dsimp [c_d, t3, t2, t1]; omega)
      (fun ans c_w hpcW hOLW hCapW hFrW hMemW hMemFitsW hqW hTcW htW => by
        obtain ⟨_, hFB, hAT⟩ := hAnsFitSh ans
        have hAOW : c_w.data.regs regAOut = c₁.data.regs regAOut :=
          (hFrW regAOut (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨sysReg_ne (by decide),
              (capReg_ne_sys 0 (k := 12) (by decide) (by decide) (by decide) (by decide)).symm,
              sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans
            ((hFrT regAOut (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans hAOSh)
        refine ⟨c_w, rfl, by simpa [hubPostTargets] using hpcW, hOLW, hAOW, hCapW,
          fun rg hS => (hFrW rg fun hm => hS (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)).trans
            (hSavedCd rg hS),
          fun j hj => by rw [hMemW, hCdT2, hAO1]; exact writeWords_in _ _ _ j hj,
          fun a hOutH _ => by
            rw [hMemW, hCdT2, writeWords_out _ _ _ a (by
              have := H.hBufDisj
              rcases hOutH with h1 | h2
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))]
            exact hMemOutSh a hOutH,
          hMemFitsW, hqW,
          fun x hx => by
            have hx' := hTcW hx
            rw [hCdT1, hCdAL, hCdT2] at hx'
            dsimp [c_d, t3, t2, t1] at hx'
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
            · exact Or.inr ⟨hx1.1, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩,
          by rw [hCdAL] at htW; dsimp [c_d, t3, t2, t1] at htW; omega,
          by rw [hCdAL] at htW; dsimp [c_d, t3, t2, t1] at htW; omega⟩)
  refine ⟨nextM, hSimM, fun ans => ?_⟩
  obtain ⟨hpcM, hOLM, _hAOM, hCapM, hSavedM, hMemInM, hMemOutM, hMemFitsM, hqM, hTcM, htM⟩ :=
    hPropsM ans
  obtain ⟨_, hFB, _⟩ := hAnsFitSh ans
  refine ⟨hpcM, hOLM, hCapM, hSavedM,
    fun j hj => by rw [← hAO1]; exact hMemInM j hj,
    fun a hOutH => hMemOutM a hOutH (by
      rw [hAO1]; have := H.hBufDisj
      rcases hOutH with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)),
    hMemFitsM, hqM,
    fun x hx => by
      have hx' := hTcM hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx'
      rcases hx' with (((rfl | hxc1) | hxi) | hxo) | hxh
      · unfold hubBuf1Addr at hAP1; omega
      · exact hTc1 x hxc1
      · unfold hubBuf1Addr at hAPEnd1; omega
      · rw [hAO1] at hxo; unfold hubBuf2Addr at hxo; omega
      · unfold hubBuf2Addr at hxh; omega,
    htM⟩

private theorem unpackWords_eq_of_shift {w : ℕ} (hw : 0 < w)
    (m₁ m₂ : ℕ → ℕ) (a₁ a₂ n : ℕ)
    (hEq : ∀ j < wordsFor w n, m₁ (a₁ + j) = m₂ (a₂ + j)) :
    unpackWords w m₁ a₁ n = unpackWords w m₂ a₂ n := by
  apply List.ext_getElem
  · rw [unpackWords_length hw, unpackWords_length hw]
  · intro i hi1 _
    rw [unpackWords_length hw] at hi1
    rw [unpackWords_getElem hw m₁ a₁ n i hi1, unpackWords_getElem hw m₂ a₂ n i hi1]
    have hdiv : i / w < wordsFor w n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [wordsFor_succ_eq hw m]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    rw [hEq (i / w) hdiv]

/-- Challenger-mode (`CapMode.twoSum`, `isCoin = false`) `HybMPrimEnv` on `HybS0 w ℓ Pt + W_leaf`. -/
private def hybMPrimEnv_adv {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    HybMPrimEnv (Pt := Pt) w ℓ (HybS0 w ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal) .twoSum clsPredTwoSum where
  isCoin := false
  simMPrim pq :=
    (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (.inr (.inl (.inl ⟨pq⟩))))) >>= fun ans =>
      pure ⟨ans.1, (shortAnsAt_hybAdv_inl_inl_iff pq ans.1).1 ans.2⟩
  hSimQB pq K cap0 cap1 hB0 hB1 := by
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at hB0 hB1
    have hPos0 : 0 < cap0 := hB0.1.resolve_left (by simp [liftPred, clsPredTwoSum])
    refine ⟨hPos0, fun a => ?_⟩
    let ansHyb : { x : (HybS0 w ℓ Pt + W_leaf).Range (.inl (.inl ⟨pq⟩)) //
        ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
          (.inl (.inl ⟨pq⟩)) x } :=
      ⟨a.1, (shortAnsAt_hybAdv_inl_inl_iff pq a.1).2 a.2⟩
    have h0 := hB0.2 ansHyb
    have h1 := hB1.2 ansHyb
    simp only [liftPred, clsPredTwoSum, ↓reduceIte, Bool.false_eq_true, pure_bind] at h0 h1
    exact ⟨h0, h1⟩
  exec_mprim := by
    intro r_A slotWords maxTime abortPC dPC faultPC callerID primCallPC retPC
      retTargets p G_geom hMode hCaller hRetTarget H hProgCall pq rem c
      hGInv hpc hHC hCapPos hInBank hFitWQ hInBuf1 hDec hAnsFit hPreTime
    have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
    have hw0 : 0 < w := by omega
    have hPow := G_geom.pow_eq
    have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    have hFitB1 : Fits w (hubBuf1Addr w) := by have := H.hFitBuf1End; unfold Fits at this ⊢; omega
    have hFitB1p : Fits w (hubBuf1Addr w + 1) := by have := H.hFitBuf1End; unfold Fits at this ⊢; omega
    have hFitB2 : Fits w (hubBuf2Addr w) := by have := H.hFitBuf2End; unfold Fits at this ⊢; omega
    have hFitB2p : Fits w (hubBuf2Addr w + 1) := by have := H.hFitBuf2End; unfold Fits at this ⊢; omega
    set afterDPC := dPC + queryDispatchLen .twoSum
    set qLen := c.data.regs regALen
    set nw := wordsFor w qLen
    obtain ⟨tl, hBsFalse, hDecTl⟩ := head_false_of_decode_inl_hyb hDec
    have hQLenPos : 1 ≤ qLen := by
      have := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) qLen
      rw [hBsFalse] at this; simp at this; omega
    have hNwDivEq : (qLen - 1) / w + 1 = nw := by
      conv_rhs => unfold nw; rw [show qLen = (qLen - 1) + 1 by omega, wordsFor_succ_eq hw0]
    have hNwPos : 1 ≤ nw := hNwDivEq ▸ Nat.succ_pos ((qLen - 1) / w)
    have hAP_lt_b1 : c.data.regs regAPtr < hubBuf1Addr w := by
      unfold hubBuf1Addr; omega
    have hAPEnd_b1 : c.data.regs regAPtr + nw ≤ hubBuf1Addr w := by
      unfold hubBuf1Addr; omega
    -- Split `hybCallCode false`
    dsimp only [hybCallCode] at hProgCall
    simp only [Bool.false_eq_true, ↓reduceIte] at hProgCall
    obtain ⟨hP0123456, _⟩ := ProgAt.split_append hProgCall
    obtain ⟨hP012345, hPostJmp0⟩ := ProgAt.split_append hP0123456
    obtain ⟨hP01234, hPostCopy0⟩ := ProgAt.split_append hP012345
    obtain ⟨hP0123, hPostPre0⟩ := ProgAt.split_append hP01234
    obtain ⟨hP012, _⟩ := ProgAt.split_append hP0123
    obtain ⟨hP01, hPreJmp0⟩ := ProgAt.split_append hP012
    obtain ⟨hPreHd, hPreCopy0⟩ := ProgAt.split_append hP01
    have hPreCopy : ProgAt p (primCallPC + 11)
        (copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 11)) := by
      simpa [Nat.add_assoc] using hPreCopy0
    have hPreJmp : ProgAt p (primCallPC + 19) [ .jump (afterDPC + 45) ] := by
      simpa [copyWordsCode_length, afterDPC, Nat.add_assoc] using hPreJmp0
    have hPostPre : ProgAt p (primCallPC + 34)
        [ .bin .sub regOutLen regOutLen regW,
          .const regStage (hubBuf2Addr w + 1),
          .copy regOutPtr regAdvSaveOut,
          .copy regAOut regAdvSaveOut,
          .const regAdvSaveOut 0,
          .bin .sub regALen regOutLen regOne,
          .bin .div regALen regALen regW,
          .bin .add regALen regALen regOne ] := by
      simpa [copyWordsCode_length, List.length_replicate, Nat.add_assoc] using hPostPre0
    have hPostCopy : ProgAt p (primCallPC + 42)
        (copyWordsCode regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 (primCallPC + 42)) := by
      simpa [copyWordsCode_length, List.length_replicate, Nat.add_assoc] using hPostCopy0
    have hPostJmp : ProgAt p (primCallPC + 50) [ .jump retPC ] := by
      simpa [copyWordsCode_length, List.length_replicate, Nat.add_assoc] using hPostJmp0
    have hCWR : CopyWordsRegs (r := linkRegs rChain r_A)
        regStage regOutPtr regALen regOne regCur regTmp1 regTmp2 :=
      ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
       sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
       sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
       sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
       sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩
    -- Pre-shim steps `0..10` (`c → s1 → s2 → c₁ → s4 .. s11`)
    let s1 := RAMCfg.mk (primCallPC + 1) (c.data.set regAdvSaveOut (c.data.regs regAOut))
      (c.time + 1) c.queries c.touched
    let s2 := RAMCfg.mk (primCallPC + 2) (s1.data.set (regHubWrap hrChain) 0)
      (s1.time + 1) s1.queries s1.touched
    let c₁ := RAMCfg.mk (primCallPC + 3) (s2.data.set regAOut (hubBuf2Addr w))
      (s2.time + 1) s2.queries s2.touched
    let s4 := RAMCfg.mk (primCallPC + 4) (c₁.data.set regTmp1 (hubBuf1Addr w))
      (c₁.time + 1) c₁.queries c₁.touched
    let s5 := RAMCfg.mk (primCallPC + 5) ⟨s4.data.regs, Function.update c.data.mem (hubBuf1Addr w) 0⟩
      (s4.time + 1) s4.queries (insert (hubBuf1Addr w) s4.touched)
    let s6 := RAMCfg.mk (primCallPC + 6) (s5.data.set regOutPtr (hubBuf1Addr w + 1))
      (s5.time + 1) s5.queries s5.touched
    let s7 := RAMCfg.mk (primCallPC + 7) (s6.data.set regSrcB (qLen + w))
      (s6.time + 1) s6.queries s6.touched
    let s8 := RAMCfg.mk (primCallPC + 8) (s7.data.set regALen (qLen - 1))
      (s7.time + 1) s7.queries s7.touched
    let s9 := RAMCfg.mk (primCallPC + 9) (s8.data.set regALen ((qLen - 1) / w))
      (s8.time + 1) s8.queries s8.touched
    let s10 := RAMCfg.mk (primCallPC + 10) (s9.data.set regALen nw)
      (s9.time + 1) s9.queries s9.touched
    let s11 := RAMCfg.mk (primCallPC + 11) (s10.data.set regStage (c.data.regs regAPtr))
      (s10.time + 1) s10.queries s10.touched
    have e0 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime c =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s1 := by
      simpa [s1, hpc] using exec_copy (spec := HybS0 w ℓ Pt + W_leaf) c
        (by rw [hpc]; exact hPreHd 0 (by simp)) rfl (by omega)
    have e1 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s1 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s2 :=
      exec_const s1 (hPreHd 1 (by simp)) (Nat.two_pow_pos w) (by dsimp [s1]; omega)
    have e2 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s2 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime c₁ :=
      exec_const s2 (hPreHd 2 (by simp)) hFitB2 (by dsimp [s2, s1]; omega)
    have hFrC1 : ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAdvSaveOut, regHubWrap hrChain, regAOut] : List _) →
        c₁.data.regs rg = c.data.regs rg := by
      intro rg hrg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [c₁, s2, s1, RAMData.set, Function.update_of_ne hrg.2.2,
        Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]
    have hZ_c1 : c₁.data.regs regZero = 0 :=
      (hFrC1 regZero (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)).trans hGInv.hZero
    have hO_c1 : c₁.data.regs regOne = 1 :=
      (hFrC1 regOne (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)).trans hGInv.hOne
    have hW_c1 : c₁.data.regs regW = w :=
      (hFrC1 regW (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)).trans hGInv.hW
    have hAL_c1 : c₁.data.regs regALen = qLen :=
      hFrC1 regALen (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)
    have hAP_c1 : c₁.data.regs regAPtr = c.data.regs regAPtr :=
      hFrC1 regAPtr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)
    have e3 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime c₁ =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s4 :=
      exec_const c₁ (hPreHd 3 (by simp)) hFitB1 (by dsimp [c₁, s2, s1]; omega)
    have e4 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s4 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s5 :=
      exec_store s4 (hPreHd 4 (by simp)) (by simp [s4, RAMData.set])
        (by simp [s4, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hZ_c1])
        (by dsimp [s4, c₁, s2, s1]; omega)
    have e5 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s5 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s6 :=
      exec_const s5 (hPreHd 5 (by simp)) hFitB1p (by dsimp [s5, s4, c₁, s2, s1]; omega)
    have e6 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s6 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s7 :=
      exec_bin s6 (hPreHd 6 (by simp))
        (by simp [s6, s5, s4, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp1),
          Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regTmp1), hAL_c1, hW_c1])
        (by unfold Fits at hFitWQ ⊢; omega)
        (by dsimp [s6, s5, s4, c₁, s2, s1]; omega)
    have e7 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s7 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s8 :=
      exec_bin s7 (hPreHd 7 (by simp))
        (by simp [s7, s6, s5, s4, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regSrcB),
          Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp1),
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regSrcB),
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hAL_c1, hO_c1])
        (by unfold Fits at hFitWQ ⊢; omega)
        (by dsimp [s7, s6, s5, s4, c₁, s2, s1]; omega)
    have e8 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s8 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s9 :=
      exec_bin s8 (hPreHd 8 (by simp))
        (by simp [s8, s7, s6, s5, s4, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regSrcB),
          Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regTmp1), hW_c1])
        (by have := Nat.div_le_self (qLen - 1) w; unfold Fits at hFitWQ ⊢; omega)
        (by dsimp [s8, s7, s6, s5, s4, c₁, s2, s1]; omega)
    have e9 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s9 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s10 :=
      exec_bin s9 (hPreHd 9 (by simp))
        (by simp [s9, s8, s7, s6, s5, s4, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regSrcB),
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), hO_c1, hNwDivEq])
        (by unfold Fits; omega)
        (by dsimp [s9, s8, s7, s6, s5, s4, c₁, s2, s1]; omega)
    have e10 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s10 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s11 :=
      exec_copy s10 (hPreHd 10 (by simp))
        (by simp [s10, s9, s8, s7, s6, s5, s4, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regSrcB),
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regTmp1), hAP_c1])
        (by dsimp [s10, s9, s8, s7, s6, s5, s4, c₁, s2, s1]; omega)
    have hFr11 : ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regStage, regALen, regSrcB, regOutPtr, regTmp1] : List _) →
        s11.data.regs rg = c₁.data.regs rg := by
      intro rg hrg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nSt, nAL, nSB, nOP, nT1⟩
      simp [s11, s10, s9, s8, s7, s6, s5, s4, RAMData.set,
        Function.update_of_ne nSt, Function.update_of_ne nAL,
        Function.update_of_ne nSB, Function.update_of_ne nOP, Function.update_of_ne nT1]
    have hSt11 : s11.data.regs regStage = c.data.regs regAPtr := by simp [s11, RAMData.set]
    have hOP11 : s11.data.regs regOutPtr = hubBuf1Addr w + 1 := by
      simp [s11, s10, s9, s8, s7, s6, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
        Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regALen),
        Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regSrcB)]
    have hAL11 : s11.data.regs regALen = nw := by
      simp [s11, s10, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regStage)]
    have hO11 : s11.data.regs regOne = 1 :=
      (hFr11 regOne (by simp [sysReg, Fin.ext_iff])).trans hO_c1
    obtain ⟨s12, e11, hpc12, hmem12, hq12, htc12, ht12, hfr12⟩ :=
      copyWordsCode_exec (spec := HybS0 w ℓ Pt + W_leaf) (w := w) (maxTime := maxTime)
        hCWR hPreCopy s11 rfl hO11
        (by rw [hSt11, hAL11, hOP11]; exact Or.inl (by omega))
        (by rw [hSt11, hAL11]; unfold Fits; omega)
        (by rw [hOP11, hAL11]; have := H.hFitBuf1End; unfold Fits at this ⊢; omega)
        (by rw [hAL11]; dsimp [s11, s10, s9, s8, s7, s6, s5, s4, c₁, s2, s1]; omega)
    let c_sh := RAMCfg.mk (afterDPC + 45) s12.data (s12.time + 1) s12.queries s12.touched
    have e12 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime s12 =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime c_sh := by
      have hpc12' : s12.pc = primCallPC + 19 := by omega
      simpa [c_sh, hpc12'] using exec_jump (spec := HybS0 w ℓ Pt + W_leaf) s12
        (by rw [hpc12']; exact hPreJmp 0 (by simp))
        (by rw [hAL11] at ht12; dsimp [s11, s10, s9, s8, s7, s6, s5, s4, c₁, s2, s1] at ht12; omega)
    have hFrSh : ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regCur, regTmp1, regTmp2, regStage, regALen, regSrcB, regOutPtr] : List _) →
        c_sh.data.regs rg = c₁.data.regs rg := by
      intro rg hrg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nCu, nT1, nT2, nSt, nAL, nSB, nOP⟩
      exact (hfr12 rg nCu nT1 nT2).trans
        (hFr11 rg (by simp [nSt, nAL, nSB, nOP, nT1]))
    have hSavedSh : ∀ rg : Fin (linkRegs rChain r_A),
        IsHubSavedReg hrChain 0 rg → c_sh.data.regs rg = c₁.data.regs rg := by
      intro rg hS
      refine hFrSh rg fun hm => hS ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hSB_sh : c_sh.data.regs regSrcB = w + qLen := by
      dsimp only [c_sh]
      rw [hfr12 regSrcB (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))]
      simp only [s11, s10, s9, s8, s7, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regStage),
        Function.update_of_ne (sysReg_ne (by decide) : regSrcB ≠ regALen), Function.update_self]
      omega
    have hMemB1_0 : c_sh.data.mem (hubBuf1Addr w) = 0 := by
      dsimp only [c_sh]
      rw [hmem12, hSt11, hOP11, hAL11]
      unfold copyWordsMem
      have hNot : ¬ (hubBuf1Addr w + 1 ≤ hubBuf1Addr w ∧
          hubBuf1Addr w < hubBuf1Addr w + 1 + nw) := by omega
      simp only [hNot, ↓reduceIte]
      dsimp [s11, s10, s9, s8, s7, s6, s5]
      exact Function.update_self (hubBuf1Addr w) 0 c.data.mem
    have hUnpB1p : unpackWords w c_sh.data.mem (hubBuf1Addr w + 1) qLen = false :: tl := by
      refine (unpackWords_eq_of_shift hw0 c_sh.data.mem c.data.mem (hubBuf1Addr w + 1)
        (c.data.regs regAPtr) qLen fun j hj => ?_).trans hBsFalse
      dsimp only [c_sh]
      rw [hmem12, hSt11, hOP11, hAL11]
      unfold copyWordsMem
      have hInCp : hubBuf1Addr w + 1 ≤ hubBuf1Addr w + 1 + j ∧
          hubBuf1Addr w + 1 + j < hubBuf1Addr w + 1 + nw := ⟨by omega, by omega⟩
      simp only [hInCp, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      dsimp [s11, s10, s9, s8, s7, s6, s5]
      rw [Function.update_of_ne (by omega)]
    have hDecSh : BitCodec.decode (α := (HybS0 w ℓ Pt + W_leaf).Domain)
        (unpackWords w c_sh.data.mem (hubBuf1Addr w) (w + qLen)) =
        some (.inl (.inl ⟨pq⟩), rem) := by
      rw [unpackWords_zero_word_cons hw0 c_sh.data.mem (hubBuf1Addr w) qLen hMemB1_0,
        hUnpB1p, decode_hybAdv_zero_word_false hw1 tl, hDecTl]
      rfl
    have hMemFitsSh : ∀ a, c_sh.data.mem a < 2 ^ w := by
      intro a
      dsimp only [c_sh]
      rw [hmem12, hSt11, hOP11, hAL11]
      unfold copyWordsMem
      split_ifs
      · dsimp [s11, s10, s9, s8, s7, s6, s5]
        by_cases hEq : c.data.regs regAPtr + (a - (hubBuf1Addr w + 1)) = hubBuf1Addr w
        · rw [hEq, Function.update_self]; exact Nat.two_pow_pos w
        · rw [Function.update_of_ne hEq]; exact hGInv.hMemFits _
      · dsimp [s11, s10, s9, s8, s7, s6, s5]
        by_cases hEq : a = hubBuf1Addr w
        · rw [hEq, Function.update_self]; exact Nat.two_pow_pos w
        · rw [Function.update_of_ne hEq]; exact hGInv.hMemFits a
    have hMemOutSh : ∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
        c_sh.data.mem a = c₁.data.mem a := by
      intro a ha
      dsimp only [c_sh]
      rw [hmem12, hSt11, hOP11, hAL11]
      unfold copyWordsMem
      have hNotCp : ¬ (hubBuf1Addr w + 1 ≤ a ∧ a < hubBuf1Addr w + 1 + nw) := by
        have := H.hBufDisj; omega
      simp only [hNotCp, ↓reduceIte]
      dsimp [s11, s10, s9, s8, s7, s6, s5, c₁, s2, s1]
      exact Function.update_of_ne (by have := H.hBufDisj; omega) _ _
    have hTcSh : c_sh.touched ⊆ insert (c₁.data.regs regAPtr) c₁.touched ∪
        Finset.Ico (c₁.data.regs regAPtr)
          (c₁.data.regs regAPtr + wordsFor w (c₁.data.regs regALen)) ∪
        Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w) := by
      intro x hx
      have hx' := htc12 hx
      rw [hSt11, hOP11, hAL11] at hx'
      dsimp [s11, s10, s9, s8, s7, s6, s5, s4, c₁, s2, s1] at hx'
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx' ⊢
      have := H.hBufDisj
      rcases hx' with ((rfl | hx0) | hx1) | hx2
      · exact Or.inr ⟨le_rfl, by omega⟩
      · exact Or.inl (Or.inl (Or.inr hx0))
      · exact Or.inl (Or.inr (by rw [hAP_c1, hAL_c1]; exact hx1))
      · exact Or.inr ⟨by omega, by omega⟩
    have hTimeSh : c_sh.time ≤ c.time + 14 + 7 * nw := by
      rw [hAL11] at ht12
      dsimp [c_sh, s11, s10, s9, s8, s7, s6, s5, s4, c₁, s2, s1] at ht12 ⊢
      omega
    have hWfWQ : wordsFor w (w + qLen) = 1 + nw := wordsFor_add_w hw0 qLen
    obtain ⟨nextM, hSimM, hPropsM⟩ :=
      hybHubMid_exec (spec_out := HybS0 w ℓ Pt + W_leaf)
        (ansOut := ansBudgetSum (hybS0CapBudget w ℓ) bChal)
        hMode hCaller H (q_hyb := .inl (.inl ⟨pq⟩)) (rem := rem) (by decide) rfl
        c₁ c_sh (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans
          (e10.trans (e11.trans e12)))))))))
        hZ_c1 hO_c1
        ((hFrC1 (regHubCaller hrChain) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap,
            regHubCaller]
          exact ⟨fun h => absurd (fR_injective h) (by decide),
            fun h => absurd (fR_injective h) (by decide),
            (sysReg_ne_fR _ _ _).symm⟩)).trans hHC)
        (by simp [c₁, RAMData.set])
        (by rw [hAP_c1]; exact hAP_lt_b1)
        (by rw [hAP_c1, hAL_c1]; exact hAPEnd_b1)
        (fun a ha => hGInv.hTouched a ha)
        (by rw [hFrC1 (capReg 0) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
              exact ⟨capReg_ne_fR 0 _, capReg_ne_fR 0 _,
                capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)]
            exact hCapPos)
        (by rw [hFrC1 (capReg 0) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
              exact ⟨capReg_ne_fR 0 _, capReg_ne_fR 0 _,
                capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)]
            exact hGInv.hCapsFit 0)
        rfl
        (by rw [hFrSh (regHubWrap hrChain) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regHubWrap]
              exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
                (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
                (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
                (sysReg_ne_fR _ _ _).symm⟩)]
            dsimp only [c₁, s2, RAMData.set, regHubWrap]
            rw [Function.update_of_ne (sysReg_ne_fR _ _ _).symm, Function.update_self])
        hSB_sh
        (hFrSh regAOut (by simp [sysReg, Fin.ext_iff]))
        ((hSavedSh regZero (isHubSavedReg_regZero hrChain 0)).trans hZ_c1)
        ((hSavedSh regOne (isHubSavedReg_regOne hrChain 0)).trans hO_c1)
        (hFrSh (capReg 0) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩))
        hSavedSh hFitWQ (by rw [hWfWQ]; exact hInBuf1) hMemFitsSh hMemOutSh hDecSh
        (by dsimp [c_sh]; rw [hq12]) hTcSh
        (by rw [hWfWQ]; omega)
        (fun ansHyb => by
          dsimp only
          have hSh : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq ansHyb.1 :=
            (shortAnsAt_hybAdv_inl_inl_iff pq ansHyb.1).1 ansHyb.2
          obtain ⟨hF1, hFB, _, hAT⟩ := hAnsFit ansHyb.1 hSh
          have hEncEq : BitCodec.encode (⟨.inl (.inl ⟨pq⟩), ansHyb.1⟩ :
              Σ q' : (HybS0 w ℓ Pt + W_leaf).Domain, (HybS0 w ℓ Pt + W_leaf).Range q') =
            List.replicate w false ++ BitCodec.encode (⟨.inl pq, ansHyb.1⟩ :
              Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q') :=
            (encode_hybAdv_sigma_inl_inl (W_leaf := W_leaf) hw1 pq ansHyb.1).trans rfl
          rw [hEncEq, List.length_append, List.length_replicate,
            packBits_replicate_false_append hw0, List.length_cons, hWfWQ]
          exact ⟨hF1, by omega, by omega⟩)
    -- Post-shim from `nextM` at `primCallPC + 34` to `retPC`
    let liftAns : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        { a : (HybS0 w ℓ Pt + W_leaf).Range (.inl (.inl ⟨pq⟩)) //
          ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
            (.inl (.inl ⟨pq⟩)) a } :=
      fun ans => ⟨ans.1, (shortAnsAt_hybAdv_inl_inl_iff pq ans.1).2 ans.2⟩
    have hPostAll : ∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ :
          Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
        ∃ c_end : RAMCfg (linkRegs rChain r_A),
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime (nextM (liftAns ans)) =
            ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime c_end ∧
          GlobalStateInv w c_end ∧
          c_end.pc = retPC ∧
          c_end.data.regs regOutLen = bits.length ∧
          c_end.data.regs regAOut = c.data.regs regAOut ∧
          c_end.data.regs regAdvSaveOut = 0 ∧
          c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
          (∀ rg : Fin (linkRegs rChain r_A),
            IsHubSavedReg hrChain 0 rg → rg ≠ regAdvSaveOut →
            c_end.data.regs rg = c.data.regs rg) ∧
          (∀ j (hj : j < (packBits w bits).length),
            c_end.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
          (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
            (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
            c_end.data.mem a = c.data.mem a) ∧
          c_end.queries = c.queries + 1 ∧
          c_end.time ≤ c.time + 62 + 2 * (callerID + 1) + 12 * nw +
            12 * (packBits w bits).length := by
      intro ans
      dsimp only
      obtain ⟨hF1, hFB, hOutB, hAT⟩ := hAnsFit ans.1 ans.2
      set bits := BitCodec.encode (⟨.inl pq, ans.1⟩ :
        Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      set aw := (packBits w bits).length
      have hBitsPos : 1 ≤ bits.length := by
        change 1 ≤ (false :: BitCodec.encode (⟨pq, ans.1⟩ :
          Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')).length
        simp
      have hAwEq : aw = wordsFor w bits.length := packBits_length hw0 bits
      have hAwDiv : (bits.length - 1) / w + 1 = aw := by
        rw [hAwEq]; conv_rhs => rw [show bits.length = (bits.length - 1) + 1 by omega, wordsFor_succ_eq hw0]
      obtain ⟨hpcM, hOLM, hCapM, hSavedM, hMemInM, hMemOutM, hMemFitsM, hqM, hTcM, htM⟩ :=
        hPropsM (liftAns ans)
      rw [hRetTarget] at hpcM
      have hEncEq : BitCodec.encode (⟨.inl (.inl ⟨pq⟩), (liftAns ans).1⟩ :
          Σ q' : (HybS0 w ℓ Pt + W_leaf).Domain, (HybS0 w ℓ Pt + W_leaf).Range q') =
        List.replicate w false ++ bits :=
        (encode_hybAdv_sigma_inl_inl (W_leaf := W_leaf) hw1 pq ans.1).trans rfl
      rw [hEncEq, List.length_append, List.length_replicate] at hOLM
      rw [hEncEq, packBits_replicate_false_append hw0] at hMemInM htM
      rw [List.length_cons, hWfWQ] at htM
      set c_m := nextM (liftAns ans)
      have hZM : c_m.data.regs regZero = 0 :=
        (hSavedM regZero (isHubSavedReg_regZero hrChain 0)).trans hZ_c1
      have hOM : c_m.data.regs regOne = 1 :=
        (hSavedM regOne (isHubSavedReg_regOne hrChain 0)).trans hO_c1
      have hWM : c_m.data.regs regW = w :=
        (hSavedM regW (isHubSavedReg_regW hrChain 0)).trans hW_c1
      have hSOM : c_m.data.regs regAdvSaveOut = c.data.regs regAOut := by
        rw [hSavedM regAdvSaveOut (isHubSavedReg_fR hrChain 0 ⟨3, by decide⟩ (by decide) (by decide))]
        dsimp only [c₁, s2, s1, RAMData.set, regAdvSaveOut, regHubWrap]
        rw [Function.update_of_ne (sysReg_ne_fR _ _ _).symm,
          Function.update_of_ne (fun h => absurd (fR_injective h) (by decide)),
          Function.update_self]
      have hCapC1 : c₁.data.regs (capReg 0) = c.data.regs (capReg 0) :=
        hFrC1 (capReg 0) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
          exact ⟨capReg_ne_fR 0 _, capReg_ne_fR 0 _,
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)
      have htM' : c_m.time ≤ c.time + 34 + 2 * (callerID + 1) + 8 * nw + aw := by
        dsimp [aw] at *; omega
      let p1 := RAMCfg.mk (primCallPC + 35) (c_m.data.set regOutLen bits.length)
        (c_m.time + 1) c_m.queries c_m.touched
      let p2 := RAMCfg.mk (primCallPC + 36) (p1.data.set regStage (hubBuf2Addr w + 1))
        (p1.time + 1) p1.queries p1.touched
      let p3 := RAMCfg.mk (primCallPC + 37) (p2.data.set regOutPtr (c.data.regs regAOut))
        (p2.time + 1) p2.queries p2.touched
      let p4 := RAMCfg.mk (primCallPC + 38) (p3.data.set regAOut (c.data.regs regAOut))
        (p3.time + 1) p3.queries p3.touched
      let p5 := RAMCfg.mk (primCallPC + 39) (p4.data.set regAdvSaveOut 0)
        (p4.time + 1) p4.queries p4.touched
      let p6 := RAMCfg.mk (primCallPC + 40) (p5.data.set regALen (bits.length - 1))
        (p5.time + 1) p5.queries p5.touched
      let p7 := RAMCfg.mk (primCallPC + 41) (p6.data.set regALen ((bits.length - 1) / w))
        (p6.time + 1) p6.queries p6.touched
      let p8 := RAMCfg.mk (primCallPC + 42) (p7.data.set regALen aw)
        (p7.time + 1) p7.queries p7.touched
      have ep0 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime c_m =
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p1 := by
        simpa [p1, hpcM] using exec_bin (spec := HybS0 w ℓ Pt + W_leaf) c_m
          (by rw [hpcM]; exact hPostPre 0 (by simp))
          (by simp [RAMBinOp.eval, hOLM, hWM]) (by unfold Fits at hF1 ⊢; omega) (by omega)
      have ep1 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p1 =
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p2 :=
        exec_const p1 (hPostPre 1 (by simp)) hFitB2p (by dsimp [p1]; omega)
      have ep2 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p2 =
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p3 :=
        exec_copy p2 (hPostPre 2 (by simp))
          (by dsimp only [p2, p1, RAMData.set]
              rw [Function.update_of_ne (by simp [regStage, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]),
                Function.update_of_ne (by simp [regOutLen, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]), hSOM])
          (by dsimp [p2, p1]; omega)
      have ep3 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p3 =
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p4 :=
        exec_copy p3 (hPostPre 3 (by simp))
          (by dsimp only [p3, p2, p1, RAMData.set]
              rw [Function.update_of_ne (by simp [regOutPtr, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]),
                Function.update_of_ne (by simp [regStage, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]),
                Function.update_of_ne (by simp [regOutLen, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]), hSOM])
          (by dsimp [p3, p2, p1]; omega)
      have ep4 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p4 =
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p5 :=
        exec_const p4 (hPostPre 4 (by simp)) (Nat.two_pow_pos w) (by dsimp [p4, p3, p2, p1]; omega)
      have ep5 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p5 =
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p6 :=
        exec_bin p5 (hPostPre 5 (by simp))
          (by simp [p5, p4, p3, p2, p1, RAMData.set, RAMBinOp.eval, regAdvSaveOut,
            Function.update_of_ne (sysReg_ne_fR _ _ _),
            Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regAOut),
            Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regOutPtr),
            Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regAOut),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutPtr),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regStage),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutLen), hOM])
          (by unfold Fits at hF1 ⊢; omega) (by dsimp [p5, p4, p3, p2, p1]; omega)
      have ep6 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p6 =
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p7 :=
        exec_bin p6 (hPostPre 6 (by simp))
          (by simp [p6, p5, p4, p3, p2, p1, RAMData.set, RAMBinOp.eval, regAdvSaveOut,
            Function.update_of_ne (sysReg_ne_fR _ _ _),
            Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regALen),
            Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regAOut),
            Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regOutPtr),
            Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regStage),
            Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regOutLen), hWM])
          (by have := Nat.div_le_self (bits.length - 1) w; unfold Fits at hF1 ⊢; omega)
          (by dsimp [p6, p5, p4, p3, p2, p1]; omega)
      have ep7 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p7 =
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p8 :=
        exec_bin p7 (hPostPre 7 (by simp))
          (by simp [p7, p6, p5, p4, p3, p2, p1, RAMData.set, RAMBinOp.eval, regAdvSaveOut,
            Function.update_of_ne (sysReg_ne_fR _ _ _),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regALen),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regAOut),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutPtr),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regStage),
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutLen), hOM, hAwDiv])
          (by unfold Fits; omega) (by dsimp [p7, p6, p5, p4, p3, p2, p1]; omega)
      have hFrP8 : ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regALen, regAdvSaveOut, regAOut, regOutPtr, regStage, regOutLen] : List _) →
          p8.data.regs rg = c_m.data.regs rg := by
        intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nAL, nSO, nAO, nOP, nSt, nOL⟩
        simp [p8, p7, p6, p5, p4, p3, p2, p1, RAMData.set,
          Function.update_of_ne nAL, Function.update_of_ne nSO, Function.update_of_ne nAO,
          Function.update_of_ne nOP, Function.update_of_ne nSt, Function.update_of_ne nOL]
      have hStP8 : p8.data.regs regStage = hubBuf2Addr w + 1 := by
        simp [p8, p7, p6, p5, p4, p3, p2, RAMData.set, regAdvSaveOut,
          Function.update_of_ne (sysReg_ne_fR _ _ _),
          Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regAOut),
          Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regOutPtr)]
      have hOPP8 : p8.data.regs regOutPtr = c.data.regs regAOut := by
        simp [p8, p7, p6, p5, p4, p3, RAMData.set, regAdvSaveOut,
          Function.update_of_ne (sysReg_ne_fR _ _ _),
          Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regAOut)]
      have hALP8 : p8.data.regs regALen = aw := by simp [p8, RAMData.set]
      have hOP8 : p8.data.regs regOne = 1 :=
        (hFrP8 regOne (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut]
          exact ⟨sysReg_ne (by decide), sysReg_ne_fR _ _ _, sysReg_ne (by decide),
            sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans hOM
      obtain ⟨p9, ep8, hpcP9, hmemP9, hqP9, htcP9, htP9, hfrP9⟩ :=
        copyWordsCode_exec (spec := HybS0 w ℓ Pt + W_leaf) (w := w) (maxTime := maxTime)
          hCWR hPostCopy p8 rfl hOP8
          (by rw [hStP8, hOPP8, hALP8]; unfold hubBuf2Addr; exact Or.inr (by omega))
          (by rw [hStP8, hALP8]; have := H.hFitBuf2End; unfold Fits at this ⊢; omega)
          (by rw [hOPP8, hALP8]; unfold Fits; omega)
          (by rw [hALP8]; dsimp [p8, p7, p6, p5, p4, p3, p2, p1]; omega)
      let c_end := RAMCfg.mk retPC p9.data (p9.time + 1) p9.queries p9.touched
      have ep9 : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime p9 =
          ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime c_end := by
        have hpcP9' : p9.pc = primCallPC + 50 := by omega
        simpa [c_end, hpcP9'] using exec_jump (spec := HybS0 w ℓ Pt + W_leaf) p9
          (by rw [hpcP9']; exact hPostJmp 0 (by simp))
          (by rw [hALP8] at htP9; dsimp [p8, p7, p6, p5, p4, p3, p2, p1] at htP9; omega)
      have hFrEnd : ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regCur, regTmp1, regTmp2, regALen, regAdvSaveOut, regAOut, regOutPtr,
            regStage, regOutLen] : List _) →
          c_end.data.regs rg = c_m.data.regs rg := by
        intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nCu, nT1, nT2, nAL, nSO, nAO, nOP, nSt, nOL⟩
        exact (hfrP9 rg nCu nT1 nT2).trans
          (hFrP8 rg (by simp [nAL, nSO, nAO, nOP, nSt, nOL]))
      have hOL_end : c_end.data.regs regOutLen = bits.length := by
        dsimp only [c_end]
        rw [hfrP9 regOutLen (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))]
        simp [p8, p7, p6, p5, p4, p3, p2, p1, RAMData.set, regAdvSaveOut,
          Function.update_of_ne (sysReg_ne_fR _ _ _),
          Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regAOut),
          Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage)]
      have hAO_end : c_end.data.regs regAOut = c.data.regs regAOut := by
        dsimp only [c_end]
        rw [hfrP9 regAOut (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))]
        simp [p8, p7, p6, p5, p4, RAMData.set, regAdvSaveOut,
          Function.update_of_ne (sysReg_ne_fR _ _ _),
          Function.update_of_ne (sysReg_ne (by decide) : regAOut ≠ regALen)]
      have hSO_end : c_end.data.regs regAdvSaveOut = 0 := by
        dsimp only [c_end]
        rw [hfrP9 regAdvSaveOut (sysReg_ne_fR _ _ _).symm (sysReg_ne_fR _ _ _).symm
          (sysReg_ne_fR _ _ _).symm]
        simp [p8, p7, p6, p5, RAMData.set, regAdvSaveOut,
          Function.update_of_ne (sysReg_ne_fR _ _ _).symm]
      have hCap0_end : c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 := by
        rw [hFrEnd (capReg 0) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut]
          exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_fR 0 _,
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩), hCapM, hCapC1]
      have hSavedEnd : ∀ rg : Fin (linkRegs rChain r_A),
          IsHubSavedReg hrChain 0 rg → rg ≠ regAdvSaveOut →
          c_end.data.regs rg = c.data.regs rg := by
        intro rg hS hNeSO
        have h1 : c_end.data.regs rg = c_m.data.regs rg :=
          hFrEnd rg fun hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hNeSO rfl
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
        exact h1.trans ((hSavedM rg hS).trans (hFrC1 rg fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact hNeSO rfl
          · exact hS (by simp)
          · exact hS (by simp)))
      have hGL_end : GlobalStateInv w c_end :=
        { hZero := (hSavedEnd regZero (isHubSavedReg_regZero hrChain 0)
            (sysReg_ne_fR _ _ _)).trans hGInv.hZero
          hOne := (hSavedEnd regOne (isHubSavedReg_regOne hrChain 0)
            (sysReg_ne_fR _ _ _)).trans hGInv.hOne
          hW := (hSavedEnd regW (isHubSavedReg_regW hrChain 0)
            (sysReg_ne_fR _ _ _)).trans hGInv.hW
          hMemFits := fun a => by
            dsimp only [c_end]
            rw [hmemP9]
            unfold copyWordsMem
            split_ifs <;> exact hMemFitsM _
          hTouched := fun a ha => by
            have ha' := htcP9 ha
            rw [hStP8, hOPP8, hALP8] at ha'
            dsimp [p8, p7, p6, p5, p4, p3, p2, p1] at ha'
            simp only [Finset.mem_union, Finset.mem_Ico] at ha'
            have hFit2 := H.hFitBuf2End
            unfold Fits at hFit2
            rcases ha' with (ham | ha1) | ha2
            · exact hTcM a ham
            · unfold hubBuf2Addr at ha1; omega
            · omega
          hCapsFit := fun cls => by
            by_cases hc0 : cls = 0
            · subst hc0; rw [hCap0_end]; have := hGInv.hCapsFit 0; unfold Fits at this ⊢; omega
            · rw [hSavedEnd (capReg cls) (isHubSavedReg_otherCap hrChain hc0) (capReg_ne_fR cls _)]
              exact hGInv.hCapsFit cls }
      refine ⟨c_end,
        ep0.trans (ep1.trans (ep2.trans (ep3.trans (ep4.trans (ep5.trans (ep6.trans
          (ep7.trans (ep8.trans ep9)))))))),
        hGL_end, rfl, hOL_end, hAO_end, hSO_end, hCap0_end, hSavedEnd,
        fun j hj => by
          dsimp only [c_end]
          rw [hmemP9, hStP8, hOPP8, hALP8]
          unfold copyWordsMem
          have hInCp : c.data.regs regAOut ≤ c.data.regs regAOut + j ∧
              c.data.regs regAOut + j < c.data.regs regAOut + aw := ⟨by omega, by omega⟩
          simp only [hInCp, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          dsimp [p8, p7, p6, p5, p4, p3, p2, p1]
          have hStep := hMemInM (j + 1) (by rw [List.length_cons]; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hStep,
        fun a hOutH hOutO => by
          dsimp only [c_end]
          rw [hmemP9, hStP8, hOPP8, hALP8]
          unfold copyWordsMem
          have hNotCp : ¬ (c.data.regs regAOut ≤ a ∧ a < c.data.regs regAOut + aw) := by omega
          simp only [hNotCp, ↓reduceIte]
          dsimp [p8, p7, p6, p5, p4, p3, p2, p1]
          exact hMemOutM a hOutH,
        by dsimp only [c_end]; rw [hqP9]; dsimp [p8, p7, p6, p5, p4, p3, p2, p1]; exact hqM,
        by rw [hALP8] at htP9; dsimp only [c_end, p8, p7, p6, p5, p4, p3, p2, p1] at htP9 ⊢; omega⟩
    classical
    let nextC := fun ans => (hPostAll ans).choose
    refine ⟨nextC, ?_, fun ans => (hPostAll ans).choose_spec.2⟩
    have hPreEq : ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime c =
        ramExec (spec := HybS0 w ℓ Pt + W_leaf) w p maxTime c₁ :=
      e0.trans (e1.trans e2)
    rw [hPreEq, hSimM, bind_assoc]
    refine bind_congr fun ansHyb => ?_
    rw [pure_bind]
    have hLiftEq : liftAns ⟨ansHyb.1, (shortAnsAt_hybAdv_inl_inl_iff pq ansHyb.1).1 ansHyb.2⟩ = ansHyb :=
      Subtype.ext rfl
    rw [← hLiftEq, (hPostAll _).choose_spec.1]

/-- PRG-mode (`CapMode.one`, `isCoin = true`) `HybMPrimEnv` on `HybS0 w ℓ Pt`. -/
private def hybMPrimEnv_coin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) :
    HybMPrimEnv (Pt := Pt) w ℓ (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne where
  isCoin := true
  simMPrim pq :=
    (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (.inr (.inl ⟨pq⟩)))) >>= fun ans =>
      pure ⟨ans.1, (shortAnsAt_hybCoin_inl_iff pq ans.1).1 ans.2⟩
  hSimQB pq K cap0 cap1 hB0 hB1 := by
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at hB0 hB1
    have hPos0 : 0 < cap0 := hB0.1.resolve_left (by simp [liftPred, clsPredOne])
    refine ⟨hPos0, fun a => ?_⟩
    let ansHyb : { x : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) //
        ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (.inl ⟨pq⟩) x } :=
      ⟨a.1, (shortAnsAt_hybCoin_inl_iff pq a.1).2 a.2⟩
    have h0 := hB0.2 ansHyb
    have h1 := hB1.2 ansHyb
    simp only [liftPred, clsPredOne, pure_bind] at h0 h1
    exact ⟨h0, h1⟩
  exec_mprim := by
    intro r_A slotWords maxTime abortPC dPC faultPC callerID primCallPC retPC
      retTargets p G_geom hMode hCaller hRetTarget H hProgCall pq rem c
      hGInv hpc hHC hCapPos hInBank hFitWQ hInBuf1 hDec hAnsFit hPreTime
    have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
    have hw1 : 1 ≤ w := by omega
    have hw0 : 0 < w := by omega
    have hPow := G_geom.pow_eq
    have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    have hFitB1 : Fits w (hubBuf1Addr w) := by have := H.hFitBuf1End; unfold Fits at this ⊢; omega
    have hFitB1p : Fits w (hubBuf1Addr w + 1) := by have := H.hFitBuf1End; unfold Fits at this ⊢; omega
    have hFitB2 : Fits w (hubBuf2Addr w) := by have := H.hFitBuf2End; unfold Fits at this ⊢; omega
    have hFitB2p : Fits w (hubBuf2Addr w + 1) := by have := H.hFitBuf2End; unfold Fits at this ⊢; omega
    set afterDPC := dPC + queryDispatchLen .one
    set qLen := c.data.regs regALen
    set nw := wordsFor w qLen
    obtain ⟨tl, hBsFalse, hDecTl⟩ := head_false_of_decode_inl_hyb hDec
    have hQLenPos : 1 ≤ qLen := by
      have := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) qLen
      rw [hBsFalse] at this; simp at this; omega
    have hTlLen : tl.length = qLen - 1 := by
      have := unpackWords_length hw0 c.data.mem (c.data.regs regAPtr) qLen
      rw [hBsFalse, List.length_cons] at this; omega
    have hNwDivEq : (qLen - 1) / w + 1 = nw := by
      conv_rhs => unfold nw; rw [show qLen = (qLen - 1) + 1 by omega, wordsFor_succ_eq hw0]
    have hWfSubLe : wordsFor w (qLen - 1) ≤ nw := wordsFor_mono w (Nat.sub_le qLen 1)
    have hAP_lt_b1 : c.data.regs regAPtr < hubBuf1Addr w := by unfold hubBuf1Addr; omega
    have hAPEnd_b1 : c.data.regs regAPtr + nw ≤ hubBuf1Addr w := by unfold hubBuf1Addr; omega
    -- Split `hybCallCode true`
    dsimp only [hybCallCode] at hProgCall
    simp only [↓reduceIte] at hProgCall
    obtain ⟨hP0123, hPostTail0⟩ := ProgAt.split_append hProgCall
    obtain ⟨hP012, hPostShl0⟩ := ProgAt.split_append hP0123
    obtain ⟨hP01, hMid0⟩ := ProgAt.split_append hP012
    obtain ⟨hPreHd, hPreShr0⟩ := ProgAt.split_append hP01
    have hPreShr : ProgAt p (primCallPC + 8) (wordShiftRight1PackCode (primCallPC + 8)) := by
      simpa [Nat.add_assoc] using hPreShr0
    have hMid : ProgAt p (primCallPC + 32)
        [ .bin .add regSrcB regSrcB regW,
          .jump (afterDPC + 45),
          .const regOutPtr (hubBuf2Addr w + 1),
          .bin .sub regOutLen regOutLen regW,
          .copy regStage regAdvSaveOut,
          .copy regAOut regAdvSaveOut,
          .const regAdvSaveOut 0,
          .const regPaused 0 ] := by
      simpa [wordShiftRight1PackCode_length, afterDPC, Nat.add_assoc] using hMid0
    have hPostShl : ProgAt p (primCallPC + 40) (wordShiftLeft1Code (primCallPC + 40)) := by
      simpa [wordShiftRight1PackCode_length, Nat.add_assoc] using hPostShl0
    have hPostTail : ProgAt p (primCallPC + 66) [ .copy regOutLen regSrcB, .jump retPC ] := by
      simpa [wordShiftRight1PackCode_length, wordShiftLeft1Code_length, Nat.add_assoc] using hPostTail0
    -- Pre-shim steps `0..7` (`c → s1 → s2 → c₁ → s4 .. s8`)
    let s1 := RAMCfg.mk (primCallPC + 1) (c.data.set regAdvSaveOut (c.data.regs regAOut))
      (c.time + 1) c.queries c.touched
    let s2 := RAMCfg.mk (primCallPC + 2) (s1.data.set (regHubWrap hrChain) 0)
      (s1.time + 1) s1.queries s1.touched
    let c₁ := RAMCfg.mk (primCallPC + 3) (s2.data.set regAOut (hubBuf2Addr w))
      (s2.time + 1) s2.queries s2.touched
    let s4 := RAMCfg.mk (primCallPC + 4) (c₁.data.set regTmp1 (hubBuf1Addr w))
      (c₁.time + 1) c₁.queries c₁.touched
    let s5 := RAMCfg.mk (primCallPC + 5) ⟨s4.data.regs, Function.update c.data.mem (hubBuf1Addr w) 0⟩
      (s4.time + 1) s4.queries (insert (hubBuf1Addr w) s4.touched)
    let s6 := RAMCfg.mk (primCallPC + 6) (s5.data.set regOutPtr (c.data.regs regAPtr))
      (s5.time + 1) s5.queries s5.touched
    let s7 := RAMCfg.mk (primCallPC + 7) (s6.data.set regOutLen qLen)
      (s6.time + 1) s6.queries s6.touched
    let s8 := RAMCfg.mk (primCallPC + 8) (s7.data.set regStage (hubBuf1Addr w + 1))
      (s7.time + 1) s7.queries s7.touched
    have e0 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime c =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime s1 := by
      simpa [s1, hpc] using exec_copy (spec := HybS0 w ℓ Pt) c
        (by rw [hpc]; exact hPreHd 0 (by simp)) rfl (by omega)
    have e1 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime s1 =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime s2 :=
      exec_const s1 (hPreHd 1 (by simp)) (Nat.two_pow_pos w) (by dsimp [s1]; omega)
    have e2 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime s2 =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime c₁ :=
      exec_const s2 (hPreHd 2 (by simp)) hFitB2 (by dsimp [s2, s1]; omega)
    have hFrC1 : ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAdvSaveOut, regHubWrap hrChain, regAOut] : List _) →
        c₁.data.regs rg = c.data.regs rg := by
      intro rg hrg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [c₁, s2, s1, RAMData.set, Function.update_of_ne hrg.2.2,
        Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]
    have hZ_c1 : c₁.data.regs regZero = 0 :=
      (hFrC1 regZero (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)).trans hGInv.hZero
    have hO_c1 : c₁.data.regs regOne = 1 :=
      (hFrC1 regOne (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)).trans hGInv.hOne
    have hW_c1 : c₁.data.regs regW = w :=
      (hFrC1 regW (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)).trans hGInv.hW
    have hAL_c1 : c₁.data.regs regALen = qLen :=
      hFrC1 regALen (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)
    have hAP_c1 : c₁.data.regs regAPtr = c.data.regs regAPtr :=
      hFrC1 regAPtr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
        exact ⟨sysReg_ne_fR _ _ _, sysReg_ne_fR _ _ _, sysReg_ne (by decide)⟩)
    have e3 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime c₁ =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime s4 :=
      exec_const c₁ (hPreHd 3 (by simp)) hFitB1 (by dsimp [c₁, s2, s1]; omega)
    have e4 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime s4 =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime s5 :=
      exec_store s4 (hPreHd 4 (by simp)) (by simp [s4, RAMData.set])
        (by simp [s4, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hZ_c1])
        (by dsimp [s4, c₁, s2, s1]; omega)
    have e5 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime s5 =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime s6 :=
      exec_copy s5 (hPreHd 5 (by simp))
        (by simp [s5, s4, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regTmp1), hAP_c1])
        (by dsimp [s5, s4, c₁, s2, s1]; omega)
    have e6 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime s6 =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime s7 :=
      exec_copy s6 (hPreHd 6 (by simp))
        (by simp [s6, s5, s4, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp1), hAL_c1])
        (by dsimp [s6, s5, s4, c₁, s2, s1]; omega)
    have e7 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime s7 =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime s8 :=
      exec_const s7 (hPreHd 7 (by simp)) hFitB1p (by dsimp [s7, s6, s5, s4, c₁, s2, s1]; omega)
    have hFr8 : ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regStage, regOutLen, regOutPtr, regTmp1] : List _) →
        s8.data.regs rg = c₁.data.regs rg := by
      intro rg hrg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nSt, nOL, nOP, nT1⟩
      simp [s8, s7, s6, s5, s4, RAMData.set, Function.update_of_ne nSt,
        Function.update_of_ne nOL, Function.update_of_ne nOP, Function.update_of_ne nT1]
    have hOP8 : s8.data.regs regOutPtr = c.data.regs regAPtr := by
      simp [s8, s7, s6, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
        Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
    have hOL8 : s8.data.regs regOutLen = qLen := by
      simp [s8, s7, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage)]
    have hSt8 : s8.data.regs regStage = hubBuf1Addr w + 1 := by simp [s8, RAMData.set]
    obtain ⟨s9, e8, hpc9, _, hSB9, hmem9, hq9, htc9, ht9, hfr9⟩ :=
      wordShiftRight1PackCode_exec (spec := HybS0 w ℓ Pt) (maxTime := maxTime) hw2 hPreShr s8 rfl
        ((hFr8 regZero (by simp [sysReg, Fin.ext_iff])).trans hZ_c1)
        ((hFr8 regOne (by simp [sysReg, Fin.ext_iff])).trans hO_c1)
        ((hFr8 regW (by simp [sysReg, Fin.ext_iff])).trans hW_c1)
        (by rw [hOL8]; exact hQLenPos)
        (by rw [hOL8]; unfold Fits at hFitWQ ⊢; omega)
        (fun j _ => by
          rw [hOP8]
          dsimp [s8, s7, s6, s5]
          by_cases hEq : c.data.regs regAPtr + j = hubBuf1Addr w
          · rw [hEq, Function.update_self]; exact Nat.two_pow_pos w
          · rw [Function.update_of_ne hEq]; exact hGInv.hMemFits _)
        (by rw [hOP8, hOL8, hSt8]; exact Or.inl (by omega))
        (by rw [hOP8, hOL8]; unfold Fits; omega)
        (by rw [hSt8, hOL8]; have := H.hFitBuf1End; unfold Fits at this ⊢; omega)
        (by rw [hOL8]; dsimp [s8, s7, s6, s5, s4, c₁, s2, s1]; omega)
    let s10 := RAMCfg.mk (primCallPC + 33) (s9.data.set regSrcB (w + (qLen - 1)))
      (s9.time + 1) s9.queries s9.touched
    let c_sh := RAMCfg.mk (afterDPC + 45) s10.data (s10.time + 1) s10.queries s10.touched
    have hW9 : s9.data.regs regW = w :=
      (hfr9 regW (by simp [sysReg, Fin.ext_iff])).trans
        ((hFr8 regW (by simp [sysReg, Fin.ext_iff])).trans hW_c1)
    have e9 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime s9 =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime s10 := by
      have hpc9' : s9.pc = primCallPC + 32 := by omega
      simpa [s10, hpc9'] using exec_bin (spec := HybS0 w ℓ Pt) s9
        (by rw [hpc9']; exact hMid 0 (by simp))
        (by simp [RAMBinOp.eval, hSB9, hOL8, hW9]; omega)
        (by unfold Fits at hFitWQ ⊢; omega)
        (by rw [hOL8] at ht9; dsimp [s8, s7, s6, s5, s4, c₁, s2, s1] at ht9; omega)
    have e10 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime s10 =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime c_sh :=
      exec_jump s10 (hMid 1 (by simp))
        (by dsimp [s10]; rw [hOL8] at ht9; dsimp [s8, s7, s6, s5, s4, c₁, s2, s1] at ht9; omega)
    have hFrSh : ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regSrcB, regTmp3, regPaused, regCur, regOutPtr, regTmp1, regTmp2,
          regStage, regOutLen] : List _) →
        c_sh.data.regs rg = c₁.data.regs rg := by
      intro rg hrg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨nSB, nT3, nPa, nCu, nOP, nT1, nT2, nSt, nOL⟩
      dsimp only [c_sh, s10, RAMData.set]
      rw [Function.update_of_ne nSB]
      exact (hfr9 rg (by simp [nSB, nT3, nPa, nCu, nOP, nT1, nT2])).trans
        (hFr8 rg (by simp [nSt, nOL, nOP, nT1]))
    have hSavedSh : ∀ rg : Fin (linkRegs rChain r_A),
        IsHubSavedReg hrChain 0 rg → c_sh.data.regs rg = c₁.data.regs rg := by
      intro rg hS
      refine hFrSh rg fun hm => hS ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hUnpS8 : unpackWords w s8.data.mem (s8.data.regs regOutPtr) (s8.data.regs regOutLen) =
        false :: tl := by
      rw [hOP8, hOL8]
      refine (unpackWords_congr w (c.data.regs regAPtr) qLen fun j hj => ?_).trans hBsFalse
      dsimp [s8, s7, s6, s5]
      exact Function.update_of_ne (by omega) _ _
    have hMemB1_0 : c_sh.data.mem (hubBuf1Addr w) = 0 := by
      dsimp only [c_sh, s10, RAMData.set]
      rw [hmem9, hSt8, writeWords_out _ _ _ (hubBuf1Addr w) (Or.inl (by omega))]
      dsimp [s8, s7, s6, s5]
      exact Function.update_self (hubBuf1Addr w) 0 c.data.mem
    have hDecSh : BitCodec.decode (α := (HybS0 w ℓ Pt).Domain)
        (unpackWords w c_sh.data.mem (hubBuf1Addr w) (w + (qLen - 1))) =
        some (.inl ⟨pq⟩, rem) := by
      rw [unpackWords_zero_word_cons hw0 c_sh.data.mem (hubBuf1Addr w) (qLen - 1) hMemB1_0]
      have hUnpTl : unpackWords w c_sh.data.mem (hubBuf1Addr w + 1) (qLen - 1) = tl := by
        dsimp only [c_sh, s10, RAMData.set]
        rw [hmem9, hSt8, hUnpS8, ← hTlLen]
        exact unpackWords_writeWords_packBits hw0 _ (hubBuf1Addr w + 1) tl
      rw [hUnpTl, decode_hybCoin_zero_word hw1 tl, hDecTl]
      rfl
    have hMemFitsSh : ∀ a, c_sh.data.mem a < 2 ^ w := by
      intro a
      dsimp only [c_sh, s10, RAMData.set]
      rw [hmem9]
      refine writeWords_packBits_lt (fun x => ?_) _ _ a
      dsimp [s8, s7, s6, s5]
      by_cases hx : x = hubBuf1Addr w
      · rw [hx, Function.update_self]; exact Nat.two_pow_pos w
      · rw [Function.update_of_ne hx]; exact hGInv.hMemFits x
    have hMemOutSh : ∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
        c_sh.data.mem a = c₁.data.mem a := by
      intro a ha
      dsimp only [c_sh, s10, RAMData.set]
      rw [hmem9, hSt8, writeWords_out _ _ _ a]
      · dsimp [s8, s7, s6, s5, c₁, s2, s1]
        exact Function.update_of_ne (by have := H.hBufDisj; omega) _ _
      · rw [packBits_length hw0, hUnpS8, List.drop_succ_cons, List.drop_zero, hTlLen]
        have := H.hBufDisj; omega
    have hTcSh : c_sh.touched ⊆ insert (c₁.data.regs regAPtr) c₁.touched ∪
        Finset.Ico (c₁.data.regs regAPtr)
          (c₁.data.regs regAPtr + wordsFor w (c₁.data.regs regALen)) ∪
        Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w) := by
      intro x hx
      have hx' := htc9 hx
      rw [hOP8, hOL8, hSt8] at hx'
      dsimp [s8, s7, s6, s5, s4, c₁, s2, s1] at hx'
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx' ⊢
      have := H.hBufDisj
      rcases hx' with ((rfl | hx0) | hx1) | hx2
      · exact Or.inr ⟨le_rfl, by omega⟩
      · exact Or.inl (Or.inl (Or.inr hx0))
      · exact Or.inl (Or.inr (by rw [hAP_c1, hAL_c1]; exact hx1))
      · exact Or.inr ⟨by omega, by omega⟩
    have hTimeSh : c_sh.time ≤ c.time + 13 + 11 * nw := by
      rw [hOL8] at ht9
      dsimp [c_sh, s10, s8, s7, s6, s5, s4, c₁, s2, s1] at ht9 ⊢
      omega
    have hWfWQ : wordsFor w (w + (qLen - 1)) = 1 + wordsFor w (qLen - 1) :=
      wordsFor_add_w hw0 (qLen - 1)
    obtain ⟨nextM, hSimM, hPropsM⟩ :=
      hybHubMid_exec (spec_out := HybS0 w ℓ Pt) (ansOut := hybS0CapBudget w ℓ)
        hMode hCaller H (q_hyb := .inl ⟨pq⟩) (rem := rem) (by decide) rfl
        c₁ c_sh (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10)))))))
        hZ_c1 hO_c1
        ((hFrC1 (regHubCaller hrChain) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap,
            regHubCaller]
          exact ⟨fun h => absurd (fR_injective h) (by decide),
            fun h => absurd (fR_injective h) (by decide),
            (sysReg_ne_fR _ _ _).symm⟩)).trans hHC)
        (by simp [c₁, RAMData.set])
        (by rw [hAP_c1]; exact hAP_lt_b1)
        (by rw [hAP_c1, hAL_c1]; exact hAPEnd_b1)
        (fun a ha => hGInv.hTouched a ha)
        (by rw [hFrC1 (capReg 0) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
              exact ⟨capReg_ne_fR 0 _, capReg_ne_fR 0 _,
                capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)]
            exact hCapPos)
        (by rw [hFrC1 (capReg 0) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
              exact ⟨capReg_ne_fR 0 _, capReg_ne_fR 0 _,
                capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)]
            exact hGInv.hCapsFit 0)
        rfl
        (by rw [hFrSh (regHubWrap hrChain) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regHubWrap]
              exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
                (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
                (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
                (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
                (sysReg_ne_fR _ _ _).symm⟩)]
            dsimp only [c₁, s2, RAMData.set, regHubWrap]
            rw [Function.update_of_ne (sysReg_ne_fR _ _ _).symm, Function.update_self])
        (by simp [c_sh, s10, RAMData.set])
        (hFrSh regAOut (by simp [sysReg, Fin.ext_iff]))
        ((hSavedSh regZero (isHubSavedReg_regZero hrChain 0)).trans hZ_c1)
        ((hSavedSh regOne (isHubSavedReg_regOne hrChain 0)).trans hO_c1)
        (hFrSh (capReg 0) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩))
        hSavedSh (by unfold Fits at hFitWQ ⊢; omega) (by rw [hWfWQ]; omega)
        hMemFitsSh hMemOutSh hDecSh (by dsimp [c_sh, s10]; rw [hq9]) hTcSh
        (by rw [hWfWQ]; omega)
        (fun ansHyb => by
          dsimp only
          have hSh : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq ansHyb.1 :=
            (shortAnsAt_hybCoin_inl_iff pq ansHyb.1).1 ansHyb.2
          obtain ⟨hF1, hFB, _, hAT⟩ := hAnsFit ansHyb.1 hSh
          set rawAns := BitCodec.encode (⟨pq, ansHyb.1⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')
          have hCallerEq : BitCodec.encode (⟨.inl pq, ansHyb.1⟩ :
              Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q') =
            false :: rawAns := rfl
          have hRawPackLe : (packBits w rawAns).length ≤ (packBits w (false :: rawAns)).length := by
            rw [packBits_length hw0, packBits_length hw0, List.length_cons]
            exact wordsFor_mono w (Nat.le_succ _)
          rw [encode_hybCoin_sigma_inl hw1 pq ansHyb.1, List.length_append, List.length_replicate,
            packBits_replicate_false_append hw0, List.length_cons, hWfWQ]
          change Fits w (w + rawAns.length) ∧
            (packBits w rawAns).length + 1 ≤ bankSz w ∧
            c_sh.time + 20 + 2 * (callerID + 1) + (1 + wordsFor w (qLen - 1)) +
              ((packBits w rawAns).length + 1) ≤ maxTime
          rw [hCallerEq, List.length_cons] at hF1
          rw [hCallerEq] at hFB hAT
          exact ⟨by unfold Fits at hF1 ⊢; omega, by omega, by omega⟩)
    -- Post-shim from `nextM` at `primCallPC + 34` to `retPC`
    let liftAns : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) //
          ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (.inl ⟨pq⟩) a } :=
      fun ans => ⟨ans.1, (shortAnsAt_hybCoin_inl_iff pq ans.1).2 ans.2⟩
    have hPostAll : ∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ :
          Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
        ∃ c_end : RAMCfg (linkRegs rChain r_A),
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime (nextM (liftAns ans)) =
            ramExec (spec := HybS0 w ℓ Pt) w p maxTime c_end ∧
          GlobalStateInv w c_end ∧
          c_end.pc = retPC ∧
          c_end.data.regs regOutLen = bits.length ∧
          c_end.data.regs regAOut = c.data.regs regAOut ∧
          c_end.data.regs regAdvSaveOut = 0 ∧
          c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
          (∀ rg : Fin (linkRegs rChain r_A),
            IsHubSavedReg hrChain 0 rg → rg ≠ regAdvSaveOut →
            c_end.data.regs rg = c.data.regs rg) ∧
          (∀ j (hj : j < (packBits w bits).length),
            c_end.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
          (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
            (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
            c_end.data.mem a = c.data.mem a) ∧
          c_end.queries = c.queries + 1 ∧
          c_end.time ≤ c.time + 62 + 2 * (callerID + 1) + 12 * nw +
            12 * (packBits w bits).length := by
      intro ans
      dsimp only
      obtain ⟨hF1, hFB, hOutB, hAT⟩ := hAnsFit ans.1 ans.2
      set rawAns := BitCodec.encode (⟨pq, ans.1⟩ :
        Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')
      set bits := BitCodec.encode (⟨.inl pq, ans.1⟩ :
        Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      have hBitsEq : bits = false :: rawAns := rfl
      set aw := (packBits w bits).length
      have hAwDiv : rawAns.length / w + 1 = aw := by
        dsimp [aw]; rw [hBitsEq, packBits_length hw0, List.length_cons, wordsFor_succ_eq hw0]
      have hRawWfLe : wordsFor w rawAns.length ≤ aw := by
        dsimp [aw]; rw [hBitsEq, packBits_length hw0, List.length_cons]
        exact wordsFor_mono w (Nat.le_succ _)
      obtain ⟨hpcM, hOLM, hCapM, hSavedM, hMemInM, hMemOutM, hMemFitsM, hqM, hTcM, htM⟩ :=
        hPropsM (liftAns ans)
      rw [hRetTarget] at hpcM
      rw [encode_hybCoin_sigma_inl hw1 pq ans.1, List.length_append, List.length_replicate] at hOLM
      rw [encode_hybCoin_sigma_inl hw1 pq ans.1, packBits_replicate_false_append hw0] at hMemInM htM
      rw [List.length_cons, hWfWQ] at htM
      change (nextM (liftAns ans)).data.regs regOutLen = w + rawAns.length at hOLM
      change ∀ j (hj : j < (0 :: packBits w rawAns).length),
        (nextM (liftAns ans)).data.mem (hubBuf2Addr w + j) = (0 :: packBits w rawAns)[j] at hMemInM
      change (nextM (liftAns ans)).time ≤ c_sh.time + 18 + 2 * (callerID + 1) +
        (1 + wordsFor w (qLen - 1)) + ((packBits w rawAns).length + 1) at htM
      set c_m := nextM (liftAns ans)
      have hZM : c_m.data.regs regZero = 0 :=
        (hSavedM regZero (isHubSavedReg_regZero hrChain 0)).trans hZ_c1
      have hOM : c_m.data.regs regOne = 1 :=
        (hSavedM regOne (isHubSavedReg_regOne hrChain 0)).trans hO_c1
      have hWM : c_m.data.regs regW = w :=
        (hSavedM regW (isHubSavedReg_regW hrChain 0)).trans hW_c1
      have hSOM : c_m.data.regs regAdvSaveOut = c.data.regs regAOut := by
        rw [hSavedM regAdvSaveOut (isHubSavedReg_fR hrChain 0 ⟨3, by decide⟩ (by decide) (by decide))]
        dsimp only [c₁, s2, s1, RAMData.set, regAdvSaveOut, regHubWrap]
        rw [Function.update_of_ne (sysReg_ne_fR _ _ _).symm,
          Function.update_of_ne (fun h => absurd (fR_injective h) (by decide)),
          Function.update_self]
      have hCapC1 : c₁.data.regs (capReg 0) = c.data.regs (capReg 0) :=
        hFrC1 (capReg 0) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut, regHubWrap]
          exact ⟨capReg_ne_fR 0 _, capReg_ne_fR 0 _,
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)
      have hRawPackLe : (packBits w rawAns).length ≤ aw := by
        rw [packBits_length hw0]; exact hRawWfLe
      have htM' : c_m.time ≤ c.time + 33 + 2 * (callerID + 1) + 12 * nw + aw := by
        dsimp [aw] at *; omega
      let p1 := RAMCfg.mk (primCallPC + 35) (c_m.data.set regOutPtr (hubBuf2Addr w + 1))
        (c_m.time + 1) c_m.queries c_m.touched
      let p2 := RAMCfg.mk (primCallPC + 36) (p1.data.set regOutLen rawAns.length)
        (p1.time + 1) p1.queries p1.touched
      let p3 := RAMCfg.mk (primCallPC + 37) (p2.data.set regStage (c.data.regs regAOut))
        (p2.time + 1) p2.queries p2.touched
      let p4 := RAMCfg.mk (primCallPC + 38) (p3.data.set regAOut (c.data.regs regAOut))
        (p3.time + 1) p3.queries p3.touched
      let p5 := RAMCfg.mk (primCallPC + 39) (p4.data.set regAdvSaveOut 0)
        (p4.time + 1) p4.queries p4.touched
      let p6 := RAMCfg.mk (primCallPC + 40) (p5.data.set regPaused 0)
        (p5.time + 1) p5.queries p5.touched
      have ep0 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime c_m =
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime p1 := by
        simpa [p1, hpcM] using exec_const (spec := HybS0 w ℓ Pt) c_m
          (by rw [hpcM]; exact hMid 2 (by simp)) hFitB2p (by omega)
      have ep1 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime p1 =
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime p2 :=
        exec_bin p1 (hMid 3 (by simp))
          (by simp [p1, RAMData.set, RAMBinOp.eval,
            Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regOutPtr),
            Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regOutPtr), hOLM, hWM])
          (by rw [hBitsEq, List.length_cons] at hF1; unfold Fits at hF1 ⊢; omega)
          (by dsimp [p1]; omega)
      have ep2 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime p2 =
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime p3 :=
        exec_copy p2 (hMid 4 (by simp))
          (by dsimp only [p2, p1, RAMData.set]
              rw [Function.update_of_ne (by simp [regOutLen, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]),
                Function.update_of_ne (by simp [regOutPtr, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]), hSOM])
          (by dsimp [p2, p1]; omega)
      have ep3 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime p3 =
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime p4 :=
        exec_copy p3 (hMid 5 (by simp))
          (by dsimp only [p3, p2, p1, RAMData.set]
              rw [Function.update_of_ne (by simp [regStage, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]),
                Function.update_of_ne (by simp [regOutLen, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]),
                Function.update_of_ne (by simp [regOutPtr, regAdvSaveOut, (sysReg_ne_fR _ _ _).symm]), hSOM])
          (by dsimp [p3, p2, p1]; omega)
      have ep4 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime p4 =
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime p5 :=
        exec_const p4 (hMid 6 (by simp)) (Nat.two_pow_pos w) (by dsimp [p4, p3, p2, p1]; omega)
      have ep5 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime p5 =
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime p6 :=
        exec_const p5 (hMid 7 (by simp)) (Nat.two_pow_pos w) (by dsimp [p5, p4, p3, p2, p1]; omega)
      have hFrP6 : ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regPaused, regAdvSaveOut, regAOut, regStage, regOutLen, regOutPtr] : List _) →
          p6.data.regs rg = c_m.data.regs rg := by
        intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nPa, nSO, nAO, nSt, nOL, nOP⟩
        simp [p6, p5, p4, p3, p2, p1, RAMData.set,
          Function.update_of_ne nPa, Function.update_of_ne nSO, Function.update_of_ne nAO,
          Function.update_of_ne nSt, Function.update_of_ne nOL, Function.update_of_ne nOP]
      have hOPP6 : p6.data.regs regOutPtr = hubBuf2Addr w + 1 := by
        simp [p6, p5, p4, p3, p2, p1, RAMData.set, regAdvSaveOut,
          Function.update_of_ne (sysReg_ne_fR _ _ _),
          Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regPaused),
          Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regAOut),
          Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regStage),
          Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regOutLen)]
      have hOLP6 : p6.data.regs regOutLen = rawAns.length := by
        simp [p6, p5, p4, p3, p2, RAMData.set, regAdvSaveOut,
          Function.update_of_ne (sysReg_ne_fR _ _ _),
          Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regPaused),
          Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regAOut),
          Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regStage)]
      have hStP6 : p6.data.regs regStage = c.data.regs regAOut := by
        simp [p6, p5, p4, p3, RAMData.set, regAdvSaveOut,
          Function.update_of_ne (sysReg_ne_fR _ _ _),
          Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regPaused),
          Function.update_of_ne (sysReg_ne (by decide) : regStage ≠ regAOut)]
      obtain ⟨p7, ep6, hpcP7, _, hSBP7, hmemP7, hqP7, htcP7, htP7, hfrP7⟩ :=
        wordShiftLeft1Code_exec (spec := HybS0 w ℓ Pt) (maxTime := maxTime) hw2 hPostShl false p6 rfl
          ((hFrP6 regZero (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut]
            exact ⟨sysReg_ne (by decide), sysReg_ne_fR _ _ _, sysReg_ne (by decide),
              sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans hZM)
          ((hFrP6 regOne (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut]
            exact ⟨sysReg_ne (by decide), sysReg_ne_fR _ _ _, sysReg_ne (by decide),
              sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans hOM)
          ((hFrP6 regW (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut]
            exact ⟨sysReg_ne (by decide), sysReg_ne_fR _ _ _, sysReg_ne (by decide),
              sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans hWM)
          (by simp [p6, RAMData.set])
          (by rw [hOLP6]; rw [hBitsEq, List.length_cons] at hF1; unfold Fits at hF1 ⊢; omega)
          (fun _ _ => hMemFitsM _)
          (by rw [hOPP6, hOLP6, hStP6]; unfold hubBuf2Addr; exact Or.inr (by omega))
          (by rw [hOPP6, hOLP6]; have := H.hFitBuf2End; unfold Fits at this ⊢; omega)
          (by rw [hStP6, hOLP6]; unfold Fits; omega)
          (by rw [hOLP6]; dsimp [p6, p5, p4, p3, p2, p1]; omega)
      have hUnpP6 : unpackWords w p6.data.mem (p6.data.regs regOutPtr) (p6.data.regs regOutLen) =
          rawAns := by
        rw [hOPP6, hOLP6]
        have hEqW := unpackWords_eq_of_shift hw0 p6.data.mem
          (writeWords (fun _ => 0) 0 (packBits w rawAns)) (hubBuf2Addr w + 1) 0 rawAns.length
          fun j hj => by
            rw [writeWords_in _ 0 _ j (by rw [packBits_length hw0]; exact hj)]
            dsimp [p6, p5, p4, p3, p2, p1]
            have hStep := hMemInM (j + 1) (by rw [List.length_cons, packBits_length hw0]; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hStep
        exact hEqW.trans (unpackWords_writeWords_packBits hw0 _ 0 rawAns)
      let p8 := RAMCfg.mk (primCallPC + 67) (p7.data.set regOutLen bits.length)
        (p7.time + 1) p7.queries p7.touched
      let c_end := RAMCfg.mk retPC p8.data (p8.time + 1) p8.queries p8.touched
      have hSBP7' : p7.data.regs regSrcB = bits.length := by
        rw [hSBP7, hOLP6, hBitsEq, List.length_cons]
      have ep7 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime p7 =
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime p8 := by
        have hpcP7' : p7.pc = primCallPC + 66 := by omega
        simpa [p8, hpcP7'] using exec_copy (spec := HybS0 w ℓ Pt) p7
          (by rw [hpcP7']; exact hPostTail 0 (by simp)) hSBP7'
          (by rw [hOLP6] at htP7; dsimp [p6, p5, p4, p3, p2, p1] at htP7; omega)
      have ep8 : ramExec (spec := HybS0 w ℓ Pt) w p maxTime p8 =
          ramExec (spec := HybS0 w ℓ Pt) w p maxTime c_end :=
        exec_jump p8 (hPostTail 1 (by simp))
          (by dsimp [p8]; rw [hOLP6] at htP7; dsimp [p6, p5, p4, p3, p2, p1] at htP7; omega)
      have hFrEnd : ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regOutLen, regTmp3, regSrcB, regCur, regOutPtr, regPaused, regTmp1, regTmp2,
            regAdvSaveOut, regAOut, regStage] : List _) →
          c_end.data.regs rg = c_m.data.regs rg := by
        intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nOL, nT3, nSB, nCu, nOP, nPa, nT1, nT2, nSO, nAO, nSt⟩
        dsimp only [c_end, p8, RAMData.set]
        rw [Function.update_of_ne nOL]
        exact (hfrP7 rg (by simp [nT3, nSB, nCu, nOP, nPa, nT1, nT2])).trans
          (hFrP6 rg (by simp [nPa, nSO, nAO, nSt, nOL, nOP]))
      have hAO_end : c_end.data.regs regAOut = c.data.regs regAOut := by
        dsimp only [c_end, p8, RAMData.set]
        rw [Function.update_of_ne (sysReg_ne (by decide) : regAOut ≠ regOutLen),
          hfrP7 regAOut (by simp [sysReg, Fin.ext_iff])]
        simp [p6, p5, p4, RAMData.set, regAdvSaveOut,
          Function.update_of_ne (sysReg_ne_fR _ _ _),
          Function.update_of_ne (sysReg_ne (by decide) : regAOut ≠ regPaused)]
      have hSO_end : c_end.data.regs regAdvSaveOut = 0 := by
        dsimp only [c_end, p8, RAMData.set, regAdvSaveOut]
        rw [Function.update_of_ne (sysReg_ne_fR _ _ _).symm]
        rw [hfrP7 (fR ⟨3, by decide⟩) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
              (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
              (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
              (sysReg_ne_fR _ _ _).symm⟩)]
        simp [p6, p5, RAMData.set, regAdvSaveOut, Function.update_of_ne (sysReg_ne_fR _ _ _).symm]
      have hCap0_end : c_end.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 := by
        rw [hFrEnd (capReg 0) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, regAdvSaveOut]
          exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_fR 0 _,
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩), hCapM, hCapC1]
      have hSavedEnd : ∀ rg : Fin (linkRegs rChain r_A),
          IsHubSavedReg hrChain 0 rg → rg ≠ regAdvSaveOut →
          c_end.data.regs rg = c.data.regs rg := by
        intro rg hS hNeSO
        have h1 : c_end.data.regs rg = c_m.data.regs rg :=
          hFrEnd rg fun hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hS (by simp)
            · exact hNeSO rfl
            · exact hS (by simp)
            · exact hS (by simp)
        exact h1.trans ((hSavedM rg hS).trans (hFrC1 rg fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact hNeSO rfl
          · exact hS (by simp)
          · exact hS (by simp)))
      have hMemEndEq : c_end.data.mem = writeWords c_m.data.mem (c.data.regs regAOut) (packBits w bits) := by
        dsimp only [c_end, p8, RAMData.set]
        rw [hmemP7, hStP6, hUnpP6]
        rfl
      have hGL_end : GlobalStateInv w c_end :=
        { hZero := (hSavedEnd regZero (isHubSavedReg_regZero hrChain 0)
            (sysReg_ne_fR _ _ _)).trans hGInv.hZero
          hOne := (hSavedEnd regOne (isHubSavedReg_regOne hrChain 0)
            (sysReg_ne_fR _ _ _)).trans hGInv.hOne
          hW := (hSavedEnd regW (isHubSavedReg_regW hrChain 0)
            (sysReg_ne_fR _ _ _)).trans hGInv.hW
          hMemFits := fun a => by rw [hMemEndEq]; exact writeWords_packBits_lt hMemFitsM _ _ a
          hTouched := fun a ha => by
            have ha' := htcP7 ha
            rw [hOPP6, hOLP6, hStP6] at ha'
            dsimp [p6, p5, p4, p3, p2, p1] at ha'
            simp only [Finset.mem_union, Finset.mem_Ico] at ha'
            have hFit2 := H.hFitBuf2End
            unfold Fits at hFit2
            rcases ha' with (ham | ha1) | ha2
            · exact hTcM a ham
            · unfold hubBuf2Addr at ha1; omega
            · omega
          hCapsFit := fun cls => by
            by_cases hc0 : cls = 0
            · subst hc0; rw [hCap0_end]; have := hGInv.hCapsFit 0; unfold Fits at this ⊢; omega
            · rw [hSavedEnd (capReg cls) (isHubSavedReg_otherCap hrChain hc0) (capReg_ne_fR cls _)]
              exact hGInv.hCapsFit cls }
      refine ⟨c_end,
        ep0.trans (ep1.trans (ep2.trans (ep3.trans (ep4.trans (ep5.trans (ep6.trans (ep7.trans ep8))))))),
        hGL_end, rfl, by simp [c_end, p8, RAMData.set], hAO_end, hSO_end, hCap0_end, hSavedEnd,
        fun j hj => by rw [hMemEndEq]; exact writeWords_in _ _ _ j hj,
        fun a hOutH hOutO => by
          rw [hMemEndEq, writeWords_out _ _ _ a hOutO]; exact hMemOutM a hOutH,
        by dsimp only [c_end, p8]; rw [hqP7]; dsimp [p6, p5, p4, p3, p2, p1]; exact hqM,
        by rw [hOLP6] at htP7; dsimp only [c_end, p8, p6, p5, p4, p3, p2, p1] at htP7 ⊢; omega⟩
    classical
    let nextC := fun ans => (hPostAll ans).choose
    refine ⟨nextC, ?_, fun ans => (hPostAll ans).choose_spec.2⟩
    have hPreEq : ramExec (spec := HybS0 w ℓ Pt) w p maxTime c =
        ramExec (spec := HybS0 w ℓ Pt) w p maxTime c₁ :=
      e0.trans (e1.trans e2)
    rw [hPreEq, hSimM, bind_assoc]
    refine bind_congr fun ansHyb => ?_
    rw [pure_bind]
    have hLiftEq : liftAns ⟨ansHyb.1, (shortAnsAt_hybCoin_inl_iff pq ansHyb.1).1 ansHyb.2⟩ = ansHyb :=
      Subtype.ext rfl
    rw [← hLiftEq, (hPostAll _).choose_spec.1]

end HybCallShim

/-! ## §2B.2. Hybrid Stage-2 `SubSkel`/`AdvSub` & Dynamic Stage-1 `TopPrologue` -/

section HybStage2AndPrologue

/-! ### Hybrid Stage-2 Canonical Cost (`hybPrimQueryGlue = 580`) & `HybS0` Lifting -/

private theorem hybReadyEx {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A} {snap₁ : RAMSnapshot r_A}
    (hReady : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ snap₁) :
    ∃ B₂ : ℕ, ∃ T₂ ≤ T_exec, ∃ c₂ ≤ c_exec, ∃ W₂ ≤ W_mp,
      T₂ + c₂ * hybPrimQueryGlue + 12 * W₂ = B₂ ∧
      RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] ∧
      RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
        (fun s => ∀ a ∈ s, a < 4 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        snap₁ [] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (fun rawLen bs =>
          match bs with
          | false :: _ => True
          | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
        p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [] := by
  obtain ⟨_, T₂, hT₂, c₂, hc₂, W₂, hW₂, _, hWords₂, hHalts₂, hCanon₂⟩ := hReady.2.2
  exact ⟨T₂ + c₂ * hybPrimQueryGlue + 12 * W₂, T₂, hT₂, c₂, hc₂, W₂, hW₂, rfl,
    hWords₂, hHalts₂, hCanon₂⟩

open Classical in
noncomputable def hybStage2MinCost {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A}
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) : ℕ :=
  match o.2 with
  | none => 0
  | some ⟨_, hReady⟩ => Nat.find (hybReadyEx hReady)

noncomputable def hybStage2SubTimeBudget {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp : ℕ} (n_sess nAns : ℕ)
    {p₂ : RAMProgram r_A}
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) : ℕ :=
  hybStage2MinCost o + q_sm * (hybPrimQueryGlue + stage2SessExtraGlue n_sess nAns) + 11

open Classical in
private theorem hybStage2MinCost_le_of_witness {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A} {ctx : PrefixCtx} {snap₁ : RAMSnapshot r_A}
    (hReady : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ snap₁)
    {T₂ c₂ W₂ : ℕ} (hT₂ : T₂ ≤ T_exec) (hc₂ : c₂ ≤ c_exec) (hW₂ : W₂ ≤ W_mp)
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
      p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ []) :
    hybStage2MinCost (ctx, some ⟨snap₁, hReady⟩) ≤
      T₂ + c₂ * hybPrimQueryGlue + 12 * W₂ :=
  Nat.find_min' (hybReadyEx hReady)
    ⟨T₂, hT₂, c₂, hc₂, W₂, hW₂, rfl, hWords₂, hHalts₂, hCanon₂⟩

private theorem ramRunHaltsTimedWords_post_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₁ post₂ : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop}
    (hImp : ∀ out snap t q wa, post₁ out snap t q wa → post₂ out snap t q wa) :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      ramRunHaltsTimedWords spec w p T Q S ansB memOK post₁ fuel wAcc c →
      ramRunHaltsTimedWords spec w p T Q S ansB memOK post₂ fuel wAcc c
  | 0, _, _, hf => False.elim hf
  | _ + 1, _, _, ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have h := h6 st hst
        cases st with
        | fault => exact h
        | next _ => exact ramRunHaltsTimedWords_post_mono hImp h
        | halt _ _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hImp _ _ _ _ _ h.2.2.2.2⟩⟩

private theorem ramRunHaltsTimedWords_post_and {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₁ post₂ : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel wAcc : ℕ} {c : RAMCfg r},
      ramRunHaltsTimedWords spec w p T Q S ansB memOK post₁ fuel wAcc c →
      ramRunHaltsTimedWords spec w p T Q S ansB memOK post₂ fuel wAcc c →
      ramRunHaltsTimedWords spec w p T Q S ansB memOK
        (fun o s t q wa => post₁ o s t q wa ∧ post₂ o s t q wa) fuel wAcc c
  | 0, _, _, hf, _ => False.elim hf
  | _ + 1, _, _, ⟨h1, h2, h3, h4, h5, h6⟩, ⟨_, _, _, _, _, k6⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have ha := h6 st hst
        have hb := k6 st hst
        cases st with
        | fault => exact ha
        | next _ => exact ramRunHaltsTimedWords_post_and ha hb
        | halt _ _ => exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, hb.2.2.2.2⟩⟩

private theorem ramPhaseHaltsTimedWords_with_hybReady {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    {p₁ p₂ : RAMProgram r_A}
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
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
      (RAMSnapshot.empty r_A) [])
    (hQBs : ∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref) :
    RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ hReady : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ snap₁,
          (t₁ + q₁ * hybPrimQueryGlue + 12 * w₁) +
            hybStage2MinCost (witZeroPrefixCtx, some ⟨snap₁, hReady⟩) ≤
            T_exec + c_exec * hybPrimQueryGlue + 12 * W_mp)
      (RAMSnapshot.empty r_A) [] := by
  obtain ⟨c₀, hLoad₀, hR₁⟩ := hHalts₁
  obtain ⟨c₁, hLoad₁, hRR⟩ := ramPhaseHaltsTimedWords_with_ready ⟨c₀, hLoad₀, hR₁⟩ hQBs
  rw [hLoad₀, Option.some.injEq] at hLoad₁; subst hLoad₁
  refine ⟨c₀, hLoad₀, ramRunHaltsTimedWords_post_mono (fun out snap₁ t₁ q₁ w₁ hBoth => ?_)
    (ramRunHaltsTimedWords_post_and hR₁ hRR)⟩
  obtain ⟨⟨hDecCtx, T₂, c₂, W₂, ht, hq, hw, hW₂, hH₂, hC₂⟩, ⟨_, hReady, _⟩⟩ := hBoth
  have hMinLe := hybStage2MinCost_le_of_witness (ctx := witZeroPrefixCtx) hReady
    (by omega) (by omega) (by omega) hW₂ hH₂ hC₂
  have hMulQ : q₁ * hybPrimQueryGlue + c₂ * hybPrimQueryGlue ≤ c_exec * hybPrimQueryGlue := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hq
  exact ⟨hDecCtx, hReady, by omega⟩

/-- Embed Stage-2 `OracleComp` over `MPrimGA ℓ Pt + SessGA ℓ` into `HybS0 w ℓ Pt + SessGA ℓ`
by tagging every `MPrimGA` query into the left summand `.inl ⟨pq⟩` (`HybBase (w - 1) ℓ Pt`). -/
@[expose] def liftMPrimToHybS0 (w ℓ : ℕ) {Pt : Type} {α : Type} :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α →
    OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) α :=
  OracleComp.construct
    (C := fun _ => OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) α)
    (fun a => pure a)
    (fun q _ rec =>
      match q with
      | .inl u => liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inl u)) >>= rec
      | .inr (.inl pq) =>
          liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ))
            (.inr (.inl (.inl ⟨pq⟩)))) >>= rec
      | .inr (.inr sq) =>
          liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ))
            (.inr (.inr sq))) >>= rec)

private theorem allGameQueriesShortAt_liftMPrimToHybS0 {w ℓ nAns n_sess : ℕ} {Pt : Type}
    [BitCodec Pt] {α : Type} (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (h : AllGameQueriesShortAt (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns) n_sess X) :
    AllGameQueriesShortAt (HybS0 w ℓ Pt) (SessGA ℓ) (hybS0CapBudget w ℓ) (fun _ => nAns) n_sess
      (liftMPrimToHybS0 w ℓ X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · exact fun r => ih r (h r)
      · exact fun r hr => ih r (h r ((shortAnsAt_hybCoin_inl_iff pq r).1 hr))
      · exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩

private theorem foldSub_liftMPrimToHybS0 {w ℓ nAns : ℕ} {Pt : Type} [BitCodec Pt]
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {σ β : Type}
    (simAmb : (q : (HybS0 w ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (HybS0 w ℓ Pt).Range q // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) q a })
    (simMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    (hSim : ∀ pq, simMP pq = (fun ans => ⟨ans.1, (shortAnsAt_hybCoin_inl_iff pq ans.1).1 ans.2⟩) <$>
      simAmb (.inl ⟨pq⟩))
    (stepGame : (sq : (SessGA ℓ).Domain) → σ →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) (fun _ => nAns) sq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool) (st : σ) :
    foldSub simAmb stepGame K_halt
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
          (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns))) (liftMPrimToHybS0 w ℓ X)) st =
      foldSub simMP stepGame K_halt
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) X) st := by
  induction X using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · change ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u))) >>= _) =
          ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u))) >>= _)
        exact bind_congr fun r => ih r st
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
          pure_bind, foldSub_bind]
        change (simAmb (.inl ⟨pq⟩) >>= _) = (simMP pq >>= _)
        rw [hSim pq, map_eq_bind_pure_comp, bind_assoc]
        refine bind_congr fun ans => ?_
        simp only [Function.comp_apply, pure_bind]
        exact ih ans.1 st
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
          pure_bind, foldSub_bind]
        exact congrArg (stepGame sq st) (funext fun ans => funext fun st' => ih ans.1 st')

theorem simPrimAdv_hybImpl_liftMPrimToHybS0 {w ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ)) (liftMPrimToHybS0 w ℓ X) =
      simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, simPrimAdv, simMPrimAdv]
        exact bind_congr ih
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, simMPrimAdv]
        rcases pq with pq₀ | spq <;> exact bind_congr ih
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, simPrimAdv, simMPrimAdv]
        exact bind_congr ih

/-! ### Shared Low-Level RAM & Dispatch Helpers for Hybrid Stage-2 & Prologue -/

theorem fits_w_add_of_wf_le {w T n : ℕ} (hw0 : 0 < w)
    (hMul : T * (w + 1) + w < 2 ^ w) (hWf : wordsFor w n ≤ T) :
    Fits w (w + n) := by
  have h1 := self_le_mul_wordsFor hw0 n
  have h2 : w * wordsFor w n ≤ w * T := Nat.mul_le_mul_left w hWf
  have h3 : w * T ≤ T * (w + 1) := by rw [Nat.mul_comm w T]; exact Nat.mul_le_mul_left T (by omega)
  unfold Fits; omega

private theorem packBits_inl_length_pos_hyb {Pt : Type} [BitCodec Pt] {w ℓ : ℕ} (hw0 : 0 < w)
    (pq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range pq) :
    0 < (packBits w (BitCodec.encode (⟨.inl pq, a⟩ :
      Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length := by
  rw [packBits_length hw0]
  change 0 < wordsFor w (false :: BitCodec.encode (⟨pq, a⟩ : Σ q', (MPrimGA ℓ Pt).Range q')).length
  unfold wordsFor
  simp only [show ¬ w = 0 by omega, ↓reduceIte, List.length_cons]
  exact Nat.div_pos (by omega) hw0

private theorem ramDataFits_of_stepWithin_hyb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data := by
  unfold ramStepWithin at hMem
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hMem
  · rw [hp] at hMem; dsimp only at hMem
    split_ifs at hMem with hPre
    · rw [mem_support_bind_iff] at hMem
      obtain ⟨st, hst, hPost⟩ := hMem
      cases st with
      | fault => simp at hPost
      | halt _ _ => dsimp only at hPost; split_ifs at hPost <;> simp at hPost
      | next c₁ =>
          dsimp only at hPost; split_ifs at hPost with hT
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hPost
            subst hPost; exact (ramDataFits_ramStep hFits hst).1 _ rfl
          · simp at hPost
    · simp at hMem

private theorem ramDataFits_of_halt_stepWithin_hyb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {out : List Bool}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.halt out c' ∈
      support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data := by
  unfold ramStepWithin at hMem
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hMem
  · rw [hp] at hMem; dsimp only at hMem
    split_ifs at hMem with hPre
    · rw [mem_support_bind_iff] at hMem
      obtain ⟨st, hst, hPost⟩ := hMem
      cases st with
      | fault => simp at hPost
      | next _ => dsimp only at hPost; split_ifs at hPost <;> simp at hPost
      | halt o₁ c₁ =>
          dsimp only at hPost; split_ifs at hPost with hT
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hPost
            rcases hPost with ⟨rfl, rfl⟩; exact (ramDataFits_ramStep hFits hst).2 _ _ rfl
          · simp at hPost
    · simp at hMem

private theorem ramDataFits_queryNext_hyb {r_A w : ℕ} {d : RAMData r_A}
    (hFits : RAMDataFits w d) (outLen outR : Fin r_A) (bits : List Bool)
    (hFB : Fits w bits.length) :
    RAMDataFits w ⟨Function.update d.regs outLen bits.length,
      writeWords d.mem (d.regs outR) (packBits w bits)⟩ := by
  refine ⟨fun j => ?_, fun addr => ?_⟩
  · dsimp only; by_cases hj : j = outLen
    · subst hj; rw [Function.update_self]; exact hFB
    · rw [Function.update_of_ne hj]; exact hFits.1 j
  · dsimp only; by_cases ha : d.regs outR ≤ addr ∧ addr < d.regs outR + (packBits w bits).length
    · have hk' : addr - d.regs outR < (packBits w bits).length := by omega
      have hEqA : addr = d.regs outR + (addr - d.regs outR) := by omega
      rw [hEqA, writeWords_in _ _ _ _ hk']; exact packBits_mem_lt bits (List.getElem_mem hk')
    · rw [writeWords_out _ _ _ _ (by omega)]; exact hFits.2 addr

private theorem tail_of_decode_inr_hyb {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {b : β}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inr b, rem)) :
    ∃ tl : List Bool, bs = true :: tl ∧ BitCodec.decode (α := β) tl = some (b, rem) := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp [BitCodec.decode] at h
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', r'⟩, hb, heq⟩ := h; cases heq; exact ⟨tl, rfl, hb⟩

private theorem getElem_advDispLeaves_hyb {r_A r : ℕ} (embA : Fin r_A → Fin r) (advBasePC : ℕ)
    (qSites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A))
    {k : ℕ} (hk : k < qSites.length) {pc : ℕ} {ptr len outR outLen : Fin r_A}
    (hSite : qSites[k] = (pc, ptr, len, outR, outLen)) :
    (advDispLeaves embA advBasePC qSites)[k]'(by simp [advDispLeaves, hk]) =
      (embA outLen, advBasePC + pc + 1) := by
  simp [advDispLeaves, List.getElem_map, hSite]

private theorem isQueryBoundP_fst_of_bind_hyb {ι : Type} {spec : OracleSpec ι}
    {α β : Type} {x : OracleComp spec α} {f : α → OracleComp spec β}
    {P : ι → Prop} [DecidablePred P] :
    ∀ {m : ℕ}, IsQueryBoundP (x >>= f) P m → IsQueryBoundP x P m := by
  induction x using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i mx ih =>
      intro m h; rw [bind_assoc] at h; rw [isQueryBoundP_query_bind_iff] at h ⊢
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

private theorem hybPostHub_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w maxTime postHubPC dispPC unitBasePC k nextPC : ℕ} {outLen : Fin r_A}
    {p₂ : RAMProgram r_A} {p : RAMProgram (linkRegs rChain r_A)}
    (hw1 : 1 ≤ w) (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (hk : k < (advQuerySitesAux 0 p₂).length)
    (hLeafK : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
      (advQuerySitesAux 0 p₂))[k]'(by simp [advDispLeaves, hk]) =
        (fA (r_R := rChain) (r_A := r_A) outLen, nextPC))
    (hProgPR : ProgAt p postHubPC [ .copy regSrcB regOutLen, .jump dispPC ])
    (hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p₂).length)
        0 dispPC (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
          (advQuerySitesAux 0 p₂))))
    (c_nh : RAMCfg (linkRegs rChain r_A)) (bitsLen : ℕ)
    (hGL_nh : GlobalStateInv w c_nh) (hpc_nh : c_nh.pc = postHubPC)
    (hOL_nh : c_nh.data.regs regOutLen = bitsLen) (hRI_nh : c_nh.data.regs regRetIdx = k)
    (hTime_nh : c_nh.time + (2 * w + 6) ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_nh = ramExec (spec := spec_out) w p maxTime c_d ∧
      GlobalStateInv w c_d ∧ c_d.pc = nextPC ∧ c_d.data.mem = c_nh.data.mem ∧
      c_d.queries = c_nh.queries ∧ c_d.data.regs (fA outLen) = bitsLen ∧
      (∀ rg : Fin (linkRegs rChain r_A), rg ≠ regTmp1 → rg ≠ regSrcB → rg ≠ fA outLen →
        c_d.data.regs rg = c_nh.data.regs rg) ∧
      c_d.time ≤ c_nh.time + 2 * advDispFuel (advQuerySitesAux 0 p₂).length + 4 := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let leaves := advDispLeaves embA unitBasePC (advQuerySitesAux 0 p₂)
  have hkL : k < leaves.length := by simp [leaves, advDispLeaves, hk]
  have hPowF : leaves.length ≤ 2 ^ advDispFuel (advQuerySitesAux 0 p₂).length := by
    simpa [leaves, advDispLeaves] using le_two_pow_advDispFuel (advQuerySitesAux 0 p₂).length
  have hFuelLeW : advDispFuel (advQuerySitesAux 0 p₂).length ≤ w :=
    advDispFuel_le_of_lt_pow hw1 hSitesLt
  let c_pr1 := RAMCfg.mk (postHubPC + 1) (c_nh.data.set regSrcB bitsLen)
    (c_nh.time + 1) c_nh.queries c_nh.touched
  let c_pr2 := RAMCfg.mk dispPC c_pr1.data (c_pr1.time + 1) c_pr1.queries c_pr1.touched
  have ePR0 : ramExec (spec := spec_out) w p maxTime c_nh = ramExec (spec := spec_out) w p maxTime c_pr1 := by
    simpa [c_pr1, hpc_nh] using exec_copy (spec := spec_out) c_nh
      (by rw [hpc_nh]; exact hProgPR 0 (by simp)) hOL_nh (by omega)
  have ePR1 : ramExec (spec := spec_out) w p maxTime c_pr1 = ramExec (spec := spec_out) w p maxTime c_pr2 :=
    exec_jump c_pr1 (hProgPR 1 (by simp)) (by dsimp only [c_pr1]; omega)
  have hRI_pr2 : c_pr2.data.regs regRetIdx = k := by
    dsimp only [c_pr2, c_pr1, RAMData.set]
    rw [Function.update_of_ne (sysReg_ne (by decide) : regRetIdx ≠ regSrcB)]; exact hRI_nh
  obtain ⟨c_d, hExDisp, hpcD, hmemD, hqD, htcD, htD, hValD, hFrD⟩ :=
    binTreeAux_exec (spec := spec_out) (maxTime := maxTime) regRetIdx regTmp1 regSrcB
      (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel (advQuerySitesAux 0 p₂).length) 0 dispPC leaves k
      hkL hPowF (by unfold Fits; simpa [leaves, advDispLeaves] using hSitesLt)
      hProgDisp c_pr2 rfl (by rw [hRI_pr2, Nat.zero_add]) (by dsimp only [c_pr2, c_pr1]; omega)
  rw [hLeafK] at hpcD hValD hFrD; dsimp only at hpcD hValD
  have hFrAll : ∀ rg : Fin (linkRegs rChain r_A),
      rg ≠ regTmp1 → rg ≠ regSrcB → rg ≠ fA outLen → c_d.data.regs rg = c_nh.data.regs rg := by
    intro rg nT1 nSB nOut; rw [hFrD rg nT1 nOut]; dsimp only [c_pr2, c_pr1, RAMData.set]
    exact Function.update_of_ne nSB _ _
  have hGL_d : GlobalStateInv w c_d :=
    { hZero := (hFrAll regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))
        (sysReg_ne_fA 0 (by decide) _)).trans hGL_nh.hZero
      hOne := (hFrAll regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))
        (sysReg_ne_fA 1 (by decide) _)).trans hGL_nh.hOne
      hW := (hFrAll regW (sysReg_ne (by decide)) (sysReg_ne (by decide))
        (sysReg_ne_fA 2 (by decide) _)).trans hGL_nh.hW
      hMemFits := fun a => by rw [hmemD]; exact hGL_nh.hMemFits a
      hTouched := fun a ha => by rw [htcD] at ha; exact hGL_nh.hTouched a ha
      hCapsFit := fun cls => by
        rw [hFrAll (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
          (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fA cls _)]
        exact hGL_nh.hCapsFit cls }
  exact ⟨c_d, ePR0.trans (ePR1.trans hExDisp), hGL_d, hpcD, hmemD, hqD,
    hValD.trans (by simp [c_pr2, c_pr1, RAMData.set]), hFrAll,
    by dsimp only [c_pr2, c_pr1] at htD; omega⟩

private theorem hybPostSessRet_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime sessBridgePC qUpPC dispPC unitBasePC k nextPC : ℕ}
    {outLen : Fin r_A} {p₂ : RAMProgram r_A} {p : RAMProgram (linkRegs rChain r_A)}
    (qBits ansBits : List Bool) (G_geom : BankGeom w slotWords)
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w) (hk : k < (advQuerySitesAux 0 p₂).length)
    (hLeafK : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
      (advQuerySitesAux 0 p₂))[k]'(by simp [advDispLeaves, hk]) =
        (fA (r_R := rChain) (r_A := r_A) outLen, nextPC))
    (hProgBr : ProgAt p sessBridgePC (sessQBridgeAndRetCode w slotWords sessBridgePC qUpPC dispPC))
    (hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p₂).length)
        0 dispPC (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) unitBasePC
          (advQuerySitesAux 0 p₂))))
    (cRet : RAMCfg (linkRegs rChain r_A)) (hpcRet : cRet.pc = sessBridgePC + 57)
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
      ramExec (spec := spec_out) w p maxTime cRet = ramExec (spec := spec_out) w p maxTime c_d ∧
      GlobalStateInv w c_d ∧ c_d.pc = nextPC ∧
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
      (by simp only [List.length_cons] at htR9; clear * - hTimeRet htR9 hFuelLeW; omega)
  rw [hLeafK] at hpcD hValD hFrD; dsimp only at hpcD hValD
  have hGL_d : GlobalStateInv w c_d :=
    { hZero := (hFrD regZero (sysReg_ne (by decide)) (sysReg_ne_fA 0 (by decide) _)).trans hGL_r9.hZero
      hOne := (hFrD regOne (sysReg_ne (by decide)) (sysReg_ne_fA 1 (by decide) _)).trans hGL_r9.hOne
      hW := (hFrD regW (sysReg_ne (by decide)) (sysReg_ne_fA 2 (by decide) _)).trans hGL_r9.hW
      hMemFits := fun a => by rw [hmemD]; exact hGL_r9.hMemFits a
      hTouched := fun a ha => by rw [htcD] at ha; exact hGL_r9.hTouched a ha
      hCapsFit := fun cls => by
        rw [hFrD (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
          (capReg_ne_fA cls _)]
        exact hGL_r9.hCapsFit cls }
  have hInjA : Function.Injective embA := fA_injective
  exact ⟨c_d, hExRet.trans hExDisp, hGL_d, hpcD, hmemD.trans hmemR9, hValD.trans hSB_r9,
    fun j hj => (hFrD (embA j) (sysReg_ne_fA 16 (by decide) j).symm
      (fun hEq => hj (hInjA hEq))).trans (hFA_r9 j),
    fun rg hS0 => (hFrD rg (isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide, by decide⟩) (isSavedAbove_ne_fA hS0 _)).trans (hSavedA_r9 rg hS0),
    fun cls => (hFrD (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
      (capReg_ne_fA cls _)).trans (hCaps_r9 cls),
    by simp only [List.length_cons] at htR9; clear * - htD htR9 hFuelLeW; omega⟩

/-! ### Hybrid Stage-2 Coroutine Code (`hybStage2SubCode`, length `unitLen + 186`) & Engine -/

private def hybStage2SubCode {r_A : ℕ}
    (isCoin : Bool) (w slotWords midMinus : ℕ) (p₂ : RAMProgram r_A)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitBasePC := basePC + 1
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₂).length
  let qRouterPC := unitBasePC + unitLen
  let primCallPC := qRouterPC + 5
  let postHubPC := primCallPC + 68
  let sessBridgePC := postHubPC + 2
  let dispPC := advDispBasePC unitBasePC p₂
  let afterDPC := midPrimPC - midMinus
  [ .store regZero regZero ] ++
  compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    unitBasePC qRouterPC hDonePC faultPC p₂ ++
  qRouter2Code (regHubCaller hrChain) 0 primCallPC sessBridgePC ++
  hybCallCode isCoin w afterDPC primCallPC postHubPC ++
  [ .copy regSrcB regOutLen,
    .jump dispPC ] ++
  sessQBridgeAndRetCode w slotWords sessBridgePC qUpPC dispPC

private theorem hybStage2SubCode_length {r_A : ℕ}
    (isCoin : Bool) (w slotWords midMinus : ℕ) (p₂ : RAMProgram r_A)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    let embA := fA (r_R := rChain) (r_A := r_A)
    let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      0 0 0 0 p₂).length
    (hybStage2SubCode isCoin w slotWords midMinus p₂ basePC qUpPC hDonePC midPrimPC faultPC).length =
      unitLen + 186 := by
  intro embA unitLen
  dsimp only [hybStage2SubCode]
  have hUL := compileAdvUnit_length_indep p₂ (basePC + 1) (basePC + 1 + unitLen) hDonePC faultPC
  simp only [List.length_append, List.length_cons, List.length_nil,
    qRouter2Code_length, hybCallCode_length, sessQBridgeAndRetCode_length]
  dsimp only [embA, unitLen] at hUL ⊢
  omega

private theorem hybStage2SubCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (isCoin : Bool) (w slotWords midMinus : ℕ) (p₂ : RAMProgram r_A)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hHD : tgtOK hDonePC) (hFlt : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t)
    (hGe21 : ∀ t, 21 ≤ t → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (hybStage2SubCode isCoin w slotWords midMinus p₂ basePC qUpPC hDonePC midPrimPC faultPC) := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitBasePC := basePC + 1
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₂).length
  let qRouterPC := unitBasePC + unitLen
  let primCallPC := qRouterPC + 5
  let postHubPC := primCallPC + 68
  let sessBridgePC := postHubPC + 2
  let dispPC := advDispBasePC unitBasePC p₂
  have p20 : isProtectedCapReg (regSrcB (r_R := rChain) (r_A := r_A)) = false := rfl
  have pHC : (!isProtectedCapReg (regHubCaller (r_A := r_A) hrChain)) = true := by
    simp [regHubCaller, not_isProtectedCapReg_fR]
  have hDispGe : basePC ≤ dispPC := by unfold dispPC advDispBasePC; omega
  dsimp only [hybStage2SubCode]
  refine progAllowed_append
    (progAllowed_append
      (progAllowed_append
        (progAllowed_append
          (progAllowed_append ?_ ?_)
          ?_)
        ?_)
      ?_)
    ?_
  · simp [ProgAllowed, InstrAllowed]
  · exact compileAdvUnit_progAllowed embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      unitBasePC qRouterPC hDonePC faultPC p₂
      (fun k => by simp [embA, not_isProtectedCapReg_fA])
      rfl rfl rfl rfl rfl (hGe _ (by omega)) hHD hFlt (fun t ht => hGe t (by omega))
  · exact qRouter2Code_progAllowed _ 0 primCallPC sessBridgePC
      pHC (hGe _ (by omega)) (hGe _ (by omega))
  · exact hybCallCode_progAllowed isCoin w (midPrimPC - midMinus) primCallPC postHubPC
      (hGe21 _ (by omega)) (hGe _ (by omega)) (fun t ht _ => hGe t (by omega))
  · have hDispTgt : tgtOK (advDispBasePC (basePC + 1) p₂) := hGe dispPC hDispGe
    simp [ProgAllowed, InstrAllowed, p20, hDispTgt]
  · exact sessQBridgeAndRetCode_progAllowed w slotWords sessBridgePC qUpPC dispPC
      hQUp (hGe dispPC hDispGe) (fun t ht1 _ => hGe t (by omega))

private theorem hybStage2SubCode_instrBits_le {r_A w slotWords midMinus : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin : Bool) (hMidMinus : 45 ≤ midMinus)
    (p₂ : RAMProgram r_A) (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + ((compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 186) + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFlt : faultPC < immCapC) :
    ((hybStage2SubCode isCoin w slotWords midMinus p₂ basePC qUpPC hDonePC midPrimPC faultPC).map
      ramInstrBits).sum ≤
    512 * (p₂.map ramInstrBits).sum + 96000 := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitBasePC := basePC + 1
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₂).length
  let qRouterPC := unitBasePC + unitLen
  let primCallPC := qRouterPC + 5
  let postHubPC := primCallPC + 68
  let sessBridgePC := postHubPC + 2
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
    dsimp only [unitBasePC, unitLen, embA] at hDispLe hEnd; omega
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hBStore := ramInstrBits_sum_le_of_progSmallC
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys] :
      ProgSmallC ([ .store regZero regZero ] : RAMProgram (linkRegs rChain r_A)))
  have hBRtr := ramInstrBits_sum_le_of_progSmallC
    (qRouter2Code_progSmallC (r_R := rChain) (r_A := r_A) (regHubCaller hrChain) 0 primCallPC
      sessBridgePC (regSmall_fR_chain _) c0
      (by dsimp only [primCallPC, qRouterPC, unitBasePC, unitLen, embA] at hEnd ⊢; omega)
      (by dsimp only [sessBridgePC, postHubPC, primCallPC, qRouterPC, unitBasePC, unitLen, embA] at hEnd ⊢; omega))
  have hBCall := ramInstrBits_sum_le_of_progSmallC
    (hybCallCode_progSmallC (r_A := r_A) G_geom isCoin (afterDPC := midPrimPC - midMinus)
      (primCallPC := primCallPC) (retPC := postHubPC)
      (by omega)
      (by dsimp only [primCallPC, qRouterPC, unitBasePC, unitLen, embA] at hEnd ⊢; omega)
      (by dsimp only [postHubPC, primCallPC, qRouterPC, unitBasePC, unitLen, embA] at hEnd ⊢; omega))
  have hBRet := ramInstrBits_sum_le_of_progSmallC
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hDispLt] :
      ProgSmallC ([ .copy regSrcB regOutLen, .jump dispPC ] : RAMProgram (linkRegs rChain r_A)))
  have hBBr := ramInstrBits_sum_le_of_progSmallC
    (sessQBridgeAndRetCode_progSmallC (r_A := r_A) (qBridgePC := sessBridgePC) G_geom
      (by dsimp only [sessBridgePC, postHubPC, primCallPC, qRouterPC, unitBasePC, unitLen, embA] at hEnd ⊢; omega)
      hQUp hDispLt)
  rw [qRouter2Code_length] at hBRtr
  rw [hybCallCode_length] at hBCall
  rw [sessQBridgeAndRetCode_length] at hBBr
  dsimp only [List.length] at hBStore hBRet
  dsimp only [hybStage2SubCode]
  simp only [List.map_append, List.sum_append]
  dsimp only [embA, unitBasePC, qRouterPC, primCallPC, postHubPC, sessBridgePC, dispPC, unitLen]
    at hU hBStore hBRtr hBCall hBRet hBBr ⊢
  omega

private theorem hs2_time500 {tL tA T qc qA cs wm pr maxT : ℕ} (hQ : qA + 1 ≤ qc)
    (hTime : tL + ((T - tA) + (qc - qA) * hybPrimQueryGlue + cs + wm + 10) + pr ≤ maxT) :
    tL + 500 ≤ maxT := by
  have hEqQ : qc - qA = (qc - (qA + 1)) + 1 := by omega
  rw [hEqQ, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue at hTime; generalize (qc - (qA + 1)) * 580 = cg at hTime; omega

private theorem hs2_mp_pre1 {tR tQ tL wf pb wRem tA T qc qA cs pr maxT : ℕ}
    (htR : tR ≤ tQ + 5) (htQ : tQ ≤ tL + 6) (hQ : qA + 1 ≤ qc) (hDw : wf + pb ≤ wRem)
    (hTime : tL + ((T - tA) + (qc - qA) * hybPrimQueryGlue + cs + 12 * wRem + 10) + pr ≤ maxT) :
    tR + 70 + 2 * (0 + 1) + 12 * wf + 12 * pb ≤ maxT := by
  have hEqQ : qc - qA = (qc - (qA + 1)) + 1 := by omega
  rw [hEqQ, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue at hTime; generalize (qc - (qA + 1)) * 580 = cg at hTime; omega

private theorem hs2_mp_pre2 {tR tQ tL wf pb wRem tA T qc qA cs pr maxT : ℕ}
    (htR : tR ≤ tQ + 5) (htQ : tQ ≤ tL + 6) (hQ : qA + 1 ≤ qc) (hDw : wf + pb ≤ wRem)
    (hTime : tL + ((T - tA) + (qc - qA) * hybPrimQueryGlue + cs + 12 * wRem + 10) + pr ≤ maxT) :
    tR + 45 + 12 * wf ≤ maxT := by
  have hEqQ : qc - qA = (qc - (qA + 1)) + 1 := by omega
  rw [hEqQ, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue at hTime; generalize (qc - (qA + 1)) * 580 = cg at hTime; omega

private theorem hs2_mp_nh_time {tNh tR tQ tL w wf pb wRem tA T qc qA cs pr maxT : ℕ}
    (htNh : tNh ≤ tR + 62 + 2 * (0 + 1) + 12 * wf + 12 * pb)
    (htR : tR ≤ tQ + 5) (htQ : tQ ≤ tL + 6) (hwHi : w ≤ 192)
    (hQ : qA + 1 ≤ qc) (hDw : wf + pb ≤ wRem)
    (hTime : tL + ((T - tA) + (qc - qA) * hybPrimQueryGlue + cs + 12 * wRem + 10) + pr ≤ maxT) :
    tNh + (2 * w + 6) ≤ maxT := by
  have hEqQ : qc - qA = (qc - (qA + 1)) + 1 := by omega
  rw [hEqQ, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue at hTime; generalize (qc - (qA + 1)) * 580 = cg at hTime; omega

private theorem hs2_mp_ih_rem {tD tNh tR tQ tL df w wf pb wRem tA T qc qA cs pr maxT : ℕ}
    (htD : tD ≤ tNh + 2 * df + 4) (htNh : tNh ≤ tR + 62 + 2 * (0 + 1) + 12 * wf + 12 * pb)
    (htR : tR ≤ tQ + 5) (htQ : tQ ≤ tL + 6) (hwHi : w ≤ 192) (hFuel : df ≤ w)
    (hTA : tA + 1 + wf + pb ≤ T) (hQ : qA + 1 ≤ qc) (hDw : wf + pb ≤ wRem)
    (hTime : tL + ((T - tA) + (qc - qA) * hybPrimQueryGlue + cs + 12 * wRem + 10) + pr ≤ maxT) :
    tD + ((T - (tA + 1 + wf + pb)) + (qc - (qA + 1)) * hybPrimQueryGlue +
      cs + 12 * (wRem - (wf + pb)) + 10) + pr ≤ maxT := by
  have hEqQ : qc - qA = (qc - (qA + 1)) + 1 := by omega
  rw [hEqQ, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue at hTime ⊢; generalize (qc - (qA + 1)) * 580 = cg at hTime ⊢; omega

private theorem hs2_sq_br_time {tR tQ tL ql w n_sess nAns qSmRem wm tA T qc qA pr maxT : ℕ}
    (htR : tR ≤ tQ + 5) (htQ : tQ ≤ tL + 6) (hQL : ql ≤ n_sess)
    (hPosS : 0 < qSmRem) (hQ : qA + 1 ≤ qc)
    (hTime : tL + ((T - tA) + (qc - qA) * hybPrimQueryGlue +
      qSmRem * stage2SessExtraGlue n_sess nAns + wm + 10) + pr ≤ maxT) :
    tR + (21 * (ql + 1) + 11 * (ql / w) + 30) ≤ maxT := by
  have hDiv : ql / w ≤ ql := Nat.div_le_self _ _
  have hEqQ : qc - qA = (qc - (qA + 1)) + 1 := by omega
  have hEqS : qSmRem = (qSmRem - 1) + 1 := by omega
  rw [hEqQ, hEqS, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue stage2SessExtraGlue at hTime
  generalize (qc - (qA + 1)) * 580 = cg at hTime
  generalize (qSmRem - 1) * (54 * (n_sess + 1) + 21 * nAns + 10) = cs at hTime
  omega

private theorem hs2_sq_up_time {tUp tR tQ tL ql w n_sess nAns qSmRem wm tA T qc qA pr maxT : ℕ}
    (htUp : tUp ≤ tR + (21 * (ql + 1) + 11 * (ql / w) + 30))
    (htR : tR ≤ tQ + 5) (htQ : tQ ≤ tL + 6) (hwHi : w ≤ 192) (hLt : tA < T)
    (hQL : ql ≤ n_sess) (hPosS : 0 < qSmRem) (hQ : qA + 1 ≤ qc)
    (hTime : tL + ((T - tA) + (qc - qA) * hybPrimQueryGlue +
      qSmRem * stage2SessExtraGlue n_sess nAns + wm + 10) + pr ≤ maxT) :
    tUp + ((T - (tA + 1)) + (qc - (qA + 1)) * hybPrimQueryGlue +
      (qSmRem - 1) * stage2SessExtraGlue n_sess nAns + wm +
      (21 * (ql + 1 + nAns) + 2 * w + 40)) + pr ≤ maxT := by
  have hDiv : ql / w ≤ ql := Nat.div_le_self _ _
  have hEqQ : qc - qA = (qc - (qA + 1)) + 1 := by omega
  have hEqS : qSmRem = (qSmRem - 1) + 1 := by omega
  rw [hEqQ, hEqS, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue stage2SessExtraGlue at hTime ⊢
  generalize (qc - (qA + 1)) * 580 = cg at hTime ⊢
  generalize (qSmRem - 1) * (54 * (n_sess + 1) + 21 * nAns + 10) = cs at hTime ⊢
  omega

private theorem isSavedMemAbove_disj_ico4B_hyb {w slotWords outA pb addr : ℕ}
    (G_geom : BankGeom w slotWords)
    (hIco : ∀ x ∈ Finset.Ico outA (outA + pb), x < 4 * bankSz w)
    (hM : IsSavedMemAbove w slotWords 0 addr) :
    addr < outA ∨ outA + pb ≤ addr := by
  by_cases hP0 : pb = 0
  · rw [hP0, Nat.add_zero]; exact Nat.lt_or_ge _ _
  · have hPos : 0 < pb := Nat.pos_of_ne_zero hP0
    have hIn := hIco (outA + pb - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have hSF := G_geom.hSlot_fit; have hPosB := Nat.two_pow_pos (w - 4)
    rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inr (by omega)
    · unfold slotBase at h1; exact Or.inr (by omega)
    · unfold slotBase at h1; exact Or.inr (by omega)

private theorem hs2_sq_ret_time {tR X qL aL nA w pR mT : ℕ}
    (hAnsLe : aL ≤ nA)
    (hTime : tR + (X + (21 * (qL + 1 + nA) + 2 * w + 40)) + pR ≤ mT) :
    tR + (21 * (qL + 1 + aL) + 2 * w + 30) ≤ mT := by omega

private theorem hs2_sq_ih_time {tD tR qL aL nA w t1 t2 Y pR mT : ℕ}
    (htD : tD ≤ tR + (21 * (qL + 1 + aL) + 2 * w + 30))
    (hAnsLe : aL ≤ nA) (hSub : t2 ≤ t1)
    (hTime : tR + (t1 + Y + (21 * (qL + 1 + nA) + 2 * w + 40)) + pR ≤ mT) :
    tD + (t2 + Y + 10) + pR ≤ mT := by omega

/-- Factored `SessGA` query branch of `hybStage2Sub_exec_foldQB` (keeps each theorem well under
default heartbeats). -/
private theorem hybStage2_sess_branch {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    {r_A slotWords T₂ c₂ q_sm n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (p₂ : RAMProgram r_A) (dOut : Bool)
    (hSlotG : wordsFor w (n_sess + nAns + 2) ≤ slotWords)
    (hFitTot : Fits w (n_sess + nAns + 2))
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    {σ_ext β : Type} {maxTime basePC qUpPC qRouterPC sessBridgePC dispPC : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (hProgRtr : ProgAt p qRouterPC (qRouter2Code (regHubCaller hrChain) 0 (qRouterPC + 5) sessBridgePC))
    (hProgBr : ProgAt p sessBridgePC (sessQBridgeAndRetCode w slotWords sessBridgePC qUpPC dispPC))
    (hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p₂).length)
        0 dispPC (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) (basePC + 1)
          (advQuerySitesAux 0 p₂))))
    (hSessBrEq : basePC + (1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 132) = sessBridgePC + 57)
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
      GlobalStateInv w c_up → parentInv st c_up →
      c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 →
      c_up.pc = qUpPC →
      c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
      c_up.data.regs regOutLen = (BitCodec.encode sq).length →
      unpackWords w c_up.data.mem (upGQSlot w slotWords 0) (BitCodec.encode sq).length =
        BitCodec.encode sq →
      c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ c₂ →
      (∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) (fun _ => nAns) sq a })
         (ansBits : List Bool) (st' : σ_ext) (cap0' cap1' qParent : ℕ)
         (cRet : RAMCfg (linkRegs rChain r_A)),
        BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') =
          BitCodec.encode sq ++ ansBits →
        ansBits.length ≤ nAns →
        GlobalStateInv w cRet → parentInv st' cRet →
        cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
        cRet.pc = basePC + (1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 132) →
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
            (ramExec (spec := spec_out) w p maxTime cRet)) (K_after ans st')) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_up)) (stepGame sq st K_after))
    {c_A : RAMCfg r_A} {c_L c_q : RAMCfg (linkRegs rChain r_A)} {st : σ_ext}
    {c0 c1 qSmRem wRem qMpUsed k : ℕ} {ptr len outR outLen : Fin r_A}
    {sq : (SessGA ℓ).Domain} {rem : List Bool}
    (hFitsA : RAMDataFits w c_A.data)
    (hk : k < (advQuerySitesAux 0 p₂).length)
    (hLeafK : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) (basePC + 1)
      (advQuerySitesAux 0 p₂))[k]'(by simp [advDispLeaves, hk]) =
        (fA (r_R := rChain) (r_A := r_A) outLen, basePC + 1 + (c_A.pc + 1)))
    (hPreQ : c_A.queries + 1 ≤ q_sm + c₂) (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T₂)
    (hFitInA : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hIcoIn : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)),
      x < 4 * bankSz w)
    (hUnpL : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
      unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (.inr sq, rem))
    (hCanonHd : match unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) with
      | false :: _ => True
      | _ => c_A.data.regs len ≤ n_sess + 1 ∧
          ∃ sq' : (SessGA ℓ).Domain,
            unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = true :: BitCodec.encode sq')
    (hMpLe : qMpUsed ≤ c₂) (hPL : parentInv st c_L)
    (hC0 : c_L.data.regs (capReg 0) = c0) (hC1 : c_L.data.regs (capReg 1) = c1)
    (hRegs : ∀ j : Fin r_A, c_L.data.regs (fA (r_R := rChain) (r_A := r_A) j) = c_A.data.regs j)
    (hMem : ∀ a < 4 * bankSz w, c_L.data.mem a = c_A.data.mem a)
    (hTime : c_L.time + (T₂ - c_A.time + (q_sm + c₂ - c_A.queries) * hybPrimQueryGlue +
      qSmRem * stage2SessExtraGlue n_sess nAns + 12 * wRem + 10) + parentReserve st ≤ maxTime)
    (hExStub : ramExec (spec := spec_out) w p maxTime c_L = ramExec (spec := spec_out) w p maxTime c_q)
    (hpcQ : c_q.pc = qRouterPC) (hmemQ : c_q.data.mem = c_L.data.mem) (htQ : c_q.time ≤ c_L.time + 6)
    (hAPQ : c_q.data.regs regAPtr = c_A.data.regs ptr)
    (hALQ : c_q.data.regs regALen = c_A.data.regs len)
    (hAOQ : c_q.data.regs regAOut = c_A.data.regs outR)
    (hRIQ : c_q.data.regs regRetIdx = k)
    (hFrQ : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))) →
      c_q.data.regs rg = c_L.data.regs rg)
    (hGL_q : GlobalStateInv w c_q)
    (hAnsA : ∀ (a : (SessGA ℓ).Range sq),
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (.inr sq) a →
      let bits := BitCodec.encode (⟨.inr sq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) ∧
      c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length ≤ T₂ ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < 4 * bankSz w))
    (hSimQ : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
      (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A) =
      (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (.inr (.inr sq))) >>= fun ans =>
        let bits := BitCodec.encode (⟨.inr sq, ans.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
        let ws := packBits w bits
        simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
          (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂
            { pc := c_A.pc + 1
              data := ⟨Function.update c_A.data.regs outLen bits.length,
                writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
              time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
              queries := c_A.queries + 1
              touched := c_A.touched ∪
                Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) })))
    (hQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
        (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A))
      (fun q => q matches .inr (.inr _)) qSmRem)
    (hNext : ∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) (fun _ => nAns) sq a })
      (c_d : RAMCfg (linkRegs rChain r_A)) (st' : σ_ext) (c0' c1' : ℕ),
      let bits := BitCodec.encode (⟨.inr sq, ans.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
      let ws := packBits w bits
      let cA' : RAMCfg r_A :=
        { pc := c_A.pc + 1
          data := ⟨Function.update c_A.data.regs outLen bits.length,
            writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
          time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
          queries := c_A.queries + 1
          touched := c_A.touched ∪
            Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
            Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
      unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = true :: BitCodec.encode sq →
      RAMDataFits w cA'.data →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
          (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ cA'))
        (fun q => q matches .inr (.inr _)) (qSmRem - 1) →
      GlobalStateInv w c_d → parentInv st' c_d →
      c_d.data.regs (capReg 0) = c0' → c_d.data.regs (capReg 1) = c1' →
      c_d.pc = basePC + 1 + cA'.pc →
      (∀ j : Fin r_A, c_d.data.regs (fA (r_R := rChain) (r_A := r_A) j) = cA'.data.regs j) →
      (∀ a < 4 * bankSz w, c_d.data.mem a = cA'.data.mem a) →
      c_d.time + (T₂ - cA'.time + (q_sm + c₂ - cA'.queries) * hybPrimQueryGlue +
        (qSmRem - 1) * stage2SessExtraGlue n_sess nAns + 12 * wRem + 10) + parentReserve st' ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final c0' c1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_d))
        (foldSub HE.simMPrim stepGame
          (fun res st'' =>
            foldSub HE.simMPrim stepGame K_halt
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
                (match res with
                 | some (out, _) => pure (decodeOrDefault dOut out)
                 | none => pure (decodeOrDefault dOut []))) st'')
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ cA')) st')) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final c0 c1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_L))
      (foldSub HE.simMPrim stepGame
        (fun res st'' =>
          foldSub HE.simMPrim stepGame K_halt
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
              (match res with
               | some (out, _) => pure (decodeOrDefault dOut out)
               | none => pure (decodeOrDefault dOut []))) st'')
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
          (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A)) st) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hB4 := G_geom.bank_ge_four
  have hcAT_lt : c_A.time < T₂ := by clear * - hPreT; omega
  have hTime500 : c_L.time + 500 ≤ maxTime := hs2_time500 hPreQ hTime
  have hHC_Z : regZero ≠ regHubCaller (r_A := r_A) hrChain := sysReg_ne_fR 0 (by decide) _
  have hHC_O : regOne ≠ regHubCaller (r_A := r_A) hrChain := sysReg_ne_fR 1 (by decide) _
  have hHC_AP : regAPtr ≠ regHubCaller (r_A := r_A) hrChain := sysReg_ne_fR 10 (by decide) _
  have hHC_T1 : regHubCaller (r_A := r_A) hrChain ≠ regTmp1 := (sysReg_ne_fR 16 (by decide) _).symm
  have hDisjSysA : ∀ j : Fin r_A,
      fA (r_R := rChain) (r_A := r_A) j ∉
        ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))) := fun j => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(sysReg_ne_fA 10 (by decide) j).symm, (sysReg_ne_fA 11 (by decide) j).symm,
      (sysReg_ne_fA 12 (by decide) j).symm, (sysReg_ne_fA 13 (by decide) j).symm⟩
  let ansMPS := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  obtain ⟨tl, hBsTrue, hDecSq⟩ := tail_of_decode_inr_hyb hDec
  rw [hBsTrue] at hCanonHd
  obtain ⟨hRawLenLe, sq', hConsEq⟩ := hCanonHd
  injection hConsEq with _ hTlEq
  rw [hTlEq, ← List.append_nil (BitCodec.encode sq'), (lawful_sessG_domain ℓ) sq' []] at hDecSq
  simp only [Option.some.injEq, Prod.mk.injEq] at hDecSq
  obtain ⟨hSqEq, rfl⟩ := hDecSq; rw [hSqEq] at hTlEq
  let qBits := BitCodec.encode sq
  have hRawEq : unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
      true :: qBits := by rw [hBsTrue, hTlEq]
  have hQLenEq : c_A.data.regs len = (true :: qBits).length := by
    have := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [hRawEq] at this; exact this.symm
  have hQBitsLe : qBits.length ≤ n_sess := by
    rw [hQLenEq, List.length_cons] at hRawLenLe; omega
  have hQB_sq_pos : 0 < qSmRem ∧
      ∀ a, ShortAnsAt (SessGA ℓ) (fun _ => nAns) sq a →
        let bits := BitCodec.encode (⟨.inr sq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
        let ws := packBits w bits
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂
              { pc := c_A.pc + 1
                data := ⟨Function.update c_A.data.regs outLen bits.length,
                  writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
                time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
                queries := c_A.queries + 1
                touched := c_A.touched ∪
                  Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                  Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }))
          (fun q => q matches .inr (.inr _)) (qSmRem - 1) := by
    rw [hSimQ, isQueryBoundP_query_bind_iff] at hQB
    exact ⟨hQB.1.resolve_left (by simp),
      fun a ha => by simpa using hQB.2 ⟨a, (shortAnsAt_sum_inr_iff _ _ sq a).2 ha⟩⟩
  have hPosWIn : 0 < wordsFor w (c_A.data.regs len) := by
    unfold wordsFor; simp [show ¬ w = 0 by omega, hQLenEq]; omega
  have hPtrLt4B := hIcoIn (c_A.data.regs ptr)
    (Finset.mem_Ico.2 ⟨le_rfl, by clear * - hPosWIn; omega⟩)
  obtain ⟨c_rtr, hExRtr, hpcRtr, _, hFrRtr, hmemRtr, _, htcRtr, htRtr⟩ :=
    qRouter2Code_exec (spec := spec_out) (maxTime := maxTime) hw1
      hHC_Z hHC_O hHC_AP hHC_T1 (Nat.two_pow_pos w) hProgRtr c_q hpcQ
      hGL_q.hZero hGL_q.hOne (by rw [hmemQ, hAPQ, hALQ, hUnpL, hRawEq])
      (by clear * - htQ hTime500; omega)
  simp only [↓reduceIte] at hpcRtr
  have hGL_rtr : GlobalStateInv w c_rtr :=
    { hZero := (hFrRtr regZero hHC_Z (sysReg_ne (by decide))).trans hGL_q.hZero
      hOne := (hFrRtr regOne hHC_O (sysReg_ne (by decide))).trans hGL_q.hOne
      hW := (hFrRtr regW (sysReg_ne_fR 2 (by decide) _) (sysReg_ne (by decide))).trans hGL_q.hW
      hMemFits := fun a => by rw [hmemRtr]; exact hGL_q.hMemFits a
      hTouched := fun a ha => by
        rw [htcRtr] at ha; rcases Finset.mem_insert.1 ha with rfl | ha0
        · rw [hAPQ]; omega
        · exact hGL_q.hTouched a ha0
      hCapsFit := fun cls => by
        rw [hFrRtr (capReg cls) (capReg_ne_fR cls _)
          (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))]
        exact hGL_q.hCapsFit cls }
  have hAPRtr : c_rtr.data.regs regAPtr = c_A.data.regs ptr :=
    (hFrRtr regAPtr hHC_AP (sysReg_ne (by decide))).trans hAPQ
  have hALRtr : c_rtr.data.regs regALen = (true :: qBits).length :=
    ((hFrRtr regALen (sysReg_ne_fR 11 (by decide) _) (sysReg_ne (by decide))).trans hALQ).trans hQLenEq
  have hAORtr : c_rtr.data.regs regAOut = c_A.data.regs outR :=
    (hFrRtr regAOut (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))).trans hAOQ
  have hRIRtr : c_rtr.data.regs regRetIdx = k :=
    (hFrRtr regRetIdx (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))).trans hRIQ
  obtain ⟨c_up, hExBr, hGL_up, hpcUp, hSO_up, hSR_up, hSL_up, hOP_up, hOL_up,
    hSaveQ_up, hGQ_up, hMemO_up, _, htUp, hFA_up, hSavedA_up, hCaps_up⟩ :=
    sessQBridge_exec (spec := spec_out) (maxTime := maxTime) qBits G_geom hProgBr c_rtr
      hpcRtr hGL_rtr hALRtr (by rw [hmemRtr, hAPRtr, hmemQ, ← hQLenEq, hUnpL, hRawEq])
      (by rw [hAPRtr, ← hQLenEq]; exact hFitInA)
      (fun x hx => by rw [hAPRtr, ← hQLenEq] at hx; exact hIcoIn x hx)
      (by unfold Fits at hFitTot ⊢; simp only [List.length_cons]
          exact lt_of_le_of_lt (by clear * - hQBitsLe; omega) hFitTot)
      (le_trans (wordsFor_mono w (by simp only [List.length_cons]; clear * - hQBitsLe; omega)) hSlotG)
      (by simp only [List.length_cons]
          exact hs2_sq_br_time htRtr htQ hQBitsLe hQB_sq_pos.1 hPreQ hTime)
  have hPL_up : parentInv st c_up :=
    hParentPres hPL
      (fun rg hS0 =>
        (hSavedA_up rg hS0).trans
          ((hFrRtr rg (isSavedAbove_ne_low_fR hS0 ⟨0, by decide⟩ (by decide))
            (isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
              ⟨by decide, by decide, by decide, by decide⟩)).trans
            (hFrQ rg (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                  ⟨by decide, by decide, by decide, by decide⟩,
                isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                  ⟨by decide, by decide, by decide, by decide⟩,
                isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                  ⟨by decide, by decide, by decide, by decide⟩,
                isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                  ⟨by decide, by decide, by decide, by decide⟩⟩))))
      (fun addr hM => by
        have h1 : addr < advQSaveSlot w slotWords ∨ advQSaveSlot w slotWords + slotWords ≤ addr := by
          unfold advQSaveSlot
          rcases hM with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · unfold slotBase; exact Or.inl (by have := G_geom.hSlot_fit; omega)
          · unfold slotBase at h1 ⊢; exact Or.inr (by omega)
          · unfold slotBase at h1 ⊢; exact Or.inr (by omega)
        have h2 : addr < upGQSlot w slotWords 0 ∨ upGQSlot w slotWords 0 + slotWords ≤ addr := by
          unfold upGQSlot
          rcases hM with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · unfold slotBase; exact Or.inl (by have := G_geom.hSlot_fit; omega)
          · unfold slotBase at h2 ⊢; exact Or.inl (by omega)
          · unfold slotBase at h1 ⊢; exact Or.inr (by omega)
        rw [hMemO_up addr h1 h2, hmemRtr, hmemQ])
  rw [hExStub, hExRtr, hExBr, hSimQ, foldSub_bind]
  change CoupPureQB _ _ _ c0 c1 _
    (stepGame sq st (fun ans st' => _))
  let bRem := (T₂ - (c_A.time + 1)) +
    ((q_sm + c₂ - (c_A.queries + 1)) * hybPrimQueryGlue +
      (qSmRem - 1) * stage2SessExtraGlue n_sess nAns + 12 * wRem) +
    (21 * (qBits.length + 1 + nAns) + 2 * w + 40)
  refine hStepGame sq st c0 c1 bRem qMpUsed c_up _ hQBitsLe hGL_up hPL_up
    ((hCaps_up 0).trans ((hFrRtr (capReg 0) (capReg_ne_fR 0 _)
      (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))).trans
      ((hFrQ (capReg 0) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
          capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
          capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
          capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC0)))
    ((hCaps_up 1).trans ((hFrRtr (capReg 1) (capReg_ne_fR 1 _)
      (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))).trans
      ((hFrQ (capReg 1) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
          capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
          capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
          capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC1)))
    hpcUp hOP_up hOL_up hGQ_up
    (by dsimp only [bRem]; simp only [List.length_cons] at htUp
        have hA := hs2_sq_up_time htUp htRtr htQ G_geom.hw_hi hcAT_lt hQBitsLe
          hQB_sq_pos.1 hPreQ hTime
        clear * - hA; omega)
    hMpLe fun ans ansBits st' c0' c1' _ cRet hCatAns hAnsLe hGL_ret hPL_ret
      hC0_ret hC1_ret hpcRet hAL_ret hUnp_ret hAP_ge hAP_loc hSavedB_ret hSavedMB_ret
      hTime_ret _ => ?_
  have hS := (shortAnsAt_sum_inr_iff (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns) sq ans.1).2 ans.2
  obtain ⟨hFB, hFO, hTA, hIcoOut⟩ := hAnsA ans.1 hS
  let bits := BitCodec.encode (⟨.inr sq, ans.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
  have hBitsEq : bits = (true :: qBits) ++ ansBits := by
    change true :: BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') = _
    rw [hCatAns, List.cons_append]
  have hBitsLen : bits.length = (true :: qBits).length + ansBits.length := by
    rw [hBitsEq, List.length_append]
  have hSO_ret : cRet.data.regs regAdvSaveOut = c_A.data.regs outR := by
    rw [hSavedB_ret regAdvSaveOut (Or.inr ⟨⟨3, by decide⟩, Or.inl ⟨by decide, by decide⟩, rfl⟩),
      hSO_up, hAORtr]
  have hSR_ret : cRet.data.regs regAdvSaveRet = k := by
    rw [hSavedB_ret regAdvSaveRet (Or.inr ⟨⟨4, by decide⟩, Or.inl ⟨by decide, by decide⟩, rfl⟩),
      hSR_up, hRIRtr]
  have hSL_ret : cRet.data.regs regAdvSaveQLen = (true :: qBits).length := by
    rw [hSavedB_ret regAdvSaveQLen (Or.inr ⟨⟨5, by decide⟩, Or.inl ⟨by decide, by decide⟩, rfl⟩),
      hSL_up]
  have hSaveQ_ret : unpackWords w cRet.data.mem (advQSaveSlot w slotWords)
      (true :: qBits).length = true :: qBits := by
    refine (unpackWords_congr w (advQSaveSlot w slotWords) (true :: qBits).length
      fun idx hidx => ?_).trans hSaveQ_up
    have hSlotQ' : wordsFor w (true :: qBits).length ≤ slotWords :=
      le_trans (wordsFor_mono w (by simp only [List.length_cons]; clear * - hQBitsLe; omega)) hSlotG
    exact hSavedMB_ret _ (Or.inr ⟨by unfold advQSaveSlot slotBase; clear * - hidx; omega,
      by unfold advQSaveSlot slotBase; clear * - hidx hSlotQ'; omega⟩)
  obtain ⟨c_d, hExPostRet, hGL_d, hpcD, hmemD, hValD, hFA_d, hSavedA_d, hCaps_d, htD⟩ :=
    hybPostSessRet_exec (spec_out := spec_out) qBits ansBits G_geom hSitesLt hk hLeafK
      hProgBr hProgDisp cRet (hpcRet.trans hSessBrEq)
      hGL_ret hSaveQ_ret hSL_ret hSR_ret hAL_ret hUnp_ret
      ⟨by simpa using hAP_ge, by simpa using hAP_loc⟩
      (by rw [hSO_ret, ← hBitsLen, ← packBits_length hw0]; exact hFO)
      (fun x hx => by rw [hSO_ret, ← hBitsLen, ← packBits_length hw0] at hx; exact hIcoOut x hx)
      (le_trans (wordsFor_mono w (by simp only [List.length_cons]; clear * - hQBitsLe; omega)) hSlotG)
      (by unfold Fits at hFitTot ⊢; simp only [List.length_cons]
          clear * - hQBitsLe hAnsLe hFitTot; omega)
      (hs2_sq_ret_time hAnsLe hTime_ret)
  rw [hExPostRet]
  exact hNext ans c_d st' c0' c1' hRawEq
    (ramDataFits_queryNext_hyb hFitsA outLen outR bits hFB)
    (hQB_sq_pos.2 ans.1 ans.2) hGL_d
    (hParentPres hPL_ret hSavedA_d (fun addr hM => by
      rw [hmemD, writeWords_out _ _ _ _ (by
        rw [hSO_ret, ← hBitsEq]; exact isSavedMemAbove_disj_ico4B_hyb G_geom hIcoOut hM)]))
    ((hCaps_d 0).trans hC0_ret) ((hCaps_d 1).trans hC1_ret)
    hpcD
    (fun j => by
      dsimp only; by_cases hj : j = outLen
      · subst hj; rw [Function.update_self, hValD, ← hBitsEq]
      · rw [Function.update_of_ne hj, hFA_d j hj, hSavedB_ret (fA j) (Or.inl ⟨j, rfl⟩),
          hFA_up j, hFrRtr (fA j) (fR_ne_fA _ j).symm (sysReg_ne_fA 16 (by decide) j).symm,
          hFrQ (fA j) (hDisjSysA j), hRegs j])
    (fun a ha => by
      dsimp only; rw [hmemD, hSO_ret, ← hBitsEq]
      by_cases hIn : c_A.data.regs outR ≤ a ∧ a < c_A.data.regs outR + (packBits w bits).length
      · have hk' : a - c_A.data.regs outR < (packBits w bits).length := by omega
        have hEqA : a = c_A.data.regs outR + (a - c_A.data.regs outR) := by omega
        rw [hEqA, writeWords_in _ _ _ _ hk', writeWords_in _ _ _ _ hk']
      · dsimp only [bits] at hIn ⊢
        rw [writeWords_out _ _ _ _ (by clear * - hIn; omega),
          writeWords_out _ _ _ _ (by clear * - hIn; omega),
          hSavedMB_ret a (Or.inl (by clear * - ha; omega)),
          hMemO_up a (Or.inl (by unfold advQSaveSlot slotBase; clear * - ha; omega))
            (Or.inl (by unfold upGQSlot slotBase; clear * - ha; omega)),
          hmemRtr, hmemQ, hMem a ha])
    (by dsimp only
        have hSub : T₂ - (c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w bits).length) ≤
            T₂ - (c_A.time + 1) :=
          Nat.sub_le_sub_left (by clear * -; omega) T₂
        have hA := hs2_sq_ih_time htD hAnsLe hSub hTime_ret
        dsimp only [bits] at hA
        clear * - hA; omega)

/-- Polymorphic hybrid Stage-2 `CoupPureQB` execution engine over any `HE : HybMPrimEnv`. -/
private theorem hybStage2Sub_exec_foldQB {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A slotWords midMinus T₂ c₂ W₂ q_sm Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (p₂ : RAMProgram r_A) (snap₁ : RAMSnapshot r_A) (dOut : Bool)
    (hFitsSnap₁ : RAMDataFits w snap₁.data)
    (hT₂LtBank : T₂ + 1 ≤ bankSz w)
    (hT₂MulW : T₂ * (w + 1) + w < 2 ^ w)
    (hSlotG : wordsFor w (n_sess + nAns + 2) ≤ slotWords)
    (hFitTot : Fits w (n_sess + nAns + 2))
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (hWords₂ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
    (hHalts₂ : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) snap₁ [])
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
    {σ_ext β : Type} {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ([basePC + 1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 39] ++ extraRets)
      faultPC p)
    (hProg : ProgAt p basePC
      (hybStage2SubCode HE.isCoin w slotWords midMinus p₂ basePC qUpPC hDonePC
        ((dPC + queryDispatchLen mode) + midMinus) faultPC))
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
      GlobalStateInv w c_up → parentInv st c_up →
      c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 →
      c_up.pc = qUpPC →
      c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
      c_up.data.regs regOutLen = (BitCodec.encode sq).length →
      unpackWords w c_up.data.mem (upGQSlot w slotWords 0) (BitCodec.encode sq).length =
        BitCodec.encode sq →
      c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ c₂ →
      (∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) (fun _ => nAns) sq a })
         (ansBits : List Bool) (st' : σ_ext) (cap0' cap1' qParent : ℕ)
         (cRet : RAMCfg (linkRegs rChain r_A)),
        BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') =
          BitCodec.encode sq ++ ansBits →
        ansBits.length ≤ nAns →
        GlobalStateInv w cRet → parentInv st' cRet →
        cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
        cRet.pc = basePC + (1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 132) →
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
            (ramExec (spec := spec_out) w p maxTime cRet)) (K_after ans st')) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_up)) (stepGame sq st K_after))
    (hExit : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ)
      (c_done : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_done → parentInv st c_done →
      c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 →
      c_done.pc = hDonePC →
      Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
      (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
        (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < 4 * bankSz w) →
      decodeOrDefault false
        (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
      c_done.time + parentReserve st ≤ maxTime → qUsed ≤ c₂ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_done)) (K_halt b st))
    (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain r_A))
    (hGIn : GlobalStateInv w c_in)
    (hSnapIn : snapInitP0 w snap₁ c_in.data.mem (fun k => c_in.data.regs (fA k)))
    (hPIn : parentInv st₀ c_in)
    (hCap0In : c_in.data.regs (capReg 0) = cap0) (hCap1In : c_in.data.regs (capReg 1) = cap1)
    (hpcIn : c_in.pc = basePC)
    (hTimeIn : c_in.time + (T₂ + (q_sm + c₂) * hybPrimQueryGlue +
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
  have hPow := G_geom.pow_eq
  have hB4 := G_geom.bank_ge_four
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitBasePC := basePC + 1
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₂).length
  let qRouterPC := unitBasePC + unitLen
  let primCallPC := qRouterPC + 5
  let postHubPC := primCallPC + 68
  let sessBridgePC := postHubPC + 2
  let dispPC := advDispBasePC unitBasePC p₂
  let ansMPS := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hUL := compileAdvUnit_length_indep p₂ unitBasePC qRouterPC hDonePC faultPC
  dsimp only [hybStage2SubCode] at hProg
  rw [Nat.add_sub_cancel] at hProg
  obtain ⟨hP01234, hProgBr0⟩ := ProgAt.split_append hProg
  obtain ⟨hP0123, hProgPR0⟩ := ProgAt.split_append hP01234
  obtain ⟨hP012, hProgCall0⟩ := ProgAt.split_append hP0123
  obtain ⟨hP01, hProgRtr0⟩ := ProgAt.split_append hP012
  obtain ⟨hProgStore, hProgUnit0⟩ := ProgAt.split_append hP01
  have hProgUnit : ProgAt p unitBasePC
      (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        unitBasePC qRouterPC hDonePC faultPC p₂) := by simpa [unitBasePC] using hProgUnit0
  have hProgRtr : ProgAt p qRouterPC
      (qRouter2Code (regHubCaller hrChain) 0 primCallPC sessBridgePC) := by
    have hEq : basePC + ([RAMInstr.store regZero regZero] ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          unitBasePC qRouterPC hDonePC faultPC p₂).length = qRouterPC := by
      simp only [List.length_append, List.length_singleton]
      dsimp only [qRouterPC, unitBasePC, unitLen, embA] at hUL ⊢; omega
    rwa [hEq] at hProgRtr0
  have hProgCall : ProgAt p primCallPC
      (hybCallCode HE.isCoin w (dPC + queryDispatchLen mode) primCallPC postHubPC) := by
    have hEq : basePC + (([RAMInstr.store regZero regZero] ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          unitBasePC qRouterPC hDonePC faultPC p₂) ++
        qRouter2Code (regHubCaller hrChain) 0 primCallPC sessBridgePC).length = primCallPC := by
      simp only [List.length_append, List.length_singleton, qRouter2Code_length]
      dsimp only [primCallPC, qRouterPC, unitBasePC, unitLen, embA] at hUL ⊢; omega
    rwa [hEq] at hProgCall0
  have hProgPR : ProgAt p postHubPC [ .copy regSrcB regOutLen, .jump dispPC ] := by
    have hEq : basePC + ((([RAMInstr.store regZero regZero] ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          unitBasePC qRouterPC hDonePC faultPC p₂) ++
        qRouter2Code (regHubCaller hrChain) 0 primCallPC sessBridgePC) ++
        hybCallCode HE.isCoin w (dPC + queryDispatchLen mode) primCallPC postHubPC).length =
        postHubPC := by
      simp only [List.length_append, List.length_singleton, qRouter2Code_length, hybCallCode_length]
      dsimp only [postHubPC, primCallPC, qRouterPC, unitBasePC, unitLen, embA] at hUL ⊢; omega
    rwa [hEq] at hProgPR0
  have hProgBr : ProgAt p sessBridgePC
      (sessQBridgeAndRetCode w slotWords sessBridgePC qUpPC dispPC) := by
    have hEq : basePC + (((([RAMInstr.store regZero regZero] ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          unitBasePC qRouterPC hDonePC faultPC p₂) ++
        qRouter2Code (regHubCaller hrChain) 0 primCallPC sessBridgePC) ++
        hybCallCode HE.isCoin w (dPC + queryDispatchLen mode) primCallPC postHubPC) ++
        [RAMInstr.copy regSrcB regOutLen, RAMInstr.jump dispPC]).length = sessBridgePC := by
      simp only [List.length_append, List.length_cons, List.length_nil,
        qRouter2Code_length, hybCallCode_length]
      dsimp only [sessBridgePC, postHubPC, primCallPC, qRouterPC, unitBasePC, unitLen, embA] at hUL ⊢
      omega
    rwa [hEq] at hProgBr0
  have hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p₂).length)
        0 dispPC (advDispLeaves embA unitBasePC (advQuerySitesAux 0 p₂))) := by
    dsimp only [compileAdvUnit] at hProgUnit
    obtain ⟨_, hP3⟩ := ProgAt.split_append hProgUnit
    have hL012 : (compileAdvBodyAux embA unitBasePC (unitBasePC + p₂.length + 1)
        (unitBasePC + p₂.length + 1 + 5 * (advQuerySitesAux 0 p₂).length) faultPC
        p₂.length 0 0 p₂ ++
      compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qRouterPC 0
        (advQuerySitesAux 0 p₂) ++
      compileHaltStubs embA regAPtr regALen hDonePC (advHaltSitesAux 0 p₂)).length =
      p₂.length + 1 + 5 * (advQuerySitesAux 0 p₂).length + 3 * (advHaltSitesAux 0 p₂).length := by
      simp [compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]; omega
    rw [hL012] at hP3
    have hEqD : unitBasePC + (p₂.length + 1 + 5 * (advQuerySitesAux 0 p₂).length +
        3 * (advHaltSitesAux 0 p₂).length) = dispPC := by unfold dispPC advDispBasePC; omega
    rwa [hEqD] at hP3
  let c_start : RAMCfg (linkRegs rChain r_A) :=
    { pc := unitBasePC, data := ⟨c_in.data.regs, Function.update c_in.data.mem 0 0⟩,
      time := c_in.time + 1, queries := c_in.queries, touched := insert 0 c_in.touched }
  have hEx0 : ramExec (spec := spec_out) w p maxTime c_in =
      ramExec (spec := spec_out) w p maxTime c_start := by
    simpa [c_start, unitBasePC, hpcIn] using
      exec_store (spec := spec_out) c_in (by rw [hpcIn]; exact hProgStore 0 (by simp))
        hGIn.hZero hGIn.hZero (by omega)
  have hGStart : GlobalStateInv w c_start :=
    { hZero := hGIn.hZero, hOne := hGIn.hOne, hW := hGIn.hW,
      hMemFits := fun a => by
        dsimp only [c_start]; by_cases ha : a = 0
        · subst ha; exact Nat.two_pow_pos w
        · rw [Function.update_of_ne ha]; exact hGIn.hMemFits a
      hTouched := fun a ha => by
        rcases Finset.mem_insert.1 ha with rfl | ha0
        · omega
        · exact hGIn.hTouched a ha0
      hCapsFit := hGIn.hCapsFit }
  have hPStart : parentInv st₀ c_start :=
    hParentPres hPIn (fun _ _ => rfl) fun addr hM => by
      dsimp only [c_start]; rw [Function.update_of_ne]
      rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · unfold slotBase at h1; omega
      · unfold slotBase at h1; omega
  have hLoad0 : ramLoad w snap₁ ([] : List Bool) =
      some { pc := 0, data := ⟨snap₁.data.regs, writeWords snap₁.data.mem 0 [0]⟩,
             time := 0, queries := 0, touched := snap₁.touched ∪ Finset.range 1 } := by
    unfold ramLoad
    have hF0 : Fits w 0 := Nat.two_pow_pos w
    have hF1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
    simp [packBits_nil, hF0, hF1]
  let c_A₀ : RAMCfg r_A :=
    { pc := 0, data := ⟨snap₁.data.regs, writeWords snap₁.data.mem 0 [0]⟩,
      time := 0, queries := 0, touched := snap₁.touched ∪ Finset.range 1 }
  have hEvalEq : (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        p₂ T₂ snap₁ [] >>= fun out => pure (decodeOrDefault dOut out)) =
      (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A₀ >>= fun res =>
        match res with
        | some (out, _) => pure (decodeOrDefault dOut out)
        | none => pure (decodeOrDefault dOut [])) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad0]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
    exact bind_congr fun res => by cases res <;> rfl
  have hQB_exec0 : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
        (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A₀))
      (fun q => q matches .inr (.inr _)) q_sm := by
    have hPhaseBind : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ snap₁ []) =
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
        (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A₀) >>= fun res =>
        match res with
        | some (out, c) => pure (out, ⟨c.data, c.touched⟩)
        | none => pure ([], RAMSnapshot.empty r_A)) := by
      unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad0, simulateQ_bind]
      exact bind_congr fun res => by cases res <;> simp
    rw [hPhaseBind] at hQB_sm; exact isQueryBoundP_fst_of_bind_hyb hQB_sm
  obtain ⟨c_A₀_raw, hLoadRaw, hH₀_raw⟩ := hHalts₂
  rw [hLoad0, Option.some.injEq] at hLoadRaw; subst hLoadRaw
  have hC₀ := hCanon₂ c_A₀ hLoad0
  have hW₀ := hWords₂ c_A₀ hLoad0
  have hFitsA₀ : RAMDataFits w c_A₀.data := ramDataFits_ramLoad hFitsSnap₁ hLoad0
  rw [hEx0, hEvalEq, simulateQ_bind, foldSub_bind]
  have hInjA : Function.Injective embA := fA_injective
  have hNodupSys : List.Nodup
      ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))) := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
      ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩
  have hDisjSysA : ∀ j : Fin r_A,
      embA j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) := fun j => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, embA]
    exact ⟨(sysReg_ne_fA 10 (by decide) j).symm, (sysReg_ne_fA 11 (by decide) j).symm,
      (sysReg_ne_fA 12 (by decide) j).symm, (sysReg_ne_fA 13 (by decide) j).symm⟩
  suffices hLoop : ∀ (fuel : ℕ) (c_A : RAMCfg r_A)
      (c_L : RAMCfg (linkRegs rChain r_A)) (st : σ_ext) (c0 c1 qSmRem wRem qMpUsed : ℕ),
      RAMDataFits w c_A.data →
      ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp ansMPS
        (fun s => ∀ a ∈ s, a < 4 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (fun rawLen bs =>
          match bs with
          | false :: _ => True
          | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
        p₂ T₂ ansMPS fuel c_A →
      ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ ansMPS fuel wRem c_A →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
          (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A))
        (fun q => q matches .inr (.inr _)) qSmRem →
      qMpUsed ≤ c₂ → GlobalStateInv w c_L → parentInv st c_L →
      c_L.data.regs (capReg 0) = c0 → c_L.data.regs (capReg 1) = c1 →
      c_L.pc = unitBasePC + c_A.pc →
      (∀ j : Fin r_A, c_L.data.regs (embA j) = c_A.data.regs j) →
      (∀ a < 4 * bankSz w, c_L.data.mem a = c_A.data.mem a) →
      c_L.time + ((T₂ - c_A.time) + (q_sm + c₂ - c_A.queries) * hybPrimQueryGlue +
        qSmRem * stage2SessExtraGlue n_sess nAns + 12 * wRem + 10) + parentReserve st ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final c0 c1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub HE.simMPrim stepGame
          (fun res st' =>
            foldSub HE.simMPrim stepGame K_halt
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                (match res with
                 | some (out, _) => pure (decodeOrDefault dOut out)
                 | none => pure (decodeOrDefault dOut []))) st')
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A)) st) by
    exact hLoop T₂ c_A₀ c_start st₀ cap0 cap1 q_sm W₂ 0 hFitsA₀ hH₀_raw hC₀ hW₀ hQB_exec0
      (Nat.zero_le _) hGStart hPStart hCap0In hCap1In (by simp [c_start, c_A₀])
      (fun j => hSnapIn.2 j)
      (fun a ha => by
        dsimp only [c_start, c_A₀]; by_cases ha0 : a = 0
        · subst ha0; rfl
        · rw [Function.update_of_ne ha0, writeWords_out _ 0 [0] a (by simp; omega)]
          exact hSnapIn.1 a ha)
      (by dsimp only [c_start, c_A₀]; simp only [Nat.sub_zero]; omega)
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c_A c_L st c0 c1 qSmRem wRem qMpUsed hFitsA hH hC hW hQB hMpLe hGL hPL
        hC0 hC1 hpcL hRegs hMem hTime
      have hTime10 : c_L.time + 10 ≤ maxTime :=
        le_trans (le_trans (Nat.add_le_add_left (Nat.le_add_left 10 _) c_L.time)
          (Nat.le_add_right _ (parentReserve st))) hTime
      rcases adv_step_classify_at (MPrimGA ℓ Pt + SessGA ℓ) spec_out embA hInjA
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB hNodupSys hDisjSysA
          (maxTime_L := maxTime) (faultPC := faultPC) hProgUnit hH hpcL hRegs hMem with
        ⟨c_A', hSW, hH', hts, hqs, hStepL⟩ |
        ⟨d, s, c_A_next, hpA, hPreT, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_sum, rem, hpA, ⟨hk, hSite⟩, hPreQ, hPreT, hFitInA,
          hIcoIn, hUnpL, hDec, hAnsA, hStubL⟩ |
        ⟨ptr, len, outBits, c_A', hpA, hSW, hts, hUnpH, hPreT, hFitH, hIcoH, hPost, hStubL⟩
      · have hcAT_lt : c_A.time < T₂ := by
          cases fuel with
          | zero => exact False.elim hH'
          | succ _ => have := hH'.1; clear * - this hts; omega
        obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', _, hTcL'⟩ :=
          hStepL (by clear * - hTime10; omega)
        have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A =
            ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A' := by
          rw [ramExec_step w p₂ T₂ c_A hcAT_lt, hSW, pure_bind]
        have hFitsA' : RAMDataFits w c_A'.data :=
          ramDataFits_of_stepWithin_hyb hFitsA (by rw [hSW]; simp)
        have hC' := ramCanonQueriesBufAt_of_det hC hSW
        have hW' : ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ ansMPS fuel wRem c_A' := by
          have hWStep := hW (.next c_A') (by rw [hSW]; simp [supportAnsAt])
          have hDiff0 : c_A'.time - c_A.time - 1 = 0 := by omega
          dsimp only [ramMPrimWordsAt] at hWStep
          rcases hp : p₂[c_A.pc]? with _ | ins
          · simp only [hp] at hWStep; exact hWStep
          · simp only [hp] at hWStep
            cases ins with
            | query p1 l1 o1 ol1 =>
                by_cases hHd : (unpackWords w c_A.data.mem (c_A.data.regs p1)
                    (c_A.data.regs l1)).head? = some false
                · simp only [hHd, ↓reduceIte, hDiff0, Nat.sub_zero] at hWStep; exact hWStep.2
                · simp only [hHd, ↓reduceIte] at hWStep; exact hWStep
            | _ => exact hWStep
        have hGL' : GlobalStateInv w c_L' :=
          { hZero := (hFrR regZero fun j => sysReg_ne_fA 0 (by decide) j).trans hGL.hZero
            hOne := (hFrR regOne fun j => sysReg_ne_fA 1 (by decide) j).trans hGL.hOne
            hW := (hFrR regW fun j => sysReg_ne_fA 2 (by decide) j).trans hGL.hW
            hMemFits := fun a => by
              by_cases ha : a < 4 * bankSz w
              · rw [hMem' a ha]; exact hFitsA'.2 a
              · rw [hMemO a (by omega)]; exact hGL.hMemFits a
            hTouched := fun a ha => by
              rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI
              · exact hGL.hTouched a ha0
              · simp only [Finset.mem_Ico] at haI; omega
            hCapsFit := fun cls => by
              rw [hFrR (capReg cls) fun j => capReg_ne_fA cls j]; exact hGL.hCapsFit cls }
        have hPL' : parentInv st c_L' :=
          hParentPres hPL (fun rg hS => hFrR rg fun j => isSavedAbove_ne_fA hS j)
            (fun addr hM => hMemO addr (by
              rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · omega
              · unfold slotBase at h1; omega
              · unfold slotBase at h1; omega))
        rw [hExL, hExA]
        exact ih c_A' c_L' st c0 c1 qSmRem wRem qMpUsed hFitsA' hH' hC' hW'
          (by rwa [← hExA]) hMpLe hGL' hPL'
          ((hFrR (capReg 0) fun j => capReg_ne_fA 0 j).trans hC0)
          ((hFrR (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
          hpcL' hRegs' hMem' (by rw [hts, hqs]; clear * - htL' hcAT_lt hTime; omega)
      · have hcAT_lt : c_A.time < T₂ := by clear * - hPreT; omega
        obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by clear * - hTime10; omega)
        have hSimL : simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_L) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
              (.inl (c_A.data.regs s))) >>= fun v =>
            simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (ramExec (spec := spec_out) w p maxTime (c_L_next v))) := by
          rw [hExL, simulateQ_bind]; simp [restrictAnsAt]
        have hSimR : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (.inl (c_A.data.regs s))) >>= fun v =>
            simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (c_A_next v))) := by
          rw [ramExec_step w p₂ T₂ c_A hcAT_lt, hSW, bind_assoc, simulateQ_bind]
          simp [restrictAnsAt]
        have hQBr : ∀ v, IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (c_A_next v)))
            (fun q => q matches .inr (.inr _)) qSmRem := by
          rw [hSimR, isQueryBoundP_query_bind_iff] at hQB; intro v; simpa using hQB.2 v
        rw [hSimL, hSimR, foldSub_bind]
        refine CoupPureQB.query_inl (P0 := liftPred (clsP 0)) (P1 := liftPred (clsP 1))
          (c_A.data.regs s) rfl rfl _ _ fun v => ?_
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htv, _, hTcv⟩ := hBrL v
        have hFitsAv : RAMDataFits w (c_A_next v).data := ramDataFits_of_stepWithin_hyb hFitsA
          (by rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩)
        have hCv := ramCanonQueriesBufAt_of_rand hC hSW v
        have hWv : ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ ansMPS fuel wRem
            (c_A_next v) := by
          have hStepV := hW (.next (c_A_next v)) (by
            unfold supportAnsAt; rw [hSW, simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, by simp [restrictAnsAt], by simp⟩)
          simpa [hpA] using hStepV
        have hGLv : GlobalStateInv w (c_L_next v) :=
          { hZero := (hFrv regZero fun j => sysReg_ne_fA 0 (by decide) j).trans hGL.hZero
            hOne := (hFrv regOne fun j => sysReg_ne_fA 1 (by decide) j).trans hGL.hOne
            hW := (hFrv regW fun j => sysReg_ne_fA 2 (by decide) j).trans hGL.hW
            hMemFits := fun a => by rw [hMemv]; exact hGL.hMemFits a
            hTouched := fun a ha => by rw [hTcv] at ha; exact hGL.hTouched a ha
            hCapsFit := fun cls => by
              rw [hFrv (capReg cls) fun j => capReg_ne_fA cls j]; exact hGL.hCapsFit cls }
        have hMemAv : ∀ a < 4 * bankSz w, (c_L_next v).data.mem a = (c_A_next v).data.mem a := by
          intro a ha
          have hMemEqA : (c_A_next v).data.mem = c_A.data.mem := by
            unfold ramStepWithin ramStep at hSW
            simp only [hpA, ramInstrPreCost, hPreT, ↓reduceIte, bind_assoc] at hSW
            have hMemS : RAMStep.next (c_A_next v) ∈
                support ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ))
                  (.inl (c_A.data.regs s)) : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) _) >>=
                  fun u => pure (.next (c_A_next u))) := by
              rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
            rw [← hSW, mem_support_bind_iff] at hMemS
            obtain ⟨u, _, hPure⟩ := hMemS
            by_cases hFitU : Fits w u.val
            · by_cases hT2 : c_A.time + 1 ≤ T₂
              · simp [hFitU, hT2, RAMData.set] at hPure; rw [hPure]
              · omega
            · simp [hFitU] at hPure
          rw [hMemv, hMemEqA, hMem a ha]
        exact ih (c_A_next v) (c_L_next v) st c0 c1 qSmRem wRem qMpUsed hFitsAv (hHv v) hCv hWv
          (hQBr v) hMpLe hGLv
          (hParentPres hPL (fun rg hS => hFrv rg fun j => isSavedAbove_ne_fA hS j)
            (fun addr _ => congrFun hMemv addr))
          ((hFrv (capReg 0) fun j => capReg_ne_fA 0 j).trans hC0)
          ((hFrv (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1)
          hpcLv hRegsv hMemAv (by rw [(hTQv v).1, (hTQv v).2]; clear * - htv hcAT_lt hTime; omega)
      · have hcAT_lt : c_A.time < T₂ := by clear * - hPreT; omega
        have hFitK : Fits w k := lt_trans hk hSitesLt
        have hTime500 : c_L.time + 500 ≤ maxTime := hs2_time500 hPreQ hTime
        obtain ⟨c_q, hExStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRIQ, hFrQ⟩ :=
          hStubL hFitK (by clear * - hTime10; omega)
        have hGL_q : GlobalStateInv w c_q :=
          { hZero := (hFrQ regZero (by simp [sysReg, Fin.ext_iff])).trans hGL.hZero
            hOne := (hFrQ regOne (by simp [sysReg, Fin.ext_iff])).trans hGL.hOne
            hW := (hFrQ regW (by simp [sysReg, Fin.ext_iff])).trans hGL.hW
            hMemFits := fun a => by rw [hmemQ]; exact hGL.hMemFits a
            hTouched := fun a ha => by rw [htcQ] at ha; exact hGL.hTouched a ha
            hCapsFit := fun cls => by
              rw [hFrQ (capReg cls) (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)⟩)]
              exact hGL.hCapsFit cls }
        let nextA : (q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain) →
            (MPrimGA ℓ Pt + SessGA ℓ).Range q' → RAMCfg r_A := fun q' a =>
          let bits := BitCodec.encode (⟨q', a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
          let ws := packBits w bits
          { pc := c_A.pc + 1,
            data := ⟨Function.update c_A.data.regs outLen bits.length,
              writeWords c_A.data.mem (c_A.data.regs outR) ws⟩,
            time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length,
            queries := c_A.queries + 1,
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
        have hSW_q : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₂ p₂ c_A =
            (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inr q_sum)) >>= fun a =>
              let b := BitCodec.encode (⟨q_sum, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
              if Fits w b.length ∧ Fits w (c_A.data.regs outR + (packBits w b).length) then
                if (nextA q_sum a).time ≤ T₂ then pure (.next (nextA q_sum a)) else pure .fault
              else pure .fault) := by
          have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T₂ := by omega
          unfold ramStepWithin ramStep
          simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitInA, hDec, bind_assoc]
          refine bind_congr fun a => ?_
          dsimp only [nextA]
          by_cases h1 : Fits w (BitCodec.encode (⟨q_sum, a⟩ :
              Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length ∧
              Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨q_sum, a⟩ :
                Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length)
          · by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
                (packBits w (BitCodec.encode (⟨q_sum, a⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ T₂
            · simp [h1, h2, Finset.union_assoc]
            · simp [h1, h2]
          · simp [h1]
        have hSimQ : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (.inr q_sum)) >>= fun ans =>
            simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (nextA q_sum ans.1))) := by
          rw [ramExec_step w p₂ T₂ c_A hcAT_lt, hSW_q, bind_assoc, simulateQ_bind]
          simp only [simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
            Function.comp, pure_bind]
          refine bind_congr fun ans => ?_
          obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA ans.1 ans.2
          have hBoth : Fits w (BitCodec.encode (⟨q_sum, ans.1⟩ :
              Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length ∧
              Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨q_sum, ans.1⟩ :
                Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) := ⟨hFB, hFO⟩
          dsimp only [nextA] at hTA ⊢; simp [hBoth, hTA]
        have hHC_Z : regZero ≠ regHubCaller (r_A := r_A) hrChain := sysReg_ne_fR 0 (by decide) _
        have hHC_O : regOne ≠ regHubCaller (r_A := r_A) hrChain := sysReg_ne_fR 1 (by decide) _
        have hHC_AP : regAPtr ≠ regHubCaller (r_A := r_A) hrChain := sysReg_ne_fR 10 (by decide) _
        have hHC_T1 : regHubCaller (r_A := r_A) hrChain ≠ regTmp1 := (sysReg_ne_fR 16 (by decide) _).symm
        have hFuelLeW := advDispFuel_le_of_lt_pow hw1 hSitesLt
        have hLeafK := getElem_advDispLeaves_hyb embA unitBasePC (advQuerySitesAux 0 p₂) hk hSite
        rcases q_sum with pq | sq
        · obtain ⟨tl, hBsFalse, _⟩ := head_false_of_decode_inl_hyb hDec
          have hPosWIn : 0 < wordsFor w (c_A.data.regs len) := by
            have hLenPos : 0 < c_A.data.regs len := by
              have := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
              rw [hBsFalse] at this; simp at this; omega
            unfold wordsFor; simp [show ¬ w = 0 by omega]; omega
          have hPtrLt4B := hIcoIn (c_A.data.regs ptr)
            (Finset.mem_Ico.2 ⟨le_rfl, by clear * - hPosWIn; omega⟩)
          obtain ⟨c_rtr, hExRtr, hpcRtr, hHCRtr, hFrRtr, hmemRtr, _, htcRtr, htRtr⟩ :=
            qRouter2Code_exec (spec := spec_out) (maxTime := maxTime) hw1
              hHC_Z hHC_O hHC_AP hHC_T1 (Nat.two_pow_pos w) hProgRtr c_q hpcQ
              hGL_q.hZero hGL_q.hOne (by rw [hmemQ, hAPQ, hALQ, hUnpL, hBsFalse])
              (by clear * - htQ hTime500; omega)
          simp only [Bool.false_eq_true, ↓reduceIte] at hpcRtr
          have hGL_rtr : GlobalStateInv w c_rtr :=
            { hZero := (hFrRtr regZero hHC_Z (sysReg_ne (by decide))).trans hGL_q.hZero
              hOne := (hFrRtr regOne hHC_O (sysReg_ne (by decide))).trans hGL_q.hOne
              hW := (hFrRtr regW (sysReg_ne_fR 2 (by decide) _) (sysReg_ne (by decide))).trans hGL_q.hW
              hMemFits := fun a => by rw [hmemRtr]; exact hGL_q.hMemFits a
              hTouched := fun a ha => by
                rw [htcRtr] at ha; rcases Finset.mem_insert.1 ha with rfl | ha0
                · rw [hAPQ]; omega
                · exact hGL_q.hTouched a ha0
              hCapsFit := fun cls => by
                rw [hFrRtr (capReg cls) (capReg_ne_fR cls _)
                  (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))]
                exact hGL_q.hCapsFit cls }
          have hAPRtr : c_rtr.data.regs regAPtr = c_A.data.regs ptr :=
            (hFrRtr regAPtr hHC_AP (sysReg_ne (by decide))).trans hAPQ
          have hALRtr : c_rtr.data.regs regALen = c_A.data.regs len :=
            (hFrRtr regALen (sysReg_ne_fR 11 (by decide) _) (sysReg_ne (by decide))).trans hALQ
          have hAORtr : c_rtr.data.regs regAOut = c_A.data.regs outR :=
            (hFrRtr regAOut (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))).trans hAOQ
          have hRIRtr : c_rtr.data.regs regRetIdx = k :=
            (hFrRtr regRetIdx (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))).trans hRIQ
          have hC0Rtr : c_rtr.data.regs (capReg 0) = c0 :=
            (hFrRtr (capReg 0) (capReg_ne_fR 0 _)
              (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))).trans
              ((hFrQ (capReg 0) (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC0)
          have hC1Rtr : c_rtr.data.regs (capReg 1) = c1 :=
            (hFrRtr (capReg 1) (capReg_ne_fR 1 _)
              (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))).trans
              ((hFrQ (capReg 1) (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC1)
          have hQB_pq : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
              IsQueryBoundP
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                  (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (nextA (.inl pq) a)))
                (fun q => q matches .inr (.inr _)) qSmRem := by
            rw [hSimQ, isQueryBoundP_query_bind_iff] at hQB
            intro a ha; simpa using hQB.2 ⟨a, (shortAnsAt_sum_inl_iff _ _ pq a).2 ha⟩
          have hW_pq : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
              let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
              let dw := wordsFor w (c_A.data.regs len) + (packBits w bits).length
              dw ≤ wRem ∧ ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ ansMPS fuel
                (wRem - dw) (nextA (.inl pq) a) := by
            intro a ha
            have hS := (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns) pq a).2 ha
            obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA a hS
            have hInSupp : RAMStep.next (nextA (.inl pq) a) ∈
                supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
                  (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₂ p₂ c_A) := by
              unfold supportAnsAt; rw [hSW_q, simulateQ_bind, mem_support_bind_iff]
              refine ⟨a, by simp [restrictAnsAt]; exact hS, ?_⟩
              have hBoth : Fits w (BitCodec.encode (⟨.inl pq, a⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length ∧
                  Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ :
                    Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) := ⟨hFB, hFO⟩
              dsimp only [nextA] at hTA ⊢; simp [hBoth, hTA]
            have hWStep := hW (.next (nextA (.inl pq) a)) hInSupp
            simp only [hpA, hBsFalse, List.head?_cons, ↓reduceIte] at hWStep
            have hDiff : (nextA (.inl pq) a).time - c_A.time - 1 =
                wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length := by
              dsimp only [nextA]; omega
            rwa [hDiff] at hWStep
          rw [hExStub, hExRtr, hSimQ, foldSub_bind]
          change CoupPureQB _ _ _ c0 c1 _
            (HE.simMPrim pq >>= fun ans =>
              foldSub HE.simMPrim stepGame _
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                  (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (nextA (.inl pq) ans.1))) st)
          intro hB0 hB1
          obtain ⟨hPos0, hNextQB⟩ := HE.hSimQB pq _ c0 c1 hB0 hB1
          have hCallerLt : 0 < ([basePC + 1 + unitLen + 39] ++ extraRets).length := by simp
          obtain ⟨⟨a_ne, ha_ne⟩⟩ := hMpNE pq
          obtain ⟨hDwLe_ne, _⟩ := hW_pq a_ne ha_ne
          obtain ⟨nextH, hSimH, hPropsH⟩ :=
            HE.exec_mprim G_geom hMode hCallerLt
              (by simp [primCallPC, qRouterPC, unitBasePC, Nat.add_assoc])
              H hProgCall pq rem c_rtr hGL_rtr hpcRtr hHCRtr (by rw [hC0Rtr]; exact hPos0)
              (by rw [hAPRtr, hALRtr]
                  have hIn := hIcoIn (c_A.data.regs ptr + wordsFor w (c_A.data.regs len) - 1)
                    (Finset.mem_Ico.2 ⟨by clear * - hPosWIn; omega, by clear * - hPosWIn; omega⟩)
                  clear * - hIn hPosWIn; omega)
              (by rw [hALRtr]; exact fits_w_add_of_wf_le hw0 hT₂MulW (by clear * - hPreT; omega))
              (by rw [hALRtr]; clear * - hPreT hT₂LtBank; omega)
              (by rw [hmemRtr, hAPRtr, hALRtr, hmemQ, hUnpL]; exact hDec)
              (fun a ha => by
                dsimp only
                have hS := (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns) pq a).2 ha
                obtain ⟨hFB, hFO, hTA, hIcoOut, _⟩ := hAnsA a hS
                obtain ⟨hDwLe, _⟩ := hW_pq a ha
                dsimp only [nextA] at hTA
                have hF1 : Fits w (w + (BitCodec.encode (⟨.inl pq, a⟩ :
                    Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length) :=
                  fits_w_add_of_wf_le hw0 hT₂MulW (by rw [← packBits_length hw0]; clear * - hTA; omega)
                have hB1 : 1 + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ :
                    Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ bankSz w := by
                  clear * - hTA hT₂LtBank; omega
                have hOut1 : c_rtr.data.regs regAOut + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ :
                    Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ 4 * bankSz w := by
                  rw [hAORtr]
                  have hPosPB := packBits_inl_length_pos_hyb hw0 pq a
                  have hInO := hIcoOut (c_A.data.regs outR + (packBits w (BitCodec.encode
                      (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length - 1)
                    (Finset.mem_Ico.2 ⟨by clear * - hPosPB; omega, by clear * - hPosPB; omega⟩)
                  clear * - hInO hPosPB; omega
                have hTm1 : c_rtr.time + 70 + 2 * (0 + 1) + 12 * wordsFor w (c_rtr.data.regs regALen) +
                    12 * (packBits w (BitCodec.encode (⟨.inl pq, a⟩ :
                    Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ maxTime := by
                  rw [hALRtr]; exact hs2_mp_pre1 htRtr htQ hPreQ hDwLe hTime
                exact ⟨hF1, hB1, hOut1, hTm1⟩)
              (by rw [hALRtr]; exact hs2_mp_pre2 htRtr htQ hPreQ hDwLe_ne hTime)
          rw [hSimH]
          refine CoupPure.bind (CoupPure.refl (HE.simMPrim pq)) fun ans₁ ans₂ hAnsEq => ?_
          subst hAnsEq
          obtain ⟨hGL_nh, hpc_nh, hOL_nh, _, _, hC0_nh, hSaved_nh, hMemIn_nh, hMemOut_nh, _, ht_nh⟩ :=
            hPropsH ans₁
          have hS := (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns) pq ans₁.1).2 ans₁.2
          obtain ⟨hFB, hFO, hTA, hIcoOut, hHNext⟩ := hAnsA ans₁.1 hS
          have hCNext := hC.2 (.next (nextA (.inl pq) ans₁.1)) (by
            unfold supportAnsAt; rw [hSW_q, simulateQ_bind, mem_support_bind_iff]
            refine ⟨ans₁.1, by simp [restrictAnsAt]; exact hS, ?_⟩
            have hBoth : Fits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ :
                Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length ∧
                Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) := ⟨hFB, hFO⟩
            dsimp only [nextA] at hTA ⊢; simp [hBoth, hTA])
          obtain ⟨hDwLe, hWNext⟩ := hW_pq ans₁.1 ans₁.2
          let bits := BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
          have hTime_nh : (nextH ans₁).time + (2 * w + 6) ≤ maxTime := by
            rw [hALRtr] at ht_nh
            exact hs2_mp_nh_time ht_nh htRtr htQ G_geom.hw_hi hPreQ hDwLe hTime
          have hRI_nh : (nextH ans₁).data.regs regRetIdx = k :=
            (hSaved_nh regRetIdx (isHubSavedReg_regRetIdx hrChain 0)
              (sysReg_ne_fR 13 (by decide) _)).trans hRIRtr
          obtain ⟨c_d, hExPost, hGL_d, _, hmemD, _, hValD, hFrAll, htD⟩ :=
            hybPostHub_exec (spec_out := spec_out) hw1 hSitesLt hk hLeafK hProgPR hProgDisp
              (nextH ans₁) bits.length hGL_nh hpc_nh hOL_nh hRI_nh hTime_nh
          have hPL_d : parentInv st c_d :=
            hParentPres hPL
              (fun rg hS0 => by
                rw [hFrAll rg
                  (isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                    ⟨by decide, by decide, by decide, by decide⟩)
                  (isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                    ⟨by decide, by decide, by decide, by decide⟩)
                  (isSavedAbove_ne_fA hS0 _),
                  hSaved_nh rg (isHubSavedReg_of_isSavedAbove hS0)
                    (isSavedAbove_ne_low_fR hS0 ⟨3, by decide⟩ (by decide)),
                  hFrRtr rg (isSavedAbove_ne_low_fR hS0 ⟨0, by decide⟩ (by decide))
                    (isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                      ⟨by decide, by decide, by decide, by decide⟩),
                  hFrQ rg (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                    exact ⟨isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                        ⟨by decide, by decide, by decide, by decide⟩,
                      isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                        ⟨by decide, by decide, by decide, by decide⟩,
                      isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                        ⟨by decide, by decide, by decide, by decide⟩,
                      isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                        ⟨by decide, by decide, by decide, by decide⟩⟩)])
              (fun addr hM => by
                rw [hmemD, hMemOut_nh addr (isSavedMemAbove_not_hub G_geom hM)
                  (by rw [hAORtr]; exact isSavedMemAbove_disj_ico4B_hyb G_geom hIcoOut hM),
                  hmemRtr, hmemQ])
          have hRegsD : ∀ j : Fin r_A, c_d.data.regs (embA j) = (nextA (.inl pq) ans₁.1).data.regs j := by
            intro j; dsimp only [nextA]; by_cases hj : j = outLen
            · subst hj; rw [Function.update_self, hValD]
            · rw [Function.update_of_ne hj,
                hFrAll (embA j) (sysReg_ne_fA 16 (by decide) j).symm
                  (sysReg_ne_fA 20 (by decide) j).symm (fun hEq => hj (hInjA hEq)),
                hSaved_nh (embA j) (isHubSavedReg_fA hrChain 0 j) (fR_ne_fA _ j).symm,
                hFrRtr (embA j) (fR_ne_fA _ j).symm (sysReg_ne_fA 16 (by decide) j).symm,
                hFrQ (embA j) (hDisjSysA j), hRegs j]
          have hMemD : ∀ a < 4 * bankSz w, c_d.data.mem a = (nextA (.inl pq) ans₁.1).data.mem a := by
            intro a ha; dsimp only [nextA]
            by_cases hIn : c_A.data.regs outR ≤ a ∧ a < c_A.data.regs outR + (packBits w bits).length
            · have hk' : a - c_A.data.regs outR < (packBits w bits).length := by omega
              have hEqA : a = c_A.data.regs outR + (a - c_A.data.regs outR) := by omega
              have hEqRtr : c_rtr.data.regs regAOut + (a - c_A.data.regs outR) = a := by
                rw [hAORtr]; omega
              rw [hmemD]; conv_lhs => rw [← hEqRtr, hMemIn_nh _ hk']
              conv_rhs => rw [hEqA, writeWords_in _ _ _ _ hk']
            · dsimp only [bits] at hIn
              rw [hmemD, hMemOut_nh a (Or.inl (by unfold hubBuf1Addr; omega))
                (by rw [hAORtr]; omega), hmemRtr, hmemQ, writeWords_out _ _ _ _ (by omega), hMem a ha]
          rw [hExPost]
          exact ih (nextA (.inl pq) ans₁.1) c_d st (c0 - 1) c1 qSmRem
            (wRem - (wordsFor w (c_A.data.regs len) + (packBits w bits).length))
            (min c₂ (qMpUsed + 1)) (ramDataFits_queryNext_hyb hFitsA outLen outR bits hFB)
            hHNext hCNext hWNext (hQB_pq ans₁.1 ans₁.2) (Nat.min_le_left _ _) hGL_d hPL_d
            (by rw [hFrAll (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))
                  (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fA 0 _),
                  hC0_nh, hC0Rtr])
            (by rw [hFrAll (capReg 1) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))
                  (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fA 1 _),
                  hSaved_nh (capReg 1) (isHubSavedReg_otherCap hrChain (by decide)) (capReg_ne_fR 1 _),
                  hC1Rtr])
            (by dsimp only [nextA]; omega) hRegsD hMemD
            (by rw [hALRtr] at ht_nh; dsimp only [nextA, bits] at ht_nh hTA ⊢
                exact hs2_mp_ih_rem htD ht_nh htRtr htQ G_geom.hw_hi hFuelLeW hTA hPreQ hDwLe hTime)
            (hNextQB ans₁).1 (hNextQB ans₁).2
        · refine hybStage2_sess_branch HE G_geom p₂ dOut hSlotG hFitTot hSitesLt
            hProgRtr hProgBr hProgDisp
            (by dsimp only [sessBridgePC, postHubPC, primCallPC, qRouterPC, unitBasePC, unitLen, embA]
                clear * -; omega)
            Rel_final parentReserve parentInv hParentPres stepGame K_halt hStepGame
            hFitsA hk hLeafK hPreQ hPreT hFitInA hIcoIn hUnpL hDec
            ((by simpa only [hpA] using hC.1 : _ → _) hPreT)
            hMpLe hPL hC0 hC1 hRegs hMem hTime hExStub hpcQ hmemQ htQ hAPQ hALQ hAOQ hRIQ hFrQ hGL_q
            (fun a ha => let h := hAnsA a ha; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
            hSimQ hQB fun ans c_d st' c0' c1' hRawEq hFitsNext hQBN hGL_d hPL_d hC0_d hC1_d
              hpcD hRegsD hMemD hTimeD => ?_
          have hS := (shortAnsAt_sum_inr_iff (mprimAnsBudget (Pt := Pt) ℓ)
            (fun _ : (SessGA ℓ).Domain => nAns) sq ans.1).2 ans.2
          obtain ⟨hFB, hFO, hTA, _, hHNext⟩ := hAnsA ans.1 hS
          have hInSupp : RAMStep.next (nextA (.inr sq) ans.1) ∈
              supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
                (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₂ p₂ c_A) := by
            unfold supportAnsAt; rw [hSW_q, simulateQ_bind, mem_support_bind_iff]
            refine ⟨ans.1, by simp [restrictAnsAt]; exact hS, ?_⟩
            have hBoth : Fits w (BitCodec.encode (⟨.inr sq, ans.1⟩ :
                Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length ∧
                Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨.inr sq, ans.1⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) := ⟨hFB, hFO⟩
            dsimp only [nextA] at hTA ⊢; simp [hBoth, hTA]
          exact ih (nextA (.inr sq) ans.1) c_d st' c0' c1' (qSmRem - 1) wRem qMpUsed
            hFitsNext hHNext (hC.2 (.next (nextA (.inr sq) ans.1)) hInSupp)
            (by simpa [hpA, hRawEq] using hW (.next (nextA (.inr sq) ans.1)) hInSupp)
            hQBN hMpLe hGL_d hPL_d hC0_d hC1_d hpcD hRegsD hMemD hTimeD
      · have hcAT_lt : c_A.time < T₂ := by clear * - hPreT; omega
        obtain ⟨c_done, hExH, hpcDone, hmemDone, _, htcDone, htDone, hAPDone, hALDone, hFrDone⟩ :=
          hStubL (by clear * - hTime10; omega)
        have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ c_A =
            pure (some (outBits, c_A')) := by rw [ramExec_step w p₂ T₂ c_A hcAT_lt, hSW, pure_bind]
        obtain ⟨y, remB, hDecB⟩ := hPost
        have hDecEq : decodeOrDefault false outBits = decodeOrDefault dOut outBits := by
          unfold decodeOrDefault; rw [hDecB]
        have hGL_done : GlobalStateInv w c_done :=
          { hZero := (hFrDone regZero (by simp [sysReg, Fin.ext_iff])).trans hGL.hZero
            hOne := (hFrDone regOne (by simp [sysReg, Fin.ext_iff])).trans hGL.hOne
            hW := (hFrDone regW (by simp [sysReg, Fin.ext_iff])).trans hGL.hW
            hMemFits := fun a => by rw [hmemDone]; exact hGL.hMemFits a
            hTouched := fun a ha => by rw [htcDone] at ha; exact hGL.hTouched a ha
            hCapsFit := fun cls => by
              rw [hFrDone (capReg cls) (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)⟩)]
              exact hGL.hCapsFit cls }
        rw [hExH, hExA]; simp only [simulateQ_pure, foldSub_pure]; rw [← hDecEq]
        exact hExit (decodeOrDefault false outBits) st c0 c1 qMpUsed c_done hGL_done
          (hParentPres hPL
            (fun rg hS0 => hFrDone rg (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                  ⟨by decide, by decide, by decide, by decide⟩,
                isSavedAbove_ne_sys_work hS0 (by decide) ⟨by decide, by decide, by decide⟩
                  ⟨by decide, by decide, by decide, by decide⟩⟩))
            (fun addr _ => congrFun hmemDone addr))
          ((hFrDone (capReg 0) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
              capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC0)
          ((hFrDone (capReg 1) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
              capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC1)
          hpcDone (by rw [hAPDone, hALDone]; exact hFitH)
          (fun x hx => by rw [hAPDone, hALDone] at hx; exact hIcoH x hx)
          (by rw [hmemDone, hAPDone, hALDone, hUnpH])
          (by have hT10P : c_L.time + 10 + parentReserve st ≤ maxTime :=
                le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_left 10 _) c_L.time)
                  (parentReserve st)) hTime
              clear * - htDone hT10P; omega)
          hMpLe

private theorem ramCanonQueriesWhere_of_halts_le_hyb {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T T' Q S : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hT : T ≤ T') :
    ∀ {fuel fuel' : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S ansB memOK post fuel c →
      ramCanonQueriesWhere W w qBufOK p T ansB fuel c →
      ramCanonQueriesWhere W w qBufOK p T' ansB fuel' c
  | 0, _, _, hH, _ => False.elim hH
  | _ + 1, 0, _, _, _ => trivial
  | fuel + 1, fuel' + 1, c, hH, ⟨hC0, hCNext⟩ => by
      have hStepEq := restrictAnsAt_ramStepWithin_eq_of_halts_le hH hT
      have hNoFault : .fault ∉ supportAnsAt (spec := W) ansB
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := fun hf => hH.2.2.2.2.2 .fault hf
      refine ⟨?_, fun st hst => ?_⟩
      · rcases hp : p[c.pc]? with _ | instr
        · trivial
        · simp only [hp] at hC0 ⊢
          cases instr with
          | query ptr len o ol =>
              intro _; apply hC0; by_contra hNotLe; apply hNoFault
              unfold supportAnsAt ramStepWithin
              have hNotPre : ¬ c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ T := by
                simp only [ramInstrPreCost]; omega
              simp [hp, hNotPre]
          | _ => trivial
      · have hst0 : st ∈ supportAnsAt (spec := W) ansB
            (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
          unfold supportAnsAt at hst ⊢; rwa [← hStepEq]
        cases st with
        | next c' =>
            exact ramCanonQueriesWhere_of_halts_le_hyb hT (hH.2.2.2.2.2 (.next c') hst0)
              (hCNext (.next c') hst0)
        | _ => trivial

def hybSkelOfStage2 {r_A w slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (isCoin : Bool) (midMinus : ℕ) (hMidMinus : 45 ≤ midMinus) (p₂ : RAMProgram r_A) :
    SubSkel r_A where
  numCallers := 1
  mkRetTargets basePC :=
    [basePC + 1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 39]
  hRetLen _ := rfl
  codeLen := (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
    regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 186
  entryOff := 0
  qRetOff := 1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
    regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 132
  hEntryOff := Nat.zero_le _
  hQRetOff := by omega
  mkCode := hybStage2SubCode isCoin w slotWords midMinus p₂
  hCodeLen := hybStage2SubCode_length isCoin w slotWords midMinus p₂
  hRetBounds basePC t ht := by simp only [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by omega⟩
  hProgAllowed basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD _hMid hFlt hGe hGe21 :=
    hybStage2SubCode_progAllowed isCoin w slotWords midMinus p₂ basePC qUpPC hDonePC midPrimPC
      faultPC hQUp hHD hFlt hGe hGe21
  instrBitsBound := 512 * (p₂.map ramInstrBits).sum + 96000
  hInstrBits := hybStage2SubCode_instrBits_le G_geom isCoin hMidMinus p₂
  timeBudget := 0
  queryBudget := 0

open Classical in
private noncomputable def hybAdvSubOfStage2 {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP)
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (midMinus : ℕ) (hMidMinus : 45 ≤ midMinus)
    (hMidPC : ∀ a, AE.PE.midPrimHubPC a = a + midMinus)
    (hSimEq : ∀ pq, HE.simMPrim pq =
      (fun ans => ⟨ans.1, (shortAnsAt_hybCoin_inl_iff pq ans.1).1 ans.2⟩) <$> AE.simAmb (.inl ⟨pq⟩))
    (hCls0 : AE.PE.primCls = 0)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A slotWords T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (p₂ : RAMProgram r_A)
    (hTExecLtBank : T_exec + 1 ≤ bankSz w)
    (hTExecMulW : T_exec * (w + 1) + w < 2 ^ w)
    (hSlotG : wordsFor w (n_sess + nAns + 2) ≤ slotWords)
    (hFitTot : Fits w (n_sess + nAns + 2))
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :
    AdvSub (G := SessGA ℓ) AE (fun _ => nAns) n_sess Unit r_A w slotWords
      (prefixCtxInitP0 w slotWords o) 0 where
  aInLen := 0
  comp _ := liftMPrimToHybS0 w ℓ (stage2Comp p₂ o ())
  hShort _ := by
    refine allGameQueriesShortAt_liftMPrimToHybS0 _ ?_
    rcases o with ⟨_, _ | ⟨snap₁, hReady⟩⟩
    · trivial
    · have hw0 : 0 < w := by have := G_geom.hw_lo; omega
      obtain ⟨T₂, hT₂, c₂, _, W₂, _, _, _, hHalts₂, hCanon₂⟩ := Nat.find_spec hReady.2.2
      exact allGameQueriesShortAt_evalPhase2 hw0 p₂ snap₁ false
        (ramPhaseHaltsStepAt_mono hHalts₂ hT₂ le_rfl le_rfl (fun _ h => h) (fun _ _ h => h))
        (by obtain ⟨c₀, hL₀, hRH⟩ := hHalts₂
            intro c hL; rw [hL₀, Option.some.injEq] at hL; subst hL
            exact ramCanonQueriesWhere_of_halts_le_hyb hT₂ hRH (hCanon₂ c₀ hL₀))
  numCallers := 1
  mkRetTargets basePC :=
    [basePC + 1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 39]
  hRetLen _ := rfl
  codeLen := (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
    regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 186
  entryOff := 0
  qRetOff := 1 + (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
    regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₂).length + 132
  hEntryOff := Nat.zero_le _
  hQRetOff := by omega
  mkCode := hybStage2SubCode HE.isCoin w slotWords midMinus p₂
  hCodeLen := hybStage2SubCode_length HE.isCoin w slotWords midMinus p₂
  hRetBounds basePC t ht := by simp only [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by omega⟩
  hProgAllowed basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD _hMid hFlt hGe hGe21 :=
    hybStage2SubCode_progAllowed HE.isCoin w slotWords midMinus p₂ basePC qUpPC hDonePC midPrimPC
      faultPC hQUp hHD hFlt hGe hGe21
  instrBitsBound := 512 * (p₂.map ramInstrBits).sum + 96000
  hInstrBits := hybStage2SubCode_instrBits_le G_geom HE.isCoin hMidMinus p₂
  timeBudget := hybStage2SubTimeBudget n_sess nAns o
  queryBudget := q_sm
  exec := by
    intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
      hMode H _hCallerFit hProg Rel_final parentReserve parentInv hParentPres
      stepGame K_halt hStepGame hExit _a st₀ cap0 cap1 c_in
      hGIn hInitB hPIn hCap0In hCap1In hpcIn _hUnpA hTimeIn
    rcases o with ⟨ctx, _ | ⟨snap₁, hReady⟩⟩
    · exact False.elim hInitB.1.1
    · obtain ⟨T₂, hT₂, c₂, _, W₂, _, hCostEq, hWords₂, hHalts₂, hCanon₂⟩ :=
        Nat.find_spec (hybReadyEx hReady)
      have hCostDef : hybStage2MinCost (ctx, some ⟨snap₁, hReady⟩) =
          T₂ + c₂ * hybPrimQueryGlue + 12 * W₂ := hCostEq.symm
      rw [hMidPC] at hProg
      rw [foldSub_liftMPrimToHybS0 AE.simAmb HE.simMPrim hSimEq stepGame K_halt]
      have hTreeEq :
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
            (stage2Comp p₂ (ctx, some ⟨snap₁, hReady⟩) ()) =
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
            (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              p₂ T₂ snap₁ [] >>= fun out => pure (decodeOrDefault false out)) := by
        dsimp only [stage2Comp]
        rw [simulateQ_bind, simulateQ_bind, simulateQ_map, simulateQ_map,
          evalRAMPhase_restrictAnsAt_eq_of_halts_le hHalts₂ hT₂]
      rw [hTreeEq]
      have hTimeIn' : c_in.time + (T₂ + (q_sm + c₂) * hybPrimQueryGlue +
          q_sm * stage2SessExtraGlue n_sess nAns + 12 * W₂ + 11) + parentReserve st₀ ≤ maxTime := by
        dsimp only [hybStage2SubTimeBudget] at hTimeIn; rw [hCostDef] at hTimeIn
        rw [Nat.add_mul] ; rw [Nat.mul_add] at hTimeIn; omega
      exact hybStage2Sub_exec_foldQB HE hMpNE G_geom p₂ snap₁ false hReady.1
        (by omega)
        (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ hT₂) w) hTExecMulW)
        hSlotG hFitTot hSitesLt hWords₂ hHalts₂ hCanon₂
        (isQueryBoundP_of_ansAt _ _ _ (hReady.2.1 T₂))
        hMode H hProg Rel_final parentReserve parentInv
        (fun hP hR hM => hParentPres hP (by simpa only [hCls0] using hR) hM)
        stepGame K_halt
        (fun sq st cap0' cap1' bRem _ c_up K_after hSq hGU hPU hC0U hC1U hpcU hOPU hOLU
             hUnpU hTimeU _ hRetK =>
          hStepGame sq st cap0' cap1' bRem 0 c_up K_after hSq hGU hPU hC0U hC1U hpcU hOPU hOLU
            hUnpU hTimeU (Nat.zero_le _) hRetK)
        (fun b st cap0' cap1' _ c_done hGD hPD hC0D hC1D hpcD hFD hIcoD hDecD hTimeD _ =>
          hExit b st cap0' cap1' 0 c_done hGD hPD hC0D hC1D hpcD
            hFD (by simpa using hIcoD) hDecD hTimeD (Nat.zero_le _))
        st₀ cap0 cap1 c_in hGIn hInitB.1.1 hPIn hCap0In hCap1In
        (by simpa using hpcIn) hTimeIn'

noncomputable def hybAdvSubOfStage2_adv {Pt : Type} [BitCodec Pt]
    (w ℓ : ℕ) {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A slotWords T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (p₂ : RAMProgram r_A)
    (hTExecLtBank : T_exec + 1 ≤ bankSz w) (hTExecMulW : T_exec * (w + 1) + w < 2 ^ w)
    (hSlotG : wordsFor w (n_sess + nAns + 2) ≤ slotWords) (hFitTot : Fits w (n_sess + nAns + 2))
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :
    AdvSub (G := SessGA ℓ) (hybAmbEnv_adv w ℓ Pt W_leaf bChal)
      (fun _ => nAns) n_sess Unit r_A w slotWords (prefixCtxInitP0 w slotWords o) 0 :=
  hybAdvSubOfStage2 (hybAmbEnv_adv w ℓ Pt W_leaf bChal) (hybMPrimEnv_adv w ℓ W_leaf bChal)
    81 (by decide) (fun _ => rfl)
    (fun pq => by
      have h1 : (hybAmbEnv_adv w ℓ Pt W_leaf bChal).simAmb (.inl ⟨pq⟩) =
          (fun a : { a : (HybS0 w ℓ Pt + W_leaf).Range (.inl (.inl ⟨pq⟩)) //
              ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal) (.inl (.inl ⟨pq⟩)) a } =>
            (⟨a.1, (shortAnsAt_sum_inl_iff (hybS0CapBudget w ℓ) bChal (.inl ⟨pq⟩) a.1).1 a.2⟩ :
              { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) //
                ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (.inl ⟨pq⟩) a })) <$>
            liftM (OracleSpec.query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
              (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (.inr (.inl (.inl ⟨pq⟩)))) := rfl
      rw [h1, Functor.map_map, map_eq_bind_pure_comp]
      rfl)
    rfl hMpNE G_geom p₂ hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o

noncomputable def hybAdvSubOfStage2_coin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A slotWords T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (p₂ : RAMProgram r_A)
    (hTExecLtBank : T_exec + 1 ≤ bankSz w) (hTExecMulW : T_exec * (w + 1) + w < 2 ^ w)
    (hSlotG : wordsFor w (n_sess + nAns + 2) ≤ slotWords) (hFitTot : Fits w (n_sess + nAns + 2))
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :
    AdvSub (G := SessGA ℓ) (hybCoinTopEnv w ℓ Pt).AE
      (fun _ => nAns) n_sess Unit r_A w slotWords (prefixCtxInitP0 w slotWords o) 0 :=
  hybAdvSubOfStage2 (hybCoinTopEnv w ℓ Pt).AE (hybMPrimEnv_coin w ℓ)
    325 (by decide) (fun _ => rfl)
    (fun pq => rfl)
    rfl hMpNE G_geom p₂ hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o

theorem subMatchesSkel_hybStage2_adv {Pt : Type} [BitCodec Pt]
    (w ℓ : ℕ) {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A slotWords T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (p₂ : RAMProgram r_A)
    (hTExecLtBank : T_exec + 1 ≤ bankSz w) (hTExecMulW : T_exec * (w + 1) + w < 2 ^ w)
    (hSlotG : wordsFor w (n_sess + nAns + 2) ≤ slotWords) (hFitTot : Fits w (n_sess + nAns + 2))
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :
    SubMatchesSkel (hybSkelOfStage2 G_geom false 81 (by decide) p₂)
      (advSubToWhere (hybAdvSubOfStage2_adv w ℓ W_leaf bChal hMpNE G_geom p₂
        hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem subMatchesSkel_hybStage2_coin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A slotWords T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (p₂ : RAMProgram r_A)
    (hTExecLtBank : T_exec + 1 ≤ bankSz w) (hTExecMulW : T_exec * (w + 1) + w < 2 ^ w)
    (hSlotG : wordsFor w (n_sess + nAns + 2) ≤ slotWords) (hFitTot : Fits w (n_sess + nAns + 2))
    (hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w)
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :
    SubMatchesSkel (hybSkelOfStage2 G_geom true 325 (by decide) p₂)
      (advSubToWhere (hybAdvSubOfStage2_coin w ℓ hMpNE G_geom p₂
        hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Hybrid Dynamic Stage-1 `TopPrologue` (`hybPrologueCode`, `hybAdvPrologue`, `hybCoinPrologue`) -/

private def hybPrologueCode {r_A : ℕ}
    (isCoin : Bool) (w slotWords inBitLen callerBase : ℕ) (saveTopSlot28 : Bool)
    (p₁ : RAMProgram r_A) (basePC nextPC afterDPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0
  let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen
  let primCallPC := p1QStubPC + 1
  let postHubPC := primCallPC + 68
  let p1HaltPC := postHubPC + 2
  let dispPC := advDispBasePC p1BasePC p₁
  l3ProloguePreCode w slotWords inBitLen basePC saveTopSlot28 ++
  compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    p1BasePC p1QStubPC p1HaltPC faultPC p₁ ++
  [ .const (regHubCaller hrChain) callerBase ] ++
  hybCallCode isCoin w afterDPC primCallPC postHubPC ++
  [ .copy regSrcB regOutLen, .jump dispPC ] ++
  [ .const regALen 768,
    .const regOutPtr (ctxSlotAddr w slotWords),
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3) ++
  [ .jump nextPC ]

private theorem hybPrologueCode_length {r_A : ℕ}
    (isCoin : Bool) (w slotWords inBitLen callerBase : ℕ) (saveTopSlot28 : Bool)
    (p₁ : RAMProgram r_A) (basePC nextPC afterDPC faultPC : ℕ) :
    let embA := fA (r_R := rChain) (r_A := r_A)
    let preLen := if saveTopSlot28 then 17 else 0
    let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      0 0 0 0 p₁).length
    (hybPrologueCode isCoin w slotWords inBitLen callerBase saveTopSlot28 p₁
      basePC nextPC afterDPC faultPC).length = preLen + unitLen + 97 := by
  intro embA preLen unitLen
  dsimp only [hybPrologueCode]
  have hUL := compileAdvUnit_length_indep p₁ (basePC + preLen)
    (basePC + preLen + unitLen) (basePC + preLen + unitLen + 1 + 68 + 2) faultPC
  simp only [List.length_append, List.length_cons, List.length_nil,
    l3ProloguePreCode_length, hybCallCode_length, streamAppendCode_length]
  dsimp only [embA, preLen, unitLen] at hUL ⊢
  omega

private theorem binTreeAux_progAllowed_inRange_hyb {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regRet regTmp regVal : Fin r) (hTmp : regOK regTmp = true) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      (∀ p ∈ leaves, regOK p.1 = true ∧ tgtOK p.2) →
      (∀ t, basePC ≤ t →
        t ≤ basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length →
        tgtOK t) →
      ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves)
  | _, _, _, [], _, _ => by simp [binTreeAux, InstrAllowed]
  | _, _, _, [(outR, retPC)], hL, _ => by
      obtain ⟨ho, hr⟩ := hL (outR, retPC) (by simp)
      simp [binTreeAux, InstrAllowed, ho, hr]
  | 0, _, _, _ :: _ :: _, _, _ => by simp [binTreeAux, InstrAllowed]
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, hL, hIn => by
      let ls := l₁ :: l₂ :: rest
      let rTree := binTreeAux regRet regTmp regVal fuel (idxBase + ls.length / 2)
        (basePC + 2) (ls.drop (ls.length / 2))
      let lTree := binTreeAux regRet regTmp regVal fuel idxBase
        (basePC + 2 + rTree.length) (ls.take (ls.length / 2))
      have hTotLen : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC ls).length =
          2 + rTree.length + lTree.length := by
        dsimp only [ls, rTree, lTree, binTreeAux]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      change ProgAllowed regOK tgtOK
        ([ .const regTmp (idxBase + ls.length / 2),
           .branch (.lt regRet regTmp) (basePC + 2 + rTree.length) ] ++ rTree ++ lTree)
      refine progAllowed_append
        (progAllowed_append
          (progAllowed_cons.2 ⟨by simp [InstrAllowed, hTmp],
            progAllowed_cons.2 ⟨by
                dsimp [InstrAllowed]
                exact hIn (basePC + 2 + rTree.length) (by omega)
                  (by change _ ≤ basePC + (binTreeAux _ _ _ (fuel + 1) _ _ ls).length; omega),
              progAllowed_nil _ _⟩⟩)
          (binTreeAux_progAllowed_inRange_hyb regRet regTmp regVal hTmp fuel _ (basePC + 2) _
            (fun p hp => hL p (List.mem_of_mem_drop hp))
            (fun t ht1 ht2 => hIn t (by omega)
              (by change _ ≤ basePC + (binTreeAux _ _ _ (fuel + 1) _ _ ls).length
                  change t ≤ basePC + 2 + rTree.length at ht2; omega))))
        (binTreeAux_progAllowed_inRange_hyb regRet regTmp regVal hTmp fuel idxBase _ _
          (fun p hp => hL p (List.mem_of_mem_take hp))
          (fun t ht1 ht2 => hIn t (by omega)
            (by change _ ≤ basePC + (binTreeAux _ _ _ (fuel + 1) _ _ ls).length
                change t ≤ basePC + 2 + rTree.length + lTree.length at ht2; omega)))

private theorem advQuerySitesAux_len_add_hyb {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)),
      (advQuerySitesAux pc xs).length = (advQuerySitesAux 0 xs).length
  | _, [] => rfl
  | pc, instr :: rest => by
      cases instr <;>
        simp [advQuerySitesAux, advQuerySitesAux_len_add_hyb (pc + 1) rest,
          advQuerySitesAux_len_add_hyb 1 rest]

private theorem advHaltSitesAux_len_add_hyb {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)),
      (advHaltSitesAux pc xs).length = (advHaltSitesAux 0 xs).length
  | _, [] => rfl
  | pc, instr :: rest => by
      cases instr <;>
        simp [advHaltSitesAux, advHaltSitesAux_len_add_hyb (pc + 1) rest,
          advHaltSitesAux_len_add_hyb 1 rest]

private theorem mem_advQuerySitesAux_lt_hyb {r_A : ℕ} :
    ∀ (pc₀ : ℕ) (xs : List (RAMInstr r_A)) {s : ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A},
      s ∈ advQuerySitesAux pc₀ xs → s.1 < pc₀ + xs.length
  | _, [], _, h => by simp [advQuerySitesAux] at h
  | pc₀, instr :: rest, s, h => by
      cases instr with
      | query p1 l1 o1 ol1 =>
          simp only [advQuerySitesAux, List.mem_cons] at h
          rcases h with rfl | hRest
          · simp
          · have := mem_advQuerySitesAux_lt_hyb (pc₀ + 1) rest hRest; simp; omega
      | _ =>
          simp only [advQuerySitesAux] at h
          have := mem_advQuerySitesAux_lt_hyb (pc₀ + 1) rest h; simp; omega

private theorem compileAdvBodyAux_progAllowed_inRange_hyb {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r) (hEmb : ∀ j, regOK (embA j) = true)
    (advBasePC qStubsBase hStubsBase faultPC L_A maxPC : ℕ)
    (hLA : advBasePC + L_A ≤ maxPC)
    (hQGe : advBasePC ≤ qStubsBase) (hHGe : advBasePC ≤ hStubsBase)
    (hFault : tgtOK faultPC)
    (hIn : ∀ t, advBasePC ≤ t → t ≤ maxPC → tgtOK t) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      qStubsBase + 5 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ maxPC →
      hStubsBase + 3 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ maxPC →
      ProgAllowed regOK tgtOK
        (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs)
  | _, _, [], _, _ => by simp [compileAdvBodyAux, InstrAllowed, hFault]
  | qOrd, hOrd, instr :: rest, hQBnd, hHBnd => by
      simp only [compileAdvBodyAux, progAllowed_cons]
      cases instr with
      | const d _ | copy d _ | bin _ d _ _ | load d _ | rand d _ =>
          simp only [advQuerySitesAux, advHaltSitesAux,
            advQuerySitesAux_len_add_hyb 1 rest, advHaltSitesAux_len_add_hyb 1 rest] at hQBnd hHBnd
          exact ⟨by simp [InstrAllowed, hEmb d],
            compileAdvBodyAux_progAllowed_inRange_hyb embA hEmb advBasePC qStubsBase hStubsBase
              faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd hOrd rest (by omega) (by omega)⟩
      | store _ _ =>
          simp only [advQuerySitesAux, advHaltSitesAux,
            advQuerySitesAux_len_add_hyb 1 rest, advHaltSitesAux_len_add_hyb 1 rest] at hQBnd hHBnd
          exact ⟨by simp [InstrAllowed],
            compileAdvBodyAux_progAllowed_inRange_hyb embA hEmb advBasePC qStubsBase hStubsBase
              faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd hOrd rest (by omega) (by omega)⟩
      | jump t | branch _ t =>
          simp only [advQuerySitesAux, advHaltSitesAux,
            advQuerySitesAux_len_add_hyb 1 rest, advHaltSitesAux_len_add_hyb 1 rest] at hQBnd hHBnd
          refine ⟨?_, compileAdvBodyAux_progAllowed_inRange_hyb embA hEmb advBasePC qStubsBase
            hStubsBase faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd hOrd rest (by omega) (by omega)⟩
          dsimp only [InstrAllowed]; split_ifs with htLt
          · exact hIn (advBasePC + t) (by omega) (by omega)
          · exact hFault
      | «macro» _ _ _ _ _ =>
          simp only [advQuerySitesAux, advHaltSitesAux,
            advQuerySitesAux_len_add_hyb 1 rest, advHaltSitesAux_len_add_hyb 1 rest] at hQBnd hHBnd
          exact ⟨hFault, compileAdvBodyAux_progAllowed_inRange_hyb embA hEmb advBasePC qStubsBase
            hStubsBase faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd hOrd rest (by omega) (by omega)⟩
      | query p1 l1 o1 ol1 =>
          have hQ' : (advQuerySitesAux 0 (.query p1 l1 o1 ol1 :: rest)).length =
              1 + (advQuerySitesAux 0 rest).length := by
            simp [advQuerySitesAux, advQuerySitesAux_len_add_hyb 1 rest]; omega
          have hH' : (advHaltSitesAux 0 (.query p1 l1 o1 ol1 :: rest)).length =
              (advHaltSitesAux 0 rest).length := by
            simp [advHaltSitesAux, advHaltSitesAux_len_add_hyb 1 rest]
          exact ⟨hIn (qStubsBase + 5 * qOrd) (by omega) (by omega),
            compileAdvBodyAux_progAllowed_inRange_hyb embA hEmb advBasePC qStubsBase hStubsBase
              faultPC L_A maxPC hLA hQGe hHGe hFault hIn (qOrd + 1) hOrd rest (by omega) (by omega)⟩
      | halt p1 l1 =>
          have hQ' : (advQuerySitesAux 0 (.halt p1 l1 :: rest)).length =
              (advQuerySitesAux 0 rest).length := by
            simp [advQuerySitesAux, advQuerySitesAux_len_add_hyb 1 rest]
          have hH' : (advHaltSitesAux 0 (.halt p1 l1 :: rest)).length =
              1 + (advHaltSitesAux 0 rest).length := by
            simp [advHaltSitesAux, advHaltSitesAux_len_add_hyb 1 rest]; omega
          exact ⟨hIn (hStubsBase + 3 * hOrd) (by omega) (by omega),
            compileAdvBodyAux_progAllowed_inRange_hyb embA hEmb advBasePC qStubsBase hStubsBase
              faultPC L_A maxPC hLA hQGe hHGe hFault hIn qOrd (hOrd + 1) rest (by omega) (by omega)⟩

private theorem compileQueryStubsAux_progAllowed_hyb {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC : ℕ)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true)
    (hO : regOK regAOut = true) (hR : regOK regRetIdx = true) (hQH : tgtOK qHandlerPC) :
    ∀ (k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      ProgAllowed regOK tgtOK
        (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites)
  | _, [] => progAllowed_nil _ _
  | k₀, site :: rest => by
      rcases site with ⟨_, _, _, _, _⟩
      simp only [compileQueryStubsAux]
      exact progAllowed_append
        (by simp [Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStub,
              InstrAllowed, hP, hL, hO, hR, hQH])
        (compileQueryStubsAux_progAllowed_hyb embA regAPtr regALen regAOut regRetIdx qHandlerPC
          hP hL hO hR hQH (k₀ + 1) rest)

private theorem compileHaltStubs_progAllowed_hyb {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r) (regAPtr regALen : Fin r) (hHandlerPC : ℕ)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true) (hHH : tgtOK hHandlerPC) :
    ∀ (sites : List (ℕ × Fin r_A × Fin r_A)),
      ProgAllowed regOK tgtOK (compileHaltStubs embA regAPtr regALen hHandlerPC sites)
  | [] => progAllowed_nil _ _
  | site :: rest => by
      rcases site with ⟨_, _, _⟩
      simp only [compileHaltStubs]
      exact progAllowed_append
        (by simp [Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStub,
              InstrAllowed, hP, hL, hHH])
        (compileHaltStubs_progAllowed_hyb embA regAPtr regALen hHandlerPC hP hL hHH rest)

private theorem compileAdvUnit_progAllowed_inRange_hyb {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A)
    (hEmb : ∀ j, regOK (embA j) = true)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true)
    (hO : regOK regAOut = true) (hR : regOK regRetIdx = true) (hTmp : regOK regTmp = true)
    (hQH : tgtOK qHandlerPC) (hHH : tgtOK hHandlerPC) (hFault : tgtOK faultPC)
    (hIn : ∀ t, advBasePC ≤ t →
      t ≤ advBasePC + (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A).length → tgtOK t) :
    ProgAllowed regOK tgtOK
      (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A) := by
  let totLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
    advBasePC qHandlerPC hHandlerPC faultPC p_A).length
  have hTotGe : p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length +
      3 * (advHaltSitesAux 0 p_A).length +
      (binTreeAux regRetIdx regTmp regVal (advDispFuel (advQuerySitesAux 0 p_A).length) 0
        (advBasePC + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length +
          3 * (advHaltSitesAux 0 p_A).length)
        (advDispLeaves embA advBasePC (advQuerySitesAux 0 p_A))).length = totLen := by
    dsimp only [totLen, compileAdvUnit]
    simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
      compileHaltStubs_length]
  dsimp only [compileAdvUnit]
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · exact compileAdvBodyAux_progAllowed_inRange_hyb embA hEmb advBasePC
      (advBasePC + p_A.length + 1)
      (advBasePC + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length)
      faultPC p_A.length (advBasePC + totLen)
      (by omega) (by omega) (by omega) hFault hIn 0 0 p_A (by omega) (by omega)
  · exact compileQueryStubsAux_progAllowed_hyb embA regAPtr regALen regAOut regRetIdx qHandlerPC
      hP hL hO hR hQH 0 _
  · exact compileHaltStubs_progAllowed_hyb embA regAPtr regALen hHandlerPC hP hL hHH _
  · refine binTreeAux_progAllowed_inRange_hyb regRetIdx regTmp regVal hTmp _ 0 _ _ ?_
      (fun t ht1 ht2 => hIn t (by omega) (by omega))
    intro p hp
    simp only [advDispLeaves, List.mem_map] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    have hLt := mem_advQuerySitesAux_lt_hyb 0 p_A hs
    exact ⟨hEmb s.2.2.2.2, hIn (advBasePC + s.1 + 1) (by omega) (by omega)⟩

private theorem hybPrologueCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (isCoin : Bool) (w slotWords inBitLen callerBase : ℕ) (saveTopSlot28 : Bool)
    (p₁ : RAMProgram r_A) (basePC nextPC afterDPC faultPC : ℕ)
    (hNext : tgtOK nextPC)
    (hAfter : ∀ off, off ≤ 447 → tgtOK (afterDPC + off))
    (hFlt : tgtOK faultPC)
    (hIn : ∀ t, basePC ≤ t →
      t ≤ basePC + ((if saveTopSlot28 then 17 else 0) +
        (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 97) →
      tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (hybPrologueCode isCoin w slotWords inBitLen callerBase saveTopSlot28 p₁
        basePC nextPC afterDPC faultPC) := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0
  let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen
  let primCallPC := p1QStubPC + 1
  let postHubPC := primCallPC + 68
  let p1HaltPC := postHubPC + 2
  let dispPC := advDispBasePC p1BasePC p₁
  have hUL := compileAdvUnit_length_indep p₁ p1BasePC p1QStubPC p1HaltPC faultPC
  have hDispLe : dispPC ≤ p1BasePC + unitLen := by
    have hUL0 : unitLen = (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        p1BasePC p1QStubPC p1HaltPC faultPC p₁).length := hUL.symm
    rw [hUL0]
    unfold dispPC advDispBasePC compileAdvUnit
    simp only [List.length_append, compileAdvBodyAux_length,
      compileQueryStubsAux_length, compileHaltStubs_length]
    omega
  have p10 : isProtectedCapReg (regAPtr   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p16 : isProtectedCapReg (regTmp1   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p19 : isProtectedCapReg (regCur    (r_R := rChain) (r_A := r_A)) = false := rfl
  have p20 : isProtectedCapReg (regSrcB   (r_R := rChain) (r_A := r_A)) = false := rfl
  have r16 : (!isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A))) = true := rfl
  have r17 : (!isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A))) = true := rfl
  have r18 : (!isProtectedCapReg (regTmp3 (r_R := rChain) (r_A := r_A))) = true := rfl
  have r19 : (!isProtectedCapReg (regCur  (r_R := rChain) (r_A := r_A))) = true := rfl
  have r20 : (!isProtectedCapReg (regSrcB (r_R := rChain) (r_A := r_A))) = true := rfl
  have pHC : isProtectedCapReg (regHubCaller (r_A := r_A) hrChain) = false := by
    simp [regHubCaller, not_isProtectedCapReg_fR]
  dsimp only [hybPrologueCode]
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_) ?_)
    (by simp [ProgAllowed, InstrAllowed, hNext])
  · cases saveTopSlot28 with
    | false => simp [l3ProloguePreCode, ProgAllowed]
    | true =>
        dsimp only [l3ProloguePreCode]; simp only [↓reduceIte]
        have h3_8 := hIn (basePC + 3 + 8) (by omega)
          (by dsimp only [preLen, unitLen, embA] at *; omega)
        have h3_1 := hIn (basePC + 3 + 1) (by omega)
          (by dsimp only [preLen, unitLen, embA] at *; omega)
        have h11_6 := hIn (basePC + 11 + 6) (by omega)
          (by dsimp only [preLen, unitLen, embA] at *; omega)
        have h11_2 := hIn (basePC + 11 + 2) (by omega)
          (by dsimp only [preLen, unitLen, embA] at *; omega)
        refine progAllowed_append (progAllowed_append ?_ ?_)
          (zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2
            0 (1 + wordsFor w inBitLen) (basePC + 11) r16 r17 h11_2 h11_6)
        · simp [ProgAllowed, InstrAllowed, p10, p14, p11]
        · simp [copyWordsCode, ProgAllowed, InstrAllowed, p19, p16, p17, h3_8, h3_1]
  · exact compileAdvUnit_progAllowed_inRange_hyb embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      p1BasePC p1QStubPC p1HaltPC faultPC p₁
      (fun k => by simp [embA, not_isProtectedCapReg_fA]) rfl rfl rfl rfl rfl
      (hIn p1QStubPC (by dsimp only [p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega)
        (by dsimp only [p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega))
      (hIn p1HaltPC (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega)
        (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega))
      hFlt
      (fun t ht1 ht2 => by
        rw [hUL] at ht2
        exact hIn t (by dsimp only [p1BasePC, preLen] at ht1; omega)
          (by dsimp only [p1BasePC, preLen, unitLen, embA] at ht2 ⊢; omega))
  · simp [ProgAllowed, InstrAllowed, pHC]
  · exact hybCallCode_progAllowed isCoin w afterDPC primCallPC postHubPC
      (hAfter 45 (by decide))
      (hIn postHubPC (by dsimp only [postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega)
        (by dsimp only [postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega))
      (fun t ht1 ht2 => hIn t
        (by dsimp only [primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at ht1; omega)
        (by dsimp only [primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at ht2; omega))
  · have hDispIn : tgtOK dispPC :=
      hIn dispPC (by unfold dispPC advDispBasePC; dsimp only [p1BasePC, preLen]; omega)
        (by dsimp only [p1BasePC, preLen, unitLen, embA] at hDispLe ⊢; omega)
    simpa [ProgAllowed, InstrAllowed, p20, dispPC, p1BasePC, preLen] using hDispIn
  · simp [ProgAllowed, InstrAllowed, p11, p14, p20]
  · exact streamAppendCode_progAllowed regAPtr regALen regOutPtr regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3) r20 r19 r16 r17 r18
      (hIn (p1HaltPC + 3 + 1) (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega)
        (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega))
      (hIn (p1HaltPC + 3 + 15) (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega)
        (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega))
      (hIn (p1HaltPC + 3 + 16) (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega)
        (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega))
      (hIn (p1HaltPC + 3 + 22) (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega)
        (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA]; omega))

private theorem hybPrologueCode_instrBits_le {r_A w slotWords inBitLen callerBase : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin : Bool)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hCallerLt : callerBase < immCapC) (saveTopSlot28 : Bool) (p₁ : RAMProgram r_A)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hEnd : basePC + ((if saveTopSlot28 then 17 else 0) +
      (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 97) + 10 < immCapC)
    (hNext : nextPC < immCapC) (hAfter : afterDPC + 460 < immCapC) (hFlt : faultPC < immCapC) :
    ((hybPrologueCode isCoin w slotWords inBitLen callerBase saveTopSlot28 p₁
      basePC nextPC afterDPC faultPC).map ramInstrBits).sum ≤
    512 * (p₁.map ramInstrBits).sum + 60000 := by
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0
  let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen
  let primCallPC := p1QStubPC + 1
  let postHubPC := primCallPC + 68
  let p1HaltPC := postHubPC + 2
  let dispPC := advDispBasePC p1BasePC p₁
  have h198 : immCapC ≤ 2 ^ 198 := by unfold immCapC; decide
  have hUL := compileAdvUnit_length_indep p₁ p1BasePC p1QStubPC p1HaltPC faultPC
  have hU := compileAdvUnit_instrSum_le_chain p1BasePC p1QStubPC p1HaltPC faultPC p₁
    (by dsimp only [embA, p1BasePC, p1QStubPC, p1HaltPC, postHubPC, primCallPC, preLen, unitLen] at hUL hEnd ⊢
        rw [hUL]; omega)
    (by dsimp only [p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega)
    (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega)
    (by omega)
  have hDispLe : dispPC ≤ p1BasePC + unitLen := by
    have hUL0 : unitLen = (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        p1BasePC p1QStubPC p1HaltPC faultPC p₁).length := hUL.symm
    rw [hUL0]
    unfold dispPC advDispBasePC compileAdvUnit
    simp only [List.length_append, compileAdvBodyAux_length,
      compileQueryStubsAux_length, compileHaltStubs_length]
    omega
  have hDispLt : dispPC < immCapC := by
    dsimp only [p1BasePC, preLen, unitLen, embA] at hDispLe hEnd; omega
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have c768 : (768 : ℕ) < immCapC := by unfold immCapC; decide
  have hT28 : slotBase w slotWords 28 < immCapC := G_geom.slot_lt_immCap (by decide)
  have hCtxLt : ctxSlotAddr w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  have hB4 : 4 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hPreBits : ((l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28).map
      ramInstrBits).sum ≤ 500 * 17 := by
    cases saveTopSlot28 with
    | false => simp [l3ProloguePreCode]
    | true =>
        dsimp only [l3ProloguePreCode]; simp only [↓reduceIte]
        have hNwC : wordsFor w inBitLen < immCapC := by omega
        have h0NwC : 0 + (1 + wordsFor w inBitLen) < immCapC := by omega
        have hSmPre : ProgSmallC
            (([ .const regAPtr 1, .const regOutPtr (slotBase w slotWords 28),
                .const regALen (wordsFor w inBitLen) ] : RAMProgram (linkRegs rChain r_A)) ++
              copyWordsCode regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 (basePC + 3) ++
              zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w inBitLen) (basePC + 11)) :=
          progSmallC_append
            (progSmallC_append
              (by simp [ProgSmallC, InstrSmallC, regSmall_sys, c1, hT28, hNwC])
              (copyWordsCode_progSmallC _ _ _ _ _ _ _ (basePC + 3)
                (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
                (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (by omega)))
            (zeroWordsCode_progSmallC _ _ _ _ 0 (1 + wordsFor w inBitLen) (basePC + 11)
              (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) h0NwC (by omega))
        have hSum := ramInstrBits_sum_le_of_progSmallC hSmPre
        simp only [List.length_append, List.length_cons, List.length_nil,
          copyWordsCode_length, zeroWordsCode_length] at hSum
        omega
  have rsHC : RegSmall (regHubCaller (r_A := r_A) hrChain) = true := regSmall_fR_chain _
  have hBCaller := ramInstrBits_sum_le_of_progSmallC
    (by simp [ProgSmallC, InstrSmallC, rsHC, hCallerLt] :
      ProgSmallC ([ .const (regHubCaller hrChain) callerBase ] : RAMProgram (linkRegs rChain r_A)))
  have hBCall := ramInstrBits_sum_le_of_progSmallC
    (hybCallCode_progSmallC (r_A := r_A) G_geom isCoin (afterDPC := afterDPC)
      (primCallPC := primCallPC) (retPC := postHubPC) (by omega)
      (by dsimp only [primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega)
      (by dsimp only [postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega))
  have hBTail := ramInstrBits_sum_le_of_progSmallC
    (progSmallC_append
      (progSmallC_append
        (progSmallC_append
          (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hDispLt] :
            ProgSmallC ([ .copy regSrcB regOutLen, .jump dispPC ] : RAMProgram (linkRegs rChain r_A)))
          (by simp [ProgSmallC, InstrSmallC, regSmall_sys, c768, hCtxLt, c0] :
            ProgSmallC ([ .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords),
              .const regSrcB 0 ] : RAMProgram (linkRegs rChain r_A))))
        (streamAppendCode_progSmallC regAPtr regALen regOutPtr regSrcB regZero regOne regW
          regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
          (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
          (regSmall_sys _)
          (by dsimp only [p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC, preLen, unitLen, embA] at hEnd ⊢; omega)))
      (by simp [ProgSmallC, InstrSmallC, hNext] :
        ProgSmallC ([ .jump nextPC ] : RAMProgram (linkRegs rChain r_A))))
  rw [hybCallCode_length] at hBCall
  simp only [List.length_append, List.length_cons, List.length_nil,
    streamAppendCode_length] at hBCaller hBTail
  simp only [List.map_append, List.sum_append] at hBTail
  dsimp only [hybPrologueCode]
  simp only [List.map_append, List.sum_append]
  dsimp only [embA, preLen, p1BasePC, unitLen, p1QStubPC, primCallPC, postHubPC, p1HaltPC, dispPC]
    at hU hPreBits hBCaller hBCall hBTail ⊢
  omega

private def hybLiftStage1AnsComp {Pt : Type} [BitCodec Pt]
    {w ℓ nAns : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    {α : Type} (dflt : α) :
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
            rec ⟨ans.1, (shortAnsAt_sum_inl_iff _ _ pq ans.1).2 ans.2⟩
      | .inr (.inr _) => pure dflt)

@[simp] private theorem hybLiftStage1AnsComp_pure {Pt : Type} [BitCodec Pt]
    {w ℓ nAns : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP) {α : Type} (dflt a : α) :
    hybLiftStage1AnsComp (nAns := nAns) HE dflt (pure a) = pure a := rfl

private theorem hybLiftStage1AnsComp_query_inl {Pt : Type} [BitCodec Pt]
    {w ℓ nAns : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP) {α : Type} (dflt : α)
    (u : ℕ)
    (k : Fin (u + 1) → OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) α) :
    hybLiftStage1AnsComp (nAns := nAns) HE dflt
      ((query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (.inl u) :
        OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (Fin (u + 1))) >>= k) =
      ((query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
        OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>=
        fun v => hybLiftStage1AnsComp (nAns := nAns) HE dflt (k v)) := rfl

private theorem hybLiftStage1AnsComp_query_inr_inl {Pt : Type} [BitCodec Pt]
    {w ℓ nAns : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP) {α : Type} (dflt : α)
    (pq : (MPrimGA ℓ Pt).Domain)
    (k : { a : (MPrimGA ℓ Pt + SessGA ℓ).Range (.inl pq) //
        ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)) (.inl pq) a } →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) α) :
    hybLiftStage1AnsComp (nAns := nAns) HE dflt
      ((query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (.inr (.inl pq)) :
        OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) _) >>= k) =
      (HE.simMPrim pq >>= fun ans =>
        hybLiftStage1AnsComp (nAns := nAns) HE dflt
          (k ⟨ans.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
            pq ans.1).2 ans.2⟩)) := rfl

private theorem hybLiftStage1AnsComp_bind_of_noInr {Pt : Type} [BitCodec Pt]
    {w ℓ nAns : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    {α β : Type} (dflt₁ : α) (dflt₂ : β)
    (X : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) α)
    (K : α → OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) β)
    (hNoInr : IsQueryBoundP X (fun q => q matches .inr (.inr _)) 0) :
    hybLiftStage1AnsComp (nAns := nAns) HE dflt₂ (X >>= K) =
      hybLiftStage1AnsComp (nAns := nAns) HE dflt₁ X >>= fun a =>
        hybLiftStage1AnsComp (nAns := nAns) HE dflt₂ (K a) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp [hybLiftStage1AnsComp]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hNoInr
      rcases q with u | (pq | _)
      · change (_ >>= fun v => hybLiftStage1AnsComp (nAns := nAns) HE dflt₂ (mx v >>= K)) =
            ((_ >>= fun v => hybLiftStage1AnsComp (nAns := nAns) HE dflt₁ (mx v)) >>= _)
        rw [bind_assoc]
        exact bind_congr fun v => ih v (by simpa using hNoInr.2 v)
      · change (HE.simMPrim pq >>= fun ans =>
              hybLiftStage1AnsComp (nAns := nAns) HE dflt₂
                (mx ⟨ans.1, (shortAnsAt_sum_inl_iff _ _ pq ans.1).2 ans.2⟩ >>= K)) =
            ((HE.simMPrim pq >>= fun ans =>
              hybLiftStage1AnsComp (nAns := nAns) HE dflt₁
                (mx ⟨ans.1, (shortAnsAt_sum_inl_iff _ _ pq ans.1).2 ans.2⟩)) >>= _)
        rw [bind_assoc]
        exact bind_congr fun ans => ih _ (by simpa using hNoInr.2 _)
      · exfalso
        rcases hNoInr.1 with hF | hLt
        · simp at hF
        · omega

private theorem ramExec_ge_hyb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T : ℕ) (c : RAMCfg r) (h : T ≤ c.time) :
    ramExec (spec := spec) w p T c = pure none := by
  unfold ramExec; rw [Nat.sub_eq_zero_of_le h]; rfl

private theorem isQueryBoundP_bind_of_mem_support_hyb {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} {P : spec.Domain → Prop} [DecidablePred P]
    {m : OracleComp spec α} {k : α → OracleComp spec β} {q₁ q₂ : ℕ}
    (hm : IsQueryBoundP m P q₁)
    (hk : ∀ a ∈ support m, IsQueryBoundP (k a) P q₂) :
    IsQueryBoundP (m >>= k) P (q₁ + q₂) := by
  induction m using OracleComp.inductionOn generalizing q₁ with
  | pure a => rw [pure_bind]; exact isQueryBoundP_mono_nat (hk a (by simp)) (Nat.le_add_left q₂ q₁)
  | query_bind q mx ih =>
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      rw [isQueryBoundP_query_bind_iff] at hm
      by_cases hP : P q
      · have hPos : 0 < q₁ := hm.1.resolve_left (fun h => h hP)
        refine ⟨Or.inr (by omega), fun r => ?_⟩
        simp only [hP, ↓reduceIte]
        rw [show q₁ + q₂ - 1 = (q₁ - 1) + q₂ by omega]
        have hmr := hm.2 r; simp only [hP, ↓reduceIte] at hmr
        exact ih r hmr fun a ha => hk a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)
      · refine ⟨Or.inl hP, fun r => ?_⟩
        simp only [hP, ↓reduceIte]
        have hmr := hm.2 r; simp only [hP, ↓reduceIte] at hmr
        exact ih r hmr fun a ha => hk a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)

private theorem simulateQ_query_hyb {ι₁ ι₂ : Type} {s₁ : OracleSpec ι₁} {s₂ : OracleSpec ι₂}
    (so : QueryImpl s₁ (OracleComp s₂)) (t : s₁.Domain) :
    simulateQ so (query (spec := s₁) t : OracleComp s₁ (s₁.Range t)) = so t :=
  simulateQ_spec_query so t

private theorem isQueryBoundP_qbind_hyb {ι : Type} {spec : OracleSpec.{0, 0} ι} {β : Type}
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec β)
    (P : spec.Domain → Prop) [DecidablePred P] (n : ℕ) :
    IsQueryBoundP ((query (spec := spec) t : OracleComp spec (spec.Range t)) >>= mx) P n ↔
      (¬ P t ∨ 0 < n) ∧ ∀ r, IsQueryBoundP (mx r) P (if P t then n - 1 else n) :=
  isQueryBoundP_query_bind_iff P t mx n

private theorem ramStepWithin_nonRandQuery_pure {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hNR : ∀ d s, instr ≠ .rand d s)
    (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    ∃ st : RAMStep r,
      ramStepWithin (spec := spec) w RAMMacros.none T p c = pure st ∧
      (∀ c', st = .next c' → c'.queries = c.queries) ∧
      (∀ out c', st = .halt out c' → c'.queries = c.queries) := by
  unfold ramStepWithin ramStep; rw [hp]; dsimp only
  cases instr with
  | rand d s => exact False.elim (hNR d s rfl)
  | query ptr len outR outLen => exact False.elim (hNQ ptr len outR outLen rfl)
  | branch cond _ =>
      cases cond <;>
      (dsimp only [ramInstrPreCost]
       by_cases h1 : c.time + 1 ≤ T
       · simp only [h1, ↓reduceIte, pure_bind]
         exact ⟨_, rfl, (fun _ h => by cases h; rfl), (fun _ _ h => by cases h)⟩
       · simp only [h1, ↓reduceIte]
         exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩)
  | halt ptr len =>
      dsimp only [ramInstrPreCost]
      by_cases h1 : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T
      · by_cases h2 : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
        · have h3 : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by omega
          simp only [h1, h2, h3, ↓reduceIte, pure_bind]
          exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
        · simp only [h1, h2, ↓reduceIte, pure_bind]
          exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      · simp only [h1, ↓reduceIte]
        exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | «macro» m ptr len out outLen =>
      dsimp only [ramInstrPreCost, RAMMacros.none]
      by_cases h1 : c.time + (1 + 0 + wordsFor w (c.data.regs len)) ≤ T
      · by_cases h2 : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
        · simp only [h1, h2, ↓reduceIte, simulateQ_pure, pure_bind]
          exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
        · simp only [h1, h2, ↓reduceIte, pure_bind]
          exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      · simp only [h1, ↓reduceIte]
        exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | const d v =>
      dsimp only [ramInstrPreCost]
      by_cases h1 : c.time + 1 ≤ T
      · by_cases h2 : Fits w v
        · simp only [h1, h2, ↓reduceIte, pure_bind]
          exact ⟨_, rfl, (fun _ h => by cases h; rfl), (fun _ _ h => by cases h)⟩
        · simp only [h1, h2, ↓reduceIte, pure_bind]
          exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      · simp only [h1, ↓reduceIte]
        exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | bin op d i j =>
      dsimp only [ramInstrPreCost]
      by_cases h1 : c.time + 1 ≤ T
      · by_cases h2 : Fits w (op.eval (c.data.regs i) (c.data.regs j))
        · simp only [h1, h2, ↓reduceIte, pure_bind]
          exact ⟨_, rfl, (fun _ h => by cases h; rfl), (fun _ _ h => by cases h)⟩
        · simp only [h1, h2, ↓reduceIte, pure_bind]
          exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      · simp only [h1, ↓reduceIte]
        exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | copy _ _ | load _ _ | store _ _ | jump _ =>
      dsimp only [ramInstrPreCost]
      by_cases h1 : c.time + 1 ≤ T
      · simp only [h1, ↓reduceIte, pure_bind]
        exact ⟨_, rfl, (fun _ h => by cases h; rfl), (fun _ _ h => by cases h)⟩
      · simp only [h1, ↓reduceIte]
        exact ⟨_, rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem zeroSmExec_stage1_hyb {Pt : Type} [BitCodec Pt]
    {ℓ r_A w c_exec Sp nAns : ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r_A → ℕ → ℕ → ℕ → Prop}
    (p₁ : RAMProgram r_A) (T_exec : ℕ) :
    ∀ {fuel : ℕ} (c : RAMCfg r_A) (wAcc : ℕ),
      ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) memOK post fuel wAcc c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (fun _ bs => bs.head? = some false)
        p₁ T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) fuel c →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
          (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c))
        (fun q => q matches .inr (.inr _)) 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c wAcc hHT hC
      let ansMPS := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      by_cases hT : c.time < T_exec
      · rw [ramExec_step w p₁ T_exec c hT, simulateQ_bind]
        have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
            (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c) :=
          fun hF => hHT.2.2.2.2.2 .fault hF
        have hStepCont : ∀ st ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c)),
            IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                (match st with
                 | .next c' => ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c'
                 | .halt out c' => pure (some (out, c'))
                 | .fault => pure none))
              (fun q => q matches .inr (.inr _)) 0 := by
          intro st hst
          cases st with
          | fault => exact False.elim (hNoFault hst)
          | halt out c' => simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
          | next c' =>
              have hHT' := hHT.2.2.2.2.2 (.next c') hst
              have hC' := hC.2 (.next c') hst
              dsimp only [ramRunHaltsTimedWords] at hHT'
              rcases hp : p₁[c.pc]? with _ | ins
              · simp only [hp] at hHT'; exact ih c' wAcc hHT' hC'
              · simp only [hp] at hHT'
                cases ins with
                | query p1 l1 o1 ol1 =>
                    by_cases hHd : (unpackWords w c.data.mem (c.data.regs p1)
                        (c.data.regs l1)).head? = some false
                    · simp only [hHd, ↓reduceIte] at hHT'; exact ih c' _ hHT' hC'
                    · simp only [hHd, ↓reduceIte] at hHT'; exact ih c' wAcc hHT' hC'
                | _ => exact ih c' wAcc hHT' hC'
        have hStep0 : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c))
            (fun q => q matches .inr (.inr _)) 0 := by
          rcases hp : p₁[c.pc]? with _ | instr
          · unfold ramStepWithin; rw [hp]; simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
          · cases instr with
            | rand dst src =>
                unfold ramStepWithin; rw [hp]; dsimp only
                split_ifs with hPre
                · unfold ramStep; rw [hp]
                  simp only [bind_assoc, simulateQ_bind, simulateQ_query_hyb, restrictAnsAt]
                  refine (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun _ => ?_⟩
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> simp only [simulateQ_pure, pure_bind]
                  · split_ifs <;> (simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _)
                  · exact isQueryBoundP_pure _ _ _
                · simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
            | query ptr len outR outLen =>
                unfold ramStepWithin; rw [hp]; dsimp only
                split_ifs with hPre
                · unfold ramStep; rw [hp]; dsimp only
                  split_ifs with hFit
                  · rcases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q_sum, rem⟩
                    · simp only [pure_bind, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
                    · rcases q_sum with pq | sq
                      · simp only [bind_assoc, simulateQ_bind, simulateQ_query_hyb, restrictAnsAt,
                          bind_map_left]
                        refine (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun _ => ?_⟩
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        split_ifs <;> simp only [simulateQ_pure, pure_bind]
                        · split_ifs <;> (simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _)
                        · exact isQueryBoundP_pure _ _ _
                      · exfalso
                        obtain ⟨_, hBsTrue, _⟩ := tail_of_decode_inr_hyb hDec
                        have hHd := hC.1; simp only [hp] at hHd
                        have hEqFalse := hHd (by dsimp only [ramInstrPreCost] at hPre; omega)
                        rw [hBsTrue] at hEqFalse; simp at hEqFalse
                  · simp only [pure_bind, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
                · simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
            | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
                obtain ⟨st, hSt, _, _⟩ := ramStepWithin_nonRandQuery_pure (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  hp (by simp) (by simp)
                rw [hSt, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
        exact isQueryBoundP_bind_of_mem_support_hyb hStep0 hStepCont
      · rw [ramExec_ge_hyb w p₁ T_exec c (by omega), simulateQ_pure]; exact isQueryBoundP_pure _ _ _

private theorem unpackWords_eq_take_of_le_hyb (w : ℕ) (hw0 : 0 < w) (mem : ℕ → ℕ) (addr m n : ℕ)
    (hmn : m ≤ n) :
    unpackWords w mem addr m = (unpackWords w mem addr n).take m := by
  apply List.ext_getElem
  · rw [unpackWords_length hw0, List.length_take, unpackWords_length hw0, Nat.min_eq_left hmn]
  · intro i hi1 hi2
    have him : i < m := by rw [unpackWords_length hw0] at hi1; exact hi1
    rw [unpackWords_getElem hw0 mem addr m i him, List.getElem_take,
      unpackWords_getElem hw0 mem addr n i (lt_of_lt_of_le him hmn)]

private theorem halt_stepWithin_data_eq_hyb {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {ptr len : Fin r} {outBits : List Bool}
    (hp : p[c.pc]? = some (.halt ptr len))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.halt outBits c')) :
    c'.data = c.data ∧ c'.queries = c.queries ∧ c.time + 1 ≤ c'.time := by
  unfold ramStepWithin ramStep at hSW
  have hPre' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T := by omega
  simp only [hp, ramInstrPreCost, hPre', hPre, hFit, ↓reduceIte, pure_bind] at hSW
  cases hSW
  exact ⟨rfl, rfl, by dsimp only; omega⟩

private theorem hybProloguePre_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords inBitLen maxTime basePC cap0 cap1 : ℕ} {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hProgPre : ProgAt p basePC (l3ProloguePreCode w slotWords inBitLen basePC saveTopSlot28))
    (x : In_top) (hInEq : (BitCodec.encode x).length = inBitLen)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (c_prol : RAMCfg (linkRegs rChain r_A))
    (hGProl : GlobalStateInv w c_prol) (hpcProl : c_prol.pc = basePC)
    (hCap0Prol : c_prol.data.regs (capReg 0) = cap0) (hCap1Prol : c_prol.data.regs (capReg 1) = cap1)
    (hFR0 : ∀ i : Fin rChain, c_prol.data.regs (fR i) = 0)
    (hFA0 : ∀ k : Fin r_A, c_prol.data.regs (fA k) = 0)
    (hM0 : c_prol.data.mem 0 = inBitLen)
    (hMIn : ∀ j (hj : j < (packBits w (BitCodec.encode x)).length),
      c_prol.data.mem (1 + j) = (packBits w (BitCodec.encode x))[j])
    (hMZero : ∀ a, 1 + wordsFor w inBitLen ≤ a → c_prol.data.mem a = 0)
    (hQ0 : c_prol.queries = 0)
    (hTimePre : c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) ≤ maxTime) :
    ∃ c_p1 : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_prol = ramExec (spec := spec_out) w p maxTime c_p1 ∧
      GlobalStateInv w c_p1 ∧
      c_p1.pc = basePC + (if saveTopSlot28 then 17 else 0) ∧
      c_p1.data.regs (capReg 0) = cap0 ∧ c_p1.data.regs (capReg 1) = cap1 ∧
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
      refine ⟨c_prol, rfl, hGProl, by simp [hpcProl], hCap0Prol, hCap1Prol, hFR0, hFA0, ?_,
        fun h => Bool.noConfusion h, hQ0, by simp⟩
      intro a _
      by_cases ha0 : a = 0
      · subst ha0; rw [hM0, hIB0]
      · exact hMZero a (by rw [hIB0, wordsFor_zero]; omega)
  | true =>
      dsimp only [l3ProloguePreCode] at hProgPre; simp only [↓reduceIte] at hProgPre hTimePre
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
      have hT28End : t28 + nw ≤ 15 * bankSz w := by
        have := G_geom.hSlot_fit; unfold t28 slotBase; omega
      let s1 := RAMCfg.mk (basePC + 1) (c_prol.data.set regAPtr 1) (c_prol.time + 1)
        c_prol.queries c_prol.touched
      let s2 := RAMCfg.mk (basePC + 2) (s1.data.set regOutPtr t28) (s1.time + 1)
        s1.queries s1.touched
      let s3 := RAMCfg.mk (basePC + 3) (s2.data.set regALen nw) (s2.time + 1)
        s2.queries s2.touched
      have e0 : ramExec (spec := spec_out) w p maxTime c_prol = ramExec (spec := spec_out) w p maxTime s1 := by
        simpa [s1, hpcProl] using exec_const (spec := spec_out) c_prol
          (by rw [hpcProl]; exact hPreConsts 0 (by simp))
          (by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega) (by clear * - hTimePre; omega)
      have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec (spec := spec_out) w p maxTime s2 :=
        exec_const s1 (hPreConsts 1 (by simp)) (by unfold Fits; clear * - hT28End hPow hPosB; omega)
          (by dsimp only [s1]; clear * - hTimePre; omega)
      have e2 : ramExec (spec := spec_out) w p maxTime s2 = ramExec (spec := spec_out) w p maxTime s3 :=
        exec_const s2 (hPreConsts 2 (by simp))
          (by unfold Fits; rw [hNwEq]; clear * - hInBank0 hPow hPosB; omega)
          (by dsimp only [s2, s1]; clear * - hTimePre; omega)
      have hCWR : CopyWordsRegs (r := linkRegs rChain r_A)
          regAPtr regOutPtr regALen regOne regCur regTmp1 regTmp2 :=
        ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
         sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩
      have hAP3 : s3.data.regs regAPtr = 1 := by
        simp [s3, s2, s1, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regOutPtr)]
      have hOP3 : s3.data.regs regOutPtr = t28 := by
        simp [s3, s2, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regALen)]
      have hAL3 : s3.data.regs regALen = nw := by simp [s3, RAMData.set]
      have hO3 : s3.data.regs regOne = 1 := by
        simp [s3, s2, s1, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regAPtr), hGProl.hOne]
      obtain ⟨s4, e3, hpc4, hmem4, hq4, htc4, ht4, hfr4⟩ :=
        copyWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime) hCWR hPreCopy s3 rfl hO3
          (by rw [hAP3, hAL3, hOP3, hNwEq]; clear * - hInBank0 hT28Ge; exact Or.inl (by omega))
          (by rw [hAP3, hAL3, hNwEq]; unfold Fits; clear * - hInBank0 hPow hPosB; omega)
          (by rw [hOP3, hAL3]; unfold Fits; clear * - hT28End hPow hPosB; omega)
          (by rw [hAL3, hNwEq]; dsimp only [s3, s2, s1]; clear * - hTimePre; omega)
      rw [hAP3, hOP3, hAL3] at hmem4 htc4; rw [hAL3] at ht4
      have hZ4 : s4.data.regs regZero = 0 := by
        rw [hfr4 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))]
        simp [s3, s2, s1, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regALen),
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutPtr),
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regAPtr), hGProl.hZero]
      have hO4 : s4.data.regs regOne = 1 := by
        rw [hfr4 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))]; exact hO3
      have hNodupZ : List.Nodup
          ([regZero, regOne, regTmp1, regTmp2] : List (Fin (linkRegs rChain r_A))) := by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
          ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩
      obtain ⟨s5, e4, hpc5, hmem5, hq5, htc5, ht5, hfr5⟩ :=
        zeroWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime)
          regZero regOne regTmp1 regTmp2 hNodupZ 0 (1 + nw) (basePC + 11)
          (by unfold Fits; rw [Nat.zero_add, hNwEq]; clear * - hInBank0 hPow hPosB; omega)
          hPreZero s4 (by clear * - hpc4; omega) hZ4 hO4
          (by dsimp only [s3, s2, s1] at ht4; rw [hNwEq] at ht4 ⊢; clear * - ht4 hTimePre; omega)
      have hFr5 : ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regOutPtr, regALen, regCur, regTmp1, regTmp2] : List _) →
          s5.data.regs rg = c_prol.data.regs rg := by
        intro rg hrg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨nAP, nOP, nAL, nCu, nT1, nT2⟩
        rw [hfr5 rg nT1 nT2, hfr4 rg nCu nT1 nT2]
        simp [s3, s2, s1, RAMData.set,
          Function.update_of_ne nAL, Function.update_of_ne nOP, Function.update_of_ne nAP]
      have hG5 : GlobalStateInv w s5 :=
        { hZero := (hFr5 regZero (by simp [sysReg, Fin.ext_iff])).trans hGProl.hZero
          hOne := (hFr5 regOne (by simp [sysReg, Fin.ext_iff])).trans hGProl.hOne
          hW := (hFr5 regW (by simp [sysReg, Fin.ext_iff])).trans hGProl.hW
          hMemFits := fun a => by
            rw [hmem5]; unfold zeroMemRange; split_ifs
            · exact Nat.two_pow_pos w
            · rw [hmem4]; dsimp only [s3, s2, s1, RAMData.set]; unfold copyWordsMem
              split_ifs <;> exact hGProl.hMemFits _
          hTouched := fun a ha => by
            rw [htc5] at ha
            rcases Finset.mem_union.1 ha with ha4 | haZ
            · rcases Finset.mem_union.1 (htc4 ha4) with ha0S | haD
              · rcases Finset.mem_union.1 ha0S with ha0 | haS
                · exact hGProl.hTouched a ha0
                · simp only [Finset.mem_Ico] at haS; rw [hNwEq] at haS; clear * - haS hInBank0 hPow hPosB; omega
              · simp only [Finset.mem_Ico] at haD; clear * - haD hT28End hPow hPosB; omega
            · simp only [Finset.mem_Ico] at haZ; rw [hNwEq] at haZ; clear * - haZ hInBank0 hPow hPosB; omega
          hCapsFit := fun cls => by
            rw [hFr5 (capReg cls) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)⟩)]
            exact hGProl.hCapsFit cls }
      have hUnpT28 : unpackWords w s5.data.mem t28 inBitLen = BitCodec.encode x := by
        have hEqWW : unpackWords w s5.data.mem t28 (BitCodec.encode x).length =
            unpackWords w (writeWords c_prol.data.mem t28 (packBits w (BitCodec.encode x)))
              t28 (BitCodec.encode x).length := by
          refine unpackWords_congr w t28 _ fun j hj => ?_
          rw [hInEq] at hj
          have hjP : j < (packBits w (BitCodec.encode x)).length := by rw [packBits_length hw0, hInEq]; exact hj
          rw [hmem5]; unfold zeroMemRange
          have hNotZ : ¬ (0 ≤ t28 + j ∧ t28 + j < 0 + (1 + nw)) := by omega
          simp only [hNotZ, ↓reduceIte]
          rw [hmem4]; dsimp only [s3, s2, s1, RAMData.set]; unfold copyWordsMem
          have hInCp : t28 ≤ t28 + j ∧ t28 + j < t28 + nw := ⟨by omega, by omega⟩
          simp only [hInCp, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [hMIn j hjP, writeWords_in _ _ _ j hjP]
        rw [← hInEq, hEqWW]; exact unpackWords_writeWords_packBits hw0 _ _ _
      refine ⟨s5, e0.trans (e1.trans (e2.trans (e3.trans e4))), hG5,
        by simp only [↓reduceIte]; clear * - hpc5; omega,
        (hFr5 (capReg 0) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)).trans hCap0Prol,
        (hFr5 (capReg 1) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)⟩)).trans hCap1Prol,
        fun i => (hFr5 (fR i) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨(sysReg_ne_fR 10 (by decide) i).symm, (sysReg_ne_fR 14 (by decide) i).symm,
            (sysReg_ne_fR 11 (by decide) i).symm, (sysReg_ne_fR 19 (by decide) i).symm,
            (sysReg_ne_fR 16 (by decide) i).symm, (sysReg_ne_fR 17 (by decide) i).symm⟩)).trans (hFR0 i),
        fun k => (hFr5 (fA k) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨(sysReg_ne_fA 10 (by decide) k).symm, (sysReg_ne_fA 14 (by decide) k).symm,
            (sysReg_ne_fA 11 (by decide) k).symm, (sysReg_ne_fA 19 (by decide) k).symm,
            (sysReg_ne_fA 16 (by decide) k).symm, (sysReg_ne_fA 17 (by decide) k).symm⟩)).trans (hFA0 k),
        fun a ha12 => by
          rw [hmem5]; unfold zeroMemRange; split_ifs with hZ
          · rfl
          · rw [hmem4]; dsimp only [s3, s2, s1, RAMData.set]; unfold copyWordsMem
            have hNotD : ¬ (t28 ≤ a ∧ a < t28 + nw) := by omega
            simp only [hNotD, ↓reduceIte]; exact hMZero a (by omega),
        fun _ => hUnpT28, by rw [hq5, hq4]; exact hQ0,
        by dsimp only [s3, s2, s1] at ht4; rw [hNwEq] at ht5 ht4
           simp only [↓reduceIte]; clear * - ht5 ht4; omega⟩

private theorem hybPrologueHalt_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime p1HaltPC nextPC : ℕ} {ptr len : Fin r_A}
    {p : RAMProgram (linkRegs rChain r_A)} (G_geom : BankGeom w slotWords)
    (hProgHPre : ProgAt p p1HaltPC
      [ .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0 ])
    (hProgApp : ProgAt p (p1HaltPC + 3)
      (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)))
    (hProgEnd : ProgAt p (p1HaltPC + 25) [ .jump nextPC ])
    (c_A : RAMCfg r_A) (c_L c_h0 : RAMCfg (linkRegs rChain r_A))
    (outBits : List Bool) (ctx : PrefixCtx)
    (hGL : GlobalStateInv w c_L) (hpcH0 : c_h0.pc = p1HaltPC) (hmemH0 : c_h0.data.mem = c_L.data.mem)
    (hqH0 : c_h0.queries = c_L.queries) (htcH0 : c_h0.touched = c_L.touched)
    (hAPH0 : c_h0.data.regs regAPtr = c_A.data.regs ptr)
    (hFrH0 : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regAPtr, regALen] : List _) → c_h0.data.regs rg = c_L.data.regs rg)
    (hUnpH : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = outBits)
    (hTake768 : outBits.take 768 = BitCodec.encode ctx) (h768LeReg : 768 ≤ c_A.data.regs len)
    (hFitH : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hIcoH : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
      (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < 4 * bankSz w)
    (hTimeH0 : c_h0.time + (21 * 768 + 6) ≤ maxTime) :
    ∃ c_next : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w p maxTime c_h0 = ramExec (spec := spec_out) w p maxTime c_next ∧
      GlobalStateInv w c_next ∧ c_next.pc = nextPC ∧
      c_next.data.mem = writeWords c_L.data.mem (ctxSlotAddr w slotWords) (packBits w (BitCodec.encode ctx)) ∧
      c_next.queries = c_L.queries ∧
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_next.data.regs rg = c_L.data.regs rg) ∧
      (14 * bankSz w + slotWords ≤ ctxSlotAddr w slotWords ∧
        ctxSlotAddr w slotWords + (packBits w (BitCodec.encode ctx)).length ≤ slotBase w slotWords 28) ∧
      c_next.time ≤ c_h0.time + (21 * 768 + 6) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSLo := G_geom.hSlot_lo
  have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  let ctxSlot := ctxSlotAddr w slotWords
  have hCtxGe : 14 * bankSz w + slotWords ≤ ctxSlot := by unfold ctxSlot ctxSlotAddr slotBase; omega
  have hCtxEnd : ctxSlot + wordsFor w 768 ≤ 14 * bankSz w + 5 * slotWords := by
    unfold ctxSlot ctxSlotAddr slotBase wordsFor
    simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have h2 : (768 + w - 1) / w ≤ 16 := by
      have := G_geom.hw_lo; exact Nat.div_le_of_le_mul (by clear * - this; omega)
    clear * - h2 hSLo; omega
  have h768Fits : Fits w 768 := by
    unfold Fits
    have h1 : 768 < 2 ^ 64 := by decide
    have h2 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) G_geom.hw_lo
    clear * - h1 h2; omega
  let h1 := RAMCfg.mk (p1HaltPC + 1) (c_h0.data.set regALen 768) (c_h0.time + 1) c_h0.queries c_h0.touched
  let h2 := RAMCfg.mk (p1HaltPC + 2) (h1.data.set regOutPtr ctxSlot) (h1.time + 1) h1.queries h1.touched
  let h3 := RAMCfg.mk (p1HaltPC + 3) (h2.data.set regSrcB 0) (h2.time + 1) h2.queries h2.touched
  have eh0 : ramExec (spec := spec_out) w p maxTime c_h0 = ramExec (spec := spec_out) w p maxTime h1 := by
    simpa [h1, hpcH0] using exec_const (spec := spec_out) c_h0
      (by rw [hpcH0]; exact hProgHPre 0 (by simp)) h768Fits
      (by generalize (21 * 768 : ℕ) = kA at hTimeH0; clear * - hTimeH0; omega)
  have eh1 : ramExec (spec := spec_out) w p maxTime h1 = ramExec (spec := spec_out) w p maxTime h2 :=
    exec_const h1 (hProgHPre 1 (by simp)) (by unfold Fits; clear * - hCtxEnd hSF hPow hPosB; omega)
      (by dsimp only [h1]; generalize (21 * 768 : ℕ) = kA at hTimeH0; clear * - hTimeH0; omega)
  have eh2 : ramExec (spec := spec_out) w p maxTime h2 = ramExec (spec := spec_out) w p maxTime h3 :=
    exec_const h2 (hProgHPre 2 (by simp)) (Nat.two_pow_pos w)
      (by dsimp only [h2, h1]; generalize (21 * 768 : ℕ) = kA at hTimeH0; clear * - hTimeH0; omega)
  have hSAR : StreamAppendRegs (r := linkRegs rChain r_A)
      regAPtr regALen regOutPtr regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 := by
    refine ⟨?_, ?_⟩
    · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
        ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
        ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩
    · intro r1 hr1 hr2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1 hr2
      rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hr2 with h | h | h | h | h <;> exact sysReg_ne (by decide) h
  have hAP_h3 : h3.data.regs regAPtr = c_A.data.regs ptr := by
    simp [h3, h2, h1, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regSrcB),
      Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regOutPtr),
      Function.update_of_ne (sysReg_ne (by decide) : regAPtr ≠ regALen), hAPH0]
  have hAL_h3 : h3.data.regs regALen = 768 := by
    simp [h3, h2, h1, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regSrcB),
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutPtr)]
  have hOP_h3 : h3.data.regs regOutPtr = ctxSlot := by
    simp [h3, h2, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOutPtr ≠ regSrcB)]
  have hSB_h3 : h3.data.regs regSrcB = 0 := by simp [h3, RAMData.set]
  have hZ_h3 : h3.data.regs regZero = 0 := by
    simp only [h3, h2, h1, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regSrcB),
      Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutPtr),
      Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regALen)]
    exact (hFrH0 regZero (by simp [sysReg, Fin.ext_iff])).trans hGL.hZero
  have hO_h3 : h3.data.regs regOne = 1 := by
    simp only [h3, h2, h1, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regSrcB),
      Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutPtr),
      Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regALen)]
    exact (hFrH0 regOne (by simp [sysReg, Fin.ext_iff])).trans hGL.hOne
  have hW_h3 : h3.data.regs regW = w := by
    simp only [h3, h2, h1, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regSrcB),
      Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regOutPtr),
      Function.update_of_ne (sysReg_ne (by decide) : regW ≠ regALen)]
    exact (hFrH0 regW (by simp [sysReg, Fin.ext_iff])).trans hGL.hW
  have hW768Le : wordsFor w 768 ≤ wordsFor w (c_A.data.regs len) := wordsFor_mono w h768LeReg
  have hPosW768 : 0 < wordsFor w 768 := by
    unfold wordsFor; simp [show ¬ w = 0 by clear * - hw0; omega]; clear * - hw0; omega
  obtain ⟨h4, eh3, hpcH4, _, hmemH4, hqH4, htcH4, htH4, hfrH4⟩ :=
    streamAppendCode_exec (spec := spec_out) (maxTime := maxTime) hw0 hSAR hProgApp
      c_L.data.mem [] h3 rfl hZ_h3 hO_h3 hW_h3 hSB_h3
      (by dsimp only [h3, h2, h1, RAMData.set]; rw [hmemH0, packBits_nil, writeWords_nil])
      (by rw [hAP_h3, hAL_h3, hOP_h3]
          have hIn := hIcoH (c_A.data.regs ptr + wordsFor w 768 - 1)
            (Finset.mem_Ico.2 ⟨by clear * - hPosW768; omega, by clear * - hPosW768 hW768Le; omega⟩)
          clear * - hIn hPosW768 hCtxGe; exact Or.inl (by omega))
      (by rw [hAL_h3]; exact h768Fits)
      (by rw [hAP_h3, hAL_h3]; unfold Fits at hFitH ⊢; clear * - hW768Le hFitH; omega)
      (by rw [List.length_nil, Nat.zero_add, hAL_h3]; exact h768Fits)
      (by rw [hOP_h3, List.length_nil, Nat.zero_add, hAL_h3]; unfold Fits; clear * - hCtxEnd hSF hPow hPosB; omega)
      (by rw [hAL_h3]; dsimp only [h3, h2, h1]; generalize (21 * 768 : ℕ) = kA at hTimeH0 ⊢; clear * - hTimeH0; omega)
  rw [hOP_h3, hAP_h3, hAL_h3, List.nil_append] at hmemH4
  dsimp only [h3, h2, h1, RAMData.set] at hmemH4; rw [hmemH0] at hmemH4
  have hUnp768Eq : unpackWords w c_L.data.mem (c_A.data.regs ptr) 768 = BitCodec.encode ctx := by
    rw [unpackWords_eq_take_of_le_hyb w hw0 c_L.data.mem (c_A.data.regs ptr) 768 (c_A.data.regs len) h768LeReg,
      hUnpH, ← hTake768]
  rw [hUnp768Eq] at hmemH4
  let c_next := RAMCfg.mk nextPC h4.data (h4.time + 1) h4.queries h4.touched
  have eh4 : ramExec (spec := spec_out) w p maxTime h4 = ramExec (spec := spec_out) w p maxTime c_next := by
    have hpcH4' : h4.pc = p1HaltPC + 25 := by clear * - hpcH4; omega
    simpa [c_next, hpcH4'] using exec_jump (spec := spec_out) h4 (by rw [hpcH4']; exact hProgEnd 0 (by simp))
      (by rw [hAL_h3] at htH4; dsimp only [h3, h2, h1] at htH4
          generalize (21 * 768 : ℕ) = kA at hTimeH0 htH4; clear * - htH4 hTimeH0; omega)
  have hFrNext : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regAPtr, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_next.data.regs rg = c_L.data.regs rg := by
    intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨nAP, nAL, nOP, nSB, nCu, nT1, nT2, nT3⟩
    dsimp only [c_next]
    rw [hfrH4 rg (by simp [nSB, nCu, nT1, nT2, nT3])]
    dsimp only [h3, h2, h1, RAMData.set]
    rw [Function.update_of_ne nSB, Function.update_of_ne nOP, Function.update_of_ne nAL]
    exact hFrH0 rg (by simp [nAP, nAL])
  have hPackCtxLen : (packBits w (BitCodec.encode ctx)).length = wordsFor w 768 := by
    rw [packBits_length hw0, encode_prefixCtx_length]
  have hGL_next : GlobalStateInv w c_next :=
    { hZero := (hFrNext regZero (by simp [sysReg, Fin.ext_iff])).trans hGL.hZero
      hOne := (hFrNext regOne (by simp [sysReg, Fin.ext_iff])).trans hGL.hOne
      hW := (hFrNext regW (by simp [sysReg, Fin.ext_iff])).trans hGL.hW
      hMemFits := fun a => by
        change h4.data.mem a < 2 ^ w; rw [hmemH4]; exact writeWords_packBits_lt hGL.hMemFits _ _ a
      hTouched := fun a ha => by
        have ha4 := htcH4 ha
        rw [hAP_h3, hAL_h3, hOP_h3] at ha4
        simp only [h3, h2, h1, List.length_nil, Nat.zero_add, Finset.mem_union, Finset.mem_Ico] at ha4
        rcases ha4 with (ha0 | hI1) | hI2
        · rw [htcH0] at ha0; exact hGL.hTouched a ha0
        · have hIn := hIcoH a (Finset.mem_Ico.2 ⟨hI1.1, lt_of_lt_of_le hI1.2 (by clear * - hW768Le; omega)⟩)
          clear * - hIn hPow hPosB; omega
        · clear * - hI2 hCtxEnd hSF hPow hPosB; omega
      hCapsFit := fun cls => by
        rw [hFrNext (capReg cls) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
            capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)⟩)]
        exact hGL.hCapsFit cls }
  exact ⟨c_next, eh0.trans (eh1.trans (eh2.trans (eh3.trans eh4))), hGL_next, rfl, hmemH4,
    by dsimp only [c_next]; rw [hqH4]; dsimp only [h3, h2, h1]; exact hqH0, hFrNext,
    ⟨hCtxGe, by rw [hPackCtxLen]; unfold slotBase; clear * - hCtxEnd; omega⟩,
    by rw [hAL_h3] at htH4; dsimp only [c_next, h3, h2, h1] at htH4 ⊢
       generalize (21 * 768 : ℕ) = kA at htH4 ⊢; clear * - htH4; omega⟩

private theorem hybProl_init_time {t1 t0 preB T cg wm k ps maxT : ℕ}
    (h1 : t1 ≤ t0 + preB) (h2 : t0 + (preB + T + cg + wm + k) + ps ≤ maxT) :
    t1 + (T + cg + wm + k) + ps ≤ maxT := by omega

private theorem hybProl_step1_time {tL' tL tA T cg wm k ps maxT : ℕ}
    (ht : tL' ≤ tL + 1) (hLt : tA < T)
    (hTime : tL + ((T - tA) + cg + wm + k) + ps ≤ maxT) :
    tL' + ((T - (tA + 1)) + cg + wm + k) + ps ≤ maxT := by omega

private theorem hybProl_mp_pre1 {tQ tL cB wf pb wRem tA T ce qA ps maxT : ℕ}
    (htQ : tQ ≤ tL + 6) (hCB : cB ≤ 58) (hQ : qA + 1 ≤ ce) (hDw : wf + pb ≤ wRem)
    (hTime : tL + ((T - tA) + (ce - qA) * hybPrimQueryGlue + 12 * wRem + 16200) + ps ≤ maxT) :
    (tQ + 1) + 70 + 2 * (cB + 1) + 12 * wf + 12 * pb ≤ maxT := by
  have hEqQ : ce - qA = (ce - (qA + 1)) + 1 := by omega
  rw [hEqQ, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue at hTime; generalize (ce - (qA + 1)) * 580 = cg at hTime; omega

private theorem hybProl_mp_pre2 {tQ tL wf pb wRem tA T ce qA ps maxT : ℕ}
    (htQ : tQ ≤ tL + 6) (hQ : qA + 1 ≤ ce) (hDw : wf + pb ≤ wRem)
    (hTime : tL + ((T - tA) + (ce - qA) * hybPrimQueryGlue + 12 * wRem + 16200) + ps ≤ maxT) :
    (tQ + 1) + 45 + 12 * wf ≤ maxT := by
  have hEqQ : ce - qA = (ce - (qA + 1)) + 1 := by omega
  rw [hEqQ, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue at hTime; generalize (ce - (qA + 1)) * 580 = cg at hTime; omega

private theorem hybProl_mp_nh_time {tNh tQ tL cB w wf pb wRem tA T ce qA ps maxT : ℕ}
    (htNh : tNh ≤ (tQ + 1) + 62 + 2 * (cB + 1) + 12 * wf + 12 * pb)
    (htQ : tQ ≤ tL + 6) (hCB : cB ≤ 58) (hw : w ≤ 192) (hQ : qA + 1 ≤ ce) (hDw : wf + pb ≤ wRem)
    (hTime : tL + ((T - tA) + (ce - qA) * hybPrimQueryGlue + 12 * wRem + 16200) + ps ≤ maxT) :
    tNh + (2 * w + 6) ≤ maxT := by
  have hEqQ : ce - qA = (ce - (qA + 1)) + 1 := by omega
  rw [hEqQ, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue at hTime; generalize (ce - (qA + 1)) * 580 = cg at hTime; omega

private theorem hybProl_mp_ih_acc {tD tNh tQ tL preT tA qA wAcc cB w f wf pb : ℕ}
    (htD : tD ≤ tNh + 2 * f + 4)
    (htNh : tNh ≤ (tQ + 1) + 62 + 2 * (cB + 1) + 12 * wf + 12 * pb)
    (htQ : tQ ≤ tL + 6) (hCB : cB ≤ 58) (hw : w ≤ 192) (hf : f ≤ w)
    (htL : tL ≤ preT + tA + qA * hybPrimQueryGlue + 12 * wAcc) :
    tD ≤ preT + (tA + 1 + wf + pb) + (qA + 1) * hybPrimQueryGlue + 12 * (wAcc + (wf + pb)) := by
  have h1 : tD ≤ tL + 580 + 12 * wf + 12 * pb := by omega
  rw [Nat.add_mul, Nat.one_mul]
  unfold hybPrimQueryGlue at htL ⊢; generalize qA * 580 = cg at htL ⊢; omega

private theorem hybProl_mp_ih_rem {tD tNh tQ tL cB w f wf pb wRem tA T ce qA ps maxT : ℕ}
    (htD : tD ≤ tNh + 2 * f + 4)
    (htNh : tNh ≤ (tQ + 1) + 62 + 2 * (cB + 1) + 12 * wf + 12 * pb)
    (htQ : tQ ≤ tL + 6) (hCB : cB ≤ 58) (hw : w ≤ 192) (hf : f ≤ w)
    (hTA : tA + 1 + wf + pb ≤ T) (hQ : qA + 1 ≤ ce) (hDw : wf + pb ≤ wRem)
    (hTime : tL + ((T - tA) + (ce - qA) * hybPrimQueryGlue + 12 * wRem + 16200) + ps ≤ maxT) :
    tD + ((T - (tA + 1 + wf + pb)) + (ce - (qA + 1)) * hybPrimQueryGlue +
      12 * (wRem - (wf + pb)) + 16200) + ps ≤ maxT := by
  have h1 : tD ≤ tL + 580 + 12 * wf + 12 * pb := by omega
  have hEqQ : ce - qA = (ce - (qA + 1)) + 1 := by omega
  rw [hEqQ, Nat.add_mul, Nat.one_mul] at hTime
  unfold hybPrimQueryGlue at hTime ⊢; generalize (ce - (qA + 1)) * 580 = cg at hTime ⊢
  have hW : 12 * (wRem - (wf + pb)) + 12 * wf + 12 * pb = 12 * wRem := by omega
  have hT : (T - (tA + 1 + wf + pb)) ≤ T - tA := by omega
  generalize T - (tA + 1 + wf + pb) = t1 at hT ⊢
  generalize T - tA = t0 at hT hTime
  generalize 12 * (wRem - (wf + pb)) = w1 at hW ⊢
  generalize 12 * wf = w2 at h1 hW
  generalize 12 * pb = w3 at h1 hW
  generalize 12 * wRem = w0 at hW hTime
  have h2 : tD + w1 ≤ tL + 580 + w0 := by clear * - h1 hW; omega
  have h3 : tD + (t1 + cg + w1 + 16200) + ps ≤ tL + (t0 + (cg + 580) + w0 + 16200) + ps := by
    clear * - h2 hT; omega
  exact le_trans h3 hTime

private theorem hybProl_halt_branch {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    {In_top β : Type} [BitCodec In_top]
    {r_A slotWords depth inBitLen T_exec c_exec W_mp Sp nAns maxTime nextPC p1HaltPC : ℕ}
    {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8) (p₁ : RAMProgram r_A)
    {post₁ : List Bool → RAMSnapshot r_A → ℕ → ℕ → ℕ → Prop}
    (hPostCtx : ∀ out snap₁ t₁ q₁ w₁, post₁ out snap₁ t₁ q₁ w₁ →
      ∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem))
    {p : RAMProgram (linkRegs rChain r_A)}
    (hProgHPre : ProgAt p p1HaltPC
      [ .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0 ])
    (hProgApp : ProgAt p (p1HaltPC + 3)
      (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)))
    (hProgEnd : ProgAt p (p1HaltPC + 25) [ .jump nextPC ])
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (K_halt : List Bool × RAMSnapshot r_A → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : In_top) (cap0 cap1 preTime : ℕ)
    (hCont : ∀ (out₁ : List Bool) (snap₁ : RAMSnapshot r_A)
        (ctx : PrefixCtx) (rem : List Bool) (t₁ q₁ w₁ : ℕ)
        (c_next : RAMCfg (linkRegs rChain r_A)),
      post₁ out₁ snap₁ t₁ q₁ w₁ →
      BitCodec.decode out₁ = some (ctx, rem) →
      RAMDataFits w snap₁.data →
      t₁ ≤ T_exec → q₁ ≤ c_exec → w₁ ≤ W_mp →
      GlobalStateInv w c_next →
      snapInitP0 w snap₁ c_next.data.mem (fun k => c_next.data.regs (fA k)) →
      unpackWords w c_next.data.mem (ctxSlotAddr w slotWords) 768 = BitCodec.encode ctx →
      (∀ a, 4 * bankSz w ≤ a → a < (4 + depth) * bankSz w → c_next.data.mem a = 0) →
      (∀ i : Fin rChain,
        ((16 ≤ i.val ∧ i.val < 16 + 12 * depth) ∨ (128 ≤ i.val ∧ i.val < 128 + 256 * depth)) →
        c_next.data.regs (fR i) = 0) →
      c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0 - q₁ →
      c_next.data.regs (capReg 1) = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x) →
      c_next.time ≤ preTime + t₁ + q₁ * hybPrimQueryGlue + 12 * w₁ + 16200 →
      c_next.queries = q₁ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - q₁) cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_next))
        (K_halt (out₁, snap₁)))
    {fuel : ℕ} (c_A c_A' : RAMCfg r_A) (c_L c_h0 : RAMCfg (linkRegs rChain r_A))
    (wAcc wRem : ℕ) (ptr len : Fin r_A) (outBits : List Bool)
    (hFitsA : RAMDataFits w c_A.data)
    (hHT : ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ (fuel + 1) wAcc c_A)
    (hWAccRem : wAcc + wRem ≤ W_mp) (hGL : GlobalStateInv w c_L)
    (hC0 : c_L.data.regs (capReg 0) = cap0 - c_A.queries) (hC1 : c_L.data.regs (capReg 1) = cap1)
    (hRegs : ∀ j : Fin r_A, c_L.data.regs (fA (r_R := rChain) j) = c_A.data.regs j)
    (hFR3 : ∀ i : Fin rChain, 3 ≤ i.val → c_L.data.regs (fR i) = 0)
    (hMem : ∀ a < 4 * bankSz w, c_L.data.mem a = c_A.data.mem a)
    (hMem4_12 : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_L.data.mem a = 0)
    (hT28 : saveTopSlot28 = true →
      unpackWords w c_L.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x)
    (hQL : c_L.queries = c_A.queries)
    (htL_acc : c_L.time ≤ preTime + c_A.time + c_A.queries * hybPrimQueryGlue + 12 * wAcc)
    (hTime16200 : c_L.time + 16200 ≤ maxTime)
    (hpA : p₁[c_A.pc]? = some (.halt ptr len))
    (hSW : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c_A =
      pure (.halt outBits c_A'))
    (hUnpH : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = outBits)
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_exec)
    (hFitH : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hIcoH : ∀ a ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)),
      a < 4 * bankSz w)
    (hExH : ramExec (spec := spec_out) w p maxTime c_L = ramExec (spec := spec_out) w p maxTime c_h0)
    (hpcH0 : c_h0.pc = p1HaltPC) (hmemH0 : c_h0.data.mem = c_L.data.mem)
    (hqH0 : c_h0.queries = c_L.queries) (htcH0 : c_h0.touched = c_L.touched)
    (htH0 : c_h0.time ≤ c_L.time + 4) (hAPH0 : c_h0.data.regs regAPtr = c_A.data.regs ptr)
    (hFrH0 : ∀ rg, rg ∉ ([regAPtr, regALen] : List _) →
      c_h0.data.regs rg = c_L.data.regs rg) :
    let ansMPS := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - c_A.queries) cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_L))
      (hybLiftStage1AnsComp (nAns := nAns) HE (none : Option (List Bool × RAMCfg r_A))
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
          (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A)) >>= fun res =>
        hybLiftStage1AnsComp (nAns := nAns) HE ([], RAMSnapshot.empty r_A)
          (match res with | some (out, c) => pure (out, ⟨c.data, c.touched⟩)
                          | none => pure ([], RAMSnapshot.empty r_A)) >>= K_halt) := by
  intro ansMPS
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hcAT_lt : c_A.time < T_exec := by clear * - hPreT; omega
  have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A = pure (some (outBits, c_A')) := by
    rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW, pure_bind]
  have hInSuppH : RAMStep.halt outBits c_A' ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c_A) := by
    unfold supportAnsAt; rw [hSW]; simp
  obtain ⟨hCA_t, hCA_q, _, _, hPost₁⟩ := hHT.2.2.2.2.2 (.halt outBits c_A') hInSuppH
  have hFitsSnap₁ : RAMDataFits w c_A'.data :=
    ramDataFits_of_halt_stepWithin_hyb (out := outBits) hFitsA (by rw [hSW]; simp)
  obtain ⟨ctx, remCtx, hDecCtx⟩ := hPostCtx outBits ⟨c_A'.data, c_A'.touched⟩
    c_A'.time c_A'.queries wAcc hPost₁
  obtain ⟨h768Le, hTake768⟩ := encode_prefixCtx_eq_take_768 hDecCtx
  have hOutLenEq : c_A.data.regs len = outBits.length := by
    have := unpackWords_length hw0 c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [hUnpH] at this; exact this.symm
  have h768LeReg : 768 ≤ c_A.data.regs len := by clear * - h768Le hOutLenEq; omega
  have hCA'_data : c_A'.data = c_A.data ∧ c_A'.queries = c_A.queries ∧ c_A.time + 1 ≤ c_A'.time :=
    halt_stepWithin_data_eq_hyb hpA hPreT hFitH hSW
  have hTimeH0 : c_h0.time + (21 * 768 + 6) ≤ maxTime := by clear * - htH0 hTime16200; omega
  obtain ⟨c_next, hExPostH, hGL_next, hpcNext, hmemNext, hqNext, hFrNext,
    ⟨hCtxGe, hCtxEnd28⟩, htNext⟩ :=
    hybPrologueHalt_exec (spec_out := spec_out) G_geom hProgHPre hProgApp hProgEnd
      c_A c_L c_h0 outBits ctx hGL hpcH0 hmemH0 hqH0 htcH0 hAPH0 hFrH0
      hUnpH hTake768.symm h768LeReg hFitH hIcoH hTimeH0
  rw [hExH, hExPostH, hExA]
  simp only [simulateQ_pure, hybLiftStage1AnsComp_pure, pure_bind]
  rw [hCA'_data.2.1] at hCA_q
  exact hCont outBits ⟨c_A'.data, c_A'.touched⟩ ctx remCtx c_A'.time c_A.queries wAcc c_next
    (hCA'_data.2.1 ▸ hPost₁) hDecCtx hFitsSnap₁ hCA_t hCA_q (by clear * - hWAccRem; omega) hGL_next
    ⟨fun a ha4 => by rw [hmemNext, writeWords_out _ _ _ a (by clear * - ha4 hCtxGe; omega), hCA'_data.1, hMem a ha4],
     fun j => by
       dsimp only
       rw [hFrNext (fA j) (by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
         exact ⟨(sysReg_ne_fA 10 (by decide) j).symm, (sysReg_ne_fA 11 (by decide) j).symm,
           (sysReg_ne_fA 14 (by decide) j).symm, (sysReg_ne_fA 20 (by decide) j).symm,
           (sysReg_ne_fA 19 (by decide) j).symm, (sysReg_ne_fA 16 (by decide) j).symm,
           (sysReg_ne_fA 17 (by decide) j).symm, (sysReg_ne_fA 18 (by decide) j).symm⟩), hCA'_data.1]
       exact hRegs j⟩
    (by rw [hmemNext, ← encode_prefixCtx_length (ctx := ctx)]; exact unpackWords_writeWords_packBits hw0 _ _ _)
    (fun a ha4 ha4d => by
      have hMul : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right (bankSz w) (by clear * - hd; omega)
      have ha12 : a < 12 * bankSz w := lt_of_lt_of_le ha4d hMul
      rw [hmemNext, writeWords_out _ _ _ a (by clear * - ha12 hCtxGe; omega)]; exact hMem4_12 a ha4 ha12)
    (fun i hi => by
      have hi3 : 3 ≤ i.val := by clear * - hi; omega
      rw [hFrNext (fR i) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(sysReg_ne_fR 10 (by decide) i).symm, (sysReg_ne_fR 11 (by decide) i).symm,
          (sysReg_ne_fR 14 (by decide) i).symm, (sysReg_ne_fR 20 (by decide) i).symm,
          (sysReg_ne_fR 19 (by decide) i).symm, (sysReg_ne_fR 16 (by decide) i).symm,
          (sysReg_ne_fR 17 (by decide) i).symm, (sysReg_ne_fR 18 (by decide) i).symm⟩)]
      exact hFR3 i hi3)
    hpcNext
    ((hFrNext (capReg 0) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC0)
    ((hFrNext (capReg 1) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
        capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC1)
    (fun hSave => (unpackWords_congr w (slotBase w slotWords 28) inBitLen fun _ _ => by
      rw [hmemNext, writeWords_out _ _ _ _ (by clear * - hCtxEnd28; omega)]).trans (hT28 hSave))
    (by
      have hTGe := hCA'_data.2.2
      clear * - htNext htH0 htL_acc hTGe; omega)
    (hqNext.trans hQL)

private theorem hybPrologue_exec_coupQB {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {In_top β : Type} [BitCodec In_top]
    {r_A slotWords depth inBitLen callerBase T_exec c_exec W_mp Sp nAns : ℕ}
    {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hCallerSmall : callerBase ≤ 58) (p₁ : RAMProgram r_A)
    {post₁ : List Bool → RAMSnapshot r_A → ℕ → ℕ → ℕ → Prop}
    (hPostCtx : ∀ out snap₁ t₁ q₁ w₁, post₁ out snap₁ t₁ q₁ w₁ →
      ∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem))
    (hTExecLtBank : T_exec + 1 ≤ bankSz w) (hTExecMulW : T_exec * (w + 1) + w < 2 ^ w)
    (hSitesLt : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ (RAMSnapshot.empty r_A) [])
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    {maxTime abortPC dPC faultPC basePC nextPC : ℕ}
    {preRets postRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (preRets ++ [basePC + (if saveTopSlot28 then 17 else 0) +
        (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 35] ++ postRets)
      faultPC p)
    (hPreLen : preRets.length = callerBase)
    (hProg : ProgAt p basePC
      (hybPrologueCode HE.isCoin w slotWords inBitLen callerBase saveTopSlot28 p₁
        basePC nextPC (dPC + queryDispatchLen mode) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (postStart : ℕ)
    (K_halt : List Bool × RAMSnapshot r_A → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : In_top) (hInEq : (BitCodec.encode x).length = inBitLen)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (cap0 cap1 : ℕ) (c_prol : RAMCfg (linkRegs rChain r_A))
    (hGProl : GlobalStateInv w c_prol) (hpcProl : c_prol.pc = basePC)
    (hCap0Prol : c_prol.data.regs (capReg 0) = cap0) (hCap1Prol : c_prol.data.regs (capReg 1) = cap1)
    (hFR0 : ∀ i : Fin rChain, c_prol.data.regs (fR i) = 0)
    (hFA0 : ∀ k : Fin r_A, c_prol.data.regs (fA k) = 0)
    (hM0 : c_prol.data.mem 0 = inBitLen)
    (hMIn : ∀ j (hj : j < (packBits w (BitCodec.encode x)).length),
      c_prol.data.mem (1 + j) = (packBits w (BitCodec.encode x))[j])
    (hMZero : ∀ a, 1 + wordsFor w inBitLen ≤ a → c_prol.data.mem a = 0)
    (hQ0 : c_prol.queries = 0)
    (hTimeProl : c_prol.time + ((if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
      T_exec + c_exec * hybPrimQueryGlue + 12 * W_mp + 16200) + postStart ≤ maxTime)
    (hCont : ∀ (out₁ : List Bool) (snap₁ : RAMSnapshot r_A)
        (ctx : PrefixCtx) (rem : List Bool) (t₁ q₁ w₁ : ℕ)
        (c_next : RAMCfg (linkRegs rChain r_A)),
      post₁ out₁ snap₁ t₁ q₁ w₁ →
      BitCodec.decode out₁ = some (ctx, rem) →
      RAMDataFits w snap₁.data →
      t₁ ≤ T_exec → q₁ ≤ c_exec → w₁ ≤ W_mp →
      GlobalStateInv w c_next →
      snapInitP0 w snap₁ c_next.data.mem (fun k => c_next.data.regs (fA k)) →
      unpackWords w c_next.data.mem (ctxSlotAddr w slotWords) 768 = BitCodec.encode ctx →
      (∀ a, 4 * bankSz w ≤ a → a < (4 + depth) * bankSz w → c_next.data.mem a = 0) →
      (∀ i : Fin rChain,
        ((16 ≤ i.val ∧ i.val < 16 + 12 * depth) ∨ (128 ≤ i.val ∧ i.val < 128 + 256 * depth)) →
        c_next.data.regs (fR i) = 0) →
      c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0 - q₁ →
      c_next.data.regs (capReg 1) = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x) →
      c_next.time ≤ c_prol.time +
        (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
        t₁ + q₁ * hybPrimQueryGlue + 12 * w₁ + 16200 →
      c_next.queries = q₁ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - q₁) cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_next))
        (K_halt (out₁, snap₁))) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_prol))
      (hybLiftStage1AnsComp (nAns := nAns) HE ([], RAMSnapshot.empty r_A)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
            (RAMSnapshot.empty r_A) [])) >>= K_halt) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hwHi : w ≤ 192 := G_geom.hw_hi
  have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  let embA := fA (r_R := rChain) (r_A := r_A)
  let preLen := if saveTopSlot28 then 17 else 0
  let p1BasePC := basePC + preLen
  let unitLen := (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p₁).length
  let p1QStubPC := p1BasePC + unitLen
  let primCallPC := p1QStubPC + 1
  let postHubPC := primCallPC + 68
  let p1HaltPC := postHubPC + 2
  let dispPC := advDispBasePC p1BasePC p₁
  let afterDPC := dPC + queryDispatchLen mode
  let ansMPS := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hUL := compileAdvUnit_length_indep p₁ p1BasePC p1QStubPC p1HaltPC faultPC
  have hUL' : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      p1BasePC p1QStubPC p1HaltPC faultPC p₁).length = unitLen := hUL
  dsimp only [hybPrologueCode] at hProg
  obtain ⟨hP0123456, hProgEnd0⟩ := ProgAt.split_append hProg
  obtain ⟨hP012345, hProgApp0⟩ := ProgAt.split_append hP0123456
  obtain ⟨hP01234, hProgHPre0⟩ := ProgAt.split_append hP012345
  obtain ⟨hP0123, hProgPostHub0⟩ := ProgAt.split_append hP01234
  obtain ⟨hP012, hProgCall0⟩ := ProgAt.split_append hP0123
  obtain ⟨hP01, hProgSetC0⟩ := ProgAt.split_append hP012
  obtain ⟨hProgPre, hProgUnit0⟩ := ProgAt.split_append hP01
  have hProgUnit : ProgAt p p1BasePC
      (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        p1BasePC p1QStubPC p1HaltPC faultPC p₁) := by
    simpa only [l3ProloguePreCode_length, p1BasePC, preLen] using hProgUnit0
  have hLen01 : (l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28 ++
      compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        p1BasePC p1QStubPC p1HaltPC faultPC p₁).length = preLen + unitLen := by
    rw [List.length_append, l3ProloguePreCode_length, hUL']
  let setCCode : RAMProgram (linkRegs rChain r_A) := [ .const (regHubCaller hrChain) callerBase ]
  let postHubCode : RAMProgram (linkRegs rChain r_A) := [ .copy regSrcB regOutLen, .jump dispPC ]
  let hPreCode : RAMProgram (linkRegs rChain r_A) :=
    [ .const regALen 768, .const regOutPtr (ctxSlotAddr w slotWords), .const regSrcB 0 ]
  have hProgSetC : ProgAt p p1QStubPC setCCode := by
    have hEq : basePC + (l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28 ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          p1BasePC p1QStubPC p1HaltPC faultPC p₁).length = p1QStubPC := by
      rw [hLen01]; dsimp only [p1QStubPC, p1BasePC]; omega
    rwa [hEq] at hProgSetC0
  have hProgCall : ProgAt p primCallPC (hybCallCode HE.isCoin w afterDPC primCallPC postHubPC) := by
    have hEq : basePC + (l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28 ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          p1BasePC p1QStubPC p1HaltPC faultPC p₁ ++ setCCode).length = primCallPC := by
      rw [List.length_append, hLen01]
      dsimp only [setCCode, List.length_cons, List.length_nil, primCallPC, p1QStubPC, p1BasePC]; omega
    rwa [hEq] at hProgCall0
  have hProgPostHub : ProgAt p postHubPC postHubCode := by
    have hEq : basePC + (l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28 ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          p1BasePC p1QStubPC p1HaltPC faultPC p₁ ++ setCCode ++
        hybCallCode HE.isCoin w afterDPC primCallPC postHubPC).length = postHubPC := by
      rw [List.length_append, List.length_append, hLen01, hybCallCode_length]
      dsimp only [setCCode, List.length_cons, List.length_nil, postHubPC, primCallPC, p1QStubPC, p1BasePC]; omega
    rwa [hEq] at hProgPostHub0
  have hProgHPre : ProgAt p p1HaltPC hPreCode := by
    have hEq : basePC + (l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28 ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          p1BasePC p1QStubPC p1HaltPC faultPC p₁ ++ setCCode ++
        hybCallCode HE.isCoin w afterDPC primCallPC postHubPC ++ postHubCode).length = p1HaltPC := by
      simp only [List.length_append, hLen01, hybCallCode_length]
      dsimp only [setCCode, postHubCode, List.length_cons, List.length_nil,
        p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC]; omega
    rwa [hEq] at hProgHPre0
  have hProgApp : ProgAt p (p1HaltPC + 3)
      (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
        regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)) := by
    have hEq : basePC + (l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28 ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          p1BasePC p1QStubPC p1HaltPC faultPC p₁ ++ setCCode ++
        hybCallCode HE.isCoin w afterDPC primCallPC postHubPC ++ postHubCode ++ hPreCode).length =
        p1HaltPC + 3 := by
      simp only [List.length_append, hLen01, hybCallCode_length]
      dsimp only [setCCode, postHubCode, hPreCode, List.length_cons, List.length_nil,
        p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC]; omega
    rwa [hEq] at hProgApp0
  have hProgEnd : ProgAt p (p1HaltPC + 25) [ .jump nextPC ] := by
    have hEq : basePC + (l3ProloguePreCode (r_A := r_A) w slotWords inBitLen basePC saveTopSlot28 ++
        compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          p1BasePC p1QStubPC p1HaltPC faultPC p₁ ++ setCCode ++
        hybCallCode HE.isCoin w afterDPC primCallPC postHubPC ++ postHubCode ++ hPreCode ++
        streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
          regCur regTmp1 regTmp2 regTmp3 (p1HaltPC + 3)).length = p1HaltPC + 25 := by
      simp only [List.length_append, hLen01, hybCallCode_length, streamAppendCode_length]
      dsimp only [setCCode, postHubCode, hPreCode, List.length_cons, List.length_nil,
        p1HaltPC, postHubPC, primCallPC, p1QStubPC, p1BasePC]; omega
    rwa [hEq] at hProgEnd0
  have hProgDisp : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p₁).length)
        0 dispPC (advDispLeaves embA p1BasePC (advQuerySitesAux 0 p₁))) := by
    dsimp only [compileAdvUnit] at hProgUnit
    obtain ⟨_, hP3⟩ := ProgAt.split_append hProgUnit
    have hL012 : (compileAdvBodyAux embA p1BasePC (p1BasePC + p₁.length + 1)
        (p1BasePC + p₁.length + 1 + 5 * (advQuerySitesAux 0 p₁).length) faultPC p₁.length 0 0 p₁ ++
      compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx p1QStubPC 0 (advQuerySitesAux 0 p₁) ++
      compileHaltStubs embA regAPtr regALen p1HaltPC (advHaltSitesAux 0 p₁)).length =
      p₁.length + 1 + 5 * (advQuerySitesAux 0 p₁).length + 3 * (advHaltSitesAux 0 p₁).length := by
      simp [compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]; omega
    rw [hL012] at hP3
    have hEqD : p1BasePC + (p₁.length + 1 + 5 * (advQuerySitesAux 0 p₁).length +
        3 * (advHaltSitesAux 0 p₁).length) = dispPC := by unfold dispPC advDispBasePC; omega
    rwa [hEqD] at hP3
  obtain ⟨c_p1, hExPre, hGP1, hpcP1, hCap0P1, hCap1P1, hFR_p1, hFA_p1, hMem12_p1, hUnpT28_p1, hQP1, htP1⟩ :=
    hybProloguePre_exec (spec_out := spec_out) G_geom hInSlot hInBank0 hProgPre x hInEq
      hInZeroFalse c_prol hGProl hpcProl hCap0Prol hCap1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0
      (by have hTP := hTimeProl; simp only [Nat.add_assoc] at hTP
          exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hTP)
  have hLoad0 : ramLoad w (RAMSnapshot.empty r_A) ([] : List Bool) =
      some { pc := 0, data := ⟨fun _ => 0, fun _ => 0⟩, time := 0, queries := 0, touched := Finset.range 1 } := by
    unfold ramLoad
    have hF0 : Fits w 0 := Nat.two_pow_pos w
    have hF1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
    have hWW : writeWords (fun _ => 0) 0 [0] = (fun _ => 0) := by
      funext addr; by_cases ha : addr = 0
      · subst ha; rfl
      · exact writeWords_out _ 0 [0] addr (by simp; omega)
    simp only [RAMSnapshot.empty, RAMData.zero, List.length_nil, Nat.zero_add,
      packBits_nil, hF0, hF1, and_self, ↓reduceIte, Finset.empty_union]
    rw [hWW]
  let c_A₀ : RAMCfg r_A :=
    { pc := 0, data := ⟨fun _ => 0, fun _ => 0⟩, time := 0, queries := 0, touched := Finset.range 1 }
  obtain ⟨c_A₀_raw, hLoadRaw, hHT₀⟩ := hHalts₁
  have hcA0_eq : c_A₀_raw = c_A₀ := by rw [hLoad0] at hLoadRaw; injection hLoadRaw with hEq; exact hEq.symm
  subst hcA0_eq
  have hC₀ := hCanon₁ c_A₀ hLoad0
  have hW₀ := hWords₁ c_A₀ hLoad0
  have hFitsA₀ : RAMDataFits w c_A₀.data := ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoad0
  have hPhaseEq : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
        (RAMSnapshot.empty r_A) []) =
    (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
      (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A₀) >>= fun res =>
        match res with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r_A)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad0, simulateQ_bind]
    refine bind_congr fun res => ?_; cases res <;> simp
  rw [hExPre, hPhaseEq,
    hybLiftStage1AnsComp_bind_of_noInr (nAns := nAns) HE (none : Option (List Bool × RAMCfg r_A))
      ([], RAMSnapshot.empty r_A) _ _ (zeroSmExec_stage1_hyb p₁ T_exec c_A₀ 0 hHT₀ hC₀),
    bind_assoc]
  have hInjA : Function.Injective embA := fA_injective
  have hNodupSys : List.Nodup
      ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain r_A))) := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
      ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩
  have hDisjSysA : ∀ j : Fin r_A, embA j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) := by
    intro j; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, embA]
    exact ⟨(sysReg_ne_fA 10 (by decide) j).symm, (sysReg_ne_fA 11 (by decide) j).symm,
      (sysReg_ne_fA 12 (by decide) j).symm, (sysReg_ne_fA 13 (by decide) j).symm⟩
  let preTime := c_prol.time + (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0)
  suffices hLoop : ∀ (fuel : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs rChain r_A)) (wAcc wRem : ℕ),
      RAMDataFits w c_A.data →
      ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS
        (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel wAcc c_A →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (fun _ bs => bs.head? = some false)
        p₁ T_exec ansMPS fuel c_A →
      ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec ansMPS fuel wRem c_A →
      wAcc + wRem ≤ W_mp → c_A.queries ≤ cap0 →
      GlobalStateInv w c_L → c_L.pc = p1BasePC + c_A.pc →
      c_L.data.regs (capReg 0) = cap0 - c_A.queries → c_L.data.regs (capReg 1) = cap1 →
      (∀ j : Fin r_A, c_L.data.regs (embA j) = c_A.data.regs j) →
      (∀ i : Fin rChain, 3 ≤ i.val → c_L.data.regs (fR i) = 0) →
      (∀ a < 4 * bankSz w, c_L.data.mem a = c_A.data.mem a) →
      (∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_L.data.mem a = 0) →
      (saveTopSlot28 = true →
        unpackWords w c_L.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x) →
      c_L.queries = c_A.queries →
      c_L.time ≤ preTime + c_A.time + c_A.queries * hybPrimQueryGlue + 12 * wAcc →
      c_L.time + ((T_exec - c_A.time) + (c_exec - c_A.queries) * hybPrimQueryGlue +
        12 * wRem + 16200) + postStart ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final (cap0 - c_A.queries) cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
        (hybLiftStage1AnsComp (nAns := nAns) HE (none : Option (List Bool × RAMCfg r_A))
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A)) >>=
          fun res =>
            hybLiftStage1AnsComp (nAns := nAns) HE ([], RAMSnapshot.empty r_A)
              (match res with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r_A)) >>= K_halt) by
    have hInitLoop := hLoop T_exec c_A₀ c_p1 0 W_mp hFitsA₀ hHT₀ hC₀ hW₀
      (Nat.zero_add W_mp).le (Nat.zero_le _) hGP1 (by dsimp only [c_A₀]; rw [hpcP1, Nat.add_zero])
      (by dsimp only [c_A₀]; rw [Nat.sub_zero]; exact hCap0P1) hCap1P1
      (fun j => by dsimp only [c_A₀]; exact hFA_p1 j) (fun i _ => hFR_p1 i)
      (fun a ha => by dsimp only [c_A₀]; exact hMem12_p1 a (by clear * - ha; omega))
      (fun a _ ha12 => hMem12_p1 a ha12) hUnpT28_p1 (by dsimp only [c_A₀]; exact hQP1)
      (by dsimp only [preTime, c_A₀] at htP1 ⊢; clear * - htP1; omega)
      (by dsimp only [c_A₀]; simp only [Nat.sub_zero]; exact hybProl_init_time htP1 hTimeProl)
    dsimp only [c_A₀] at hInitLoop; rw [Nat.sub_zero] at hInitLoop; exact hInitLoop
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hHT; exact False.elim hHT
  | succ fuel ih =>
      intro c_A c_L wAcc wRem hFitsA hHT hC hW hWAccRem hQLeCap0 hGL hpcL hC0 hC1
        hRegs hFR3 hMem hMem4_12 hT28 hQL htL_acc hTime
      have hH := ramRunHaltsTimedWords_to_ramRunHaltsAt (MPrimGA ℓ Pt + SessGA ℓ) hHT
      have hTime16200 : c_L.time + 16200 ≤ maxTime :=
        le_trans (le_trans (Nat.add_le_add_left (Nat.le_add_left 16200 _) c_L.time)
          (Nat.le_add_right _ postStart)) hTime
      have hTime20 : c_L.time + 20 ≤ maxTime :=
        le_trans (Nat.add_le_add_left (by decide) c_L.time) hTime16200
      rcases adv_step_classify_at (MPrimGA ℓ Pt + SessGA ℓ) spec_out embA hInjA
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB hNodupSys hDisjSysA
          (maxTime_L := maxTime) (faultPC := faultPC) hProgUnit hH hpcL hRegs hMem with
        ⟨c_A', hSW, hH', hts, hqs, hStepL⟩ |
        ⟨d, s, c_A_next, hpA, hPreT, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_sum, rem, hpA, ⟨hk, hSite⟩, hPreQ, hPreT, hFitInA,
          hIcoIn, hUnpL, hDec, hAnsA, hStubL⟩ |
        ⟨ptr, len, outBits, c_A', hpA, hSW, hts, hUnpH, hPreT, hFitH, hIcoH, _, hStubL⟩
      · have hcAT_lt : c_A.time < T_exec := by
          cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; clear * - this hts; omega
        obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', hqL', hTcL'⟩ :=
          hStepL (by clear * - hTime20; omega)
        have hExA : ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A =
            ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A' := by
          rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW, pure_bind]
        have hFitsA' : RAMDataFits w c_A'.data := ramDataFits_of_stepWithin_hyb hFitsA (by rw [hSW]; simp)
        have hC' := ramCanonQueriesBufAt_of_det hC hSW
        have hDiff0 : c_A'.time - c_A.time - 1 = 0 := by omega
        have hHT' : ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS
            (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel wAcc c_A' := by
          have hStepT := hHT.2.2.2.2.2 (.next c_A') (by rw [hSW]; simp [supportAnsAt])
          dsimp only [ramRunHaltsTimedWords] at hStepT
          rcases hp : p₁[c_A.pc]? with _ | ins
          · simp only [hp] at hStepT; exact hStepT
          · simp only [hp] at hStepT
            cases ins with
            | query p1 l1 o1 ol1 =>
                by_cases hHd : (unpackWords w c_A.data.mem (c_A.data.regs p1) (c_A.data.regs l1)).head? = some false
                · simp only [hHd, ↓reduceIte, hDiff0, Nat.add_zero] at hStepT; exact hStepT
                · simp only [hHd, ↓reduceIte, Nat.add_zero] at hStepT; exact hStepT
            | _ => simpa only [Nat.add_zero] using hStepT
        have hW' : ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec ansMPS fuel wRem c_A' := by
          have hWStep := hW (.next c_A') (by rw [hSW]; simp [supportAnsAt])
          dsimp only [ramMPrimWordsAt] at hWStep
          rcases hp : p₁[c_A.pc]? with _ | ins
          · simp only [hp] at hWStep; exact hWStep
          · simp only [hp] at hWStep
            cases ins with
            | query p1 l1 o1 ol1 =>
                by_cases hHd : (unpackWords w c_A.data.mem (c_A.data.regs p1) (c_A.data.regs l1)).head? = some false
                · simp only [hHd, ↓reduceIte, hDiff0, Nat.sub_zero] at hWStep; exact hWStep.2
                · simp only [hHd, ↓reduceIte] at hWStep; exact hWStep
            | _ => exact hWStep
        have hGL' : GlobalStateInv w c_L' :=
          { hZero := (hFrR regZero fun j => sysReg_ne_fA 0 (by decide) j).trans hGL.hZero
            hOne := (hFrR regOne fun j => sysReg_ne_fA 1 (by decide) j).trans hGL.hOne
            hW := (hFrR regW fun j => sysReg_ne_fA 2 (by decide) j).trans hGL.hW
            hMemFits := fun a => by
              by_cases ha : a < 4 * bankSz w
              · rw [hMem' a ha]; exact hFitsA'.2 a
              · rw [hMemO a (by omega)]; exact hGL.hMemFits a
            hTouched := fun a ha => by
              rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI
              · exact hGL.hTouched a ha0
              · simp only [Finset.mem_Ico] at haI; omega
            hCapsFit := fun cls => by rw [hFrR (capReg cls) fun j => capReg_ne_fA cls j]; exact hGL.hCapsFit cls }
        rw [hExL, hExA, ← hqs]
        exact ih c_A' c_L' wAcc wRem hFitsA' hHT' hC' hW' hWAccRem (by rw [hqs]; exact hQLeCap0)
          hGL' hpcL' (by rw [hFrR (capReg 0) fun j => capReg_ne_fA 0 j, hC0, hqs])
          ((hFrR (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1) hRegs'
          (fun i hi => (hFrR (fR i) fun j => fR_ne_fA i j).trans (hFR3 i hi)) hMem'
          (fun a ha4 ha12 => (hMemO a ha4).trans (hMem4_12 a ha4 ha12))
          (fun hSave => (unpackWords_congr w (slotBase w slotWords 28) inBitLen fun _ _ =>
            hMemO _ (by unfold slotBase; clear * - hPosB; omega)).trans (hT28 hSave))
          (by rw [hqL', hQL, hqs]) (by rw [hts, hqs]; clear * - htL' htL_acc; omega)
          (by rw [hts, hqs]; exact hybProl_step1_time (le_of_eq htL') hcAT_lt hTime)
      · have hcAT_lt : c_A.time < T_exec := by clear * - hPreT; omega
        obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by clear * - hTime20; omega)
        have hSimL : simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c_A.data.regs s))) >>= fun v =>
            simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime (c_L_next v))) := by
          rw [hExL, simulateQ_bind]; simp [restrictAnsAt]
        have hSimR : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS) (.inl (c_A.data.regs s))) >>= fun v =>
            simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec (c_A_next v))) := by
          rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW, bind_assoc, simulateQ_bind]; simp [restrictAnsAt]
        rw [hSimL, hSimR]
        change CoupPureQB _ _ _ (cap0 - c_A.queries) cap1 _
          ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c_A.data.regs s))) >>=
            fun v => hybLiftStage1AnsComp (nAns := nAns) HE _
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec (c_A_next v)))) >>= _)
        rw [bind_assoc]
        refine CoupPureQB.query_inl (P0 := liftPred (clsP 0)) (P1 := liftPred (clsP 1))
          (c_A.data.regs s) rfl rfl _ _ fun v => ?_
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htv, hqv, hTcv⟩ := hBrL v
        have hFitsAv : RAMDataFits w (c_A_next v).data := ramDataFits_of_stepWithin_hyb hFitsA
          (by rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩)
        have hInSuppV : RAMStep.next (c_A_next v) ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
            (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c_A) := by
          unfold supportAnsAt; rw [hSW, simulateQ_bind, mem_support_bind_iff]
          exact ⟨v, by simp [restrictAnsAt], by simp⟩
        have hHTv : ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS
            (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel wAcc (c_A_next v) := by
          simpa [hpA] using hHT.2.2.2.2.2 (.next (c_A_next v)) hInSuppV
        have hCv := ramCanonQueriesBufAt_of_rand hC hSW v
        have hWv : ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec ansMPS fuel wRem (c_A_next v) := by
          simpa [hpA] using hW (.next (c_A_next v)) hInSuppV
        have hGLv : GlobalStateInv w (c_L_next v) :=
          { hZero := (hFrv regZero fun j => sysReg_ne_fA 0 (by decide) j).trans hGL.hZero
            hOne := (hFrv regOne fun j => sysReg_ne_fA 1 (by decide) j).trans hGL.hOne
            hW := (hFrv regW fun j => sysReg_ne_fA 2 (by decide) j).trans hGL.hW
            hMemFits := fun a => by rw [hMemv]; exact hGL.hMemFits a
            hTouched := fun a ha => by rw [hTcv] at ha; exact hGL.hTouched a ha
            hCapsFit := fun cls => by rw [hFrv (capReg cls) fun j => capReg_ne_fA cls j]; exact hGL.hCapsFit cls }
        have hMemAv : ∀ a < 4 * bankSz w, (c_L_next v).data.mem a = (c_A_next v).data.mem a := by
          intro a ha
          have hMemEqA : (c_A_next v).data.mem = c_A.data.mem := by
            unfold ramStepWithin ramStep at hSW
            simp only [hpA, ramInstrPreCost, hPreT, ↓reduceIte, bind_assoc] at hSW
            have hMemS : RAMStep.next (c_A_next v) ∈
                support ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl (c_A.data.regs s))) :
                  OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) _) >>=
                  fun u => (pure (.next (c_A_next u)) :
                    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (RAMStep r_A))) := by
              rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
            rw [← hSW, mem_support_bind_iff] at hMemS
            obtain ⟨u, _, hPure⟩ := hMemS
            by_cases hFitU : Fits w u.val
            · by_cases hT2 : c_A.time + 1 ≤ T_exec
              · simp [hFitU, hT2, RAMData.set] at hPure; rw [hPure]
              · omega
            · simp [hFitU] at hPure
          rw [hMemv, hMemEqA, hMem a ha]
        have hQvEq := (hTQv v).2
        rw [← hQvEq]
        exact ih (c_A_next v) (c_L_next v) wAcc wRem hFitsAv hHTv hCv hWv hWAccRem
          (by rw [hQvEq]; exact hQLeCap0) hGLv hpcLv
          (by rw [hFrv (capReg 0) fun j => capReg_ne_fA 0 j, hC0, hQvEq])
          ((hFrv (capReg 1) fun j => capReg_ne_fA 1 j).trans hC1) hRegsv
          (fun i hi => (hFrv (fR i) fun j => fR_ne_fA i j).trans (hFR3 i hi)) hMemAv
          (fun a ha4 ha12 => by rw [hMemv]; exact hMem4_12 a ha4 ha12)
          (fun hSave => by rw [hMemv]; exact hT28 hSave) (by rw [hqv, hQL, hQvEq])
          (by rw [(hTQv v).1, hQvEq]; clear * - htv htL_acc; omega)
          (by rw [(hTQv v).1, hQvEq]; exact hybProl_step1_time (le_of_eq htv) hcAT_lt hTime)
      · have hcAT_lt : c_A.time < T_exec := by clear * - hPreT; omega
        have hFitK : Fits w k := lt_trans hk hSitesLt
        rcases q_sum with pq | sq
        swap
        · exfalso
          obtain ⟨_, hBsTrue, _⟩ := tail_of_decode_inr_hyb hDec
          have hHd := hC.1; simp only [hpA] at hHd
          have hEqFalse := hHd hPreT; rw [hBsTrue] at hEqFalse; simp at hEqFalse
        obtain ⟨tl, hBsFalse, _⟩ := head_false_of_decode_inl_hyb hDec
        have hPosWIn : 0 < wordsFor w (c_A.data.regs len) := by
          have hLenPos : 0 < c_A.data.regs len := by
            have hULen := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
            rw [hBsFalse] at hULen; simp at hULen; omega
          unfold wordsFor; simp [show ¬ w = 0 by clear * - hw0; omega]; clear * - hLenPos hw0; omega
        obtain ⟨c_q, hExStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRIQ, hFrQ⟩ :=
          hStubL hFitK (by clear * - hTime20; omega)
        let c_qs1 := RAMCfg.mk primCallPC (c_q.data.set (regHubCaller hrChain) callerBase)
          (c_q.time + 1) c_q.queries c_q.touched
        have eQS0 : ramExec (spec := spec_out) w p maxTime c_q = ramExec (spec := spec_out) w p maxTime c_qs1 := by
          simpa [c_qs1, primCallPC, hpcQ] using exec_const (spec := spec_out) c_q
            (by rw [hpcQ]; exact hProgSetC 0 (by simp [setCCode]))
            (by unfold Fits; have : 58 < 2 ^ 64 := by decide
                have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
                clear * - hCallerSmall this h64; omega)
            (by clear * - htQ hTime20; omega)
        have hFrQs1 : ∀ rg : Fin (linkRegs rChain r_A),
            rg ∉ ([regHubCaller hrChain, regAPtr, regALen, regAOut, regRetIdx] : List _) →
            c_qs1.data.regs rg = c_L.data.regs rg := by
          intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          rcases hrg with ⟨nHC, nAP, nAL, nAO, nRI⟩
          dsimp only [c_qs1, RAMData.set]; rw [Function.update_of_ne nHC]; exact hFrQ rg (by simp [nAP, nAL, nAO, nRI])
        have hGL_qs1 : GlobalStateInv w c_qs1 :=
          { hZero := (hFrQs1 regZero (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨sysReg_ne_fR 0 (by decide) _, sysReg_ne (by decide), sysReg_ne (by decide),
                sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans hGL.hZero
            hOne := (hFrQs1 regOne (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨sysReg_ne_fR 1 (by decide) _, sysReg_ne (by decide), sysReg_ne (by decide),
                sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans hGL.hOne
            hW := (hFrQs1 regW (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨sysReg_ne_fR 2 (by decide) _, sysReg_ne (by decide), sysReg_ne (by decide),
                sysReg_ne (by decide), sysReg_ne (by decide)⟩)).trans hGL.hW
            hMemFits := fun a => by dsimp only [c_qs1, RAMData.set]; rw [hmemQ]; exact hGL.hMemFits a
            hTouched := fun a ha => by dsimp only [c_qs1] at ha; rw [htcQ] at ha; exact hGL.hTouched a ha
            hCapsFit := fun cls => by
              rw [hFrQs1 (capReg cls) (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨capReg_ne_fR cls _,
                  capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide),
                  capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)⟩)]
              exact hGL.hCapsFit cls }
        have hAPQs1 : c_qs1.data.regs regAPtr = c_A.data.regs ptr := by
          dsimp only [c_qs1, RAMData.set, regHubCaller]; rw [Function.update_of_ne (sysReg_ne_fR 10 (by decide) _)]; exact hAPQ
        have hALQs1 : c_qs1.data.regs regALen = c_A.data.regs len := by
          dsimp only [c_qs1, RAMData.set, regHubCaller]; rw [Function.update_of_ne (sysReg_ne_fR 11 (by decide) _)]; exact hALQ
        have hAOQs1 : c_qs1.data.regs regAOut = c_A.data.regs outR := by
          dsimp only [c_qs1, RAMData.set, regHubCaller]; rw [Function.update_of_ne (sysReg_ne_fR 12 (by decide) _)]; exact hAOQ
        have hRIQs1 : c_qs1.data.regs regRetIdx = k := by
          dsimp only [c_qs1, RAMData.set, regHubCaller]; rw [Function.update_of_ne (sysReg_ne_fR 13 (by decide) _)]; exact hRIQ
        have hC0Qs1 : c_qs1.data.regs (capReg 0) = cap0 - c_A.queries :=
          (hFrQs1 (capReg 0) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨capReg_ne_fR 0 _, capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
              capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
              capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide),
              capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC0
        have hC1Qs1 : c_qs1.data.regs (capReg 1) = cap1 :=
          (hFrQs1 (capReg 1) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨capReg_ne_fR 1 _, capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
              capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
              capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide),
              capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)⟩)).trans hC1
        let nextA : (MPrimGA ℓ Pt).Range pq → RAMCfg r_A := fun a =>
          let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
          let ws := packBits w bits
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
            time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
            queries := c_A.queries + 1
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
        have hSW_q : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c_A =
          (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inr (.inl pq))) >>= fun a =>
            let b := BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
            if Fits w b.length ∧ Fits w (c_A.data.regs outR + (packBits w b).length) then
              if (nextA a).time ≤ T_exec then pure (.next (nextA a)) else pure .fault
            else pure .fault) := by
          have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_exec := by omega
          unfold ramStepWithin ramStep
          simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitInA, hDec, bind_assoc]
          refine bind_congr fun a => ?_; dsimp only [nextA]
          by_cases h1 : Fits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length ∧
              Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length)
          · by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
                (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ T_exec
            · simp [h1, h2, Finset.union_assoc]
            · simp [h1, h2]
          · simp [h1]
        have hSimQ : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS) (.inr (.inl pq))) >>=
            fun ans => simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
              (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec (nextA ans.1))) := by
          rw [ramExec_step w p₁ T_exec c_A hcAT_lt, hSW_q, bind_assoc, simulateQ_bind]
          simp only [simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
          refine bind_congr fun ans => ?_
          obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA ans.1 ans.2
          have hBoth : Fits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length ∧
              Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) := ⟨hFB, hFO⟩
          dsimp only [nextA] at hTA ⊢; simp [hBoth, hTA]
        have hW_pq : ∀ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
            let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
            let dw := wordsFor w (c_A.data.regs len) + (packBits w bits).length
            dw ≤ wRem ∧
            ramMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec ansMPS fuel (wRem - dw) (nextA a) ∧
            ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS
              (fun s => ∀ a ∈ s, a < 4 * bankSz w) post₁ fuel (wAcc + dw) (nextA a) := by
          intro a ha
          have hS : ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS (.inl pq) a :=
            (shortAnsAt_sum_inl_iff _ _ pq a).2 ha
          obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA a hS
          have hInSupp : RAMStep.next (nextA a) ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
              (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c_A) := by
            unfold supportAnsAt; rw [hSW_q, simulateQ_bind, mem_support_bind_iff]
            refine ⟨a, by simp [restrictAnsAt]; exact hS, ?_⟩
            have hBoth : Fits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length ∧
                Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) := ⟨hFB, hFO⟩
            dsimp only [nextA] at hTA ⊢; simp [hBoth, hTA]
          have hWStep := hW (.next (nextA a)) hInSupp
          have hHTStep := hHT.2.2.2.2.2 (.next (nextA a)) hInSupp
          simp only [hpA, hBsFalse, List.head?_cons, ↓reduceIte] at hWStep hHTStep
          have hDiff : (nextA a).time - c_A.time - 1 =
              wordsFor w (c_A.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length := by
            dsimp only [nextA]; clear * - hw0; omega
          rw [hDiff] at hWStep hHTStep
          exact ⟨hWStep.1, hWStep.2, hHTStep⟩
        rw [hExStub, eQS0, hSimQ]
        change CoupPureQB _ _ _ (cap0 - c_A.queries) cap1 _
          ((HE.simMPrim pq >>= fun ans =>
            hybLiftStage1AnsComp (nAns := nAns) HE _
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec (nextA ans.1)))) >>= _)
        rw [bind_assoc]
        intro hB0 hB1
        obtain ⟨hPos0, hNextQB⟩ := HE.hSimQB pq _ (cap0 - c_A.queries) cap1 hB0 hB1
        have hCallerLt : callerBase < (preRets ++ [basePC + preLen + unitLen + 35] ++ postRets).length := by
          simp [List.length_append, hPreLen]
        have hRetTargetEq :
            (preRets ++ [basePC + preLen + unitLen + 35] ++ postRets)[callerBase]'hCallerLt = primCallPC + 34 := by
          rw [List.getElem_append_left (by simp [List.length_append, hPreLen]),
            List.getElem_append_right (by clear * - hPreLen; omega)]
          simp only [hPreLen, Nat.sub_self, List.getElem_cons_zero]
          dsimp only [primCallPC, p1QStubPC, p1BasePC]
        obtain ⟨⟨a_ne, ha_ne⟩⟩ := hMpNE pq
        obtain ⟨hDwLe_ne, _, _⟩ := hW_pq a_ne ha_ne
        obtain ⟨nextH, hSimH, hPropsH⟩ :=
          HE.exec_mprim G_geom hMode hCallerLt hRetTargetEq H hProgCall pq rem c_qs1 hGL_qs1
            rfl (by simp [c_qs1, RAMData.set]) (by rw [hC0Qs1]; exact hPos0)
            (by rw [hAPQs1, hALQs1]
                have hIn := hIcoIn (c_A.data.regs ptr + wordsFor w (c_A.data.regs len) - 1)
                  (Finset.mem_Ico.2 ⟨by clear * - hPosWIn; omega, by clear * - hPosWIn; omega⟩)
                clear * - hIn hPosWIn; omega)
            (by rw [hALQs1]; exact fits_w_add_of_wf_le hw0 hTExecMulW (by clear * - hPreT; omega))
            (by rw [hALQs1]; clear * - hPreT hTExecLtBank; omega)
            (by rw [hAPQs1, hALQs1]; dsimp only [c_qs1, RAMData.set]; rw [hmemQ, hUnpL]; exact hDec)
            (fun a ha => by
              dsimp only
              have hS := (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns) pq a).2 ha
              obtain ⟨hFB, hFO, hTA, hIcoOut, _⟩ := hAnsA a hS
              obtain ⟨hDwLe, _, _⟩ := hW_pq a ha
              dsimp only [nextA] at hTA
              have hF1 : Fits w (w + (BitCodec.encode (⟨.inl pq, a⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length) :=
                fits_w_add_of_wf_le hw0 hTExecMulW (by rw [← packBits_length hw0]; clear * - hTA; omega)
              have hB1 : 1 + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ bankSz w := by
                clear * - hTA hTExecLtBank; omega
              have hOut1 : c_qs1.data.regs regAOut + (packBits w (BitCodec.encode (⟨.inl pq, a⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ 4 * bankSz w := by
                rw [hAOQs1]
                have hPosPB := packBits_inl_length_pos_hyb hw0 pq a
                have hInO := hIcoOut (c_A.data.regs outR + (packBits w (BitCodec.encode
                    (⟨.inl pq, a⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length - 1)
                  (Finset.mem_Ico.2 ⟨by clear * - hPosPB; omega, by clear * - hPosPB; omega⟩)
                clear * - hInO hPosPB; omega
              have hTm1 : c_qs1.time + 70 + 2 * (callerBase + 1) + 12 * wordsFor w (c_qs1.data.regs regALen) +
                  12 * (packBits w (BitCodec.encode (⟨.inl pq, a⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length ≤ maxTime := by
                rw [hALQs1]; dsimp only [c_qs1]
                exact hybProl_mp_pre1 htQ hCallerSmall hPreQ hDwLe hTime
              exact ⟨hF1, hB1, hOut1, hTm1⟩)
            (by rw [hALQs1]; dsimp only [c_qs1]; exact hybProl_mp_pre2 htQ hPreQ hDwLe_ne hTime)
        rw [hSimH]
        refine CoupPure.bind (CoupPure.refl (HE.simMPrim pq)) fun ans₁ ans₂ hAnsEq => ?_
        subst hAnsEq
        obtain ⟨hGL_nh, hpc_nh, hOL_nh, _, hSO_nh, hC0_nh, hSaved_nh, hMemIn_nh, hMemOut_nh, hq_nh, ht_nh⟩ :=
          hPropsH ans₁
        have hS : ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS (.inl pq) ans₁.1 :=
          (shortAnsAt_sum_inl_iff _ _ pq ans₁.1).2 ans₁.2
        obtain ⟨hFB, hFO, hTA, hIcoOut, _⟩ := hAnsA ans₁.1 hS
        have hCNext := hC.2 (.next (nextA ans₁.1)) (by
          unfold supportAnsAt; rw [hSW_q, simulateQ_bind, mem_support_bind_iff]
          refine ⟨ans₁.1, by simp [restrictAnsAt]; exact hS, ?_⟩
          have hBoth : Fits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')).length ∧
              Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length) := ⟨hFB, hFO⟩
          dsimp only [nextA] at hTA ⊢; simp [hBoth, hTA])
        obtain ⟨hDwLe, hWNext, hHTNext⟩ := hW_pq ans₁.1 ans₁.2
        let bits := BitCodec.encode (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q'')
        have hTime_nh : (nextH ans₁).time + (2 * w + 6) ≤ maxTime := by
          rw [hALQs1] at ht_nh; dsimp only [c_qs1] at ht_nh
          exact hybProl_mp_nh_time ht_nh htQ hCallerSmall hwHi hPreQ hDwLe hTime
        have hRI_nh : (nextH ans₁).data.regs regRetIdx = k :=
          (hSaved_nh regRetIdx (isHubSavedReg_regRetIdx hrChain 0) (sysReg_ne_fR 13 (by decide) _)).trans hRIQs1
        have hLeafK := getElem_advDispLeaves_hyb embA p1BasePC (advQuerySitesAux 0 p₁) hk hSite
        have hFuelLeW : advDispFuel (advQuerySitesAux 0 p₁).length ≤ w :=
          advDispFuel_le_of_lt_pow hw1 hSitesLt
        obtain ⟨c_d, hExPost, hGL_d, hpcD, hmemD, hqD, hValD, hFrAll, htD⟩ :=
          hybPostHub_exec (spec_out := spec_out) hw1 hSitesLt hk hLeafK hProgPostHub hProgDisp
            (nextH ans₁) bits.length hGL_nh hpc_nh hOL_nh hRI_nh hTime_nh
        have hFitsNextA : RAMDataFits w (nextA ans₁.1).data :=
          ramDataFits_queryNext_hyb hFitsA outLen outR bits hFB
        have hRegsD : ∀ j : Fin r_A, c_d.data.regs (embA j) = (nextA ans₁.1).data.regs j := by
          intro j; dsimp only [nextA]
          by_cases hj : j = outLen
          · subst hj; rw [Function.update_self, hValD]
          · rw [Function.update_of_ne hj,
              hFrAll (embA j) (sysReg_ne_fA 16 (by decide) j).symm
                (sysReg_ne_fA 20 (by decide) j).symm (fun hEq => hj (hInjA hEq)),
              hSaved_nh (embA j) (isHubSavedReg_fA hrChain 0 j) (fR_ne_fA _ j).symm,
              hFrQs1 (embA j) (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨(fR_ne_fA _ j).symm, (sysReg_ne_fA 10 (by decide) j).symm,
                  (sysReg_ne_fA 11 (by decide) j).symm, (sysReg_ne_fA 12 (by decide) j).symm,
                  (sysReg_ne_fA 13 (by decide) j).symm⟩),
              hRegs j]
        have hMemOutHub : ∀ a, a < 12 * bankSz w ∨ 14 * bankSz w ≤ a →
            (a < c_A.data.regs outR ∨ c_A.data.regs outR + (packBits w bits).length ≤ a) →
            c_d.data.mem a = c_L.data.mem a := by
          intro a hOutHub hOutAns
          rw [hmemD, hMemOut_nh a (by unfold hubBuf1Addr hubBuf2Addr; clear * - hOutHub; omega)
            (by rw [hAOQs1]; exact hOutAns)]
          dsimp only [c_qs1]; exact hmemQ ▸ rfl
        have hMemD : ∀ a < 4 * bankSz w, c_d.data.mem a = (nextA ans₁.1).data.mem a := by
          intro a ha; dsimp only [nextA]
          by_cases hIn : c_A.data.regs outR ≤ a ∧ a < c_A.data.regs outR + (packBits w bits).length
          · have hk' : a - c_A.data.regs outR < (packBits w bits).length := by omega
            have hEqA : a = c_A.data.regs outR + (a - c_A.data.regs outR) := by omega
            have hEqHub : c_qs1.data.regs regAOut + (a - c_A.data.regs outR) = a := by rw [hAOQs1]; omega
            rw [hmemD]
            conv_lhs => rw [← hEqHub, hMemIn_nh _ hk']
            conv_rhs => rw [hEqA, writeWords_in _ _ _ _ hk']
          · dsimp only [bits] at hIn
            rw [hMemOutHub a (Or.inl (by clear * - ha; omega)) (by dsimp only [bits]; clear * - hIn; omega),
              writeWords_out _ _ _ _ (by clear * - hIn; omega), hMem a ha]
        have hC0D : c_d.data.regs (capReg 0) = cap0 - (c_A.queries + 1) := by
          rw [hFrAll (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))
            (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fA 0 _),
            hC0_nh, hC0Qs1]; omega
        have hC1D : c_d.data.regs (capReg 1) = cap1 := by
          rw [hFrAll (capReg 1) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))
            (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_fA 1 _),
            hSaved_nh (capReg 1) (isHubSavedReg_otherCap hrChain (by decide)) (capReg_ne_fR 1 _),
            hC1Qs1]
        have hFR3_d : ∀ i : Fin rChain, 3 ≤ i.val → c_d.data.regs (fR i) = 0 := by
          intro i hi3
          rw [hFrAll (fR i) (sysReg_ne_fR 16 (by decide) i).symm (sysReg_ne_fR 20 (by decide) i).symm (fR_ne_fA i _)]
          by_cases hi3eq : i.val = 3
          · have hEq : fR (r_A := r_A) i = regAdvSaveOut := by apply congrArg fR; ext; exact hi3eq
            rw [hEq]; exact hSO_nh
          · rw [hSaved_nh (fR i) (isHubSavedReg_fR hrChain 0 i (by omega) (by omega))
                (fun h => hi3eq (congrArg Fin.val (fR_injective h))),
              hFrQs1 (fR i) (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨fun h => by have := congrArg Fin.val (fR_injective h); dsimp [regHubCaller] at this; omega,
                  (sysReg_ne_fR 10 (by decide) i).symm, (sysReg_ne_fR 11 (by decide) i).symm,
                  (sysReg_ne_fR 12 (by decide) i).symm, (sysReg_ne_fR 13 (by decide) i).symm⟩)]
            exact hFR3 i hi3
        have hMem4_12_d : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_d.data.mem a = 0 := by
          intro a ha4 ha12
          rw [hMemOutHub a (Or.inl ha12) (by
            dsimp only [bits]
            by_cases hP0 : (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ :
                Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length = 0
            · rw [hP0, Nat.add_zero]; exact Nat.lt_or_ge _ _
            · have hPosPB : 0 < (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length := by omega
              have hInO := hIcoOut (c_A.data.regs outR + (packBits w (BitCodec.encode
                  (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length - 1)
                (Finset.mem_Ico.2 ⟨by clear * - hPosPB; omega, by clear * - hPosPB; omega⟩)
              exact Or.inr (by clear * - hInO hPosPB ha4; omega))]
          exact hMem4_12 a ha4 ha12
        have hT28_d : saveTopSlot28 = true →
            unpackWords w c_d.data.mem (slotBase w slotWords 28) inBitLen = BitCodec.encode x := by
          intro hSave
          refine (unpackWords_congr w (slotBase w slotWords 28) inBitLen fun idx _ => ?_).trans (hT28 hSave)
          exact hMemOutHub _ (Or.inr (by unfold slotBase; clear * - hPosB; omega)) (by
            dsimp only [bits]
            by_cases hP0 : (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ :
                Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length = 0
            · rw [hP0, Nat.add_zero]; exact Nat.lt_or_ge _ _
            · have hPosPB : 0 < (packBits w (BitCodec.encode (⟨.inl pq, ans₁.1⟩ :
                  Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length := by omega
              have hInO := hIcoOut (c_A.data.regs outR + (packBits w (BitCodec.encode
                  (⟨.inl pq, ans₁.1⟩ : Σ q'', (MPrimGA ℓ Pt + SessGA ℓ).Range q''))).length - 1)
                (Finset.mem_Ico.2 ⟨by clear * - hPosPB; omega, by clear * - hPosPB; omega⟩)
              exact Or.inr (by unfold slotBase; clear * - hInO hPosPB hPosB; omega))
        have hNextQEq : (nextA ans₁.1).queries = c_A.queries + 1 := rfl
        have hCapSubEq : cap0 - (nextA ans₁.1).queries = cap0 - c_A.queries - 1 := by rw [hNextQEq]; omega
        rw [hExPost]
        have hStepIH := ih (nextA ans₁.1) c_d
          (wAcc + (wordsFor w (c_A.data.regs len) + (packBits w bits).length))
          (wRem - (wordsFor w (c_A.data.regs len) + (packBits w bits).length))
          hFitsNextA hHTNext hCNext hWNext
          (by dsimp only [bits] at hDwLe ⊢; clear * - hDwLe hWAccRem; omega)
          (by rw [hNextQEq]; clear * - hPos0; omega)
          hGL_d (by dsimp only [nextA]; omega) (by rw [hNextQEq]; exact hC0D)
          hC1D hRegsD hFR3_d hMemD hMem4_12_d hT28_d
          (by rw [hqD, hq_nh]; dsimp only [c_qs1]; rw [hqQ, hQL, hNextQEq])
          (by rw [hALQs1] at ht_nh; dsimp only [c_qs1] at ht_nh; dsimp only [nextA, bits] at ht_nh ⊢
              exact hybProl_mp_ih_acc htD ht_nh htQ hCallerSmall hwHi hFuelLeW htL_acc)
          (by rw [hALQs1] at ht_nh; dsimp only [c_qs1] at ht_nh; dsimp only [nextA, bits] at ht_nh hTA ⊢
              exact hybProl_mp_ih_rem htD ht_nh htQ hCallerSmall hwHi hFuelLeW hTA hPreQ hDwLe hTime)
        rw [hCapSubEq] at hStepIH
        exact hStepIH (hNextQB ans₁).1 (hNextQB ans₁).2
      · obtain ⟨c_h0, hExH, hpcH0, hmemH0, hqH0, htcH0, htH0, hAPH0, _, hFrH0⟩ :=
          hStubL (by clear * - hTime20; omega)
        exact hybProl_halt_branch HE G_geom hd p₁ hPostCtx hProgHPre hProgApp hProgEnd
          Rel_final K_halt x cap0 cap1 preTime hCont c_A c_A' c_L c_h0 wAcc wRem ptr len outBits
          hFitsA hHT hWAccRem hGL hC0 hC1 hRegs hFR3 hMem hMem4_12 hT28 hQL htL_acc hTime16200
          hpA hSW hUnpH hPreT hFitH hIcoH hExH hpcH0 hmemH0 hqH0 htcH0 htH0 hAPH0 hFrH0

@[expose] def hybLiftMP_adv {Pt : Type} (w ℓ : ℕ) {ιW : Type} (W_leaf : OracleSpec ιW)
    (pq : (MPrimGA ℓ Pt).Domain) :
    OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) ((MPrimGA ℓ Pt).Range pq) :=
  (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩))) :
    OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) _)

@[expose] def hybLiftMP_coin {Pt : Type} (w ℓ : ℕ)
    (pq : (MPrimGA ℓ Pt).Domain) :
    OracleComp (unifSpec + HybS0 w ℓ Pt) ((MPrimGA ℓ Pt).Range pq) :=
  (OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr (.inl ⟨pq⟩)) :
    OracleComp (unifSpec + HybS0 w ℓ Pt) _)

private theorem restrictAnsAt_liftStage1ToOut_hyb {Pt : Type} [BitCodec Pt]
    {w ℓ nAns : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) = Subtype.val <$> HE.simMPrim pq)
    {α β : Type} (dflt₁ : α) (dflt₂ : β) (f : α → β)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (hZeroSm : IsQueryBoundP X (fun q => q matches .inr (.inr _)) 0) :
    simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftStage1ToOut liftMP dflt₂ (f <$> X)) =
      (hybLiftStage1AnsComp (nAns := nAns) HE dflt₁
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) X) >>= fun a => pure (f a)) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp [liftStage1ToOut]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hZeroSm
      rcases q with u | (pq | _)
      · change simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            ((OracleSpec.query (spec := unifSpec + spec_out) (.inl u) : OracleComp (unifSpec + spec_out) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut liftMP dflt₂ (f <$> mx v)) =
          (((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
              OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>=
              fun v => hybLiftStage1AnsComp (nAns := nAns) HE dflt₁
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (mx v))) >>= fun a => pure (f a))
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_assoc]
        exact bind_congr fun v => ih v (by simpa using hZeroSm.2 v)
      · change simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (liftMP pq >>= fun a => liftStage1ToOut liftMP dflt₂ (f <$> mx a)) =
          ((HE.simMPrim pq >>= fun ans =>
              hybLiftStage1AnsComp (nAns := nAns) HE dflt₁
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (mx ans.1))) >>= fun a => pure (f a))
        rw [simulateQ_bind, hLiftRes pq, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
        refine bind_congr fun ans => ?_
        simp only [Function.comp, pure_bind]
        exact ih ans.1 (by simpa using hZeroSm.2 ans.1)
      · exfalso; rcases hZeroSm.1 with hF | hLt
        · simp at hF
        · omega

/-- Exposed wrapper around `liftStage1Pair (decodeOrDefault ctx₀ res.1, res.2)` for `hybPrologue`. -/
noncomputable abbrev hybToStage1Ctx {Pt : Type} [BitCodec Pt]
    {ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    {p₂ : RAMProgram r_A} (ctx₀ : PrefixCtx) (res : List Bool × RAMSnapshot r_A) :
    Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ :=
  liftStage1Pair (decodeOrDefault ctx₀ res.1, res.2)

private noncomputable def hybPrologue {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) = Subtype.val <$> HE.simMPrim pq)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {In_top : Type} [BitCodec In_top]
    {r_A slotWords depth inBitLen callerBase T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    {saveTopSlot28 : Bool}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (hCallerSmall : callerBase ≤ 58) (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A)
    (chainExtraTime : ℕ) (hTExecLtBank : T_exec + 1 ≤ bankSz w) (hTExecMulW : T_exec * (w + 1) + w < 2 ^ w)
    (hSitesLt₁ : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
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
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
      (RAMSnapshot.empty r_A) [])
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hQBs : ∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref) :
    TopPrologue spec_out ansOut mode clsP In_top
      (Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
      inBitLen r_A w slotWords depth (prefixCtxInitP0 w slotWords) saveTopSlot28 where
  comp _ :=
    liftStage1ToOut liftMP (ctx₀, none)
      (hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec) (W_mp := W_mp)
        (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) ctx₀ <$>
        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
          (RAMSnapshot.empty r_A) [])
  numCallers := 1
  callerBase := callerBase
  mkRetTargets basePC :=
    [basePC + (if saveTopSlot28 then 17 else 0) +
      (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 35]
  hRetLen _ := rfl
  codeLen := (if saveTopSlot28 then 17 else 0) +
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p₁).length + 97
  mkCode basePC nextPC afterDPC faultPC :=
    hybPrologueCode HE.isCoin w slotWords inBitLen callerBase saveTopSlot28 p₁
      basePC nextPC afterDPC faultPC
  hCodeLen := hybPrologueCode_length HE.isCoin w slotWords inBitLen callerBase saveTopSlot28 p₁
  hRetBounds basePC t ht := by simp only [List.mem_singleton] at ht; subst ht; exact ⟨by omega, by omega⟩
  hProgAllowed basePC nextPC afterDPC faultPC hNext hAfter hFlt hIn :=
    hybPrologueCode_progAllowed HE.isCoin w slotWords inBitLen callerBase saveTopSlot28 p₁
      basePC nextPC afterDPC faultPC hNext hAfter hFlt hIn
  instrBitsBound := 512 * (p₁.map ramInstrBits).sum + 60000
  hInstrBits := hybPrologueCode_instrBits_le G_geom HE.isCoin hInBank0 (by unfold immCapC; omega) saveTopSlot28 p₁
  subTime o := hybStage2SubTimeBudget n_sess nAns o + chainExtraTime
  subQueries _ := 0
  totalBudget :=
    (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
      (T_exec + c_exec * hybPrimQueryGlue + 12 * W_mp + 16200) +
      (q_sm * (hybPrimQueryGlue + stage2SessExtraGlue n_sess nAns) + 11 + chainExtraTime)
  totalQueries := c_exec
  exec := by
    intro β maxTime abortPC dPC faultPC basePC nextPC preRets postRets p
      hMode H hPreLen _hCallerFit hProg Rel_final postReserve K_next x hInEq
      cap0 cap1 c_prol hGProl hpcProl hCap0Prol hCap1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0
      hTimeProl hContNext
    have hHaltsR := ramPhaseHaltsTimedWords_with_hybReady hHalts₁ hQBs
    let toCtx := hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) ctx₀
    have hCompEq := restrictAnsAt_liftStage1ToOut_hyb (nAns := nAns) HE liftMP hLiftRes
      ([], RAMSnapshot.empty r_A) (ctx₀, none) toCtx
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec (RAMSnapshot.empty r_A) [])
      (hQBs T_exec 0).1
    dsimp only [toCtx] at hCompEq; rw [hCompEq, bind_assoc]; simp only [pure_bind]
    let extraTail := q_sm * (hybPrimQueryGlue + stage2SessExtraGlue n_sess nAns) + 11 + chainExtraTime
    have hTimeProl' : c_prol.time + ((if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
        T_exec + c_exec * hybPrimQueryGlue + 12 * W_mp + 16200) + (extraTail + postReserve) ≤ maxTime := by
      simpa only [extraTail, Nat.add_assoc] using hTimeProl
    refine hybPrologue_exec_coupQB HE hMpNE G_geom hd hInSlot hInBank0 hCallerSmall p₁
      (fun _ _ _ _ _ hP => hP.1) hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHaltsR hCanon₁
      hMode H hPreLen hProg Rel_final (extraTail + postReserve) (fun res => K_next (toCtx res))
      x hInEq hInZeroFalse cap0 cap1 c_prol
      hGProl hpcProl hCap0Prol hCap1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0 hTimeProl' ?_
    intro out₁ snap₁ ctx rem t₁ q₁ w₁ c_next hPostR hDecCtx _hFitsS _ht₁ hq₁ _hw₁
      hGL_next hSnapNext hUnpCtx hMem4_d hFR_d hpcNext hCap0Next hCap1Next hT28Next htNext hqNext
    obtain ⟨_, hReady, hMinSum⟩ := hPostR
    have hDecEq : decodeOrDefault ctx₀ out₁ = ctx := by simp [decodeOrDefault, hDecCtx]
    have hCtxEq : toCtx (out₁, snap₁) = (ctx, some ⟨snap₁, hReady⟩) := by
      dsimp only [toCtx, hybToStage1Ctx]; rw [hDecEq]; exact liftStage1Pair_of_ready hReady
    rw [hCtxEq]
    have hInitNext : InitBelow w (prefixCtxInitP0 w slotWords (ctx, some ⟨snap₁, hReady⟩)) depth c_next :=
      ⟨⟨hSnapNext, by rw [encode_prefixCtx_length]; exact hUnpCtx⟩, hMem4_d,
       fun i hi1 hi2 => hFR_d i (Or.inr ⟨hi1, hi2⟩)⟩
    have hTimeNext : c_next.time + (hybStage2SubTimeBudget n_sess nAns (ctx, some ⟨snap₁, hReady⟩) +
        chainExtraTime) + postReserve ≤ maxTime := by
      have hSubEq : hybStage2SubTimeBudget n_sess nAns (ctx, some ⟨snap₁, hReady⟩) + chainExtraTime =
          hybStage2MinCost (witZeroPrefixCtx, some ⟨snap₁, hReady⟩) + extraTail := by
        dsimp only [hybStage2SubTimeBudget, hybStage2MinCost, extraTail]; omega
      rw [hSubEq]
      have hTP : c_prol.time + ((if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
          (T_exec + c_exec * hybPrimQueryGlue + 12 * W_mp + 16200) + extraTail) + postReserve ≤ maxTime := by
        simpa only [extraTail, Nat.add_assoc] using hTimeProl
      clear * - htNext hMinSum hTP; omega
    exact hContNext (ctx, some ⟨snap₁, hReady⟩) (cap0 - q₁) cap1 c_next
      hGL_next hInitNext hpcNext hCap0Next hCap1Next rfl (by simpa only [topSlot28] using hT28Next)
      hTimeNext (by rw [hqNext, Nat.add_zero]; exact hq₁)

/-- Hybrid Challenger-mode (`CapMode.twoSum`) dynamic Stage-1 `TopPrologue` over `HybS0 w ℓ Pt + W_leaf`. -/
noncomputable def hybAdvPrologue {Pt : Type} [BitCodec Pt]
    (w ℓ : ℕ) {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A slotWords depth callerBase T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8) (hCallerSmall : callerBase ≤ 58)
    (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A) (chainExtraTime : ℕ)
    (hTExecLtBank : T_exec + 1 ≤ bankSz w) (hTExecMulW : T_exec * (w + 1) + w < 2 ^ w)
    (hSitesLt₁ : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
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
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
      (RAMSnapshot.empty r_A) [])
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hQBs : ∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref) :
    TopPrologue (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      .twoSum clsPredTwoSum Unit
      (Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
      0 r_A w slotWords depth (prefixCtxInitP0 w slotWords) false :=
  hybPrologue (hybMPrimEnv_adv w ℓ W_leaf bChal) (hybLiftMP_adv w ℓ W_leaf)
    (fun pq =>
      (simulateQ_spec_query
        (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (.inr (.inl (.inl ⟨pq⟩)))).trans
      (by
        simp only [hybMPrimEnv_adv, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply]
        rfl))
    hMpNE G_geom hd (fun h => Bool.noConfusion h)
    (by have := wordsFor_le_self w 0; have := G_geom.bank_ge_four; omega)
    (fun _ => rfl) hCallerSmall ctx₀ p₁ p₂ chainExtraTime hTExecLtBank hTExecMulW hSitesLt₁
    hWords₁ hHalts₁ hCanon₁ hQBs

/-- Hybrid PRG distinguisher-mode (`CapMode.one`) dynamic Stage-1 `TopPrologue` over `HybS0 w ℓ Pt`. -/
noncomputable def hybCoinPrologue {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A slotWords depth callerBase T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hSlot512 : wordsFor w 512 ≤ 2 * slotWords) (hBank512 : 1 + wordsFor w 512 ≤ 4 * bankSz w)
    (hCallerSmall : callerBase ≤ 58) (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A) (chainExtraTime : ℕ)
    (hTExecLtBank : T_exec + 1 ≤ bankSz w) (hTExecMulW : T_exec * (w + 1) + w < 2 ^ w)
    (hSitesLt₁ : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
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
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
      (RAMSnapshot.empty r_A) [])
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hQBs : ∀ maxTime₁ maxTime₂ : ℕ,
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0 ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inr _)) q_sm ∧
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
        (RAMSnapshot.empty r_A) [] >>= fun res =>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
        (fun q => q matches .inr (.inl _)) c_pref) :
    TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      .one clsPredOne (BitVec 256 × BitVec 256)
      (Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂)
      512 r_A w slotWords depth (prefixCtxInitP0 w slotWords) true :=
  hybPrologue (hybMPrimEnv_coin w ℓ) (hybLiftMP_coin w ℓ)
    (fun pq =>
      (simulateQ_spec_query
        (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (.inr (.inl ⟨pq⟩))).trans
      (by
        simp only [hybMPrimEnv_coin, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply]
        rfl))
    hMpNE G_geom hd (fun _ => hSlot512) hBank512 (fun h => Bool.noConfusion h)
    hCallerSmall ctx₀ p₁ p₂ chainExtraTime hTExecLtBank hTExecMulW hSitesLt₁
    hWords₁ hHalts₁ hCanon₁ hQBs

/-! ### Query-Bound, Real-Oracle, Zero-Chain-Query, & Prefix-Count Combinators for `§2C`/`§2D` -/

theorem hybProl_noChal_adv {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) dflt X))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [liftStage1ToOut]
  | query_bind q mx ih =>
      rcases q with u | (pq | _)
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inl u) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) dflt (mx v))) _ 0
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact (isQueryBoundP_qbind_hyb _ _ _ _).2
          ⟨Or.inl Bool.false_ne_true, fun v => by dsimp only [liftPred]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih v⟩
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩))) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) ((MPrimGA ℓ Pt).Range pq)) >>=
              fun a => liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) dflt (mx a))) _ 0
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc]
        exact (isQueryBoundP_qbind_hyb _ _ _ _).2
          ⟨Or.inl Bool.false_ne_true, fun a => by dsimp only [liftPred, clsPredTwoSum]; simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply, pure_bind]; exact ih a.1⟩
      · simp [liftStage1ToOut]

theorem hybProl_sim_adv_eq_l3 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (w ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    {ιW : Type} (W_leaf : OracleSpec ιW) {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf)
        (liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) dflt X) =
      simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
        (liftStage1ToOut (liftMP_adv W_leaf) dflt X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
      rcases q with u | (pq | _)
      · change simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf)
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inl u) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) dflt (mx v)) =
          simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inl u) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut (liftMP_adv W_leaf) dflt (mx v))
        simp only [simulateQ_bind, simulateQ_spec_query]
        exact bind_congr ih
      · change simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf)
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩))) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) ((MPrimGA ℓ Pt).Range pq)) >>=
              fun a => liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) dflt (mx a)) =
          simulateQ (simMPrimAdv ℓ Pt MP W_leaf)
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inr (.inl pq)) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) ((MPrimGA ℓ Pt).Range pq)) >>=
              fun a => liftStage1ToOut (liftMP_adv W_leaf) dflt (mx a))
        simp only [simulateQ_bind, simulateQ_spec_query]
        rcases pq with pq₀ | spq <;> exact bind_congr ih
      · rfl

theorem hybProl_sim_coin_eq_l3 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (w ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    {α : Type} (dflt : α) (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    simulateQ (simPrimCoin (hybImpl (w := w) MP))
        (liftStage1ToOut (hybLiftMP_coin w ℓ) dflt X) =
      simulateQ (simMPrimCoin ℓ Pt MP)
        (liftStage1ToOut liftMP_coin dflt X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
      rcases q with u | (pq | _)
      · change simulateQ (simPrimCoin (hybImpl (w := w) MP))
            ((OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inl u) :
                OracleComp (unifSpec + HybS0 w ℓ Pt) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut (hybLiftMP_coin w ℓ) dflt (mx v)) =
          simulateQ (simMPrimCoin ℓ Pt MP)
            ((OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) :
                OracleComp (unifSpec + MPrimGA ℓ Pt) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut liftMP_coin dflt (mx v))
        simp only [simulateQ_bind, simulateQ_spec_query]
        exact bind_congr ih
      · change simulateQ (simPrimCoin (hybImpl (w := w) MP))
            ((OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr (.inl ⟨pq⟩)) :
                OracleComp (unifSpec + HybS0 w ℓ Pt) ((MPrimGA ℓ Pt).Range pq)) >>=
              fun a => liftStage1ToOut (hybLiftMP_coin w ℓ) dflt (mx a)) =
          simulateQ (simMPrimCoin ℓ Pt MP)
            ((OracleSpec.query (spec := unifSpec + MPrimGA ℓ Pt) (.inr pq) :
                OracleComp (unifSpec + MPrimGA ℓ Pt) ((MPrimGA ℓ Pt).Range pq)) >>=
              fun a => liftStage1ToOut liftMP_coin dflt (mx a))
        simp only [simulateQ_bind, simulateQ_spec_query]
        rcases pq with pq₀ | spq <;> exact bind_congr ih
      · rfl

/-- Zero chain-summand (`.inr spq`) queries in `liftMPrimToHybS0`. -/
theorem liftMPrimToHybS0_zero_inr {w ℓ nAns : ℕ} {Pt : Type} [BitCodec Pt] {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns))) (liftMPrimToHybS0 w ℓ X))
      (fun q => q matches .inr (.inl (.inr _))) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [liftMPrimToHybS0]
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inl u) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (Fin (u + 1))) >>=
              fun v => liftMPrimToHybS0 w ℓ (mx v))) _ 0
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun v => by simpa using ih v⟩
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inr (.inl (.inl ⟨pq⟩))) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) ((MPrimGA ℓ Pt).Range pq)) >>=
              fun a => liftMPrimToHybS0 w ℓ (mx a))) _ 0
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc]
        exact (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun a => by simpa using ih a.1⟩
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inr (.inr sq)) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) ((SessGA ℓ).Range sq)) >>=
              fun a => liftMPrimToHybS0 w ℓ (mx a))) _ 0
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc]
        exact (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun a => by simpa using ih a.1⟩

/-- Zero chain-summand (`.inr spq`) queries in `liftStage1ToOut (hybLiftMP_adv ...)`. -/
theorem hybProl_zero_inr_adv {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) dflt X))
      (fun q => q matches .inr (.inl (.inr _))) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [liftStage1ToOut]
  | query_bind q mx ih =>
      rcases q with u | (pq | _)
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inl u) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) dflt (mx v))) _ 0
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun v => by simpa using ih v⟩
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩))) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) ((MPrimGA ℓ Pt).Range pq)) >>=
              fun a => liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) dflt (mx a))) _ 0
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc]
        exact (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun a => by simpa using ih a.1⟩
      · simp [liftStage1ToOut]

/-- Zero chain-summand (`.inr spq`) queries in `liftStage1ToOut (hybLiftMP_coin ...)`. -/
theorem hybProl_zero_inr_coin {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {α : Type} (dflt : α) (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (liftStage1ToOut (hybLiftMP_coin w ℓ) dflt X))
      (fun q => q matches .inr (.inr _)) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [liftStage1ToOut]
  | query_bind q mx ih =>
      rcases q with u | (pq | _)
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
            ((OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inl u) :
                OracleComp (unifSpec + HybS0 w ℓ Pt) (Fin (u + 1))) >>=
              fun v => liftStage1ToOut (hybLiftMP_coin w ℓ) dflt (mx v))) _ 0
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun v => by simpa using ih v⟩
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
            ((OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr (.inl ⟨pq⟩)) :
                OracleComp (unifSpec + HybS0 w ℓ Pt) ((MPrimGA ℓ Pt).Range pq)) >>=
              fun a => liftStage1ToOut (hybLiftMP_coin w ℓ) dflt (mx a))) _ 0
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc]
        exact (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun a => by simpa using ih a.1⟩
      · simp [liftStage1ToOut]

/-- Any halted `ramRunHaltsAt` execution makes at most `Q - c.queries` oracle queries under
`restrictAnsAt`. -/
theorem isQueryBoundP_restrictAnsAt_ramExec_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {p : RAMProgram r}
    (hNE : ShortAnsNonemptyAt spec ansB) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p T Q S ansB memOK post fuel c →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T c))
        (fun q => q.isRight = true) (Q - c.queries)
  | 0, _, hH => False.elim hH
  | fuel + 1, c, hH => by
      by_cases hT : c.time < T
      · rw [ramExec_step w p T c hT, simulateQ_bind]
        have hNF : RAMStep.fault ∉ supportAnsAt (spec := spec) ansB
            (ramStepWithin (spec := spec) w RAMMacros.none T p c) :=
          fun hf => hH.2.2.2.2.2 .fault hf
        rcases hp : p[c.pc]? with _ | instr
        · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp]; simp
        · cases instr with
          | rand dst src =>
              unfold ramStepWithin; rw [hp]; dsimp only
              split_ifs with hPre
              · simp only [ramInstrPreCost] at hPre
                unfold ramStep; rw [hp]
                simp only [bind_assoc, simulateQ_bind, simulateQ_query_hyb, restrictAnsAt]
                refine (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp), fun v => ?_⟩
                simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
                by_cases hFv : Fits w v.val
                · by_cases hT1 : c.time + 1 ≤ T
                  · simp only [hFv, hT1, ↓reduceIte, simulateQ_pure, pure_bind]
                    have hInS : RAMStep.next { c with pc := c.pc + 1, data := c.data.set dst v.val, time := c.time + 1 } ∈
                        supportAnsAt (spec := spec) ansB (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
                      dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                      simp only [ramInstrPreCost, hPre, ↓reduceIte, bind_assoc, simulateQ_bind,
                        simulateQ_query_hyb, restrictAnsAt, mem_support_bind_iff]
                      exact ⟨v, by simp, by simp [hFv, hT1]⟩
                    exact isQueryBoundP_restrictAnsAt_ramExec_of_halts hNE (hH.2.2.2.2.2 _ hInS)
                  · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                    simp only [ramInstrPreCost, hPre, ↓reduceIte, bind_assoc, simulateQ_bind,
                      simulateQ_query_hyb, restrictAnsAt, mem_support_bind_iff]
                    exact ⟨v, by simp, by simp [hFv, hT1]⟩
                · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                  simp only [ramInstrPreCost, hPre, ↓reduceIte, bind_assoc, simulateQ_bind,
                    simulateQ_query_hyb, restrictAnsAt, mem_support_bind_iff]
                  exact ⟨v, by simp, by simp [hFv]⟩
              · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp]; simp [hPre]
          | query ptr len outR outLen =>
              unfold ramStepWithin; rw [hp]; dsimp only
              split_ifs with hPre
              · simp only [ramInstrPreCost] at hPre
                unfold ramStep; rw [hp]; dsimp only
                split_ifs with hFit
                · rcases hDec : BitCodec.decode (α := spec.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rem⟩
                  · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                    simp [ramInstrPreCost, hPre, hFit, hDec]
                  · simp only [bind_assoc, simulateQ_bind, simulateQ_query_hyb, restrictAnsAt, bind_map_left]
                    have hStep : ∀ a : { a : spec.Range q // ShortAnsAt spec ansB q a },
                        let b := BitCodec.encode (⟨q, a.1⟩ : Σ q', spec.Range q')
                        let ws := packBits w b
                        let c' : RAMCfg r :=
                          { pc := c.pc + 1,
                            data := ⟨Function.update c.data.regs outLen b.length, writeWords c.data.mem (c.data.regs outR) ws⟩,
                            time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length,
                            queries := c.queries + 1,
                            touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                              Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                        Fits w b.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c'.time ≤ T ∧
                        ramRunHaltsAt spec w p T Q S ansB memOK post fuel c' := by
                      intro a
                      have hMemA : a ∈ support (query (spec := unifSpec + specAnsAt spec ansB) (.inr q) :
                          OracleComp (unifSpec + specAnsAt spec ansB) _) := by simp
                      dsimp only
                      by_cases h1 : Fits w (BitCodec.encode (⟨q, a.1⟩ : Σ q', spec.Range q')).length ∧
                          Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, a.1⟩ : Σ q', spec.Range q'))).length)
                      · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
                            (packBits w (BitCodec.encode (⟨q, a.1⟩ : Σ q', spec.Range q'))).length ≤ T
                        · refine ⟨h1.1, h1.2, h2, hH.2.2.2.2.2 (.next _) ?_⟩
                          dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                          simp only [ramInstrPreCost, hPre, ↓reduceIte, hFit, hDec, bind_assoc,
                            simulateQ_bind, simulateQ_query_hyb, restrictAnsAt, bind_map_left, mem_support_bind_iff]
                          exact ⟨a, hMemA, by simp [h1.1, h1.2, h2, Finset.union_assoc]⟩
                        · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                          simp only [ramInstrPreCost, hPre, ↓reduceIte, hFit, hDec, bind_assoc,
                            simulateQ_bind, simulateQ_query_hyb, restrictAnsAt, bind_map_left, mem_support_bind_iff]
                          exact ⟨a, hMemA, by simp [h1.1, h1.2, h2]⟩
                      · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                        simp only [ramInstrPreCost, hPre, ↓reduceIte, hFit, hDec, bind_assoc,
                          simulateQ_bind, simulateQ_query_hyb, restrictAnsAt, bind_map_left, mem_support_bind_iff]
                        exact ⟨a, hMemA, by simp [h1]⟩
                    have hPos : 0 < Q - c.queries := by
                      obtain ⟨a0, ha0⟩ := hNE q
                      have hH' := (hStep ⟨a0, ha0⟩).2.2.2
                      cases fuel with
                      | zero => exact False.elim hH'
                      | succ _ => have := hH'.2.1; dsimp at this; omega
                    refine (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inr hPos, fun a => ?_⟩
                    simp only [Sum.isRight_inr, ↓reduceIte]
                    obtain ⟨hF1, hF2, hT2, hHa⟩ := hStep a
                    simp only [hF1, hF2, and_self, hT2, ↓reduceIte, simulateQ_pure, pure_bind]
                    have hSub : Q - c.queries - 1 = Q - (c.queries + 1) := by omega
                    rw [hSub]
                    exact isQueryBoundP_restrictAnsAt_ramExec_of_halts hNE hHa
                · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                  simp [ramInstrPreCost, hPre, hFit]
              · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp]; simp [hPre]
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
              obtain ⟨st, hSt, hQEq, _⟩ := ramStepWithin_nonRandQuery_pure (spec := spec) hp (by simp) (by simp)
              rw [hSt, simulateQ_pure, pure_bind]
              cases st with
              | fault => exact False.elim (hNF (by dsimp [supportAnsAt]; rw [hSt]; simp))
              | halt out c' => simp
              | next c' =>
                  rw [← hQEq c' rfl]
                  exact isQueryBoundP_restrictAnsAt_ramExec_of_halts hNE
                    (hH.2.2.2.2.2 (.next c') (by dsimp [supportAnsAt]; rw [hSt]; simp))
      · rw [ramExec_ge_hyb w p T c (by omega)]; simp

theorem isQueryBoundP_restrictAnsAt_evalRAMPhase_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {p : RAMProgram r}
    {snap : RAMSnapshot r} {inp : List Bool}
    (hNE : ShortAnsNonemptyAt spec ansB)
    (hHalts : RAMPhaseHaltsStepAt spec w p T Q S ansB memOK post snap inp) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := spec) ansB) (evalRAMPhase (spec := spec) w RAMMacros.none p T snap inp))
      (fun q => q.isRight = true) Q := by
  obtain ⟨c₀, hLoad, hRH⟩ := hHalts
  have hQ0 : c₀.queries = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  unfold evalRAMPhase
  rw [ramRunPhase_eq_ramExec, hLoad, simulateQ_bind]
  have hB := isQueryBoundP_restrictAnsAt_ramExec_of_halts hNE hRH
  rw [hQ0, Nat.sub_zero] at hB
  exact (Nat.add_zero Q) ▸ isQueryBoundP_bind_of_mem_support_hyb (q₂ := 0) hB
    (fun res _ => by cases res <;> (simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _))

/-- Bounds total Stage-1 + Stage-2 prefix queries (`isPrefQ`) under `restrictAnsAt` by
`c_exec + q_sm` (independent of `c_pref`!), so the `+9` prefix-unwrap guard cost is paid strictly
out of `20 * c_exec` (`T_ki - T_base`) + `9 * q_sm` (`sessGuardTimeSlack`). -/
private theorem hybProl_prefixQueries_le_core {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : HybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) = Subtype.val <$> HE.simMPrim pq)
    (isPrefQ : spec_out.Domain → Bool)
    (hPrefStep : ∀ {β : Type} (pq : (MPrimGA ℓ Pt).Domain)
        (K : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) (m : ℕ),
      0 < m →
      (∀ a, IsQueryBoundP (K a) (fun q => liftPred isPrefQ q = true) (m - 1)) →
      IsQueryBoundP (HE.simMPrim pq >>= K) (fun q => liftPred isPrefQ q = true) m)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (hSessNE : ShortAnsNonemptyAt (SessGA ℓ) (fun _ => nAns))
    (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A)
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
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
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
      (RAMSnapshot.empty r_A) [])
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hZeroSm : IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
      (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0)
    {γ : Type}
    (runChain : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ →
      OracleComp (unifSpec + spec_out) γ)
    (hChainPref : ∀ o q_sub,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (stage2Comp p₂ o ()))
        (fun q => q matches .inr (.inl _)) q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (runChain o))
        (fun q => liftPred isPrefQ q = true) q_sub) :
    let toCtx := hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) ctx₀
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (liftStage1ToOut liftMP (ctx₀, none)
          (toCtx <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
            (RAMSnapshot.empty r_A) []) >>= runChain))
      (fun q => liftPred isPrefQ q = true) (c_exec + q_sm) := by
  intro toCtx
  let ansMPS := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hNEMPS : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS :=
    shortAnsNonemptyAt_sum (fun pq => let ⟨⟨a, ha⟩⟩ := hMpNE pq; ⟨a, ha⟩) hSessNE
  rw [simulateQ_bind,
    restrictAnsAt_liftStage1ToOut_hyb (nAns := nAns) HE liftMP hLiftRes ([], RAMSnapshot.empty r_A)
      (ctx₀, none) toCtx _ hZeroSm,
    bind_assoc]
  simp only [pure_bind]
  obtain ⟨c_A₀, hLoad₀, hHT₀⟩ := hHalts₁
  have hC₀ := hCanon₁ c_A₀ hLoad₀
  have hQ0 : c_A₀.queries = 0 := by
    unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hPhaseEq : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
        (RAMSnapshot.empty r_A) []) =
    (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
      (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_A₀) >>= fun res =>
        match res with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r_A)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad₀, simulateQ_bind]
    refine bind_congr fun res => ?_; cases res <;> simp
  rw [hPhaseEq,
    hybLiftStage1AnsComp_bind_of_noInr (nAns := nAns) HE (none : Option (List Bool × RAMCfg r_A))
      ([], RAMSnapshot.empty r_A) _ _ (zeroSmExec_stage1_hyb p₁ T_exec c_A₀ 0 hHT₀ hC₀),
    bind_assoc]
  suffices hLoop : ∀ (fuel : ℕ) (c : RAMCfg r_A) (wAcc : ℕ),
      ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS
        (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
        (fun out snap₁ t₁ q₁ w₁ =>
          (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
          ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
            RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂ ansMPS snap₁ [] ∧
            RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp ansMPS
              (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
              (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
              snap₁ [] ∧
            RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
              (fun rawLen bs =>
                match bs with
                | false :: _ => True
                | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
              p₂ T₂ ansMPS snap₁ [])
        fuel wAcc c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (fun _ bs => bs.head? = some false)
        p₁ T_exec ansMPS fuel c →
      IsQueryBoundP
        (hybLiftStage1AnsComp (nAns := nAns) HE (none : Option (List Bool × RAMCfg r_A))
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
            (ramExec (spec := MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c)) >>= fun res =>
          hybLiftStage1AnsComp (nAns := nAns) HE ([], RAMSnapshot.empty r_A)
            (match res with | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩) | none => pure ([], RAMSnapshot.empty r_A)) >>=
          fun p => simulateQ (restrictAnsAt (spec := spec_out) ansOut) (runChain (toCtx p)))
        (fun q => liftPred isPrefQ q = true) ((c_exec - c.queries) + q_sm) by
    simpa [hQ0] using hLoop T_exec c_A₀ 0 hHT₀ hC₀
  intro fuel
  induction fuel with
  | zero => intro _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c wAcc hHT hC
      by_cases hT : c.time < T_exec
      · rw [ramExec_step w p₁ T_exec c hT, simulateQ_bind]
        have hNF : RAMStep.fault ∉ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
            (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c) :=
          fun hf => hHT.2.2.2.2.2 .fault hf
        rcases hp : p₁[c.pc]? with _ | instr
        · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp]; simp
        · cases instr with
          | rand dst src =>
              unfold ramStepWithin; rw [hp]; dsimp only
              split_ifs with hPre
              · simp only [ramInstrPreCost] at hPre
                unfold ramStep; rw [hp]
                simp only [bind_assoc, simulateQ_bind, simulateQ_query_hyb, restrictAnsAt]
                rw [hybLiftStage1AnsComp_query_inl, bind_assoc]
                refine (isQueryBoundP_qbind_hyb _ _ _ _).2 ⟨Or.inl (by simp [liftPred]), fun v => ?_⟩
                dsimp only [liftPred]; simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hFv : Fits w v.val
                · by_cases hT1 : c.time + 1 ≤ T_exec
                  · simp only [hFv, hT1, ↓reduceIte, simulateQ_pure, pure_bind]
                    have hInS : RAMStep.next { c with pc := c.pc + 1, data := c.data.set dst v.val, time := c.time + 1 } ∈
                        supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
                          (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c) := by
                      dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                      simp only [ramInstrPreCost, hPre, ↓reduceIte, bind_assoc, simulateQ_bind,
                        simulateQ_query_hyb, restrictAnsAt, mem_support_bind_iff]
                      exact ⟨v, by simp, by simp [hFv, hT1]⟩
                    have hHT' := hHT.2.2.2.2.2 _ hInS; simp only [hp] at hHT'
                    exact ih _ wAcc hHT' (hC.2 _ hInS)
                  · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                    simp only [ramInstrPreCost, hPre, ↓reduceIte, bind_assoc, simulateQ_bind,
                      simulateQ_query_hyb, restrictAnsAt, mem_support_bind_iff]
                    exact ⟨v, by simp, by simp [hFv, hT1]⟩
                · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                  simp only [ramInstrPreCost, hPre, ↓reduceIte, bind_assoc, simulateQ_bind,
                    simulateQ_query_hyb, restrictAnsAt, mem_support_bind_iff]
                  exact ⟨v, by simp, by simp [hFv]⟩
              · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp]; simp [hPre]
          | query ptr len outR outLen =>
              unfold ramStepWithin; rw [hp]; dsimp only
              split_ifs with hPre
              · simp only [ramInstrPreCost] at hPre
                unfold ramStep; rw [hp]; dsimp only
                split_ifs with hFit
                · rcases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q_sum, rem⟩
                  · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                    simp [ramInstrPreCost, hPre, hFit, hDec]
                  · rcases q_sum with pq | sq
                    · simp only [bind_assoc, simulateQ_bind, simulateQ_query_hyb, restrictAnsAt, bind_map_left]
                      rw [hybLiftStage1AnsComp_query_inr_inl, bind_assoc]
                      have hStep : ∀ a : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
                          let b := BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')
                          let ws := packBits w b
                          let c' : RAMCfg r_A :=
                            { pc := c.pc + 1,
                              data := ⟨Function.update c.data.regs outLen b.length, writeWords c.data.mem (c.data.regs outR) ws⟩,
                              time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length,
                              queries := c.queries + 1,
                              touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                                Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                          Fits w b.length ∧ Fits w (c.data.regs outR + ws.length) ∧ c'.time ≤ T_exec ∧
                          (∃ wAcc', ramRunHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp ansMPS
                            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
                            (fun out snap₁ t₁ q₁ w₁ =>
                              (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
                              ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
                                RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ W₂ ansMPS snap₁ [] ∧
                                RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (q_sm + c₂) Sp ansMPS
                                  (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
                                  (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
                                  snap₁ [] ∧
                                RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
                                  (fun rawLen bs =>
                                    match bs with
                                    | false :: _ => True
                                    | _ => rawLen ≤ n_sess + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
                                  p₂ T₂ ansMPS snap₁ [])
                            fuel wAcc' c') ∧
                          ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w (fun _ bs => bs.head? = some false) p₁ T_exec ansMPS fuel c' := by
                        intro a
                        let aS : { a' : (MPrimGA ℓ Pt + SessGA ℓ).Range (.inl pq) //
                            ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS (.inl pq) a' } :=
                          ⟨a.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns) pq a.1).2 a.2⟩
                        have hMemA : aS ∈ support (query
                            (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS) (.inr (.inl pq)) :
                            OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansMPS) _) := by simp
                        dsimp only
                        by_cases h1 : Fits w (BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')).length ∧
                            Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length)
                        · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
                              (packBits w (BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length ≤ T_exec
                          · let cNext : RAMCfg r_A :=
                              { pc := c.pc + 1,
                                data := ⟨Function.update c.data.regs outLen (BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')).length,
                                  writeWords c.data.mem (c.data.regs outR) (packBits w (BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')))⟩,
                                time := c.time + 1 + wordsFor w (c.data.regs len) + (packBits w (BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length,
                                queries := c.queries + 1,
                                touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                                  Finset.Ico (c.data.regs outR) (c.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length) }
                            have hInS : RAMStep.next cNext ∈
                                supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
                                  (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c) := by
                              dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                              simp only [ramInstrPreCost, hPre, ↓reduceIte, hFit, hDec, bind_assoc,
                                simulateQ_bind, simulateQ_query_hyb, restrictAnsAt, bind_map_left, mem_support_bind_iff]
                              exact ⟨aS, hMemA, by simp [aS, cNext, h1.1, h1.2, h2, Finset.union_assoc]⟩
                            have hHT' := hHT.2.2.2.2.2 (.next cNext) hInS; simp only [hp] at hHT'
                            refine ⟨h1.1, h1.2, h2, ?_, hC.2 (.next cNext) hInS⟩
                            by_cases hHd : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false
                            · simp only [hHd, ↓reduceIte] at hHT'; exact ⟨_, hHT'⟩
                            · simp only [hHd, ↓reduceIte] at hHT'; exact ⟨_, hHT'⟩
                          · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                            simp only [ramInstrPreCost, hPre, ↓reduceIte, hFit, hDec, bind_assoc,
                              simulateQ_bind, simulateQ_query_hyb, restrictAnsAt, bind_map_left, mem_support_bind_iff]
                            exact ⟨aS, hMemA, by simp [aS, h1.1, h1.2, h2]⟩
                        · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                          simp only [ramInstrPreCost, hPre, ↓reduceIte, hFit, hDec, bind_assoc,
                            simulateQ_bind, simulateQ_query_hyb, restrictAnsAt, bind_map_left, mem_support_bind_iff]
                          exact ⟨aS, hMemA, by simp [aS, h1]⟩
                      have hQLt : c.queries + 1 ≤ c_exec := by
                        obtain ⟨a0⟩ := hMpNE pq
                        obtain ⟨_, _, _, ⟨_, hH0⟩, _⟩ := hStep a0
                        cases fuel with | zero => exact False.elim hH0 | succ _ => have := hH0.2.1; dsimp at this; omega
                      refine hPrefStep pq _ ((c_exec - c.queries) + q_sm) (by omega) fun a => ?_
                      obtain ⟨hF1, hF2, hT2, ⟨wAcc', hHa⟩, hCa⟩ := hStep a
                      simp only [hF1, hF2, and_self, hT2, ↓reduceIte, simulateQ_pure, pure_bind]
                      rw [show (c_exec - c.queries) + q_sm - 1 = (c_exec - (c.queries + 1)) + q_sm by omega]
                      exact ih _ wAcc' hHa hCa
                    · exfalso
                      obtain ⟨_, hBsTrue, _⟩ := tail_of_decode_inr_hyb hDec
                      have hHd := hC.1; simp only [hp] at hHd
                      have hEqFalse := hHd (by omega)
                      rw [hBsTrue] at hEqFalse; simp at hEqFalse
                · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp]
                  simp [ramInstrPreCost, hPre, hFit]
              · exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp]; simp [hPre]
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
              obtain ⟨st, hSt, hQEq, hHQEq⟩ := ramStepWithin_nonRandQuery_pure (spec := MPrimGA ℓ Pt + SessGA ℓ) hp (by simp) (by simp)
              rw [hSt, simulateQ_pure, pure_bind]
              cases st with
              | fault => exact False.elim (hNF (by dsimp [supportAnsAt]; rw [hSt]; simp))
              | next c' =>
                  have hInS : RAMStep.next c' ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
                      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c) := by
                    dsimp [supportAnsAt]; rw [hSt]; simp
                  have hHT' := hHT.2.2.2.2.2 (.next c') hInS
                  dsimp only [ramRunHaltsTimedWords] at hHT'
                  rw [hp] at hHT'
                  rw [← hQEq c' rfl]
                  dsimp only at hHT'
                  exact ih c' wAcc hHT' (hC.2 _ hInS)
              | halt outBits c' =>
                  simp only [simulateQ_pure, hybLiftStage1AnsComp_pure, pure_bind]
                  have hInS : RAMStep.halt outBits c' ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
                      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c) := by
                    dsimp [supportAnsAt]; rw [hSt]; simp
                  obtain ⟨_, _, _, _, _, T₂, c₂, W₂, hT₂, hq₂, _, _, hHalts₂, _⟩ := hHT.2.2.2.2.2 (.halt outBits c') hInS
                  have hQEq' : c'.queries = c.queries := hHQEq outBits c' rfl
                  have hP2QB : IsQueryBoundP
                      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                        (stage2Comp p₂ (toCtx (outBits, ⟨c'.data, c'.touched⟩)) ()))
                      (fun q => q matches .inr (.inl _)) (q_sm + c₂) := by
                    dsimp only [toCtx, hybToStage1Ctx]
                    by_cases hR : Stage2Ready (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ ⟨c'.data, c'.touched⟩
                    · rw [liftStage1Pair_of_ready hR]; dsimp only [stage2Comp]
                      rw [simulateQ_bind, simulateQ_map,
                        evalRAMPhase_restrictAnsAt_eq_of_halts_le hHalts₂ (by omega)]
                      have hB2 := isQueryBoundP_restrictAnsAt_evalRAMPhase_of_halts hNEMPS hHalts₂
                      have hB2' : IsQueryBoundP
                          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ ⟨c'.data, c'.touched⟩ []))
                          (fun q => q matches .inr (.inl _)) (q_sm + c₂) :=
                        isQueryBoundP_mono_pred hB2 (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl
                      have hMap : IsQueryBoundP
                          (Prod.fst <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS)
                            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ ⟨c'.data, c'.touched⟩ []))
                          (fun q => q matches .inr (.inl _)) (q_sm + c₂) :=
                        (Computational.Proofs.WordRAM.Link.BankedChainLinkers.isQueryBoundP_map_iff _ _ _ _).2 hB2'
                      exact (Nat.add_zero (q_sm + c₂)) ▸ isQueryBoundP_bind_of_mem_support_hyb (q₂ := 0) hMap
                        (fun _ _ => by simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _)
                    · rw [liftStage1Pair_of_not_ready hR]; simp [stage2Comp]
                  exact isQueryBoundP_mono_nat
                    (hChainPref (toCtx (outBits, ⟨c'.data, c'.touched⟩)) (q_sm + c₂) hP2QB)
                    (by omega)
      · exfalso
        have hNF : RAMStep.fault ∉ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansMPS
            (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_exec p₁ c) :=
          fun hf => hHT.2.2.2.2.2 .fault hf
        apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
        rcases hp : p₁[c.pc]? with _ | instr
        · simp
        · have hPreGe1 : 1 ≤ ramInstrPreCost w RAMMacros.none instr c.data.regs := by
            cases instr <;> simp [ramInstrPreCost, RAMMacros.none]
          have hNotLe : ¬ (c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T_exec) := by omega
          simp [hNotLe]

theorem hybProl_prefixQueries_le_adv {Pt : Type} [BitCodec Pt]
    {w ℓ : ℕ} {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (hSessNE : ShortAnsNonemptyAt (SessGA ℓ) (fun _ => nAns))
    (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A)
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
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
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
      (RAMSnapshot.empty r_A) [])
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hZeroSm : IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
      (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0)
    {γ : Type}
    (runChain : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ →
      OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) γ)
    (hChainPref : ∀ o q_sub,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (stage2Comp p₂ o ()))
        (fun q => q matches .inr (.inl _)) q_sub →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (runChain o))
        (fun q => liftPred (fun d : (HybS0 w ℓ Pt + W_leaf).Domain => match d with | .inl (.inl _) => true | _ => false) q = true)
        q_sub) :
    let toCtx := hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) ctx₀
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) (ctx₀, none)
          (toCtx <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
            (RAMSnapshot.empty r_A) []) >>= runChain))
      (fun q => liftPred (fun d : (HybS0 w ℓ Pt + W_leaf).Domain => match d with | .inl (.inl _) => true | _ => false) q = true)
      (c_exec + q_sm) :=
  hybProl_prefixQueries_le_core (hybMPrimEnv_adv w ℓ W_leaf bChal) (hybLiftMP_adv w ℓ W_leaf)
    (fun pq =>
      (simulateQ_spec_query
        (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (.inr (.inl (.inl ⟨pq⟩)))).trans
      (by
        simp only [hybMPrimEnv_adv, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply]
        rfl))
    (fun d : (HybS0 w ℓ Pt + W_leaf).Domain => match d with | .inl (.inl _) => true | _ => false)
    (fun pq K m hm hK => by
      dsimp only [hybMPrimEnv_adv]
      rw [bind_assoc]
      exact (isQueryBoundP_qbind_hyb _ _ _ _).2
        ⟨Or.inr hm, fun ans => by dsimp only [liftPred]; simp only [↓reduceIte, pure_bind]; exact hK _⟩)
    hMpNE hSessNE ctx₀ p₁ p₂ hHalts₁ hCanon₁ hZeroSm runChain hChainPref

theorem hybProl_prefixQueries_le_coin {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    (hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    {r_A T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
    (hSessNE : ShortAnsNonemptyAt (SessGA ℓ) (fun _ => nAns))
    (ctx₀ : PrefixCtx) (p₁ p₂ : RAMProgram r_A)
    (hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out snap₁ t₁ q₁ w₁ =>
        (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
        ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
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
            p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
      (RAMSnapshot.empty r_A) [])
    (hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun _ bs => bs.head? = some false) p₁ T_exec
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) [])
    (hZeroSm : IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
      (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0)
    {γ : Type}
    (runCoin : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂ →
      OracleComp (unifSpec + HybS0 w ℓ Pt) γ)
    (hChainPref : ∀ o q_sub,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))) (stage2Comp p₂ o ()))
        (fun q => q matches .inr (.inl _)) q_sub →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (runCoin o))
        (fun q => liftPred (fun d : (HybS0 w ℓ Pt).Domain => match d with | .inl _ => true | _ => false) q = true)
        q_sub) :
    let toCtx := hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
      (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂) ctx₀
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (liftStage1ToOut (hybLiftMP_coin w ℓ) (ctx₀, none)
          (toCtx <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
            (RAMSnapshot.empty r_A) []) >>= runCoin))
      (fun q => liftPred (fun d : (HybS0 w ℓ Pt).Domain => match d with | .inl _ => true | _ => false) q = true)
      (c_exec + q_sm) :=
  hybProl_prefixQueries_le_core (hybMPrimEnv_coin w ℓ) (hybLiftMP_coin w ℓ)
    (fun pq =>
      (simulateQ_spec_query
        (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (.inr (.inl ⟨pq⟩))).trans
      (by
        simp only [hybMPrimEnv_coin, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply]
        rfl))
    (fun d : (HybS0 w ℓ Pt).Domain => match d with | .inl _ => true | _ => false)
    (fun pq K m hm hK => by
      dsimp only [hybMPrimEnv_coin]
      rw [bind_assoc]
      exact (isQueryBoundP_qbind_hyb _ _ _ _).2
        ⟨Or.inr hm, fun ans => by dsimp only [liftPred]; simp only [↓reduceIte, pure_bind]; exact hK _⟩)
    hMpNE hSessNE ctx₀ p₁ p₂ hHalts₁ hCanon₁ hZeroSm runCoin hChainPref

/-! ### Public Projection & Code-Length Accessor Lemmas for Module Clients (`PrefixChainEnvGuard`) -/

private theorem hyb_compileAdvUnit_len_le_two_bits {r_A : ℕ}
    (basePC qB hD flt : ℕ) (p_A : RAMProgram r_A) :
    (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB basePC qB hD flt p_A).length ≤
      2 * (p_A.map ramInstrBits).sum + 2 := by
  have hLen := Computational.Proofs.WordRAM.Link.TransducerLink2.compileAdvUnit_length_le
    (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    basePC qB hD flt p_A
  have hSites : ∀ k (p : RAMProgram r_A),
      p.length + 11 * (advQuerySitesAux k p).length + 3 * (advHaltSitesAux k p).length ≤
        2 * (p.map ramInstrBits).sum := by
    intro k p
    induction p generalizing k with
    | nil => simp [advQuerySitesAux, advHaltSitesAux]
    | cons ins rest ih =>
        have h6 := Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramInstrBits_ge_six ins
        have hrec := ih (k + 1)
        cases ins <;>
          simp only [List.length_cons, List.map_cons, List.sum_cons, advQuerySitesAux,
            advHaltSitesAux] <;> omega
  have hS := hSites 0 p_A
  omega

theorem hybSkelOfStage2_numCallers {r_A w slotWords : ℕ} {G_geom : BankGeom w slotWords}
    {isCoin : Bool} {midMinus : ℕ} {hMidMinus : 45 ≤ midMinus} {p₂ : RAMProgram r_A} :
    (hybSkelOfStage2 G_geom isCoin midMinus hMidMinus p₂).numCallers = 1 := by rfl

theorem hybSkelOfStage2_codeLen_le {r_A w slotWords : ℕ} {G_geom : BankGeom w slotWords}
    {isCoin : Bool} {midMinus : ℕ} {hMidMinus : 45 ≤ midMinus} {p₂ : RAMProgram r_A} :
    (hybSkelOfStage2 G_geom isCoin midMinus hMidMinus p₂).codeLen ≤
      2 * (p₂.map ramInstrBits).sum + 188 := by
  have hC := hyb_compileAdvUnit_len_le_two_bits (r_A := r_A) 0 0 0 0 p₂
  dsimp only [hybSkelOfStage2]; omega

theorem hybSkelOfStage2_instrBitsBound {r_A w slotWords : ℕ} {G_geom : BankGeom w slotWords}
    {isCoin : Bool} {midMinus : ℕ} {hMidMinus : 45 ≤ midMinus} {p₂ : RAMProgram r_A} :
    (hybSkelOfStage2 G_geom isCoin midMinus hMidMinus p₂).instrBitsBound =
      512 * (p₂.map ramInstrBits).sum + 96000 := by rfl

section HybStage2SubAccessors

variable {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
  {ιW : Type} {W_leaf : OracleSpec ιW}
  [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
  {bChal : W_leaf.Domain → ℕ}
  {hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
    Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }}
  {r_A slotWords T_exec c_exec W_mp q_sm Sp n_sess nAns : ℕ}
  {G_geom : BankGeom w slotWords} {p₂ : RAMProgram r_A}
  {hTExecLtBank : T_exec + 1 ≤ bankSz w} {hTExecMulW : T_exec * (w + 1) + w < 2 ^ w}
  {hSlotG : wordsFor w (n_sess + nAns + 2) ≤ slotWords} {hFitTot : Fits w (n_sess + nAns + 2)}
  {hSitesLt : (advQuerySitesAux 0 p₂).length < 2 ^ w}
  {o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂}

theorem hybAdvSubOfStage2_adv_aInLen :
    (hybAdvSubOfStage2_adv w ℓ W_leaf bChal hMpNE G_geom p₂
      hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o).aInLen = 0 := by rfl

theorem hybAdvSubOfStage2_adv_instrBitsBound :
    (hybAdvSubOfStage2_adv w ℓ W_leaf bChal hMpNE G_geom p₂
      hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o).instrBitsBound =
      512 * (p₂.map ramInstrBits).sum + 96000 := by rfl

theorem hybAdvSubOfStage2_adv_timeBudget :
    (hybAdvSubOfStage2_adv w ℓ W_leaf bChal hMpNE G_geom p₂
      hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o).timeBudget =
      hybStage2SubTimeBudget n_sess nAns o := by rfl

theorem hybAdvSubOfStage2_adv_comp :
    (hybAdvSubOfStage2_adv w ℓ W_leaf bChal hMpNE G_geom p₂
      hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o).comp () =
      liftMPrimToHybS0 w ℓ (stage2Comp p₂ o ()) := by rfl

theorem hybAdvSubOfStage2_coin_aInLen :
    (hybAdvSubOfStage2_coin w ℓ hMpNE G_geom p₂
      hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o).aInLen = 0 := by rfl

theorem hybAdvSubOfStage2_coin_instrBitsBound :
    (hybAdvSubOfStage2_coin w ℓ hMpNE G_geom p₂
      hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o).instrBitsBound =
      512 * (p₂.map ramInstrBits).sum + 96000 := by rfl

theorem hybAdvSubOfStage2_coin_timeBudget :
    (hybAdvSubOfStage2_coin w ℓ hMpNE G_geom p₂
      hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o).timeBudget =
      hybStage2SubTimeBudget n_sess nAns o := by rfl

theorem hybAdvSubOfStage2_coin_comp :
    (hybAdvSubOfStage2_coin w ℓ hMpNE G_geom p₂
      hTExecLtBank hTExecMulW hSlotG hFitTot hSitesLt o).comp () =
      liftMPrimToHybS0 w ℓ (stage2Comp p₂ o ()) := by rfl

end HybStage2SubAccessors

section HybPrologueAccessors

variable {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
  {ιW : Type} {W_leaf : OracleSpec ιW}
  [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
  {bChal : W_leaf.Domain → ℕ}
  {hMpNE : ∀ pq : (MPrimGA ℓ Pt).Domain,
    Nonempty { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a }}
  {r_A slotWords depth callerBase T_exec c_exec W_mp q_sm c_pref Sp n_sess nAns : ℕ}
  {G_geom : BankGeom w slotWords} {hd : depth ≤ 8}
  {hSlot512 : wordsFor w 512 ≤ 2 * slotWords} {hBank512 : 1 + wordsFor w 512 ≤ 4 * bankSz w}
  {hCallerSmall : callerBase ≤ 58} {ctx₀ : PrefixCtx} {p₁ p₂ : RAMProgram r_A} {chainExtraTime : ℕ}
  {hTExecLtBank : T_exec + 1 ≤ bankSz w} {hTExecMulW : T_exec * (w + 1) + w < 2 ^ w}
  {hSitesLt₁ : (advQuerySitesAux 0 p₁).length < 2 ^ w}
  {hWords₁ : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec W_mp
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) []}
  {hHalts₁ : RAMPhaseHaltsTimedWords (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_exec c_exec Sp
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
    (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
    (fun out snap₁ t₁ q₁ w₁ =>
      (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
      ∃ T₂ c₂ W₂ : ℕ, t₁ + T₂ ≤ T_exec ∧ q₁ + c₂ ≤ c_exec ∧ w₁ + W₂ ≤ W_mp ∧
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
          p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap₁ [])
    (RAMSnapshot.empty r_A) []}
  {hCanon₁ : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
    (fun _ bs => bs.head? = some false) p₁ T_exec
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) (RAMSnapshot.empty r_A) []}
  {hQBs : ∀ maxTime₁ maxTime₂ : ℕ,
    IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
      (RAMSnapshot.empty r_A) []) (fun q => q matches .inr (.inr _)) 0 ∧
    IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
      (RAMSnapshot.empty r_A) [] >>= fun res =>
        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
      (fun q => q matches .inr (.inr _)) q_sm ∧
    IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
      (RAMSnapshot.empty r_A) [] >>= fun res =>
        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
      (fun q => q matches .inr (.inl _)) c_pref}

theorem hybAdvPrologue_numCallers :
    (hybAdvPrologue w ℓ W_leaf bChal hMpNE G_geom hd hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).numCallers = 1 := by rfl

theorem hybAdvPrologue_codeLen_le :
    (hybAdvPrologue w ℓ W_leaf bChal hMpNE G_geom hd hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).codeLen ≤
      2 * (p₁.map ramInstrBits).sum + 99 := by
  have hC := hyb_compileAdvUnit_len_le_two_bits (r_A := r_A) 0 0 0 0 p₁
  dsimp only [hybAdvPrologue, hybPrologue]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem hybAdvPrologue_instrBitsBound :
    (hybAdvPrologue w ℓ W_leaf bChal hMpNE G_geom hd hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).instrBitsBound =
      512 * (p₁.map ramInstrBits).sum + 60000 := by rfl

theorem hybAdvPrologue_subTime
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :
    (hybAdvPrologue w ℓ W_leaf bChal hMpNE G_geom hd hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).subTime o =
      hybStage2SubTimeBudget n_sess nAns o + chainExtraTime := by rfl

theorem hybAdvPrologue_totalBudget :
    (hybAdvPrologue w ℓ W_leaf bChal hMpNE G_geom hd hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).totalBudget =
      (T_exec + c_exec * hybPrimQueryGlue + 12 * W_mp + 16200) +
        (q_sm * (hybPrimQueryGlue + stage2SessExtraGlue n_sess nAns) + 11 + chainExtraTime) := by
  dsimp only [hybAdvPrologue, hybPrologue]; simp

theorem hybAdvPrologue_comp :
    (hybAdvPrologue w ℓ W_leaf bChal hMpNE G_geom hd hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).comp () =
      liftStage1ToOut (hybLiftMP_adv w ℓ W_leaf) (ctx₀, none)
        (hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
          (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂)
          ctx₀ <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
            (RAMSnapshot.empty r_A) []) := by rfl

theorem hybCoinPrologue_numCallers :
    (hybCoinPrologue w ℓ hMpNE G_geom hd hSlot512 hBank512 hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).numCallers = 1 := by rfl

theorem hybCoinPrologue_codeLen_le :
    (hybCoinPrologue w ℓ hMpNE G_geom hd hSlot512 hBank512 hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).codeLen ≤
      2 * (p₁.map ramInstrBits).sum + 116 := by
  have hC := hyb_compileAdvUnit_len_le_two_bits (r_A := r_A) 0 0 0 0 p₁
  dsimp only [hybCoinPrologue, hybPrologue]; simp only [↓reduceIte]; omega

theorem hybCoinPrologue_instrBitsBound :
    (hybCoinPrologue w ℓ hMpNE G_geom hd hSlot512 hBank512 hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).instrBitsBound =
      512 * (p₁.map ramInstrBits).sum + 60000 := by rfl

theorem hybCoinPrologue_subTime
    (o : Stage1Ctx (Pt := Pt) ℓ r_A w T_exec c_exec W_mp q_sm Sp n_sess nAns p₂) :
    (hybCoinPrologue w ℓ hMpNE G_geom hd hSlot512 hBank512 hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).subTime o =
      hybStage2SubTimeBudget n_sess nAns o + chainExtraTime := by rfl

theorem hybCoinPrologue_totalBudget :
    (hybCoinPrologue w ℓ hMpNE G_geom hd hSlot512 hBank512 hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).totalBudget =
      (11 * wordsFor w 512 + 20) +
        (T_exec + c_exec * hybPrimQueryGlue + 12 * W_mp + 16200) +
        (q_sm * (hybPrimQueryGlue + stage2SessExtraGlue n_sess nAns) + 11 + chainExtraTime) := by
  dsimp only [hybCoinPrologue, hybPrologue]; simp

theorem hybCoinPrologue_comp (rc : BitVec 256 × BitVec 256) :
    (hybCoinPrologue w ℓ hMpNE G_geom hd hSlot512 hBank512 hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).comp rc =
      liftStage1ToOut (hybLiftMP_coin w ℓ) (ctx₀, none)
        (hybToStage1Ctx (Pt := Pt) (ℓ := ℓ) (w := w) (T_exec := T_exec) (c_exec := c_exec)
          (W_mp := W_mp) (q_sm := q_sm) (Sp := Sp) (n_sess := n_sess) (nAns := nAns) (p₂ := p₂)
          ctx₀ <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_exec
            (RAMSnapshot.empty r_A) []) := by rfl

theorem hybAdvPrologue_callerBase :
    (hybAdvPrologue w ℓ W_leaf bChal hMpNE G_geom hd hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).callerBase =
      callerBase := by rfl

theorem hybCoinPrologue_callerBase :
    (hybCoinPrologue w ℓ hMpNE G_geom hd hSlot512 hBank512 hCallerSmall ctx₀ p₁ p₂ chainExtraTime
      hTExecLtBank hTExecMulW hSitesLt₁ hWords₁ hHalts₁ hCanon₁ hQBs).callerBase =
      callerBase := by rfl

end HybPrologueAccessors

end HybStage2AndPrologue

end Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore
