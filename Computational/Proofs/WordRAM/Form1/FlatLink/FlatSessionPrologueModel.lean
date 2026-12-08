/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import FlatHybMPrimEnv, flatRShift, flatCtrl, flatSlot, fc*, embFlatR2, fAAdv, ramRunHaltsFlat, RAMPhaseHaltsFlat, relocCallUnit2ALen, relocPhaseBitsTight, relocTransducer2BitsTight appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets -- proof-setup: allow-public-import flatAdvQBridgeCode, flatAdvQRetCode, flatAdvHaltCode, flatPreExitCode, flatR2SessBridgeCode, flatR2SessRetCode appear in public code definitions
public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop -- proof-setup: allow-public-import RAMKindBudgetAt re-exported as abbrev
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import TopPrologue, SubSkel, SubMatchesSkel, ctxExtendedInitP0 appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, AllGameQueriesShortWhere appear in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat

/-!
# Flat Bank-`0..3` Model → Session Prologue & Stage-2 Coroutine (`FlatSessionPrologueModel`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Implements the flat Bank-`0..3` `TopPrologue` (Stage 1) and `AdvSubWhere ... 0` / `SubSkel`
(Stage 2) for **Model composition → Session (`A → R_pref → Session`)**:

* Adversary `p_A : RAMProgram r_A` lives in Bank `0` (`[0, B)`) and shifted registers
  `fAAdv k := fAShift (shift := 544) k`.
* 2-stage prefix transducer `R_pref : TwoStageRAMTransducer` (`R_pref.r ≤ 256`) lives in Bank `2`
  (`[2 * B, 3 * B)`) and low registers `embFlatR2 i := fA (256 + i)`.
* Bank-`0..3` control registers (`fc*`) sit in `fA 512..543`; Bank-`3` scratch slots `0..3` sit in
  `[3 * B, 4 * B)`. Banks `4..11` remain untouched and zeroed for the existing 8-stage `Fin 8`
  Session chain!
* **Tight description bound (exponent `1` on `ramLinkFactor = 2 ^ 10`):**
  `natFieldBits (flatRShift + r_A) + prol.instrBitsBound + skel.instrBitsBound`
  `≤ ramLinkFactor * D_A + relocTransducer2BitsTight R_pref + 325026`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel

open OracleComp OracleSpec
open _root_.CryptoGames.LibsignalSession (IdentityKey PublicKey)
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  RAMTransducerMid ShortAnsAt TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum bitsToNat
  decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase instBitCodecBitVec instBitCodecIdentityKey
  instBitCodecProd instBitCodecPublicKey instBitCodecVector natFieldBits packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLinkFactor ramLoad ramProgramBits
  ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel supportAnsAt unpackWords wordsFor
  writeWords)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (encode_prefixCtx_eq_take_768)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec
  binTreeAux_length_le isQueryBoundP_mono_nat liftPred natFieldBits_le_of_lt_pow ramExec
  ramExec_det_halt ramExec_det_next ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredOne clsPredTwoSum
  exec_branch_eq_false exec_branch_eq_true exec_const exec_copy exec_jump fA fA_injective fR
  fR_injective fR_ne_fA isProtectedCapReg linkRegs modeNumClasses not_isProtectedCapReg_fA
  not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_length packBits_mem_lt packBits_nil
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep
  ramDataFits_ramStepWithin ramInstrBits_ge_six regALen regAOut regAPtr regBank regCur regOne
  regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr
  unpackWords_getElem unpackWords_length wordsFor_le_self wordsFor_mono wordsFor_succ
  wordsFor_zero writeWords_cons writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt CoupPure InstrAllowed
  ProgAllowed advDispBasePC advDispFuel advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux
  advQuerySitesAux adv_step_classify_at compileAdvBodyAux compileAdvBodyAux_length compileAdvUnit
  compileAdvUnit_length_le compileAdvUnit_progAllowed compileHaltStub compileHaltStubs
  compileHaltStubs_length compileQueryStub compileQueryStubsAux
  compileQueryStubsAux_length le_two_pow_advDispFuel progAllowed_append progAllowed_cons
  progAllowed_nil ramCanonQueriesAt_at_query ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand
  unpackWords_writeWords_packBits zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed hubFlipTagEntryPC
  hubLiftInr2EntryPC idxTableCode idxTableCode_exec idxTableCode_length idxTableCode_progAllowed
  regHubCaller shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regOne
  isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero regSmall_sys
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC bankSz ctxSlotAddr extractBoolBitCode_progSmallC
  foldSub hrChain hubBuf1Addr hubBuf2Addr idxTableCode_progSmallC immCapC
  isHubSavedReg_of_isSavedAbove isSavedAbove_ne_fA isSavedAbove_ne_low_fR isSavedAbove_ne_sys_work
  isSavedMemAbove_not_hub progSmallC_append rChain ramInstrBits_sum_le_of_progSmallC
  regSmall_fR_chain slotBase zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow foldSub_bind foldSub_pure isHubSavedReg_of_isSavedBelow isQueryBoundP_inr_step
  isSavedBelow_ne_cap isSavedBelow_ne_sys upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callInstrLen2 callOff2 callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  binTreeAux_length_of_eq_len shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel SubSkel TopPrologue
  ctxExtendedInitP0 ctxExtendedInitP0_pres shortAnsNonemptyAt_sum topSlot28)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybAmbEnv_adv
  hybCoinTopEnv hybLiftMP_adv hybLiftMP_coin hybS0CapBudget liftMPrimToHybS0
  shortAnsAt_hybAdv_inl_inl_iff shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (compileAdvUnit_instrSum_le_shifted
  fAShift natFieldBits_add_le_small relocPhaseBitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (fAAdv_ne_capReg fAAdv_ne_sysReg
  flatAdvLoop_exec_gen flatAdvQBridge_exec_pos_clean flatAdvQRet_disp_exec globalStateInv_of_data_eq
  progAt_advDisp_of_compileAdvUnit ramDataFits_of_stepWithin_halt_fl ramDataFits_of_stepWithin_next_fl
  ramStepWithin_det_spec_change_fl ramStepWithin_halt_spec_change_fl ramStepWithin_rand_spec_change_fl)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat compileCallBodyAux2A compileCallHStubA compileCallHStubsAuxA compileCallInstr2A
  compileCallQStubA compileCallQStubsAuxA embFlatR2 embFlatR2_injective embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl
  embFlatR2_ne_sys fAAdv fAAdv_injective fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank2 fcBit2
  fcFuel1P fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl
  flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatExtractCtx768Code
  flatExtractCtx768Code_exec flatExtractCtx768Code_length flatExtractCtx768Code_progAllowed
  flatExtractCtx768Code_progSmallC flatHybCallCode flatHybCallCode_length
  flatHybCallCode_progAllowed flatHybCallCode_progSmallC flatHybMPrimEnv_adv flatHybMPrimEnv_coin
  flatLoadBoolPairCode flatLoadBoolPairCode_exec flatLoadBoolPairCode_length
  flatLoadBoolPairCode_progAllowed flatLoadBoolPairCode_progSmallC flatLoadEmptyCode
  flatLoadEmptyCode_exec flatLoadEmptyCode_length flatLoadEmptyCode_progAllowed
  flatLoadEmptyCode_progSmallC flatLoadFlipCode flatLoadFlipCode_exec flatLoadFlipCode_length
  flatLoadFlipCode_progAllowed flatLoadFlipCode_progSmallC flatProlPreCode flatProlPreCode_exec
  flatProlPreCode_length flatProlPreCode_progAllowed flatProlPreCode_progSmallC flatRShift
  flatRShift_off_lt flatSlot flatSlot_end_le_four_bank flatSlot_ge_three_bank flatSlot_lt_immCapC
  isHubSavedReg_flatCtrl isSavedAbove_ne_flatCtrl
  not_isProtectedCapReg_embFlatR2
  not_isProtectedCapReg_flatCtrl ramRunHaltsFlat ramRunHaltsFlat_counters_le ramRunHaltsFlat_mono
  regSmall_embFlatR2 regSmall_flatCtrl relocCallDisp2A_exec
  relocCallUnit2A relocCallUnit2ALen relocCallUnit2ALen_le_linear relocCallUnit2A_exec_foldQB
  relocCallUnit2A_instrSum_le_sites_immCapC relocCallUnit2A_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_exec_fuelZero flatAdvHaltCode_exec_halt flatAdvHaltCode_length
  flatAdvHaltCode_progAllowed flatAdvHaltCode_progSmallC flatAdvQBridgeCode
  flatAdvQBridgeCode_exec_pos_at flatAdvQBridgeCode_exec_zero flatAdvQBridgeCode_length
  flatAdvQBridgeCode_progAllowed flatAdvQBridgeCode_progSmallC flatAdvQRetCode
  flatAdvQRetCode_exec_at flatAdvQRetCode_length flatAdvQRetCode_progAllowed
  flatAdvQRetCode_progSmallC flatPreExitCode flatPreExitCode_exec flatPreExitCode_length
  flatPreExitCode_progAllowed flatPreExitCode_progSmallC flatR2SessBridgeCode
  flatR2SessBridgeCode_exec_mprim flatR2SessBridgeCode_exec_sess flatR2SessBridgeCode_length
  flatR2SessBridgeCode_progAllowed flatR2SessBridgeCode_progSmallC flatR2SessRetCode
  flatR2SessRetCode_exec flatR2SessRetCode_length flatR2SessRetCode_progAllowed
  flatR2SessRetCode_progSmallC)

/-! ## §1. Wire Axioms, Amortized 4-Counter Spec, Context, & `flatModelInitP0` -/

section ModelSpecAndCtx

theorem isSavedAbove_ne_embFlatR2 {r₂ r_A : ℕ} {primCls : Fin 4} {depth : ℕ}
    {rg : Fin (linkRegs rChain (flatRShift + r_A))} (h : IsSavedAbove primCls depth rg)
    (hr₂ : r₂ ≤ 256) (i : Fin r₂) : rg ≠ embFlatR2 hr₂ i :=
  isSavedAbove_ne_fA h _

private theorem isSavedMemAbove_ne_lt_four_bank {w slotWords depth a : ℕ}
    (h : IsSavedMemAbove w slotWords depth a) : 4 * bankSz w ≤ a := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · have : 4 * bankSz w ≤ (4 + depth) * bankSz w := Nat.mul_le_mul_right _ (by omega); omega
  · unfold slotBase at h1; omega
  · unfold slotBase at h1; omega

private theorem isSavedMemBelow_of_lt_four_bank {w slotWords depth a : ℕ} (ha : a < 4 * bankSz w) :
    IsSavedMemBelow w slotWords depth a :=
  Or.inl (lt_of_lt_of_le ha (Nat.mul_le_mul_right _ (by omega)))

private theorem relocCallDispPC2_boundsA {r₀ : ℕ} (basePC : ℕ) (p : RAMProgram r₀) :
    basePC ≤ relocCallDispPC2 basePC p ∧ relocCallDispPC2 basePC p ≤ basePC + relocCallUnit2ALen p := by
  dsimp only [relocCallDispPC2, relocCallUnit2ALen]; omega

private theorem ramRunHaltsFlat_to_at {ι : Type} {spec : OracleSpec ι}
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

/-- Stage-2 hardware `SessGA` query cap register (`flatCtrl 21`, unused in Stage 1). -/
@[expose] def fcSessCap {r_A : ℕ} : Fin (linkRegs rChain (flatRShift + r_A)) :=
  flatCtrl 21 (by decide)

/-- Canonical all-zero `PrefixCtx` (`768` zero bits), used as the Catch-C early-abort handoff
context without touching Bank-`14` beyond `zeroWordsCode` on `ctxSlotAddr`. -/
@[expose] def zeroPrefixCtx : PrefixCtx :=
  (⟨⟨List.Vector.replicate 32 0⟩⟩, ⟨⟨List.Vector.replicate 32 0⟩⟩, 0)

theorem encode_zeroPrefixCtx : BitCodec.encode zeroPrefixCtx = List.replicate 768 false := by
  have hBV : ∀ m : ℕ, BitCodec.encode (0 : BitVec m) = List.replicate m false := fun m => by
    apply List.ext_getElem
    · simp [BitCodec.encode]
    · intro i hi _; simp [BitCodec.encode]
  have hVec : ∀ k : ℕ, (List.Vector.replicate k (0 : BitVec 8)).toList.flatMap BitCodec.encode =
      List.replicate (8 * k) false := fun k => by
    induction k with
    | zero => simp [List.Vector.replicate]
    | succ k ih =>
        have hEq : (List.Vector.replicate (k + 1) (0 : BitVec 8)).toList =
            (0 : BitVec 8) :: (List.Vector.replicate k (0 : BitVec 8)).toList := by
          simp [List.Vector.replicate, List.replicate_succ]
        rw [hEq, List.flatMap_cons, hBV 8, ih, ← List.replicate_add]
        congr 1; omega
  have hIK : BitCodec.encode (⟨⟨List.Vector.replicate 32 (0 : BitVec 8)⟩⟩ : IdentityKey) =
      List.replicate 256 false := by
    change (List.Vector.replicate 32 (0 : BitVec 8)).toList.flatMap BitCodec.encode =
      List.replicate 256 false
    exact hVec 32
  change BitCodec.encode (⟨⟨List.Vector.replicate 32 (0 : BitVec 8)⟩⟩ : IdentityKey) ++
    (BitCodec.encode (⟨⟨List.Vector.replicate 32 (0 : BitVec 8)⟩⟩ : IdentityKey) ++
      BitCodec.encode (0 : BitVec 256)) = List.replicate 768 false
  rw [hIK, hBV 256, ← List.replicate_add, ← List.replicate_add]

theorem unpackWords_zero_eq_replicate {w base n : ℕ} (hw0 : 0 < w) {mem : ℕ → ℕ}
    (hZ : ∀ j < wordsFor w n, mem (base + j) = 0) :
    unpackWords w mem base n = List.replicate n false := by
  apply List.ext_getElem
  · rw [unpackWords_length hw0, List.length_replicate]
  · intro i hi _
    have hiN : i < n := by rw [unpackWords_length hw0] at hi; exact hi
    rw [unpackWords_getElem hw0 mem base n i hiN, List.getElem_replicate]
    have hj : i / w < wordsFor w n := by
      unfold wordsFor
      simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      have h1 : i + 1 ≤ n := hiN
      have h2 : (i / w) * w ≤ i := Nat.div_mul_le_self i w
      have h3 : (i / w + 1) * w ≤ n + w - 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact (Nat.lt_iff_add_one_le).2 ((Nat.le_div_iff_mul_le hw0).2 h3)
    rw [hZ (i / w) hj]
    simp

/-- Inductive per-kind query budget along `ramRunWithin`: whenever `p_A` makes a valid `G` query
`gq`, `0 < rem (kindOf gq)` holds and every `ansG`-short answer continues with `rem (kindOf gq) - 1`. -/
abbrev RAMKindBudgetAt := @AutoFlatlinkAdvLoop.RAMKindBudgetAt

/-- Derive `RAMKindBudgetAt` directly from syntactic `IsQueryBoundP` on `ramRunWithin` (e.g. from
`AdvGameBounded` or `isQueryBoundP_cliGameAdversaryReassoc_counts`). -/
theorem ramKindBudgetAt_of_isQueryBoundP {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K : ℕ} {w T_A : ℕ} {p_A : RAMProgram r_A} {ansG : G.Domain → ℕ}
    {kindOf : G.Domain → Fin K} :
    ∀ (fuel : ℕ) (rem : Fin K → ℕ) (c : RAMCfg r_A),
      (∀ k : Fin K,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := G) ansG)
            (ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel c))
          (fun q => (match q with | .inl _ => false | .inr gq => decide (kindOf gq = k)) = true)
          (rem k)) →
      RAMKindBudgetAt G w p_A T_A ansG kindOf fuel rem c
  | 0, _, _, _ => trivial
  | fuel + 1, rem, c, hQB => by
      unfold RAMKindBudgetAt AutoFlatlinkAdvLoop.RAMKindBudgetAt
      cases hp : p_A[c.pc]? with
      | none =>
          intro c' hc'
          simp [ramStepWithin, hp] at hc'
      | some instr =>
          cases instr with
          | query ptr len outR outLen =>
              dsimp only
              split_ifs with hPre hFit
              · cases hDec : BitCodec.decode (α := G.Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                | none => trivial
                | some p =>
                    rcases p with ⟨gq, rest⟩
                    dsimp only
                    have hPre' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T_A := by omega
                    have hRunEq :
                        simulateQ (restrictAnsAt (spec := G) ansG)
                          (ramRunWithin (spec := G) w RAMMacros.none p_A T_A (fuel + 1) c) =
                        (OracleSpec.query (spec := unifSpec + specAnsAt G ansG) (.inr gq) :
                          OracleComp (unifSpec + specAnsAt G ansG)
                            { a : G.Range gq // ShortAnsAt G ansG gq a }) >>= fun ans =>
                          let bits := BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q')
                          let ws := packBits w bits
                          let c' : RAMCfg r_A :=
                            { pc := c.pc + 1
                              data := ⟨Function.update c.data.regs outLen bits.length,
                                       writeWords c.data.mem (c.data.regs outR) ws⟩
                              time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                              queries := c.queries + 1
                              touched := c.touched ∪
                                Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                                Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                          if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
                            if c'.time ≤ T_A then
                              simulateQ (restrictAnsAt (spec := G) ansG)
                                (ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel c')
                            else pure none
                          else pure none := by
                      have hStepQ : ramRunWithin (spec := G) w RAMMacros.none p_A T_A (fuel + 1) c =
                          ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
                              OracleComp (unifSpec + G) (G.Range gq)) >>= fun a =>
                            let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
                            let ws := packBits w bits
                            let c' : RAMCfg r_A :=
                              { pc := c.pc + 1
                                data := ⟨Function.update c.data.regs outLen bits.length,
                                         writeWords c.data.mem (c.data.regs outR) ws⟩
                                time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                                queries := c.queries + 1
                                touched := c.touched ∪
                                  Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                                  Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                            if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
                              if c'.time ≤ T_A then
                                ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel c'
                              else pure none
                            else pure none) := by
                        conv_lhs => unfold ramRunWithin
                        unfold ramStepWithin ramStep
                        rw [hp]
                        simp only [ramInstrPreCost, hPre', ↓reduceIte, hFit, hDec, bind_assoc]
                        refine bind_congr fun a => ?_
                        by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
                            Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
                        · simp only [h1]
                          by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
                              (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T_A <;>
                            simp [h2]
                        · simp [h1]
                      rw [hStepQ, simulateQ_bind]
                      change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt G ansG) (.inr gq) :
                        OracleComp (unifSpec + specAnsAt G ansG) ((specAnsAt G ansG).Range gq))) >>= _ = _
                      rw [map_eq_bind_pure_comp, bind_assoc]
                      simp only [Function.comp, pure_bind]
                      refine bind_congr fun ans => ?_
                      split_ifs <;> simp [simulateQ_pure]
                    have hPos : 0 < rem (kindOf gq) := by
                      have hK := hQB (kindOf gq)
                      rw [hRunEq, isQueryBoundP_query_bind_iff] at hK
                      rcases hK.1 with hF | hGt
                      · simp at hF
                      · exact hGt
                    refine ⟨hPos, fun ans hSh hFitB hFitO hTA' => ?_⟩
                    refine ramKindBudgetAt_of_isQueryBoundP fuel
                      (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) _ (fun k => ?_)
                    have hK := hQB k
                    rw [hRunEq, isQueryBoundP_query_bind_iff] at hK
                    have hCont := hK.2 ⟨ans, hSh⟩
                    simp only [hFitB, hFitO, and_self, ↓reduceIte, hTA'] at hCont
                    by_cases hk : k = kindOf gq
                    · subst hk; simpa [Function.update_self] using hCont
                    · have hNe : decide (kindOf gq = k) = false := decide_eq_false (Ne.symm hk)
                      simpa [Function.update_of_ne hk, hNe] using hCont
          | rand dst lim =>
              intro c' hc'
              unfold ramStepWithin ramStep at hc'
              rw [hp] at hc'; dsimp only [ramInstrPreCost] at hc'
              by_cases hPre : c.time + 1 ≤ T_A
              · simp only [hPre, ↓reduceIte, bind_assoc] at hc'
                rw [mem_support_bind_iff] at hc'
                obtain ⟨v, _, hPost⟩ := hc'
                simp only [pure_bind] at hPost
                by_cases hFit : Fits w v.val
                · simp only [hFit, ↓reduceIte] at hPost
                  by_cases hT' : c.time + 1 ≤ T_A
                  · simp only [hT', ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hPost
                    subst hPost
                    have hStepR : ramRunWithin (spec := G) w RAMMacros.none p_A T_A (fuel + 1) c =
                        ((OracleSpec.query (spec := unifSpec + G) (.inl (c.data.regs lim)) :
                            OracleComp (unifSpec + G) (Fin (c.data.regs lim + 1))) >>= fun u =>
                          let c1 : RAMCfg r_A :=
                            { c with
                              pc := c.pc + 1
                              data := c.data.set dst u.val
                              time := c.time + 1 }
                          if Fits w u.val ∧ c1.time ≤ T_A then
                            ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel c1
                          else pure none) := by
                      conv_lhs => unfold ramRunWithin
                      unfold ramStepWithin ramStep
                      rw [hp]
                      simp only [ramInstrPreCost, hPre, ↓reduceIte, bind_assoc]
                      refine bind_congr fun u => ?_
                      by_cases h1 : Fits w u.val
                      · simp only [h1, hPre, and_self, ↓reduceIte, pure_bind]
                      · simp [h1]
                    have hRunEq :
                        simulateQ (restrictAnsAt (spec := G) ansG)
                          (ramRunWithin (spec := G) w RAMMacros.none p_A T_A (fuel + 1) c) =
                        (OracleSpec.query (spec := unifSpec + specAnsAt G ansG) (.inl (c.data.regs lim)) :
                          OracleComp (unifSpec + specAnsAt G ansG) (Fin (c.data.regs lim + 1))) >>= fun u =>
                          let c1 : RAMCfg r_A :=
                            { c with
                              pc := c.pc + 1
                              data := c.data.set dst u.val
                              time := c.time + 1 }
                          if Fits w u.val ∧ c1.time ≤ T_A then
                            simulateQ (restrictAnsAt (spec := G) ansG)
                              (ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel c1)
                          else pure none := by
                      rw [hStepR, simulateQ_bind]
                      change (OracleSpec.query (spec := unifSpec + specAnsAt G ansG) (.inl (c.data.regs lim)) :
                        OracleComp (unifSpec + specAnsAt G ansG) (Fin (c.data.regs lim + 1))) >>= _ = _
                      refine bind_congr fun u => ?_
                      by_cases h1 : Fits w u.val ∧ c.time + 1 ≤ T_A <;> simp [h1, simulateQ_pure]
                    refine ramKindBudgetAt_of_isQueryBoundP fuel rem _ (fun k => ?_)
                    have hK := hQB k
                    rw [hRunEq, isQueryBoundP_query_bind_iff] at hK
                    have hCont := hK.2 v
                    simpa [hFit, hT'] using hCont
                  · exact absurd hPre hT'
                · simp only [hFit, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hPost; cases hPost
              · simp only [hPre, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hc'; cases hc'
          | «macro» id _ len _ _ =>
              intro c' hc'
              unfold ramStepWithin ramStep at hc'
              rw [hp] at hc'; dsimp only [ramInstrPreCost] at hc'
              by_cases hPre : c.time + (1 + RAMMacros.none.cost id + wordsFor w (c.data.regs len)) ≤ T_A
              · simp only [hPre, ↓reduceIte] at hc'
                split_ifs at hc' <;> simp [RAMMacros.none] at hc'
              · simp only [hPre, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hc'; cases hc'
          | halt ptr len =>
              intro c' hc'
              unfold ramStepWithin ramStep at hc'
              rw [hp] at hc'; dsimp only [ramInstrPreCost] at hc'
              by_cases hPre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T_A
              · simp only [hPre, ↓reduceIte] at hc'
                by_cases hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
                · simp only [hFit, ↓reduceIte, pure_bind] at hc'
                  split_ifs at hc' <;> simp at hc'
                · simp [hFit] at hc'
              · simp only [hPre, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hc'; cases hc'
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
              intro c' hc'
              have hStepEq : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c =
                  pure (.next c') := by
                unfold ramStepWithin ramStep at hc' ⊢
                rw [hp] at hc' ⊢
                dsimp only [ramInstrPreCost] at hc' ⊢
                by_cases hPre : c.time + 1 ≤ T_A
                · simp only [hPre, ↓reduceIte, pure_bind] at hc' ⊢
                  try split_ifs at hc' ⊢
                  all_goals simp_all
                · simp only [hPre, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hc'; cases hc'
              refine ramKindBudgetAt_of_isQueryBoundP fuel rem c' (fun k => ?_)
              have hK := hQB k
              unfold ramRunWithin at hK
              rw [hStepEq, pure_bind] at hK
              exact hK

/-- Pure wire-codec properties satisfied definitionally (`rfl`) by `prefixWire S ℓ Pt`. -/
structure FlatModelWireOK {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {ℓ : ℕ} {Pt : Type} [BitCodec G.Domain]
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) : Prop where
  hIn1Enc : ws.cIn₁.encode () = []
  hAInDec : ∀ bs, ws.cAIn.decodeOut bs = ()
  hAOutEnc : ∀ b : Bool, ws.cAOut.encode b = [b]
  hAOutDef : ws.cAOut.defaultVal = false
  hIn2Enc : ∀ flip : Bool, ws.cIn₂.encode flip = [flip]
  hOutDec : ∀ bs, ws.cOut.decodeOut bs = decodeOrDefault false bs
  hChDec : ∀ bs, ws.cCh.decodeOut bs = decodeOrDefault dfltCtx bs
  hGameEnc : ∀ gq : G.Domain, ws.game.encQ gq = BitCodec.encode gq

/-- Continuation of `evalOracleRAM w RAMMacros.none p_A dOut T_A ()` from an arbitrary `RAMCfg`. -/
@[expose] def advContOfCfg {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w T_A : ℕ) (p_A : RAMProgram r_A) (dOut : Bool) (fuel : ℕ) (c_A : RAMCfg r_A) :
    OracleComp (unifSpec + G) Bool :=
  ramRunWithin (spec := G) w RAMMacros.none p_A T_A fuel c_A >>= fun res =>
    match res with
    | some (out, _) =>
        match BitCodec.decode (α := Bool) out with
        | some (y, _) => pure y
        | none => pure dOut
    | none => pure dOut

/-- Single-query continuation of `p_A` at `.query ptr len outR outLen` site `c_A` for query `gq`. -/
@[expose] def advQueryCont {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w T_A : ℕ) (p_A : RAMProgram r_A) (dOut : Bool) (fuel : ℕ) (c_A : RAMCfg r_A)
    (ptr len outR outLen : Fin r_A) (gq : G.Domain) (ans : G.Range gq) :
    OracleComp (unifSpec + G) Bool :=
  let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
  let ws := packBits w bits
  let c_A' : RAMCfg r_A :=
    { pc := c_A.pc + 1
      data := ⟨Function.update c_A.data.regs outLen bits.length,
               writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
      time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
      queries := c_A.queries + 1
      touched := c_A.touched ∪
        Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
        Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
  if Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) then
    if c_A'.time ≤ T_A then advContOfCfg w T_A p_A dOut fuel c_A' else pure dOut
  else pure dOut

/-- Concrete Stage-1 → Stage-2 handoff state for `A → R_pref` (including `.aborted` for Catch-C
early-abort when `handlePreP` halts with `outBits = []` on an over-cap `MPrimGA` answer). -/
inductive FlatModelMid {ιG : Type} (G : OracleSpec ιG) (r_A r₂ : ℕ) : Type where
  | done (b : Bool) (snap₂ : RAMSnapshot r₂)
  | paused (gq : G.Domain) (snap₂ : RAMSnapshot r₂)
      (c_A : RAMCfg r_A) (fuelA : ℕ) (ptr len outR outLen : Fin r_A) (k : ℕ)
  | aborted

/-- Project `FlatModelMid` to `MainSecurity.RAMTransducerMid`. -/
@[expose] def FlatModelMid.toRAMMid {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A r₂ : ℕ} (w T_A : ℕ) (p_A : RAMProgram r_A) (dOut : Bool) :
    FlatModelMid G r_A r₂ → RAMTransducerMid G Bool r₂
  | .done b snap₂ => .done b snap₂
  | .paused gq snap₂ c_A fuelA ptr len outR outLen _ =>
      .paused gq snap₂ (advQueryCont w T_A p_A dOut fuelA c_A ptr len outR outLen gq)
  | .aborted => .done false (RAMSnapshot.empty r₂)

/-- Context passed from Stage 1 (`TopPrologue`) to Stage 2 (`AdvSubWhere ... 0`). -/
abbrev FlatModelCtx {ιG : Type} (G : OracleSpec ιG) (r_A r₂ : ℕ) : Type :=
  PrefixCtx × FlatModelMid G r_A r₂

/-- Default context value (for unreachable fallback branches). -/
@[expose] def flatModelDfltCtx {ιG : Type} (G : OracleSpec ιG) (r_A r₂ : ℕ) (dfltCtx : PrefixCtx) :
    FlatModelCtx G r_A r₂ :=
  (dfltCtx, .done false (RAMSnapshot.empty r₂))

/-- Adversary continuation obligations at a paused Stage-1 → Stage-2 handoff site, parameterized by
the adversary memory bound `addrBound` and remaining per-kind query budget `rem : Fin K → ℕ`. -/
@[expose] def FlatModelPausedAdvOKAt {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K : ℕ} (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G.Domain → ℕ) (addrBound : ℕ) (p_A : RAMProgram r_A)
    (kindOf : G.Domain → Fin K) (gq : G.Domain) (c_A : RAMCfg r_A) (fuelA : ℕ)
    (ptr len outR outLen : Fin r_A) (rem : Fin K → ℕ) : Prop :=
  ∀ ans : G.Range gq, ShortAnsAt G ans_A gq ans →
    let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
    let ws := packBits w bits
    let c_A' : RAMCfg r_A :=
      { pc := c_A.pc + 1
        data := ⟨Function.update c_A.data.regs outLen bits.length,
                 writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
        time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
        queries := c_A.queries + 1
        touched := c_A.touched ∪
          Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
          Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
    Fits w bits.length ∧
    Fits w (c_A.data.regs outR + ws.length) ∧
    c_A'.time ≤ T_A ∧
    (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < addrBound) ∧
    ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < addrBound)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A' ∧
    ramCanonQueriesWhere G w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ans_A fuelA c_A' ∧
    RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A'

/-- Single-bank (`addrBound = bankSz w`) specialization of `FlatModelPausedAdvOKAt` (used by CLI
2-stage `FlatSessionPrologueCliSpec`). -/
abbrev FlatModelPausedAdvOK {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K : ℕ} (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf : G.Domain → Fin K) (gq : G.Domain) (c_A : RAMCfg r_A) (fuelA : ℕ)
    (ptr len outR outLen : Fin r_A) (rem : Fin K → ℕ) : Prop :=
  FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (bankSz w) p_A kindOf gq c_A fuelA
    ptr len outR outLen rem

/-- Maximum dispatch tree depth across all 6 phases of `R : TwoStageRAMTransducer`. -/
@[expose] def flatModelDispR (R : TwoStageRAMTransducer) : ℕ :=
  max (advDispFuel (advQuerySitesAux 0 R.initP).length)
    (max (advDispFuel (advQuerySitesAux 0 R.handlePreP).length)
      (max (advDispFuel (advQuerySitesAux 0 R.chDoneP).length)
        (max (advDispFuel (advQuerySitesAux 0 R.resumeP).length)
          (max (advDispFuel (advQuerySitesAux 0 R.handlePostP).length)
            (advDispFuel (advQuerySitesAux 0 R.finishP).length)))))

/-- Per-`MPrimGA`-query glue cost (in addition to `12 * dw` I/O words). -/
@[expose] def flatModelPrimStepCost (callerBase : ℕ) (R : TwoStageRAMTransducer) : ℕ :=
  100 + 2 * callerBase + 2 * flatModelDispR R

/-- Per-`SessGA`-query glue cost in Stage 2 (includes 3-instr `fcSessCap` check/decrement). -/
@[expose] def flatModelSessStepCost (n_sess nAns_sess : ℕ) (R : TwoStageRAMTransducer) : ℕ :=
  120 + 54 * n_sess + 21 * nAns_sess + 2 * flatModelDispR R

/-- Per-adversary-`G`-query glue cost. -/
@[expose] def flatModelAdvQCost {r_A : ℕ} (w n_A nAns_A : ℕ) (p_A : RAMProgram r_A) : ℕ :=
  90 + 63 * n_A + 21 * nAns_A + 11 * (nAns_A / w) + 2 * advDispFuel (advQuerySitesAux 0 p_A).length

/-- Amortized remaining execution time from `(tRem, qPRem, qGRem, wPRem, tARem, qARem)`. -/
@[expose] def flatModelRemTime {r_A : ℕ} (w callerBase n_A nAns_A n_sess nAns_sess : ℕ)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer)
    (tRem qPRem qGRem wPRem tARem qARem : ℕ) : ℕ :=
  2 * tRem + flatModelPrimStepCost callerBase R * qPRem +
    flatModelSessStepCost n_sess nAns_sess R * qGRem + 12 * wPRem +
    tARem + flatModelAdvQCost w n_A nAns_A p_A * qARem

/-- Stage-1 fixed one-time overhead (`flatProlPreCode` + setup + pause/ctx extract/abort + jumps). -/
@[expose] def flatModelStage1Fixed (w inBitLen n_A nChMax : ℕ) (saveTopSlot28 : Bool) : ℕ :=
  (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
    16600 + 42 * n_A + 11 * (nChMax / w)

/-- Combined Stage-1 + Stage-2 total execution time budget (zero double-counting!). -/
@[expose] def flatModelTotalTime {r_A : ℕ}
    (w callerBase inBitLen T_A Q_A T_R_tot Q_P_tot Q_G_tot W_P_tot n_A nAns_A nChMax n_sess nAns_sess : ℕ)
    (saveTopSlot28 : Bool) (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) : ℕ :=
  flatModelStage1Fixed w inBitLen n_A nChMax saveTopSlot28 +
    flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
      T_R_tot Q_P_tot Q_G_tot W_P_tot T_A Q_A + 200

/-- Canonical query-buffer predicate for `R_pref` phases over `MPrimGA ℓ Pt + SessGA ℓ`
(Stage 1 uses `allowSess = false`; Stage 2 uses `allowSess = true`). -/
@[expose] def flatR2QBufOK (Pt : Type) [BitCodec Pt] (ℓ n_sess : ℕ)
    (qPredSess : (SessGA ℓ).Domain → Prop) (allowSess : Bool) (rawLen : ℕ) (bs : List Bool) : Prop :=
  (∃ pq : (MPrimGA ℓ Pt).Domain, bs = BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)) ∨
  (allowSess = true ∧
    ∃ sq : (SessGA ℓ).Domain,
      qPredSess sq ∧ (BitCodec.encode sq).length ≤ n_sess ∧ rawLen = (BitCodec.encode sq).length + 1 ∧
      bs = BitCodec.encode (.inr sq : (MPrimGA ℓ Pt + SessGA ℓ).Domain))

/-- Complete amortized 4-counter phase specification for flat Bank-`0..3` `A → R_pref → Session`,
with per-kind query budgets (`K`, `kindOf`, `counts`), split-aware amortized totals (`T_R_tot`,
`Q_P_tot`, `W_P_tot`), hardware Stage-2 `SessGA` cap (`Q_G_tot`), and Catch-C `outBits = []`
early-abort support across `handlePreP`, `resumeP`, and `handlePostP`. -/
structure FlatModelSpec {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {ℓ r_A w slotWords K : ℕ} {Pt : Type}
    [BitCodec Pt] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (G_geom : BankGeom w slotWords)
    (p_A : RAMProgram r_A) (dOut : Bool) (T_A Q_A Sp_A n_A nAns_A : ℕ)
    (ans_A : G.Domain → ℕ)
    (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    (qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess : ℕ)
    (ansSess : (SessGA ℓ).Domain → ℕ) (qPredSess : (SessGA ℓ).Domain → Prop)
    (InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop) : Prop where
  hWire : FlatModelWireOK ws dfltCtx
  hLawG : LawfulBitCodec G.Domain
  hGameQPos : ∀ gq : G.Domain, 0 < (BitCodec.encode gq).length
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hLawSess : LawfulBitCodec (SessGA ℓ).Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNESess : ShortAnsNonemptyAt (SessGA ℓ) ansSess
  hAnsALe : ∀ gq : G.Domain, ans_A gq ≤ nAns_A
  hAdvHalts : RAMPhaseHaltsStepAt G w p_A T_A Q_A Sp_A ans_A
    (fun s => ∀ a ∈ s, a < 2 * bankSz w)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
    (RAMSnapshot.empty r_A) []
  hAdvCanon : RAMPhaseCanonQueriesWhere G w
    (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
    p_A T_A ans_A (RAMSnapshot.empty r_A) []
  hAdvKind : ∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
    RAMKindBudgetAt G w p_A T_A ans_A kindOf T_A counts c_A0
  hSlot768 : wordsFor w 768 ≤ slotWords
  hSlotQA : wordsFor w (n_A + nAns_A + 1) ≤ slotWords
  hFitQA : Fits w (n_A + nAns_A + 1)
  hBankQA : 1 + wordsFor w n_A ≤ bankSz w
  hSlotCh : wordsFor w nChMax ≤ slotWords
  hFitCh : Fits w (nChMax + 1)
  hSlotSess : wordsFor w (n_sess + 1) ≤ slotWords
  hFitSess : Fits w (n_sess + nAns_sess + 1)
  hAnsSessLe : ∀ sq : (SessGA ℓ).Domain, qPredSess sq →
    (BitCodec.encode sq).length ≤ n_sess → ansSess sq ≤ nAns_sess
  hFitFuel1 : Fits w qFuel₁
  hFitFuel2 : Fits w qFuel₂
  hFitQGSess : Fits w Q_G_tot
  hFuel1Small : qFuel₁ < immCapC
  hFuel2Small : qFuel₂ < immCapC
  hQGSessSmall : Q_G_tot < immCapC
  hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w
  hInitSitesFit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hPreSitesFit : (advQuerySitesAux 0 R.handlePreP).length < 2 ^ w
  hCDSitesFit : (advQuerySitesAux 0 R.chDoneP).length < 2 ^ w
  hResSitesFit : (advQuerySitesAux 0 R.resumeP).length < 2 ^ w
  hPostSitesFit : (advQuerySitesAux 0 R.handlePostP).length < 2 ^ w
  hFinSitesFit : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    wordsFor w qLen ≤ W_P_tot →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  hInvW :
    (∀ fuel rem tRem qPRem wPRem snap, InvPre fuel rem tRem qPRem wPRem snap → wPRem ≤ W_P_tot) ∧
    (∀ gq rem tRem qPRem wPRem snap, InvPaused gq rem tRem qPRem wPRem snap → wPRem ≤ W_P_tot) ∧
    (∀ tRem qPRem wPRem snap, InvDone tRem qPRem wPRem snap → wPRem ≤ W_P_tot) ∧
    (∀ fuel rem tRem qPRem wPRem snap, InvPost fuel rem tRem qPRem wPRem snap → wPRem ≤ W_P_tot) ∧
    (∀ tRem qPRem wPRem snap, InvFin tRem qPRem wPRem snap → wPRem ≤ W_P_tot)
  hInit :
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R.initP R.tInit R.tInit (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun _ snap₀ tU qP qG wP =>
        qG = 0 ∧ tU ≤ T_R_tot ∧ qP ≤ Q_P_tot ∧ wP ≤ W_P_tot ∧
        InvPre qFuel₁ counts (T_R_tot - tU) (Q_P_tot - qP) (W_P_tot - wP) snap₀)
      (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false)
      R.initP R.tInit (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (RAMSnapshot.empty R.r) []
  hPre : ∀ (fuel : ℕ) (rem : Fin K → ℕ) (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
    InvPre (fuel + 1) rem tRem qPRem wPRem snap →
    0 < rem (kindOf gq) →
    (BitCodec.encode gq).length ≤ n_A →
    let rem' := Function.update rem (kindOf gq) (rem (kindOf gq) - 1)
    let tStep := stepFuel w R.tPre R.tPreK ws.game gq
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R.handlePreP tStep tStep (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun outBits snap' tU qP qG wP =>
        qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        match outBits with
        | true :: chBits =>
            chBits.length ≤ nChMax ∧
            (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
            InvPaused gq rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
        | false :: respBits =>
            respBits.length ≤ ans_A gq ∧
            BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G.Range q') =
              BitCodec.encode gq ++ respBits ∧
            InvPre fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
        | [] => True)
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false)
      R.handlePreP tStep (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap (BitCodec.encode gq)
  hCD : ∀ (fuel : ℕ) (rem : Fin K → ℕ) (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot R.r) (b : Bool),
    InvPre fuel rem tRem qPRem wPRem snap →
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R.chDoneP R.tCD R.tCD (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun chBits snap' tU qP qG wP =>
        qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
        InvDone (tRem - tU) (qPRem - qP) (wPRem - wP) snap')
      snap [b] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false)
      R.chDoneP R.tCD (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap [b]
  hRes : ∀ (gq : G.Domain) (rem : Fin K → ℕ) (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot R.r),
    InvPaused gq rem tRem qPRem wPRem snap →
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R.resumeP R.tRes R.tRes (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun respBits snap' tU qP _ wP =>
        tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        (respBits = [] ∨
          (respBits.length ≤ ans_A gq ∧
           BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G.Range q') =
             BitCodec.encode gq ++ respBits ∧
           InvPost qFuel₂ rem (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
      snap [flip] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess true)
      R.resumeP R.tRes (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap [flip]
  hPost : ∀ (fuel : ℕ) (rem : Fin K → ℕ) (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
    InvPost (fuel + 1) rem tRem qPRem wPRem snap →
    0 < rem (kindOf gq) →
    (BitCodec.encode gq).length ≤ n_A →
    let rem' := Function.update rem (kindOf gq) (rem (kindOf gq) - 1)
    let tStep := stepFuel w R.tPost R.tPostK ws.game gq
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R.handlePostP tStep tStep (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun respBits snap' tU qP _ wP =>
        tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        (respBits = [] ∨
          (respBits.length ≤ ans_A gq ∧
           BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G.Range q') =
             BitCodec.encode gq ++ respBits ∧
           InvPost fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess true)
      R.handlePostP tStep (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap (BitCodec.encode gq)
  hDoneToFin : ∀ tRem qPRem wPRem snap, InvDone tRem qPRem wPRem snap →
    InvFin tRem qPRem wPRem snap
  hPostToFin : ∀ fuel rem tRem qPRem wPRem snap, InvPost fuel rem tRem qPRem wPRem snap →
    InvFin tRem qPRem wPRem snap
  hFin : ∀ (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot R.r) (b : Bool),
    InvFin tRem qPRem wPRem snap →
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R.finishP R.tFin R.tFin (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
      (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
      snap [b, flip] ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess true)
      R.finishP R.tFin (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap [b, flip]

/-- Minimal amortized Stage-2 time budget witnessed by `InvDone` / `InvPaused` (with `qPRem ≤ Q_P_tot`
and `FlatModelPausedAdvOK` coupled to the same `rem`) for `o : FlatModelCtx`. -/
@[expose] noncomputable def flatModelMinCost {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K : ℕ}
    (w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess : ℕ)
    (ans_A : G.Domain → ℕ)
    (p_A : RAMProgram r_A) (kindOf : G.Domain → Fin K) (R : TwoStageRAMTransducer)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (o : FlatModelCtx G r_A R.r) : ℕ :=
  open Classical in
  match o.2 with
  | .done _ snap₂ =>
      if h : ∃ cost, ∃ tRem qPRem wPRem,
          qPRem ≤ Q_P_tot ∧ InvDone tRem qPRem wPRem snap₂ ∧
          flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
            tRem qPRem Q_G_tot wPRem 0 0 ≤ cost then
        Nat.find h + 100
      else 100
  | .paused gq snap₂ c_A fuelA ptr len outR outLen _ =>
      if h : ∃ cost, ∃ rem tRem qPRem wPRem,
          qPRem ≤ Q_P_tot ∧
          InvPaused gq rem tRem qPRem wPRem snap₂ ∧
          FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem ∧
          flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
            tRem qPRem Q_G_tot wPRem (T_A - c_A.time) (Q_A - c_A.queries) ≤ cost then
        Nat.find h + 200
      else 200
  | .aborted => 20

theorem flatModelMinCost_done_le {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess tRem qPRem wPRem : ℕ}
    {ans_A : G.Domain → ℕ}
    {p_A : RAMProgram r_A} {kindOf : G.Domain → Fin K} {R : TwoStageRAMTransducer}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {ctx : PrefixCtx} {b : Bool} {snap₂ : RAMSnapshot R.r}
    (hqLe : qPRem ≤ Q_P_tot) (hInv : InvDone tRem qPRem wPRem snap₂) :
    flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A p_A kindOf R
      InvPaused InvDone (ctx, .done b snap₂) ≤
      flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
        tRem qPRem Q_G_tot wPRem 0 0 + 100 := by
  classical
  unfold flatModelMinCost; dsimp only
  have hEx : ∃ cost, ∃ t q wp, q ≤ Q_P_tot ∧ InvDone t q wp snap₂ ∧
      flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R t q Q_G_tot wp 0 0 ≤ cost :=
    ⟨_, tRem, qPRem, wPRem, hqLe, hInv, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  exact Nat.add_le_add_right (Nat.find_min' hEx ⟨tRem, qPRem, wPRem, hqLe, hInv, le_rfl⟩) 100

theorem flatModelMinCost_paused_le {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess tRem qPRem wPRem fuelA k : ℕ}
    {ans_A : G.Domain → ℕ}
    {p_A : RAMProgram r_A} {kindOf : G.Domain → Fin K} {R : TwoStageRAMTransducer}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {ctx : PrefixCtx} {gq : G.Domain} {rem : Fin K → ℕ} {snap₂ : RAMSnapshot R.r} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A}
    (hqLe : qPRem ≤ Q_P_tot)
    (hInv : InvPaused gq rem tRem qPRem wPRem snap₂)
    (hAdvOK : FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem) :
    flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A p_A kindOf R
      InvPaused InvDone (ctx, .paused gq snap₂ c_A fuelA ptr len outR outLen k) ≤
      flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
        tRem qPRem Q_G_tot wPRem (T_A - c_A.time) (Q_A - c_A.queries) + 200 := by
  classical
  unfold flatModelMinCost; dsimp only
  have hEx : ∃ cost, ∃ rm t q wp, q ≤ Q_P_tot ∧ InvPaused gq rm t q wp snap₂ ∧
      FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rm ∧
      flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
        t q Q_G_tot wp (T_A - c_A.time) (Q_A - c_A.queries) ≤ cost :=
    ⟨_, rem, tRem, qPRem, wPRem, hqLe, hInv, hAdvOK, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  exact Nat.add_le_add_right (Nat.find_min' hEx ⟨rem, tRem, qPRem, wPRem, hqLe, hInv, hAdvOK, le_rfl⟩) 200

theorem flatModelMinCost_done_spec {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess : ℕ}
    {ans_A : G.Domain → ℕ}
    {p_A : RAMProgram r_A} {kindOf : G.Domain → Fin K} {R : TwoStageRAMTransducer}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {ctx : PrefixCtx} {b : Bool} {snap₂ : RAMSnapshot R.r}
    (hEx0 : ∃ tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvDone tRem qPRem wPRem snap₂) :
    ∃ tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvDone tRem qPRem wPRem snap₂ ∧
      flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
        tRem qPRem Q_G_tot wPRem 0 0 + 100 ≤
      flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A p_A kindOf R
        InvPaused InvDone (ctx, .done b snap₂) := by
  classical
  obtain ⟨t0, q0, w0, hq0, h0⟩ := hEx0
  unfold flatModelMinCost; dsimp only
  have hEx : ∃ cost, ∃ t q wp, q ≤ Q_P_tot ∧ InvDone t q wp snap₂ ∧
      flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R t q Q_G_tot wp 0 0 ≤ cost :=
    ⟨_, t0, q0, w0, hq0, h0, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  obtain ⟨t, q, wp, hq, hI, hLe⟩ := Nat.find_spec hEx
  exact ⟨t, q, wp, hq, hI, Nat.add_le_add_right hLe 100⟩

theorem flatModelMinCost_paused_spec {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess fuelA k : ℕ}
    {ans_A : G.Domain → ℕ}
    {p_A : RAMProgram r_A} {kindOf : G.Domain → Fin K} {R : TwoStageRAMTransducer}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {ctx : PrefixCtx} {gq : G.Domain} {snap₂ : RAMSnapshot R.r} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A}
    (hEx0 : ∃ rem tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvPaused gq rem tRem qPRem wPRem snap₂ ∧
      FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem) :
    ∃ rem tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvPaused gq rem tRem qPRem wPRem snap₂ ∧
      FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem ∧
      flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
        tRem qPRem Q_G_tot wPRem (T_A - c_A.time) (Q_A - c_A.queries) + 200 ≤
      flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A p_A kindOf R
        InvPaused InvDone (ctx, .paused gq snap₂ c_A fuelA ptr len outR outLen k) := by
  classical
  obtain ⟨rm0, t0, q0, w0, hq0, h0, hA0⟩ := hEx0
  unfold flatModelMinCost; dsimp only
  have hEx : ∃ cost, ∃ rm t q wp, q ≤ Q_P_tot ∧ InvPaused gq rm t q wp snap₂ ∧
      FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rm ∧
      flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
        t q Q_G_tot wp (T_A - c_A.time) (Q_A - c_A.queries) ≤ cost :=
    ⟨_, rm0, t0, q0, w0, hq0, h0, hA0, le_rfl⟩
  simp only [hEx, ↓reduceDIte]
  obtain ⟨rm, t, q, wp, hq, hI, hA, hLe⟩ := Nat.find_spec hEx
  exact ⟨rm, t, q, wp, hq, hI, hA, Nat.add_le_add_right hLe 200⟩

/-- Validity of the Bank-`0..3` snapshot & low-`fA` registers at Stage-1 → Stage-2 handoff.
Depends ONLY on `mem` at `[0, 4 * bankSz w)` and `regsA : Fin (flatRShift + r_A) → ℕ`. -/
@[expose] def flatModelBaseInitP0 {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w slotWords T_A Q_A Sp_A Q_P_tot n_A qFuel₂ : ℕ}
    {ans_A : G.Domain → ℕ}
    (p_A : RAMProgram r_A) (kindOf : G.Domain → Fin K)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (o : FlatModelCtx G r_A R.r)
    (mem : ℕ → ℕ) (regsA : Fin (flatRShift + r_A) → ℕ) : Prop :=
  let getCtrl := fun (c : ℕ) (hc : c < 32) => regsA ⟨512 + c, by unfold flatRShift; omega⟩
  let getR2 := fun (i : Fin R.r) => regsA ⟨256 + i.val, by unfold flatRShift; omega⟩
  let getAdv := fun (j : Fin r_A) => regsA ⟨flatRShift + j.val, by omega⟩
  getCtrl 6 (by decide) = 2 * bankSz w ∧
  getCtrl 9 (by decide) = qFuel₂ ∧
  match o.2 with
  | .done b snap₂ =>
      getCtrl 2 (by decide) = 0 ∧
      getCtrl 3 (by decide) = (if b then 1 else 0) ∧
      (∀ i : Fin R.r, getR2 i = snap₂.data.regs i) ∧
      (∀ u < bankSz w, mem (2 * bankSz w + u) = snap₂.data.mem u) ∧
      RAMDataFits w snap₂.data ∧
      (∃ tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvDone tRem qPRem wPRem snap₂)
  | .paused gq snap₂ c_A fuelA ptr len outR outLen k =>
      getCtrl 2 (by decide) = 1 ∧
      (∀ i : Fin R.r, getR2 i = snap₂.data.regs i) ∧
      (∀ u < bankSz w, mem (2 * bankSz w + u) = snap₂.data.mem u) ∧
      (∀ j : Fin r_A, getAdv j = c_A.data.regs j) ∧
      (∀ u < 2 * bankSz w, mem u = c_A.data.mem u) ∧
      getCtrl 10 (by decide) = c_A.data.regs outR ∧
      getCtrl 11 (by decide) = k ∧
      getCtrl 12 (by decide) = c_A.data.regs len ∧
      unpackWords w mem (flatSlot w slotWords 0) (c_A.data.regs len) = BitCodec.encode gq ∧
      RAMDataFits w snap₂.data ∧
      RAMDataFits w c_A.data ∧
      (∃ rem tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧
        InvPaused gq rem tRem qPRem wPRem snap₂ ∧
        FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem) ∧
      (∃ hk : k < (advQuerySitesAux 0 p_A).length,
        (advQuerySitesAux 0 p_A)[k] = (c_A.pc, ptr, len, outR, outLen)) ∧
      p_A[c_A.pc]? = some (.query ptr len outR outLen) ∧
      c_A.data.regs len = (BitCodec.encode gq).length ∧
      (BitCodec.encode gq).length ≤ n_A ∧
      c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A ∧
      c_A.queries + 1 ≤ Q_A ∧
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)),
        x < 2 * bankSz w)
  | .aborted =>
      getCtrl 2 (by decide) = 2

/-- Full `initP0` extending `flatModelBaseInitP0` with `ctxSlotAddr` holding `BitCodec.encode o.1`. -/
@[expose] def flatModelInitP0 {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w slotWords T_A Q_A Sp_A Q_P_tot n_A qFuel₂ : ℕ}
    {ans_A : G.Domain → ℕ}
    (p_A : RAMProgram r_A) (kindOf : G.Domain → Fin K)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (o : FlatModelCtx G r_A R.r)
    (mem : ℕ → ℕ) (regsA : Fin (flatRShift + r_A) → ℕ) : Prop :=
  ctxExtendedInitP0 w slotWords (fun o' => BitCodec.encode o'.1)
    (flatModelBaseInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
      (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
      p_A kindOf R hr₂ InvPaused InvDone)
    o mem regsA

theorem flatModelInitP0_pres {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w slotWords T_A Q_A Sp_A Q_P_tot n_A nAns_A qFuel₂ : ℕ}
    {ans_A : G.Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hSlotQA : wordsFor w (n_A + nAns_A + 1) ≤ slotWords)
    (p_A : RAMProgram r_A) (kindOf : G.Domain → Fin K)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (o : FlatModelCtx G r_A R.r)
    {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin (flatRShift + r_A) → ℕ}
    (hInit : flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
      (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
      p_A kindOf R hr₂ InvPaused InvDone o m₁ r₁)
    (hMem : ∀ addr, IsSavedMemBelow w slotWords 0 addr → m₂ addr = m₁ addr)
    (hRegs : r₂ = r₁) :
    flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
      (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
      p_A kindOf R hr₂ InvPaused InvDone o m₂ r₂ := by
  rcases hRegs with rfl
  refine ctxExtendedInitP0_pres (fun m₁' m₂' regsA hB4 hBase => ?_)
    (by rw [encode_prefixCtx_length]; exact hSlot768) m₁ m₂ r₂ hMem hInit
  rcases hBase with ⟨hBk, hF2, hBody⟩
  refine ⟨hBk, hF2, ?_⟩
  rcases o with ⟨ctx, mid⟩
  cases mid with
  | done b snap₂ =>
      rcases hBody with ⟨hP, hB, hR2, hM2, hFits, hInv⟩
      exact ⟨hP, hB, hR2, fun u hu => (hB4 _ (by omega)).trans (hM2 u hu), hFits, hInv⟩
  | paused gq snap₂ c_A fuelA ptr len outR outLen k =>
      rcases hBody with ⟨hP, hR2, hM2, hAdv, hM0, hSO, hSR, hSL, hUnp, hF2d, hFAd, hInv,
        hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe, hFitQ, hIcoQ⟩
      have hUnp' : unpackWords w m₂' (flatSlot w slotWords 0) (c_A.data.regs len) =
          BitCodec.encode gq := by
        rw [← hUnp]
        refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len) fun j hj => ?_
        have hS0End := flatSlot_end_le_four_bank G_geom (s := 0) (by decide)
        have hWL : wordsFor w (c_A.data.regs len) ≤ slotWords :=
          le_trans (wordsFor_mono w (by omega : c_A.data.regs len ≤ n_A + nAns_A + 1)) hSlotQA
        exact hB4 _ (by omega)
      exact ⟨hP, hR2, fun u hu => (hB4 _ (by omega)).trans (hM2 u hu), hAdv,
        fun u hu => (hB4 _ (by omega)).trans (hM0 u hu),
        hSO, hSR, hSL, hUnp', hF2d, hFAd, hInv, hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe,
        hFitQ, hIcoQ⟩
  | aborted => exact hBody

end ModelSpecAndCtx

/-! ## §2. Stage-1 Code Layout (`flatModelProlCode`), `ProgAllowed`, & Tight Bit Bound -/

section ModelStage1Code

/-- Exact PC-independent instruction count of `compileAdvUnit fAAdv ... p_A`. -/
@[expose] def advUnitLenF {r_A : ℕ} (p_A : RAMProgram r_A) : ℕ :=
  (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    0 0 0 0 p_A).length

theorem compileAdvUnit_length_eq_advUnitLenF {r_A : ℕ} (p_A : RAMProgram r_A)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) :
    (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length = advUnitLenF p_A := by
  unfold advUnitLenF compileAdvUnit
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length]
  congr 1
  exact binTreeAux_length_of_eq_len regRetIdx regTmp1 regSrcB _ _ _ _ _ _ _
    (by simp [advDispLeaves])

theorem advUnitLenF_le {r_A : ℕ} (p_A : RAMProgram r_A) :
    advUnitLenF p_A ≤ 15 * p_A.length + 2 := by
  have h1 := compileAdvUnit_length_le (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx
    regTmp1 regSrcB 0 0 0 0 p_A
  have hQ : (advQuerySitesAux 0 p_A).length ≤ p_A.length := by
    have hAux : ∀ pc₀ (xs : List (RAMInstr r_A)), (advQuerySitesAux pc₀ xs).length ≤ xs.length := by
      intro pc₀ xs; induction xs generalizing pc₀ with
      | nil => simp [advQuerySitesAux]
      | cons i rest ih => cases i <;> simp [advQuerySitesAux] <;> have := ih (pc₀ + 1) <;> omega
    exact hAux 0 p_A
  have hH : (advHaltSitesAux 0 p_A).length ≤ p_A.length := by
    have hAux : ∀ pc₀ (xs : List (RAMInstr r_A)), (advHaltSitesAux pc₀ xs).length ≤ xs.length := by
      intro pc₀ xs; induction xs generalizing pc₀ with
      | nil => simp [advHaltSitesAux]
      | cons i rest ih => cases i <;> simp [advHaltSitesAux] <;> have := ih (pc₀ + 1) <;> omega
    exact hAux 0 p_A
  unfold advUnitLenF; omega

/-- Fixed instruction count of `flatModelProlCode`. -/
@[expose] def flatModelProlLen {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R : TwoStageRAMTransducer) : ℕ :=
  (if saveTopSlot28 then 17 else 0) +
    relocCallUnit2ALen R.initP + advUnitLenF p_A +
    relocCallUnit2ALen R.handlePreP + relocCallUnit2ALen R.chDoneP + 305

/-- Return target of the single `MPrimGA` hub caller inside `flatModelProlCode`. -/
@[expose] def flatModelProlRetTargets {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R : TwoStageRAMTransducer) (basePC : ℕ) : List ℕ :=
  let preLen := if saveTopSlot28 then 17 else 0
  let primCallPC := basePC + preLen + 9 + relocCallUnit2ALen R.initP + advUnitLenF p_A + 56 +
    relocCallUnit2ALen R.handlePreP + 129 + relocCallUnit2ALen R.chDoneP + 35
  [primCallPC + 1 + 34]

/-- Stage-1 flat Bank-`0..3` prologue machine program (`A → R_pref`), using Banks `0, 2, 3`,
low `fA`, `1` `PrimHub` caller slot, Catch-C `outBits = []` early-abort handling, and leaving
Banks `4..11` completely zeroed. -/
@[expose] def flatModelProlCode {r_A : ℕ}
    (w slotWords inBitLen qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  let preLen := if saveTopSlot28 then 17 else 0
  let setupPC := basePC + preLen
  let loadInitPC := setupPC + 5
  let uInitPC := loadInitPC + 2
  let loadAdvPC := uInitPC + relocCallUnit2ALen R.initP
  let advBasePC := loadAdvPC + 2
  let advQBridgePC := advBasePC + advUnitLenF p_A
  let uPrePC := advQBridgePC + 56
  let preAbortChkPC := uPrePC + relocCallUnit2ALen R.handlePreP
  let preExitPC := preAbortChkPC + 1
  let advQRetPC := preExitPC + 64
  let advHaltPC := advQRetPC + 52
  let advFuelZeroPC := advHaltPC + 6
  let uCDPC := advHaltPC + 12
  let extractCtxPC := uCDPC + relocCallUnit2ALen R.chDoneP
  let jmpNextPC := extractCtxPC + 26
  let abortStage1PC := jmpNextPC + 1
  let primCallPC := abortStage1PC + 8
  let r2DispIdxPC := primCallPC + 69
  let advDispPC := advDispBasePC advBasePC p_A
  let initDispPC := relocCallDispPC2 uInitPC R.initP
  let preDispPC := relocCallDispPC2 uPrePC R.handlePreP
  let cdDispPC := relocCallDispPC2 uCDPC R.chDoneP
  flatProlPreCode w slotWords inBitLen basePC saveTopSlot28 ++
  [ .const fcBank2 (2 * bankSz w),
    .const fcFuel1P qFuel₁,
    .const fcFuel2P qFuel₂,
    .const fcPaused 0,
    .const fcR2SavePh 0 ] ++
  flatLoadEmptyCode (2 * bankSz w) ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uInitPC primCallPC loadAdvPC faultPC R.initP ++
  flatLoadEmptyCode 0 ++
  compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    advBasePC advQBridgePC advHaltPC faultPC p_A ++
  flatAdvQBridgeCode w slotWords (2 * bankSz w) 1 advQBridgePC advFuelZeroPC fcFuel1P fcR2SavePh ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uPrePC primCallPC preAbortChkPC faultPC R.handlePreP ++
  [ .branch (.eq regALen regZero) abortStage1PC ] ++
  flatPreExitCode w slotWords preExitPC extractCtxPC advQRetPC ++
  flatAdvQRetCode w slotWords advQRetPC advDispPC ++
  flatAdvHaltCode (2 * bankSz w) 2 advHaltPC fcBit2 fcR2SavePh ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uCDPC primCallPC extractCtxPC faultPC R.chDoneP ++
  flatExtractCtx768Code w slotWords extractCtxPC ++
  [ .jump nextPC ] ++
  zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768) abortStage1PC ++
  [ .const fcPaused 2,
    .jump nextPC,
    .const (regHubCaller hrChain) callerBase ] ++
  flatHybCallCode isCoin w afterDPC (primCallPC + 1) r2DispIdxPC ++
  idxTableCode fcR2SavePh regTmp1 0 [initDispPC, preDispPC, cdDispPC] faultPC

@[simp] theorem flatModelProlCode_length {r_A : ℕ}
    (w slotWords inBitLen qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ) :
    (flatModelProlCode w slotWords inBitLen qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
      p_A R hr₂ basePC nextPC afterDPC faultPC).length =
      flatModelProlLen saveTopSlot28 p_A R := by
  unfold flatModelProlCode flatModelProlLen
  simp only [List.length_append, List.length_cons, List.length_nil,
    flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length,
    compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length,
    flatAdvQRetCode_length, flatAdvHaltCode_length, flatExtractCtx768Code_length,
    zeroWordsCode_length, flatHybCallCode_length, idxTableCode_length]
  omega

theorem flatModelProlRetTargets_bounds {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R : TwoStageRAMTransducer) (basePC t : ℕ)
    (ht : t ∈ flatModelProlRetTargets saveTopSlot28 p_A R basePC) :
    basePC ≤ t ∧ t ≤ basePC + flatModelProlLen saveTopSlot28 p_A R := by
  simp only [flatModelProlRetTargets, List.mem_singleton] at ht
  subst ht; unfold flatModelProlLen; omega

private theorem callOff2_le_sum {r₀ : ℕ} (p : RAMProgram r₀) (t : ℕ) :
    callOff2 p t ≤ (p.map callInstrLen2).sum := by
  unfold callOff2
  have hApp : p.take t ++ p.drop t = p := List.take_append_drop t p
  have hSum : ((p.take t).map callInstrLen2).sum + ((p.drop t).map callInstrLen2).sum =
      (p.map callInstrLen2).sum := by
    rw [← List.sum_append, ← List.map_append, hApp]
  omega

theorem binTreeAux_progAllowed_bounded {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regRet regTmp regVal : Fin r) (hTmp : regOK regTmp = true) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      (∀ p ∈ leaves, regOK p.1 = true ∧ tgtOK p.2) →
      (∀ t, basePC ≤ t → t ≤ basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length → tgtOK t) →
      ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves)
  | _, _, _, [], _, _ => by simp [binTreeAux, ProgAllowed, InstrAllowed]
  | _, _, _, [(outR, retPC)], hL, _ => by
      obtain ⟨ho, hr⟩ := hL (outR, retPC) (by simp)
      simp [binTreeAux, ProgAllowed, InstrAllowed, ho, hr]
  | 0, _, _, _ :: _ :: _, _, _ => by simp [binTreeAux, ProgAllowed, InstrAllowed]
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, hL, hRange => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      let rightLeaves := leaves.drop m
      let leftLeaves := leaves.take m
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) rightLeaves
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC leftLeaves
      have hTot : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).length =
          2 + codeR.length + codeL.length := by
        change ([RAMInstr.const regTmp (idxBase + m),
            RAMInstr.branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL).length = _
        simp only [List.length_append, List.length_cons, List.length_nil]
      have hRange' : ∀ t, basePC ≤ t → t ≤ basePC + (2 + codeR.length + codeL.length) → tgtOK t := by
        intro t h1 h2; exact hRange t h1 (by rw [show (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC (l₁ :: l₂ :: rest)).length =
          2 + codeR.length + codeL.length from hTot]; exact h2)
      change ProgAllowed regOK tgtOK
        (([RAMInstr.const regTmp (idxBase + m),
          RAMInstr.branch (.lt regRet regTmp) leftPC] ++ codeR) ++ codeL)
      refine progAllowed_append (progAllowed_append ?_ ?_) ?_
      · simp [ProgAllowed, InstrAllowed, hTmp, hRange' leftPC (by dsimp [leftPC]; omega) (by dsimp [leftPC]; omega)]
      · exact binTreeAux_progAllowed_bounded regRet regTmp regVal hTmp fuel (idxBase + m) (basePC + 2) rightLeaves
          (fun p hp => hL p (List.mem_of_mem_drop hp))
          (fun t h1 h2 => hRange' t (by omega) (by change t ≤ basePC + 2 + codeR.length at h2; omega))
      · exact binTreeAux_progAllowed_bounded regRet regTmp regVal hTmp fuel idxBase leftPC leftLeaves
          (fun p hp => hL p (List.mem_of_mem_take hp))
          (fun t h1 h2 => hRange' t (by dsimp [leftPC] at h1; omega)
            (by change t ≤ leftPC + codeL.length at h2; dsimp [leftPC] at h2; omega))

/-- Bounded-target `ProgAllowed` theorem for `relocCallUnit2A`, matching `TopPrologue.hProgAllowed`
and `AdvSubWhere.hProgAllowed` (only requiring `tgtOK t` on `[basePC, basePC + relocCallUnit2ALen p]`). -/
theorem relocCallUnit2A_progAllowed_bounded {r₀ r_A : ℕ} {tgtOK : ℕ → Prop}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (hRegP : ∀ i : Fin r₀, isProtectedCapReg (regOf i) = false)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hQCall : tgtOK qCallPC) (hExit : tgtOK exitPC) (hFault : tgtOK faultPC)
    (hRange : ∀ t, basePC ≤ t → t ≤ basePC + relocCallUnit2ALen p → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p) := by
  have p10 : isProtectedCapReg (regAPtr   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p12 : isProtectedCapReg (regAOut   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p13 : isProtectedCapReg (regRetIdx (r_R := rChain) (r_A := r_A)) = false := rfl
  have p16 : isProtectedCapReg (regTmp1   (r_R := rChain) (r_A := r_A)) = false := rfl
  have hQShift : ∀ pc₁ pc₂ (xs : List (RAMInstr r₀)),
      (advQuerySitesAux pc₁ xs).length = (advQuerySitesAux pc₂ xs).length := by
    intro pc₁ pc₂ xs; induction xs generalizing pc₁ pc₂ with
    | nil => rfl
    | cons y rest ih => cases y <;> simp [advQuerySitesAux, ih (pc₁ + 1) (pc₂ + 1)]
  have hHShift : ∀ pc₁ pc₂ (xs : List (RAMInstr r₀)),
      (advHaltSitesAux pc₁ xs).length = (advHaltSitesAux pc₂ xs).length := by
    intro pc₁ pc₂ xs; induction xs generalizing pc₁ pc₂ with
    | nil => rfl
    | cons y rest ih => cases y <;> simp [advHaltSitesAux, ih (pc₁ + 1) (pc₂ + 1)]
  let qTot := (advQuerySitesAux 0 p).length
  let hTot := (advHaltSitesAux 0 p).length
  let qS := basePC + (p.map callInstrLen2).sum + 1
  let hS := qS + 11 * qTot
  let dispBase := hS + 5 * hTot
  have hDispLe : dispBase ≤ basePC + relocCallUnit2ALen p := by
    unfold relocCallUnit2ALen; dsimp [dispBase, hS, qS, qTot, hTot]; omega
  have hBody : ∀ (qO hO : ℕ) (xs : List (RAMInstr r₀)),
      qO + (advQuerySitesAux 0 xs).length ≤ qTot →
      hO + (advHaltSitesAux 0 xs).length ≤ hTot →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (compileCallBodyAux2A regOf bankReg basePC qS hS faultPC p qO hO xs) := by
    intro qO hO xs hqB hhB
    induction xs generalizing qO hO with
    | nil => simp [compileCallBodyAux2A, ProgAllowed, InstrAllowed, hFault]
    | cons instr rest ih =>
        have hqR := hQShift 1 0 rest; have hhR := hHShift 1 0 rest
        cases instr with
        | const d _ | copy d _ | bin _ d _ _ | rand d _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            exact progAllowed_append (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hRegP d]) (ih qO hO hqB hhB)
        | load d _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            exact progAllowed_append (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed, p16, hRegP d]) (ih qO hO hqB hhB)
        | store _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            exact progAllowed_append (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed, p16]) (ih qO hO hqB hhB)
        | jump t | branch _ t =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            have hT : tgtOK (if t < p.length then basePC + callOff2 p t else faultPC) := by
              split_ifs
              · have hc := callOff2_le_sum p t
                exact hRange _ (by omega) (by dsimp [dispBase, hS, qS] at hDispLe; omega)
              · exact hFault
            exact progAllowed_append (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hT]) (ih qO hO hqB hhB)
        | «macro» _ _ _ _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            exact progAllowed_append (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hFault]) (ih qO hO hqB hhB)
        | query _ _ _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, hqR, hhR] at hqB hhB
            have hT := hRange (qS + 11 * qO) (by dsimp [qS]; omega) (by dsimp [dispBase, hS, qS] at hDispLe; omega)
            exact progAllowed_append (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hT]) (ih (qO + 1) hO (by omega) hhB)
        | halt _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, hqR, hhR] at hqB hhB
            have hT := hRange (hS + 5 * hO) (by dsimp [hS, qS]; omega) (by dsimp [dispBase, hS, qS] at hDispLe; omega)
            exact progAllowed_append (by simp [compileCallInstr2A, ProgAllowed, InstrAllowed, hT]) (ih qO (hO + 1) hqB (by omega))
  have hQStubs : ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      basePC ≤ off → off + 11 * sites.length ≤ basePC + relocCallUnit2ALen p →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites) := by
    intro off k₀ sites hoff hEnd
    induction sites generalizing off k₀ with
    | nil => exact progAllowed_nil _ _
    | cons site rest ih =>
        simp only [List.length_cons] at hEnd
        refine progAllowed_append ?_ (ih (off + 11) (k₀ + 1) (by omega) (by omega))
        rcases site with ⟨_, ptr, len, outR, _⟩
        have t4 := hRange (off + 4) (by omega) (by omega)
        have t8 := hRange (off + 8) (by omega) (by omega)
        have t9 := hRange (off + 9) (by omega) (by omega)
        simp [compileCallQStubA, ProgAllowed, InstrAllowed, p10, p11, p12, p13, p16,
          t4, t8, t9, hQCall]
  have hHStubs : ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      basePC ≤ off → off + 5 * sites.length ≤ basePC + relocCallUnit2ALen p →
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (compileCallHStubsAuxA regOf bankBase exitPC off sites) := by
    intro off sites hoff hEnd
    induction sites generalizing off with
    | nil => exact progAllowed_nil _ _
    | cons site rest ih =>
        simp only [List.length_cons] at hEnd
        refine progAllowed_append ?_ (ih (off + 5) (by omega) (by omega))
        rcases site with ⟨_, ptr, len⟩
        have t4 := hRange (off + 4) (by omega) (by omega)
        simp [compileCallHStubA, ProgAllowed, InstrAllowed, p10, p11, t4, hExit]
  let leaves := FlatSessionPrologueCore.callDispLeaves2A regOf basePC p (advQuerySitesAux 0 p)
  have hEndBin : dispBase + (binTreeAux (regRet := regRetIdx (r_R := rChain) (r_A := r_A))
      regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p).length)
      0 dispBase leaves).length =
      basePC + relocCallUnit2ALen p := by
    have hUL := relocCallUnit2A_length regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p
    have h1 : (compileCallBodyAux2A regOf bankReg basePC qS hS faultPC p 0 0 p).length =
        (p.map callInstrLen2).sum + 1 := by
      have hAux : ∀ qO hO (xs : List (RAMInstr r₀)),
          (compileCallBodyAux2A regOf bankReg basePC qS hS faultPC p qO hO xs).length =
            (xs.map callInstrLen2).sum + 1 := by
        intro qO hO xs; induction xs generalizing qO hO with
        | nil => simp [compileCallBodyAux2A]
        | cons x rest ih =>
            cases x <;> simp [compileCallBodyAux2A, compileCallInstr2A, callInstrLen2, ih] <;> omega
      exact hAux 0 0 p
    have h2 : (compileCallQStubsAuxA regOf bankBase bankSize qCallPC qS 0 (advQuerySitesAux 0 p)).length =
        11 * (advQuerySitesAux 0 p).length := by
      have hAux : ∀ off k₀ (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
          (compileCallQStubsAuxA regOf bankBase bankSize qCallPC off k₀ sites).length = 11 * sites.length := by
        intro off k₀ sites; induction sites generalizing off k₀ with
        | nil => simp [compileCallQStubsAuxA]
        | cons s rest ih => rcases s with ⟨_, _, _, _, _⟩; simp [compileCallQStubsAuxA, compileCallQStubA, ih]; omega
      exact hAux qS 0 _
    have h3 : (compileCallHStubsAuxA regOf bankBase exitPC hS (advHaltSitesAux 0 p)).length =
        5 * (advHaltSitesAux 0 p).length := by
      have hAux : ∀ off (sites : List (ℕ × Fin r₀ × Fin r₀)),
          (compileCallHStubsAuxA regOf bankBase exitPC off sites).length = 5 * sites.length := by
        intro off sites; induction sites generalizing off with
        | nil => simp [compileCallHStubsAuxA]
        | cons s rest ih => rcases s with ⟨_, _, _⟩; simp [compileCallHStubsAuxA, compileCallHStubA, ih]; omega
      exact hAux hS _
    rw [← hUL]
    change dispBase + (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p).length)
        0 dispBase leaves).length =
      basePC + ((compileCallBodyAux2A regOf bankReg basePC qS hS faultPC p 0 0 p ++
        compileCallQStubsAuxA regOf bankBase bankSize qCallPC qS 0 (advQuerySitesAux 0 p) ++
        compileCallHStubsAuxA regOf bankBase exitPC hS (advHaltSitesAux 0 p)) ++
        binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p).length)
          0 dispBase leaves).length
    simp only [List.length_append]
    rw [h1, h2, h3]
    dsimp only [dispBase, hS, qS, qTot, hTot]
    omega
  change ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
    (((compileCallBodyAux2A regOf bankReg basePC qS hS faultPC p 0 0 p ++
      compileCallQStubsAuxA regOf bankBase bankSize qCallPC qS 0 (advQuerySitesAux 0 p)) ++
      compileCallHStubsAuxA regOf bankBase exitPC hS (advHaltSitesAux 0 p)) ++
      binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p).length)
        0 dispBase leaves)
  refine progAllowed_append
    (progAllowed_append
      (progAllowed_append
        (hBody 0 0 p (by dsimp [qTot]; omega) (by dsimp [hTot]; omega))
        (hQStubs _ 0 _ (by omega) (by dsimp [dispBase, hS, qS, qTot] at hDispLe; omega)))
      (hHStubs _ _ (by omega) (by dsimp [dispBase, hS, qS, hTot] at hDispLe; omega)))
    (binTreeAux_progAllowed_bounded regRetIdx regTmp1 regOutLen (by simp [p16]) _ 0 _ leaves
      (fun l hl => by
        rcases List.mem_map.1 hl with ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩
        have hc := callOff2_le_sum p (pc + 1)
        exact ⟨by simp [hRegP outLen],
          hRange _ (by dsimp only; omega) (by dsimp [dispBase, hS, qS] at hDispLe ⊢; omega)⟩)
      (fun t h1 h2 => hRange t (by dsimp [dispBase, hS, qS] at h1; omega) (by omega)))

private theorem relocCallUnit2A_progAllowed {r₀ r_A : ℕ} {tgtOK : ℕ → Prop}
    (regOf : Fin r₀ → Fin (linkRegs rChain r_A)) (bankReg : Fin (linkRegs rChain r_A))
    (hRegP : ∀ i : Fin r₀, isProtectedCapReg (regOf i) = false)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hQCall : tgtOK qCallPC) (hExit : tgtOK exitPC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (relocCallUnit2A regOf bankReg bankBase bankSize basePC qCallPC exitPC faultPC p) :=
  relocCallUnit2A_progAllowed_bounded regOf bankReg hRegP bankBase bankSize basePC qCallPC exitPC
    faultPC p hQCall hExit hFault (fun t ht _ => hGe t ht)

/-- Bounded-target `ProgAllowed` theorem for `compileAdvUnit`, requiring `tgtOK t` only on
`[advBasePC, advBasePC + (compileAdvUnit ...).length]`. -/
theorem compileAdvUnit_progAllowed_bounded {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A)
    (hEmb : ∀ j, regOK (embA j) = true)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true)
    (hO : regOK regAOut = true) (hR : regOK regRetIdx = true)
    (hTmp : regOK regTmp = true)
    (hQH : tgtOK qHandlerPC) (hHH : tgtOK hHandlerPC) (hFault : tgtOK faultPC)
    (hRange : ∀ t, advBasePC ≤ t →
      t ≤ advBasePC + (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A).length → tgtOK t) :
    ProgAllowed regOK tgtOK
      (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A) := by
  have hQShift : ∀ pc₁ pc₂ (xs : List (RAMInstr r_A)),
      (advQuerySitesAux pc₁ xs).length = (advQuerySitesAux pc₂ xs).length := by
    intro pc₁ pc₂ xs; induction xs generalizing pc₁ pc₂ with
    | nil => rfl
    | cons y rest ih => cases y <;> simp [advQuerySitesAux, ih (pc₁ + 1) (pc₂ + 1)]
  have hHShift : ∀ pc₁ pc₂ (xs : List (RAMInstr r_A)),
      (advHaltSitesAux pc₁ xs).length = (advHaltSitesAux pc₂ xs).length := by
    intro pc₁ pc₂ xs; induction xs generalizing pc₁ pc₂ with
    | nil => rfl
    | cons y rest ih => cases y <;> simp [advHaltSitesAux, ih (pc₁ + 1) (pc₂ + 1)]
  have hQLt : ∀ pc₀ (xs : List (RAMInstr r_A)) s, s ∈ advQuerySitesAux pc₀ xs → s.1 < pc₀ + xs.length := by
    intro pc₀ xs; induction xs generalizing pc₀ with
    | nil => intro _ h; simp [advQuerySitesAux] at h
    | cons y rest ih =>
        intro s hs; cases y <;> simp only [advQuerySitesAux, List.mem_cons] at hs
        case query =>
          rcases hs with rfl | h'
          · simp
          · have := ih (pc₀ + 1) s h'; simp; omega
        all_goals (have := ih (pc₀ + 1) s hs; simp; omega)
  let qSites := advQuerySitesAux 0 p_A
  let hSites := advHaltSitesAux 0 p_A
  let qS := advBasePC + p_A.length + 1
  let hS := qS + 5 * qSites.length
  let dispBase := hS + 3 * hSites.length
  let dispCode := binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase
    (advDispLeaves embA advBasePC qSites)
  have hTotLen : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length =
      p_A.length + 1 + 5 * qSites.length + 3 * hSites.length + dispCode.length := by
    unfold compileAdvUnit
    simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
      compileHaltStubs_length]
    rfl
  have hRange' : ∀ t, advBasePC ≤ t → t ≤ dispBase + dispCode.length → tgtOK t := fun t h1 h2 =>
    hRange t h1 (by rw [hTotLen]; dsimp [dispBase, hS, qS] at h2 ⊢; omega)
  have hBody : ∀ (qO hO : ℕ) (xs : List (RAMInstr r_A)),
      qO + (advQuerySitesAux 0 xs).length ≤ qSites.length →
      hO + (advHaltSitesAux 0 xs).length ≤ hSites.length →
      ProgAllowed regOK tgtOK (compileAdvBodyAux embA advBasePC qS hS faultPC p_A.length qO hO xs) := by
    intro qO hO xs hqB hhB
    induction xs generalizing qO hO with
    | nil => simp [compileAdvBodyAux, ProgAllowed, InstrAllowed, hFault]
    | cons instr rest ih =>
        have hqR := hQShift 1 0 rest
        have hhR := hHShift 1 0 rest
        cases instr with
        | const d _ | copy d _ | bin _ d _ _ | load d _ | rand d _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            exact progAllowed_cons.2 ⟨by simp [InstrAllowed, hEmb d], ih qO hO hqB hhB⟩
        | store _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            exact progAllowed_cons.2 ⟨by simp [InstrAllowed], ih qO hO hqB hhB⟩
        | jump t | branch _ t =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            refine progAllowed_cons.2 ⟨?_, ih qO hO hqB hhB⟩
            dsimp only [InstrAllowed]; split_ifs
            · exact hRange' (advBasePC + t) (by omega) (by dsimp [dispBase, hS, qS]; omega)
            · exact hFault
        | «macro» _ _ _ _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, hqR, hhR] at hqB hhB
            exact progAllowed_cons.2 ⟨by simp [InstrAllowed, hFault], ih qO hO hqB hhB⟩
        | query _ _ _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, hqR, hhR] at hqB hhB
            exact progAllowed_cons.2 ⟨by simp [InstrAllowed, hRange' (qS + 5 * qO) (by dsimp [qS]; omega)
              (by dsimp [dispBase, hS, qS]; omega)], ih (qO + 1) hO (by omega) hhB⟩
        | halt _ _ =>
            simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons, hqR, hhR] at hqB hhB
            exact progAllowed_cons.2 ⟨by simp [InstrAllowed, hRange' (hS + 3 * hO) (by dsimp [hS, qS]; omega)
              (by dsimp [dispBase, hS, qS]; omega)], ih qO (hO + 1) hqB (by omega)⟩
  have hQSt : ∀ k₀ (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      ProgAllowed regOK tgtOK (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites) := by
    intro k₀ sites; induction sites generalizing k₀ with
    | nil => exact progAllowed_nil _ _
    | cons site rest ih =>
        rcases site with ⟨_, _, _, _, _⟩
        exact progAllowed_append (by simp [compileQueryStub, ProgAllowed, InstrAllowed, hP, hL, hO, hR, hQH])
          (ih (k₀ + 1))
  have hHSt : ∀ (sites : List (ℕ × Fin r_A × Fin r_A)),
      ProgAllowed regOK tgtOK (compileHaltStubs embA regAPtr regALen hHandlerPC sites) := by
    intro sites; induction sites with
    | nil => exact progAllowed_nil _ _
    | cons site rest ih =>
        rcases site with ⟨_, _, _⟩
        exact progAllowed_append (by simp [compileHaltStub, ProgAllowed, InstrAllowed, hP, hL, hHH]) ih
  dsimp only [compileAdvUnit]
  refine progAllowed_append (progAllowed_append (progAllowed_append
    (hBody 0 0 p_A (by dsimp [qSites]; omega) (by dsimp [hSites]; omega))
    (hQSt 0 qSites))
    (hHSt hSites))
    (binTreeAux_progAllowed_bounded regRetIdx regTmp regVal hTmp _ 0 _ _
      (fun l hl => by
        simp only [advDispLeaves, List.mem_map] at hl
        rcases hl with ⟨⟨pc, ptr, len, outR, outLen⟩, hMem, rfl⟩
        have hPcLt := hQLt 0 p_A _ hMem
        exact ⟨hEmb outLen, hRange' (advBasePC + pc + 1) (by omega) (by dsimp [dispBase, hS, qS]; omega)⟩)
      (fun t h1 h2 => hRange' t (by omega)
        (by change t ≤ dispBase + dispCode.length at h2; exact h2)))

theorem flatModelProlCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords inBitLen qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hNext : tgtOK nextPC)
    (hAfter : ∀ off, off ≤ 447 → tgtOK (afterDPC + off))
    (hFault : tgtOK faultPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + flatModelProlLen saveTopSlot28 p_A R → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatModelProlCode w slotWords inBitLen qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
        p_A R hr₂ basePC nextPC afterDPC faultPC) := by
  let preLen := if saveTopSlot28 then 17 else 0
  let nInit := relocCallUnit2ALen R.initP
  let nAdv := advUnitLenF p_A
  let nPre := relocCallUnit2ALen R.handlePreP
  let nCD := relocCallUnit2ALen R.chDoneP
  have hLenU : ∀ t, basePC ≤ t → t ≤ basePC + preLen + nInit + nAdv + nPre + nCD + 305 → tgtOK t := fun t h1 h2 =>
    hIn t h1 (by unfold flatModelProlLen; exact Nat.le_trans h2 (by simp only [preLen, nInit, nAdv, nPre, nCD, Nat.add_assoc]; exact le_rfl))
  have hAdvDisp : basePC ≤ advDispBasePC (basePC + preLen + 5 + 2 + nInit + 2) p_A ∧
      advDispBasePC (basePC + preLen + 5 + 2 + nInit + 2) p_A ≤ basePC + preLen + 5 + 2 + nInit + 2 + nAdv := by
    have hL := compileAdvUnit_length_eq_advUnitLenF p_A (basePC + preLen + 5 + 2 + nInit + 2) 0 0 0
    unfold compileAdvUnit at hL
    simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length] at hL
    unfold advDispBasePC; change _ ∧ _ ≤ _ + advUnitLenF p_A; omega
  have hInitD := relocCallDispPC2_boundsA (basePC + preLen + 5 + 2) R.initP
  have hPreD := relocCallDispPC2_boundsA (basePC + preLen + 5 + 2 + nInit + 2 + nAdv + 56) R.handlePreP
  have hCDD := relocCallDispPC2_boundsA (basePC + preLen + 5 + 2 + nInit + 2 + nAdv + 56 + nPre + 1 + 64 + 52 + 12) R.chDoneP
  have pHC : isProtectedCapReg (regHubCaller (r_A := flatRShift + r_A) hrChain) = false := by
    simp [regHubCaller, not_isProtectedCapReg_fR]
  have mkU : ∀ uPC qPC ePC (p₀ : RAMProgram R.r), basePC ≤ uPC →
      uPC + relocCallUnit2ALen p₀ ≤ basePC + preLen + nInit + nAdv + nPre + nCD + 305 →
      tgtOK qPC → tgtOK ePC →
      ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
        (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC qPC ePC faultPC p₀) :=
    fun uPC qPC ePC p₀ h1 h2 hQ hE =>
      relocCallUnit2A_progAllowed_bounded (embFlatR2 hr₂) fcBank2 (fun i => not_isProtectedCapReg_embFlatR2 hr₂ i)
        (2 * bankSz w) (bankSz w) uPC qPC ePC faultPC p₀ hQ hE hFault (fun t ht1 ht2 => hLenU t (by omega) (by omega))
  unfold flatModelProlCode; dsimp only
  repeat' (with_reducible apply progAllowed_append)
  · exact flatProlPreCode_progAllowed w slotWords inBitLen basePC saveTopSlot28 (fun t h1 h2 => hLenU t h1 (by omega))
  · simp [ProgAllowed, InstrAllowed, fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, not_isProtectedCapReg_flatCtrl]
  · exact flatLoadEmptyCode_progAllowed (2 * bankSz w)
  · exact mkU _ _ _ R.initP (by omega) (by omega) (hLenU _ (by omega) (by omega)) (hLenU _ (by omega) (by omega))
  · exact flatLoadEmptyCode_progAllowed 0
  · exact compileAdvUnit_progAllowed_bounded _ _ _ _ _ _ _ _ _ _ faultPC p_A
      (fun _ => by simp [fAAdv, fAShift, not_isProtectedCapReg_fA]) rfl rfl rfl rfl rfl
      (hLenU _ (by omega) (by omega)) (hLenU _ (by omega) (by omega)) hFault
      (fun t h1 h2 => hLenU t (by omega) (by rw [compileAdvUnit_length_eq_advUnitLenF] at h2; omega))
  · exact flatAdvQBridgeCode_progAllowed w slotWords (2 * bankSz w) 1 _ _ fcFuel1P fcR2SavePh
      (not_isProtectedCapReg_flatCtrl _ _) (not_isProtectedCapReg_flatCtrl _ _)
      (hLenU _ (by omega) (by omega)) (fun t h1 h2 => hLenU t (by omega) (by omega))
  · exact mkU _ _ _ R.handlePreP (by omega) (by omega) (hLenU _ (by omega) (by omega)) (hLenU _ (by omega) (by omega))
  · simp only [ProgAllowed, InstrAllowed, List.mem_singleton, forall_eq]; refine hLenU _ ?_ ?_ <;> omega
  · exact flatPreExitCode_progAllowed w slotWords _ _ _ (hLenU _ (by omega) (by omega))
      (hLenU _ (by omega) (by omega)) (fun t h1 h2 => hLenU t (by omega) (by omega))
  · exact flatAdvQRetCode_progAllowed w slotWords _ _ (hLenU _ (by exact hAdvDisp.1) (by exact le_trans hAdvDisp.2 (by omega)))
      (fun t h1 h2 => hLenU t (by omega) (by omega))
  · exact flatAdvHaltCode_progAllowed (2 * bankSz w) 2 _ fcBit2 fcR2SavePh
      (not_isProtectedCapReg_flatCtrl _ _) (not_isProtectedCapReg_flatCtrl _ _)
      (fun t h1 h2 => hLenU t (by omega) (by omega))
  · exact mkU _ _ _ R.chDoneP (by omega) (by omega) (hLenU _ (by omega) (by omega)) (hLenU _ (by omega) (by omega))
  · exact flatExtractCtx768Code_progAllowed w slotWords _ (fun t h1 h2 => hLenU t (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, hNext]
  · exact zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768) _
      rfl rfl (hLenU _ (by omega) (by omega)) (hLenU _ (by omega) (by omega))
  · simp [ProgAllowed, InstrAllowed, fcPaused, not_isProtectedCapReg_flatCtrl, hNext, pHC]
  · exact flatHybCallCode_progAllowed isCoin w afterDPC _ _ (hAfter 45 (by decide))
      (hLenU _ (by omega) (by omega)) (fun t h1 h2 => hLenU t (by omega) (by omega))
  · exact idxTableCode_progAllowed fcR2SavePh regTmp1 rfl hFault 0 _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      dsimp only [preLen, nInit, nAdv, nPre, nCD] at hInitD hPreD hCDD hLenU
      rcases ht with rfl | rfl | rfl <;> (refine hLenU _ ?_ ?_ <;> omega)

theorem flatModelProlCode_instrBits_le {r_A w slotWords inBitLen qFuel₁ qFuel₂ callerBase : ℕ}
    (G_geom : BankGeom w slotWords) (saveTopSlot28 isCoin : Bool)
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hNw : 1 + wordsFor w inBitLen < immCapC)
    (hF1 : qFuel₁ < immCapC) (hF2 : qFuel₂ < immCapC) (hCB : callerBase < immCapC)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hEnd : basePC + flatModelProlLen saveTopSlot28 p_A R + 10 < immCapC)
    (hNext : nextPC < immCapC) (hAfter : afterDPC + 460 < immCapC) (hFault : faultPC < immCapC) :
    ((flatModelProlCode w slotWords inBitLen qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
      p_A R hr₂ basePC nextPC afterDPC faultPC).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum +
        relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handlePreP + relocPhaseBitsTight R.chDoneP +
        165000 := by
  have hImm198 : immCapC < 2 ^ 198 := by unfold immCapC; decide
  have hB0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hB1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have hB2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have hBank2 : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hBankSz : bankSz w < immCapC := by simpa using G_geom.bank_lt_immCap (k := 1) (by decide)
  have hCtxEndLt : ctxSlotAddr w slotWords + wordsFor w 768 < immCapC := by
    have h15 : 15 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
    have hSf := G_geom.hSlot_fit; unfold ctxSlotAddr slotBase; omega
  have hLenDef : flatModelProlLen saveTopSlot28 p_A R =
      (if saveTopSlot28 then 17 else 0) + relocCallUnit2ALen R.initP + advUnitLenF p_A +
      relocCallUnit2ALen R.handlePreP + relocCallUnit2ALen R.chDoneP + 305 := rfl
  rw [hLenDef] at hEnd
  have hAdvDispLt : advDispBasePC
      (basePC + (if saveTopSlot28 then 17 else 0) + 5 + 2 + relocCallUnit2ALen R.initP + 2) p_A < immCapC := by
    have hL := compileAdvUnit_length_eq_advUnitLenF p_A
      (basePC + (if saveTopSlot28 then 17 else 0) + 5 + 2 + relocCallUnit2ALen R.initP + 2) 0 0 0
    unfold compileAdvUnit at hL
    simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length] at hL
    unfold advDispBasePC; omega
  have hInitD := relocCallDispPC2_boundsA (basePC + (if saveTopSlot28 then 17 else 0) + 5 + 2) R.initP
  have hPreD := relocCallDispPC2_boundsA
    (basePC + (if saveTopSlot28 then 17 else 0) + 5 + 2 + relocCallUnit2ALen R.initP + 2 + advUnitLenF p_A + 56) R.handlePreP
  have hCDD := relocCallDispPC2_boundsA
    (basePC + (if saveTopSlot28 then 17 else 0) + 5 + 2 + relocCallUnit2ALen R.initP + 2 + advUnitLenF p_A + 56 +
      relocCallUnit2ALen R.handlePreP + 1 + 64 + 52 + 12) R.chDoneP
  have hApp : ∀ {p q : RAMProgram (linkRegs rChain (flatRShift + r_A))} {a b : ℕ},
      (p.map ramInstrBits).sum ≤ a → (q.map ramInstrBits).sum ≤ b → ((p ++ q).map ramInstrBits).sum ≤ a + b :=
    fun hp hq => by rw [List.map_append, List.sum_append]; exact Nat.add_le_add hp hq
  have hSm : ∀ {q : RAMProgram (linkRegs rChain (flatRShift + r_A))} {n : ℕ},
      ProgSmallC q → q.length ≤ n → (q.map ramInstrBits).sum ≤ 500 * n :=
    fun hq hn => le_trans (ramInstrBits_sum_le_of_progSmallC hq) (Nat.mul_le_mul_left 500 hn)
  have mkU : ∀ uPC qPC ePC (p₀ : RAMProgram R.r), uPC + relocCallUnit2ALen p₀ < immCapC →
      qPC < immCapC → ePC < immCapC →
      ((relocCallUnit2A (embFlatR2 (r_A := r_A) hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC qPC ePC faultPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p₀ :=
    fun uPC qPC ePC p₀ h1 h2 h3 =>
      relocCallUnit2A_instrSum_le_sites_immCapC (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC qPC ePC faultPC p₀
        (fun i => regSmall_embFlatR2 hr₂ i) (regSmall_flatCtrl _ _) hBank2 hBankSz h1 h2 h3 hFault
  unfold flatModelProlCode; dsimp only
  refine le_trans (?_ : _ ≤
    500 * (if saveTopSlot28 then 17 else 0) + 500 * 5 + 500 * 2 + relocPhaseBitsTight R.initP + 500 * 2 +
    (512 * (p_A.map ramInstrBits).sum + 456) + 500 * 56 + relocPhaseBitsTight R.handlePreP + 500 * 1 + 500 * 64 +
    500 * 52 + 500 * 12 + relocPhaseBitsTight R.chDoneP + 500 * 26 + 500 * 1 + 500 * 6 + 500 * 3 + 500 * 68 + 500 * 7)
    (by split_ifs <;> omega)
  repeat' (with_reducible apply hApp)
  · exact hSm (flatProlPreCode_progSmallC G_geom saveTopSlot28 hNw (by omega)) (by rw [flatProlPreCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, hBank2, hF1, hF2, hB0]) le_rfl
  · exact hSm (flatLoadEmptyCode_progSmallC hBank2) (by rw [flatLoadEmptyCode_length])
  · exact mkU _ _ _ R.initP (by omega) (by omega) (by omega)
  · exact hSm (flatLoadEmptyCode_progSmallC hB0) (by rw [flatLoadEmptyCode_length])
  · exact compileAdvUnit_instrSum_le_shifted flatRShift_off_lt _ _ _ _ p_A
      (by
        change _ + (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          _ _ _ _ p_A).length < 2 ^ 198
        rw [compileAdvUnit_length_eq_advUnitLenF]; omega)
      (by omega) (by omega) (by omega)
  · exact hSm (flatAdvQBridgeCode_progSmallC G_geom fcFuel1P fcR2SavePh (regSmall_flatCtrl _ _) (regSmall_flatCtrl _ _) hBank2 hB1 (by omega) (by omega))
      (by rw [flatAdvQBridgeCode_length])
  · exact mkU _ _ _ R.handlePreP (by omega) (by omega) (by omega)
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys]; omega) le_rfl
  · exact hSm (flatPreExitCode_progSmallC G_geom (by omega) (by omega) (by omega)) (by rw [flatPreExitCode_length])
  · exact hSm (flatAdvQRetCode_progSmallC G_geom hAdvDispLt (by omega)) (by rw [flatAdvQRetCode_length])
  · exact hSm (flatAdvHaltCode_progSmallC fcBit2 fcR2SavePh (regSmall_flatCtrl _ _) (regSmall_flatCtrl _ _) hBank2 hB2 (by omega))
      (by rw [flatAdvHaltCode_length])
  · exact mkU _ _ _ R.chDoneP (by omega) (by omega) (by omega)
  · exact hSm (flatExtractCtx768Code_progSmallC G_geom (by omega)) (by rw [flatExtractCtx768Code_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, hNext]) le_rfl
  · exact hSm (zeroWordsCode_progSmallC regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768) _
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _) hCtxEndLt (by omega)) (by rw [zeroWordsCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, fcPaused, regSmall_flatCtrl, regSmall_fR_chain, regHubCaller, hB2, hNext, hCB]) le_rfl
  · exact hSm (flatHybCallCode_progSmallC G_geom isCoin (by omega) (by omega) (by omega)) (by rw [flatHybCallCode_length])
  · exact hSm (idxTableCode_progSmallC fcR2SavePh regTmp1 (regSmall_flatCtrl _ _) (regSmall_sys _) 0 _ faultPC
      (by simp; unfold immCapC; decide) hFault fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> omega)
      (by rw [idxTableCode_length]; rfl)

end ModelStage1Code

/-! ## §3. Stage-1 Semantics, Execution (`flatModelProl_exec`), & `TopPrologue` Builders -/

section ModelStage1Exec

/-- Embed a Stage-1 computation over `MPrimGA ℓ Pt + SessGA ℓ` into `unifSpec + spec_out`
by translating `.inr (.inl pq)` via `liftMP` and returning `dflt` on unreachable `SessGA` queries. -/
@[expose] def flatLiftStage1ToOut {Pt : Type} {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    {α : Type} (dflt : α) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α →
    OracleComp (unifSpec + spec_out) α :=
  OracleComp.construct
    (C := fun _ => OracleComp (unifSpec + spec_out) α)
    (fun a => pure a)
    (fun q _ rec =>
      match q with
      | .inl u => liftM (OracleSpec.query (spec := unifSpec + spec_out) (.inl u)) >>= rec
      | .inr (.inl pq) => liftMP pq >>= rec
      | .inr (.inr _) => pure dflt)

theorem flatLiftStage1ToOut_pure {Pt : Type} {ℓ : ℕ} {ιOut : Type} {spec_out : OracleSpec ιOut}
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    {α : Type} (dflt a : α) :
    flatLiftStage1ToOut liftMP dflt (pure a) = pure a := rfl

theorem flatLiftStage1ToOut_eq_foldSub {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq,
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) =
        Subtype.val <$> HE.simMPrim pq)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α β : Type} (dflt : α)
    (K : α → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (flatLiftStage1ToOut liftMP dflt X) >>= K) =
      foldSub HE.simMPrim (fun _ _ _ => K dflt) (fun a _ => K a)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) () := by
  induction X using OracleComp.inductionOn with
  | pure a => simp [flatLiftStage1ToOut, foldSub_pure]
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · change (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            ((OracleSpec.query (spec := unifSpec + spec_out) (.inl u) :
              OracleComp (unifSpec + spec_out) (Fin (u + 1))) >>=
              fun v => flatLiftStage1ToOut liftMP dflt (mx v)) >>= K) =
          foldSub HE.simMPrim (fun _ _ _ => K dflt) (fun a _ => K a)
            ((OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (.inl u) :
              OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (Fin (u + 1))) >>=
              fun v => simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (mx v)) ()
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_assoc, foldSub_bind]
        change ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
              OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>=
              fun v => simulateQ (restrictAnsAt (spec := spec_out) ansOut)
                (flatLiftStage1ToOut liftMP dflt (mx v)) >>= K) =
            ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
              OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (u + 1))) >>=
              fun v => foldSub HE.simMPrim (fun _ _ _ => K dflt) (fun a _ => K a)
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                  (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (mx v)) ())
        exact bind_congr fun v => ih v
      · change (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (liftMP pq >>= fun v => flatLiftStage1ToOut liftMP dflt (mx v)) >>= K) =
          foldSub HE.simMPrim (fun _ _ _ => K dflt) (fun a _ => K a)
            ((OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (.inr (.inl pq)) :
              OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) _) >>=
              fun ans => simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (mx ans.1)) ()
        rw [simulateQ_bind, hLiftRes pq, bind_assoc, map_eq_bind_pure_comp, bind_assoc]
        change (HE.simMPrim pq >>= fun ans =>
            simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (flatLiftStage1ToOut liftMP dflt (mx ans.1)) >>= K) =
          (HE.simMPrim pq >>= fun ans =>
            foldSub HE.simMPrim (fun _ _ _ => K dflt) (fun a _ => K a)
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (mx ans.1)) ())
        exact bind_congr fun ans => ih ans.1
      · change (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (pure dflt) >>= K) = K dflt
        simp [simulateQ_pure]

/-- Every element in `advQuerySitesAux pc₀ xs` has PC `≥ pc₀`. -/
private theorem advQuerySitesAux_pc_ge {r_A : ℕ} :
    ∀ (pc₀ : ℕ) (xs : List (RAMInstr r_A)) (s), s ∈ advQuerySitesAux pc₀ xs → pc₀ ≤ s.1
  | _, [], _, h => by simp [advQuerySitesAux] at h
  | pc₀, instr :: rest, s, h => by
      cases instr with
      | query p l o ol =>
          simp only [advQuerySitesAux, List.mem_cons] at h
          rcases h with rfl | h'
          · exact le_rfl
          · exact Nat.le_trans (Nat.le_succ pc₀) (advQuerySitesAux_pc_ge (pc₀ + 1) rest s h')
      | _ =>
          simp only [advQuerySitesAux] at h
          exact Nat.le_trans (Nat.le_succ pc₀) (advQuerySitesAux_pc_ge (pc₀ + 1) rest s h)

/-- Because PCs in `advQuerySitesAux` are strictly increasing, `findIdx` recovers the exact site index `k`. -/
theorem advQuerySitesAux_findIdx_eq {r_A : ℕ} :
    ∀ (pc₀ : ℕ) (xs : List (RAMInstr r_A)) (k : ℕ) (hk : k < (advQuerySitesAux pc₀ xs).length)
      (pc : ℕ) (ptr len outR outLen : Fin r_A),
      (advQuerySitesAux pc₀ xs)[k]'hk = (pc, ptr, len, outR, outLen) →
      (advQuerySitesAux pc₀ xs).findIdx (fun s => s.1 == pc) = k
  | _, [], k, hk, _, _, _, _, _, _ => by simp [advQuerySitesAux] at hk
  | pc₀, instr :: rest, k, hk, pc, ptr, len, outR, outLen, hAt => by
      cases instr with
      | query p l o ol =>
          cases k with
          | zero =>
              simp only [advQuerySitesAux, List.getElem_cons_zero, Prod.mk.injEq] at hAt
              rcases hAt with ⟨rfl, _⟩
              simp [advQuerySitesAux, List.findIdx_cons]
          | succ k' =>
              simp only [advQuerySitesAux, List.getElem_cons_succ] at hAt
              have hk' : k' < (advQuerySitesAux (pc₀ + 1) rest).length := by
                simp only [advQuerySitesAux, List.length_cons] at hk; omega
              have hMem : (pc, ptr, len, outR, outLen) ∈ advQuerySitesAux (pc₀ + 1) rest := by
                rw [← hAt]; exact List.getElem_mem hk'
              have hGe := advQuerySitesAux_pc_ge (pc₀ + 1) rest _ hMem
              have hNe : (pc₀ == pc) = false := beq_false_of_ne (by omega)
              simp only [advQuerySitesAux, List.findIdx_cons, hNe, Bool.false_eq_true, ↓reduceIte]
              exact congrArg (· + 1) (advQuerySitesAux_findIdx_eq (pc₀ + 1) rest k' hk' pc ptr len outR outLen hAt)
      | _ =>
          simp only [advQuerySitesAux] at hk hAt ⊢
          exact advQuerySitesAux_findIdx_eq (pc₀ + 1) rest k hk pc ptr len outR outLen hAt

/-- Concrete Stage-1 adversary-handling loop over `MPrimGA ℓ Pt + SessGA ℓ` returning `FlatModelCtx`. -/
@[expose] def flatModelStage1Loop {ιG : Type} {G : OracleSpec ιG}
    {ℓ r_A : ℕ} {Pt : Type}
    [BitCodec Pt] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w T_A : ℕ) (p_A : RAMProgram r_A)
    (R : TwoStageRAMTransducer) (tPre : G.Domain → ℕ)
    (decR : (gq : G.Domain) → List Bool → G.Range gq) (dfltCtx : PrefixCtx) :
    ℕ → RAMCfg r_A → ℕ → RAMSnapshot R.r →
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatModelCtx G r_A R.r)
  | 0, _, _, _ => pure (flatModelDfltCtx G r_A R.r dfltCtx)
  | fuelA + 1, c_A, qFuel, snap =>
      match p_A[c_A.pc]? with
      | some (.query ptr len outR outLen) =>
          if c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A then
            if Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) then
              match BitCodec.decode (α := G.Domain)
                  (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with
              | some (gq, _) =>
                  match qFuel with
                  | 0 => do
                      let (chBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                        R.chDoneP R.tCD snap [false]
                      pure (decodeOrDefault dfltCtx chBits, .done false snap')
                  | qFuel' + 1 => do
                      let (outBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                        R.handlePreP (tPre gq) snap (BitCodec.encode gq)
                      match outBits with
                      | true :: chBits =>
                          let k := (advQuerySitesAux 0 p_A).findIdx (fun s => s.1 == c_A.pc)
                          pure (decodeOrDefault dfltCtx chBits,
                            .paused gq snap' c_A fuelA ptr len outR outLen k)
                      | false :: respBits =>
                          let ans := decR gq respBits
                          let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
                          let ws := packBits w bits
                          let c_A' : RAMCfg r_A :=
                            { pc := c_A.pc + 1
                              data := ⟨Function.update c_A.data.regs outLen bits.length,
                                       writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
                              time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
                              queries := c_A.queries + 1
                              touched := c_A.touched ∪
                                Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                                Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
                          if Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) then
                            if c_A'.time ≤ T_A then
                              flatModelStage1Loop w T_A p_A R tPre decR dfltCtx fuelA c_A' qFuel' snap'
                            else do
                              let (chBits, snap'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                                R.chDoneP R.tCD snap' [false]
                              pure (decodeOrDefault dfltCtx chBits, .done false snap'')
                          else do
                            let (chBits, snap'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                              R.chDoneP R.tCD snap' [false]
                            pure (decodeOrDefault dfltCtx chBits, .done false snap'')
                      | [] => pure (zeroPrefixCtx, .aborted)
              | none => pure (flatModelDfltCtx G r_A R.r dfltCtx)
            else pure (flatModelDfltCtx G r_A R.r dfltCtx)
          else pure (flatModelDfltCtx G r_A R.r dfltCtx)
      | _ => do
          match ← ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A with
          | .next c_A' =>
              flatModelStage1Loop w T_A p_A R tPre decR dfltCtx fuelA c_A' qFuel snap
          | .halt outBits _ =>
              let b := decodeOrDefault false outBits
              let (chBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R.chDoneP R.tCD snap [b]
              pure (decodeOrDefault dfltCtx chBits, .done b snap')
          | .fault => pure (flatModelDfltCtx G r_A R.r dfltCtx)

/-- Raw Stage-1 computation over `MPrimGA ℓ Pt + SessGA ℓ` returning `FlatModelCtx`. -/
@[expose] def flatModelStage1Raw {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {ℓ r_A : ℕ} {Pt : Type}
    [BitCodec Pt] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w T_A qFuel₁ : ℕ) (p_A : RAMProgram r_A)
    (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatModelCtx G r_A R.r) := do
  let (_, snap₀) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
    R.initP R.tInit (RAMSnapshot.empty R.r) []
  match ramLoad w (RAMSnapshot.empty r_A) [] with
  | some c_A0 =>
      flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx
        T_A c_A0 qFuel₁ snap₀
  | none => pure (flatModelDfltCtx G r_A R.r dfltCtx)

/-- Lifted Stage-1 computation for `TopPrologue.comp`. -/
@[expose] def flatModelStage1Comp {ιG ιT ιOut : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    {spec_out : OracleSpec ιOut} {ℓ r_A : ℕ} {Pt : Type}
    [BitCodec Pt] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (w T_A qFuel₁ : ℕ) (p_A : RAMProgram r_A)
    (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    OracleComp (unifSpec + spec_out) (FlatModelCtx G r_A R.r) :=
  flatLiftStage1ToOut liftMP (flatModelDfltCtx G r_A R.r dfltCtx)
    (flatModelStage1Raw w T_A qFuel₁ p_A R ws dfltCtx)

theorem flatModelDispR_ge_init (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ flatModelDispR R := le_max_left _ _
theorem flatModelDispR_ge_pre (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.handlePreP).length ≤ flatModelDispR R :=
  le_trans (le_max_left _ _) (le_max_right _ _)
theorem flatModelDispR_ge_cd (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.chDoneP).length ≤ flatModelDispR R :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
theorem flatModelDispR_ge_res (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.resumeP).length ≤ flatModelDispR R :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
theorem flatModelDispR_ge_post (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.handlePostP).length ≤ flatModelDispR R :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
theorem flatModelDispR_ge_fin (R : TwoStageRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ flatModelDispR R :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

theorem decode_inl_of_flatR2QBufOK_false {ℓ n_sess rawLen : ℕ} {Pt : Type} [BitCodec Pt]
    {qPredSess : (SessGA ℓ).Domain → Prop} {bs rem : List Bool}
    {q : (MPrimGA ℓ Pt + SessGA ℓ).Domain}
    (hLaw : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hOK : flatR2QBufOK Pt ℓ n_sess qPredSess false rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain) bs = some (q, rem)) :
    ∃ pq : (MPrimGA ℓ Pt).Domain, q = .inl pq ∧ bs = BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain) := by
  rcases hOK with ⟨pq, rfl⟩ | ⟨hF, _⟩
  · have hD : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
        (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)) = some (.inl pq, []) := by
      change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
        (fun p => ((Sum.inl p.1 : (MPrimGA ℓ Pt + SessGA ℓ).Domain), p.2)) =
        some ((Sum.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain), [])
      rw [show BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq) = some (pq, []) by
        simpa using hLaw pq []]
      rfl
    rw [hD] at hDec
    injection hDec with hP
    exact ⟨pq, (Prod.mk.inj hP).1.symm, rfl⟩
  · exact Bool.noConfusion hF

theorem ramRunHaltsFlat_with_dataFits {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      RAMDataFits w c.data →
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP qG wP c →
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK
        (fun o sn t qP' qG' wP' => post o sn t qP' qG' wP' ∧ RAMDataFits w sn.data)
        fuel qP qG wP c
  | 0, _, _, _, _, _, h => False.elim h
  | _ + 1, _, _, _, _, hF, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' =>
            exact ramRunHaltsFlat_with_dataFits
              (ramDataFits_of_stepWithin_next_fl hF (supportAnsAt_subset_support _ _ hmem)) h
        | halt out c' =>
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
              ramDataFits_of_stepWithin_halt_fl hF (supportAnsAt_subset_support _ _ hmem)⟩⟩

/-- Prim-call dispatch layout for Bank-2 `R₂` phases shared by Model (`hasOwner = false`)
and CLI (`hasOwner = true`). -/
structure FlatR2PrimLayout {r_A : ℕ} (isCoin : Bool) (w dPC : ℕ) (mode : CapMode)
    (callerBase : ℕ) (dispPCs : List ℕ) (faultPC : ℕ)
    (p : RAMProgram (linkRegs rChain (flatRShift + r_A))) where
  hasOwner : Bool
  entryPC : ℕ
  primCallPC : ℕ
  hybRetPC : ℕ
  r2DispIdxPC : ℕ
  r1DispIdxPC : ℕ
  hPrimEq : if hasOwner then primCallPC = entryPC + 1 else primCallPC = entryPC
  hHybEq : if hasOwner then hybRetPC = primCallPC + 69 else hybRetPC = r2DispIdxPC
  hR2DispEq : if hasOwner then r2DispIdxPC = hybRetPC + 1 else True
  hProgSetC : ProgAt p entryPC
    (if hasOwner then [.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase]
     else [.const (regHubCaller hrChain) callerBase])
  hProgHyb : ProgAt p (primCallPC + 1)
    (flatHybCallCode isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC)
  hProgBr : if hasOwner then p[hybRetPC]? = some (.branch (.eq fcHybOwner regZero) r1DispIdxPC) else True
  hProgIdx : ProgAt p r2DispIdxPC (idxTableCode fcR2SavePh regTmp1 0 dispPCs faultPC)

@[expose] def FlatR2PrimLayout.ofModel {r_A : ℕ} {isCoin : Bool} {w dPC : ℕ} {mode : CapMode}
    {callerBase : ℕ} {dispPCs : List ℕ} {faultPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (primCallPC r2DispIdxPC : ℕ)
    (hProgPrim : ProgAt p primCallPC
      ([.const (regHubCaller hrChain) callerBase] ++
        flatHybCallCode isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) r2DispIdxPC))
    (hProgIdx : ProgAt p r2DispIdxPC (idxTableCode fcR2SavePh regTmp1 0 dispPCs faultPC)) :
    FlatR2PrimLayout isCoin w dPC mode callerBase dispPCs faultPC p :=
  let hSplit := ProgAt.split_append hProgPrim
  { hasOwner := false, entryPC := primCallPC, primCallPC := primCallPC,
    hybRetPC := r2DispIdxPC, r2DispIdxPC := r2DispIdxPC, r1DispIdxPC := 0,
    hPrimEq := rfl, hHybEq := rfl, hR2DispEq := trivial,
    hProgSetC := hSplit.1, hProgHyb := by simpa using hSplit.2,
    hProgBr := trivial, hProgIdx := hProgIdx }

@[expose] def FlatR2PrimLayout.ofCli {r_A : ℕ} {isCoin : Bool} {w dPC : ℕ} {mode : CapMode}
    {callerBase : ℕ} {dispPCs : List ℕ} {faultPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC : ℕ)
    (hPrimEq : primCallPC = r2PrimCallPC + 1)
    (hHybEq : hybRetPC = primCallPC + 69)
    (hR2DispEq : r2DispIdxPC = hybRetPC + 1)
    (hProgPrim : ProgAt p r2PrimCallPC
      ([.const fcHybOwner 1, .const (regHubCaller hrChain) callerBase] ++
        flatHybCallCode isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC ++
        [.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
        idxTableCode fcR2SavePh regTmp1 0 dispPCs faultPC)) :
    FlatR2PrimLayout isCoin w dPC mode callerBase dispPCs faultPC p :=
  let h012 := ProgAt.split_append hProgPrim
  let h01 := ProgAt.split_append h012.1
  let h0 := ProgAt.split_append h01.1
  { hasOwner := true, entryPC := r2PrimCallPC, primCallPC := primCallPC,
    hybRetPC := hybRetPC, r2DispIdxPC := r2DispIdxPC, r1DispIdxPC := r1DispIdxPC,
    hPrimEq := hPrimEq, hHybEq := hHybEq, hR2DispEq := hR2DispEq,
    hProgSetC := h0.1,
    hProgHyb := by simpa [hPrimEq, Nat.add_assoc] using h0.2,
    hProgBr := by
      have h := h01.2 0 (by simp)
      simpa [hHybEq, hPrimEq, flatHybCallCode_length, Nat.add_assoc] using h,
    hProgIdx := by simpa [hR2DispEq, hHybEq, hPrimEq, flatHybCallCode_length, Nat.add_assoc] using h012.2 }

theorem FlatR2PrimLayout.exec_prefix {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A : ℕ} {isCoin : Bool} {w dPC maxTime : ℕ} {mode : CapMode}
    {callerBase : ℕ} {dispPCs : List ℕ} {faultPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (PL : FlatR2PrimLayout isCoin w dPC mode callerBase dispPCs faultPC p)
    (hw1 : 1 ≤ w) (hCallerFit : Fits w callerBase)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hpc : c.pc = PL.entryPC)
    (hTime : c.time + (if PL.hasOwner then 2 else 1) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = PL.primCallPC + 1 ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time = c.time + (if PL.hasOwner then 2 else 1) ∧
      c'.data.regs (regHubCaller hrChain) = callerBase ∧
      (PL.hasOwner = true → c'.data.regs fcHybOwner = 1) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ≠ regHubCaller hrChain → (PL.hasOwner = true → rg ≠ fcHybOwner) →
        c'.data.regs rg = c.data.regs rg := by
  have hFit1 : Fits w 1 := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  cases hOw : PL.hasOwner with
  | false =>
      have hPE := PL.hPrimEq; simp only [hOw, Bool.false_eq_true, ↓reduceIte] at hPE
      have hSC := PL.hProgSetC; simp only [hOw, Bool.false_eq_true, ↓reduceIte] at hSC
      simp only [hOw, Bool.false_eq_true, ↓reduceIte] at hTime ⊢
      let c₁ := RAMCfg.mk (PL.primCallPC + 1) (c.data.set (regHubCaller hrChain) callerBase)
        (c.time + 1) c.queries c.touched
      have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c₁ := by
        simpa [c₁, hpc, hPE] using exec_const (spec := spec) c
          (by rw [hpc]; exact hSC 0 (by simp)) hCallerFit hTime
      refine ⟨c₁, e0, rfl, rfl, rfl, rfl, rfl, (by simp [c₁, RAMData.set]), (fun h => False.elim h),
        (fun rg hne _ => by simp [c₁, RAMData.set, Function.update_of_ne hne])⟩
  | true =>
      have hPE := PL.hPrimEq; simp only [hOw, ↓reduceIte] at hPE
      have hSC := PL.hProgSetC; simp only [hOw, ↓reduceIte] at hSC
      simp only [hOw, ↓reduceIte] at hTime ⊢
      let c₀ := RAMCfg.mk PL.primCallPC (c.data.set fcHybOwner 1) (c.time + 1) c.queries c.touched
      let c₁ := RAMCfg.mk (PL.primCallPC + 1) (c₀.data.set (regHubCaller hrChain) callerBase)
        (c₀.time + 1) c₀.queries c₀.touched
      have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c₀ := by
        simpa [c₀, hpc, hPE] using exec_const (spec := spec) c
          (by rw [hpc]; exact hSC 0 (by simp)) hFit1 (by omega)
      have e1 : ramExec (spec := spec) w p maxTime c₀ = ramExec w p maxTime c₁ := by
        simpa [c₁, c₀, hPE] using exec_const (spec := spec) c₀
          (by dsimp [c₀]; rw [hPE]; exact hSC 1 (by simp)) hCallerFit (by dsimp [c₀]; omega)
      refine ⟨c₁, e0.trans e1, rfl, rfl, rfl, rfl, rfl,
        (by simp [c₁, RAMData.set]), (fun _ => by
          dsimp [c₁, c₀, RAMData.set, fcHybOwner, flatCtrl, regHubCaller]
          rw [Function.update_of_ne (fR_ne_fA _ _).symm, Function.update_self]),
        (fun rg hne1 hne2 => by
          simp [c₁, c₀, RAMData.set, Function.update_of_ne hne1, Function.update_of_ne (hne2 trivial)])⟩

theorem FlatR2PrimLayout.exec_suffix {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A : ℕ} {isCoin : Bool} {w dPC maxTime : ℕ} {mode : CapMode}
    {callerBase : ℕ} {dispPCs : List ℕ} {faultPC phIdx : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (PL : FlatR2PrimLayout isCoin w dPC mode callerBase dispPCs faultPC p)
    (hw64 : 64 ≤ w) (hPhLt : phIdx < dispPCs.length) (hPhLe3 : phIdx < 3)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hpc : c.pc = PL.hybRetPC)
    (hZero : c.data.regs regZero = 0)
    (hPh : c.data.regs fcR2SavePh = phIdx)
    (hOw : PL.hasOwner = true → c.data.regs fcHybOwner = 1)
    (hTime : c.time + (if PL.hasOwner then 1 else 0) + 2 * (phIdx + 1) ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_d ∧
      c_d.pc = dispPCs[phIdx]'hPhLt ∧
      (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)), rg ≠ regTmp1 → c_d.data.regs rg = c.data.regs rg) ∧
      c_d.data.mem = c.data.mem ∧
      c_d.queries = c.queries ∧
      c_d.touched = c.touched ∧
      c_d.time ≤ c.time + (if PL.hasOwner then 1 else 0) + 2 * (phIdx + 1) := by
  have hFitPh : Fits w phIdx := by
    unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw64; omega
  cases hB : PL.hasOwner with
  | false =>
      have hHE := PL.hHybEq; simp only [hB, Bool.false_eq_true, ↓reduceIte] at hHE
      simp only [hB, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hTime ⊢
      obtain ⟨c_d, eIdx, hpcD, hFrD, hmemD, hqD, htcD, htD⟩ :=
        idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime)
          (flatCtrl_ne_sys 20 (by decide) 16 (by decide))
          0 phIdx PL.r2DispIdxPC faultPC dispPCs hPhLt PL.hProgIdx c (hpc.trans hHE)
          (by simpa [fcR2SavePh] using hPh) (by simpa using hFitPh) hTime
      exact ⟨c_d, eIdx, hpcD, hFrD, hmemD, hqD, htcD, le_of_eq htD⟩
  | true =>
      have hBr := PL.hProgBr; simp only [hB, ↓reduceIte] at hBr
      have hR2 := PL.hR2DispEq; simp only [hB, ↓reduceIte] at hR2
      simp only [hB, ↓reduceIte] at hTime ⊢
      let c₁ : RAMCfg (linkRegs rChain (flatRShift + r_A)) :=
        ⟨PL.r2DispIdxPC, c.data, c.time + 1, c.queries, c.touched⟩
      have eBr : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c₁ := by
        simpa [c₁, hpc, hR2] using exec_branch_eq_false (spec := spec) (maxTime := maxTime)
          c (by rw [hpc]; exact hBr) (by rw [hOw hB, hZero]; decide) (by omega)
      obtain ⟨c_d, eIdx, hpcD, hFrD, hmemD, hqD, htcD, htD⟩ :=
        idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime)
          (flatCtrl_ne_sys 20 (by decide) 16 (by decide))
          0 phIdx PL.r2DispIdxPC faultPC dispPCs hPhLt PL.hProgIdx c₁ rfl
          (by simpa [c₁, fcR2SavePh] using hPh) (by simpa using hFitPh) (by dsimp [c₁]; omega)
      exact ⟨c_d, eBr.trans eIdx, hpcD, hFrD, hmemD, hqD, htcD, by dsimp [c₁] at htD; omega⟩

/-- Frame lemma for bulk constant-register updates. -/
theorem foldl_update_eq_of_not_mem {α β : Type} [DecidableEq α]
    (f : α → β) (pairs : List (α × β)) (x : α) (hx : ∀ kv ∈ pairs, x ≠ kv.1) :
    pairs.foldl (fun g kv => Function.update g kv.1 kv.2) f x = f x := by
  induction pairs generalizing f with
  | nil => rfl
  | cons kv rest ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun kv' h' => hx kv' (List.mem_cons_of_mem _ h')),
        Function.update_of_ne (hx kv (List.mem_cons_self ..))]

/-- Execute a contiguous list of `.const` instructions in one `ramExec` step-chain. -/
theorem exec_constPairs {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime pc : ℕ} {p : RAMProgram r}
    (pairs : List (Fin r × ℕ)) (c : RAMCfg r)
    (hProg : ProgAt p pc (pairs.map fun kv => RAMInstr.const kv.1 kv.2))
    (hpc : c.pc = pc)
    (hFits : ∀ kv ∈ pairs, Fits w kv.2)
    (hTime : c.time + pairs.length ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c =
      ramExec (spec := spec) w p maxTime
        ⟨pc + pairs.length,
          ⟨pairs.foldl (fun f kv => Function.update f kv.1 kv.2) c.data.regs, c.data.mem⟩,
          c.time + pairs.length, c.queries, c.touched⟩ := by
  induction pairs generalizing pc c with
  | nil => cases c; simp only at hpc; subst hpc; simp
  | cons kv rest ih =>
      let c₁ : RAMCfg r := ⟨pc + 1, c.data.set kv.1 kv.2, c.time + 1, c.queries, c.touched⟩
      have e1 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_const (spec := spec) (maxTime := maxTime) c
          (by rw [hpc]; exact hProg 0 (by simp)) (hFits kv (List.mem_cons_self ..)) (by simp at hTime; omega)
      have hRest : ProgAt p (pc + 1) (rest.map fun kv => RAMInstr.const kv.1 kv.2) := fun i hi => by
        have h := hProg (i + 1) (by simp at hi ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h
      have e2 := ih (pc := pc + 1) c₁ hRest rfl (fun kv' h' => hFits kv' (List.mem_cons_of_mem _ h'))
        (by dsimp [c₁]; simp at hTime; omega)
      refine e1.trans ?_
      simpa [c₁, RAMData.set, Nat.add_assoc, Nat.add_comm 1 rest.length] using e2

/-- Extract fields of `ramLoad w (RAMSnapshot.empty r) [] = some c`. -/
theorem ramLoad_empty_ok {r w : ℕ} {c : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) [] = some c) :
    c.pc = 0 ∧ c.time = 0 ∧ c.queries = 0 ∧
    (∀ i : Fin r, c.data.regs i = 0) ∧ (∀ u, c.data.mem u = 0) := by
  simp only [ramLoad] at hLoad; split_ifs at hLoad
  injection hLoad with hEq; subst hEq
  exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => by
    simp [RAMSnapshot.empty, RAMData.zero, packBits_nil, writeWords_cons, writeWords_nil]⟩

/-- Execute `flatLoadEmptyCode addr` preserving `GlobalStateInv`. -/
theorem flatLoadEmptyCode_exec_gsi {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime pc addr : ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hProg : ProgAt p pc (flatLoadEmptyCode addr))
    (hFitAddr : Fits w addr) (hAddrLt : addr < 15 * bankSz w)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG : GlobalStateInv w c) (hpc : c.pc = pc) (hTime : c.time + 2 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = pc + 2 ∧
      c'.data.mem = Function.update c.data.mem addr 0 ∧
      c'.queries = c.queries ∧ c'.time = c.time + 2 ∧
      ∀ rg, rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨c', e, hpc', hmem', hq', htc', ht', hFr'⟩ :=
    flatLoadEmptyCode_exec (spec := spec) (maxTime := maxTime) hProg hFitAddr c hpc hG.hZero hTime
  refine ⟨c', e, ⟨(hFr' regZero (sysReg_ne (by decide))).trans hG.hZero,
    (hFr' regOne (sysReg_ne (by decide))).trans hG.hOne,
    (hFr' regW (sysReg_ne (by decide))).trans hG.hW,
    fun a => by rw [hmem']; by_cases ha : a = addr <;> simp [ha, hG.hMemFits],
    fun a ha => by rw [htc'] at ha; rcases Finset.mem_insert.1 ha with rfl | h0; exact hAddrLt; exact hG.hTouched a h0,
    fun cls => by rw [hFr' (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))]; exact hG.hCapsFit cls⟩,
    hpc', hmem', hq', ht', hFr'⟩

/-- Shared `flatExtractCtx768Code` + `.jump nextPC` execution helper (reused by Model & CLI
`chDone` and paused Stage-1 exits). -/
theorem flatExtractCtx_and_jump_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords inBitLen maxTime extractCtxPC nextPC : ℕ}
    {saveTopSlot28 : Bool} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hProgExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC))
    (hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC))
    (x : In_top) (ctx : PrefixCtx) (remC : List Bool) (srcLen : ℕ)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG : GlobalStateInv w c) (hpc : c.pc = extractCtxPC)
    (hSrcLt : c.data.regs regAPtr + wordsFor w 768 ≤ 4 * bankSz w)
    (hDecUnp : BitCodec.decode (α := PrefixCtx)
      (unpackWords w c.data.mem (c.data.regs regAPtr) srcLen) = some (ctx, remC))
    (hT28 : saveTopSlot28 = true →
      unpackWords w c.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hTime : c.time + 16153 ≤ maxTime) :
    ∃ c_nxt : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime c = ramExec w p maxTime c_nxt ∧
      GlobalStateInv w c_nxt ∧
      c_nxt.pc = nextPC ∧
      unpackWords w c_nxt.data.mem (ctxSlotAddr w slotWords) (BitCodec.encode ctx).length =
        BitCodec.encode ctx ∧
      (∀ a < 12 * bankSz w, c_nxt.data.mem a = c.data.mem a) ∧
      (saveTopSlot28 = true →
        unpackWords w c_nxt.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) ∧
      c_nxt.queries = c.queries ∧
      c_nxt.time ≤ c.time + 16153 ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regStage, regALen, regOutPtr, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c_nxt.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  obtain ⟨c_ext, eExt, hGExt, hpcExt, hmemExt, hqExt, htExt, hFrExt⟩ :=
    flatExtractCtx768Code_exec (spec := spec_out) (maxTime := maxTime) G_geom hSlot768 hProgExt
      c hG hpc hSrcLt ctx remC srcLen hDecUnp (by omega)
  let c_nxt := RAMCfg.mk nextPC c_ext.data (c_ext.time + 1) c_ext.queries c_ext.touched
  have eJmp : ramExec (spec := spec_out) w p maxTime c_ext = ramExec w p maxTime c_nxt := by
    simpa [c_nxt, hpcExt] using exec_jump (spec := spec_out) (maxTime := maxTime) c_ext
      (by rw [hpcExt]; exact hpJmpNext) (by omega)
  refine ⟨c_nxt, eExt.trans eJmp,
    ⟨hGExt.hZero, hGExt.hOne, hGExt.hW, hGExt.hMemFits, hGExt.hTouched, hGExt.hCapsFit⟩, rfl,
    by change unpackWords w c_ext.data.mem _ _ = _; rw [hmemExt]; exact unpackWords_writeWords_packBits hw0 _ _ _,
    fun a ha => by
      change c_ext.data.mem a = _; rw [hmemExt]
      exact writeWords_out _ _ _ a (Or.inl (by unfold ctxSlotAddr slotBase; omega)),
    fun hS => by
      rw [← hT28 hS]
      refine unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j _ => ?_
      have _ := hInSlot hS; change c_ext.data.mem (topSlot28 w slotWords + j) = _; rw [hmemExt]
      exact writeWords_out _ _ _ _ (Or.inr (by rw [packBits_length hw0, encode_prefixCtx_length]; unfold topSlot28 ctxSlotAddr slotBase; omega)),
    by change c_ext.queries = _; exact hqExt,
    by dsimp only [c_nxt]; omega,
    fun rg hrg => by change c_ext.data.regs rg = _; exact hFrExt rg hrg⟩

/-- Shared Catch-C early-abort execution (`zeroWordsCode` on `ctxSlotAddr` + `.const fcPaused 2`
+ `.jump nextPC`), reused by Model & CLI Stage-1 abort paths. -/
theorem flatAbortStage1_exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {In_top : Type} [BitCodec In_top]
    {r_A w slotWords inBitLen maxTime abortStage1PC nextPC : ℕ}
    {saveTopSlot28 : Bool} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords) (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hProgAbZero : ProgAt p abortStage1PC
      (zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768) abortStage1PC))
    (hpAbSet : p[abortStage1PC + 6]? = some (.const fcPaused 2))
    (hpAbJmp : p[abortStage1PC + 7]? = some (.jump nextPC))
    (x : In_top) (c_ab : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGAb : GlobalStateInv w c_ab) (hpcAb : c_ab.pc = abortStage1PC)
    (hT28Ab : saveTopSlot28 = true →
      unpackWords w c_ab.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hTimeAb : c_ab.time + (4 * wordsFor w 768 + 6) ≤ maxTime) :
    ∃ c_nxt : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime c_ab = ramExec w p maxTime c_nxt ∧
      GlobalStateInv w c_nxt ∧
      c_nxt.pc = nextPC ∧
      c_nxt.data.regs fcPaused = 2 ∧
      unpackWords w c_nxt.data.mem (ctxSlotAddr w slotWords) (BitCodec.encode zeroPrefixCtx).length =
        BitCodec.encode zeroPrefixCtx ∧
      (∀ a < 12 * bankSz w, c_nxt.data.mem a = c_ab.data.mem a) ∧
      (saveTopSlot28 = true →
        unpackWords w c_nxt.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) ∧
      c_nxt.queries = c_ab.queries ∧
      c_nxt.time ≤ c_ab.time + (4 * wordsFor w 768 + 5) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ≠ fcPaused → rg ≠ regTmp1 → rg ≠ regTmp2 →
        c_nxt.data.regs rg = c_ab.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hCtxEnd : ctxSlotAddr w slotWords + wordsFor w 768 ≤ 15 * bankSz w := by
    have := G_geom.hSlot_fit; unfold ctxSlotAddr slotBase; omega
  have hNDZero : List.Nodup
      ([regZero, regOne, regTmp1, regTmp2] : List (Fin (linkRegs rChain (flatRShift + r_A)))) := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, and_true, ← ne_eq]
    exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
      ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩
  obtain ⟨c_z, eZ, hpcZ, hmemZ, hqZ, htcZ, htZ, hFrZ⟩ :=
    zeroWordsCode_exec (spec := spec_out) (w := w) (maxTime := maxTime)
      regZero regOne regTmp1 regTmp2 hNDZero (ctxSlotAddr w slotWords) (wordsFor w 768)
      abortStage1PC (by have : 0 < bankSz w := Nat.two_pow_pos (w - 4); unfold Fits; omega)
      hProgAbZero c_ab hpcAb hGAb.hZero hGAb.hOne (by omega)
  have hFit2 : Fits w 2 := by
    unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega
  let c_s := RAMCfg.mk (abortStage1PC + 7) (c_z.data.set fcPaused 2) (c_z.time + 1) c_z.queries c_z.touched
  let c_nxt := RAMCfg.mk nextPC c_s.data (c_s.time + 1) c_s.queries c_s.touched
  have eSet : ramExec (spec := spec_out) w p maxTime c_z = ramExec w p maxTime c_s := by
    simpa [c_s, hpcZ] using exec_const (spec := spec_out) (maxTime := maxTime) c_z
      (by rw [hpcZ]; exact hpAbSet) hFit2 (by omega)
  have eJmp : ramExec (spec := spec_out) w p maxTime c_s = ramExec w p maxTime c_nxt :=
    exec_jump c_s hpAbJmp (by dsimp [c_s]; omega)
  have hFr : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ≠ fcPaused → rg ≠ regTmp1 → rg ≠ regTmp2 → c_nxt.data.regs rg = c_ab.data.regs rg :=
    fun rg nP n1 n2 => by
      change (c_z.data.set fcPaused 2).regs rg = _
      simp only [RAMData.set, Function.update_of_ne nP]; exact hFrZ rg n1 n2
  refine ⟨c_nxt, eZ.trans (eSet.trans eJmp),
    ⟨(hFr regZero (flatCtrl_ne_sys 2 (by decide) 0 (by decide)).symm (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hGAb.hZero,
     (hFr regOne (flatCtrl_ne_sys 2 (by decide) 1 (by decide)).symm (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hGAb.hOne,
     (hFr regW (flatCtrl_ne_sys 2 (by decide) 2 (by decide)).symm (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hGAb.hW,
     fun a => by change c_z.data.mem a < 2 ^ w; rw [hmemZ]; unfold zeroMemRange; split_ifs; exact Nat.two_pow_pos w; exact hGAb.hMemFits a,
     fun a ha => by
       change a ∈ c_z.touched at ha; rw [htcZ] at ha
       rcases Finset.mem_union.1 ha with h0 | hIco
       · exact hGAb.hTouched a h0
       · have hLt := (Finset.mem_Ico.1 hIco).2; omega,
     fun cls => by
       rw [hFr (capReg cls) (capReg_ne_fA cls _) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
         (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))]
       exact hGAb.hCapsFit cls⟩,
    rfl, by change (c_z.data.set fcPaused 2).regs fcPaused = 2; simp [RAMData.set],
    by
      change unpackWords w c_z.data.mem (ctxSlotAddr w slotWords) (BitCodec.encode zeroPrefixCtx).length = _
      rw [encode_zeroPrefixCtx, List.length_replicate]
      refine unpackWords_zero_eq_replicate hw0 fun j hj => by
        rw [hmemZ]; unfold zeroMemRange
        simp [show ctxSlotAddr w slotWords ≤ ctxSlotAddr w slotWords + j ∧
          ctxSlotAddr w slotWords + j < ctxSlotAddr w slotWords + wordsFor w 768 by omega],
    fun a ha => by
      change c_z.data.mem a = _; rw [hmemZ]; unfold zeroMemRange
      simp only [show ¬ (ctxSlotAddr w slotWords ≤ a ∧ a < ctxSlotAddr w slotWords + wordsFor w 768) by
        unfold ctxSlotAddr slotBase; omega, ↓reduceIte],
    fun hS => by
      rw [← hT28Ab hS]
      refine unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j _ => by
        change c_z.data.mem (topSlot28 w slotWords + j) = _; rw [hmemZ]; unfold zeroMemRange
        simp only [show ¬ (ctxSlotAddr w slotWords ≤ topSlot28 w slotWords + j ∧
          topSlot28 w slotWords + j < ctxSlotAddr w slotWords + wordsFor w 768) by
          unfold topSlot28 ctxSlotAddr slotBase; omega, ↓reduceIte],
    by change c_z.queries = _; exact hqZ,
    by dsimp only [c_nxt, c_s]; omega, hFr⟩

/-- Bundled Stage-1 `R₂` execution environment shared across Model (`hasOwner = false`)
and CLI (`hasOwner = true`) phases (`initP`, `handlePreP`, `chDoneP`). -/
structure FlatR2Stage1Env {ιOut : Type} (spec_out : OracleSpec ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool)
    (Pt : Type) [BitCodec Pt] (ℓ r_A w slotWords callerBase maxTime abortPC dPC faultPC : ℕ)
    (ansSess : (SessGA ℓ).Domain → ℕ) (qPredSess : (SessGA ℓ).Domain → Prop)
    (n_sess wPCap : ℕ) (preRets postRets dispPCs : List ℕ)
    (p : RAMProgram (linkRegs rChain (flatRShift + r_A)))
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (dispR primStepCost : ℕ) where
  G_geom : BankGeom w slotWords
  hMode : ModeSpec mode spec_out w clsP
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNESess : ShortAnsNonemptyAt (SessGA ℓ) ansSess
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    wordsFor w qLen ≤ wPCap →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  PL : FlatR2PrimLayout HE.isCoin w dPC mode callerBase dispPCs faultPC p
  hPreLen : preRets.length = callerBase
  hCallerFit : Fits w callerBase
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    (preRets ++ [PL.primCallPC + 1 + 34] ++ postRets) faultPC p
  hPrimCostGe : 100 + 2 * callerBase + 2 * dispR + (if PL.hasOwner then 2 else 0) ≤ primStepCost

set_option maxHeartbeats 1200000 in
/-- **Unified parametric Stage-1 `R₂` phase execution engine** covering both Model (`hasOwner = false`)
and CLI (`hasOwner = true`) across `R.initP` (`0`), `R.handlePreP` (`1`), and `R.chDoneP` (`2`). -/
theorem FlatR2Stage1Env.exec {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A w slotWords callerBase maxTime abortPC dPC faultPC : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {n_sess wPCap : ℕ} {preRets postRets dispPCs : List ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256} {dispR primStepCost : ℕ}
    (E : FlatR2Stage1Env spec_out ansOut mode clsP Pt ℓ r_A w slotWords callerBase maxTime
      abortPC dPC faultPC ansSess qPredSess n_sess wPCap preRets postRets dispPCs p HE R hr₂
      dispR primStepCost)
    (phIdx : ℕ) (hPhLt : phIdx < dispPCs.length) (hPhLe3 : phIdx < 3)
    (unitPC exitPC : ℕ) (p₀ : RAMProgram R.r)
    (hDispAt : dispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (hSitesFit : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hDispLe : advDispFuel (advQuerySitesAux 0 p₀).length ≤ dispR)
    (hProgUnit : ProgAt p unitPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        unitPC E.PL.entryPC exitPC faultPC p₀))
    {T₀ tRem qPRem wPRem tReserve : ℕ}
    {post₀ : List Bool → RAMSnapshot R.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {β : Type}
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (K_err : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_cont : List Bool → RAMCfg R.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_none : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hPostBounds : ∀ out snap tU qP qG wP, post₀ out snap tU qP qG wP →
      qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
    (hwPRemLe : wPRem ≤ wPCap)
    (snap : RAMSnapshot R.r) (inBits : List Bool) (c₀ : RAMCfg R.r)
    (hLoad : ramLoad w snap inBits = some c₀)
    (hFitsSnap : RAMDataFits w snap.data)
    (hHalts : ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ T₀ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w) post₀ T₀ 0 0 0 c₀)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) T₀ c₀)
    (cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGIn : GlobalStateInv w c_in) (hpcIn : c_in.pc = unitPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hPhIn : c_in.data.regs fcR2SavePh = phIdx)
    (hR2In : ∀ i : Fin R.r, c_in.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hTimeIn : c_in.time + (2 * tRem + primStepCost * qPRem + 12 * wPRem) +
      tReserve + 20 ≤ maxTime)
    (hExit : ∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (tU qP wP cap0' : ℕ)
      (c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ tU qP 0 wP →
      RAMDataFits w c₀'.data →
      tU ≤ tRem → qP ≤ qPRem → wP ≤ wPRem →
      GlobalStateInv w c_ex →
      c_ex.pc = exitPC →
      c_ex.data.regs (capReg 0) = cap0' →
      c_ex.data.regs (capReg 1) = cap1 →
      c_ex.data.regs regALen = outBits.length →
      2 * bankSz w ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 3 * bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R.r, c_ex.data.regs (embFlatR2 hr₂ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = c₀'.data.mem u) →
      (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → (E.PL.hasOwner = true → rg ≠ fcHybOwner) →
        rg ≠ regAPtr → rg ≠ regHubCaller hrChain → rg ≠ regRetIdx →
        (∀ i : Fin R.r, rg ≠ embFlatR2 hr₂ i) → c_ex.data.regs rg = c_in.data.regs rg) →
      (∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨ hubBuf2Addr w + bankSz w ≤ a) →
        c_ex.data.mem a = c_in.data.mem a) →
      c_ex.queries = c_in.queries + qP →
      c_ex.time + (2 * (tRem - tU) + primStepCost * (qPRem - qP) +
        12 * (wPRem - wP)) + tReserve + 14 ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
        (K_cont outBits c₀')) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub HE.simMPrim (fun _ _ _ => K_err)
        (fun res _ => match res with
          | some (out, c₀') => K_cont out c₀'
          | none => K_none)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ T₀ c₀))
        ()) := by
  rcases E with ⟨G_geom, hMode, hLawMPrim, hShortNEMPrim, hShortNESess, hMPrimFit,
    PL, hPreLen, hCallerFit, H, hPrimCostGe⟩
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFits0 : RAMDataFits w c₀.data := ramDataFits_ramLoad hFitsSnap hLoad
  have hC0pc : c₀.pc = 0 := by
    simp only [ramLoad] at hLoad; split_ifs at hLoad
    injection hLoad with hEq; subst hEq; rfl
  have hC0t : c₀.time = 0 := by
    simp only [ramLoad] at hLoad; split_ifs at hLoad
    injection hLoad with hEq; subst hEq; rfl
  have hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) :=
    shortAnsNonemptyAt_sum hShortNEMPrim hShortNESess
  let post₀' : List Bool → RAMSnapshot R.r → ℕ → ℕ → ℕ → ℕ → Prop :=
    fun o sn t qP' qG' wP' => post₀ o sn t qP' qG' wP' ∧ RAMDataFits w sn.data
  have hPostB4 : ∀ o sn tU qP' qG' wP', post₀' o sn tU qP' qG' wP' →
      tU ≤ tRem ∧ qP' ≤ qPRem ∧ qG' ≤ 0 ∧ wP' ≤ wPRem := fun o sn tU qP' qG' wP' hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hPostBounds o sn tU qP' qG' wP' hp.1
    exact ⟨h2, h3, by omega, h4⟩
  have hHalts' := ramRunHaltsFlat_with_dataFits hFits0 hHalts
  have hCallerLt : callerBase < (preRets ++ [PL.primCallPC + 1 + 34] ++ postRets).length := by
    simp [hPreLen]
  have hRetTarget : (preRets ++ [PL.primCallPC + 1 + 34] ++ postRets)[callerBase]'hCallerLt =
      PL.primCallPC + 1 + 34 := by
    rw [List.getElem_append_left (by simp [hPreLen] : callerBase < (preRets ++ [PL.primCallPC + 1 + 34]).length),
      List.getElem_append_right (by omega : preRets.length ≤ callerBase)]
    simp [hPreLen]
  have hNeR2_sys : ∀ (k : ℕ) (hk : k < 22) (i : Fin R.r),
      sysReg (r_R := rChain) (r_A := flatRShift + r_A) k hk ≠ embFlatR2 hr₂ i :=
    fun k hk i => (embFlatR2_ne_sys hr₂ i k hk).symm
  have hNeR2_cap : ∀ (cls : Fin 4) (i : Fin R.r),
      capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ≠ embFlatR2 hr₂ i :=
    fun cls i => capReg_ne_fA (r_R := rChain) (r_A := flatRShift + r_A) cls ⟨256 + i.val, by unfold flatRShift; omega⟩
  have hNeR2_fc : ∀ (c : ℕ) (hc : c < 32) (i : Fin R.r), flatCtrl (r_A := r_A) c hc ≠ embFlatR2 hr₂ i :=
    fun c hc i => (embFlatR2_ne_flatCtrl hr₂ i c hc).symm
  have hHubNotT1 : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → rg ≠ regTmp1 := fun rg hH hEq => by subst hEq; exact hH (by simp)
  let Inv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Unit → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun tU qP qG wP c0 c1 _ c_L =>
      qG = 0 ∧
      c_L.data.regs regZero = 0 ∧ c_L.data.regs regOne = 1 ∧ c_L.data.regs regW = w ∧
      (∀ a, (a < 2 * bankSz w ∨ 3 * bankSz w ≤ a) → c_L.data.mem a < 2 ^ w) ∧
      (∀ a ∈ c_L.touched, a < 15 * bankSz w) ∧
      (∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))) ∧
      c_L.data.regs (capReg 0) = c0 ∧ c_L.data.regs (capReg 1) = c1 ∧ c1 = cap1 ∧
      c_L.data.regs fcBank2 = 2 * bankSz w ∧ c_L.data.regs fcR2SavePh = phIdx ∧
      (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → (PL.hasOwner = true → rg ≠ fcHybOwner) →
        rg ≠ regAPtr → rg ≠ regHubCaller hrChain → rg ≠ regRetIdx →
        (∀ i : Fin R.r, rg ≠ embFlatR2 hr₂ i) → c_L.data.regs rg = c_in.data.regs rg) ∧
      (∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < hubBuf1Addr w) ∨ hubBuf2Addr w + bankSz w ≤ a) →
        c_L.data.mem a = c_in.data.mem a) ∧
      c_L.queries = c_in.queries + qP ∧
      c_L.time ≤ c_in.time + 2 * tU + primStepCost * qP + 12 * wP
  have hMain := relocCallUnit2A_exec_foldQB (spec_out := spec_out) (Prim := MPrimGA ℓ Pt) (G := SessGA ℓ)
    (bPrim := mprimAnsBudget ℓ) (ansG := ansSess) (ansOut := ansOut) (clsP := clsP)
    (embFlatR2 hr₂) (embFlatR2_injective hr₂) (embFlatR2_ne_sys hr₂)
    fcBank2 (2 * bankSz w) (bankSz w) unitPC PL.entryPC exitPC faultPC p₀
    HE.simMPrim (fun _ _ _ => K_err) Inv Rel_final
    (fun out c₀' _ => K_cont out c₀') (fun _ => K_none)
    hw1 (by omega) (by unfold Fits; omega) (by unfold Fits; omega) hSitesFit hProgUnit
    (fun hI ⟨f', c₀', hteq, hH'⟩ => by
      obtain ⟨_, hZ, _, _, _, _, _, _, _, _, hBk, _, _, _, _, hT⟩ := hI
      obtain ⟨htLe, hqPLe, _, hwPLe⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH'
      rw [hteq] at htLe
      have hMulP : primStepCost * _ ≤ primStepCost * qPRem := Nat.mul_le_mul_left _ hqPLe
      exact ⟨hZ, hBk, by omega⟩)
    (fun hI ht2 hq htc hFrR hFrM => by
      obtain ⟨hqG0, hZ, hO, hW, hMF, hTc, hCF, hC0, hC1, hc1Eq, hBk, hPh, hFr0, hMem0, hQ0, hT0⟩ := hI
      refine ⟨hqG0,
        (hFrR regZero (sysReg_ne (by decide)) (hNeR2_sys 0 (by decide))).trans hZ,
        (hFrR regOne (sysReg_ne (by decide)) (hNeR2_sys 1 (by decide))).trans hO,
        (hFrR regW (sysReg_ne (by decide)) (hNeR2_sys 2 (by decide))).trans hW,
        fun a ha => by rw [hFrM a (by omega)]; exact hMF a ha,
        fun a ha => by
          have h1 := htc ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
          rcases h1 with h0 | hB; exact hTc a h0; omega,
        fun cls => by
          rw [hFrR (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
            (hNeR2_cap cls)]
          exact hCF cls,
        (hFrR (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (hNeR2_cap 0)).trans hC0,
        (hFrR (capReg 1) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)) (hNeR2_cap 1)).trans hC1,
        hc1Eq,
        (hFrR fcBank2 (flatCtrl_ne_sys 6 (by decide) 16 (by decide)) (hNeR2_fc 6 (by decide))).trans hBk,
        (hFrR fcR2SavePh (flatCtrl_ne_sys 20 (by decide) 16 (by decide)) (hNeR2_fc 20 (by decide))).trans hPh,
        fun rg hH hSO hOw hAP hHC hRI hR2 => (hFrR rg (hHubNotT1 rg hH) hR2).trans (hFr0 rg hH hSO hOw hAP hHC hRI hR2),
        fun a ha => by
          have haOut : a < 2 * bankSz w ∨ 2 * bankSz w + bankSz w ≤ a := by
            rcases ha with h1 | ⟨h1, _⟩ | h1 <;> [left; right; right] <;>
              unfold hubBuf2Addr at * <;> omega
          exact (hFrM a haOut).trans (hMem0 a ha),
        by rw [hq]; exact hQ0, by omega⟩)
    (fun tU qP qG wP cap0' cap1' _ c₀ c_q ptr len outR outLen k hk pq rem K_after
      hFitsC0 hSite hpcQ0 hTimeEq hPreT hQA hDec hQBuf hIco hAnsAll hpcQ hZQ hALQ hAPGe hAPEnd
      hUnpQ hAOQ hRTQ hRegsQ hMemQ ⟨c_pre, hInvP, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hKAfter => by
      obtain ⟨hqG0, hZ, hO, hW, hMF, hTc, hCF, hC0, hC1, hc1Eq, hBk, hPh, hFr0, hMem0, hQ0, hT0⟩ := hInvP
      obtain ⟨pq', hPqEq, hRawEq⟩ := decode_inl_of_flatR2QBufOK_false hLawMPrim hQBuf hDec
      cases hPqEq
      have hQLenEq : c₀.data.regs len = (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length := by
        have h1 := unpackWords_length hw0 c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
        rw [hRawEq] at h1; exact h1.symm
      obtain ⟨a₀, ha₀⟩ := hShortNEMPrim pq
      obtain ⟨_, _, _, f₀, hH₀⟩ := hAnsAll ⟨a₀, ha₀⟩
      obtain ⟨htLe₀, hqPLe₀, _, hwPLe₀⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH₀
      obtain ⟨hFitQ, hBankQ, hAnsFit⟩ := hMPrimFit pq (by dsimp only at hwPLe₀; rw [← hQLenEq]; omega)
      have hMulP : primStepCost * (qP + 1) ≤ primStepCost * qPRem := Nat.mul_le_mul_left _ hqPLe₀
      have hNotSys5 : ∀ (j : ℕ) (hj : j < 22), j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 16 →
          sysReg (r_R := rChain) (r_A := flatRShift + r_A) j hj ∉
            ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := by
        intro j hj n10 n11 n12 n13 n16; simp [sysReg_ne, n10, n11, n12, n13, n16]
      have hNotCap5 : ∀ cls : Fin 4, capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
          ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := fun cls => by simp [capReg_ne_sys]
      have hG_q : GlobalStateInv w c_q :=
        { hZero := hZQ
          hOne := (hFrQ regOne (hNotSys5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hO
          hW := (hFrQ regW (hNotSys5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hW
          hMemFits := fun a => by
            by_cases ha : 2 * bankSz w ≤ a ∧ a < 3 * bankSz w
            · have hEq : a = 2 * bankSz w + (a - 2 * bankSz w) := by omega
              rw [hEq, hMemQ (a - 2 * bankSz w) (by omega)]; exact hFitsC0.2 _
            · rw [hmemQ]; exact hMF a (by omega)
          hTouched := fun a ha => by rw [htcQ] at ha; exact hTc a ha
          hCapsFit := fun cls => by rw [hFrQ (capReg cls) (hNotCap5 cls)]; exact hCF cls }
      have hTimeQ1 : c_q.time + (if PL.hasOwner then 2 else 1) ≤ maxTime := by
        rw [Nat.mul_succ] at hMulP; dsimp only [FlatSessionPrologueCore.relocQNextCfg] at htLe₀ hwPLe₀; split_ifs at hPrimCostGe ⊢ <;> omega
      obtain ⟨c_q1, eSetC, hpcQ1, hmemQ1, hqQ1, htcQ1, htQ1, hHC_q1, hOw_q1, hFrQ1⟩ :=
        PL.exec_prefix (spec := spec_out) hw1 hCallerFit c_q hpcQ hTimeQ1
      have hHCNeSys : ∀ (k : ℕ) (hk : k < 22), regHubCaller (r_A := flatRShift + r_A) hrChain ≠ sysReg k hk :=
        fun k hk => (sysReg_ne_fR k hk _).symm
      have hHCNeCap : ∀ cls : Fin 4, regHubCaller (r_A := flatRShift + r_A) hrChain ≠ capReg cls :=
        fun cls => (capReg_ne_fR cls _).symm
      have hHCNeFA : ∀ j, regHubCaller (r_A := flatRShift + r_A) hrChain ≠ fA j :=
        fun j => fR_ne_fA _ j
      have hFrQ1_sys : ∀ (k : ℕ) (hk : k < 22), c_q1.data.regs (sysReg k hk) = c_q.data.regs (sysReg k hk) :=
        fun k hk => hFrQ1 _ (hHCNeSys k hk).symm (fun _ => (flatCtrl_ne_sys 1 (by decide) k hk).symm)
      have hFrQ1_cap : ∀ cls : Fin 4, c_q1.data.regs (capReg cls) = c_q.data.regs (capReg cls) :=
        fun cls => hFrQ1 _ (hHCNeCap cls).symm (fun _ => capReg_ne_fA cls _)
      have hG_q1 : GlobalStateInv w c_q1 :=
        { hZero := (hFrQ1_sys 0 (by decide)).trans hG_q.hZero
          hOne := (hFrQ1_sys 1 (by decide)).trans hG_q.hOne
          hW := (hFrQ1_sys 2 (by decide)).trans hG_q.hW
          hMemFits := by rw [hmemQ1]; exact hG_q.hMemFits
          hTouched := by rw [htcQ1]; exact hG_q.hTouched
          hCapsFit := fun cls => by rw [hFrQ1_cap cls]; exact hG_q.hCapsFit cls }
      have hC0_q1 : c_q1.data.regs (capReg 0) = cap0' :=
        (hFrQ1_cap 0).trans ((hFrQ (capReg 0) (hNotCap5 0)).trans hC0)
      intro hQB0 hQB1
      obtain ⟨hCap0Pos, hQBNext⟩ := HE.hSimQB pq K_after cap0' cap1' hQB0 hQB1
      have hAP_q1 : c_q1.data.regs regAPtr = c_q.data.regs regAPtr := hFrQ1_sys 10 (by decide)
      have hAL_q1 : c_q1.data.regs regALen = c₀.data.regs len := (hFrQ1_sys 11 (by decide)).trans hALQ
      have hAO_q1 : c_q1.data.regs regAOut = c_q.data.regs regAOut := hFrQ1_sys 12 (by decide)
      have hRT_q1 : c_q1.data.regs regRetIdx = k := (hFrQ1_sys 13 (by decide)).trans hRTQ
      obtain ⟨nextC, eHyb, hNextProps⟩ := HE.exec_mprim (G_other := SessGA ℓ) G_geom hMode
        hCallerLt hRetTarget H PL.hProgHyb pq rem c_q1 hG_q1 hpcQ1 hHC_q1
        (by rw [hC0_q1]; exact hCap0Pos)
        (by rw [hAP_q1, hAL_q1, ← hALQ]; omega)
        (by rw [hAL_q1, hQLenEq]; exact hFitQ)
        (by rw [hAL_q1, hQLenEq]; exact hBankQ)
        (by rw [hmemQ1, hAP_q1, hAL_q1, ← hALQ, hUnpQ]; exact hDec)
        (fun a hShA => by
          obtain ⟨hF1, hB1⟩ := hAnsFit a hShA
          obtain ⟨_, _, hOutIco, fA, hHA⟩ := hAnsAll ⟨a, hShA⟩
          obtain ⟨htLeA, hqPLeA, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
          have hOutEnd : c_q1.data.regs regAOut +
              (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length ≤ 4 * bankSz w := by
            rw [hAO_q1, hAOQ]; dsimp only at hOutIco
            by_cases hW0 : (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length = 0
            · rw [hW0]; split_ifs <;> omega
            · have hWPos : 0 < (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length :=
                Nat.pos_of_ne_zero hW0
              have hLtB := hOutIco (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
              have hLast := hOutIco (c₀.data.regs outR +
                (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length - 1)
                (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
              simp only [hLtB, ↓reduceIte]; omega
          have hMulPA : primStepCost * (qP + 1) ≤ primStepCost * qPRem := Nat.mul_le_mul_left _ hqPLeA
          have hTimeA : c_q1.time + 70 + 2 * (callerBase + 1) +
              12 * wordsFor w (c_q1.data.regs regALen) +
              12 * (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length ≤ maxTime := by
            rw [hAL_q1, htQ1]; rw [Nat.mul_succ] at hMulPA; dsimp only [FlatSessionPrologueCore.relocQNextCfg] at htLeA hwPLeA
            split_ifs at hPrimCostGe ⊢ <;> omega
          exact ⟨hF1, hB1, hOutEnd, hTimeA⟩)
        (by rw [hAL_q1, htQ1]; rw [Nat.mul_succ] at hMulP; dsimp only [FlatSessionPrologueCore.relocQNextCfg] at htLe₀ hwPLe₀
            split_ifs at hPrimCostGe ⊢ <;> omega)
      rw [eSetC, eHyb]
      refine CoupPure.bind (CoupPure.refl (HE.simMPrim pq)) fun ans _ hEqAns => ?_
      subst hEqAns
      obtain ⟨hGN, hpcN, hOLN, hAON, _, hC0N, hFrN, hMemInN, hMemOutN, hQN, htN⟩ := hNextProps ans
      have hPhN : (nextC ans).data.regs fcR2SavePh = phIdx := by
        rw [hFrN fcR2SavePh (isHubSavedReg_flatCtrl 0 20 (by decide))
          (flatCtrl_ne_flatCtrl (c₁ := 20) (c₂ := 0) (by decide) (by decide) (by decide)),
          hFrQ1 fcR2SavePh (hHCNeFA _).symm
            (fun _ => flatCtrl_ne_flatCtrl (c₁ := 20) (c₂ := 1) (by decide) (by decide) (by decide))]
        exact (hFrQ fcR2SavePh (by simp [fcR2SavePh, flatCtrl_ne_sys])).trans hPh
      have hOwN : PL.hasOwner = true → (nextC ans).data.regs fcHybOwner = 1 := fun hOwT =>
        (hFrN fcHybOwner (isHubSavedReg_flatCtrl 0 1 (by decide))
          (flatCtrl_ne_flatCtrl (c₁ := 1) (c₂ := 0) (by decide) (by decide) (by decide))).trans (hOw_q1 hOwT)
      obtain ⟨_, _, hOutIco, fA, hHA⟩ := hAnsAll ans
      obtain ⟨htLeA, hqPLeA, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
      have hMulPA : primStepCost * (qP + 1) ≤ primStepCost * qPRem := Nat.mul_le_mul_left _ hqPLeA
      have hIdxTime : (nextC ans).time + (if PL.hasOwner then 1 else 0) + 2 * (phIdx + 1) ≤ maxTime := by
        rw [hAL_q1, htQ1] at htN; rw [Nat.mul_succ] at hMulPA; dsimp only [FlatSessionPrologueCore.relocQNextCfg] at htLeA hwPLeA
        split_ifs at hPrimCostGe htN ⊢ <;> omega
      obtain ⟨c_d, eIdx, hpcD, hFrD, hmemD, hqD, htcD, htD⟩ :=
        PL.exec_suffix (spec := spec_out) G_geom.hw_lo hPhLt hPhLe3 (nextC ans) hpcN hGN.hZero hPhN hOwN hIdxTime
      rw [eIdx]
      have hDispTime : c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime := by
        rw [hAL_q1, htQ1] at htN; rw [Nat.mul_succ] at hMulPA; dsimp only [FlatSessionPrologueCore.relocQNextCfg] at htLeA hwPLeA
        split_ifs at hPrimCostGe htN htD <;> omega
      have hRegOutN : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ regTmp1 →
          c_d.data.regs rg = c_q1.data.regs rg := fun rg hH hSO hT1 =>
        (hFrD rg hT1).trans (hFrN rg hH hSO)
      have hOutLenEq : c_d.data.regs regOutLen =
          (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')).length :=
        (hFrD regOutLen (sysReg_ne (by decide))).trans hOLN
      have hRetIdxEq : c_d.data.regs regRetIdx = k :=
        (hRegOutN regRetIdx (isHubSavedReg_regRetIdx hrChain 0) (flatCtrl_ne_sys 0 (by decide) 13 (by decide)).symm
          (sysReg_ne (by decide))).trans hRT_q1
      have hR2EqD : ∀ i : Fin R.r, c_d.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i := fun i => by
        rw [hRegOutN (embFlatR2 hr₂ i) (isHubSavedReg_fA hrChain 0 _)
          (embFlatR2_ne_flatCtrl hr₂ i 0 (by decide)) (embFlatR2_ne_sys hr₂ i 16 (by decide)),
          hFrQ1 (embFlatR2 hr₂ i) (hHCNeFA _).symm (fun _ => embFlatR2_ne_flatCtrl hr₂ i 1 (by decide))]
        exact hRegsQ i
      let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      let ws := packBits w bits
      have hWsLenEq : ws.length =
          (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length := rfl
      have hMem2D : ∀ u < bankSz w, c_d.data.mem (2 * bankSz w + u) =
          writeWords c₀.data.mem (c₀.data.regs outR) ws u := fun u hu => by
        rw [hmemD]
        by_cases hIn : c₀.data.regs outR ≤ u ∧ u < c₀.data.regs outR + ws.length
        · have hWPos : 0 < ws.length := by omega
          have hOutLt : c₀.data.regs outR < bankSz w := hOutIco _ (Finset.mem_Ico.2 ⟨le_rfl, by rw [← hWsLenEq]; omega⟩)
          have hAOEq : c_q1.data.regs regAOut = 2 * bankSz w + c₀.data.regs outR := by
            rw [hAO_q1, hAOQ]; simp [hOutLt]
          have hj : u - c₀.data.regs outR < ws.length := by omega
          have hAddrEq : 2 * bankSz w + u = c_q1.data.regs regAOut + (u - c₀.data.regs outR) := by omega
          rw [hAddrEq, hMemInN (u - c₀.data.regs outR) hj]
          have hWI := writeWords_in c₀.data.mem (c₀.data.regs outR) ws (u - c₀.data.regs outR) hj
          simpa [show c₀.data.regs outR + (u - c₀.data.regs outR) = u by omega] using hWI.symm
        · rw [writeWords_out c₀.data.mem (c₀.data.regs outR) ws u (by omega)]
          have hOutOut : 2 * bankSz w + u < c_q1.data.regs regAOut ∨
              c_q1.data.regs regAOut + ws.length ≤ 2 * bankSz w + u := by
            rw [hAO_q1, hAOQ]
            by_cases hW0 : ws.length = 0
            · rw [hW0]; split_ifs <;> omega
            · have hOutLt : c₀.data.regs outR < bankSz w := hOutIco _ (Finset.mem_Ico.2 ⟨le_rfl, by rw [← hWsLenEq]; omega⟩)
              simp only [hOutLt, ↓reduceIte]; omega
          exact (hMemOutN (2 * bankSz w + u) (Or.inl (by unfold hubBuf1Addr; omega)) hOutOut).trans
            (by rw [hmemQ1]; exact hMemQ u hu)
      have hOutEndB : c_q1.data.regs regAOut + ws.length ≤ 3 * bankSz w := by
        rw [hAO_q1, hAOQ]
        by_cases hW0 : ws.length = 0
        · rw [hW0]; split_ifs <;> omega
        · have hOutLt := hOutIco (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_rfl, by rw [← hWsLenEq]; omega⟩)
          have hLast := hOutIco (c₀.data.regs outR + ws.length - 1) (Finset.mem_Ico.2 ⟨by omega, by rw [← hWsLenEq]; omega⟩)
          simp only [hOutLt, ↓reduceIte]; omega
      have hOutGeB : 2 * bankSz w ≤ c_q1.data.regs regAOut := by
        rw [hAO_q1, hAOQ]; split_ifs <;> omega
      refine hKAfter ans c_d (hpcD.trans hDispAt) hOutLenEq hRetIdxEq hR2EqD hMem2D hDispTime
        (fun c_after hpcA hmemA hqA htcA htA hOutLenA hFrA => ?_)
        (hQBNext ans).1 (hQBNext ans).2
      have hNeT1Out : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsHubSavedReg hrChain 0 rg → rg ≠ embFlatR2 hr₂ outLen →
          c_after.data.regs rg = c_d.data.regs rg := fun rg hH hNeO =>
        hFrA rg (hHubNotT1 rg hH) hNeO
      refine ⟨hqG0,
        (hNeT1Out regZero (isHubSavedReg_regZero hrChain 0) (hNeR2_sys 0 (by decide) outLen)).trans
          ((hFrD regZero (sysReg_ne (by decide))).trans hGN.hZero),
        (hNeT1Out regOne (isHubSavedReg_regOne hrChain 0) (hNeR2_sys 1 (by decide) outLen)).trans
          ((hFrD regOne (sysReg_ne (by decide))).trans hGN.hOne),
        (hNeT1Out regW (isHubSavedReg_regW hrChain 0) (hNeR2_sys 2 (by decide) outLen)).trans
          ((hFrD regW (sysReg_ne (by decide))).trans hGN.hW),
        fun a _ => by rw [hmemA, hmemD]; exact hGN.hMemFits a,
        fun a ha => by rw [htcA, htcD] at ha; exact hGN.hTouched a ha,
        fun cls => by
          rw [hFrA (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)) (hNeR2_cap cls outLen),
            hFrD (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))]
          exact hGN.hCapsFit cls,
        by
          rw [hFrA (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (hNeR2_cap 0 outLen),
            hFrD (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)), hC0N, hC0_q1],
        by
          rw [hFrA (capReg 1) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)) (hNeR2_cap 1 outLen),
            hRegOutN (capReg 1) (isHubSavedReg_otherCap hrChain (by decide)) (capReg_ne_fA 1 _)
              (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)),
            hFrQ1_cap 1, hFrQ (capReg 1) (hNotCap5 1), hC1],
        hc1Eq,
        by
          rw [hNeT1Out fcBank2 (isHubSavedReg_flatCtrl 0 6 (by decide)) (hNeR2_fc 6 (by decide) outLen),
            hRegOutN fcBank2 (isHubSavedReg_flatCtrl 0 6 (by decide))
              (flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 0) (by decide) (by decide) (by decide))
              (flatCtrl_ne_sys 6 (by decide) 16 (by decide)),
            hFrQ1 fcBank2 (hHCNeFA _).symm
              (fun _ => flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 1) (by decide) (by decide) (by decide)),
            hFrQ fcBank2 (by simp [fcBank2, flatCtrl_ne_sys]), hBk],
        (hNeT1Out fcR2SavePh (isHubSavedReg_flatCtrl 0 20 (by decide)) (hNeR2_fc 20 (by decide) outLen)).trans
          ((hFrD fcR2SavePh (flatCtrl_ne_sys 20 (by decide) 16 (by decide))).trans hPhN),
        fun rg hH hSO hOw hAP hHC hRI hR2 => by
          rw [hNeT1Out rg hH (hR2 outLen), hRegOutN rg hH hSO (hHubNotT1 rg hH), hFrQ1 rg hHC hOw]
          have hNot5 : rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨hAP, fun hEq => hH (by subst hEq; simp), fun hEq => hH (by subst hEq; simp),
              hRI, hHubNotT1 rg hH⟩
          exact (hFrQ rg hNot5).trans (hFr0 rg hH hSO hOw hAP hHC hRI hR2),
        fun a ha => by
          rw [hmemA, hmemD]
          have hNotH : a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a := by
            rcases ha with h1 | ⟨_, h2⟩ | h3
            · left; unfold hubBuf1Addr; omega
            · left; omega
            · right; omega
          have hNotOut : a < c_q1.data.regs regAOut ∨ c_q1.data.regs regAOut + ws.length ≤ a := by
            rcases ha with h1 | ⟨h1, _⟩ | h3 <;> [left; right; right] <;>
              unfold hubBuf2Addr at * <;> omega
          rw [hMemOutN a hNotH hNotOut, hmemQ1, hmemQ]
          exact hMem0 a ha,
        by rw [hqA, hqD, hQN, hqQ1, hqQ, hQ0]; omega,
        by
          have hMulStep : primStepCost * (qP + 1) = primStepCost * qP + primStepCost := Nat.mul_succ _ _
          rw [hAL_q1, htQ1] at htN
          split_ifs at hPrimCostGe htN htD <;> omega⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDec hQBuf _ _ _ _ _ _ _ _ _ _ _ _ => by
      obtain ⟨_, hEq, _⟩ := decode_inl_of_flatR2QBufOK_false hLawMPrim hQBuf hDec
      cases hEq)
    (fun tU qP qG wP cap0' cap1' _ outBits c₀' c_ex hPostH hpcE hALE hAPGe hAPEnd hUnpE hRegsE hMemE
      ⟨c_pre, hInvP, htE, hqE, htcE, hmemE, hFrE⟩ => by
      obtain ⟨hqG0, hZ, hO, hW, hMF, hTc, hCF, hC0, hC1, hc1Eq, hBk, hPh, hFr0, hMem0, hQ0, hT0⟩ := hInvP
      subst hqG0 hc1Eq
      obtain ⟨_, htLe, hqPLe, hwPLe⟩ := hPostBounds outBits ⟨c₀'.data, c₀'.touched⟩
        (tU + 1 + wordsFor w outBits.length) qP 0 wP hPostH.1
      have hG_ex : GlobalStateInv w c_ex :=
        { hZero := (hFrE regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ
          hOne := (hFrE regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hO
          hW := (hFrE regW (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hW
          hMemFits := fun a => by
            by_cases ha : 2 * bankSz w ≤ a ∧ a < 3 * bankSz w
            · have hEq : a = 2 * bankSz w + (a - 2 * bankSz w) := by omega
              rw [hEq, hMemE (a - 2 * bankSz w) (by omega)]; exact hPostH.2.2 _
            · rw [hmemE]; exact hMF a (by omega)
          hTouched := fun a ha => by rw [htcE] at ha; exact hTc a ha
          hCapsFit := fun cls => by
            rw [hFrE (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
              (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))]
            exact hCF cls }
      have hMulP : primStepCost * qP + primStepCost * (qPRem - qP) = primStepCost * qPRem := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hqPLe]
      exact hExit outBits c₀' (tU + 1 + wordsFor w outBits.length) qP wP cap0' c_ex
        hPostH.1 hPostH.2 htLe hqPLe hwPLe hG_ex hpcE
        ((hFrE (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))
          (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))).trans hC0)
        ((hFrE (capReg 1) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))
          (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))).trans hC1)
        hALE hAPGe (by omega) hUnpE hRegsE hMemE
        (fun rg hH hSO hOw hAP hHC hRI hR2 =>
          (hFrE rg hAP (fun hEq => hH (by subst hEq; simp))).trans (hFr0 rg hH hSO hOw hAP hHC hRI hR2))
        (fun a ha => by rw [hmemE]; exact hMem0 a ha)
        (by rw [hqE, hQ0]) (by omega))
    T₀ 0 0 0 cap0 cap1 () c₀ c_in hFits0 hHalts' hCanon
    (by rw [hpcIn, hC0pc, callOff2_zero, Nat.add_zero]) hR2In hMem2In
    ⟨rfl, hGIn.hZero, hGIn.hOne, hGIn.hW, fun a _ => hGIn.hMemFits a, hGIn.hTouched, hGIn.hCapsFit,
      hC0In, hC1In, rfl, hBk2In, hPhIn, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl, by simp,
      by rw [hC0t]; omega⟩
  convert hMain using 2
  funext res st'; cases res <;> rfl

/-- Shared Stage-1 `R.chDoneP` + `flatExtractCtx_and_jump_exec` engine for both Model
(`hasOwner = false`) and CLI (`hasOwner = true`) `done` exits. -/
theorem FlatR2Stage1Env.execChDoneExtract {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {In_top : Type} [BitCodec In_top]
    {ℓ r_A w slotWords inBitLen depth callerBase maxTime abortPC dPC faultPC nextPC : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {n_sess wPCap : ℕ} {saveTopSlot28 : Bool}
    {preRets postRets dispPCs : List ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256} {dispR primStepCost : ℕ}
    (E : FlatR2Stage1Env spec_out ansOut mode clsP Pt ℓ r_A w slotWords callerBase maxTime
      abortPC dPC faultPC ansSess qPredSess n_sess wPCap preRets postRets dispPCs p HE R hr₂
      dispR primStepCost)
    (hd : depth ≤ 8) (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (uCDPC extractCtxPC : ℕ)
    (hDisp2 : ∃ h2 : 2 < dispPCs.length, dispPCs[2]'h2 = relocCallDispPC2 uCDPC R.chDoneP)
    (hCDSitesFit : (advQuerySitesAux 0 R.chDoneP).length < 2 ^ w)
    (hCDDispLe : advDispFuel (advQuerySitesAux 0 R.chDoneP).length ≤ dispR)
    (hProgCD : ProgAt p uCDPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        uCDPC E.PL.entryPC extractCtxPC faultPC R.chDoneP))
    (hProgExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC))
    (hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC))
    {γ β : Type} (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (dfltCtx : PrefixCtx) (mkDone : PrefixCtx → RAMSnapshot R.r → γ)
    (K_err : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_next : γ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (x : In_top) {tRem qPRem wPRem tPostReserve : ℕ}
    {postCD : List Bool → RAMSnapshot R.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostCD : ∀ out sn tU qP qG wP, postCD out sn tU qP qG wP →
      qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
      (∃ ctx remC, BitCodec.decode (α := PrefixCtx) out = some (ctx, remC)))
    (hwPRemLe : wPRem ≤ wPCap)
    (snap : RAMSnapshot R.r) (b : Bool) (c₀ : RAMCfg R.r)
    (hLoad : ramLoad w snap [b] = some c₀) (hFitsSnap : RAMDataFits w snap.data)
    (hHCD : ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R.chDoneP R.tCD R.tCD (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w) postCD R.tCD 0 0 0 c₀)
    (hCanonCD : ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess false) R.chDoneP R.tCD
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) R.tCD c₀)
    (cap0 cap1 : ℕ) (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG : GlobalStateInv w c) (hpc : c.pc = uCDPC)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hBk2 : c.data.regs fcBank2 = 2 * bankSz w) (hPh2 : c.data.regs fcR2SavePh = 2)
    (hR2 : ∀ i : Fin R.r, c.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i)
    (hMem2 : ∀ u < bankSz w, c.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hT28 : saveTopSlot28 = true →
      unpackWords w c.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hTime : c.time + (2 * tRem + primStepCost * qPRem + 12 * wPRem) +
      (tPostReserve + 16160) ≤ maxTime)
    (hContDone : ∀ (ctx : PrefixCtx) (outBits : List Bool) (c₀' : RAMCfg R.r)
      (tU qP wP cap0' : ℕ) (c_nxt : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      postCD outBits ⟨c₀'.data, c₀'.touched⟩ tU qP 0 wP →
      RAMDataFits w c₀'.data → tU ≤ tRem → qP ≤ qPRem → wP ≤ wPRem →
      GlobalStateInv w c_nxt → c_nxt.pc = nextPC →
      c_nxt.data.regs (capReg 0) = cap0' → c_nxt.data.regs (capReg 1) = cap1 →
      unpackWords w c_nxt.data.mem (ctxSlotAddr w slotWords) (BitCodec.encode ctx).length =
        BitCodec.encode ctx →
      (∀ i : Fin R.r, c_nxt.data.regs (embFlatR2 hr₂ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_nxt.data.mem (2 * bankSz w + u) = c₀'.data.mem u) →
      (∀ ci (hci : ci < 32), ci ≠ 0 → (E.PL.hasOwner = true → ci ≠ 1) →
        c_nxt.data.regs (flatCtrl ci hci) = c.data.regs (flatCtrl ci hci)) →
      (∀ a, 4 * bankSz w ≤ a → a < (4 + depth) * bankSz w → c_nxt.data.mem a = c.data.mem a) →
      (∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth →
        c_nxt.data.regs (fR i) = c.data.regs (fR i)) →
      (saveTopSlot28 = true →
        unpackWords w c_nxt.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_nxt.queries = c.queries + qP →
      c_nxt.time + (2 * (tRem - tU) + primStepCost * (qPRem - qP) + 12 * (wPRem - wP)) +
        tPostReserve ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_nxt))
        (K_next (mkDone ctx ⟨c₀'.data, c₀'.touched⟩))) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c))
      (foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (do
            let (chBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R.chDoneP R.tCD snap [b]
            pure (mkDone (decodeOrDefault dfltCtx chBits) snap')))
        ()) := by
  obtain ⟨h2Lt, hDisp2Eq⟩ := hDisp2
  have hRwEval : (do
        let (chBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R.chDoneP R.tCD snap [b]
        pure (mkDone (decodeOrDefault dfltCtx chBits) snap')) =
      (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD R.tCD c₀ >>=
        fun res => match res with
          | some (out, c') => pure (mkDone (decodeOrDefault dfltCtx out) ⟨c'.data, c'.touched⟩)
          | none => pure (mkDone (decodeOrDefault dfltCtx []) (RAMSnapshot.empty R.r))) := by
    simp only [evalRAMPhase, ramRunPhase, hLoad, bind_assoc]
    exact bind_congr fun res => by cases res <;> simp
  rw [hRwEval, simulateQ_bind, foldSub_bind]
  have hBindK : (fun (res : Option (List Bool × RAMCfg R.r)) (_ : Unit) =>
      foldSub HE.simMPrim (fun _ _ _ => K_err) (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (match res with
            | some (out, c') => pure (mkDone (decodeOrDefault dfltCtx out) ⟨c'.data, c'.touched⟩)
            | none => pure (mkDone (decodeOrDefault dfltCtx []) (RAMSnapshot.empty R.r)))) ()) =
      (fun (res : Option (List Bool × RAMCfg R.r)) (_ : Unit) => match res with
        | some (out, c') => K_next (mkDone (decodeOrDefault dfltCtx out) ⟨c'.data, c'.touched⟩)
        | none => K_next (mkDone (decodeOrDefault dfltCtx []) (RAMSnapshot.empty R.r))) := by
    funext res _; cases res <;> simp [foldSub_pure]
  rw [hBindK]
  refine E.exec 2 h2Lt (by decide) uCDPC extractCtxPC R.chDoneP hDisp2Eq hCDSitesFit hCDDispLe
    hProgCD (tReserve := tPostReserve + 16140) Rel_final K_err
    (fun out c' => K_next (mkDone (decodeOrDefault dfltCtx out) ⟨c'.data, c'.touched⟩))
    (K_next (mkDone (decodeOrDefault dfltCtx []) (RAMSnapshot.empty R.r)))
    (fun out sn tU qP qG wP h => by
      obtain ⟨h1, h2, h3, h4, _⟩ := hPostCD out sn tU qP qG wP h; exact ⟨h1, h2, h3, h4⟩)
    hwPRemLe snap [b] c₀ hLoad hFitsSnap hHCD hCanonCD cap0 cap1 c hG hpc hC0 hC1 hBk2 hPh2
    hR2 hMem2 (by clear * - hTime; omega) ?_
  intro outBits c₀' tU qP wP cap0' c_ex hPostH hFitsC0' htU hqP hwP hGEx hpcEx hC0Ex hC1Ex
    hALEx hAPGeEx hAPEndEx hUnpEx hR2Ex hMem2Ex hFrEx hMemOutEx hQEx hTimeEx
  obtain ⟨_, _, _, _, ctx, remC, hDecCtx⟩ := hPostCD _ _ _ _ _ _ hPostH
  have hDecUnp : BitCodec.decode (α := PrefixCtx)
      (unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length) = some (ctx, remC) := by
    rw [hUnpEx]; exact hDecCtx
  have hSrcLt : c_ex.data.regs regAPtr + wordsFor w 768 ≤ 4 * bankSz w := by
    have := wordsFor_mono w (encode_prefixCtx_eq_take_768 hDecCtx).1; omega
  have hT28Ex : saveTopSlot28 = true →
      unpackWords w c_ex.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x := fun hS => by
    rw [← hT28 hS]
    refine unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j _ =>
      hMemOutEx _ (Or.inr (Or.inr (by have := E.G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))
  let remA := 2 * (tRem - tU) + primStepCost * (qPRem - qP) + 12 * (wPRem - wP)
  have hTimeEx' : c_ex.time + remA + ((tPostReserve + 16140) + 14) ≤ maxTime := by
    rw [← Nat.add_assoc (c_ex.time + remA)]; exact hTimeEx
  have hTimeExt : c_ex.time + 16153 ≤ maxTime :=
    Nat.le_trans
      (Nat.add_le_add_left (Nat.le_trans (by decide : 16153 ≤ 16140 + 14)
        (Nat.add_le_add_right (Nat.le_add_left 16140 tPostReserve) 14)) c_ex.time)
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right c_ex.time remA) _) hTimeEx')
  obtain ⟨c_nxt, eExt, hGNxt, hpcNxt, hCtxNxt, hMemExtOut, hT28Nxt, hqNxt, htNxt, hFrExt⟩ :=
    flatExtractCtx_and_jump_exec (spec_out := spec_out) (maxTime := maxTime) E.G_geom hSlot768 hInSlot
      hProgExt hpJmpNext x ctx remC outBits.length c_ex hGEx hpcEx hSrcLt hDecUnp hT28Ex hTimeExt
  rw [eExt, show decodeOrDefault dfltCtx outBits = ctx by unfold decodeOrDefault; rw [hDecCtx]]
  refine hContDone ctx outBits c₀' tU qP wP cap0' c_nxt hPostH hFitsC0' htU hqP hwP hGNxt hpcNxt
    ((hFrExt (capReg 0) (by simp [capReg_ne_sys])).trans hC0Ex)
    ((hFrExt (capReg 1) (by simp [capReg_ne_sys])).trans hC1Ex)
    hCtxNxt
    (fun i => (hFrExt (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys])).trans (hR2Ex i))
    (fun u hu => (hMemExtOut _ (by omega)).trans (hMem2Ex u hu))
    (fun ci hci hne0 hne1 =>
      (hFrExt (flatCtrl ci hci) (by simp [flatCtrl_ne_sys])).trans
        (hFrEx (flatCtrl ci hci) (isHubSavedReg_flatCtrl 0 ci hci)
          (flatCtrl_ne_flatCtrl (c₁ := ci) (c₂ := 0) hci (by decide) hne0)
          (fun hOw => flatCtrl_ne_flatCtrl (c₁ := ci) (c₂ := 1) hci (by decide) (hne1 hOw))
          (flatCtrl_ne_sys ci hci 10 (by decide))
          (by unfold regHubCaller flatCtrl; exact (fR_ne_fA _ _).symm)
          (flatCtrl_ne_sys ci hci 13 (by decide))
          (fun i => (embFlatR2_ne_flatCtrl hr₂ i ci hci).symm)))
    (fun a h1 h2 => by
      have ha12 : a < 12 * bankSz w := by
        have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega); omega
      exact (hMemExtOut a ha12).trans
        (hMemOutEx a (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))))
    (fun i h1 h2 =>
      (hFrExt (fR i) (by simp [(sysReg_ne_fR _ _ _).symm])).trans
        (hFrEx (fR i) (isHubSavedReg_fR hrChain 0 i (by omega) (by omega))
          (by unfold fcHybSaveOut flatCtrl; exact fR_ne_fA i _)
          (fun _ => by unfold fcHybOwner flatCtrl; exact fR_ne_fA i _)
          ((sysReg_ne_fR 10 (by decide) i).symm)
          (by intro hEq; have := congrArg Fin.val (fR_injective hEq); dsimp [regHubCaller] at this; omega)
          ((sysReg_ne_fR 13 (by decide) i).symm) (fun _ => fR_ne_fA i _)))
    hT28Nxt (by rw [hqNxt, hQEx])
    (by
      have h1 : c_nxt.time + remA + tPostReserve ≤ c_ex.time + 16153 + remA + tPostReserve :=
        Nat.add_le_add_right (Nat.add_le_add_right htNxt remA) tPostReserve
      have h2 : c_ex.time + 16153 + remA + tPostReserve = c_ex.time + remA + (tPostReserve + 16153) := by
        rw [Nat.add_right_comm c_ex.time 16153 remA, Nat.add_assoc (c_ex.time + remA), Nat.add_comm 16153 tPostReserve]
      have h3 : c_ex.time + remA + (tPostReserve + 16153) ≤ c_ex.time + remA + (tPostReserve + (16140 + 14)) :=
        Nat.add_le_add_left (Nat.add_le_add_left (by decide : 16153 ≤ 16140 + 14) tPostReserve) (c_ex.time + remA)
      have h4 : c_ex.time + remA + (tPostReserve + (16140 + 14)) = c_ex.time + remA + (tPostReserve + 16140) + 14 := by
        rw [← Nat.add_assoc tPostReserve 16140 14, ← Nat.add_assoc (c_ex.time + remA)]
      calc c_nxt.time + remA + tPostReserve
        _ ≤ c_ex.time + 16153 + remA + tPostReserve := h1
        _ = c_ex.time + remA + (tPostReserve + 16153) := h2
        _ ≤ c_ex.time + remA + (tPostReserve + (16140 + 14)) := h3
        _ = c_ex.time + remA + (tPostReserve + 16140) + 14 := h4
        _ ≤ maxTime := hTimeEx)

alias ramStepWithin_det_spec_change := ramStepWithin_det_spec_change_fl
alias ramStepWithin_halt_spec_change := ramStepWithin_halt_spec_change_fl
alias ramStepWithin_rand_spec_change := ramStepWithin_rand_spec_change_fl

section ModelStage1Priv

variable {ιG ιT ιOut : Type} {G : OracleSpec ιG} {T : OracleSpec ιT} {spec_out : OracleSpec ιOut}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {Pt : Type} [BitCodec Pt] {In_top : Type} [BitCodec In_top]
  {ℓ r_A K w slotWords inBitLen T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
    nChMax n_sess nAns_sess depth callerBase maxTime abortPC dPC faultPC nextPC : ℕ}
  {ans_A : G.Domain → ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {saveTopSlot28 : Bool}
  {p_A : RAMProgram r_A} {dOut : Bool} {kindOf : G.Domain → Fin K} {counts : Fin K → ℕ}
  {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
  {ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
  {preRets postRets dispPCs : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}

private theorem flatModel_chDone_exec
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    (E2 : FlatR2Stage1Env spec_out ansOut mode clsP Pt ℓ r_A w slotWords callerBase maxTime
      abortPC dPC faultPC ansSess qPredSess n_sess W_P_tot preRets postRets dispPCs p HE R hr₂
      (flatModelDispR R) (flatModelPrimStepCost callerBase R))
    (hOwn : E2.PL.hasOwner = false) (hd : depth ≤ 8)
    (S : FlatModelSpec E2.G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    (uCDPC extractCtxPC : ℕ)
    (hDisp2 : ∃ h2 : 2 < dispPCs.length, dispPCs[2]'h2 = relocCallDispPC2 uCDPC R.chDoneP)
    (hProgCD : ProgAt p uCDPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        uCDPC E2.PL.entryPC extractCtxPC faultPC R.chDoneP))
    (hProgExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC))
    (hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC))
    {β : Type} (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (postReserve extraSubTime extraSubQ : ℕ) (x : In_top)
    (K_next : FlatModelCtx G r_A R.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (fuelR : ℕ) (rem : Fin K → ℕ) (tRem qPRem wPRem cap0 cap1 : ℕ) (snap : RAMSnapshot R.r)
    (b : Bool) (c₀ : RAMCfg R.r)
    (hInvPre : InvPre fuelR rem tRem qPRem wPRem snap)
    (hFitsSnap : RAMDataFits w snap.data) (hLoad : ramLoad w snap [b] = some c₀)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG : GlobalStateInv w c) (hpc : c.pc = uCDPC)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hBk2 : c.data.regs fcBank2 = 2 * bankSz w) (hF2 : c.data.regs fcFuel2P = qFuel₂)
    (hP0 : c.data.regs fcPaused = 0) (hB2 : c.data.regs fcBit2 = if b then 1 else 0)
    (hPh2 : c.data.regs fcR2SavePh = 2)
    (hR2 : ∀ i : Fin R.r, c.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i)
    (hMem2 : ∀ u < bankSz w, c.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hZeroHiMem : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c.data.mem a = 0)
    (hZeroHiFR : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c.data.regs (fR i) = 0)
    (hT28 : saveTopSlot28 = true →
      unpackWords w c.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hQLe : c.queries + qPRem ≤ Q_P_tot)
    (hTime : c.time + (2 * tRem + flatModelPrimStepCost callerBase R * qPRem + 12 * wPRem) +
      (flatModelSessStepCost n_sess nAns_sess R * Q_G_tot + 16260 + extraSubTime + postReserve) ≤ maxTime)
    (hCont : ∀ (o : FlatModelCtx G r_A R.r) (cap0' cap1' : ℕ)
      (c_next : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      GlobalStateInv w c_next →
      InitBelow w (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone o) depth c_next →
      c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0' → c_next.data.regs (capReg 1) = cap1' → cap1' = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_next.time + (flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A
        p_A kindOf R InvPaused InvDone o + extraSubTime) + postReserve ≤ maxTime →
      c_next.queries + (Q_P_tot + extraSubQ) ≤ 2 * Q_P_tot + extraSubQ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_next))
        (K_next o)) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c))
      (foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx))
        (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (do
            let (chBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R.chDoneP R.tCD snap [b]
            pure (decodeOrDefault dfltCtx chBits, FlatModelMid.done b snap'))) ()) := by
  obtain ⟨⟨c₀', hLoad', hHCD⟩, hCCD⟩ := S.hCD fuelR rem tRem qPRem wPRem snap b hInvPre
  rw [hLoad] at hLoad'; injection hLoad' with hEqC; subst hEqC
  refine E2.execChDoneExtract hd S.hSlot768 hInSlot uCDPC extractCtxPC hDisp2 S.hCDSitesFit
    (flatModelDispR_ge_cd R) hProgCD hProgExt hpJmpNext Rel_final dfltCtx
    (fun ctx sn => (ctx, FlatModelMid.done b sn)) (K_next (flatModelDfltCtx G r_A R.r dfltCtx)) K_next x
    (tPostReserve := flatModelSessStepCost n_sess nAns_sess R * Q_G_tot + 100 + extraSubTime + postReserve)
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    (S.hInvW.1 _ _ _ _ _ _ hInvPre) snap b c₀ hLoad hFitsSnap hHCD (hCCD c₀ hLoad)
    cap0 cap1 c hG hpc hC0 hC1 hBk2 hPh2 hR2 hMem2 hT28 (by omega) ?_
  intro ctx _ c₀' tU qP wP cap0' c_nxt hPostH hFitsC0' htU hqP hwP hGNxt hpcNxt hC0N hC1N hCtxN
    hR2N hMem2N hCtrlN hHiMemN hHiFRN hT28N hQN hTimeN
  have hInvDone := hPostH.2.2.2.2.2
  have hNoOw : E2.PL.hasOwner = true → ∀ ci, ci ≠ 1 := fun h => by rw [hOwn] at h; cases h
  have hInitNxt : InitBelow w (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A)
      (Q_A := Q_A) (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
      p_A kindOf R hr₂ InvPaused InvDone (ctx, .done b ⟨c₀'.data, c₀'.touched⟩)) depth c_nxt :=
    ⟨⟨⟨(hCtrlN 6 (by decide) (by decide) (fun h => hNoOw h _)).trans hBk2,
       (hCtrlN 9 (by decide) (by decide) (fun h => hNoOw h _)).trans hF2,
       (hCtrlN 2 (by decide) (by decide) (fun h => hNoOw h _)).trans hP0,
       (hCtrlN 3 (by decide) (by decide) (fun h => hNoOw h _)).trans hB2,
       hR2N, hMem2N, hFitsC0', ⟨tRem - tU, qPRem - qP, wPRem - wP, by omega, hInvDone⟩⟩, hCtxN⟩,
     fun a h1 h2 => (hHiMemN a h1 h2).trans (hZeroHiMem a h1 (by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega); omega)),
     fun i h1 h2 => (hHiFRN i h1 h2).trans (hZeroHiFR i h1 h2)⟩
  have hMinCost := flatModelMinCost_done_le (w := w) (callerBase := callerBase) (T_A := T_A)
    (Q_A := Q_A) (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (Q_G_tot := Q_G_tot) (n_A := n_A) (nAns_A := nAns_A)
    (n_sess := n_sess) (nAns_sess := nAns_sess) (ans_A := ans_A) (p_A := p_A) (kindOf := kindOf) (R := R)
    (InvPaused := InvPaused) (InvDone := InvDone) (ctx := ctx) (b := b) (by omega) hInvDone
  exact hCont _ cap0' cap1 c_nxt hGNxt hInitNxt hpcNxt hC0N hC1N rfl hT28N
    (by unfold flatModelRemTime at hMinCost; omega) (by omega)

set_option maxHeartbeats 2400000 in
set_option linter.unusedSimpArgs false in
/-- Stage-1 adversary execution loop (`p_A` in Bank `0`, `R.handlePreP` / `R.chDoneP` in Bank `2`),
supporting per-kind remaining budgets `rem : Fin K → ℕ`, Catch-C `outBits = []` early-abort, and
`InitBelow ... depth` for `depth ≤ 8`. -/
private theorem flatModelAdvPreLoop_exec
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    (E2 : FlatR2Stage1Env spec_out ansOut mode clsP Pt ℓ r_A w slotWords callerBase maxTime
      abortPC dPC faultPC ansSess qPredSess n_sess W_P_tot preRets postRets dispPCs p HE R hr₂
      (flatModelDispR R) (flatModelPrimStepCost callerBase R))
    (hOwn : E2.PL.hasOwner = false) (hd : depth ≤ 8)
    (S : FlatModelSpec E2.G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    (advBasePC advQBridgePC uPrePC preAbortChkPC preExitPC advQRetPC advHaltPC uCDPC extractCtxPC
      abortStage1PC : ℕ)
    (hProgAdv : ProgAt p advBasePC
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC advQBridgePC advHaltPC faultPC p_A))
    (hProgQB : ProgAt p advQBridgePC
      (flatAdvQBridgeCode w slotWords (2 * bankSz w) 1 advQBridgePC (advHaltPC + 6) fcFuel1P fcR2SavePh))
    (hProgPre : ProgAt p uPrePC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        uPrePC E2.PL.entryPC preAbortChkPC faultPC R.handlePreP))
    (hpAbChk : p[preAbortChkPC]? = some (.branch (.eq regALen regZero) abortStage1PC))
    (hPreExEq : preAbortChkPC + 1 = preExitPC)
    (hProgPreEx : ProgAt p preExitPC (flatPreExitCode w slotWords preExitPC extractCtxPC advQRetPC))
    (hProgQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A)))
    (hProgHalt : ProgAt p advHaltPC (flatAdvHaltCode (2 * bankSz w) 2 advHaltPC fcBit2 fcR2SavePh))
    (hProgCD : ProgAt p uCDPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        uCDPC E2.PL.entryPC extractCtxPC faultPC R.chDoneP))
    (hProgExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC))
    (hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC))
    (hProgAbZero : ProgAt p abortStage1PC
      (zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768) abortStage1PC))
    (hpAbSet : p[abortStage1PC + 6]? = some (.const fcPaused 2))
    (hpAbJmp : p[abortStage1PC + 7]? = some (.jump nextPC))
    (hUPrePC : advQBridgePC + 56 = uPrePC) (hUCDPC : advHaltPC + 12 = uCDPC)
    (hDisp1 : ∃ h1 : 1 < dispPCs.length, dispPCs[1]'h1 = relocCallDispPC2 uPrePC R.handlePreP)
    (hDisp2 : ∃ h2 : 2 < dispPCs.length, dispPCs[2]'h2 = relocCallDispPC2 uCDPC R.chDoneP)
    {β : Type} (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (postReserve extraSubTime extraSubQ : ℕ) (x : In_top)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (K_next : FlatModelCtx G r_A R.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (cap1 : ℕ)
    (hCont : ∀ (o : FlatModelCtx G r_A R.r) (cap0' cap1' : ℕ)
      (c_next : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      GlobalStateInv w c_next →
      InitBelow w (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone o) depth c_next →
      c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0' →
      c_next.data.regs (capReg 1) = cap1' →
      cap1' = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_next.time + (flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A
        p_A kindOf R InvPaused InvDone o + extraSubTime) + postReserve ≤ maxTime →
      c_next.queries + (Q_P_tot + extraSubQ) ≤ 2 * Q_P_tot + extraSubQ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_next))
        (K_next o)) :
    ∀ (fuelA qFuel : ℕ) (rem : Fin K → ℕ) (tRem qPRem wPRem cap0 : ℕ)
      (c_A : RAMCfg r_A) (snap : RAMSnapshot R.r)
      (c_L : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      RAMDataFits w c_A.data → RAMDataFits w snap.data →
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < 2 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      InvPre qFuel rem tRem qPRem wPRem snap →
      Fits w qFuel →
      GlobalStateInv w c_L →
      c_L.pc = advBasePC + c_A.pc →
      c_L.data.regs (capReg 0) = cap0 →
      c_L.data.regs (capReg 1) = cap1 →
      c_L.data.regs fcBank2 = 2 * bankSz w →
      c_L.data.regs fcFuel1P = qFuel →
      c_L.data.regs fcFuel2P = qFuel₂ →
      c_L.data.regs fcPaused = 0 →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < 2 * bankSz w, c_L.data.mem u = c_A.data.mem u) →
      (∀ i : Fin R.r, c_L.data.regs (embFlatR2 hr₂ i) = snap.data.regs i) →
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap.data.mem u) →
      (∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_L.data.mem a = 0) →
      (∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_L.data.regs (fR i) = 0) →
      (saveTopSlot28 = true →
        unpackWords w c_L.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_L.queries + qPRem ≤ Q_P_tot →
      c_L.time + flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
        tRem qPRem Q_G_tot wPRem (T_A - c_A.time) (Q_A - c_A.queries) +
        (16480 + 42 * n_A + 11 * (nChMax / w) + extraSubTime + postReserve) ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx))
          (fun o _ => K_next o)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR
              dfltCtx fuelA c_A qFuel snap))
          ()) := by
  let G_geom := E2.G_geom
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hDispAdvProg := progAt_advDisp_of_compileAdvUnit hProgAdv
  let σ := ℕ × ℕ × ℕ × ℕ × RAMSnapshot R.r
  let ExtraInv : σ → (Fin K → ℕ) → ℕ → ℕ → RAMCfg r_A →
      RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun ⟨qFuel, tRem, qPRem, wPRem, snap⟩ rem cap0 cap1' c_A c_L =>
      RAMDataFits w snap.data ∧
      InvPre qFuel rem tRem qPRem wPRem snap ∧
      Fits w qFuel ∧
      c_L.data.regs (capReg 0) = cap0 ∧ c_L.data.regs (capReg 1) = cap1' ∧ cap1' = cap1 ∧
      c_L.data.regs fcBank2 = 2 * bankSz w ∧ c_L.data.regs fcFuel1P = qFuel ∧
      c_L.data.regs fcFuel2P = qFuel₂ ∧ c_L.data.regs fcPaused = 0 ∧
      (∀ i : Fin R.r, c_L.data.regs (embFlatR2 hr₂ i) = snap.data.regs i) ∧
      (∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap.data.mem u) ∧
      (∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_L.data.mem a = 0) ∧
      (∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth → c_L.data.regs (fR i) = 0) ∧
      (saveTopSlot28 = true →
        unpackWords w c_L.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) ∧
      c_L.queries + qPRem ≤ Q_P_tot ∧
      c_L.time + flatModelRemTime w callerBase n_A nAns_A n_sess nAns_sess p_A R
        tRem qPRem Q_G_tot wPRem (T_A - c_A.time) (Q_A - c_A.queries) +
        (16480 + 42 * n_A + 11 * (nChMax / w) + extraSubTime + postReserve) ≤ maxTime
  let RHS : ℕ → RAMCfg r_A → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
    fun fuelA c_A ⟨qFuel, _, _, _, snap⟩ =>
      foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx))
        (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR
            dfltCtx fuelA c_A qFuel snap)) ()
  intro fuelA qFuel rem tRem qPRem wPRem cap0 c_A snap c_L hFitsA hFitsSnap hHaltsA hCanonA
    hKindA hInvPre hFitFuel hGL hpcL hC0L hC1L hBk2L hF1L hF2L hP0L hAdvRegs hMem0 hR2Regs hMem2
    hZeroHiMem hZeroHiFR hT28 hQL hTimeL
  refine flatAdvLoop_exec_gen (G := G) (spec_out := spec_out) (ansOut := ansOut) (clsP := clsP)
    (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (ans_A := ans_A) (maxTime := maxTime)
    (advLim := 2 * bankSz w) (kindOf := kindOf) G_geom (by omega) S.hLawG S.hASitesFit S.hGameQPos
    hProgAdv Rel_final ExtraInv RHS
    (fun hE _ _ _ => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatModelRemTime at hT; omega)
    (fun hE _ => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatModelRemTime at hT; omega)
    (fun hE => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatModelRemTime at hT; omega)
    (fun hE => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; unfold flatModelRemTime at hT; omega)
    (fun {s rem cap0 cap1' c_A c_A' c_L c_L'} hE htA' hTA' hqA' hFrL' hMemOut' hqL' htL' => by
      rcases s with ⟨qFuel, tRem, qPRem, wPRem, snap⟩
      rcases hE with ⟨hFS, hIP, hFF, hC0, hC1, hC1Eq, hB2, hF1, hF2, hP0, hR2, hM2, hZM, hZF, hT28, hQL, hTL⟩
      refine ⟨hFS, hIP, hFF,
        (hFrL' (capReg 0) (fun j => (fAAdv_ne_capReg j 0).symm)).trans hC0,
        (hFrL' (capReg 1) (fun j => (fAAdv_ne_capReg j 1).symm)).trans hC1, hC1Eq,
        (hFrL' fcBank2 (fun j => flatCtrl_ne_fAAdv 6 (by decide) j)).trans hB2,
        (hFrL' fcFuel1P (fun j => flatCtrl_ne_fAAdv 8 (by decide) j)).trans hF1,
        (hFrL' fcFuel2P (fun j => flatCtrl_ne_fAAdv 9 (by decide) j)).trans hF2,
        (hFrL' fcPaused (fun j => flatCtrl_ne_fAAdv 2 (by decide) j)).trans hP0,
        fun i => (hFrL' (embFlatR2 hr₂ i) (fun j => embFlatR2_ne_fAAdv hr₂ i j)).trans (hR2 i),
        fun u hu => (hMemOut' _ (by omega)).trans (hM2 u hu),
        fun a h1 h2 => (hMemOut' a (by omega)).trans (hZM a h1 h2),
        fun i h1 h2 => (hFrL' (fR i) (fun j => fR_ne_fA i _)).trans (hZF i h1 h2),
        fun hS => by
          rw [← hT28 hS]
          exact unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j _ =>
            hMemOut' _ (by unfold topSlot28 slotBase; omega),
        by rw [hqL']; exact hQL,
        by unfold flatModelRemTime at hTL ⊢; rw [hqA']; omega⟩)
    (fun {f c_A c_A' s} hNoQ hSW => by
      rcases s with ⟨qFuel, _, _, _, snap⟩
      have hSW2 := ramStepWithin_det_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      dsimp only [RHS]; congr 1; congr 1
      conv_lhs => unfold flatModelStage1Loop
      split
      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
      · rw [hSW2, pure_bind])
    (fun {f c_A s bnd c_A_next d rs} hpR _ hSW => by
      rcases s with ⟨qFuel, _, _, _, snap⟩
      have hNoQ : ∀ ptr len o ol, p_A[c_A.pc]? ≠ some (.query ptr len o ol) := by
        intro ptr len o ol hpQ; rw [hpR] at hpQ; cases hpQ
      have hSW2 := ramStepWithin_rand_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      have hLoopEq : flatModelStage1Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R
          (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx (f + 1) c_A qFuel snap =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl bnd) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (bnd + 1))) >>=
            fun v => flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game)
              ws.game.decR dfltCtx f (c_A_next v) qFuel snap) := by
        conv_lhs => unfold flatModelStage1Loop
        split
        · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
        · rw [hSW2, bind_assoc]; exact bind_congr fun v => by rw [pure_bind]
      dsimp only [RHS]; rw [hLoopEq, simulateQ_bind]; simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]; rfl)
    ?_ ?_ fuelA (qFuel, tRem, qPRem, wPRem, snap) rem cap0 cap1 c_A c_L hFitsA hHaltsA hCanonA
    hKindA hGL hpcL hAdvRegs hMem0 ⟨hFitsSnap, hInvPre, hFitFuel, hC0L, hC1L, rfl, hBk2L, hF1L,
    hF2L, hP0L, hR2Regs, hMem2, hZeroHiMem, hZeroHiFR, hT28, hQL, hTimeL⟩
  · intro f s rem cap0 cap1' c_A c_L c_h ptr len outBits c_A' _ hE _ hGH _ _ hpH hSW _ hUnpEq
      hpcH hmemH hqH htH _ _ hAPtrLt hFrH _ _
    rcases s with ⟨qFuel, tRem, qPRem, wPRem, snap⟩
    rcases hE with ⟨hFitsSnap, hInvPre, _, hC0L, hC1L, hC1Eq, hBk2L, _, hF2L, hP0L,
      hR2Regs, hMem2, hZeroHiMem, hZeroHiFR, hT28, hQL, hTimeL⟩
    rcases hC1Eq.symm with rfl
    have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
    have hLoopEq : flatModelStage1Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R
        (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx (f + 1) c_A qFuel snap =
        (do
          let b := decodeOrDefault false outBits
          let (chBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R.chDoneP R.tCD snap [b]
          pure (decodeOrDefault dfltCtx chBits, FlatModelMid.done b snap')) := by
      unfold flatModelStage1Loop; simp [hpH, hSW2]
    obtain ⟨c₀, c_cd, hLoadCD, eAH, hGCD, hpcCD, _, _, _, hC0Regs, hBit2CD, hPh2CD,
        hMem2CD, hMemOutCD, hqCD, htCD, hFrCD⟩ :=
      flatAdvHaltCode_exec_halt (spec := spec_out) (maxTime := maxTime) G_geom
        (flatCtrl_ne_sys 3 (by decide)) (flatCtrl_ne_sys 20 (by decide))
        (flatCtrl_ne_flatCtrl (c₁ := 20) (c₂ := 3) (by decide) (by decide) (by decide))
        (by omega) hProgHalt snap c_h hGH hpcH hAPtrLt
        (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega)
        (fun u hu => by rw [hmemH]; exact hMem2 u hu) (by unfold flatModelRemTime at hTimeL; omega)
    rw [hUnpEq] at hLoadCD hBit2CD
    dsimp only [RHS]; rw [eAH, hLoopEq]
    refine flatModel_chDone_exec E2 hOwn hd S uCDPC extractCtxPC hDisp2 hProgCD hProgExt
      hpJmpNext Rel_final postReserve extraSubTime extraSubQ x K_next qFuel rem tRem qPRem wPRem
      cap0 cap1 snap (decodeOrDefault false outBits) c₀ hInvPre hFitsSnap hLoadCD c_cd hGCD
      (hpcCD.trans hUCDPC)
      ((hFrCD (capReg 0) (by simp [capReg_ne_sys, capReg_ne_fA, flatCtrl])).trans ((hFrH (capReg 0) (by simp [capReg_ne_sys])).trans hC0L))
      ((hFrCD (capReg 1) (by simp [capReg_ne_sys, capReg_ne_fA, flatCtrl])).trans ((hFrH (capReg 1) (by simp [capReg_ne_sys])).trans hC1L))
      ((hFrCD fcBank2 (by simp [fcBank2, flatCtrl_ne_sys, flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 3), flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 20)])).trans ((hFrH fcBank2 (by simp [fcBank2, flatCtrl_ne_sys])).trans hBk2L))
      ((hFrCD fcFuel2P (by simp [fcFuel2P, flatCtrl_ne_sys, flatCtrl_ne_flatCtrl (c₁ := 9) (c₂ := 3), flatCtrl_ne_flatCtrl (c₁ := 9) (c₂ := 20)])).trans ((hFrH fcFuel2P (by simp [fcFuel2P, flatCtrl_ne_sys])).trans hF2L))
      ((hFrCD fcPaused (by simp [fcPaused, flatCtrl_ne_sys, flatCtrl_ne_flatCtrl (c₁ := 2) (c₂ := 3), flatCtrl_ne_flatCtrl (c₁ := 2) (c₂ := 20)])).trans ((hFrH fcPaused (by simp [fcPaused, flatCtrl_ne_sys])).trans hP0L))
      hBit2CD hPh2CD
      (fun i => ((hFrCD (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys, embFlatR2_ne_flatCtrl])).trans ((hFrH (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys])).trans (hR2Regs i))).trans (congrFun hC0Regs.symm i))
      hMem2CD
      (fun a h1 h2 => (hMemOutCD a (Or.inr (by omega))).trans (by rw [hmemH]; exact hZeroHiMem a h1 h2))
      (fun i h1 h2 => (hFrCD (fR i) (by simp [flatCtrl, (sysReg_ne_fR _ _ _).symm, fR_ne_fA])).trans ((hFrH (fR i) (by simp [(sysReg_ne_fR _ _ _).symm])).trans (hZeroHiFR i h1 h2)))
      (fun hS => by
        rw [← hT28 hS]
        exact unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j _ =>
          (hMemOutCD _ (Or.inr (by unfold topSlot28 slotBase; omega))).trans (by rw [hmemH]))
      hInSlot (by rw [hqCD, hqH]; exact hQL) (by unfold flatModelRemTime at hTimeL; omega) hCont
  · intro f ih s rem cap0 cap1' c_A c_L c_q ptr len outR outLen k gq remQ
      hFitsA hE _ hGQ hTA hQA hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hUnpLQ hDecQ
      hLenLeA hUnpEqG hLenEqG hRemPos hSrcEndQ hAnsFull hpcQ hmemQ hqQ htQ
      hAPQ hALQ hAOQ hRTQ hFrQ hAdvRegs hMem0
    rcases s with ⟨qFuel, tRem, qPRem, wPRem, snap⟩
    rcases hE with ⟨hFitsSnap, hInvPre, hFitFuel, hC0L, hC1L, hC1Eq, hBk2L, hF1L, hF2L, hP0L,
      hR2Regs, hMem2, hZeroHiMem, hZeroHiFR, hT28, hQL, hTimeL⟩
    rcases hC1Eq.symm with rfl
    obtain ⟨hkSite, hSiteEq⟩ := hSiteEx
    let rem' := Function.update rem (kindOf gq) (rem (kindOf gq) - 1)
    cases qFuel with
    | zero =>
        have hLoopEq : flatModelStage1Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R
            (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx (f + 1) c_A 0 snap =
            (do
              let (chBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R.chDoneP R.tCD snap [false]
              pure (decodeOrDefault dfltCtx chBits, FlatModelMid.done false snap')) := by
          unfold flatModelStage1Loop; simp [hpQ, hPreT, hFitQ, hDecQ]
        obtain ⟨c_fz, eFZ, hpcFZ, hdataFZ, hqFZ, htcFZ, htFZ⟩ :=
          flatAdvQBridgeCode_exec_zero (spec := spec_out) (maxTime := maxTime) hProgQB c_q
            hpcQ hGQ.hZero ((hFrQ fcFuel1P (by simp [fcFuel1P, flatCtrl_ne_sys])).trans hF1L)
            (by unfold flatModelRemTime at hTimeL; omega)
        have hGFZ := globalStateInv_of_data_eq hGQ hdataFZ htcFZ
        obtain ⟨c₀, c_cd, hLoadCD, eAH, hGCD, hpcCD, _, _, _, hC0Regs, hBit2CD, hPh2CD,
            hMem2CD, hMemOutCD, hqCD, htCD, hFrCD⟩ :=
          flatAdvHaltCode_exec_fuelZero (spec := spec_out) (maxTime := maxTime) G_geom
            (flatCtrl_ne_sys 3 (by decide)) (flatCtrl_ne_sys 20 (by decide))
            (flatCtrl_ne_flatCtrl (c₁ := 20) (c₂ := 3) (by decide) (by decide) (by decide))
            (by omega) hProgHalt snap c_fz hGFZ hpcFZ
            (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega)
            (fun u hu => by rw [hdataFZ, hmemQ]; exact hMem2 u hu) (by unfold flatModelRemTime at hTimeL; omega)
        dsimp only [RHS]; rw [eFZ, eAH, hLoopEq]
        refine flatModel_chDone_exec E2 hOwn hd S uCDPC extractCtxPC hDisp2 hProgCD hProgExt
          hpJmpNext Rel_final postReserve extraSubTime extraSubQ x K_next 0 rem tRem qPRem wPRem
          cap0 cap1 snap false c₀ hInvPre hFitsSnap hLoadCD c_cd hGCD (hpcCD.trans hUCDPC)
          ((hFrCD (capReg 0) (by simp [capReg_ne_sys, capReg_ne_fA, flatCtrl])).trans (by rw [hdataFZ]; exact (hFrQ (capReg 0) (by simp [capReg_ne_sys])).trans hC0L))
          ((hFrCD (capReg 1) (by simp [capReg_ne_sys, capReg_ne_fA, flatCtrl])).trans (by rw [hdataFZ]; exact (hFrQ (capReg 1) (by simp [capReg_ne_sys])).trans hC1L))
          ((hFrCD fcBank2 (by simp [fcBank2, flatCtrl_ne_sys, flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 3), flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 20)])).trans (by rw [hdataFZ]; exact (hFrQ fcBank2 (by simp [fcBank2, flatCtrl_ne_sys])).trans hBk2L))
          ((hFrCD fcFuel2P (by simp [fcFuel2P, flatCtrl_ne_sys, flatCtrl_ne_flatCtrl (c₁ := 9) (c₂ := 3), flatCtrl_ne_flatCtrl (c₁ := 9) (c₂ := 20)])).trans (by rw [hdataFZ]; exact (hFrQ fcFuel2P (by simp [fcFuel2P, flatCtrl_ne_sys])).trans hF2L))
          ((hFrCD fcPaused (by simp [fcPaused, flatCtrl_ne_sys, flatCtrl_ne_flatCtrl (c₁ := 2) (c₂ := 3), flatCtrl_ne_flatCtrl (c₁ := 2) (c₂ := 20)])).trans (by rw [hdataFZ]; exact (hFrQ fcPaused (by simp [fcPaused, flatCtrl_ne_sys])).trans hP0L))
          hBit2CD hPh2CD
          (fun i => ((hFrCD (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys, embFlatR2_ne_flatCtrl])).trans (by rw [hdataFZ]; exact (hFrQ (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys])).trans (hR2Regs i))).trans (congrFun hC0Regs.symm i))
          hMem2CD
          (fun a h1 h2 => (hMemOutCD a (Or.inr (by omega))).trans (by rw [hdataFZ, hmemQ]; exact hZeroHiMem a h1 h2))
          (fun i h1 h2 => (hFrCD (fR i) (by simp [flatCtrl, (sysReg_ne_fR _ _ _).symm, fR_ne_fA])).trans (by rw [hdataFZ]; exact (hFrQ (fR i) (by simp [(sysReg_ne_fR _ _ _).symm])).trans (hZeroHiFR i h1 h2)))
          (fun hS => by
            rw [← hT28 hS]
            exact unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j _ =>
              (hMemOutCD _ (Or.inr (by unfold topSlot28 slotBase; omega))).trans (by rw [hdataFZ, hmemQ]))
          hInSlot (by rw [hqCD, hqFZ, hqQ]; exact hQL) (by unfold flatModelRemTime at hTimeL; omega) hCont
    | succ qFuel' =>
        let contPre : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatModelCtx G r_A R.r) :=
          fun (outBits, snap') => match outBits with
          | true :: chBits =>
              let k' := (advQuerySitesAux 0 p_A).findIdx (fun s => s.1 == c_A.pc)
              pure (decodeOrDefault dfltCtx chBits, .paused gq snap' c_A f ptr len outR outLen k')
          | false :: respBits =>
              let ans := ws.game.decR gq respBits
              let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
              let wsB := packBits w bits
              let c_A' : RAMCfg r_A :=
                { pc := c_A.pc + 1
                  data := ⟨Function.update c_A.data.regs outLen bits.length,
                           writeWords c_A.data.mem (c_A.data.regs outR) wsB⟩
                  time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wsB.length
                  queries := c_A.queries + 1
                  touched := c_A.touched ∪
                    Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                    Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wsB.length) }
              if Fits w bits.length ∧ Fits w (c_A.data.regs outR + wsB.length) then
                if c_A'.time ≤ T_A then
                  flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game)
                    ws.game.decR dfltCtx f c_A' qFuel' snap'
                else do
                  let (chBits, snap'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                    R.chDoneP R.tCD snap' [false]
                  pure (decodeOrDefault dfltCtx chBits, .done false snap'')
              else do
                let (chBits, snap'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.chDoneP R.tCD snap' [false]
                pure (decodeOrDefault dfltCtx chBits, .done false snap'')
          | [] => pure (zeroPrefixCtx, (FlatModelMid.aborted : FlatModelMid G r_A R.r))
        have hLoopEq : flatModelStage1Loop (Pt := Pt) (ℓ := ℓ) w T_A p_A R
            (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx (f + 1) c_A (qFuel' + 1) snap =
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) snap (BitCodec.encode gq) >>= contPre) := by
          conv_lhs => unfold flatModelStage1Loop
          simp only [hpQ, hPreT, hFitQ, hDecQ, ↓reduceIte, contPre]
        have hQLenSlot : wordsFor w (c_A.data.regs len) ≤ slotWords :=
          le_trans (wordsFor_mono w (by omega : c_A.data.regs len ≤ n_A + nAns_A + 1)) S.hSlotQA
        have hFitFuel' : Fits w qFuel' := by unfold Fits at hFitFuel ⊢; omega
        obtain ⟨⟨c₀_pre, hLoadPre, hHPre⟩, hCPre⟩ := S.hPre qFuel' rem tRem qPRem wPRem snap gq hInvPre hRemPos (by omega)
        have hCanonPre := hCPre c₀_pre hLoadPre
        obtain ⟨h1Lt, hDisp1Eq⟩ := hDisp1
        obtain ⟨c_br, eBr, hGBr, hpcBr, hF1Br, hSOBr, hSRBr, hSLBr, hPh1Br, hRegsC0Pre, hMem2Br, hMemBrOut2S0,
            hSlot0Br, hqBr, htBr, hFrBrCtrl, hFrBrCap, _, hFrBrR2, hFrBrAdv, hFrBrFR⟩ :=
          flatAdvQBridge_exec_pos_clean (G := G) (spec_out := spec_out) (maxTime := maxTime) (_outLen := outLen)
            (fuel := qFuel') (advEnd := 2 * bankSz w) (fuelIdx := 8) (phIdx := 20)
            (hFuelIdx := by decide) (hPhIdx := by decide) G_geom (by omega)
            (by decide) (by decide) (by decide) (by omega) hProgQB hLoadPre hGQ hpcQ hmemQ
            hAPQ hALQ hAOQ hRTQ hFrQ hUnpLQ hUnpEqG hLenEqG hF1L hFitFuel'
            (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega)
            hSrcEndQ hQLenSlot (by have := wordsFor_mono w hLenLeA; have := S.hBankQA; omega)
            (by have hF := S.hFitQA; unfold Fits at hF ⊢; omega) hMem2
            (by unfold flatModelRemTime at hTimeL; omega)
        dsimp only [RHS]; rw [eBr, hLoopEq]
        have hEvalPre : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) snap (BitCodec.encode gq) =
            (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK ws.game gq) (stepFuel w R.tPre R.tPreK ws.game gq) c₀_pre >>=
              fun res => match res with
                | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩)
                | none => pure ([], RAMSnapshot.empty R.r)) := by
          unfold evalRAMPhase ramRunPhase; simp only [hLoadPre, bind_assoc]
          exact bind_congr fun res => by cases res <;> simp
        rw [hEvalPre, bind_assoc, simulateQ_bind, foldSub_bind]
        have hBindPreK : (fun (res : Option (List Bool × RAMCfg R.r)) (_ : Unit) =>
            foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx)) (fun o _ => K_next o)
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                ((match res with
                  | some (out, c') => pure (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot R.r))
                  | none => pure ([], RAMSnapshot.empty R.r)) >>= contPre)) ()) =
            (fun (res : Option (List Bool × RAMCfg R.r)) (_ : Unit) => match res with
              | some (outBits, c₀') =>
                  foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx)) (fun o _ => K_next o)
                    (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                      (contPre (outBits, ⟨c₀'.data, c₀'.touched⟩))) ()
              | none => K_next (zeroPrefixCtx, (FlatModelMid.aborted : FlatModelMid G r_A R.r))) := by
          funext res _; cases res <;> simp [pure_bind, simulateQ_pure, foldSub_pure, contPre]
        rw [hBindPreK]
        have hAdvQMul : flatModelAdvQCost w n_A nAns_A p_A * (Q_A - c_A.queries) =
            flatModelAdvQCost w n_A nAns_A p_A + flatModelAdvQCost w n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) := by
          have hEqQ : Q_A - c_A.queries = 1 + (Q_A - (c_A.queries + 1)) := by omega
          rw [hEqQ, Nat.mul_add, Nat.mul_one]
        refine E2.exec 1 h1Lt (by decide) uPrePC preAbortChkPC R.handlePreP hDisp1Eq S.hPreSitesFit
          (flatModelDispR_ge_pre R) hProgPre
          (tReserve := flatModelSessStepCost n_sess nAns_sess R * Q_G_tot + (T_A - c_A.time) +
            flatModelAdvQCost w n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) +
            (16480 + 63 * n_A + 21 * nAns_A + 11 * (nAns_A / w) +
              2 * advDispFuel (advQuerySitesAux 0 p_A).length + 11 * (nChMax / w) + extraSubTime + postReserve) + 32)
          Rel_final (K_next (flatModelDfltCtx G r_A R.r dfltCtx))
          (fun outBits c₀' => foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx))
            (fun o _ => K_next o) (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (contPre (outBits, ⟨c₀'.data, c₀'.touched⟩))) ())
          (K_next (zeroPrefixCtx, (FlatModelMid.aborted : FlatModelMid G r_A R.r)))
          (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (S.hInvW.1 _ _ _ _ _ _ hInvPre)
          snap (BitCodec.encode gq) c₀_pre hLoadPre hFitsSnap hHPre hCanonPre cap0 cap1 c_br
          hGBr (hpcBr.trans hUPrePC)
          ((hFrBrCap 0).trans hC0L) ((hFrBrCap 1).trans hC1L)
          ((hFrBrCtrl 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBk2L)
          hPh1Br (fun i => ((hFrBrR2 hr₂ i).trans (hR2Regs i)).trans (by rw [hRegsC0Pre])) hMem2Br
          (by unfold flatModelRemTime at hTimeL; rw [hAdvQMul] at hTimeL; unfold flatModelAdvQCost at hTimeL ⊢; omega) ?_
        intro outBits c₀' tU qP wP cap0' c_ex hPostPre hFitsC0' htU hqP hwP hGEx hpcEx hC0Ex hC1Ex
          hALEx hAPGeEx hAPEndEx hUnpEx hR2Ex hMem2Ex hFrEx hMemOutEx hQEx hTimeEx
        obtain ⟨_, _, _, _, hMatchOut⟩ := hPostPre
        have hNoOw : E2.PL.hasOwner = true → False := fun h => by rw [hOwn] at h; cases h
        have hFrCtrlPre : ∀ (ci : ℕ) (hci : ci < 32), ci ≠ 0 →
            c_ex.data.regs (flatCtrl ci hci) = c_br.data.regs (flatCtrl ci hci) := fun ci hci hne0 =>
          hFrEx (flatCtrl ci hci) (isHubSavedReg_flatCtrl 0 ci hci)
            (flatCtrl_ne_flatCtrl (c₁ := ci) (c₂ := 0) hci (by decide) hne0) (fun h => (hNoOw h).elim)
            (flatCtrl_ne_sys ci hci 10 (by decide)) (by unfold flatCtrl regHubCaller; exact (fR_ne_fA _ _).symm)
            (flatCtrl_ne_sys ci hci 13 (by decide)) (fun i => (embFlatR2_ne_flatCtrl hr₂ i ci hci).symm)
        have hAdvPre : ∀ j : Fin r_A, c_ex.data.regs (fAAdv j) = c_A.data.regs j := fun j =>
          (hFrEx (fAAdv j) (isHubSavedReg_fA hrChain 0 _) (flatCtrl_ne_fAAdv 0 (by decide) j).symm (fun h => (hNoOw h).elim)
            (fAAdv_ne_sysReg j 10 (by decide)) (by unfold fAAdv fAShift regHubCaller; exact (fR_ne_fA _ _).symm)
            (fAAdv_ne_sysReg j 13 (by decide)) (fun i => (embFlatR2_ne_fAAdv hr₂ i j).symm)).trans
            ((hFrBrAdv j).trans (hAdvRegs j))
        have hMem0Ex : ∀ u < 2 * bankSz w, c_ex.data.mem u = c_A.data.mem u := fun u hu =>
          (hMemOutEx u (Or.inl (by omega))).trans ((hMemBrOut2S0 u (Or.inl hu)).trans (hMem0 u hu))
        have hZeroHiMemEx : ∀ a, 4 * bankSz w ≤ a → a < 12 * bankSz w → c_ex.data.mem a = 0 := fun a h1 h2 =>
          (hMemOutEx a (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))).trans
            ((hMemBrOut2S0 a (Or.inr (Or.inr (by have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); omega)))).trans
              (hZeroHiMem a h1 h2))
        have hZeroHiFREx : ∀ i : Fin rChain, 128 ≤ i.val → i.val < 128 + 256 * depth →
            c_ex.data.regs (fR i) = 0 := fun i h1 h2 =>
          (hFrEx (fR i) (isHubSavedReg_fR hrChain 0 i (by omega) (by omega))
            (by unfold fcHybSaveOut flatCtrl; exact fR_ne_fA i _) (fun h => (hNoOw h).elim)
            ((sysReg_ne_fR 10 (by decide) i).symm)
            (by intro hEq; have := congrArg Fin.val (fR_injective hEq); dsimp [regHubCaller] at this; omega)
            ((sysReg_ne_fR 13 (by decide) i).symm) (fun j => fR_ne_fA i _)).trans
            ((hFrBrFR i).trans (hZeroHiFR i h1 h2))
        have hSlot0Ex : unpackWords w c_ex.data.mem (flatSlot w slotWords 0) (c_A.data.regs len) = BitCodec.encode gq := by
          rw [← hSlot0Br]
          refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len) fun j hj => ?_
          have := flatSlot_ge_three_bank w slotWords 0; have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide)
          exact hMemOutEx _ (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩))
        have hMemT28Ex : ∀ j < wordsFor w inBitLen, c_ex.data.mem (topSlot28 w slotWords + j) = c_L.data.mem (topSlot28 w slotWords + j) := fun j _ =>
          (hMemOutEx _ (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega)))).trans
            (hMemBrOut2S0 _ (Or.inr (Or.inr (by have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); unfold topSlot28 slotBase; omega))))
        cases outBits with
        | nil =>
            let c_ab0 := RAMCfg.mk abortStage1PC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
            have eAbBr : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_ab0 := by
              simpa [c_ab0, hpcEx] using exec_branch_eq_true (spec := spec_out) (maxTime := maxTime)
                c_ex (by rw [hpcEx]; exact hpAbChk) (by rw [hALEx, hGEx.hZero]; rfl) (by omega)
            have hW768Le : wordsFor w 768 ≤ 768 := wordsFor_le_self w 768
            obtain ⟨c_nxt, eAb, hGNxt, hpcN, hP2N, hCtxN, hMemAbOut, hT28N, hqN, htN, hFrNxtAb⟩ :=
              flatAbortStage1_exec (spec_out := spec_out) (maxTime := maxTime) G_geom S.hSlot768
                hProgAbZero hpAbSet hpAbJmp x c_ab0
                ⟨hGEx.hZero, hGEx.hOne, hGEx.hW, hGEx.hMemFits, hGEx.hTouched, hGEx.hCapsFit⟩ rfl
                (fun hS => (unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j hj => hMemT28Ex j hj).trans (hT28 hS))
                (by dsimp [c_ab0]; omega)
            rw [eAbBr, eAb]; simp only [contPre, simulateQ_pure, foldSub_pure]
            let o : FlatModelCtx G r_A R.r := (zeroPrefixCtx, .aborted)
            have hInitAb : InitBelow w (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
                (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
                p_A kindOf R hr₂ InvPaused InvDone o) depth c_nxt :=
              ⟨⟨⟨(hFrNxtAb fcBank2 (flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 2) (by decide) (by decide) (by decide)) (flatCtrl_ne_sys 6 (by decide) 16 (by decide)) (flatCtrl_ne_sys 6 (by decide) 17 (by decide))).trans ((hFrCtrlPre 6 (by decide) (by decide)).trans ((hFrBrCtrl 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBk2L)),
                 (hFrNxtAb fcFuel2P (flatCtrl_ne_flatCtrl (c₁ := 9) (c₂ := 2) (by decide) (by decide) (by decide)) (flatCtrl_ne_sys 9 (by decide) 16 (by decide)) (flatCtrl_ne_sys 9 (by decide) 17 (by decide))).trans ((hFrCtrlPre 9 (by decide) (by decide)).trans ((hFrBrCtrl 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hF2L)),
                 hP2N⟩, hCtxN⟩,
               fun a h1 h2 => (hMemAbOut a (by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega); omega)).trans (hZeroHiMemEx a h1 (by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega); omega)),
               fun i h1 h2 => (hFrNxtAb (fR i) (fR_ne_fA i _) ((sysReg_ne_fR 16 (by decide) i).symm) ((sysReg_ne_fR 17 (by decide) i).symm)).trans (hZeroHiFREx i h1 h2)⟩
            refine hCont o cap0' cap1 c_nxt hGNxt hInitAb hpcN
              ((hFrNxtAb (capReg 0) (capReg_ne_fA 0 _) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))).trans hC0Ex)
              ((hFrNxtAb (capReg 1) (capReg_ne_fA 1 _) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide)) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))).trans hC1Ex)
              rfl hT28N (by unfold flatModelMinCost; dsimp [o, c_ab0] at htN ⊢; omega)
              (by dsimp [c_ab0] at hqN; rw [hqN, hQEx, hqBr, hqQ]; omega)
        | cons tag tl =>
            let c_ex1 := RAMCfg.mk preExitPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
            have eAbSkip : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_ex1 := by
              simpa [c_ex1, hpcEx, hPreExEq] using exec_branch_eq_false (spec := spec_out)
                (maxTime := maxTime) c_ex (by rw [hpcEx]; exact hpAbChk) (by rw [hALEx, hGEx.hZero]; simp) (by omega)
            have hGEx1 : GlobalStateInv w c_ex1 := ⟨hGEx.hZero, hGEx.hOne, hGEx.hW, hGEx.hMemFits, hGEx.hTouched, hGEx.hCapsFit⟩
            cases tag with
            | true =>
                obtain ⟨hChLen, ⟨ctx, remCtx, hDecCtx⟩, hInvPaused⟩ := hMatchOut
                have hTlSlot : wordsFor w tl.length ≤ slotWords := le_trans (wordsFor_mono w hChLen) S.hSlotCh
                have hFitOutLen : Fits w (c_ex1.data.regs regALen) := by
                  change Fits w (c_ex.data.regs regALen); rw [hALEx]; simp only [List.length_cons]; have hFC := S.hFitCh; unfold Fits at hFC ⊢; omega
                obtain ⟨c_pe, ePE, hGPE, hpcPE, hAPPE, hALPE, hFP1, _, hmemPE, hqPE, htPE, hFrPE⟩ :=
                  flatPreExitCode_exec (spec := spec_out) (maxTime := maxTime) G_geom hProgPreEx
                    true tl c_ex1 hGEx1 rfl (by rw [hALEx]; exact hUnpEx)
                    (by change c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ _; rw [hALEx]; exact hAPEndEx)
                    hTlSlot hFitOutLen (by have : tl.length / w ≤ nChMax / w := Nat.div_le_div_right hChLen; dsimp [c_ex1]; omega)
                have hDecUnp : BitCodec.decode (α := PrefixCtx) (unpackWords w c_pe.data.mem (c_pe.data.regs regAPtr) tl.length) = some (ctx, remCtx) := by
                  rw [hAPPE, hmemPE, unpackWords_writeWords_packBits hw0]; exact hDecCtx
                have hSrcLt3 : c_pe.data.regs regAPtr + wordsFor w 768 ≤ 4 * bankSz w := by
                  rw [hAPPE]; have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); have := S.hSlot768; omega
                have hT28PE : saveTopSlot28 = true →
                    unpackWords w c_pe.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x := fun hS => by
                  rw [← hT28 hS]
                  refine unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j hj => ?_
                  rw [hmemPE, writeWords_out _ _ _ _ (Or.inr (by rw [packBits_length hw0]; have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); unfold topSlot28 slotBase; omega))]
                  exact hMemT28Ex j hj
                obtain ⟨c_nxt, eExt, hGNxt, hpcNxt, hCtxNxt, hMemExtOut, hT28Nxt, hqNxt, htNxt, hFrExt⟩ :=
                  flatExtractCtx_and_jump_exec (spec_out := spec_out) (maxTime := maxTime) G_geom S.hSlot768 hInSlot
                    hProgExt hpJmpNext x ctx remCtx tl.length c_pe hGPE (by simpa using hpcPE) hSrcLt3 hDecUnp hT28PE
                    (by have : tl.length / w ≤ nChMax / w := Nat.div_le_div_right hChLen; dsimp [c_ex1] at htPE; omega)
                rw [eAbSkip, ePE, eExt]; simp only [contPre, simulateQ_pure, foldSub_pure]
                have hDecEq : decodeOrDefault dfltCtx tl = ctx := by unfold decodeOrDefault; rw [hDecCtx]
                have hFindK : (advQuerySitesAux 0 p_A).findIdx (fun s => s.1 == c_A.pc) = k :=
                  advQuerySitesAux_findIdx_eq 0 p_A k hkSite c_A.pc ptr len outR outLen hSiteEq
                rw [hDecEq, hFindK]
                let o : FlatModelCtx G r_A R.r := (ctx, .paused gq ⟨c₀'.data, c₀'.touched⟩ c_A f ptr len outR outLen k)
                have hFrCtrlP : ∀ (ci : ℕ) (hci : ci < 32), ci ≠ 0 → ci ≠ 2 →
                    c_nxt.data.regs (flatCtrl ci hci) = c_br.data.regs (flatCtrl ci hci) := fun ci hci n0 n2 =>
                  (hFrExt _ (by simp [flatCtrl_ne_sys])).trans
                    ((hFrPE _ (by simp [fcPaused, flatCtrl_ne_sys, flatCtrl_ne_flatCtrl (c₁ := ci) (c₂ := 2) hci (by decide) n2])).trans (hFrCtrlPre ci hci n0))
                have hMemPOut3 : ∀ a, a < 3 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 3) ∨
                    (4 * bankSz w ≤ a ∧ a < 12 * bankSz w) → c_nxt.data.mem a = c_ex.data.mem a := fun a ha => by
                  rw [hMemExtOut a (by have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); rcases ha with h1 | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega), hmemPE]
                  rcases ha with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact writeWords_out _ _ _ a (Or.inl (by have := flatSlot_ge_three_bank w slotWords 3; omega))
                  · exact writeWords_out _ _ _ a (Or.inl h2)
                  · exact writeWords_out _ _ _ a (Or.inr (by rw [packBits_length hw0]; have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega))
                have hInitP : InitBelow w (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
                    (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
                    p_A kindOf R hr₂ InvPaused InvDone o) depth c_nxt :=
                  ⟨⟨⟨(hFrCtrlP 6 (by decide) (by decide) (by decide)).trans ((hFrBrCtrl 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBk2L),
                     (hFrCtrlP 9 (by decide) (by decide) (by decide)).trans ((hFrBrCtrl 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hF2L),
                     (hFrExt fcPaused (by simp [fcPaused, flatCtrl_ne_sys])).trans (hFP1 rfl),
                     fun i => (hFrExt (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys])).trans ((hFrPE (embFlatR2 hr₂ i) (by simp [fcPaused, embFlatR2_ne_sys, embFlatR2_ne_flatCtrl])).trans (hR2Ex i)),
                     fun u hu => (hMemPOut3 _ (Or.inl (by omega))).trans (hMem2Ex u hu),
                     fun j => (hFrExt (fAAdv j) (by simp [fAAdv_ne_sysReg])).trans ((hFrPE (fAAdv j) (by simp [fcPaused, fAAdv_ne_sysReg, (flatCtrl_ne_fAAdv _ _ _).symm])).trans (hAdvPre j)),
                     fun u hu => (hMemPOut3 _ (Or.inl (by omega))).trans (hMem0Ex u hu),
                     (hFrCtrlP 10 (by decide) (by decide) (by decide)).trans hSOBr,
                     (hFrCtrlP 11 (by decide) (by decide) (by decide)).trans hSRBr,
                     (hFrCtrlP 12 (by decide) (by decide) (by decide)).trans hSLBr,
                     by rw [← hSlot0Ex]; refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len) fun j hj =>
                          hMemPOut3 _ (Or.inr (Or.inl ⟨by unfold flatSlot; omega, by unfold flatSlot; omega⟩)),
                     hFitsC0', hFitsA, ⟨rem', tRem - tU, qPRem - qP, wPRem - wP, by omega, hInvPaused, hAnsFull⟩,
                     ⟨hkSite, hSiteEq⟩, hpQ, hLenEqG, by omega, hPreT, hQA1, hFitQ, hIcoQ⟩, hCtxNxt⟩,
                   fun a h1 h2 => (hMemPOut3 a (Or.inr (Or.inr ⟨h1, by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega); omega⟩))).trans (hZeroHiMemEx a h1 (by have : (4 + depth) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega); omega)),
                   fun i h1 h2 => (hFrExt (fR i) (by simp [(sysReg_ne_fR _ _ _).symm])).trans ((hFrPE (fR i) (by simp [fcPaused, flatCtrl, (sysReg_ne_fR _ _ _).symm, fR_ne_fA])).trans (hZeroHiFREx i h1 h2))⟩
                have hMinCost := flatModelMinCost_paused_le (w := w) (callerBase := callerBase) (T_A := T_A) (Q_A := Q_A)
                  (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (Q_G_tot := Q_G_tot) (n_A := n_A) (nAns_A := nAns_A)
                  (n_sess := n_sess) (nAns_sess := nAns_sess) (ans_A := ans_A) (p_A := p_A) (kindOf := kindOf) (R := R)
                  (InvPaused := InvPaused) (InvDone := InvDone) (ctx := ctx) (gq := gq) (c_A := c_A) (fuelA := f)
                  (ptr := ptr) (len := len) (outR := outR) (outLen := outLen) (k := k) (by omega) hInvPaused hAnsFull
                refine hCont o cap0' cap1 c_nxt hGNxt hInitP hpcNxt
                  ((hFrExt (capReg 0) (by simp [capReg_ne_sys])).trans ((hFrPE (capReg 0) (by simp [capReg_ne_sys, capReg_ne_fA, fcPaused, flatCtrl])).trans hC0Ex))
                  ((hFrExt (capReg 1) (by simp [capReg_ne_sys])).trans ((hFrPE (capReg 1) (by simp [capReg_ne_sys, capReg_ne_fA, fcPaused, flatCtrl])).trans hC1Ex))
                  rfl hT28Nxt
                  (by unfold flatModelRemTime at hMinCost; rw [hAdvQMul] at hMinCost
                      have hAdvCostEq : flatModelAdvQCost w n_A nAns_A p_A = 90 + 63 * n_A + 21 * nAns_A + 11 * (nAns_A / w) + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
                      have : tl.length / w ≤ nChMax / w := Nat.div_le_div_right hChLen
                      dsimp only [o, c_ex1] at htPE ⊢; omega)
                  (by dsimp only [c_ex1] at hqPE; rw [hqNxt, hqPE, hQEx, hqBr, hqQ]; omega)
            | false =>
                obtain ⟨hRespLen, hPairEnc, hInvNext⟩ := hMatchOut
                have hRespLenMax : tl.length ≤ nAns_A := le_trans hRespLen (S.hAnsALe gq)
                have hShortA : ShortAnsAt G ans_A gq (ws.game.decR gq tl) := shortAnsAt_of_pair_encode_append hRespLen hPairEnc
                obtain ⟨hFitBits, hFitOut, hTA', hOutIco, hHNext, hCNext, hKNext⟩ := hAnsFull (ws.game.decR gq tl) hShortA
                have hTlSlot : wordsFor w tl.length ≤ slotWords := le_trans (wordsFor_mono w (by omega : tl.length ≤ n_A + nAns_A + 1)) S.hSlotQA
                have hFitOutLen : Fits w (c_ex1.data.regs regALen) := by
                  change Fits w (c_ex.data.regs regALen); rw [hALEx]; simp only [List.length_cons]; have hFQ := S.hFitQA; unfold Fits at hFQ ⊢; omega
                obtain ⟨c_pe, ePE, hGPE, hpcPE, hAPPE, hALPE, _, hFP0, hmemPE, hqPE, htPE, hFrPE⟩ :=
                  flatPreExitCode_exec (spec := spec_out) (maxTime := maxTime) G_geom hProgPreEx
                    false tl c_ex1 hGEx1 rfl (by rw [hALEx]; exact hUnpEx)
                    (by change c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ _; rw [hALEx]; exact hAPEndEx)
                    hTlSlot hFitOutLen (by have : tl.length / w ≤ nAns_A / w := Nat.div_le_div_right hRespLenMax; unfold flatModelAdvQCost at hAdvQMul; dsimp [c_ex1]; omega)
                have hFrCtrlPE : ∀ (ci : ℕ) (hci : ci < 32), ci ≠ 0 → ci ≠ 2 →
                    c_pe.data.regs (flatCtrl ci hci) = c_br.data.regs (flatCtrl ci hci) := fun ci hci n0 n2 =>
                  (hFrPE _ (by simp [fcPaused, flatCtrl_ne_sys, flatCtrl_ne_flatCtrl (c₁ := ci) (c₂ := 2) hci (by decide) n2])).trans (hFrCtrlPre ci hci n0)
                have hMemPEOut3 : ∀ a, a < 3 * bankSz w ∨ 4 * bankSz w ≤ a → c_pe.data.mem a = c_ex.data.mem a := fun a ha => by
                  rw [hmemPE]
                  rcases ha with h1 | h1
                  · exact writeWords_out _ (flatSlot w slotWords 3) _ a (Or.inl (by have := flatSlot_ge_three_bank w slotWords 3; omega))
                  · exact writeWords_out _ (flatSlot w slotWords 3) _ a (Or.inr (by rw [packBits_length hw0]; have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega))
                obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, hqN, htN⟩ :=
                  flatAdvQRet_disp_exec (G := G) (spec_out := spec_out) (maxTime := maxTime) (advEnd := 2 * bankSz w)
                    G_geom (by omega) S.hASitesFit hProgQR hDispAdvProg hFitsA hkSite hSiteEq hPairEnc hFitBits hOutIco
                    (S.hGameQPos gq) hGPE (by simpa using hpcPE)
                    ((hFrCtrlPE 10 (by decide) (by decide) (by decide)).trans hSOBr)
                    ((hFrCtrlPE 11 (by decide) (by decide) (by decide)).trans hSRBr)
                    ((hFrCtrlPE 12 (by decide) (by decide) (by decide)).trans (hSLBr.trans hLenEqG))
                    hALPE (hLenEqG ▸ hQLenSlot)
                    (by rw [hAPPE]; have := flatSlot_ge_three_bank w slotWords 3; omega)
                    (by rw [hAPPE]; have := flatSlot_end_le_four_bank G_geom (s := 3) (by decide); omega)
                    (by rw [← hLenEqG, ← hSlot0Ex]
                        refine unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len) fun j hj => by
                          rw [hmemPE, writeWords_out _ (flatSlot w slotWords 3) _ _ (Or.inl (by unfold flatSlot; omega))])
                    (by rw [hAPPE, hmemPE]; exact unpackWords_writeWords_packBits hw0 _ _ _)
                    (fun j => (hFrPE (fAAdv j) (by simp [fcPaused, fAAdv_ne_sysReg, (flatCtrl_ne_fAAdv _ _ _).symm])).trans (hAdvPre j))
                    (fun u hu => (hMemPEOut3 u (Or.inl (by omega))).trans (hMem0Ex u hu))
                    (by have : tl.length / w ≤ nAns_A / w := Nat.div_le_div_right hRespLenMax
                        unfold flatModelAdvQCost at hAdvQMul; dsimp [c_ex1] at htPE; omega)
                rw [eAbSkip, ePE, eRet]
                dsimp only [contPre]; simp only [hFitBits, hFitOut, and_self, hTA', ↓reduceIte]
                have hFrAllC : ∀ (ci : ℕ) (hci : ci < 32), ci ≠ 0 → ci ≠ 2 →
                    c_next.data.regs (flatCtrl ci hci) = c_br.data.regs (flatCtrl ci hci) := fun ci hci n0 n2 =>
                  (hFrN _ (by simp [flatCtrl_ne_sys, flatCtrl_ne_fAAdv])).trans (hFrCtrlPE ci hci n0 n2)
                exact ih (qFuel', tRem - tU, qPRem - qP, wPRem - wP, ⟨c₀'.data, c₀'.touched⟩) rem' cap0' cap1 _ c_next
                  hFitsA' hHNext hCNext hKNext hGN hpcN hAdvN hMem0N
                  ⟨hFitsC0', hInvNext, hFitFuel',
                   (hFrN (capReg 0) (by simp [capReg_ne_sys, (fAAdv_ne_capReg _ _).symm])).trans ((hFrPE (capReg 0) (by simp [capReg_ne_sys, capReg_ne_fA, fcPaused, flatCtrl])).trans hC0Ex),
                   (hFrN (capReg 1) (by simp [capReg_ne_sys, (fAAdv_ne_capReg _ _).symm])).trans ((hFrPE (capReg 1) (by simp [capReg_ne_sys, capReg_ne_fA, fcPaused, flatCtrl])).trans hC1Ex), rfl,
                   (hFrAllC 6 (by decide) (by decide) (by decide)).trans ((hFrBrCtrl 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBk2L),
                   (hFrAllC 8 (by decide) (by decide) (by decide)).trans hF1Br,
                   (hFrAllC 9 (by decide) (by decide) (by decide)).trans ((hFrBrCtrl 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hF2L),
                   (hFrN fcPaused (by simp [fcPaused, flatCtrl_ne_sys, flatCtrl_ne_fAAdv])).trans ((hFP0 rfl).trans ((hFrCtrlPre 2 (by decide) (by decide)).trans ((hFrBrCtrl 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hP0L))),
                   fun i => (hFrN (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys, embFlatR2_ne_fAAdv])).trans ((hFrPE (embFlatR2 hr₂ i) (by simp [fcPaused, embFlatR2_ne_sys, embFlatR2_ne_flatCtrl])).trans (hR2Ex i)),
                   fun u hu => (hMemNOut0 _ (by omega)).trans ((hMemPEOut3 _ (Or.inl (by omega))).trans (hMem2Ex u hu)),
                   fun a h1 h2 => (hMemNOut0 a (by omega)).trans ((hMemPEOut3 a (Or.inr h1)).trans (hZeroHiMemEx a h1 h2)),
                   fun i h1 h2 => (hFrN (fR i) (by simp [fAAdv, fAShift, (sysReg_ne_fR _ _ _).symm, fR_ne_fA])).trans ((hFrPE (fR i) (by simp [fcPaused, flatCtrl, (sysReg_ne_fR _ _ _).symm, fR_ne_fA])).trans (hZeroHiFREx i h1 h2)),
                   fun hS => by
                     rw [← hT28 hS]
                     refine unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j hj =>
                       (hMemNOut0 _ (by unfold topSlot28 slotBase; omega)).trans ((hMemPEOut3 _ (Or.inr (by unfold topSlot28 slotBase; omega))).trans (hMemT28Ex j hj)),
                   by rw [hqN, hqPE, hQEx, hqBr, hqQ]; omega,
                   by have : tl.length / w ≤ nAns_A / w := Nat.div_le_div_right hRespLenMax
                      have hAdvCostEq : flatModelAdvQCost w n_A nAns_A p_A = 90 + 63 * n_A + 21 * nAns_A + 11 * (nAns_A / w) + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
                      unfold flatModelRemTime; dsimp only [c_ex1] at hTA' htPE htN ⊢; omega⟩

end ModelStage1Priv

set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Full Stage-1 execution (`flatModelProl_exec`), proving `TopPrologue.exec` for both `isCoin = false`
and `isCoin = true` at any `depth ≤ 8`. -/
theorem flatModelProl_exec {ιG ιT ιOut : Type}
    {G : OracleSpec ιG} {T : OracleSpec ιT} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {In_top : Type} [BitCodec In_top]
    {ℓ r_A K w slotWords inBitLen T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
      nChMax n_sess nAns_sess depth callerBase extraSubTime extraSubQ : ℕ}
    {ans_A : G.Domain → ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {saveTopSlot28 : Bool}
    {p_A : RAMProgram r_A} {dOut : Bool} {kindOf : G.Domain → Fin K} {counts : Fin K → ℕ}
    {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
    {ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool}
    {dfltCtx : PrefixCtx} {flip : Bool}
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) = Subtype.val <$> HE.simMPrim pq)
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    {β : Type} {maxTime abortPC dPC faultPC basePC nextPC : ℕ}
    {preRets postRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (preRets ++ flatModelProlRetTargets saveTopSlot28 p_A R basePC ++ postRets) faultPC p)
    (hPreLen : preRets.length = callerBase)
    (hCallerFit : Fits w (preRets.length + 1 + postRets.length))
    (hProg : ProgAt p basePC
      (flatModelProlCode w slotWords inBitLen qFuel₁ qFuel₂ callerBase saveTopSlot28 HE.isCoin
        p_A R hr₂ basePC nextPC (dPC + queryDispatchLen mode) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (postReserve : ℕ)
    (K_next : FlatModelCtx G r_A R.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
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
      (flatModelTotalTime w callerBase inBitLen T_A Q_A T_R_tot Q_P_tot Q_G_tot W_P_tot
        n_A nAns_A nChMax n_sess nAns_sess saveTopSlot28 p_A R + extraSubTime) +
      postReserve ≤ maxTime)
    (hCont : ∀ (o : FlatModelCtx G r_A R.r) (cap0' cap1' : ℕ)
      (c_next : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      GlobalStateInv w c_next →
      InitBelow w (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone o) depth c_next →
      c_next.pc = nextPC →
      c_next.data.regs (capReg 0) = cap0' →
      c_next.data.regs (capReg 1) = cap1' →
      cap1' = cap1 →
      (saveTopSlot28 = true →
        unpackWords w c_next.data.mem (topSlot28 w slotWords) inBitLen = BitCodec.encode x) →
      c_next.time + (flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A
        p_A kindOf R InvPaused InvDone o + extraSubTime) + postReserve ≤ maxTime →
      c_next.queries + (Q_P_tot + extraSubQ) ≤ 2 * Q_P_tot + extraSubQ →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_next))
        (K_next o)) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (ramExec (spec := spec_out) w p maxTime c_prol))
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
        (flatModelStage1Comp liftMP w T_A qFuel₁ p_A R ws dfltCtx) >>= K_next) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFitCB : Fits w callerBase := by unfold Fits at hCallerFit ⊢; omega
  rw [flatModelStage1Comp, flatLiftStage1ToOut_eq_foldSub HE liftMP hLiftRes (ansSess := ansSess)]
  unfold flatModelProlCode at hProg; dsimp only at hProg
  let preLen := if saveTopSlot28 then 17 else 0
  let setupPC := basePC + preLen
  let loadInitPC := setupPC + 5
  let uInitPC := loadInitPC + 2
  let loadAdvPC := uInitPC + relocCallUnit2ALen R.initP
  let advBasePC := loadAdvPC + 2
  let advQBridgePC := advBasePC + advUnitLenF p_A
  let uPrePC := advQBridgePC + 56
  let preAbortChkPC := uPrePC + relocCallUnit2ALen R.handlePreP
  let preExitPC := preAbortChkPC + 1
  let advQRetPC := preExitPC + 64
  let advHaltPC := advQRetPC + 52
  let uCDPC := advHaltPC + 12
  let extractCtxPC := uCDPC + relocCallUnit2ALen R.chDoneP
  let jmpNextPC := extractCtxPC + 26
  let abortStage1PC := jmpNextPC + 1
  let primCallPC := abortStage1PC + 8
  let r2DispIdxPC := primCallPC + 69
  let dispPCs := [relocCallDispPC2 uInitPC R.initP, relocCallDispPC2 uPrePC R.handlePreP,
    relocCallDispPC2 uCDPC R.chDoneP]
  obtain ⟨hP0_17, hPIdx0⟩ := ProgAt.split_append hProg
  obtain ⟨hP0_16, hPHyb0⟩ := ProgAt.split_append hP0_17
  obtain ⟨hP0_15, hPAbTail0⟩ := ProgAt.split_append hP0_16
  obtain ⟨hP0_14, hPAbZero0⟩ := ProgAt.split_append hP0_15
  obtain ⟨hP0_13, hPJmp10⟩ := ProgAt.split_append hP0_14
  obtain ⟨hP0_12, hPExt0⟩ := ProgAt.split_append hP0_13
  obtain ⟨hP0_11, hPCD0⟩ := ProgAt.split_append hP0_12
  obtain ⟨hP0_10, hPAH0⟩ := ProgAt.split_append hP0_11
  obtain ⟨hP0_9, hPQR0⟩ := ProgAt.split_append hP0_10
  obtain ⟨hP0_8, hPPE0⟩ := ProgAt.split_append hP0_9
  obtain ⟨hP0_7, hPAbChk0⟩ := ProgAt.split_append hP0_8
  obtain ⟨hP0_6, hPPre0⟩ := ProgAt.split_append hP0_7
  obtain ⟨hP0_5, hPQB0⟩ := ProgAt.split_append hP0_6
  obtain ⟨hP0_4, hPAdv0⟩ := ProgAt.split_append hP0_5
  obtain ⟨hP0_3, hPLA0⟩ := ProgAt.split_append hP0_4
  obtain ⟨hP0_2, hPInit0⟩ := ProgAt.split_append hP0_3
  obtain ⟨hP0_1, hPLI0⟩ := ProgAt.split_append hP0_2
  obtain ⟨hPPreC, hPSetup0⟩ := ProgAt.split_append hP0_1
  let setupPairs : List (Fin (linkRegs rChain (flatRShift + r_A)) × ℕ) :=
    [(fcBank2, 2 * bankSz w), (fcFuel1P, qFuel₁), (fcFuel2P, qFuel₂), (fcPaused, 0), (fcR2SavePh, 0)]
  have hPSetup : ProgAt p setupPC (setupPairs.map fun kv => RAMInstr.const kv.1 kv.2) := by
    simpa [setupPairs, setupPC, preLen, flatProlPreCode_length] using hPSetup0
  have hPLI : ProgAt p loadInitPC (flatLoadEmptyCode (2 * bankSz w)) := by
    simpa [loadInitPC, setupPC, preLen, flatProlPreCode_length, Nat.add_assoc] using hPLI0
  have hPInit : ProgAt p uInitPC (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uInitPC primCallPC loadAdvPC faultPC R.initP) := by
    convert hPInit0 using 1 <;> simp [uInitPC, loadInitPC, setupPC, preLen, primCallPC, abortStage1PC, jmpNextPC, extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, flatProlPreCode_length, flatLoadEmptyCode_length] <;> omega
  have hPLA : ProgAt p loadAdvPC (flatLoadEmptyCode 0) := by
    convert hPLA0 using 1 <;> simp [loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length] <;> omega
  have hPAdv : ProgAt p advBasePC (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB advBasePC advQBridgePC advHaltPC faultPC p_A) := by
    convert hPAdv0 using 1 <;> simp [advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, advQBridgePC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length] <;> omega
  have hPQB : ProgAt p advQBridgePC (flatAdvQBridgeCode w slotWords (2 * bankSz w) 1
      advQBridgePC (advHaltPC + 6) fcFuel1P fcR2SavePh) := by
    convert hPQB0 using 1 <;> simp [advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF] <;> omega
  have hPPre : ProgAt p uPrePC (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uPrePC primCallPC preAbortChkPC faultPC R.handlePreP) := by
    convert hPPre0 using 1 <;> simp [uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, primCallPC, abortStage1PC, jmpNextPC, extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length] <;> omega
  have hpAbChk : p[preAbortChkPC]? = some (.branch (.eq regALen regZero) abortStage1PC) :=
    (show ProgAt p preAbortChkPC [.branch (.eq regALen regZero) abortStage1PC] by
      convert hPAbChk0 using 1 <;> simp [preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, abortStage1PC, jmpNextPC, extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length] <;> omega) 0 (by simp)
  have hPPE : ProgAt p preExitPC (flatPreExitCode w slotWords preExitPC extractCtxPC advQRetPC) := by
    convert hPPE0 using 1 <;> simp [preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, extractCtxPC, uCDPC, advHaltPC, advQRetPC, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length] <;> omega
  have hPQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A)) := by
    convert hPQR0 using 1 <;> simp [advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length] <;> omega
  have hPAH : ProgAt p advHaltPC (flatAdvHaltCode (2 * bankSz w) 2 advHaltPC fcBit2 fcR2SavePh) := by
    convert hPAH0 using 1 <;> simp [advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length, flatAdvQRetCode_length] <;> omega
  have hPCD : ProgAt p uCDPC (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uCDPC primCallPC extractCtxPC faultPC R.chDoneP) := by
    convert hPCD0 using 1 <;> simp [uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, primCallPC, abortStage1PC, jmpNextPC, extractCtxPC, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length, flatAdvQRetCode_length, flatAdvHaltCode_length] <;> omega
  have hPExt : ProgAt p extractCtxPC (flatExtractCtx768Code w slotWords extractCtxPC) := by
    convert hPExt0 using 1 <;> simp [extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length, flatAdvQRetCode_length, flatAdvHaltCode_length] <;> omega
  have hpJmpNext : p[extractCtxPC + 26]? = some (.jump nextPC) :=
    (show ProgAt p jmpNextPC [.jump nextPC] by
      convert hPJmp10 using 1 <;> simp [jmpNextPC, extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length, flatAdvQRetCode_length, flatAdvHaltCode_length, flatExtractCtx768Code_length] <;> omega) 0 (by simp)
  have hPAbZero : ProgAt p abortStage1PC
      (zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768) abortStage1PC) := by
    convert hPAbZero0 using 1 <;> simp [abortStage1PC, jmpNextPC, extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length, flatAdvQRetCode_length, flatAdvHaltCode_length, flatExtractCtx768Code_length] <;> omega
  have hPAbTail : ProgAt p (abortStage1PC + 6)
      [.const fcPaused 2, .jump nextPC, .const (regHubCaller hrChain) callerBase] := by
    convert hPAbTail0 using 1 <;> simp [abortStage1PC, jmpNextPC, extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length, flatAdvQRetCode_length, flatAdvHaltCode_length, flatExtractCtx768Code_length, zeroWordsCode_length] <;> omega
  have hpAbSet : p[abortStage1PC + 6]? = some (.const fcPaused 2) := hPAbTail 0 (by simp)
  have hpAbJmp : p[abortStage1PC + 7]? = some (.jump nextPC) := by simpa [Nat.add_assoc] using hPAbTail 1 (by simp)
  have hPHyb : ProgAt p (primCallPC + 1)
      (flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) r2DispIdxPC) := by
    convert hPHyb0 using 1 <;> simp [r2DispIdxPC, primCallPC, abortStage1PC, jmpNextPC, extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length, flatAdvQRetCode_length, flatAdvHaltCode_length, flatExtractCtx768Code_length, zeroWordsCode_length] <;> omega
  have hPPrim : ProgAt p primCallPC ([.const (regHubCaller hrChain) callerBase] ++
      flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) r2DispIdxPC) := fun i hi => by
    rcases i with _ | i'
    · simpa [primCallPC, Nat.add_assoc] using hPAbTail 2 (by simp)
    · simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hPHyb i' (by simp [flatHybCallCode_length] at hi ⊢; omega)
  have hPIdx : ProgAt p r2DispIdxPC (idxTableCode fcR2SavePh regTmp1 0 dispPCs faultPC) := by
    convert hPIdx0 using 1 <;> simp [r2DispIdxPC, primCallPC, abortStage1PC, jmpNextPC, extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen, dispPCs, flatProlPreCode_length, flatLoadEmptyCode_length, relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length, flatPreExitCode_length, flatAdvQRetCode_length, flatAdvHaltCode_length, flatExtractCtx768Code_length, zeroWordsCode_length, flatHybCallCode_length] <;> omega
  have hRetEq : flatModelProlRetTargets saveTopSlot28 p_A R basePC = [primCallPC + 1 + 34] := by
    simp [flatModelProlRetTargets, primCallPC, abortStage1PC, jmpNextPC, extractCtxPC, uCDPC, advHaltPC, advQRetPC, preExitPC, preAbortChkPC, uPrePC, advQBridgePC, advBasePC, loadAdvPC, uInitPC, loadInitPC, setupPC, preLen]; omega
  rw [hRetEq] at H
  let E2 : FlatR2Stage1Env spec_out ansOut mode clsP Pt ℓ r_A w slotWords callerBase maxTime
      abortPC dPC faultPC ansSess qPredSess n_sess W_P_tot preRets postRets dispPCs p HE R hr₂
      (flatModelDispR R) (flatModelPrimStepCost callerBase R) :=
    { G_geom := G_geom, hMode := hMode, hLawMPrim := S.hLawMPrim, hShortNEMPrim := S.hShortNEMPrim,
      hShortNESess := S.hShortNESess, hMPrimFit := S.hMPrimFit,
      PL := FlatR2PrimLayout.ofModel primCallPC r2DispIdxPC hPPrim hPIdx,
      hPreLen := hPreLen, hCallerFit := hFitCB, H := H,
      hPrimCostGe := by unfold flatModelPrimStepCost; dsimp [FlatR2PrimLayout.ofModel]; omega }
  -- Step 1: `flatProlPreCode_exec`
  obtain ⟨c_p1, ePre, hGP1, hpcP1, hC0P1, hC1P1, hFRP1, hFAP1, hMemP1, hT28P1, hQP1, htP1⟩ :=
    flatProlPreCode_exec (spec_out := spec_out) (maxTime := maxTime) G_geom hInSlot hInBank0 hPPreC
      x hInEq hInZeroFalse c_prol hGProl hpcProl hC0Prol hC1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0
      (by unfold flatModelTotalTime flatModelStage1Fixed at hTimeProl; omega)
  -- Step 2: 5 setup `.const`s via `exec_constPairs`
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFitB2 : Fits w (2 * bankSz w) := by unfold Fits; omega
  let s5 : RAMCfg (linkRegs rChain (flatRShift + r_A)) :=
    ⟨loadInitPC, ⟨setupPairs.foldl (fun f kv => Function.update f kv.1 kv.2) c_p1.data.regs, c_p1.data.mem⟩,
      c_p1.time + 5, c_p1.queries, c_p1.touched⟩
  have eSetup : ramExec (spec := spec_out) w p maxTime c_p1 = ramExec w p maxTime s5 := by
    simpa [s5, setupPairs, loadInitPC] using exec_constPairs (spec := spec_out) (maxTime := maxTime)
      setupPairs c_p1 hPSetup hpcP1
      (fun kv hkv => by
        simp only [setupPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl <;> first | exact hFitB2 | exact S.hFitFuel1 | exact S.hFitFuel2 | exact hFit0)
      (by simp only [setupPairs, List.length_cons, List.length_nil]; unfold flatModelTotalTime flatModelStage1Fixed at hTimeProl; omega)
  have hS5Fr : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ∉ ([fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh] : List _) →
      s5.data.regs rg = c_p1.data.regs rg := fun rg hrg =>
    foldl_update_eq_of_not_mem c_p1.data.regs setupPairs rg fun kv hkv => by
      simp only [setupPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;> tauto
  have hGS5 : GlobalStateInv w s5 :=
    ⟨(hS5Fr regZero (by simp [fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, (flatCtrl_ne_sys _ _ _ _).symm])).trans hGP1.hZero,
     (hS5Fr regOne (by simp [fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, (flatCtrl_ne_sys _ _ _ _).symm])).trans hGP1.hOne,
     (hS5Fr regW (by simp [fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, (flatCtrl_ne_sys _ _ _ _).symm])).trans hGP1.hW,
     hGP1.hMemFits, hGP1.hTouched,
     fun cls => by rw [hS5Fr (capReg cls) (by simp [fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, flatCtrl, capReg_ne_fA])]; exact hGP1.hCapsFit cls⟩
  -- Step 3: `flatLoadEmptyCode (2 * bankSz w)`
  obtain ⟨c_li, eLI, hGLI, hpcLI, hmemLI, hqLI, htLI, hFrLI⟩ :=
    flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLI hFitB2 (by omega) s5 hGS5 rfl
      (by dsimp [s5]; unfold flatModelTotalTime flatModelStage1Fixed at hTimeProl; omega)
  -- Step 4: `R.initP` via `E2.exec`
  obtain ⟨⟨c₀_init, hLoadInit, hHInit⟩, hCInit⟩ := S.hInit
  obtain ⟨_, _, _, hRegsC0Init, hMemC0Init⟩ := ramLoad_empty_ok hLoadInit
  rw [ePre, eSetup, eLI]
  unfold flatModelStage1Raw
  let runAfterInit : RAMSnapshot R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatModelCtx G r_A R.r) :=
    fun snap₀ => match ramLoad w (RAMSnapshot.empty r_A) [] with
      | some c_A0 => flatModelStage1Loop w T_A p_A R (stepFuel w R.tPre R.tPreK ws.game) ws.game.decR dfltCtx T_A c_A0 qFuel₁ snap₀
      | none => pure (flatModelDfltCtx G r_A R.r dfltCtx)
  have hEvalInit : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
      R.initP R.tInit (RAMSnapshot.empty R.r) [] =
      (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit R.tInit c₀_init >>=
        fun res => match res with | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩) | none => pure ([], RAMSnapshot.empty R.r)) := by
    unfold evalRAMPhase ramRunPhase; simp only [hLoadInit, bind_assoc]; exact bind_congr fun res => by cases res <;> simp
  rw [hEvalInit, bind_assoc, simulateQ_bind, foldSub_bind]
  have hBindInitK : (fun (res : Option (List Bool × RAMCfg R.r)) (_ : Unit) =>
      foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx)) (fun o _ => K_next o)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          ((match res with | some (out, c') => pure (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot R.r)) | none => pure ([], RAMSnapshot.empty R.r)) >>= fun (_, snap₀) => runAfterInit snap₀)) ()) =
      (fun (res : Option (List Bool × RAMCfg R.r)) (_ : Unit) => match res with
        | some (_, c_init') => foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx)) (fun o _ => K_next o)
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (runAfterInit ⟨c_init'.data, c_init'.touched⟩)) ()
        | none => foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx)) (fun o _ => K_next o)
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (runAfterInit (RAMSnapshot.empty R.r))) ()) := by
    funext res _; cases res <;> simp only [pure_bind]
  rw [hBindInitK]
  obtain ⟨c_A0, hLoadA0, hHaltsA0⟩ := S.hAdvHalts
  have hFitsA0 : RAMDataFits w c_A0.data := ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoadA0
  obtain ⟨hA0pc, hA0t, hA0q, hA0regs, hA0mem⟩ := ramLoad_empty_ok hLoadA0
  have hS5Ctrl : ∀ (ci : ℕ) (hci : ci < 32), c_li.data.regs (flatCtrl ci hci) = s5.data.regs (flatCtrl ci hci) :=
    fun ci hci => hFrLI (flatCtrl ci hci) (flatCtrl_ne_sys ci hci 16 (by decide))
  refine E2.exec 0 (by simp [dispPCs]) (by decide) uInitPC loadAdvPC R.initP rfl S.hInitSitesFit
    (flatModelDispR_ge_init R) hPInit
    (tReserve := flatModelSessStepCost n_sess nAns_sess R * Q_G_tot + T_A +
      flatModelAdvQCost w n_A nAns_A p_A * Q_A +
      (16480 + 42 * n_A + 11 * (nChMax / w) + extraSubTime + postReserve) + 100)
    Rel_final (K_next (flatModelDfltCtx G r_A R.r dfltCtx))
    (fun _ c_init' => foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx)) (fun o _ => K_next o)
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (runAfterInit ⟨c_init'.data, c_init'.touched⟩)) ())
    (foldSub HE.simMPrim (fun _ _ _ => K_next (flatModelDfltCtx G r_A R.r dfltCtx)) (fun o _ => K_next o)
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (runAfterInit (RAMSnapshot.empty R.r))) ())
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) le_rfl
    (RAMSnapshot.empty R.r) [] c₀_init hLoadInit (ramDataFits_empty w R.r) hHInit (hCInit c₀_init hLoadInit)
    cap0 cap1 c_li hGLI hpcLI
    ((hFrLI (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))).trans
      ((hS5Fr (capReg 0) (by simp [fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, flatCtrl, capReg_ne_fA])).trans hC0P1))
    ((hFrLI (capReg 1) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))).trans
      ((hS5Fr (capReg 1) (by simp [fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, flatCtrl, capReg_ne_fA])).trans hC1P1))
    ((hS5Ctrl 6 (by decide)).trans (by simp [s5, setupPairs, fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh,
      flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 20), flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 2),
      flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 9), flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 8)]))
    ((hS5Ctrl 20 (by decide)).trans (by simp [s5, setupPairs, fcR2SavePh]))
    (fun i => (hFrLI (embFlatR2 hr₂ i) (embFlatR2_ne_sys hr₂ i 16 (by decide))).trans
      ((hS5Fr (embFlatR2 hr₂ i) (by simp [fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, embFlatR2_ne_flatCtrl])).trans ((hFAP1 _).trans (hRegsC0Init i).symm)))
    (fun u hu => by
      rw [hmemLI, hMemC0Init u]; by_cases h0 : u = 0
      · subst h0; simp
      · rw [Function.update_of_ne (by omega)]; exact hMemP1 _ (by omega))
    (by dsimp only [s5] at htLI; unfold flatModelTotalTime flatModelStage1Fixed flatModelRemTime at hTimeProl
        cases saveTopSlot28 <;> simp only [↓reduceIte, Bool.false_eq_true] at htP1 hTimeProl <;> omega) ?_
  intro _ c_init' tU qP wP cap0' c_ex hPostInit hFitsInit' htU hqP hwP hGEx hpcEx hC0Ex hC1Ex
    _ _ _ _ hR2Ex hMem2Ex hFrEx hMemOutEx hQEx hTimeEx
  -- Step 5: `flatLoadEmptyCode 0` before entering `compileAdvUnit`
  obtain ⟨c_la, eLA, hGLA, hpcLA, hmemLA, hqLA, htLA, hFrLA⟩ :=
    flatLoadEmptyCode_exec_gsi (spec := spec_out) (maxTime := maxTime) hPLA hFit0 (by omega) c_ex hGEx hpcEx (by omega)
  dsimp only [runAfterInit]; rw [eLA, hLoadA0]
  have hFrCtrlI : ∀ (ci : ℕ) (hci : ci < 32), ci ≠ 0 →
      c_la.data.regs (flatCtrl ci hci) = s5.data.regs (flatCtrl ci hci) := fun ci hci hne0 =>
    (hFrLA _ (flatCtrl_ne_sys ci hci 16 (by decide))).trans
      ((hFrEx _ (isHubSavedReg_flatCtrl 0 ci hci)
        (flatCtrl_ne_flatCtrl (c₁ := ci) (c₂ := 0) hci (by decide) hne0) (fun h => by cases h)
        (flatCtrl_ne_sys ci hci 10 (by decide)) (by unfold flatCtrl regHubCaller; exact (fR_ne_fA _ _).symm)
        (flatCtrl_ne_sys ci hci 13 (by decide)) (fun i => (embFlatR2_ne_flatCtrl hr₂ i ci hci).symm)).trans (hS5Ctrl ci hci))
  refine flatModelAdvPreLoop_exec E2 rfl hd S advBasePC advQBridgePC uPrePC preAbortChkPC
    preExitPC advQRetPC advHaltPC uCDPC extractCtxPC abortStage1PC
    hPAdv hPQB hPPre hpAbChk rfl hPPE hPQR hPAH hPCD hPExt hpJmpNext hPAbZero
    hpAbSet hpAbJmp rfl rfl ⟨by simp [dispPCs], rfl⟩ ⟨by simp [dispPCs], rfl⟩
    Rel_final postReserve extraSubTime extraSubQ x hInSlot K_next cap1 hCont
    T_A qFuel₁ counts (T_R_tot - tU) (Q_P_tot - qP) (W_P_tot - wP) cap0' c_A0
    ⟨c_init'.data, c_init'.touched⟩ c_la hFitsA0 hFitsInit' hHaltsA0 (S.hAdvCanon c_A0 hLoadA0)
    (S.hAdvKind c_A0 hLoadA0) hPostInit.2.2.2.2 S.hFitFuel1
    hGLA (by rw [hpcLA, hA0pc])
    ((hFrLA (capReg 0) (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide))).trans hC0Ex)
    ((hFrLA (capReg 1) (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide))).trans hC1Ex)
    ((hFrCtrlI 6 (by decide) (by decide)).trans (by simp [s5, setupPairs, fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh,
      flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 20), flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 2),
      flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 9), flatCtrl_ne_flatCtrl (c₁ := 6) (c₂ := 8)]))
    ((hFrCtrlI 8 (by decide) (by decide)).trans (by simp [s5, setupPairs, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh,
      flatCtrl_ne_flatCtrl (c₁ := 8) (c₂ := 20), flatCtrl_ne_flatCtrl (c₁ := 8) (c₂ := 2),
      flatCtrl_ne_flatCtrl (c₁ := 8) (c₂ := 9)]))
    ((hFrCtrlI 9 (by decide) (by decide)).trans (by simp [s5, setupPairs, fcFuel2P, fcPaused, fcR2SavePh,
      flatCtrl_ne_flatCtrl (c₁ := 9) (c₂ := 20), flatCtrl_ne_flatCtrl (c₁ := 9) (c₂ := 2)]))
    ((hFrCtrlI 2 (by decide) (by decide)).trans (by simp [s5, setupPairs, fcPaused, fcR2SavePh,
      flatCtrl_ne_flatCtrl (c₁ := 2) (c₂ := 20)]))
    (fun j => (hFrLA (fAAdv j) ((sysReg_ne_fA 16 (by decide) _).symm)).trans
      ((hFrEx (fAAdv j) (isHubSavedReg_fA hrChain 0 _) (flatCtrl_ne_fAAdv 0 (by decide) j).symm (fun h => by cases h)
        ((sysReg_ne_fA 10 (by decide) _).symm) (by unfold fAAdv fAShift regHubCaller; exact (fR_ne_fA _ _).symm)
        ((sysReg_ne_fA 13 (by decide) _).symm) (fun i => (embFlatR2_ne_fAAdv hr₂ i j).symm)).trans
        ((hFrLI (fAAdv j) ((sysReg_ne_fA 16 (by decide) _).symm)).trans
          ((hS5Fr (fAAdv j) (by simp [fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, (flatCtrl_ne_fAAdv _ _ _).symm])).trans ((hFAP1 _).trans (hA0regs j).symm)))))
    (fun u hu => by
      rw [hmemLA, hA0mem u]; by_cases h0 : u = 0
      · subst h0; simp
      · rw [Function.update_of_ne h0, hMemOutEx u (Or.inl (by omega)), hmemLI, Function.update_of_ne (by omega)]; exact hMemP1 u (by omega))
    (fun i => (hFrLA (embFlatR2 hr₂ i) (embFlatR2_ne_sys hr₂ i 16 (by decide))).trans (hR2Ex i))
    (fun u hu => by rw [hmemLA, Function.update_of_ne (by omega)]; exact hMem2Ex u hu)
    (fun a h1 h2 => by
      rw [hmemLA, Function.update_of_ne (by omega), hMemOutEx a (Or.inr (Or.inl ⟨by omega, by unfold hubBuf1Addr; omega⟩)),
        hmemLI, Function.update_of_ne (by omega)]; exact hMemP1 a h2)
    (fun i h1 h2 =>
      (hFrLA (fR i) ((sysReg_ne_fR 16 (by decide) i).symm)).trans
        ((hFrEx (fR i) (isHubSavedReg_fR hrChain 0 i (by omega) (by omega))
          (by unfold fcHybSaveOut flatCtrl; exact fR_ne_fA i _) (fun h => by cases h)
          ((sysReg_ne_fR 10 (by decide) i).symm)
          (by intro hEq; have := congrArg Fin.val (fR_injective hEq); dsimp [regHubCaller] at this; omega)
          ((sysReg_ne_fR 13 (by decide) i).symm) (fun _ => fR_ne_fA i _)).trans
          ((hFrLI (fR i) ((sysReg_ne_fR 16 (by decide) i).symm)).trans
            ((hS5Fr (fR i) (by simp [fcBank2, fcFuel1P, fcFuel2P, fcPaused, fcR2SavePh, flatCtrl, fR_ne_fA])).trans (hFRP1 i)))))
    (fun hS => by
      rw [← hT28P1 hS]
      refine unpackWords_congr w (topSlot28 w slotWords) inBitLen fun j _ => by
        rw [hmemLA, Function.update_of_ne (by unfold topSlot28 slotBase; omega),
          hMemOutEx _ (Or.inr (Or.inr (by have := G_geom.hSlot_fit; unfold topSlot28 hubBuf2Addr slotBase; omega))),
          hmemLI, Function.update_of_ne (by unfold topSlot28 slotBase; omega)])
    (by rw [hqLA, hQEx, hqLI]; dsimp [s5]; rw [hQP1]; omega)
    (by rw [hA0t, hA0q, Nat.sub_zero, Nat.sub_zero]; unfold flatModelRemTime; omega)

/-- Generic `TopPrologue` constructor for Model composition → Session (`A → R_pref → Session`),
handling both Challenger (`isCoin = false`) and PRG (`isCoin = true`) leaves at any `depth ≤ 8`. -/
@[expose] noncomputable def flatModelPrologue {ιG ιT ιOut : Type}
    {G : OracleSpec ιG} {T : OracleSpec ιT} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {In_top : Type} [BitCodec In_top]
    {ℓ r_A K w slotWords inBitLen T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
      nChMax n_sess nAns_sess depth : ℕ}
    {ans_A : G.Domain → ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    (saveTopSlot28 : Bool)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftRes : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) = Subtype.val <$> HE.simMPrim pq)
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : saveTopSlot28 = true → wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hInZeroFalse : saveTopSlot28 = false → inBitLen = 0)
    (hNwSmall : 1 + wordsFor w inBitLen < immCapC)
    (p_A : RAMProgram r_A) (dOut : Bool) (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue spec_out ansOut mode clsP In_top (FlatModelCtx G r_A R.r) inBitLen
      (flatRShift + r_A) w slotWords depth
      (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone)
      saveTopSlot28 where
  comp _ := flatModelStage1Comp liftMP w T_A qFuel₁ p_A R ws dfltCtx
  numCallers := 1
  callerBase := callerBase
  mkRetTargets := flatModelProlRetTargets saveTopSlot28 p_A R
  hRetLen _ := rfl
  codeLen := flatModelProlLen saveTopSlot28 p_A R
  mkCode := flatModelProlCode w slotWords inBitLen qFuel₁ qFuel₂ callerBase saveTopSlot28 HE.isCoin
    p_A R hr₂
  hCodeLen _ _ _ _ := flatModelProlCode_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  hRetBounds := flatModelProlRetTargets_bounds saveTopSlot28 p_A R
  hProgAllowed := flatModelProlCode_progAllowed w slotWords inBitLen qFuel₁ qFuel₂ callerBase
    saveTopSlot28 HE.isCoin p_A R hr₂
  instrBitsBound :=
    512 * (p_A.map ramInstrBits).sum +
      relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handlePreP + relocPhaseBitsTight R.chDoneP +
      165000
  hInstrBits basePC nextPC afterDPC faultPC hEnd hNext hAfter hFault :=
    flatModelProlCode_instrBits_le G_geom saveTopSlot28 HE.isCoin S.hSlot768 hNwSmall S.hFuel1Small
      S.hFuel2Small hCBSmall p_A R hr₂ basePC nextPC afterDPC faultPC hEnd hNext hAfter hFault
  subTime o :=
    flatModelMinCost w callerBase T_A Q_A Sp_A Q_P_tot Q_G_tot n_A nAns_A n_sess nAns_sess ans_A
      p_A kindOf R InvPaused InvDone o + extraSubTime
  subQueries _ := Q_P_tot + extraSubQ
  totalBudget :=
    flatModelTotalTime w callerBase inBitLen T_A Q_A T_R_tot Q_P_tot Q_G_tot W_P_tot
      n_A nAns_A nChMax n_sess nAns_sess saveTopSlot28 p_A R + extraSubTime
  totalQueries := 2 * Q_P_tot + extraSubQ
  exec hMode H hPreLen hCallerFit hProg Rel_final postReserve K_next x hInEq cap0 cap1 c_prol
      hGProl hpcProl hC0Prol hC1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0 hTimeProl hCont :=
    flatModelProl_exec HE liftMP hLiftRes G_geom hd hInSlot hInBank0 hInZeroFalse S hMode H
      hPreLen hCallerFit hProg Rel_final postReserve K_next x hInEq cap0 cap1 c_prol hGProl
      hpcProl hC0Prol hC1Prol hFR0 hFA0 hM0 hMIn hMZero hQ0 hTimeProl hCont

/-- Specialized `TopPrologue` for Challenger (`CapMode.twoSum`, `HybS0 w ℓ Pt + W_leaf`) leaves. -/
@[expose] noncomputable def flatModelPrologue_adv {ιG ιT ιL : Type}
    {G : OracleSpec ιG} {T : OracleSpec ιT} {W_leaf : OracleSpec ιL}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A K w slotWords T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
      nChMax n_sess nAns_sess depth : ℕ}
    {ans_A : G.Domain → ℕ}
    {ansLeaf : W_leaf.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (p_A : RAMProgram r_A) (dOut : Bool) (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf)
      .twoSum clsPredTwoSum Unit (FlatModelCtx G r_A R.r) 0 (flatRShift + r_A) w slotWords depth
      (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone)
      false :=
  flatModelPrologue false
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
    p_A dOut kindOf counts R hr₂ ws dfltCtx flip S callerBase extraSubTime extraSubQ hCBSmall

/-- Specialized `TopPrologue` for PRG (`CapMode.one`, `HybS0 w ℓ Pt`) leaves. -/
@[expose] noncomputable def flatModelPrologue_coin {ιG ιT : Type}
    {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [BitCodec Pt] {In_top : Type} [BitCodec In_top]
    {ℓ r_A K w slotWords inBitLen T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
      nChMax n_sess nAns_sess depth : ℕ}
    {ans_A : G.Domain → ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hInSlot : wordsFor w inBitLen ≤ 2 * slotWords)
    (hInBank0 : 1 + wordsFor w inBitLen ≤ 4 * bankSz w)
    (hNwSmall : 1 + wordsFor w inBitLen < immCapC)
    (p_A : RAMProgram r_A) (dOut : Bool) (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop}
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    (callerBase extraSubTime extraSubQ : ℕ) (hCBSmall : callerBase < immCapC) :
    TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ)
      .one clsPredOne In_top (FlatModelCtx G r_A R.r) inBitLen (flatRShift + r_A) w slotWords depth
      (flatModelInitP0 (w := w) (slotWords := slotWords) (T_A := T_A) (Q_A := Q_A)
        (Sp_A := Sp_A) (Q_P_tot := Q_P_tot) (n_A := n_A) (ans_A := ans_A) (qFuel₂ := qFuel₂)
        p_A kindOf R hr₂ InvPaused InvDone)
      true :=
  flatModelPrologue true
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
    p_A dOut kindOf counts R hr₂ ws dfltCtx flip S callerBase extraSubTime extraSubQ hCBSmall

end ModelStage1Exec

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
