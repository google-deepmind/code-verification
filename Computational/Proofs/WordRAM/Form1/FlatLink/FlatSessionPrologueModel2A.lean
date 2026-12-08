/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import FlatModelSpec, FlatModelCtx, FlatModelMid, flatModelInitP0, flatModelMinCost, flatModelPrologue_adv, flatModelPrologue_coin appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import SubSkel, SubMatchesSkel, capInrChal appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, AllGameQueriesShortWhere appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybAmbEnv_adv, hybCoinTopEnv, liftMPrimToHybS0 appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` Model Stage-2 Coroutine (`AdvSubWhere`, `depth = 0`) & Semantics (`FlatSessionPrologueModel2`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Completes the Model composition (`A → R_pref → Session`) flat Bank-`0..3` engine paired with
`FlatSessionPrologueModel`:

1. **§1. Stage-2 Computation (`flatModelStage2Loop`, `flatModelStage2Raw`, `flatModelStage2Comp`)
   & `foldSub` / `capInrChal` / `liftMPrimToHybS0` Algebra:**
   * Enforces the hardware `Q_G_tot` Stage-2 `SessGA` cap via `BankedChainLinkers.capInrChal Q_G_tot`,
     bridged directly into `foldSub` via `foldSub_capInrChal_eq` and `foldSub_liftMPrimToHybS0_eq`.
   * Proves unconditional `AllGameQueriesShortWhere` for every `o : FlatModelCtx G r_A R.r`.
2. **§2. Stage-2 Machine Code (`flatModelSubCode`, `numCallers = 1`), `ProgAllowed`, Tight Bit
   Bound, `flatModelSkel`, & Combined Model Description-Bit Bound (`flatModel_combined_bits_le`):**
   * `natFieldBits (flatRShift + r_A) + prol.instrBitsBound + skel.instrBitsBound ≤
      ramLinkFactor * ramProgramBits p_A + relocTransducer2BitsTight R + flatModelProlSubGlue`
     (exponent **1** on `ramLinkFactor = 2^10`, down from `2^20`!).
3. **§3. Stage-2 Execution Engine (`flatModelR2Phase2_exec`, `flatModel_finish_exec`,
   `flatModelAdvPostLoop_exec`, `flatModelSub_exec`) & Exported `flatModelAdvSub_{adv,coin}`:**
   * Supports Catch-C `outBits = []` early-abort in `R.resumeP` and `R.handlePostP`, per-kind
     remaining query budgets `rem : Fin K → ℕ`, and 5-instr pre-bridge `fcSessCap` enforcement
     (O(1) 7-step abort when `fcSessCap = 0`).
4. **§4. Query-Bound & Honest-Answer Semantic Bridges:**
   * `flatModelStage1Raw_zero_inr`, `flatModelProl_noChal_adv`, `flatModelStage12_mprimQB`, and
     exact honest-answer correspondence to `R.eval1Kernel` / `R.eval2Kernel`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault evalRAMPhase natFieldBits
  packBits ramCanonQueriesWhere ramInstrBits ramLinkFactor ramLoad ramProgramBits ramRunHaltsAt
  ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt specAnsAt stepFuel supportAnsAt
  unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  natFieldBits_le_of_lt_pow ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredOne clsPredTwoSum
  exec_bin exec_branch_eq_false exec_branch_eq_true exec_const exec_copy exec_jump exec_load
  fA fA_injective fR fR_injective fR_ne_fA isProtectedCapReg linkRegs not_isProtectedCapReg_fA
  not_isProtectedCapReg_fR packBits_length packBits_mem_lt packBits_nil queryDispatchLen
  ramDataFits_ramLoad ramInstrBits_ge_six regALen regAOut regAPtr regBank regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length
  wordsFor_le_self wordsFor_mono wordsFor_succ wordsFor_zero writeWords_cons writeWords_in
  writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt CoupPure InstrAllowed
  ProgAllowed advDispBasePC advDispFuel advDispLeaves advHaltSitesAux advQuerySitesAux
  adv_step_classify_at compileAdvUnit compileAdvUnit_progAllowed exec_advHaltStub
  exec_advQueryStub le_two_pow_advDispFuel progAllowed_append ramCanonQueriesAt_at_query
  ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode extractBoolBitCode_exec
  extractBoolBitCode_length extractBoolBitCode_progAllowed idxTableCode idxTableCode_exec
  idxTableCode_length idxTableCode_progAllowed regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  isHubSavedReg_fA isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regOne
  isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero regSmall_sys
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC bankSz ctxSlotAddr extractBoolBitCode_progSmallC
  foldSub hrChain hubBuf1Addr hubBuf2Addr idxTableCode_progSmallC immCapC
  isHubSavedReg_of_isSavedAbove isSavedAbove_ne_fA isSavedAbove_ne_sys_work isSavedMemAbove_not_hub
  progSmallC_append rChain ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow foldSub_bind foldSub_pure isSavedBelow_ne_sys upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel SubSkel capInrChal)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybAmbEnv_adv
  hybCoinTopEnv hybLiftMP_adv hybLiftMP_coin hybS0CapBudget liftMPrimToHybS0
  shortAnsAt_hybAdv_inl_inl_iff shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (compileAdvUnit_instrSum_le_shifted
  fAShift natFieldBits_add_le_small relocPhaseBitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (embFlatR1_val embFlatR2_val
  fAAdv_val flatCtrl_val fsp_abortSub_exec fsp_bank_outEnd_le fsp_bank_outGe fsp_bank_writeWords_mem
  fsp_bank_writeWords_mem_eq fsp_bit0Router_exec fsp_bit0_of_unpack_cons fsp_capDec_succ_exec
  fsp_capDec_zero_exec fsp_copyRetJumpIdx_exec fsp_isSavedAbove0_ne_fA_or_sys
  fsp_isSavedMemAbove0_not_lt4 fsp_isSavedMemAbove0_not_upGQ0 fsp_mkGInv_bank fsp_mkGInv_frame
  fsp_notMem5_abv fsp_notMem5_cap fsp_notMem5_fA fsp_notMem5_sys fsp_ramRunHaltsFlat_with_qG_le
  regHubCaller_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat embFlatR2 embFlatR2_injective embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl
  embFlatR2_ne_sys fAAdv fAAdv_injective fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank2 fcBit2
  fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl
  flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatHybCallCode flatHybCallCode_length
  flatHybCallCode_progAllowed flatHybCallCode_progSmallC flatHybMPrimEnv_adv flatHybMPrimEnv_coin
  flatLoadBoolPairCode flatLoadBoolPairCode_exec flatLoadBoolPairCode_length
  flatLoadBoolPairCode_progAllowed flatLoadBoolPairCode_progSmallC flatLoadFlipCode
  flatLoadFlipCode_exec flatLoadFlipCode_length flatLoadFlipCode_progAllowed
  flatLoadFlipCode_progSmallC flatRShift flatRShift_off_lt flatSlot flatSlot_end_le_four_bank
  flatSlot_ge_three_bank isHubSavedReg_flatCtrl isSavedAbove_ne_flatCtrl
  not_isProtectedCapReg_embFlatR2 not_isProtectedCapReg_flatCtrl ramRunHaltsFlat
  ramRunHaltsFlat_counters_le ramRunHaltsFlat_mono regSmall_embFlatR2 regSmall_flatCtrl
  relocCallUnit2A
  relocCallUnit2ALen relocCallUnit2A_exec_foldQB relocCallUnit2A_instrSum_le_sites_immCapC
  relocCallUnit2A_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvQBridgeCode
  flatAdvQBridgeCode_exec_zero flatAdvQBridgeCode_length
  flatAdvQBridgeCode_progAllowed flatAdvQBridgeCode_progSmallC flatAdvQRetCode
  flatAdvQRetCode_length flatAdvQRetCode_progAllowed
  flatAdvQRetCode_progSmallC flatR2SessBridgeCode flatR2SessBridgeCode_exec_mprim
  flatR2SessBridgeCode_exec_sess flatR2SessBridgeCode_length flatR2SessBridgeCode_progAllowed
  flatR2SessBridgeCode_progSmallC flatR2SessRetCode flatR2SessRetCode_exec
  flatR2SessRetCode_length flatR2SessRetCode_progAllowed flatR2SessRetCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelCtx
  FlatModelMid FlatModelPausedAdvOKAt FlatModelSpec FlatModelWireOK FlatR2PrimLayout RAMKindBudgetAt advUnitLenF
  advUnitLenF_le compileAdvUnit_length_eq_advUnitLenF compileAdvUnit_progAllowed_bounded fcSessCap
  flatLiftStage1ToOut flatLiftStage1ToOut_eq_foldSub flatModelAdvQCost flatModelBaseInitP0
  flatModelDispR flatModelDispR_ge_fin flatModelDispR_ge_post flatModelDispR_ge_res
  flatModelInitP0 flatModelMinCost flatModelMinCost_done_spec flatModelMinCost_paused_spec
  flatModelPrimStepCost flatModelProlLen flatModelPrologue flatModelPrologue_adv
  flatModelPrologue_coin flatModelRemTime flatModelSessStepCost flatModelStage1Loop
  flatModelStage1Raw flatR2QBufOK isSavedAbove_ne_embFlatR2 ramRunHaltsFlat_with_dataFits ramStepWithin_det_spec_change
  ramStepWithin_halt_spec_change ramStepWithin_rand_spec_change relocCallUnit2A_progAllowed_bounded)

/-! ## §1. Stage-2 Computation & `foldSub` / `capInrChal` / `liftMPrimToHybS0` Algebra -/

section Stage2CompAndAlgebra

private theorem fsp_unpackWords_zero_len {w addr : ℕ} {mem : ℕ → ℕ} (hw : 0 < w) :
    unpackWords w mem addr 0 = [] :=
  List.eq_nil_of_length_eq_zero (unpackWords_length hw mem addr 0)

/-- Stage-2 adversary loop over `MPrimGA ℓ Pt + SessGA ℓ`, supporting Catch-C `respBits = []`
early-abort (returning `false`) and running `R.finishP` on `[b, flip]` at halt or fuel-zero. -/
@[expose] def flatModelStage2Loop {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (w T_A : ℕ) (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer)
    (fPost : G.Domain → ℕ) (decR : ∀ gq : G.Domain, List Bool → G.Range gq)
    (flip : Bool) :
    ℕ → RAMCfg r_A → ℕ → RAMSnapshot R.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool
  | 0, _, _, snap => do
      let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
        R.finishP R.tFin snap [false, flip]
      pure (decodeOrDefault false out)
  | fuelA + 1, c_A, qFuel₂, snap =>
      match p_A[c_A.pc]? with
      | some (.query ptr len outR outLen) =>
          let qLen := c_A.data.regs len
          if c_A.time + 1 + wordsFor w qLen ≤ T_A then
            if Fits w (c_A.data.regs ptr + wordsFor w qLen) then
              match BitCodec.decode (α := G.Domain)
                  (unpackWords w c_A.data.mem (c_A.data.regs ptr) qLen) with
              | some (gq, _) =>
                  match qFuel₂ with
                  | 0 => do
                      let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                        R.finishP R.tFin snap [false, flip]
                      pure (decodeOrDefault false out)
                  | qFuel₂' + 1 => do
                      let (respBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w
                        RAMMacros.none R.handlePostP (fPost gq) snap (BitCodec.encode gq)
                      match respBits with
                      | [] => pure false
                      | _ :: _ =>
                          let ans := decR gq respBits
                          let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
                          let ws := packBits w bits
                          let c_A' : RAMCfg r_A :=
                            { pc := c_A.pc + 1
                              data := ⟨Function.update c_A.data.regs outLen bits.length,
                                       writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
                              time := c_A.time + 1 + wordsFor w qLen + ws.length
                              queries := c_A.queries + 1
                              touched := c_A.touched ∪
                                Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w qLen) ∪
                                Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
                          if Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) then
                            if c_A'.time ≤ T_A then
                              flatModelStage2Loop w T_A p_A R fPost decR flip fuelA c_A' qFuel₂' snap'
                            else do
                              let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w
                                RAMMacros.none R.finishP R.tFin snap' [false, flip]
                              pure (decodeOrDefault false out)
                          else do
                            let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w
                              RAMMacros.none R.finishP R.tFin snap' [false, flip]
                            pure (decodeOrDefault false out)
              | none => do
                  let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                    R.finishP R.tFin snap [false, flip]
                  pure (decodeOrDefault false out)
            else do
              let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R.finishP R.tFin snap [false, flip]
              pure (decodeOrDefault false out)
          else do
            let (out, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R.finishP R.tFin snap [false, flip]
            pure (decodeOrDefault false out)
      | _ => do
          let st ← ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A
          match st with
          | .next c_A' => flatModelStage2Loop w T_A p_A R fPost decR flip fuelA c_A' qFuel₂ snap
          | .halt out _ => do
              let b := decodeOrDefault false out
              let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R.finishP R.tFin snap [b, flip]
              pure (decodeOrDefault false outF)
          | .fault => do
              let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R.finishP R.tFin snap [false, flip]
              pure (decodeOrDefault false outF)

/-- Raw Stage-2 computation over `MPrimGA ℓ Pt + SessGA ℓ` for `o : FlatModelCtx G r_A R.r`,
guarded on invariant validity so unreachable contexts return `pure false` (yielding unconditional
`AllGameQueriesShortWhere` for every `o : FlatModelCtx G r_A R.r`). -/
@[expose] noncomputable def flatModelStage2Raw {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K : ℕ}
    (w T_A Q_A Sp_A Q_P_tot n_A : ℕ) (ans_A : G.Domain → ℕ) (qFuel₂ : ℕ)
    (p_A : RAMProgram r_A) (kindOf : G.Domain → Fin K) (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (flip : Bool)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (o : FlatModelCtx G r_A R.r) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
  open Classical in
  match o.2 with
  | .done b snap₂ =>
      if ∃ tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧ InvDone tRem qPRem wPRem snap₂ then do
        let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R.finishP R.tFin snap₂ [b, flip]
        pure (decodeOrDefault false outF)
      else pure false
  | .paused gq snap₂ c_A fuelA ptr len outR outLen _ =>
      if ∃ rem tRem qPRem wPRem, qPRem ≤ Q_P_tot ∧
          InvPaused gq rem tRem qPRem wPRem snap₂ ∧
          FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A (2 * bankSz w) p_A kindOf gq c_A fuelA ptr len outR outLen rem then do
        let (respBits, snap') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R.resumeP R.tRes snap₂ [flip]
        match respBits with
        | [] => pure false
        | _ :: _ =>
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
                flatModelStage2Loop w T_A p_A R (stepFuel w R.tPost R.tPostK ws.game)
                  ws.game.decR flip fuelA c_A' qFuel₂ snap'
              else do
                let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.finishP R.tFin snap' [false, flip]
                pure (decodeOrDefault false outF)
            else do
              let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R.finishP R.tFin snap' [false, flip]
              pure (decodeOrDefault false outF)
      else pure false
  | .aborted => pure false

/-- Stage-2 `AdvSubWhere.comp` over `HybS0 w ℓ Pt + SessGA ℓ` with hardware `Q_G_tot` `SessGA` cap. -/
@[expose] noncomputable def flatModelStage2Comp {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K : ℕ}
    (w T_A Q_A Sp_A Q_P_tot Q_G_tot n_A : ℕ) (ans_A : G.Domain → ℕ) (qFuel₂ : ℕ)
    (p_A : RAMProgram r_A) (kindOf : G.Domain → Fin K) (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (flip : Bool)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (o : FlatModelCtx G r_A R.r) :
    OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) Bool :=
  capInrChal Q_G_tot
    (liftMPrimToHybS0 w ℓ
      (flatModelStage2Raw w T_A Q_A Sp_A Q_P_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
        InvPaused InvDone o))

/-- Exact `foldSub` bridge for `capInrChal rem X`: absorbs the hardware `SessGA` cap directly into
a state-augmented `stepGameCap` over `σ × ℕ`, returning `K_halt false s` when `rem = 0`. -/
theorem foldSub_capInrChal_eq {ιP ιG ιOut : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {σ β : Type}
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : (gq : G.Domain) → σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + (Prim + G)) Bool) (st : σ) (rem : ℕ) :
    foldSub simPrim stepGame K_halt
      (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) (capInrChal rem X)) st =
    foldSub simPrim
      (fun gq ⟨s, r⟩ K => match r with
        | 0 => K_halt false s
        | r' + 1 => stepGame gq s (fun ans s' => K ans (s', r')))
      (fun b ⟨s, _⟩ => K_halt b s)
      (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) X) (st, rem) := by
  induction X using OracleComp.inductionOn generalizing st rem with
  | pure b =>
      simp only [capInrChal, OracleComp.construct_pure, simulateQ_pure, foldSub_pure]
  | query_bind q mx ih =>
      rcases q with u | (pq | gq)
      · dsimp only [capInrChal]
        simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
          restrictAnsAt]
        change (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) >>=
            fun r => foldSub simPrim stepGame K_halt
              (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) (capInrChal rem (mx r))) st) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) >>=
            fun r => foldSub simPrim
              (fun gq ⟨s, r⟩ K => match r with
                | 0 => K_halt false s
                | r' + 1 => stepGame gq s (fun ans s' => K ans (s', r')))
              (fun b ⟨s, _⟩ => K_halt b s)
              (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) (mx r)) (st, rem))
        exact bind_congr fun r => ih r st rem
      · dsimp only [capInrChal]
        simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
          restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        change (simPrim pq >>= fun a =>
            foldSub simPrim stepGame K_halt
              (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) (capInrChal rem (mx a.1))) st) =
          (simPrim pq >>= fun a =>
            foldSub simPrim
              (fun gq ⟨s, r⟩ K => match r with
                | 0 => K_halt false s
                | r' + 1 => stepGame gq s (fun ans s' => K ans (s', r')))
              (fun b ⟨s, _⟩ => K_halt b s)
              (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) (mx a.1)) (st, rem))
        exact bind_congr fun a => ih a.1 st rem
      · dsimp only [capInrChal]
        simp only [OracleComp.construct_query_bind]
        cases rem with
        | zero =>
            simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
            rfl
        | succ rem' =>
            simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
            change stepGame gq st (fun ans st' =>
                foldSub simPrim stepGame K_halt
                  (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
                    (capInrChal rem' (mx ans.1))) st') =
              stepGame gq st (fun ans st' =>
                foldSub simPrim
                  (fun gq ⟨s, r⟩ K => match r with
                    | 0 => K_halt false s
                    | r' + 1 => stepGame gq s (fun ans s' => K ans (s', r')))
                  (fun b ⟨s, _⟩ => K_halt b s)
                  (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
                    (mx ans.1)) (st', rem'))
            exact congrArg (stepGame gq st) (funext fun ans => funext fun st' => ih ans.1 st' rem')

/-- Exact `foldSub` bridge for `liftMPrimToHybS0 w ℓ X` whenever `simAmb (.inl ⟨pq⟩)` agrees with
`simMPrim pq` under `shortAnsAt_hybCoin_inl_iff`. -/
theorem foldSub_liftMPrimToHybS0_eq {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α σ β : Type}
    (simAmb : (hq : (HybS0 w ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (HybS0 w ℓ Pt).Range hq // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) hq a })
    (simMPrim : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    (hSimEq : ∀ pq : (MPrimGA ℓ Pt).Domain,
      simAmb (.inl ⟨pq⟩) =
        (fun a : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } =>
          (⟨a.1, (shortAnsAt_hybCoin_inl_iff (w := w) pq a.1).2 a.2⟩ :
            { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) //
              ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) (.inl ⟨pq⟩) a })) <$>
          simMPrim pq)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) (st : σ) :
    foldSub simAmb stepGame K_halt
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansSess))
        (liftMPrimToHybS0 w ℓ X)) st =
    foldSub simMPrim stepGame K_halt
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) st := by
  induction X using OracleComp.inductionOn generalizing st with
  | pure a =>
      simp only [liftMPrimToHybS0, OracleComp.construct_pure, simulateQ_pure, foldSub_pure]
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · dsimp only [liftMPrimToHybS0]
        simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
          restrictAnsAt]
        change (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) >>=
            fun r => foldSub simAmb stepGame K_halt
              (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
                (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansSess)) (liftMPrimToHybS0 w ℓ (mx r))) st) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) >>=
            fun r => foldSub simMPrim stepGame K_halt
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (mx r)) st)
        exact bind_congr fun r => ih r st
      · dsimp only [liftMPrimToHybS0]
        simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
          restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        change (simAmb (.inl ⟨pq⟩) >>= fun a =>
            foldSub simAmb stepGame K_halt
              (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
                (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansSess)) (liftMPrimToHybS0 w ℓ (mx a.1))) st) =
          (simMPrim pq >>= fun a =>
            foldSub simMPrim stepGame K_halt
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (mx a.1)) st)
        rw [hSimEq, map_eq_bind_pure_comp, bind_assoc]
        exact bind_congr fun a => by simp only [Function.comp_apply, pure_bind]; exact ih a.1 st
      · dsimp only [liftMPrimToHybS0]
        simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
          restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        change stepGame sq st (fun ans st' =>
            foldSub simAmb stepGame K_halt
              (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
                (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansSess)) (liftMPrimToHybS0 w ℓ (mx ans.1))) st') =
          stepGame sq st (fun ans st' =>
            foldSub simMPrim stepGame K_halt
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) (mx ans.1)) st')
        exact congrArg (stepGame sq st) (funext fun ans => funext fun st' => ih ans.1 st')

/-- `AllGameQueriesShortWhere` is preserved by `capInrChal`. -/
theorem allGameQueriesShortWhere_capInrChal {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {rem : ℕ} {X : OracleComp (unifSpec + (Prim + G)) Bool}
    (h : AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred X) :
    AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred (capInrChal rem X) := by
  induction X using OracleComp.inductionOn generalizing rem with
  | pure b => trivial
  | query_bind q mx ih =>
      rcases q with u | (pq | gq)
      · dsimp only [AllGameQueriesShortWhere, capInrChal] at h ⊢
        simp only [OracleComp.construct_query_bind] at h ⊢
        intro r; exact ih r (h r)
      · dsimp only [AllGameQueriesShortWhere, capInrChal] at h ⊢
        simp only [OracleComp.construct_query_bind] at h ⊢
        intro a ha; exact ih a (h a ha)
      · dsimp only [AllGameQueriesShortWhere, capInrChal] at h ⊢
        simp only [OracleComp.construct_query_bind] at h ⊢
        cases rem with
        | zero => trivial
        | succ rem' =>
            simp only [OracleComp.construct_query_bind]
            exact ⟨h.1, h.2.1, fun a ha => ih a (h.2.2 a ha)⟩

/-- `AllGameQueriesShortWhere` transfers across `liftMPrimToHybS0`. -/
theorem allGameQueriesShortWhere_liftMPrimToHybS0 {Pt : Type} [BitCodec Pt]
    {w ℓ n_sess : ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {α : Type} {X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α}
    (h : AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess
      n_sess qPredSess X) :
    AllGameQueriesShortWhere (HybS0 w ℓ Pt) (SessGA ℓ) (hybS0CapBudget (Pt := Pt) w ℓ) ansSess
      n_sess qPredSess (liftMPrimToHybS0 w ℓ X) := by
  induction X using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · dsimp only [AllGameQueriesShortWhere, liftMPrimToHybS0] at h ⊢
        simp only [OracleComp.construct_query_bind] at h ⊢
        intro r; exact ih r (h r)
      · dsimp only [AllGameQueriesShortWhere, liftMPrimToHybS0] at h ⊢
        simp only [OracleComp.construct_query_bind] at h ⊢
        intro a ha
        exact ih a (h a ((shortAnsAt_hybCoin_inl_iff (w := w) pq a).1 ha))
      · dsimp only [AllGameQueriesShortWhere, liftMPrimToHybS0] at h ⊢
        simp only [OracleComp.construct_query_bind] at h ⊢
        exact ⟨h.1, h.2.1, fun a ha => ih a (h.2.2 a ha)⟩

/-- `AllGameQueriesShortWhere` closure under monadic `bind`. -/
theorem allGameQueriesShortWhere_bind {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    {α β : Type} {X : OracleComp (unifSpec + (Prim + G)) α}
    {K : α → OracleComp (unifSpec + (Prim + G)) β}
    (hX : AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred X)
    (hK : ∀ a, a ∈ support (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) X) →
      AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred (K a)) :
    AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred (X >>= K) := by
  induction X using OracleComp.inductionOn with
  | pure a =>
      simp only [pure_bind]
      exact hK a (by rw [simulateQ_pure]; exact Set.mem_singleton a)
  | query_bind q mx ih =>
      rcases q with u | (pq | gq)
      · dsimp only [AllGameQueriesShortWhere] at hX ⊢
        simp only [bind_assoc, OracleComp.construct_query_bind] at hX ⊢
        intro r
        exact ih r (hX r) fun a ha => hK a (by
          rw [simulateQ_bind, simulateQ_spec_query]
          exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp [restrictAnsAt], ha⟩)
      · dsimp only [AllGameQueriesShortWhere] at hX ⊢
        simp only [bind_assoc, OracleComp.construct_query_bind] at hX ⊢
        intro a ha
        exact ih a (hX a ha) fun x hx => hK x (by
          rw [simulateQ_bind, simulateQ_spec_query]
          exact (mem_support_bind_iff _ _ _).2 ⟨a, by
            simp only [restrictAnsAt, map_eq_bind_pure_comp]
            exact (mem_support_bind_iff _ _ _).2
              ⟨⟨a, (shortAnsAt_sum_inl_iff bPrim ansG pq a).2 ha⟩, by simp, by simp⟩, hx⟩)
      · dsimp only [AllGameQueriesShortWhere] at hX ⊢
        simp only [bind_assoc, OracleComp.construct_query_bind] at hX ⊢
        refine ⟨hX.1, hX.2.1, fun a ha => ih a (hX.2.2 a ha) fun x hx => hK x ?_⟩
        rw [simulateQ_bind, simulateQ_spec_query]
        exact (mem_support_bind_iff _ _ _).2 ⟨a, by
          simp only [restrictAnsAt, map_eq_bind_pure_comp]
          exact (mem_support_bind_iff _ _ _).2
            ⟨⟨a, (shortAnsAt_sum_inr_iff bPrim ansG gq a).2 ha⟩, by simp, by simp⟩, hx⟩

/-- Decoding lemma for Stage-2 `flatR2QBufOK Pt ℓ n_sess qPredSess true`. -/
theorem decode_of_flatR2QBufOK_true {Pt : Type} [BitCodec Pt] {ℓ n_sess rawLen : ℕ}
    {qPredSess : (SessGA ℓ).Domain → Prop}
    {bs rem : List Bool} {q : (MPrimGA ℓ Pt + SessGA ℓ).Domain}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hQBuf : flatR2QBufOK Pt ℓ n_sess qPredSess true rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain) bs = some (q, rem)) :
    (∃ pq : (MPrimGA ℓ Pt).Domain, q = .inl pq ∧
      bs = false :: BitCodec.encode pq ∧ rem = []) ∨
    (∃ sq : (SessGA ℓ).Domain, q = .inr sq ∧ qPredSess sq ∧
      (BitCodec.encode sq).length ≤ n_sess ∧ rawLen = (BitCodec.encode sq).length + 1 ∧
      bs = true :: BitCodec.encode sq ∧ rem = []) := by
  rcases hQBuf with ⟨pq, rfl⟩ | ⟨_, sq, hP, hLen, hRaw, rfl⟩
  · left
    have hEnc : BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain) =
        false :: BitCodec.encode pq := rfl
    rw [hEnc] at hDec
    have hDec' : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
        (false :: BitCodec.encode pq) = some (.inl pq, []) := by
      change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
          (fun p => (Sum.inl p.1, p.2)) = _
      rw [show BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq) = some (pq, []) by
        simpa using hLawMP pq []]
      rfl
    rw [hDec'] at hDec; injection hDec with hPair
    exact ⟨pq, (Prod.mk.inj hPair).1.symm, hEnc, (Prod.mk.inj hPair).2.symm⟩
  · right
    have hEnc : BitCodec.encode (.inr sq : (MPrimGA ℓ Pt + SessGA ℓ).Domain) =
        true :: BitCodec.encode sq := rfl
    rw [hEnc] at hDec
    have hDec' : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
        (true :: BitCodec.encode sq) = some (.inr sq, []) := by
      change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq)).map
          (fun p => (Sum.inr p.1, p.2)) = _
      rw [show BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq) = some (sq, []) by
        simpa using hLawS sq []]
      rfl
    rw [hDec'] at hDec; injection hDec with hPair
    exact ⟨sq, (Prod.mk.inj hPair).1.symm, hP, hLen, hRaw, hEnc, (Prod.mk.inj hPair).2.symm⟩

/-- Any `ramRunWithin` with `ramCanonQueriesWhere ... (flatR2QBufOK ... true)` satisfies
`AllGameQueriesShortWhere` for `MPrimGA ℓ Pt + SessGA ℓ`. -/
theorem allGameQueriesShortWhere_of_ramCanon_true {Pt : Type} [BitCodec Pt]
    {ℓ w r₀ T₀ n_sess : ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    {qPredSess : (SessGA ℓ).Domain → Prop} {p₀ : RAMProgram r₀}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawS : LawfulBitCodec (SessGA ℓ).Domain) :
    ∀ (fuel : ℕ) (c₀ : RAMCfg r₀),
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ n_sess qPredSess true) p₀ T₀
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) fuel c₀ →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess
        n_sess qPredSess
        (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ fuel c₀)
  | 0, _, _ => trivial
  | fuel + 1, c₀, hC => by
      have hUnf : ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ (fuel + 1) c₀ =
          (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₀ p₀ c₀ >>= fun st =>
            match st with
            | .next c' => ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ fuel c'
            | .halt out c' => pure (some (out, c'))
            | .fault => pure none) := rfl
      rw [hUnf]
      have hStepShort : AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess
          n_sess qPredSess (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₀ p₀ c₀) := by
        unfold ramStepWithin
        cases hp : p₀[c₀.pc]? with
        | none => trivial
        | some instr =>
            dsimp only
            by_cases hPre : c₀.time + MainSecurity.ramInstrPreCost w RAMMacros.none instr c₀.data.regs ≤ T₀
            · simp only [hPre, ↓reduceIte]
              refine allGameQueriesShortWhere_bind ?_ fun s _ => by
                cases s with
                | fault => trivial
                | next _ => dsimp only; split_ifs <;> trivial
                | halt _ _ => dsimp only; split_ifs <;> trivial
              unfold ramStep; rw [hp]
              cases instr with
              | query ptr len outR outLen =>
                  dsimp only [MainSecurity.ramInstrPreCost] at hPre
                  by_cases hFit : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))
                  · simp only [hFit, ↓reduceIte]
                    cases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain)
                        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
                    | none => trivial
                    | some qrem =>
                        rcases qrem with ⟨q, rem⟩
                        have hQBuf : flatR2QBufOK Pt ℓ n_sess qPredSess true (c₀.data.regs len)
                            (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) := by
                          have h1 := hC.1; rw [hp] at h1; exact h1 (by omega)
                        rcases decode_of_flatR2QBufOK_true hLawMP hLawS hQBuf hDec with
                          ⟨pq, rfl, _, _⟩ | ⟨sq, rfl, hP, hLen, _, _, _⟩
                        · refine allGameQueriesShortWhere_bind
                            (show AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess
                                n_sess qPredSess (liftM (OracleSpec.query (spec := MPrimGA ℓ Pt + SessGA ℓ) (.inl pq))) from
                              fun _ _ => trivial)
                            (fun _ _ => by split_ifs <;> trivial)
                        · refine allGameQueriesShortWhere_bind
                            (show AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess
                                n_sess qPredSess (liftM (OracleSpec.query (spec := MPrimGA ℓ Pt + SessGA ℓ) (.inr sq))) from
                              ⟨hP, hLen, fun _ _ => trivial⟩)
                            (fun _ _ => by split_ifs <;> trivial)
                  · simp only [hFit, ↓reduceIte]; trivial
              | rand d s =>
                  refine allGameQueriesShortWhere_bind
                    (show AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess
                        n_sess qPredSess (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl (c₀.data.regs s))) from
                      fun _ => trivial)
                    (fun _ _ => trivial)
              | «macro» _ _ _ _ _ => simp [RAMMacros.none, AllGameQueriesShortWhere]
              | halt _ _ => dsimp only; split_ifs <;> trivial
              | const _ _ => dsimp only; split_ifs <;> trivial
              | bin _ _ _ _ => dsimp only; split_ifs <;> trivial
              | copy _ _ | load _ _ | store _ _ | jump _ => trivial
              | branch cnd _ => cases cnd <;> (dsimp only; split_ifs <;> trivial)
            · simp only [hPre, ↓reduceIte]; trivial
      refine allGameQueriesShortWhere_bind hStepShort fun st hSt => ?_
      cases st with
      | fault => trivial
      | halt _ _ => trivial
      | next c' =>
          exact allGameQueriesShortWhere_of_ramCanon_true hLawMP hLawS fuel c' (hC.2 (.next c') hSt)

/-- Helper: any `evalRAMPhase` with `ramCanonQueriesWhere ... (flatR2QBufOK ... true)` satisfies
`AllGameQueriesShortWhere`. -/
private theorem allGameQueriesShortWhere_evalRAMPhase_true {Pt : Type} [BitCodec Pt]
    {ℓ w r₀ T₀ n_sess : ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    {qPredSess : (SessGA ℓ).Domain → Prop} {p₀ : RAMProgram r₀}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    {snap : RAMSnapshot r₀} {inBits : List Bool}
    (hCanon : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess true) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap inBits) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess
      n_sess qPredSess
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ snap inBits) := by
  unfold evalRAMPhase ramRunPhase
  cases hL : ramLoad w snap inBits with
  | none => trivial
  | some c₀ =>
      refine allGameQueriesShortWhere_bind
        (allGameQueriesShortWhere_of_ramCanon_true hLawMP hLawS T₀ c₀ (hCanon c₀ hL))
        (fun res _ => by cases res <;> trivial)

/-- Helper: extract postcondition of `RAMPhaseHaltsFlat` on any support element of
`simulateQ (restrictAnsAt ...) (evalRAMPhase ...)`. -/
theorem support_evalRAMPhase_of_haltsFlat {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ}
    {w r₀ T₀ Q₀ Sp₀ : ℕ} {p₀ : RAMProgram r₀}
    {memPred : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r₀} {inBits : List Bool}
    (hH : RAMPhaseHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG) memPred post snap inBits) :
    ∀ res, res ∈ support (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
        (evalRAMPhase (spec := Prim + G) w RAMMacros.none p₀ T₀ snap inBits)) →
      ∃ tU qP qG wP, post res.1 res.2 tU qP qG wP := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  have hAux : ∀ (fuel qP0 qG0 wP0 : ℕ) (c : RAMCfg r₀),
      ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG) memPred post fuel qP0 qG0 wP0 c →
      ∀ res, res ∈ support (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
          (ramRunWithin (spec := Prim + G) w RAMMacros.none p₀ T₀ fuel c)) →
        ∃ out c' tU qP qG wP, res = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩ tU qP qG wP := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ h; exact False.elim h
    | succ fuel ih =>
        intro qP0 qG0 wP0 c hH'
        obtain ⟨_, _, _, _, _, hst⟩ := hH'
        have hUnf : ramRunWithin (spec := Prim + G) w RAMMacros.none p₀ T₀ (fuel + 1) c =
            (ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c >>= fun st =>
              match st with
              | .next c' => ramRunWithin (spec := Prim + G) w RAMMacros.none p₀ T₀ fuel c'
              | .halt out c' => pure (some (out, c'))
              | .fault => pure none) := rfl
        rw [hUnf, simulateQ_bind]
        intro res hMem
        rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨st, hSt, hPost⟩
        have hSt' := hst st hSt
        cases st with
        | fault => exact False.elim hSt'
        | halt out c' =>
            rw [simulateQ_pure] at hPost
            simp only [support_pure, Set.mem_singleton_iff] at hPost
            exact ⟨out, c', _, _, _, _, hPost, hSt'.2.2.2.2⟩
        | next c' =>
            exact ih _ _ _ c' hSt' res hPost
  intro res hMem
  unfold evalRAMPhase ramRunPhase at hMem
  rw [hLoad, simulateQ_bind] at hMem
  rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨opt, hOpt, hPost⟩
  obtain ⟨out, c', tU, qP, qG, wP, rfl, hP⟩ := hAux T₀ 0 0 0 c₀ hRun opt hOpt
  rw [simulateQ_pure] at hPost
  simp only [support_pure, Set.mem_singleton_iff] at hPost
  subst hPost
  exact ⟨tU, qP, qG, wP, hP⟩

theorem ramStepWithin_nonquery_support {ι₁ ι₂ : Type}
    {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ans₁ : S₁.Domain → ℕ} {ans₂ : S₂.Domain → ℕ}
    (hNoQ : ∀ ptr len outR outLen, p[c.pc]? ≠ some (.query ptr len outR outLen)) :
    ∀ st, st ∈ support (simulateQ (restrictAnsAt (spec := S₂) ans₂) (ramStepWithin (spec := S₂) w RAMMacros.none T p c)) →
      st ∈ support (ramStepWithin (spec := S₁) w RAMMacros.none T p c) ∧
      st ∈ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c) := by
  intro st hSt
  unfold ramStepWithin at hSt ⊢
  cases hp : p[c.pc]? with
  | none =>
      rw [hp] at hSt; rw [simulateQ_pure] at hSt
      simp only [support_pure, Set.mem_singleton_iff] at hSt
      subst hSt; exact ⟨by simp, by simp [supportAnsAt, simulateQ_pure]⟩
  | some instr =>
      rw [hp] at hSt; dsimp only at hSt ⊢
      by_cases hPre : c.time + MainSecurity.ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
      · simp only [hPre, ↓reduceIte] at hSt ⊢
        rw [simulateQ_bind] at hSt
        rcases (mem_support_bind_iff _ _ _).1 hSt with ⟨st₀, hst₀, hPost⟩
        have hPostPure : ∀ {ι : Type} {S : OracleSpec ι}
            [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)] (ans : S.Domain → ℕ),
            st ∈ support (match st₀ with
              | .next c' => if c'.time ≤ T then (pure (RAMStep.next c') : OracleComp (unifSpec + S) _) else pure RAMStep.fault
              | .halt out c' => if c'.time ≤ T then pure (RAMStep.halt out c') else pure RAMStep.fault
              | .fault => pure RAMStep.fault) ∧
            st ∈ support (simulateQ (restrictAnsAt (spec := S) ans) (match st₀ with
              | .next c' => if c'.time ≤ T then (pure (RAMStep.next c') : OracleComp (unifSpec + S) _) else pure RAMStep.fault
              | .halt out c' => if c'.time ≤ T then pure (RAMStep.halt out c') else pure RAMStep.fault
              | .fault => pure RAMStep.fault)) := by
          intro ι S _ _ ans
          cases st₀ with
          | fault =>
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hPost ⊢
              exact ⟨hPost, hPost⟩
          | next c' =>
              dsimp only at hPost ⊢
              by_cases hT : c'.time ≤ T <;>
                (simp only [hT, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hPost ⊢;
                 exact ⟨hPost, hPost⟩)
          | halt out c' =>
              dsimp only at hPost ⊢
              by_cases hT : c'.time ≤ T <;>
                (simp only [hT, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hPost ⊢;
                 exact ⟨hPost, hPost⟩)
        have hStepEq : st₀ ∈ support (ramStep (spec := S₁) w RAMMacros.none p c) ∧
            st₀ ∈ support (simulateQ (restrictAnsAt (spec := S₁) ans₁)
              (ramStep (spec := S₁) w RAMMacros.none p c)) := by
          unfold ramStep at hst₀ ⊢; rw [hp] at hst₀ ⊢
          cases instr with
          | query ptr len outR outLen => exact absurd hp (hNoQ ptr len outR outLen)
          | rand d s =>
              rw [simulateQ_bind] at hst₀
              rcases (mem_support_bind_iff _ _ _).1 hst₀ with ⟨v, _, hv⟩
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
              refine ⟨(mem_support_bind_iff _ _ _).2 ⟨v, by simp, by simp [hv]⟩, ?_⟩
              rw [simulateQ_bind]
              exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], by simp [hv, simulateQ_pure]⟩
          | «macro» _ ptr len _ _ =>
              dsimp only at hst₀ ⊢
              by_cases hF : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) <;>
                (simp only [hF, ↓reduceIte, RAMMacros.none, pure_bind, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst₀ ⊢; exact ⟨hst₀, hst₀⟩)
          | halt ptr len =>
              dsimp only at hst₀ ⊢
              by_cases hF : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) <;>
                (simp only [hF, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst₀ ⊢;
                 exact ⟨hst₀, hst₀⟩)
          | const d v =>
              dsimp only at hst₀ ⊢
              by_cases hF : Fits w v <;>
                (simp only [hF, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst₀ ⊢;
                 exact ⟨hst₀, hst₀⟩)
          | bin op d s₁ s₂ =>
              dsimp only at hst₀ ⊢
              by_cases hF : Fits w (RAMBinOp.eval op (c.data.regs s₁) (c.data.regs s₂)) <;>
                (simp only [hF, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst₀ ⊢;
                 exact ⟨hst₀, hst₀⟩)
          | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst₀ ⊢
              exact ⟨hst₀, hst₀⟩
        refine ⟨(mem_support_bind_iff _ _ _).2 ⟨st₀, hStepEq.1, (hPostPure ans₁).1⟩, ?_⟩
        unfold supportAnsAt; rw [simulateQ_bind]
        exact (mem_support_bind_iff _ _ _).2 ⟨st₀, hStepEq.2, (hPostPure ans₁).2⟩
      · simp only [hPre, ↓reduceIte] at hSt ⊢
        rw [simulateQ_pure] at hSt; simp only [support_pure, Set.mem_singleton_iff] at hSt
        subst hSt; exact ⟨by simp, by simp [supportAnsAt, simulateQ_pure]⟩

/-- Unconditional `AllGameQueriesShortWhere` for any non-query step of `ramStepWithin`. -/
theorem allGameQueriesShortWhere_ramStepWithin_nonquery {Pt : Type} [BitCodec Pt]
    {ℓ r w T n_sess : ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    {qPredSess : (SessGA ℓ).Domain → Prop} {p : RAMProgram r} {c : RAMCfg r}
    (hNoQ : ∀ ptr len outR outLen, p[c.pc]? ≠ some (.query ptr len outR outLen)) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess
      (ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T p c) := by
  unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none => trivial
  | some instr =>
      dsimp only
      by_cases hPre : c.time + MainSecurity.ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
      · simp only [hPre, ↓reduceIte]
        refine allGameQueriesShortWhere_bind ?_ fun s _ => by
          cases s with
          | fault => trivial
          | next _ => dsimp only; split_ifs <;> trivial
          | halt _ _ => dsimp only; split_ifs <;> trivial
        unfold ramStep; rw [hp]
        cases instr with
        | query ptr len outR outLen => exact absurd hp (hNoQ ptr len outR outLen)
        | rand _ s =>
            refine allGameQueriesShortWhere_bind
              (show AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess
                  n_sess qPredSess (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl (c.data.regs s))) from
                fun _ => trivial)
              (fun _ _ => trivial)
        | «macro» _ _ _ _ _ => simp [RAMMacros.none, AllGameQueriesShortWhere]
        | halt _ _ | const _ _ | bin _ _ _ _ => dsimp only; split_ifs <;> trivial
        | copy _ _ | load _ _ | store _ _ | jump _ => trivial
        | branch cnd _ => cases cnd <;> (dsimp only; split_ifs <;> trivial)
      · simp only [hPre, ↓reduceIte]; trivial

/-- Unconditional `AllGameQueriesShortWhere` for `flatModelStage2Comp` at every `o : FlatModelCtx`. -/
theorem flatModelStage2Comp_short {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A K w slotWords T_A Q_A Sp_A n_A nAns_A qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot
      nChMax n_sess nAns_sess : ℕ}
    {ans_A : G.Domain → ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {G_geom : BankGeom w slotWords}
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
    (S : FlatModelSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf counts R hr₂ ws dfltCtx flip
      qFuel₁ qFuel₂ T_R_tot Q_P_tot Q_G_tot W_P_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvPre InvPaused InvDone InvPost InvFin)
    (o : FlatModelCtx G r_A R.r) :
    AllGameQueriesShortWhere (HybS0 w ℓ Pt) (SessGA ℓ) (hybS0CapBudget (Pt := Pt) w ℓ) ansSess
      n_sess qPredSess
      (flatModelStage2Comp w T_A Q_A Sp_A Q_P_tot Q_G_tot n_A ans_A qFuel₂ p_A kindOf R ws flip
        InvPaused InvDone o) := by
  refine allGameQueriesShortWhere_capInrChal (allGameQueriesShortWhere_liftMPrimToHybS0 ?_)
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hFinShort : ∀ tRem qPRem wPRem snap b, InvFin tRem qPRem wPRem snap →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap [b, flip] >>=
          fun p => pure (decodeOrDefault false p.1)) := fun tRem qPRem wPRem snap b hIF =>
    allGameQueriesShortWhere_bind
      (allGameQueriesShortWhere_evalRAMPhase_true S.hLawMPrim S.hLawSess (S.hFin tRem qPRem wPRem snap b hIF).2)
      (fun _ _ => trivial)
  have hLoopShort : ∀ fuelA qFuel rem tRem qPRem wPRem (c_A : RAMCfg r_A) (snap : RAMSnapshot R.r),
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < 2 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      InvPost qFuel rem tRem qPRem wPRem snap →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess
        (flatModelStage2Loop w T_A p_A R (stepFuel w R.tPost R.tPostK ws.game) ws.game.decR flip
          fuelA c_A qFuel snap) := by
    intro fuelA; induction fuelA with
    | zero =>
        intro qFuel rem tRem qPRem wPRem c_A snap _ _ _ hInv
        exact hFinShort _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hInv)
    | succ fuelA ih =>
        intro qFuel rem tRem qPRem wPRem c_A snap hH hC hK hInv
        unfold flatModelStage2Loop
        cases hp : p_A[c_A.pc]? with
        | none =>
            have hStepEq : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A = pure .fault := by
              unfold ramStepWithin ramStep; simp [hp]
            rw [hStepEq, pure_bind]
            exact hFinShort _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hInv)
        | some instr =>
            cases instr with
            | query ptr len outR outLen =>
                dsimp only
                by_cases hPre : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A
                · simp only [hPre, ↓reduceIte]
                  by_cases hFit : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len))
                  · simp only [hFit, ↓reduceIte]
                    cases hDec : BitCodec.decode (α := G.Domain)
                        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with
                    | none => exact hFinShort _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hInv)
                    | some qrem =>
                        rcases qrem with ⟨gq, remQ⟩
                        obtain ⟨hLenLe, hUnpEq, _, hCanonNext⟩ :=
                          ramCanonQueriesAt_at_query S.hLawG hC hp hPre hFit hDec
                        have hGQLen : (BitCodec.encode gq).length ≤ n_A := by
                          have := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
                          rw [hUnpEq] at this; omega
                        have hKindStep : 0 < rem (kindOf gq) ∧
                            ∀ ans : G.Range gq, ShortAnsAt G ans_A gq ans →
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
                              Fits w bits.length → Fits w (c_A.data.regs outR + wsB.length) → c_A'.time ≤ T_A →
                              RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA
                                (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) c_A' := by
                          unfold RAMKindBudgetAt AutoFlatlinkAdvLoop.RAMKindBudgetAt at hK
                          simp only [hp, hPre, hFit, hDec, ↓reduceIte] at hK
                          exact hK
                        have hHNextOf : ∀ ans : G.Range gq, ShortAnsAt G ans_A gq ans →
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
                            Fits w bits.length ∧ Fits w (c_A.data.regs outR + wsB.length) ∧ c_A'.time ≤ T_A ∧
                            ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < 2 * bankSz w)
                              (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A' := by
                          intro ans hSh
                          have hStMem :
                              (let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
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
                                 if c_A'.time ≤ T_A then RAMStep.next c_A' else RAMStep.fault
                               else RAMStep.fault) ∈
                              supportAnsAt (spec := G) ans_A
                                (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
                            unfold supportAnsAt ramStepWithin ramStep
                            have hPre' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
                            simp only [hp, MainSecurity.ramInstrPreCost, hPre', hFit, hDec, ↓reduceIte,
                              bind_assoc, simulateQ_bind]
                            refine (mem_support_bind_iff _ _ _).2 ⟨ans, ?_, ?_⟩
                            · change ans ∈ support (restrictAnsAt (spec := G) ans_A (.inr gq))
                              simp only [restrictAnsAt, support_map, Set.mem_image]
                              exact ⟨⟨ans, hSh⟩, by simp, rfl⟩
                            · by_cases hF1 : Fits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length ∧
                                  Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length)
                              · simp only [hF1]
                                by_cases hT1 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
                                    (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length ≤ T_A
                                · simp [hT1, simulateQ_pure]
                                · simp [hT1, simulateQ_pure]
                              · simp [hF1, pure_bind, simulateQ_pure]
                          have hRes := hH.2.2.2.2.2 _ hStMem
                          dsimp only at hRes
                          by_cases hF : Fits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length ∧
                              Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length)
                          · simp only [hF.1, hF.2, and_self, ↓reduceIte] at hRes
                            by_cases hT' : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
                                (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length ≤ T_A
                            · simp only [hT', ↓reduceIte] at hRes
                              exact ⟨hF.1, hF.2, hT', hRes⟩
                            · simp only [hT', ↓reduceIte] at hRes
                          · simp only [hF, ↓reduceIte] at hRes
                        cases qFuel with
                        | zero => exact hFinShort _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hInv)
                        | succ qFuel' =>
                            obtain ⟨hHPost, hCPost⟩ := S.hPost qFuel' rem tRem qPRem wPRem snap gq hInv hKindStep.1 hGQLen
                            refine allGameQueriesShortWhere_bind
                              (allGameQueriesShortWhere_evalRAMPhase_true S.hLawMPrim S.hLawSess hCPost)
                              (fun res hRes => ?_)
                            obtain ⟨tU, qP, _, wP, _, _, _, hOut⟩ := support_evalRAMPhase_of_haltsFlat hHPost res hRes
                            rcases res with ⟨respBits, snap'⟩
                            cases respBits with
                            | nil => trivial
                            | cons b0 tl =>
                                rcases hOut with hNil | ⟨hRespLen, hPairEnc, hInvNext⟩
                                · dsimp at hNil; cases hNil
                                · have hShA : ShortAnsAt G ans_A gq (ws.game.decR gq (b0 :: tl)) :=
                                    shortAnsAt_of_pair_encode_append hRespLen hPairEnc
                                  obtain ⟨hFb, hFo, hT', hHN⟩ := hHNextOf (ws.game.decR gq (b0 :: tl)) hShA
                                  simp only [hFb, hFo, and_self, hT', ↓reduceIte]
                                  exact ih qFuel' _ _ _ _ _ snap' hHN
                                    (hCanonNext _ hShA hFb hFo hT') (hKindStep.2 _ hShA hFb hFo hT') hInvNext
                  · simp only [hFit, ↓reduceIte]
                    exact hFinShort _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hInv)
                · simp only [hPre, ↓reduceIte]
                  exact hFinShort _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hInv)
            | rand _ _ | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
                dsimp only
                have hNoQ : ∀ p l o ol, p_A[c_A.pc]? ≠ some (.query p l o ol) := by simp [hp]
                refine allGameQueriesShortWhere_bind
                  (allGameQueriesShortWhere_ramStepWithin_nonquery hNoQ) fun st hSt => ?_
                obtain ⟨hStG, hStAnsG⟩ := ramStepWithin_nonquery_support (S₁ := G) (ans₁ := ans_A) hNoQ st hSt
                cases st with
                | fault => exact hFinShort _ _ _ snap false (S.hPostToFin _ _ _ _ _ _ hInv)
                | halt out _ => exact hFinShort _ _ _ snap (decodeOrDefault false out) (S.hPostToFin _ _ _ _ _ _ hInv)
                | next c_A' =>
                    have hHN := hH.2.2.2.2.2 (.next c_A') hStAnsG
                    have hCN := hC.2 (.next c_A') hStAnsG
                    have hKN : RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A' := by
                      unfold RAMKindBudgetAt AutoFlatlinkAdvLoop.RAMKindBudgetAt at hK
                      split at hK
                      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
                      · exact hK c_A' hStG
                    exact ih qFuel rem tRem qPRem wPRem c_A' snap hHN hCN hKN hInv
  rcases o with ⟨ctx, mid⟩
  cases mid with
  | aborted => unfold flatModelStage2Raw; trivial
  | done b snap₂ =>
      unfold flatModelStage2Raw; dsimp only
      split_ifs with hEx
      · obtain ⟨tRem, qPRem, wPRem, _, hID⟩ := hEx
        exact hFinShort _ _ _ snap₂ b (S.hDoneToFin _ _ _ _ hID)
      · trivial
  | paused gq snap₂ c_A fuelA ptr len outR outLen k =>
      unfold flatModelStage2Raw; dsimp only
      split_ifs with hEx
      · obtain ⟨rem, tRem, qPRem, wPRem, _, hIP, hAdvOK⟩ := hEx
        obtain ⟨hHRes, hCRes⟩ := S.hRes gq rem tRem qPRem wPRem snap₂ hIP
        refine allGameQueriesShortWhere_bind
          (allGameQueriesShortWhere_evalRAMPhase_true S.hLawMPrim S.hLawSess hCRes)
          (fun res hRes => ?_)
        obtain ⟨tU, qP, _, wP, _, _, _, hOut⟩ := support_evalRAMPhase_of_haltsFlat hHRes res hRes
        rcases res with ⟨respBits, snap'⟩
        cases respBits with
        | nil => trivial
        | cons b0 tl =>
            rcases hOut with hNil | ⟨hRespLen, hPairEnc, hInvPost⟩
            · dsimp at hNil; cases hNil
            · have hShA : ShortAnsAt G ans_A gq (ws.game.decR gq (b0 :: tl)) :=
                shortAnsAt_of_pair_encode_append hRespLen hPairEnc
              obtain ⟨hFb, hFo, hT', _, hHN, hCN, hKN⟩ := hAdvOK (ws.game.decR gq (b0 :: tl)) hShA
              simp only [hFb, hFo, and_self, hT', ↓reduceIte]
              exact hLoopShort fuelA qFuel₂ rem _ _ _ _ snap' hHN hCN hKN hInvPost
      · trivial

end Stage2CompAndAlgebra

/-! ## §2. Stage-2 Machine Code (`flatModelSubCode`), `ProgAllowed`, Tight Bit Bound, & `flatModelSkel` -/

section ModelStage2Code

/-- Exact PC-independent instruction count of `flatModelSubCode`. -/
@[expose] def flatModelSubLen {r_A : ℕ} (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) : ℕ :=
  relocCallUnit2ALen R.finishP + relocCallUnit2ALen R.resumeP +
    advUnitLenF p_A + relocCallUnit2ALen R.handlePostP + 334

/-- Offset from `basePC` to the `SessGA` answer return bridge `qRetPC` inside `flatModelSubCode`. -/
@[expose] def flatModelSubQRetOff {r_A : ℕ} (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) : ℕ :=
  relocCallUnit2ALen R.finishP + relocCallUnit2ALen R.resumeP +
    advUnitLenF p_A + relocCallUnit2ALen R.handlePostP + 205

/-- Single `PrimHub` return target of `flatModelSubCode` (at caller slot `0`). -/
@[expose] def flatModelSubRetTargets {r_A : ℕ} (p_A : RAMProgram r_A)
    (R : TwoStageRAMTransducer) (basePC : ℕ) : List ℕ :=
  [basePC + flatModelSubQRetOff p_A R + 53 + 1 + 34]

/-- Stage-2 flat Bank-`0..3` coroutine code (`depth = 0`, `numCallers = 1`, `entryOff = 0`)
supporting `fcPaused ∈ {0 (done), 1 (paused), 2 (Stage-1 Catch-C abort)}`, Stage-2 Catch-C
`outBits = []` early-abort in `resumeP` / `handlePostP`, and 5-instruction pre-bridge `fcSessCap`
enforcement (`Q_G_tot` hardware cap on `SessGA` queries). -/
@[expose] def flatModelSubCode {r_A : ℕ}
    (isCoin : Bool) (w slotWords Q_G_tot : ℕ) (flip : Bool)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  let midMinus := if isCoin then 325 else 81
  let afterDPC := midPrimPC - midMinus
  let doneEntryPC := basePC + 4
  let uFinPC := doneEntryPC + 8
  let pausedEntryPC := uFinPC + relocCallUnit2ALen R.finishP
  let uResPC := pausedEntryPC + 6
  let resAbortChkPC := uResPC + relocCallUnit2ALen R.resumeP
  let advQRetPC := resAbortChkPC + 1
  let advBasePC := advQRetPC + 52
  let advQBridgePC := advBasePC + advUnitLenF p_A
  let uPostPC := advQBridgePC + 56
  let postAbortChkPC := uPostPC + relocCallUnit2ALen R.handlePostP
  let advHaltPC := postAbortChkPC + 2
  let advFuelZeroPC := advHaltPC + 6
  let abortSubPC := advHaltPC + 8
  let sessRouterPC := abortSubPC + 3
  let sessBridgePC := sessRouterPC + 5
  let qRetPC := sessBridgePC + 60
  let primCallPC := qRetPC + 53
  let r2DispIdxPC := primCallPC + 69
  let advDispPC := advDispBasePC advBasePC p_A
  let resDispPC := relocCallDispPC2 uResPC R.resumeP
  let postDispPC := relocCallDispPC2 uPostPC R.handlePostP
  let finDispPC := relocCallDispPC2 uFinPC R.finishP
  [ .const fcSessCap Q_G_tot,
    .branch (.eq fcPaused regZero) doneEntryPC,
    .branch (.eq fcPaused regOne) pausedEntryPC,
    .jump abortSubPC ] ++
  flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++
  [ .const fcR2SavePh 2 ] ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uFinPC sessRouterPC hDonePC faultPC R.finishP ++
  flatLoadFlipCode (2 * bankSz w) flip ++
  [ .const fcR2SavePh 0 ] ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uResPC sessRouterPC resAbortChkPC faultPC R.resumeP ++
  [ .branch (.eq regALen regZero) abortSubPC ] ++
  flatAdvQRetCode w slotWords advQRetPC advDispPC ++
  compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    advBasePC advQBridgePC advHaltPC faultPC p_A ++
  flatAdvQBridgeCode w slotWords (2 * bankSz w) 1 advQBridgePC advFuelZeroPC fcFuel2P fcR2SavePh ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uPostPC sessRouterPC postAbortChkPC faultPC R.handlePostP ++
  [ .branch (.eq regALen regZero) abortSubPC,
    .jump advQRetPC ] ++
  extractBoolBitCode fcBit2 advHaltPC ++
  [ .jump doneEntryPC,
    .const fcBit2 0,
    .jump doneEntryPC,
    .const regAPtr (2 * bankSz w),
    .const regALen 0,
    .jump hDonePC,
    .load regTmp1 regAPtr,
    .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regZero) sessBridgePC,
    .branch (.eq fcSessCap regZero) abortSubPC,
    .bin .sub fcSessCap fcSessCap regOne ] ++
  flatR2SessBridgeCode w slotWords sessBridgePC primCallPC qUpPC ++
  flatR2SessRetCode w slotWords qRetPC ++
  [ .copy regRetIdx fcR2SaveRet,
    .jump r2DispIdxPC,
    .const (regHubCaller hrChain) 0 ] ++
  flatHybCallCode isCoin w afterDPC (primCallPC + 1) r2DispIdxPC ++
  idxTableCode fcR2SavePh regTmp1 0 [resDispPC, postDispPC, finDispPC] faultPC

@[simp] theorem flatModelSubCode_length {r_A : ℕ}
    (isCoin : Bool) (w slotWords Q_G_tot : ℕ) (flip : Bool)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    (flatModelSubCode isCoin w slotWords Q_G_tot flip p_A R hr₂
      basePC qUpPC hDonePC midPrimPC faultPC).length = flatModelSubLen p_A R := by
  unfold flatModelSubCode flatModelSubLen
  simp only [List.length_append, List.length_cons, List.length_nil,
    flatLoadBoolPairCode_length, relocCallUnit2A_length, flatLoadFlipCode_length,
    flatAdvQRetCode_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length,
    extractBoolBitCode_length, flatR2SessBridgeCode_length, flatR2SessRetCode_length,
    flatHybCallCode_length, idxTableCode_length]
  omega

theorem flatModelSubRetTargets_bounds {r_A : ℕ} (p_A : RAMProgram r_A)
    (R : TwoStageRAMTransducer) (basePC t : ℕ)
    (ht : t ∈ flatModelSubRetTargets p_A R basePC) :
    basePC ≤ t ∧ t ≤ basePC + flatModelSubLen p_A R := by
  simp only [flatModelSubRetTargets, List.mem_singleton] at ht
  subst ht; unfold flatModelSubQRetOff flatModelSubLen; omega

set_option maxHeartbeats 800000 in
theorem flatModelSubCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (isCoin : Bool) (w slotWords Q_G_tot : ℕ) (flip : Bool)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hHD : tgtOK hDonePC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) (hGe21 : ∀ t, 21 ≤ t → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatModelSubCode isCoin w slotWords Q_G_tot flip p_A R hr₂
        basePC qUpPC hDonePC midPrimPC faultPC) := by
  have pAP : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have pAL : isProtectedCapReg (regALen (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have pRI : isProtectedCapReg (regRetIdx (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have pT1 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have pHC : isProtectedCapReg (regHubCaller (r_A := flatRShift + r_A) hrChain) = false := by
    simp [regHubCaller, not_isProtectedCapReg_fR]
  have mkU2 : ∀ uPC rPC ePC (p₀ : RAMProgram R.r), basePC ≤ uPC → tgtOK rPC → tgtOK ePC →
      ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
        (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀) :=
    fun uPC rPC ePC p₀ h1 hR hE =>
      relocCallUnit2A_progAllowed_bounded (embFlatR2 hr₂) fcBank2 (fun i => not_isProtectedCapReg_embFlatR2 hr₂ i)
        (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀ hR hE hFault (fun t ht _ => hGe t (by omega))
  unfold flatModelSubCode; dsimp only
  repeat apply progAllowed_append
  · simp [ProgAllowed, InstrAllowed, fcSessCap, not_isProtectedCapReg_flatCtrl]
    exact ⟨hGe _ (by omega), hGe _ (by omega), hGe _ (by omega)⟩
  · exact flatLoadBoolPairCode_progAllowed _ _ _
  · simp [ProgAllowed, InstrAllowed, fcR2SavePh, not_isProtectedCapReg_flatCtrl]
  · exact mkU2 _ _ _ _ (by omega) (hGe _ (by omega)) hHD
  · exact flatLoadFlipCode_progAllowed _ _
  · simp [ProgAllowed, InstrAllowed, fcR2SavePh, not_isProtectedCapReg_flatCtrl]
  · exact mkU2 _ _ _ _ (by omega) (hGe _ (by omega)) (hGe _ (by omega))
  · simp [ProgAllowed, InstrAllowed]; exact hGe _ (by omega)
  · exact flatAdvQRetCode_progAllowed _ _ _ _ (hGe _ (by unfold advDispBasePC; omega)) (fun t h1 _ => hGe t (by omega))
  · exact compileAdvUnit_progAllowed_bounded _ _ _ _ _ _ _ _ _ _ _ _
      (fun k => by simp [fAAdv, fAShift, not_isProtectedCapReg_fA]) rfl rfl rfl rfl rfl
      (hGe _ (by omega)) (hGe _ (by omega)) hFault (fun t h1 _ => hGe t (by omega))
  · exact flatAdvQBridgeCode_progAllowed _ _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (hGe _ (by omega)) (fun t h1 _ => hGe t (by omega))
  · exact mkU2 _ _ _ _ (by omega) (hGe _ (by omega)) (hGe _ (by omega))
  · simp [ProgAllowed, InstrAllowed]; exact ⟨hGe _ (by omega), hGe _ (by omega)⟩
  · exact extractBoolBitCode_progAllowed _ _ (by simp [fcBit2, not_isProtectedCapReg_flatCtrl]) (hGe _ (by omega))
  · simp [ProgAllowed, InstrAllowed, fcBit2, fcSessCap, not_isProtectedCapReg_flatCtrl, pAP, pAL, pT1, hHD]
    exact ⟨hGe _ (by omega), hGe _ (by omega), hGe _ (by omega)⟩
  · exact flatR2SessBridgeCode_progAllowed _ _ _ _ _ (hGe _ (by omega)) hQUp (fun t h1 _ => hGe t (by omega))
  · exact flatR2SessRetCode_progAllowed _ _ _ (fun t h1 _ => hGe t (by omega))
  · simp [ProgAllowed, InstrAllowed, pRI, pHC]; exact hGe _ (by omega)
  · exact flatHybCallCode_progAllowed _ _ _ _ _ (hGe21 _ (by omega)) (hGe _ (by omega))
      (fun t h1 _ => hGe t (by omega))
  · exact idxTableCode_progAllowed _ _ (by simp [pT1]) hFault 0 _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact hGe _ (by unfold relocCallDispPC2; omega)

set_option maxHeartbeats 1200000 in
/-- Tight `< immCapC` description-bit bound for `flatModelSubCode`:
`512 * (p_A.map ramInstrBits).sum + relocPhaseBitsTight R.resumeP + relocPhaseBitsTight R.handlePostP +
relocPhaseBitsTight R.finishP + 170000`. -/
theorem flatModelSubCode_instrBits_le {r_A w slotWords Q_G_tot : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin : Bool) (flip : Bool)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (hQGS : Q_G_tot < immCapC)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + flatModelSubLen p_A R + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFault : faultPC < immCapC) :
    ((flatModelSubCode isCoin w slotWords Q_G_tot flip p_A R hr₂
        basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum +
        relocPhaseBitsTight R.resumeP + relocPhaseBitsTight R.handlePostP +
        relocPhaseBitsTight R.finishP + 170000 := by
  have hB : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (k := 2) (by decide)
  have hBSz : bankSz w < immCapC := by omega
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have hSm : ∀ {q : RAMProgram (linkRegs rChain (flatRShift + r_A))} {n : ℕ},
      ProgSmallC q → q.length ≤ n → (q.map ramInstrBits).sum ≤ 500 * n := fun hq hn =>
    le_trans (ramInstrBits_sum_le_of_progSmallC hq) (Nat.mul_le_mul_left 500 hn)
  have hDispLt : ∀ {r₀ : ℕ} (uPC : ℕ) (p₀ : RAMProgram r₀),
      uPC + relocCallUnit2ALen p₀ < immCapC → relocCallDispPC2 uPC p₀ < immCapC := fun uPC p₀ hu => by
    unfold relocCallDispPC2; dsimp only [relocCallUnit2ALen] at hu; omega
  have hAdvDispLt : ∀ b : ℕ, b + advUnitLenF p_A < immCapC → advDispBasePC b p_A < immCapC := fun b hb => by
    have h1 := compileAdvUnit_length_eq_advUnitLenF p_A b 0 0 0
    unfold compileAdvUnit at h1
    simp only [List.length_append,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileAdvBodyAux_length,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStubsAux_length,
      Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStubs_length] at h1
    unfold advDispBasePC; omega
  have mkB2 : ∀ uPC rPC ePC (p₀ : RAMProgram R.r),
      uPC + relocCallUnit2ALen p₀ < immCapC → rPC < immCapC → ePC < immCapC →
      ((relocCallUnit2A (embFlatR2 (r_A := r_A) hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p₀ := fun uPC rPC ePC p₀ h1 h2 h3 =>
    relocCallUnit2A_instrSum_le_sites_immCapC (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uPC rPC ePC faultPC p₀ (fun i => regSmall_embFlatR2 hr₂ i) (regSmall_flatCtrl 6 (by decide)) hB hBSz h1 h2 h3 hFault
  have hApp : ∀ {q₁ q₂ : RAMProgram (linkRegs rChain (flatRShift + r_A))} {a b : ℕ},
      (q₁.map ramInstrBits).sum ≤ a → (q₂.map ramInstrBits).sum ≤ b →
      ((q₁ ++ q₂).map ramInstrBits).sum ≤ a + b := fun h1 h2 => by
    simpa [List.map_append, List.sum_append] using Nat.add_le_add h1 h2
  unfold flatModelSubLen at hEnd
  unfold flatModelSubCode; dsimp only
  refine le_trans (?_ : _ ≤
    500 * 4 + 500 * 7 + 500 * 1 + relocPhaseBitsTight R.finishP + 500 * 5 + 500 * 1 +
    relocPhaseBitsTight R.resumeP + 500 * 1 + 500 * 52 + (512 * (p_A.map ramInstrBits).sum + 456) +
    500 * 56 + relocPhaseBitsTight R.handlePostP + 500 * 2 + 500 * 5 + 500 * 11 +
    500 * 60 + 500 * 51 + 500 * 3 + 500 * 68 + 500 * 7) (by omega)
  repeat apply hApp
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcSessCap, fcPaused, hQGS]; omega) le_rfl
  · exact hSm (flatLoadBoolPairCode_progSmallC fcBit2 (regSmall_flatCtrl 3 (by decide)) flip hB) (by rw [flatLoadBoolPairCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcR2SavePh, c2]) le_rfl
  · exact mkB2 _ _ _ _ (by omega) (by omega) hHD
  · exact hSm (flatLoadFlipCode_progSmallC flip hB) (by rw [flatLoadFlipCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcR2SavePh, c0]) le_rfl
  · exact mkB2 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys]; omega) le_rfl
  · exact hSm (flatAdvQRetCode_progSmallC G_geom (hAdvDispLt _ (by omega)) (by omega)) (by rw [flatAdvQRetCode_length])
  · exact compileAdvUnit_instrSum_le_shifted flatRShift_off_lt _ _ _ _ p_A
      (by change _ + (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB _ _ _ _ p_A).length < 2 ^ 198
          rw [compileAdvUnit_length_eq_advUnitLenF]; unfold immCapC at hEnd; omega)
      (by unfold immCapC at hEnd; omega) (by unfold immCapC at hEnd; omega) (by unfold immCapC at hFault; omega)
  · exact hSm (flatAdvQBridgeCode_progSmallC G_geom fcFuel2P fcR2SavePh (regSmall_flatCtrl 9 (by decide))
      (regSmall_flatCtrl 20 (by decide)) hB (by unfold immCapC; decide) (by omega) (by omega)) (by rw [flatAdvQBridgeCode_length])
  · exact mkB2 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys]; omega) le_rfl
  · exact hSm (extractBoolBitCode_progSmallC fcBit2 _ (regSmall_flatCtrl 3 (by decide)) (by omega)) (by rw [extractBoolBitCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcBit2, fcSessCap, c0, hB, hHD]; omega) le_rfl
  · exact hSm (flatR2SessBridgeCode_progSmallC G_geom (by omega) hQUp (by omega)) (by rw [flatR2SessBridgeCode_length])
  · exact hSm (flatR2SessRetCode_progSmallC G_geom (by omega)) (by rw [flatR2SessRetCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR2SaveRet,
      regHubCaller, regSmall_fR_chain, c0]; omega) le_rfl
  · exact hSm (flatHybCallCode_progSmallC G_geom isCoin
      (by have h45 : 45 < immCapC := (by unfold immCapC; decide); split_ifs <;> omega)
      (by omega) (by omega)) (by rw [flatHybCallCode_length])
  · exact hSm (idxTableCode_progSmallC (regKey := fcR2SavePh) (regTmp := regTmp1) (startIdx := 0) (tgts := _) (faultPC := faultPC)
      (regSmall_flatCtrl 20 (by decide)) (regSmall_sys _)
      (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hFault fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> exact hDispLt _ _ (by omega)) (by rw [idxTableCode_length]; rfl)

/-- Static `SubSkel` for `flatModelSubCode` (`numCallers = 1`, `entryOff = 0`, `qRetOff = flatModelSubQRetOff`). -/
@[expose] def flatModelSkel {r_A w slotWords Q_G_tot : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin : Bool) (flip : Bool)
    (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (hQGS : Q_G_tot < immCapC) (timeBudget Q_P_tot : ℕ) :
    SubSkel (flatRShift + r_A) where
  numCallers := 1
  mkRetTargets := flatModelSubRetTargets p_A R
  hRetLen _ := rfl
  codeLen := flatModelSubLen p_A R
  entryOff := 0
  qRetOff := flatModelSubQRetOff p_A R
  hEntryOff := Nat.zero_le _
  hQRetOff := by unfold flatModelSubQRetOff flatModelSubLen; omega
  mkCode := flatModelSubCode isCoin w slotWords Q_G_tot flip p_A R hr₂
  hCodeLen := flatModelSubCode_length isCoin w slotWords Q_G_tot flip p_A R hr₂
  hRetBounds := flatModelSubRetTargets_bounds p_A R
  hProgAllowed := fun basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD _ hFlt hGe hGe21 =>
    flatModelSubCode_progAllowed isCoin w slotWords Q_G_tot flip p_A R hr₂
      basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hFlt hGe hGe21
  instrBitsBound := 512 * (p_A.map ramInstrBits).sum +
    relocPhaseBitsTight R.resumeP + relocPhaseBitsTight R.handlePostP +
    relocPhaseBitsTight R.finishP + 170000
  hInstrBits := fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
    flatModelSubCode_instrBits_le G_geom isCoin flip p_A R hr₂ hQGS
      basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt
  timeBudget := timeBudget
  queryBudget := Q_P_tot

/-- Fixed Bank-`0..3` Model prologue + Stage-2 glue bits (`natFieldBits` shift + Stage-1 & Stage-2
control/bridge/hub glue). -/
abbrev flatModelProlSubGlue : ℕ := 336000

/-- **Combined Model (`A → R_pref`) Tight Description-Bit Bound:**
`natFieldBits (flatRShift + r_A) + prol.instrBitsBound + skel.instrBitsBound ≤
  ramLinkFactor * ramProgramBits p_A + relocTransducer2BitsTight R + flatModelProlSubGlue`
(exponent **1** on `ramLinkFactor = 2^10`, down from `2^20`!). -/
theorem flatModel_combined_bits_le {r_A : ℕ} (p_A : RAMProgram r_A) (R : TwoStageRAMTransducer) :
    natFieldBits (flatRShift + r_A) +
      (512 * (p_A.map ramInstrBits).sum +
        relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handlePreP +
        relocPhaseBitsTight R.chDoneP + 165000) +
      (512 * (p_A.map ramInstrBits).sum +
        relocPhaseBitsTight R.resumeP + relocPhaseBitsTight R.handlePostP +
        relocPhaseBitsTight R.finishP + 170000) ≤
      ramLinkFactor * ramProgramBits p_A + relocTransducer2BitsTight R + flatModelProlSubGlue := by
  have hShift : natFieldBits (flatRShift + r_A) ≤ natFieldBits r_A + 26 := by
    have h1 := natFieldBits_add_le_small (c := flatRShift) (by unfold flatRShift; decide) r_A
    omega
  have hProg : natFieldBits r_A + (p_A.map ramInstrBits).sum ≤ ramProgramBits p_A := by
    unfold ramProgramBits; omega
  have hLF : ramLinkFactor = 1024 := by decide
  unfold relocTransducer2BitsTight flatModelProlSubGlue
  rw [hLF]
  omega

end ModelStage2Code

/-! ## §3. Stage-2 Execution Engine (`flatModelR2Phase2_exec`, `flatModelAdvPostLoop_exec`, `flatModelSub_exec`) & `AdvSubWhere` -/

section ModelStage2Exec

local macro "fspm2_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regStage, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit2, fcBank2, fcFuel2P, fcSessCap,
      fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, fcR2SavePh,
      embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, rChain, flatRShift, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

theorem isSavedAbove0_ne_fA_or_sys {r_A : ℕ} {rg : Fin (linkRegs rChain (flatRShift + r_A))}
    (h : IsSavedAbove 0 0 rg) :
    (∀ k : Fin (flatRShift + r_A), rg ≠ fA k) ∧
    (rg ≠ regAPtr ∧ rg ≠ regALen ∧ rg ≠ regAOut ∧ rg ≠ regRetIdx ∧
     rg ≠ regOutPtr ∧ rg ≠ regOutLen ∧ rg ≠ regSrcB ∧ rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧
     rg ≠ regTmp3 ∧ rg ≠ regHubCaller hrChain) :=
  fsp_isSavedAbove0_ne_fA_or_sys h

theorem isSavedMemAbove0_not_lt4 {w slotWords a : ℕ}
    (h : IsSavedMemAbove w slotWords 0 a) : 4 * bankSz w ≤ a :=
  fsp_isSavedMemAbove0_not_lt4 h

private theorem unpack_inl_of_flatR2QBufOK {Pt : Type} [BitCodec Pt] {ℓ n_sess rawLen : ℕ}
    {qPredSess : (SessGA ℓ).Domain → Prop} {bs : List Bool}
    {pq : (MPrimGA ℓ Pt).Domain} {rem : List Bool}
    (hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawSess : LawfulBitCodec (SessGA ℓ).Domain)
    (hQBuf : flatR2QBufOK Pt ℓ n_sess qPredSess true rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain) bs = some (.inl pq, rem)) :
    bs = false :: BitCodec.encode pq := by
  rcases decode_of_flatR2QBufOK_true hLawMPrim hLawSess hQBuf hDec with
    ⟨pq', hEq, hBs, _⟩ | ⟨sq, hEq, _, _, _, _, _⟩
  · injection hEq with hP; subst hP; exact hBs
  · cases hEq

private theorem unpack_inr_of_flatR2QBufOK {Pt : Type} [BitCodec Pt] {ℓ n_sess rawLen : ℕ}
    {qPredSess : (SessGA ℓ).Domain → Prop} {bs : List Bool}
    {sq : (SessGA ℓ).Domain} {rem : List Bool}
    (hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawSess : LawfulBitCodec (SessGA ℓ).Domain)
    (hQBuf : flatR2QBufOK Pt ℓ n_sess qPredSess true rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain) bs = some (.inr sq, rem)) :
    qPredSess sq ∧ (BitCodec.encode sq).length ≤ n_sess ∧
      rawLen = (BitCodec.encode sq).length + 1 ∧ bs = true :: BitCodec.encode sq := by
  rcases decode_of_flatR2QBufOK_true hLawMPrim hLawSess hQBuf hDec with
    ⟨pq, hEq, _, _⟩ | ⟨sq', hEq, hP, hL, hR, hBs, _⟩
  · cases hEq
  · injection hEq with hS; subst hS; exact ⟨hP, hL, hR, hBs⟩

/-- Shared environment for Stage-2 `R₂` execution (`resumeP`, `handlePostP`, `finishP`),
unifying Model (`PL.hasOwner = false`) and CLI (`PL.hasOwner = true`). -/
structure FlatR2Stage2Env
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A w slotWords maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_tot : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {n_sess nAns_sess wPCap : ℕ} {extraRets : List ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (G_geom : BankGeom w slotWords)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (abortSubPC sessRouterPC sessBridgePC qRetPC : ℕ)
    (dispPCs : List ℕ)
    (dispBound primStepCost sessStepCost : ℕ)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) where
  hMode : ModeSpec mode spec_out w clsP
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hLawSess : LawfulBitCodec (SessGA ℓ).Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNESess : ShortAnsNonemptyAt (SessGA ℓ) ansSess
  hSlotSess : wordsFor w (n_sess + 1) ≤ slotWords
  hFitSess : Fits w (n_sess + nAns_sess + 1)
  hAnsSessLe : ∀ sq : (SessGA ℓ).Domain, qPredSess sq →
    (BitCodec.encode sq).length ≤ n_sess → ansSess sq ≤ nAns_sess
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    wordsFor w qLen ≤ wPCap →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  PL : FlatR2PrimLayout HE.isCoin w dPC mode 0 dispPCs faultPC p
  hBridgeEq : sessRouterPC + 5 = sessBridgePC
  hCallerFit : Fits w (1 + extraRets.length)
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    ([PL.primCallPC + 1 + 34] ++ extraRets) faultPC p
  hProgAbort : ProgAt p abortSubPC [.const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC]
  hProgRouter : ProgAt p sessRouterPC
    [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
     .branch (.eq regTmp1 regZero) sessBridgePC,
     .branch (.eq fcSessCap regZero) abortSubPC,
     .bin .sub fcSessCap fcSessCap regOne]
  hProgBridge : ProgAt p sessBridgePC (flatR2SessBridgeCode w slotWords sessBridgePC PL.entryPC qUpPC)
  hProgQRet : ProgAt p qRetPC
    (flatR2SessRetCode w slotWords qRetPC ++ [.copy regRetIdx fcR2SaveRet, .jump PL.r2DispIdxPC])
  hPrimCostGe : 100 + (if PL.hasOwner then 2 else 0) + 2 * dispBound ≤ primStepCost
  hSessCostGe : 120 + 54 * n_sess + 21 * nAns_sess + 2 * dispBound ≤ sessStepCost
  hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))},
    parentInv st c₁ →
    (∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
    parentInv st c₂
  hStepGame : ∀ (sq : (SessGA ℓ).Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ)
    (c_up : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (K_after : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
    qPredSess sq → (BitCodec.encode sq).length ≤ n_sess →
    GlobalStateInv w c_up → parentInv st c_up →
    c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 →
    c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
    c_up.data.regs regOutLen = (BitCodec.encode sq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords 0) (BitCodec.encode sq).length = BitCodec.encode sq →
    c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ Q_P_tot →
    (∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a })
      (ansBits : List Bool) (st' : σ_ext) (cap0' cap1' qParent : ℕ)
      (cRet : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') = BitCodec.encode sq ++ ansBits →
      ansBits.length ≤ ansSess sq →
      GlobalStateInv w cRet → parentInv st' cRet →
      cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
      cRet.pc = qRetPC →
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
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime cRet))
        (K_after ans st')) →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_up))
      (stepGame sq st K_after)
  hExitH : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ)
    (c_done : RAMCfg (linkRegs rChain (flatRShift + r_A))),
    GlobalStateInv w c_done → parentInv st c_done →
    c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 →
    c_done.pc = hDonePC →
    Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
    (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
      (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < 4 * bankSz w) →
    decodeOrDefault false
      (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
    c_done.time + parentReserve st ≤ maxTime → qUsed ≤ Q_P_tot →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_done))
      (K_halt b st)

/-- Shared 3-instruction `abortSubPC` exit helper (`regAPtr := 2*bankSz`, `regALen := 0`,
`jump hDonePC`), unifying all Stage-2 early-abort paths across Model and CLI. -/
theorem FlatR2Stage2Env.execAbort {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A w slotWords maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_tot : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {n_sess nAns_sess wPCap : ℕ} {extraRets : List ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {G_geom : BankGeom w slotWords}
    {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
    {abortSubPC sessRouterPC sessBridgePC qRetPC : ℕ}
    {dispPCs : List ℕ} {dispBound primStepCost sessStepCost : ℕ}
    {Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop}
    {parentReserve : σ_ext → ℕ}
    {parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop}
    {stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)}
    {K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}
    (E : FlatR2Stage2Env (Q_P_tot := Q_P_tot) (ansSess := ansSess) (qPredSess := qPredSess)
      (n_sess := n_sess) (nAns_sess := nAns_sess) (wPCap := wPCap) (extraRets := extraRets)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) (p := p)
      HE G_geom R hr₂ abortSubPC sessRouterPC sessBridgePC qRetPC dispPCs
      dispBound primStepCost sessStepCost Rel_final parentReserve parentInv stepGame K_halt)
    {st : σ_ext} {cap0 cap1 : ℕ} {c : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hG : GlobalStateInv w c) (hPar : parentInv st c) (hpc : c.pc = abortSubPC)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hTime : c.time + parentReserve st + 3 ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c))
      (K_halt false st) := by
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  obtain ⟨c_done, hsAb, hGDone, hpcDone, hAPD, hALD, hMemD, _, _, htD, hFrD⟩ :=
    fsp_abortSub_exec (spec := spec_out) (maxTime := maxTime) E.hProgAbort (by unfold Fits; omega) c hG hpc (by omega)
  rw [hsAb]
  have hParDone : parentInv st c_done := E.hParentPres hPar
    (fun rg hAbv => by obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrD rg hS.1 hS.2.1)
    (fun _ _ => by rw [hMemD])
  exact E.hExitH false st cap0 cap1 0 c_done hGDone hParDone
    ((hFrD (capReg 0) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hC0)
    ((hFrD (capReg 1) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hC1)
    hpcDone (by rw [hAPD, hALD, wordsFor_zero]; unfold Fits; omega)
    (fun x hx => by rw [hAPD, hALD, wordsFor_zero, Nat.add_zero] at hx; simp at hx)
    (by rw [hALD]; simp [unpackWords, wordsFor_zero]; rfl) (by omega) (Nat.zero_le _)

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **Unified parametric Stage-2 `R₂` phase runner** (`resumeP`, `handlePostP`, `finishP`) in Bank `2`,
covering both Model (`E.PL.hasOwner = false`) and CLI (`E.PL.hasOwner = true`). -/
theorem flatR2Phase2_exec_gen {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A w slotWords maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_tot : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {n_sess nAns_sess wPCap : ℕ} {extraRets : List ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {G_geom : BankGeom w slotWords}
    {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
    {abortSubPC sessRouterPC sessBridgePC qRetPC : ℕ}
    {dispPCs : List ℕ} {dispBound primStepCost sessStepCost : ℕ}
    {Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop}
    {parentReserve : σ_ext → ℕ}
    {parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop}
    {stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)}
    {K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}
    (E : FlatR2Stage2Env (Q_P_tot := Q_P_tot) (ansSess := ansSess) (qPredSess := qPredSess)
      (n_sess := n_sess) (nAns_sess := nAns_sess) (wPCap := wPCap) (extraRets := extraRets)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) (p := p)
      HE G_geom R hr₂ abortSubPC sessRouterPC sessBridgePC qRetPC dispPCs
      dispBound primStepCost sessStepCost Rel_final parentReserve parentInv stepGame K_halt)
    (phIdx : ℕ) (hPhLt : phIdx < dispPCs.length) (hPhLe3 : phIdx < 3)
    (unitPC exitPC : ℕ) (p₀ : RAMProgram R.r)
    (hDispAt : dispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (hSitesFit : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hDispLe : advDispFuel (advQuerySitesAux 0 p₀).length ≤ dispBound)
    (hProgUnit : ProgAt p unitPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        unitPC sessRouterPC exitPC faultPC p₀))
    {T₀ tRem qPRem wPRem tReserve : ℕ}
    {post₀ : List Bool → RAMSnapshot R.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (K_cont : List Bool → RAMCfg R.r → (σ_ext × ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_none : (σ_ext × ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hPostBounds : ∀ out snap tU qP qG wP, post₀ out snap tU qP qG wP →
      tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
    (hwPRemLe : wPRem ≤ wPCap)
    (snap : RAMSnapshot R.r) (inBits : List Bool) (c₀ : RAMCfg R.r)
    (hLoad : ramLoad w snap inBits = some c₀)
    (hFitsSnap : RAMDataFits w snap.data)
    (hHalts : ramRunHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w p₀ T₀ T₀ (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w) post₀ T₀ 0 0 0 c₀)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (flatR2QBufOK Pt ℓ n_sess qPredSess true) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess) T₀ c₀)
    (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ)
    (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in)
    (hpcIn : c_in.pc = unitPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hPhIn : c_in.data.regs fcR2SavePh = phIdx)
    (hCapIn : c_in.data.regs fcSessCap = sessRem₀)
    (hCapFit : Fits w sessRem₀)
    (hR2In : ∀ i : Fin R.r, c_in.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hTimeIn : c_in.time +
      (2 * tRem + primStepCost * qPRem + sessStepCost * sessRem₀ + 12 * wPRem) +
      tReserve + parentReserve st₀ + 25 ≤ maxTime)
    (hExit : ∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (tU qP qG wP : ℕ)
      (st' : σ_ext) (sessRem' cap0' cap1' : ℕ)
      (c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ tU qP qG wP →
      RAMDataFits w c₀'.data →
      tU ≤ tRem → qP ≤ qPRem → wP ≤ wPRem → sessRem' ≤ sessRem₀ →
      GlobalStateInv w c_ex → parentInv st' c_ex →
      c_ex.pc = exitPC →
      c_ex.data.regs (capReg 0) = cap0' → c_ex.data.regs (capReg 1) = cap1' →
      c_ex.data.regs fcBank2 = 2 * bankSz w →
      c_ex.data.regs fcSessCap = sessRem' →
      c_ex.data.regs regALen = outBits.length →
      2 * bankSz w ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 3 * bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R.r, c_ex.data.regs (embFlatR2 hr₂ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = c₀'.data.mem u) →
      (∀ k : Fin (flatRShift + r_A),
        fA (r_R := rChain) k ≠ fcHybSaveOut →
        (E.PL.hasOwner = true → fA (r_R := rChain) k ≠ fcHybOwner) →
        fA (r_R := rChain) k ≠ fcSessCap →
        fA (r_R := rChain) k ≠ fcR2SaveOut → fA (r_R := rChain) k ≠ fcR2SaveRet →
        fA (r_R := rChain) k ≠ fcR2SaveQLen →
        (∀ i : Fin R.r, fA (r_R := rChain) k ≠ embFlatR2 hr₂ i) →
        c_ex.data.regs (fA k) = c_in.data.regs (fA k)) →
      (∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 1) ∨
          (flatSlot w slotWords 2 ≤ a ∧ a < 4 * bankSz w)) →
        c_ex.data.mem a = c_in.data.mem a) →
      c_ex.time + (2 * (tRem - tU) + primStepCost * (qPRem - qP) +
        sessStepCost * sessRem' + 12 * (wPRem - wP)) +
        tReserve + parentReserve st' + 19 ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
        (K_cont outBits c₀' (st', sessRem'))) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub HE.simMPrim
        (fun sq ⟨s, r⟩ K => match r with
          | 0 => K_halt false s
          | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
        (fun res st' => match res with
          | some (out, c₀') => K_cont out c₀' st'
          | none => K_none st')
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₀ T₀ T₀ c₀))
        (st₀, sessRem₀)) := by
  rcases E with ⟨hMode, hLawMPrim, hLawSess, hShortNEMPrim, hShortNESess, hSlotSess, hFitSess,
    hAnsSessLe, hMPrimFit, PL, hBridgeEq, _hCallerFit, H, hProgAbort, hProgRouter, hProgBridge,
    hProgQRet, hPrimCostGe, hSessCostGe, hParentPres, hStepGame, hExitH⟩
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFits0 : RAMDataFits w c₀.data := ramDataFits_ramLoad hFitsSnap hLoad
  have hC0pc : c₀.pc = 0 := by simp only [ramLoad] at hLoad; split_ifs at hLoad; cases hLoad; rfl
  have hC0t : c₀.time = 0 := by simp only [ramLoad] at hLoad; split_ifs at hLoad; cases hLoad; rfl
  have hHalts' := fsp_ramRunHaltsFlat_with_qG_le (ramRunHaltsFlat_with_dataFits hFits0 hHalts)
  have hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess) :=
    fun q => by rcases q with pq | sq
                · obtain ⟨a, ha⟩ := hShortNEMPrim pq; exact ⟨a, (shortAnsAt_sum_inl_iff _ _ _ _).2 ha⟩
                · obtain ⟨a, ha⟩ := hShortNESess sq; exact ⟨a, (shortAnsAt_sum_inr_iff _ _ _ _).2 ha⟩
  have hPostB4 : ∀ out snap tU qP qG wP,
      ((post₀ out snap tU qP qG wP ∧ RAMDataFits w snap.data) ∧ qG ≤ 0 + T₀) →
      tU ≤ tRem ∧ qP ≤ qPRem ∧ qG ≤ 0 + T₀ ∧ wP ≤ wPRem := fun out snap tU qP qG wP h =>
    let ⟨h1, h2, h3⟩ := hPostBounds out snap tU qP qG wP h.1.1; ⟨h1, h2, h.2, h3⟩
  obtain ⟨hPQRetBody, hPQRetTail⟩ := ProgAt.split_append hProgQRet
  have hCallerLt : 0 < ([PL.primCallPC + 1 + 34] ++ extraRets).length := by simp
  have hRetTarget : ([PL.primCallPC + 1 + 34] ++ extraRets)[0]'hCallerLt = PL.primCallPC + 1 + 34 := rfl
  let stepGameCap : (sq : (SessGA ℓ).Domain) → (σ_ext × ℕ) →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → (σ_ext × ℕ) →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :=
    fun sq ⟨s, r⟩ K => match r with | 0 => K_halt false s | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r'))
  let Inv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (σ_ext × ℕ) → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun tU qP _ wP cap0' cap1' ⟨st, sessRem⟩ c_L =>
      c_L.data.regs regZero = 0 ∧ c_L.data.regs regOne = 1 ∧ c_L.data.regs regW = w ∧
      (∀ a, (a < 2 * bankSz w ∨ 3 * bankSz w ≤ a) → c_L.data.mem a < 2 ^ w) ∧
      (∀ a ∈ c_L.touched, a < 15 * bankSz w) ∧ (∀ cls : Fin 4, c_L.data.regs (capReg cls) < 2 ^ w) ∧
      parentInv st c_L ∧ c_L.data.regs (capReg 0) = cap0' ∧ c_L.data.regs (capReg 1) = cap1' ∧
      c_L.data.regs fcBank2 = 2 * bankSz w ∧ c_L.data.regs fcR2SavePh = phIdx ∧
      c_L.data.regs fcSessCap = sessRem ∧ sessRem ≤ sessRem₀ ∧
      (∀ k : Fin (flatRShift + r_A),
        fA (r_R := rChain) k ≠ fcHybSaveOut → (PL.hasOwner = true → fA (r_R := rChain) k ≠ fcHybOwner) →
        fA (r_R := rChain) k ≠ fcSessCap → fA (r_R := rChain) k ≠ fcR2SaveOut →
        fA (r_R := rChain) k ≠ fcR2SaveRet → fA (r_R := rChain) k ≠ fcR2SaveQLen →
        (∀ i : Fin R.r, fA (r_R := rChain) k ≠ embFlatR2 hr₂ i) → c_L.data.regs (fA k) = c_in.data.regs (fA k)) ∧
      (∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 1) ∨
          (flatSlot w slotWords 2 ≤ a ∧ a < 4 * bankSz w)) → c_L.data.mem a = c_in.data.mem a) ∧
      c_L.time + 2 * tRem + primStepCost * qPRem + sessStepCost * sessRem + 12 * wPRem +
        tReserve + parentReserve st + 25 ≤ maxTime + 2 * tU + primStepCost * qP + 12 * wP
  have hMain := relocCallUnit2A_exec_foldQB (spec_out := spec_out) (Prim := MPrimGA ℓ Pt) (G := SessGA ℓ)
    (bPrim := mprimAnsBudget ℓ) (ansG := ansSess) (ansOut := ansOut) (clsP := clsP)
    (embFlatR2 hr₂) (embFlatR2_injective hr₂) (embFlatR2_ne_sys hr₂)
    fcBank2 (2 * bankSz w) (bankSz w) unitPC sessRouterPC exitPC faultPC p₀
    HE.simMPrim stepGameCap Inv Rel_final K_cont K_none
    hw1 (by omega) (by unfold Fits; omega) (by unfold Fits; omega) hSitesFit hProgUnit
    -- hInvBank
    (fun {tU qP _ wP _ _ st c_L} hI ⟨f', c₀', hteq, hH'⟩ => by
      rcases st with ⟨stP, sessRem⟩; obtain ⟨hZ, _, _, _, _, _, _, _, _, hBk, _, _, _, _, _, hT⟩ := hI
      obtain ⟨htLe, hqPLe, _, hwPLe⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH'
      rw [hteq] at htLe; have := Nat.mul_le_mul_left primStepCost hqPLe; exact ⟨hZ, hBk, by omega⟩)
    -- hInvStep
    (fun {tU qP _ wP cap0' cap1' st c_L c_L'} hI ht2 _ htc hFrR hFrM => by
      rcases st with ⟨stP, sessRem⟩
      obtain ⟨hZ, hO, hW, hMF, hTc, hCF, hPar, hC0, hC1, hBk, hPh, hSC, hSCLe, hFrFA, hMem0, hT⟩ := hI
      refine ⟨(hFrR _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))).trans hZ,
        (hFrR _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))).trans hO,
        (hFrR _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))).trans hW,
        fun a ha => by rw [hFrM a (by omega)]; exact hMF a ha,
        fun a ha => (Finset.mem_union.1 (htc ha)).elim (hTc a) (fun h1 => by have := (Finset.mem_Ico.1 h1).2; omega),
        fun cls => by rw [hFrR _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))]; exact hCF cls,
        hParentPres hPar (fun rg hAbv => by obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrR rg hS.2.2.2.2.2.2.2.1 (fun _ => hFA _))
          (fun addr hAbv => hFrM addr (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))),
        (hFrR _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))).trans hC0,
        (hFrR _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))).trans hC1,
        (hFrR _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))).trans hBk,
        (hFrR _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))).trans hPh,
        (hFrR _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))).trans hSC, hSCLe,
        fun k h1 hOw h2 h3 h4 h5 h6 => (hFrR (fA k) (reg_ne_of_val (by fspm2_val)) h6).trans (hFrFA k h1 hOw h2 h3 h4 h5 h6),
        fun a ha => (hFrM a (by rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right; right] <;>
          [omega; omega; (have := flatSlot_ge_three_bank w slotWords 2; omega)])).trans (hMem0 a ha), by omega⟩)
    -- hQueryPrim
    (fun tU qP qG wP cap0' cap1' st c₀ c_q ptr len outR outLen k hk pq rem K_after
      hFitsC0 _ _ hC0t _ _ hDec hQBuf _ hAnsAll hpcQ _ hALQ hAPGe hAPEnd hUnpQ hAOQ hRTQ
      hRegsQ hMemQ ⟨c_pre, hInvP, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hKAfter => by
      rcases st with ⟨stP, sessRem⟩
      obtain ⟨hZ, hO, hW, hMF, hTc, hCF, hPar, hC0, hC1, hBk, hPh, hSC, hSCLe, hFrFA, hMem0, hT⟩ := hInvP
      intro hQB0 hQB1; obtain ⟨hCap0Pos, hQBNext⟩ := HE.hSimQB pq K_after cap0' cap1' hQB0 hQB1
      have hUnpPQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = false :: BitCodec.encode pq := by
        rw [hUnpQ]; exact unpack_inl_of_flatR2QBufOK hLawMPrim hLawSess hQBuf hDec
      have hG_q : GlobalStateInv w c_q := fsp_mkGInv_bank (bankBase := 2 * bankSz w)
        ((hFrQ _ (fsp_notMem5_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hZ)
        ((hFrQ _ (fsp_notMem5_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hO)
        ((hFrQ _ (fsp_notMem5_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hW)
        (fun a ha => by rw [hmemQ]; exact hMF a (by omega)) hMemQ hFitsC0.2
        (fun a ha => by rw [htcQ] at ha; exact hTc a ha) (fun cls => by rw [hFrQ _ (fsp_notMem5_cap cls)]; exact hCF cls)
      obtain ⟨a0, ha0⟩ := hShortNEMPrim pq; obtain ⟨_, _, _, f0, hH0⟩ := hAnsAll ⟨a0, ha0⟩
      obtain ⟨htLe0, hqPLe0, _, hwPLe0⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH0
      dsimp only [FlatSessionPrologueCore.relocQNextCfg] at htLe0 hwPLe0
      have hMulP0 : primStepCost * (qP + 1) ≤ primStepCost * qPRem := Nat.mul_le_mul_left _ hqPLe0
      rw [Nat.mul_succ] at hMulP0
      have hLenEqPQ : c₀.data.regs len = (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length := by
        have h1 := unpackWords_length hw0 c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)
        rw [hUnpPQ, hALQ] at h1; simpa using h1.symm
      have hM0 := hMPrimFit pq (by rw [← hLenEqPQ]; omega)
      have hAPtrLt : c_q.data.regs regAPtr < 15 * bankSz w := by
        have : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
          rw [hALQ, hLenEqPQ]; change 1 ≤ wordsFor w ((BitCodec.encode pq).length + 1)
          rw [wordsFor_succ hw0]; exact Nat.succ_pos _
        omega
      obtain ⟨s3, eR, hGs3, hpcS3, htS3, hmemS3, hqS3, htcS3, hFrS3⟩ :=
        fsp_bit0Router_exec (spec := spec_out) (maxTime := maxTime) hw1
          (by simpa using hProgRouter 0 (by simp)) (hProgRouter 1 (by simp)) (hProgRouter 2 (by simp))
          c_q hG_q hpcQ false (fsp_bit0_of_unpack_cons hw0 hUnpPQ) hAPtrLt (by omega)
      obtain ⟨c_br, eBr, hGBr, hpcBr, _, _, hmemBr, hqBr, htBr, hFrBr⟩ :=
        flatR2SessBridgeCode_exec_mprim (spec := spec_out) (maxTime := maxTime) G_geom hProgBridge
          (BitCodec.encode pq) s3 hGs3 hpcS3
          (by rw [hmemS3, hFrS3 _ (reg_ne_of_val (by fspm2_val)), hFrS3 _ (reg_ne_of_val (by fspm2_val))]; exact hUnpPQ)
          (by rw [hFrS3 _ (reg_ne_of_val (by fspm2_val))]; exact hAPtrLt) (by omega)
      obtain ⟨c_q1, eSetC, hpcQ1, hmemQ1, hqQ1, htcQ1, htQ1, hHCQ1, hOwQ1, hFrQ1⟩ :=
        PL.exec_prefix (spec := spec_out) (maxTime := maxTime) hw1 (Nat.two_pow_pos w) c_br hpcBr
          (by rw [htBr, htS3]; split_ifs at hPrimCostGe ⊢ <;> omega)
      have hFrQ1_sys : ∀ (j : ℕ) (hj : j < 22), j ≠ 16 → c_q1.data.regs (sysReg j hj) = c_q.data.regs (sysReg j hj) :=
        fun j hj h16 => by
          rw [hFrQ1 _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val)),
            hFrBr _ (reg_not_mem_of_val (by fspm2_val)), hFrS3 _ (reg_ne_of_val (by fspm2_val))]
      have hG_q1 : GlobalStateInv w c_q1 := fsp_mkGInv_frame (W := [regHubCaller hrChain, fcHybOwner]) hGBr
        (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrQ1 rg h.1 (fun _ => h.2))
        (reg_not_mem_of_val (by fspm2_val)) (reg_not_mem_of_val (by fspm2_val))
        (reg_not_mem_of_val (by fspm2_val)) (fun cls => reg_not_mem_of_val (by fspm2_val))
        (fun a => by rw [hmemQ1]; exact hGBr.hMemFits a) (fun a ha => by rw [htcQ1] at ha; exact hGBr.hTouched a ha)
      have hC0_q1 : c_q1.data.regs (capReg 0) = cap0' := by
        rw [hFrQ1 _ (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val)),
          hFrBr _ (reg_not_mem_of_val (by fspm2_val)), hFrS3 _ (reg_ne_of_val (by fspm2_val)),
          hFrQ _ (fsp_notMem5_cap 0), hC0]
      have hAP_q1 : c_q1.data.regs regAPtr = c_q.data.regs regAPtr := hFrQ1_sys 10 (by decide) (by decide)
      have hAL_q1 : c_q1.data.regs regALen = c_q.data.regs regALen := hFrQ1_sys 11 (by decide) (by decide)
      have hAO_q1 : c_q1.data.regs regAOut = c_q.data.regs regAOut := hFrQ1_sys 12 (by decide) (by decide)
      have hRT_q1 : c_q1.data.regs regRetIdx = k := (hFrQ1_sys 13 (by decide) (by decide)).trans hRTQ
      have hMem_q1 : c_q1.data.mem = c_q.data.mem := (hmemQ1.trans hmemBr).trans hmemS3
      obtain ⟨nextC, eHyb, hNextProps⟩ := HE.exec_mprim (G_other := SessGA ℓ) G_geom hMode
        hCallerLt hRetTarget H PL.hProgHyb pq rem c_q1 hG_q1 hpcQ1 hHCQ1
        (by rw [hC0_q1]; exact hCap0Pos) (by rw [hAP_q1, hAL_q1]; omega)
        (by rw [hAL_q1, hALQ, hLenEqPQ]; exact hM0.1) (by rw [hAL_q1, hALQ, hLenEqPQ]; exact hM0.2.1)
        (by rw [hMem_q1, hAP_q1, hAL_q1, hUnpQ]; exact hDec)
        (fun a ha => by
          obtain ⟨hF1, hF2⟩ := hM0.2.2 a ha; obtain ⟨_, _, hIcoA, _, hHA⟩ := hAnsAll ⟨a, ha⟩
          obtain ⟨htLeA, hqPLeA, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
          dsimp only [FlatSessionPrologueCore.relocQNextCfg] at htLeA hwPLeA
          have hMulPA := Nat.mul_le_mul_left primStepCost hqPLeA; rw [Nat.mul_succ] at hMulPA
          have hOutEnd : c_q1.data.regs regAOut +
              (packBits w (BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q'))).length ≤ 4 * bankSz w := by
            rw [hAO_q1, hAOQ]; have := fsp_bank_outEnd_le (bankBase := 2 * bankSz w) hIcoA; omega
          refine ⟨hF1, hF2, hOutEnd, ?_⟩
          rw [hAL_q1, hALQ, htQ1, htBr, htS3]; split_ifs at hPrimCostGe ⊢ <;> omega)
        (by rw [hAL_q1, hALQ, htQ1, htBr, htS3]; split_ifs at hPrimCostGe ⊢ <;> omega)
      rw [eR, eBr, eSetC, eHyb]
      refine CoupPure.bind (CoupPure.refl (HE.simMPrim pq)) fun ans _ hEqAns => ?_
      subst hEqAns
      obtain ⟨hGN, hpcN, hOLN, _, _, hC0N, hFrN, hMemInN, hMemOutN, _, htN⟩ := hNextProps ans
      obtain ⟨_, _, hOutIco, _, hHA⟩ := hAnsAll ans
      obtain ⟨htLeA, hqPLeA, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
      dsimp only [FlatSessionPrologueCore.relocQNextCfg] at htLeA
      have hMulPA := Nat.mul_le_mul_left primStepCost hqPLeA; rw [Nat.mul_succ] at hMulPA
      have hFrFA_q1 : ∀ k : Fin (flatRShift + r_A),
          fA (r_R := rChain) k ≠ fcR2SaveRet → fA (r_R := rChain) k ≠ fcR2SaveOut →
          (PL.hasOwner = true → fA (r_R := rChain) k ≠ fcHybOwner) →
          c_q1.data.regs (fA k) = c_q.data.regs (fA k) := fun k h1 h2 hOw => by
        rw [hFrQ1 (fA k) (reg_ne_of_val (by fspm2_val)) hOw,
          hFrBr (fA k) (by simp [h1, h2, (reg_ne_of_val (by fspm2_val) : fA (r_R := rChain) k ≠ regTmp1)]),
          hFrS3 (fA k) (reg_ne_of_val (by fspm2_val))]
      have hPhN : (nextC ans).data.regs fcR2SavePh = phIdx := by
        rw [hFrN fcR2SavePh (isHubSavedReg_flatCtrl 0 20 (by decide)) (reg_ne_of_val (by fspm2_val))]
        dsimp only [fcR2SavePh, flatCtrl]
        rw [hFrFA_q1 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val)),
          hFrQ _ (fsp_notMem5_fA _)]; exact hPh
      have hOwN : PL.hasOwner = true → (nextC ans).data.regs fcHybOwner = 1 := fun hOw =>
        (hFrN fcHybOwner (isHubSavedReg_flatCtrl 0 1 (by decide)) (reg_ne_of_val (by fspm2_val))).trans (hOwQ1 hOw)
      obtain ⟨c_d, eIdx, hpcD, hFrD, hmemD, hqD, htcD, htD⟩ :=
        PL.exec_suffix (spec := spec_out) (maxTime := maxTime) G_geom.hw_lo hPhLt hPhLe3 (nextC ans) hpcN hGN.hZero hPhN hOwN
          (by rw [hAL_q1, hALQ, htQ1, htBr, htS3] at htN; split_ifs at hPrimCostGe htN ⊢ <;> omega)
      rw [eIdx]
      have hDispTime : c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime := by
        rw [hAL_q1, hALQ, htQ1, htBr, htS3] at htN; split_ifs at hPrimCostGe htN htD <;> omega
      have hRegOutN : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ regTmp1 → c_d.data.regs rg = c_q1.data.regs rg :=
        fun rg hH hSO hT1 => (hFrD rg hT1).trans (hFrN rg hH hSO)
      let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      let ws := packBits w bits
      have hOutLenEq : c_d.data.regs regOutLen = bits.length := (hFrD _ (reg_ne_of_val (by fspm2_val))).trans hOLN
      have hRetIdxEq : c_d.data.regs regRetIdx = k :=
        (hRegOutN regRetIdx (isHubSavedReg_regRetIdx hrChain 0) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hRT_q1
      have hR2EqD : ∀ i : Fin R.r, c_d.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i := fun i => by
        rw [hRegOutN (embFlatR2 hr₂ i) (isHubSavedReg_fA hrChain 0 _) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))]
        dsimp only [embFlatR2]
        rw [hFrFA_q1 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val))]
        exact hRegsQ i
      have hMem2D : ∀ u < bankSz w, c_d.data.mem (2 * bankSz w + u) = writeWords c₀.data.mem (c₀.data.regs outR) ws u := by
        have h1 := fsp_bank_writeWords_mem (bankBase := 2 * bankSz w) (mem₀ := c₀.data.mem) (hAO_q1.trans hAOQ) hOutIco hMemInN
          (fun u hu hOut => hMemOutN (2 * bankSz w + u) (Or.inl (by unfold hubBuf1Addr; omega)) hOut)
          (fun u hu => by rw [hMem_q1]; exact hMemQ u hu)
        intro u hu; rw [hmemD]; exact h1 u hu
      have hOutEndB : c_q1.data.regs regAOut + ws.length ≤ 3 * bankSz w := by
        rw [hAO_q1, hAOQ]; have := fsp_bank_outEnd_le (bankBase := 2 * bankSz w) hOutIco; dsimp only [ws, bits]; omega
      have hOutGeB : 2 * bankSz w ≤ c_q1.data.regs regAOut := by rw [hAO_q1, hAOQ]; exact fsp_bank_outGe w (2 * bankSz w) _
      refine hKAfter ans c_d (hpcD.trans hDispAt) hOutLenEq hRetIdxEq hR2EqD hMem2D hDispTime
        (fun c_after hpcA hmemA hqA htcA htA hOutLenA hFrA => ?_) (hQBNext ans).1 (hQBNext ans).2
      have hAbvEq : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsSavedAbove 0 0 rg → c_after.data.regs rg = c_pre.data.regs rg := fun rg hAbv => by
        obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
        rw [hFrA rg hS.2.2.2.2.2.2.2.1 (hFA _),
          hRegOutN rg (isHubSavedReg_of_isSavedAbove hAbv) (hFA _) hS.2.2.2.2.2.2.2.1,
          hFrQ1 rg hS.2.2.2.2.2.2.2.2.2.2 (fun _ => hFA _),
          hFrBr rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨isSavedAbove_ne_flatCtrl hAbv 18 (by decide), isSavedAbove_ne_flatCtrl hAbv 17 (by decide), hS.2.2.2.2.2.2.2.1⟩),
          hFrS3 rg hS.2.2.2.2.2.2.2.1, hFrQ rg (fsp_notMem5_abv hAbv)]
      have hMemOutEq : ∀ a, (a < 2 * bankSz w ∨ 3 * bankSz w ≤ a) →
          (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_after.data.mem a = c_pre.data.mem a :=
        fun a hB hH => by rw [hmemA, hmemD, hMemOutN a hH (by dsimp only [ws, bits] at hOutEndB; rcases hB with h | h <;> [left; right] <;> omega), hMem_q1, hmemQ]
      refine ⟨(hFrA _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrD _ (reg_ne_of_val (by fspm2_val))).trans hGN.hZero),
        (hFrA _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrD _ (reg_ne_of_val (by fspm2_val))).trans hGN.hOne),
        (hFrA _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrD _ (reg_ne_of_val (by fspm2_val))).trans hGN.hW),
        fun a _ => by rw [hmemA, hmemD]; exact hGN.hMemFits a,
        fun a ha => by rw [htcA, htcD] at ha; exact hGN.hTouched a ha,
        fun cls => by rw [hFrA _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)), hFrD _ (reg_ne_of_val (by fspm2_val))]; exact hGN.hCapsFit cls,
        hParentPres hPar hAbvEq (fun a hAbv => hMemOutEq a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)) (isSavedMemAbove_not_hub G_geom hAbv)),
        by rw [hFrA _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)), hFrD _ (reg_ne_of_val (by fspm2_val)), hC0N, hC0_q1],
        (hAbvEq (capReg 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by decide, rfl⟩))))).trans hC1,
        by rw [hFrA fcBank2 (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)),
             hRegOutN fcBank2 (isHubSavedReg_flatCtrl 0 6 (by decide)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))]
           dsimp only [fcBank2, flatCtrl]
           rw [hFrFA_q1 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val)), hFrQ _ (fsp_notMem5_fA _)]; exact hBk,
        (hFrA fcR2SavePh (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrD _ (reg_ne_of_val (by fspm2_val))).trans hPhN),
        by rw [hFrA fcSessCap (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)),
             hRegOutN fcSessCap (isHubSavedReg_flatCtrl 0 21 (by decide)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))]
           dsimp only [fcSessCap, flatCtrl]
           rw [hFrFA_q1 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (fun _ => reg_ne_of_val (by fspm2_val)), hFrQ _ (fsp_notMem5_fA _)]; exact hSC,
        hSCLe,
        fun j h1 hOw h2 h3 h4 h5 h6 => by
          rw [hFrA (fA j) (reg_ne_of_val (by fspm2_val)) (h6 outLen),
            hRegOutN (fA j) (isHubSavedReg_fA hrChain 0 j) h1 (reg_ne_of_val (by fspm2_val)),
            hFrFA_q1 j h4 h3 hOw, hFrQ (fA j) (fsp_notMem5_fA j)]; exact hFrFA j h1 hOw h2 h3 h4 h5 h6,
        fun a ha => by
          have hB : a < 2 * bankSz w ∨ 3 * bankSz w ≤ a := by
            rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩; · left; exact h
            · right; exact h
            · right; have := flatSlot_ge_three_bank w slotWords 2; omega
          have hH : a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a := by
            left; unfold hubBuf1Addr; rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩
            · omega
            · have := flatSlot_end_le_four_bank G_geom (s := 1) (by decide); omega
            · omega
          exact (hMemOutEq a hB hH).trans (hMem0 a ha),
        by rw [hAL_q1, hALQ, htQ1, htBr, htS3] at htN
           have : primStepCost * (qP + 1) = primStepCost * qP + primStepCost := Nat.mul_succ _ _
           split_ifs at hPrimCostGe htN htD <;> omega⟩)
    -- hQueryGame
    (fun tU qP qG wP cap0' cap1' st c₀ c_q ptr len outR outLen k hk sq rem K_after
      hFitsC0 _ _ hC0t _ _ hDec hQBuf _ hAnsAll hpcQ _ hALQ hAPGe hAPEnd hUnpQ hAOQ hRTQ
      hRegsQ hMemQ ⟨c_pre, hInvP, htQ, hqQ, htcQ, hmemQ, hFrQ⟩ hKAfter => by
      rcases st with ⟨stP, sessRem⟩
      obtain ⟨hZ, hO, hW, hMF, hTc, hCF, hPar, hC0, hC1, hBk, hPh, hSC, hSCLe, hFrFA, hMem0, hT⟩ := hInvP
      obtain ⟨hPredSQ, hSQLenLe, hRawLenEq, hUnpSQ0⟩ := unpack_inr_of_flatR2QBufOK hLawMPrim hLawSess hQBuf hDec
      have hUnpSQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = true :: BitCodec.encode sq := by rw [hUnpQ]; exact hUnpSQ0
      have hG_q : GlobalStateInv w c_q := fsp_mkGInv_bank (bankBase := 2 * bankSz w)
        ((hFrQ _ (fsp_notMem5_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hZ)
        ((hFrQ _ (fsp_notMem5_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hO)
        ((hFrQ _ (fsp_notMem5_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hW)
        (fun a ha => by rw [hmemQ]; exact hMF a (by omega)) hMemQ hFitsC0.2
        (fun a ha => by rw [htcQ] at ha; exact hTc a ha) (fun cls => by rw [hFrQ _ (fsp_notMem5_cap cls)]; exact hCF cls)
      obtain ⟨a0, ha0⟩ := hShortNESess sq; obtain ⟨_, _, _, f0, hH0⟩ := hAnsAll ⟨a0, ha0⟩
      obtain ⟨htLe0, hqPLe0, _, hwPLe0⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH0
      dsimp only [FlatSessionPrologueCore.relocQNextCfg] at htLe0 hwPLe0
      have hMulP0 := Nat.mul_le_mul_left primStepCost hqPLe0
      have hMulPEq0 : primStepCost * qP + primStepCost * (qPRem - qP) = primStepCost * qPRem := by rw [← Nat.mul_add, Nat.add_sub_cancel' hqPLe0]
      have hAPtrLt : c_q.data.regs regAPtr < 15 * bankSz w := by
        have : 1 ≤ wordsFor w (c_q.data.regs regALen) := by rw [hALQ, hRawLenEq, wordsFor_succ hw0]; exact Nat.succ_pos _
        omega
      obtain ⟨s3, eR, hGs3, hpcS3, htS3, hmemS3, hqS3, htcS3, hFrS3⟩ :=
        fsp_bit0Router_exec (spec := spec_out) (maxTime := maxTime) hw1
          (by simpa using hProgRouter 0 (by simp)) (hProgRouter 1 (by simp)) (hProgRouter 2 (by simp))
          c_q hG_q hpcQ true (fsp_bit0_of_unpack_cons hw0 hUnpSQ) hAPtrLt (by omega)
      have hSCS3 : s3.data.regs fcSessCap = sessRem :=
        (hFrS3 fcSessCap (reg_ne_of_val (by fspm2_val))).trans ((hFrQ fcSessCap (fsp_notMem5_fA _)).trans hSC)
      cases sessRem with
      | zero =>
          obtain ⟨s4, eR3, hGs4, hpcS4, hDataS4, _, _, htS4⟩ :=
            fsp_capDec_zero_exec (spec := spec_out) (maxTime := maxTime) (hProgRouter 3 (by simp))
              s3 hGs3 hpcS3 hSCS3 (by omega)
          obtain ⟨c_done, eAb, hGDone, hpcDone, hAPD, hALD, hMemD, _, _, htD, hFrD⟩ :=
            fsp_abortSub_exec (spec := spec_out) (maxTime := maxTime) hProgAbort (by unfold Fits; omega)
              s4 hGs4 hpcS4 (by omega)
          rw [eR, eR3, eAb]
          have hFrDone : ∀ rg, rg ≠ regAPtr → rg ≠ regALen → rg ≠ regTmp1 → c_done.data.regs rg = c_q.data.regs rg :=
            fun rg n1 n2 n3 => by rw [hFrD rg n1 n2, hDataS4]; exact hFrS3 rg n3
          have hParDone : parentInv stP c_done := hParentPres hPar
            (fun rg hAbv => by obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact (hFrDone rg hS.1 hS.2.1 hS.2.2.2.2.2.2.2.1).trans (hFrQ rg (fsp_notMem5_abv hAbv)))
            (fun addr _ => by rw [hMemD, hDataS4, hmemS3, hmemQ])
          exact hExitH false stP cap0' cap1' 0 c_done hGDone hParDone
            ((hFrDone _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrQ _ (fsp_notMem5_cap 0)).trans hC0))
            ((hFrDone _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrQ _ (fsp_notMem5_cap 1)).trans hC1))
            hpcDone (by rw [hAPD, hALD, wordsFor_zero]; unfold Fits; omega)
            (fun x hx => by rw [hAPD, hALD, wordsFor_zero, Nat.add_zero] at hx; simp at hx)
            (by rw [hALD]; simp [unpackWords, wordsFor_zero]; rfl) (by omega) (Nat.zero_le _)
      | succ sessRem' =>
          have hSessMul : sessStepCost * (sessRem' + 1) = sessStepCost * sessRem' + sessStepCost := Nat.mul_succ _ _
          obtain ⟨s5, eR34, hGs5, hpcS5, hSCS5, hmemS5, hqS5, _, htS5, hFrS5'⟩ :=
            fsp_capDec_succ_exec (spec := spec_out) (maxTime := maxTime)
              (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))
              (fun cls => reg_ne_of_val (by fspm2_val))
              (hProgRouter 3 (by simp)) (hProgRouter 4 (by simp)) (by omega)
              (by unfold Fits at hCapFit ⊢; omega) s3 hGs3 hpcS3 hSCS3 (by omega)
          have hFrS5 : ∀ rg, rg ≠ fcSessCap → rg ≠ regTmp1 → s5.data.regs rg = c_q.data.regs rg :=
            fun rg n1 n2 => (hFrS5' rg n1).trans (hFrS3 rg n2)
          have hSQDiv : (BitCodec.encode sq).length / w ≤ n_sess := le_trans (Nat.div_le_self _ _) hSQLenLe
          obtain ⟨c_up, eBr, hGUp, hpcUp, hSRUp, hSOUp, hSLUp, hOPUp, hOLUp, hmemUp, hqUp, htUp, hFrUp⟩ :=
            flatR2SessBridgeCode_exec_sess (spec := spec_out) (maxTime := maxTime) G_geom hProgBridge
              (BitCodec.encode sq) s5 hGs5 hpcS5
              (by rw [hmemS5, hmemS3, hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)),
                    hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))]; exact hUnpSQ)
              (by rw [hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)),
                    hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))]; omega)
              (by rw [hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)), hALQ, hRawLenEq]
                  exact le_trans (wordsFor_mono w (by omega)) hSlotSess)
              (by rw [hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)), hALQ, hRawLenEq]
                  unfold Fits at hFitSess ⊢; omega)
              (by rw [hSessMul] at hT; omega)
          rw [eR, eR34, eBr]
          have hParUp : parentInv stP c_up := hParentPres hPar
            (fun rg hAbv => by
              obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
              rw [hFrUp rg (by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨isSavedAbove_ne_flatCtrl hAbv 18 (by decide), isSavedAbove_ne_flatCtrl hAbv 17 (by decide),
                  isSavedAbove_ne_flatCtrl hAbv 19 (by decide), hS.2.2.2.2.1, hS.2.2.2.2.2.1,
                  isSavedAbove_ne_sys_work hAbv (k := 5) (by decide) (by decide) (by decide), hS.2.2.2.2.2.2.1,
                  isSavedAbove_ne_sys_work hAbv (k := 21) (by decide) (by decide) (by decide),
                  isSavedAbove_ne_sys_work hAbv (k := 19) (by decide) (by decide) (by decide),
                  hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1⟩),
                hFrS5 rg (hFA _) hS.2.2.2.2.2.2.2.1, hFrQ rg (fsp_notMem5_abv hAbv)])
            (fun a hAbv => by
              rw [hmemUp, writeWords_out _ (upGQSlot w slotWords 0) _ a (by
                rw [packBits_length hw0]; have := le_trans (wordsFor_mono w (by omega : (BitCodec.encode sq).length ≤ n_sess + 1)) hSlotSess
                rcases fsp_isSavedMemAbove0_not_upGQ0 hAbv with h1 | h2; left; exact h1; right; omega),
                writeWords_out _ (flatSlot w slotWords 1) _ a (by
                  right; rw [packBits_length hw0]
                  have : wordsFor w (true :: BitCodec.encode sq).length ≤ slotWords := by simpa using le_trans (wordsFor_mono w (by omega)) hSlotSess
                  have := flatSlot_end_le_four_bank G_geom (s := 1) (by decide); have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega),
                hmemS5, hmemS3, hmemQ])
          have hUnpUp : unpackWords w c_up.data.mem (upGQSlot w slotWords 0) (BitCodec.encode sq).length = BitCodec.encode sq := by
            rw [hmemUp]; exact unpackWords_writeWords_packBits hw0 _ _ _
          have hC0Up : c_up.data.regs (capReg 0) = cap0' :=
            (hFrUp _ (reg_not_mem_of_val (by fspm2_val))).trans ((hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrQ _ (fsp_notMem5_cap 0)).trans hC0))
          have hC1Up : c_up.data.regs (capReg 1) = cap1' :=
            (hFrUp _ (reg_not_mem_of_val (by fspm2_val))).trans ((hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrQ _ (fsp_notMem5_cap 1)).trans hC1))
          let bRem := (2 * (tRem - tU) + primStepCost * (qPRem - qP) + sessStepCost * sessRem' + 12 * (wPRem - wP)) +
            tReserve + 25 + (21 * (n_sess + 1 + nAns_sess) + 11 + 2 + 6 + (2 * dispBound + 2))
          refine hStepGame sq stP cap0' cap1' bRem 0 c_up (fun ans s' => K_after ans (s', sessRem'))
            hPredSQ hSQLenLe hGUp hParUp hC0Up hC1Up hpcUp hOPUp hOLUp hUnpUp
            (by dsimp only [bRem] at htUp ⊢; have : tU ≤ tRem := by rw [hC0t] at htLe0; omega
                rw [hSessMul] at hT; omega)
            (Nat.zero_le _)
            (fun ans ansBits st' cap0'' cap1'' _ cRet hPairEnc hAnsLen hGRet hParRet hC0Ret hC1Ret
              hpcRet hALRet hUnpRet hAPGeRet hAPEndRet hSavedBRet hSavedMBRet hTimeRet _ => by
              have hAnsLeMax : ansBits.length ≤ nAns_sess := le_trans hAnsLen (hAnsSessLe sq hPredSQ hSQLenLe)
              have hFAEqRet : ∀ j : Fin (flatRShift + r_A), cRet.data.regs (fA j) = c_up.data.regs (fA j) :=
                fun j => hSavedBRet (fA j) (Or.inl ⟨j, rfl⟩)
              have hSLRet : cRet.data.regs fcR2SaveQLen = (BitCodec.encode sq).length + 1 := (hFAEqRet _).trans hSLUp
              have hSORet : cRet.data.regs fcR2SaveOut = c_q.data.regs regAOut :=
                (hFAEqRet _).trans (hSOUp.trans (hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))))
              have hSRRet : cRet.data.regs fcR2SaveRet = k :=
                (hFAEqRet _).trans (hSRUp.trans ((hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hRTQ))
              have hPhRet : cRet.data.regs fcR2SavePh = phIdx :=
                (hFAEqRet _).trans ((hFrUp _ (reg_not_mem_of_val (by fspm2_val))).trans
                  ((hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hPh)))
              let bits := BitCodec.encode (⟨.inr sq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')
              let ws := packBits w bits
              have hBitsEq : bits = (true :: BitCodec.encode sq) ++ ansBits := by
                change true :: BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') = _; rw [hPairEnc]; rfl
              have hRawSlot1 : unpackWords w cRet.data.mem (flatSlot w slotWords 1) (cRet.data.regs fcR2SaveQLen) = true :: BitCodec.encode sq := by
                rw [hSLRet]
                have hWL : wordsFor w ((BitCodec.encode sq).length + 1) ≤ slotWords := le_trans (wordsFor_mono w (by omega)) hSlotSess
                have hS1 := flatSlot_end_le_four_bank G_geom (s := 1) (by decide)
                have hCong : unpackWords w cRet.data.mem (flatSlot w slotWords 1) ((BitCodec.encode sq).length + 1) =
                    unpackWords w (writeWords s5.data.mem (flatSlot w slotWords 1) (packBits w (true :: BitCodec.encode sq)))
                      (flatSlot w slotWords 1) ((BitCodec.encode sq).length + 1) :=
                  unpackWords_congr w (flatSlot w slotWords 1) _ fun j hj => by
                    rw [hSavedMBRet _ (Or.inl (by omega)), hmemUp,
                      writeWords_out _ (upGQSlot w slotWords 0) _ _ (Or.inl (by unfold upGQSlot slotBase; omega))]
                rw [hCong]; simpa using unpackWords_writeWords_packBits hw0 s5.data.mem (flatSlot w slotWords 1) (true :: BitCodec.encode sq)
              obtain ⟨_, _, hIcoAns, _, hHA⟩ := hAnsAll ans
              obtain ⟨htLeA, hqPLeA, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
              have hWsLenEq : ws.length = wordsFor w (cRet.data.regs fcR2SaveQLen + cRet.data.regs regALen) := by
                rw [packBits_length hw0, hBitsEq, hSLRet, hALRet]; simp only [List.length_append, List.length_cons]
              have hOutEndB : cRet.data.regs fcR2SaveOut + wordsFor w (cRet.data.regs fcR2SaveQLen + cRet.data.regs regALen) ≤ 3 * bankSz w := by
                rw [hSORet, hAOQ, ← hWsLenEq]; have := fsp_bank_outEnd_le (bankBase := 2 * bankSz w) hIcoAns; dsimp only [ws, bits]; omega
              have hOutGeB : 2 * bankSz w ≤ cRet.data.regs fcR2SaveOut := by rw [hSORet, hAOQ]; exact fsp_bank_outGe w (2 * bankSz w) _
              obtain ⟨c_r1, eRet, hGR1, hpcR1, hOLR1, hmemR1, hqR1, htR1, hFrR1⟩ :=
                flatR2SessRetCode_exec (spec := spec_out) (maxTime := maxTime) G_geom hPQRetBody
                  cRet hGRet hpcRet (by rw [hSLRet]; exact le_trans (wordsFor_mono w (by omega)) hSlotSess)
                  hAPGeRet (by rw [hALRet]; rcases hAPEndRet with h1 | ⟨_, h2⟩ <;> omega)
                  hOutEndB (by rw [hSLRet, hALRet]; unfold Fits at hFitSess ⊢; omega)
                  (by rw [hSLRet, hALRet]; dsimp only [bRem] at hTimeRet; omega)
              rw [hRawSlot1, hALRet, hUnpRet, ← hBitsEq] at hOLR1 hmemR1
              obtain ⟨c_d, eTailIdx, hpcD, hRetIdxD, hmemD, hqD, htcD, htD, hFrD⟩ :=
                fsp_copyRetJumpIdx_exec (spec := spec_out) (maxTime := maxTime) G_geom.hw_lo
                  (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) hPhLt hPhLe3
                  (by simpa [flatR2SessRetCode_length] using hPQRetTail 0 (by simp))
                  (by simpa [flatR2SessRetCode_length, Nat.add_assoc] using hPQRetTail 1 (by simp))
                  PL.hProgIdx c_r1 hpcR1
                  ((hFrR1 _ (reg_not_mem_of_val (by fspm2_val))).trans hSRRet)
                  ((hFrR1 _ (reg_not_mem_of_val (by fspm2_val))).trans hPhRet)
                  (by rw [hSLRet, hALRet] at htR1; dsimp only [bRem] at hTimeRet; omega)
              rw [eRet, eTailIdx]
              have hDispTime : c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime := by
                rw [hSLRet, hALRet] at htR1; dsimp only [bRem] at hTimeRet htD ⊢; omega
              have hFrD_FA : ∀ j : Fin (flatRShift + r_A), c_d.data.regs (fA j) = cRet.data.regs (fA j) := fun j =>
                (hFrD (fA j) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans (hFrR1 (fA j) (reg_not_mem_of_val (by fspm2_val)))
              have hOutLenD : c_d.data.regs regOutLen = bits.length :=
                (hFrD _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hOLR1
              have hR2EqD : ∀ i : Fin R.r, c_d.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i := fun i =>
                (hFrD_FA _).trans ((hFAEqRet _).trans ((hFrUp _ (reg_not_mem_of_val (by fspm2_val))).trans
                  ((hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans (hRegsQ i))))
              have hBank2Ret : ∀ u < bankSz w, cRet.data.mem (2 * bankSz w + u) = c₀.data.mem u := fun u hu => by
                rw [hSavedMBRet _ (Or.inl (by omega)), hmemUp,
                  writeWords_out _ (upGQSlot w slotWords 0) _ _ (Or.inl (by unfold upGQSlot slotBase; omega)),
                  writeWords_out _ (flatSlot w slotWords 1) _ _ (Or.inl (by have := flatSlot_ge_three_bank w slotWords 1; omega)),
                  hmemS5, hmemS3]; exact hMemQ u hu
              have hMem2D : ∀ u < bankSz w, c_d.data.mem (2 * bankSz w + u) = writeWords c₀.data.mem (c₀.data.regs outR) ws u := fun u hu => by
                rw [hmemD, hmemR1]
                exact fsp_bank_writeWords_mem_eq (bankBase := 2 * bankSz w) (hSORet.trans hAOQ) hIcoAns hBank2Ret u hu
              refine hKAfter ans (st', sessRem') cap0'' cap1'' c_d (hpcD.trans hDispAt)
                hOutLenD hRetIdxD hR2EqD hMem2D hDispTime
                (fun c_after hpcA hmemA hqA htcA htA hOutLenA hFrA => ?_)
              have hAbvEq : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
                  IsSavedAbove 0 0 rg → c_after.data.regs rg = cRet.data.regs rg := fun rg hAbv => by
                obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
                rw [hFrA rg hS.2.2.2.2.2.2.2.1 (hFA _), hFrD rg hS.2.2.2.1 hS.2.2.2.2.2.2.2.1,
                  hFrR1 rg (by simp [hS.2.1, hS.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
                    hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1,
                    show rg ≠ regStage from isSavedAbove_ne_sys_work hAbv (k := 5) (by decide) (by decide) (by decide),
                    show rg ≠ regCur from isSavedAbove_ne_sys_work hAbv (k := 19) (by decide) (by decide) (by decide)])]
              have hMemOutEq : ∀ a, (a < 2 * bankSz w ∨ 3 * bankSz w ≤ a) → c_after.data.mem a = cRet.data.mem a :=
                fun a hB => by rw [hmemA, hmemD, hmemR1, writeWords_out _ _ ws a (by rw [hWsLenEq]; rcases hB with h | h <;> [left; right] <;> omega)]
              have hFAEqAfter : ∀ j : Fin (flatRShift + r_A),
                  (∀ i : Fin R.r, fA (r_R := rChain) j ≠ embFlatR2 hr₂ i) → c_after.data.regs (fA j) = c_up.data.regs (fA j) :=
                fun j hj => (hFrA (fA j) (reg_ne_of_val (by fspm2_val)) (hj outLen)).trans ((hFrD_FA j).trans (hFAEqRet j))
              refine ⟨(hAbvEq regZero (Or.inl rfl)).trans hGRet.hZero,
                (hAbvEq regOne (Or.inr (Or.inl rfl))).trans hGRet.hOne,
                (hAbvEq regW (Or.inr (Or.inr (Or.inl rfl)))).trans hGRet.hW,
                fun a _ => by rw [hmemA, hmemD]; exact hGR1.hMemFits a,
                fun a ha => by rw [htcA, htcD] at ha; exact hGR1.hTouched a ha,
                fun cls => by rw [hFrA _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)), hFrD _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))]; exact hGR1.hCapsFit cls,
                hParentPres hParRet hAbvEq (fun a hAbv => hMemOutEq a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))),
                by rw [hFrA _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)), hFrD _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)), hFrR1 _ (reg_not_mem_of_val (by fspm2_val)), hC0Ret],
                (hAbvEq (capReg 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by decide, rfl⟩))))).trans hC1Ret,
                (hFAEqAfter ⟨512 + 6, by unfold flatRShift; omega⟩ (fun _ => reg_ne_of_val (by fspm2_val))).trans
                  ((hFrUp _ (reg_not_mem_of_val (by fspm2_val))).trans ((hFrS5 _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hBk))),
                (hFrA fcR2SavePh (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans ((hFrD_FA _).trans hPhRet),
                (hFAEqAfter ⟨512 + 21, by unfold flatRShift; omega⟩ (fun _ => reg_ne_of_val (by fspm2_val))).trans ((hFrUp _ (reg_not_mem_of_val (by fspm2_val))).trans hSCS5),
                by omega,
                fun j h1 hOw h2 h3 h4 h5 h6 =>
                  (hFAEqAfter j h6).trans ((hFrUp (fA j) (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                    exact ⟨h4, h3, h5, reg_ne_of_val (by fspm2_val), reg_ne_of_val (by fspm2_val), reg_ne_of_val (by fspm2_val),
                      reg_ne_of_val (by fspm2_val), reg_ne_of_val (by fspm2_val), reg_ne_of_val (by fspm2_val),
                      reg_ne_of_val (by fspm2_val), reg_ne_of_val (by fspm2_val), reg_ne_of_val (by fspm2_val)⟩)).trans
                    ((hFrS5 (fA j) h2 (reg_ne_of_val (by fspm2_val))).trans ((hFrQ (fA j) (fsp_notMem5_fA j)).trans (hFrFA j h1 hOw h2 h3 h4 h5 h6)))),
                fun a ha => by
                  have hB : a < 2 * bankSz w ∨ 3 * bankSz w ≤ a := by
                    rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩; · left; exact h
                    · right; exact h
                    · right; have := flatSlot_ge_three_bank w slotWords 2; omega
                  have hLt4 : a < 4 * bankSz w := by
                    rcases ha with h | ⟨_, h⟩ | ⟨_, h⟩; · omega
                    · have := flatSlot_end_le_four_bank G_geom (s := 1) (by decide); omega
                    · exact h
                  rw [hMemOutEq a hB, hSavedMBRet a (Or.inl hLt4), hmemUp,
                    writeWords_out _ (upGQSlot w slotWords 0) _ a (Or.inl (by unfold upGQSlot slotBase; omega)),
                    writeWords_out _ (flatSlot w slotWords 1) _ a (by
                      rw [packBits_length hw0]
                      have : wordsFor w (true :: BitCodec.encode sq).length ≤ slotWords := by simpa using le_trans (wordsFor_mono w (by omega)) hSlotSess
                      have : flatSlot w slotWords 1 + slotWords = flatSlot w slotWords 2 := by unfold flatSlot; omega
                      rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩
                      · left; have := flatSlot_ge_three_bank w slotWords 1; omega
                      · left; exact h
                      · right; omega),
                    hmemS5, hmemS3, hmemQ]; exact hMem0 a ha,
                by rw [hSLRet, hALRet] at htR1; dsimp only [bRem] at hTimeRet htD ⊢
                   have : primStepCost * qP + primStepCost * (qPRem - qP) = primStepCost * qPRem := by rw [← Nat.mul_add, Nat.add_sub_cancel' hqPLeA]
                   omega⟩))
    -- hHalt
    (fun tU qP qG wP cap0' cap1' st outBits c₀' c_ex hPostH hpcE hALE hAPGe hAPEnd hUnpE
      hRegsE hMemE ⟨c_pre, hInvP, htE, _, htcE, hmemE, hFrE⟩ => by
      rcases st with ⟨stP, sessRem⟩
      obtain ⟨hZ, hO, hW, hMF, hTc, hCF, hPar, hC0, hC1, hBk, _, hSC, hSCLe, hFrFA, hMem0, hT⟩ := hInvP
      obtain ⟨htLe, hqPLe, hwPLe⟩ := hPostBounds _ _ _ _ _ _ hPostH.1.1
      have hMulP : primStepCost * qP + primStepCost * (qPRem - qP) = primStepCost * qPRem := by rw [← Nat.mul_add, Nat.add_sub_cancel' hqPLe]
      have hG_ex : GlobalStateInv w c_ex := fsp_mkGInv_bank (bankBase := 2 * bankSz w)
        ((hFrE _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hZ)
        ((hFrE _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hO)
        ((hFrE _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hW)
        (fun a ha => by rw [hmemE]; exact hMF a (by omega)) hMemE hPostH.1.2.2
        (fun a ha => by rw [htcE] at ha; exact hTc a ha)
        (fun cls => by rw [hFrE _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))]; exact hCF cls)
      have hParEx : parentInv stP c_ex := hParentPres hPar
        (fun rg hAbv => by obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrE rg hS.1 hS.2.1) (fun a _ => by rw [hmemE])
      exact hExit outBits c₀' (tU + 1 + wordsFor w outBits.length) qP qG wP stP sessRem cap0' cap1' c_ex
        hPostH.1.1 hPostH.1.2 htLe hqPLe hwPLe hSCLe hG_ex hParEx hpcE
        ((hFrE _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hC0)
        ((hFrE _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hC1)
        ((hFrE _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hBk)
        ((hFrE _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hSC)
        hALE hAPGe (by omega) hUnpE hRegsE hMemE
        (fun j h1 hOw h2 h3 h4 h5 h6 => (hFrE (fA j) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans (hFrFA j h1 hOw h2 h3 h4 h5 h6))
        (fun a ha => by rw [hmemE]; exact hMem0 a ha) (by omega))
    T₀ 0 0 0 cap0 cap1 (st₀, sessRem₀) c₀ c_in hFits0 hHalts' hCanon
    (by rw [hpcIn, hC0pc, callOff2_zero, Nat.add_zero]) hR2In hMem2In
    ⟨hGIn.hZero, hGIn.hOne, hGIn.hW, fun a _ => hGIn.hMemFits a, hGIn.hTouched, hGIn.hCapsFit,
      hParIn, hC0In, hC1In, hBk2In, hPhIn, hCapIn, le_rfl, fun _ _ _ _ _ _ _ _ => rfl,
      fun _ _ => rfl, by simp [hC0t]; omega⟩
  convert hMain using 2; funext res st'; cases res <;> rfl

theorem pure_ne_queryBind_m2 {ι : Type} {S : OracleSpec ι} {α : Type}
    (a : α) (q : S.Domain) (k : S.Range q → OracleComp S α) :
    (pure a : OracleComp S α) ≠ (liftM (OracleSpec.query (spec := S) q) >>= k) := by
  intro h
  have h0 : OracleComp.IsQueryBoundP (pure a : OracleComp S α) (fun _ => True) 0 := by simp
  rw [h, isQueryBoundP_query_bind_iff] at h0
  rcases h0.1 with hF | hGt
  · exact hF trivial
  · omega

theorem ramDataFits_of_stepWithin_next_m2 {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := G) w RAMMacros.none T p c)) :
    RAMDataFits w c'.data :=
  (Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramDataFits_ramStepWithin hFits hMem).1 c' rfl

set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
/-- **Unified parametric Stage-2 finish helper** (`doneEntryPC`): loads `[b, flip]` at Bank `2`,
sets `fcR2SavePh := 2`, runs `R.finishP` via `flatR2Phase2_exec_gen`, and delivers
`decodeOrDefault false outF` at `hDonePC`. Shared by both Model and CLI. -/
theorem flatR2Finish_exec_gen {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A w slotWords Q_P_tot n_sess nAns_sess wPCap maxTime abortPC dPC faultPC qUpPC hDonePC : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {G_geom : BankGeom w slotWords}
    {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
    {abortSubPC sessRouterPC sessBridgePC qRetPC : ℕ}
    {dispPCs : List ℕ} {dispBound primStepCost sessStepCost : ℕ}
    {Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop}
    {parentReserve : σ_ext → ℕ}
    {parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop}
    {stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)}
    {K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}
    (E : FlatR2Stage2Env (Q_P_tot := Q_P_tot) (ansSess := ansSess) (qPredSess := qPredSess)
      (n_sess := n_sess) (nAns_sess := nAns_sess) (wPCap := wPCap) (extraRets := extraRets)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) (p := p)
      HE G_geom R hr₂ abortSubPC sessRouterPC sessBridgePC qRetPC dispPCs
      dispBound primStepCost sessStepCost Rel_final parentReserve parentInv stepGame K_halt)
    (flip : Bool)
    (hFinSitesFit : (advQuerySitesAux 0 R.finishP).length < 2 ^ w)
    (doneEntryPC uFinPC : ℕ)
    (hUFinEq : doneEntryPC + 8 = uFinPC)
    (hProgLoad : ProgAt p doneEntryPC (flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++ [.const fcR2SavePh 2]))
    (hProgFin : ProgAt p uFinPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        uFinPC sessRouterPC hDonePC faultPC R.finishP))
    (hDisp2 : ∃ h2 : 2 < dispPCs.length, dispPCs[2]'h2 = relocCallDispPC2 uFinPC R.finishP)
    (hDispLe : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ dispBound)
    (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot R.r) (b : Bool)
    (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ)
    (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hwPRemLe : wPRem ≤ wPCap)
    (hFinPhase : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w R.finishP R.tFin R.tFin (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem) snap [b, flip] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ n_sess qPredSess true) R.finishP R.tFin
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) snap [b, flip])
    (hFitsSnap : RAMDataFits w snap.data)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in)
    (hpcIn : c_in.pc = doneEntryPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hBit2In : c_in.data.regs fcBit2 = if b then 1 else 0)
    (hCapIn : c_in.data.regs fcSessCap = sessRem₀) (hCapFit : Fits w sessRem₀)
    (hR2In : ∀ i : Fin R.r, c_in.data.regs (embFlatR2 hr₂ i) = snap.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap.data.mem u)
    (hTimeIn : c_in.time +
      (2 * tRem + primStepCost * qPRem + sessStepCost * sessRem₀ + 12 * wPRem) +
      parentReserve st₀ + 33 ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub HE.simMPrim
        (fun sq ⟨s, r⟩ K => match r with
          | 0 => K_halt false s
          | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
        (fun res ⟨s, _⟩ => K_halt res s)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap [b, flip] >>=
            fun res => pure (decodeOrDefault false res.1)))
        (st₀, sessRem₀)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hBGe2 : 2 ≤ bankSz w := by
    unfold bankSz; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ w - 4 by have := G_geom.hw_lo; omega); omega
  obtain ⟨hPLoadPair, hPSetPh⟩ := ProgAt.split_append hProgLoad
  obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := hFinPhase; have hCanonFin := hCFin c₀ hLoad
  obtain ⟨h2Lt, hDisp2Eq⟩ := hDisp2
  obtain ⟨c_lp, eLP, hpcLP, hmemLP, _, htcLP, htLP, hFrLP⟩ :=
    flatLoadBoolPairCode_exec (spec := spec_out) (maxTime := maxTime) fcBit2
      (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))
      b flip hw2 hPLoadPair (by unfold Fits; omega) c_in hpcIn hGIn.hOne hBit2In (by omega)
  have hFit2 : Fits w 2 := by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega
  let c_u := RAMCfg.mk uFinPC (c_lp.data.set fcR2SavePh 2) (c_lp.time + 1) c_lp.queries c_lp.touched
  have ePh : ramExec (spec := spec_out) w p maxTime c_lp = ramExec w p maxTime c_u := by
    simpa [c_u, hpcLP, hUFinEq] using exec_const (spec := spec_out) (maxTime := maxTime) c_lp
      (by rw [hpcLP]; simpa [flatLoadBoolPairCode_length] using hPSetPh 0 (by simp)) hFit2 (by rw [htLP]; omega)
  have hFrU : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ≠ fcR2SavePh → rg ≠ regTmp1 → rg ≠ regTmp2 → c_u.data.regs rg = c_in.data.regs rg :=
    fun rg nPh n1 n2 => by dsimp only [c_u, RAMData.set]; rw [Function.update_of_ne nPh]; exact hFrLP rg n1 n2
  have hP1 : (packBits w [b, flip]).length = 1 := by
    rw [packBits_length hw0]; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte, List.length_cons, List.length_nil]
    have h2w : 2 + w - 1 = 1 + w := by omega
    rw [h2w, Nat.add_div_right 1 hw0, Nat.div_eq_of_lt (by omega)]
  have hGU : GlobalStateInv w c_u := fsp_mkGInv_frame (W := [fcR2SavePh, regTmp1, regTmp2]) hGIn
    (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrU rg h.1 h.2.1 h.2.2)
    (reg_not_mem_of_val (by fspm2_val)) (reg_not_mem_of_val (by fspm2_val))
    (reg_not_mem_of_val (by fspm2_val)) (fun cls => reg_not_mem_of_val (by fspm2_val))
    (fun a => by
      change c_lp.data.mem a < 2 ^ w; rw [hmemLP]
      by_cases h0 : a = 2 * bankSz w
      · subst h0; simpa using (writeWords_in c_in.data.mem (2 * bankSz w) (2 :: packBits w [b, flip]) 0 (by simp)).symm ▸ hFit2
      · by_cases h1 : a = 2 * bankSz w + 1
        · subst h1; rw [writeWords_in c_in.data.mem (2 * bankSz w) (2 :: packBits w [b, flip]) 1 (by simp [hP1])]
          simp only [List.getElem_cons_succ]; exact packBits_mem_lt [b, flip] (List.getElem_mem (by omega))
        · rw [writeWords_out _ (2 * bankSz w) _ a (by simp only [List.length_cons, hP1]; omega)]; exact hGIn.hMemFits a)
    (fun a ha => by
      change a ∈ c_lp.touched at ha; rw [htcLP] at ha
      rcases Finset.mem_insert.1 ha with rfl | h1
      · omega
      · rcases Finset.mem_insert.1 h1 with rfl | h0
        · omega
        · exact hGIn.hTouched a h0)
  have hParU : parentInv st₀ c_u := E.hParentPres hParIn
    (fun rg hAbv => by obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrU rg (hFA _) hS.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.1)
    (fun a hAbv => by change c_lp.data.mem a = c_in.data.mem a; rw [hmemLP]; have := fsp_isSavedMemAbove0_not_lt4 hAbv
                      exact writeWords_out _ (2 * bankSz w) _ a (Or.inr (by simp [hP1]; omega)))
  have hRegsC0 : c₀.data.regs = snap.data.regs := by simp only [ramLoad] at hLoad; split_ifs at hLoad; cases hLoad; rfl
  have hMemC0 : c₀.data.mem = writeWords snap.data.mem 0 (2 :: packBits w [b, flip]) := by simp only [ramLoad] at hLoad; split_ifs at hLoad; cases hLoad; rfl
  have hMem2U : ∀ u < bankSz w, c_u.data.mem (2 * bankSz w + u) = c₀.data.mem u := fun u hu => by
    change c_lp.data.mem (2 * bankSz w + u) = _; rw [hmemLP, hMemC0]
    by_cases hIn : u < (2 :: packBits w [b, flip]).length
    · simpa using (writeWords_in c_in.data.mem (2 * bankSz w) (2 :: packBits w [b, flip]) u hIn).trans
        (writeWords_in snap.data.mem 0 (2 :: packBits w [b, flip]) u hIn).symm
    · rw [writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by omega)), writeWords_out _ 0 _ u (Or.inr (by omega))]; exact hMem2In u hu
  rw [eLP, ePh]
  have hEvalEq : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap [b, flip] >>=
      (fun res => pure (decodeOrDefault false res.1)) =
      (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin R.tFin c₀ >>=
        fun res => match res with | some (out, _) => pure (decodeOrDefault false out) | none => pure false) := by
    unfold evalRAMPhase ramRunPhase; simp only [hLoad, bind_assoc]
    exact bind_congr fun res => by cases res <;> simp [decodeOrDefault, BitCodec.decode]
  rw [hEvalEq, simulateQ_bind, foldSub_bind]
  have hBindK : (fun (res : Option (List Bool × RAMCfg R.r)) (st' : σ_ext × ℕ) =>
      foldSub HE.simMPrim (fun sq ⟨s, r⟩ K => match r with | 0 => K_halt false s | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
        (fun b' ⟨s, _⟩ => K_halt b' s)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (match res with | some (out, _) => pure (decodeOrDefault false out) | none => pure false)) st') =
      (fun (res : Option (List Bool × RAMCfg R.r)) (st' : σ_ext × ℕ) =>
        match res with | some (out, _) => K_halt (decodeOrDefault false out) st'.1 | none => K_halt false st'.1) := by
    funext res ⟨s, r⟩; cases res <;> simp [simulateQ_pure, foldSub_pure]
  rw [hBindK]
  refine flatR2Phase2_exec_gen E 2 h2Lt (by decide) uFinPC hDonePC R.finishP hDisp2Eq hFinSitesFit
    hDispLe hProgFin (tReserve := 0) (fun out _ st' => K_halt (decodeOrDefault false out) st'.1)
    (fun st' => K_halt false st'.1) (fun _ _ _ _ _ _ h => h) hwPRemLe snap [b, flip] c₀ hLoad hFitsSnap
    hHFin hCanonFin st₀ sessRem₀ cap0 cap1 c_u hGU hParU rfl
    ((hFrU _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hC0In)
    ((hFrU _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hC1In)
    ((hFrU _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hBk2In)
    (by simp [c_u, RAMData.set])
    ((hFrU _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans hCapIn)
    hCapFit
    (fun i => ((hFrU _ (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val)) (reg_ne_of_val (by fspm2_val))).trans (hR2In i)).trans (congrFun hRegsC0.symm i))
    hMem2U (by dsimp only [c_u]; rw [htLP]; omega)
    (fun outBits _ _ _ _ _ st' _ cap0' cap1' c_ex _ _ _ _ _ _ hGEx hParEx hpcEx hC0Ex hC1Ex _ _
      hALEx hAPGeEx hAPEndEx hUnpEx _ _ _ _ hTimeEx =>
      E.hExitH (decodeOrDefault false outBits) st' cap0' cap1' 0 c_ex hGEx hParEx hC0Ex hC1Ex hpcEx
        (by rw [hALEx]; unfold Fits; omega)
        (fun x hx => by rw [hALEx] at hx; have := (Finset.mem_Ico.1 hx).2; omega)
        (by rw [hALEx, hUnpEx]) (by omega) (Nat.zero_le _))

end ModelStage2Exec

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
