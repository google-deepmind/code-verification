/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import FlatCliSpec, FlatCliCtx, FlatCliMid, FlatCliDoneValid, FlatCliPausedInitValid, FlatCliPausedHandleValid, FlatCliPausedFinValid, FlatCliPausedR1OK, flatCliPrimStepCost2, flatCliSessStepCost, flatCliDispR2, RemDecN, flatR1QBufOK appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import FlatHybMPrimEnv, flatRShift, flatSlot, fc*, embFlatR1, embFlatR2, fAAdv, relocCallUnit2ALen, relocPhaseBitsTight, relocTransducer1BitsTight, relocTransducer2BitsTight appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets -- proof-setup: allow-public-import flatAdvQBridgeCode, flatAdvQRetCode, flatAdvHaltCode, flatR1GameQCode, flatR1GameRetCode, flatR2SessBridgeCode, flatR2SessRetCode appear in public code definitions
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import advUnitLenF, flatR2QBufOK appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A -- proof-setup: allow-public-import foldSub_capInrChal_eq, foldSub_liftMPrimToHybS0_eq, allGameQueriesShortWhere_of_ramCanon_true, support_evalRAMPhase_of_haltsFlat appear in public signatures and proofs
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import SubSkel, capInrChal appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AllGameQueriesShortWhere appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, liftMPrimToHybS0 appear in public definitions and signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` CLI Stage-2 Computation, Machine Code, & `R₂` Phase Engine (`FlatSessionPrologueCli2A`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Part 2A of the flat Bank-`0..3` 2-stage CLI prologue (`A → R₁ → R₂ → Session`):

1. **§1. Stage-2 Abstract Computations (`flatCliStage2R2Fin`, `flatCliStage2R1Run`,
   `flatCliStage2FinRun`, `flatCliStage2AdvLoop`, `flatCliStage2Raw`, `flatCliStage2Comp`):**
   * Supports Catch-C `respBits = []` early-abort in `R₂.{resumeP,handlePostP}`, hardware `Q_G2_tot`
     `SessGA` capping via `capInrChal Q_G2_tot`, and proves unconditional `AllGameQueriesShortWhere`
     (`flatCliStage2Comp_short`) for every `o : FlatCliCtx`.
2. **§2. Stage-2 Machine Code (`flatCliSubCode`, `numCallers = 1`), `ProgAllowed`, Tight Bit Bound,
   `flatCliSkel`, & Combined CLI Description-Bit Bound (`flatCli_combined_bits_le`):**
   * `natFieldBits (flatRShift + r_A) + prol.instrBitsBound + skel.instrBitsBound ≤
      ramLinkFactor * ramProgramBits p_A + 2 * relocTransducer1BitsTight R₁ +
      relocTransducer2BitsTight R₂ + flatCliProlSubGlue`
     (exponent **1** on `ramLinkFactor = 2^10`, down from `2^30`!).
3. **§3. Stage-2 `R₂` Phase Execution Engine (`flatCliR2Phase2_exec`, `flatCli_finish_exec`):**
   * Runs `R₂.{resumeP,handlePostP,finishP}` in Bank `2` with `fcHybOwner = 1`, routing `MPrimGA`
     through the shared caller-`0` `flatHybCallCode` + `hybRetPC` demux and `SessGA` through the
     5-instruction `fcSessCap` router + `flatR2SessBridgeCode` → `hStepGame` → `flatR2SessRetCode`,
     while preserving Banks `0, 1`, `flatSlot 0`, `flatSlot 2`, `embFlatR1`, `fAAdv`, and parent state.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg RAMData
  RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault
  evalRAMPhase natFieldBits packBits ramCanonQueriesWhere ramInstrBits ramLinkFactor ramLoad
  ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys exec_bin exec_branch_eq_false
  exec_branch_eq_true exec_const exec_copy exec_jump exec_load fA fR fR_ne_fA isProtectedCapReg
  linkRegs not_isProtectedCapReg_fA not_isProtectedCapReg_fR packBits_length packBits_mem_lt
  queryDispatchLen ramDataFits_ramLoad regALen regAOut regAPtr regBank regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length
  wordsFor_mono wordsFor_succ wordsFor_zero writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispBasePC advDispFuel advQuerySitesAux compileAdvUnit progAllowed_append
  ramCanonQueriesAt_at_query unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_length extractBoolBitCode_progAllowed idxTableCode idxTableCode_exec
  idxTableCode_length idxTableCode_progAllowed regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  isHubSavedReg_fA isHubSavedReg_regRetIdx regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  IsSavedAbove IsSavedMemAbove ProgSmallC bankSz extractBoolBitCode_progSmallC foldSub hrChain
  hubBuf1Addr hubBuf2Addr idxTableCode_progSmallC immCapC isHubSavedReg_of_isSavedAbove
  isSavedAbove_ne_sys_work isSavedMemAbove_not_hub rChain ramInstrBits_sum_le_of_progSmallC
  regSmall_fR_chain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB IsSavedBelow IsSavedMemBelow
  foldSub_bind foldSub_pure upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubSkel capInrChal)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybS0 hybS0CapBudget
  liftMPrimToHybS0)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (compileAdvUnit_instrSum_le_shifted
  fAShift natFieldBits_add_le_small relocPhaseBitsTight relocTransducer1BitsTight
  relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat embFlatR1 embFlatR2 embFlatR2_injective embFlatR2_ne_flatCtrl embFlatR2_ne_sys
  fAAdv fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel2P fcHybOwner fcHybSaveOut fcPaused
  fcR1SavePh fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl flatCtrl_ne_flatCtrl
  flatCtrl_ne_sys flatHybCallCode flatHybCallCode_length flatHybCallCode_progAllowed
  flatHybCallCode_progSmallC flatLoadBoolPairCode flatLoadBoolPairCode_exec
  flatLoadBoolPairCode_length flatLoadBoolPairCode_progAllowed flatLoadBoolPairCode_progSmallC
  flatLoadEmptyCode flatLoadEmptyCode_length flatLoadEmptyCode_progAllowed
  flatLoadEmptyCode_progSmallC flatLoadFlipCode flatLoadFlipCode_length
  flatLoadFlipCode_progAllowed flatLoadFlipCode_progSmallC flatRShift flatRShift_off_lt flatSlot
  flatSlot_end_le_four_bank flatSlot_ge_three_bank isHubSavedReg_flatCtrl isSavedAbove_ne_flatCtrl
  not_isProtectedCapReg_embFlatR1 not_isProtectedCapReg_embFlatR2 not_isProtectedCapReg_flatCtrl
  ramRunHaltsFlat ramRunHaltsFlat_counters_le ramRunHaltsFlat_mono regSmall_embFlatR1
  regSmall_embFlatR2 regSmall_flatCtrl relocCallUnit2A relocCallUnit2ALen
  relocCallUnit2A_exec_foldQB relocCallUnit2A_instrSum_le_sites_immCapC relocCallUnit2A_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_length flatAdvHaltCode_progAllowed flatAdvHaltCode_progSmallC flatAdvQBridgeCode
  flatAdvQBridgeCode_length flatAdvQBridgeCode_progAllowed flatAdvQBridgeCode_progSmallC
  flatAdvQRetCode flatAdvQRetCode_length flatAdvQRetCode_progAllowed flatAdvQRetCode_progSmallC
  flatR1GameQCode flatR1GameQCode_length flatR1GameQCode_progAllowed flatR1GameQCode_progSmallC
  flatR1GameRetCode flatR1GameRetCode_length flatR1GameRetCode_progAllowed
  flatR1GameRetCode_progSmallC flatR2SessBridgeCode flatR2SessBridgeCode_exec_mprim
  flatR2SessBridgeCode_exec_sess flatR2SessBridgeCode_length flatR2SessBridgeCode_progAllowed
  flatR2SessBridgeCode_progSmallC flatR2SessRetCode flatR2SessRetCode_exec
  flatR2SessRetCode_length flatR2SessRetCode_progAllowed flatR2SessRetCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatR2PrimLayout
  RAMKindBudgetAt advUnitLenF compileAdvUnit_length_eq_advUnitLenF
  compileAdvUnit_progAllowed_bounded fcSessCap flatModelDispR_ge_fin flatR2QBufOK
  ramRunHaltsFlat_with_dataFits relocCallUnit2A_progAllowed_bounded)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
  (allGameQueriesShortWhere_bind allGameQueriesShortWhere_capInrChal
  allGameQueriesShortWhere_liftMPrimToHybS0 allGameQueriesShortWhere_of_ramCanon_true
  allGameQueriesShortWhere_ramStepWithin_nonquery
  decode_of_flatR2QBufOK_true flatR2Finish_exec_gen flatR2Phase2_exec_gen
  ramStepWithin_nonquery_support support_evalRAMPhase_of_haltsFlat)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (decode_flatR1QBufOK)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  FlatCliDoneValid FlatCliMid FlatCliPausedFinValid FlatCliPausedHandleValid FlatCliPausedInitValid
  FlatCliPausedR1OK FlatCliSpec RemDecN flatCliDispR2 flatCliPrimStepCost2 flatCliSessStepCost
  flatR1QBufOK remDecN_pos remDecN_step)

/-! ## §1. Stage-2 Abstract Computations & Unconditional `AllGameQueriesShortWhere` -/

section Stage2Comp

/-- Runs `R₂.finishP` on `[b₂, flip]` over `MPrimGA ℓ Pt + SessGA ℓ` and decodes the output bit. -/
@[expose] def flatCliStage2R2Fin {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (w : ℕ) (R₂ : TwoStageRAMTransducer) (flip : Bool) (b₂ : Bool) (snap₂ : RAMSnapshot R₂.r) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool := do
  let (outF, _) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
    R₂.finishP R₂.tFin snap₂ [b₂, flip]
  pure (decodeOrDefault false outF)

/-- Stage-2 execution of a single `R₁` phase `p₁` starting from an arbitrary `RAMCfg r₁`, forwarding
`MPrimGA` queries directly and routing `G₁` queries through `R₂.handlePostP` (with Catch-C `[]`
early-abort returning `false` and `qFuel₂ = 0` falling back to `R₂.finishP` on `[false, flip]`). -/
@[expose] def flatCliStage2R1Run {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ : ℕ}
    (w : ℕ) (p₁ : RAMProgram r₁) (T₁ : ℕ) (R₂ : TwoStageRAMTransducer)
    (fPost : G₁.Domain → ℕ) (decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q) (flip : Bool)
    (onHalt : List Bool → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool) :
    ℕ → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool
  | 0, _, _, _ => pure false
  | fuel + 1, c_R1, qFuel₂, snap₂ =>
      match p₁[c_R1.pc]? with
      | some (.query ptr len outR outLen) =>
          let qLen := c_R1.data.regs len
          if c_R1.time + 1 + wordsFor w qLen ≤ T₁ then
            if Fits w (c_R1.data.regs ptr + wordsFor w qLen) then
              match BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
                  (unpackWords w c_R1.data.mem (c_R1.data.regs ptr) qLen) with
              | some (.inl pq, _) => do
                  let ans ← liftM (OracleSpec.query (spec := MPrimGA ℓ Pt + SessGA ℓ) (.inl pq))
                  let bits := BitCodec.encode (⟨.inl pq, ans⟩ :
                    Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                  let ws := packBits w bits
                  let c_R1' : RAMCfg r₁ :=
                    { pc := c_R1.pc + 1
                      data := ⟨Function.update c_R1.data.regs outLen bits.length,
                               writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
                      time := c_R1.time + 1 + wordsFor w qLen + ws.length
                      queries := c_R1.queries + 1
                      touched := c_R1.touched ∪
                        Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor w qLen) ∪
                        Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
                  if Fits w bits.length ∧ Fits w (c_R1.data.regs outR + ws.length) then
                    if c_R1'.time ≤ T₁ then
                      flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt fuel c_R1' qFuel₂ snap₂
                    else pure false
                  else pure false
              | some (.inr g1q, _) =>
                  match qFuel₂ with
                  | 0 => flatCliStage2R2Fin w R₂ flip false snap₂
                  | qFuel₂' + 1 => do
                      let (respBits, snap₂') ←
                        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                          R₂.handlePostP (fPost g1q) snap₂ (BitCodec.encode g1q)
                      match respBits with
                      | [] => pure false
                      | _ :: _ =>
                          let ans₁ := decR2 g1q respBits
                          let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
                            Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                          let ws := packBits w bits
                          let c_R1' : RAMCfg r₁ :=
                            { pc := c_R1.pc + 1
                              data := ⟨Function.update c_R1.data.regs outLen bits.length,
                                       writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
                              time := c_R1.time + 1 + wordsFor w qLen + ws.length
                              queries := c_R1.queries + 1
                              touched := c_R1.touched ∪
                                Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor w qLen) ∪
                                Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
                          if Fits w bits.length ∧ Fits w (c_R1.data.regs outR + ws.length) then
                            if c_R1'.time ≤ T₁ then
                              flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt fuel c_R1' qFuel₂' snap₂'
                            else pure false
                          else pure false
              | none => pure false
            else pure false
          else pure false
      | _ => do
          let st ← ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₁ p₁ c_R1
          match st with
          | .next c_R1' =>
              flatCliStage2R1Run w p₁ T₁ R₂ fPost decR2 flip onHalt fuel c_R1' qFuel₂ snap₂
          | .halt out c_R1' => onHalt out c_R1' qFuel₂ snap₂
          | .fault => pure false

/-- Stage-2 finish helper: loads `[b₁]` into `R₁.finishP`, runs `flatCliStage2R1Run`, and feeds
`decodeOrDefault false outFin` into `R₂.finishP`. -/
@[expose] def flatCliStage2FinRun {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (w : ℕ) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (fPost : G₁.Domain → ℕ) (decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q) (flip : Bool)
    (b₁ : Bool) (snap₁ : RAMSnapshot R₁.r) (qFuel₂ : ℕ) (snap₂ : RAMSnapshot R₂.r) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
  match ramLoad w snap₁ [b₁] with
  | none => pure false
  | some c₀_fin =>
      flatCliStage2R1Run (G₁ := G₁) w R₁.finishP R₁.tFin R₂ fPost decR2 flip
        (fun outFin _ _ snap₂' =>
          flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outFin) snap₂')
        R₁.tFin c₀_fin qFuel₂ snap₂

/-- Stage-2 adversary loop over `MPrimGA ℓ Pt + SessGA ℓ`: steps `p_A`, routes each `G₀` query
through `R₁.handleP` (nested over `R₂.handlePostP`), and runs `flatCliStage2FinRun` on halt or
`qFuelA_rem = 0`. -/
@[expose] def flatCliStage2AdvLoop {ιG0 ιG1 : Type} {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (w T_A : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (fStep1 : G₀.Domain → ℕ)
    (decR1 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q)
    (R₂ : TwoStageRAMTransducer) (fPost : G₁.Domain → ℕ)
    (decR2 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q) (flip : Bool) :
    ℕ → RAMCfg r_A → ℕ → RAMSnapshot R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool
  | 0, _, _, snap₁, qFuel₂, snap₂ =>
      flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
  | fuelA + 1, c_A, qFuelA_rem, snap₁, qFuel₂, snap₂ =>
      match p_A[c_A.pc]? with
      | some (.query ptr len outR outLen) =>
          let qLen := c_A.data.regs len
          if c_A.time + 1 + wordsFor w qLen ≤ T_A then
            if Fits w (c_A.data.regs ptr + wordsFor w qLen) then
              match BitCodec.decode (α := G₀.Domain)
                  (unpackWords w c_A.data.mem (c_A.data.regs ptr) qLen) with
              | some (g0q, _) =>
                  match qFuelA_rem with
                  | 0 => flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
                  | qFuelA' + 1 =>
                      let tStep₁ := fStep1 g0q
                      match ramLoad w snap₁ (BitCodec.encode g0q) with
                      | none => pure false
                      | some c₀_h =>
                          flatCliStage2R1Run (G₁ := G₁) w R₁.handleP tStep₁ R₂ fPost decR2 flip
                            (fun outR1 c_R1' qFuel₂' snap₂' =>
                              let ans₀ := decR1 g0q outR1
                              let bits := BitCodec.encode (⟨g0q, ans₀⟩ : Σ q', G₀.Range q')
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
                              let snap₁' : RAMSnapshot R₁.r := ⟨c_R1'.data, c_R1'.touched⟩
                              if Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) then
                                if c_A'.time ≤ T_A then
                                  flatCliStage2AdvLoop w T_A p_A R₁ fStep1 decR1 R₂ fPost decR2 flip
                                    fuelA c_A' qFuelA' snap₁' qFuel₂' snap₂'
                                else
                                  flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁' qFuel₂' snap₂'
                              else
                                flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁' qFuel₂' snap₂')
                            tStep₁ c₀_h qFuel₂ snap₂
              | none => flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
            else flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
          else flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂
      | _ => do
          let st ← ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A
          match st with
          | .next c_A' =>
              flatCliStage2AdvLoop w T_A p_A R₁ fStep1 decR1 R₂ fPost decR2 flip
                fuelA c_A' qFuelA_rem snap₁ qFuel₂ snap₂
          | .halt out _ =>
              flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip
                (decodeOrDefault false out) snap₁ qFuel₂ snap₂
          | .fault =>
              flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost decR2 flip false snap₁ qFuel₂ snap₂

/-- Raw Stage-2 CLI computation over `MPrimGA ℓ Pt + SessGA ℓ` for `o : FlatCliCtx`, guarded on the
exact invariant-validity witnesses so unreachable contexts return `pure false` (yielding
unconditional `AllGameQueriesShortWhere` for every `o`). -/
@[expose] noncomputable def flatCliStage2Raw {ιG0 ιG1 ιT1 ιT2 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
    (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (flip : Bool) (Q_P2_tot qFuel₂ : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
  open Classical in
  let fStep1 := stepFuel w R₁.tStep R₁.tStepK ws₁.game
  let fPost := stepFuel w R₂.tPost R₂.tPostK ws₂.game
  match o.2 with
  | .aborted => pure false
  | .done b₂ snap₂ =>
      if ∃ tR2 qP2 wP2, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2 then
        flatCliStage2R2Fin w R₂ flip b₂ snap₂
      else pure false
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      if ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedInitValid (Pt := Pt) (ℓ := ℓ) w counts0 R₁ qFuelA T_R1_tot Q_P1_tot
            Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
            InvR1 InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 then do
        let (respBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R₂.resumeP R₂.tRes snap₂ [flip]
        match respBits with
        | [] => pure false
        | _ :: _ =>
            let ans₁ := ws₂.game.decR g1q respBits
            let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
              Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
            let ws := packBits w bits
            let c_R1' : RAMCfg R₁.r :=
              { pc := c_R1.pc + 1
                data := ⟨Function.update c_R1.data.regs outLen1 bits.length,
                         writeWords c_R1.data.mem (c_R1.data.regs outR1) ws⟩
                time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws.length
                queries := c_R1.queries + 1
                touched := c_R1.touched ∪
                  Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∪
                  Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length) }
            if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + ws.length) then
              if c_R1'.time ≤ R₁.tInit then
                flatCliStage2R1Run (G₁ := G₁) w R₁.initP R₁.tInit R₂ fPost ws₂.game.decR flip
                  (fun _ c_R1_end qFuel₂' snap₂'' =>
                    let snap₁' : RAMSnapshot R₁.r := ⟨c_R1_end.data, c_R1_end.touched⟩
                    match ramLoad w (RAMSnapshot.empty r_A) [] with
                    | none =>
                        flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost ws₂.game.decR flip false
                          snap₁' qFuel₂' snap₂''
                    | some c_A0 =>
                        flatCliStage2AdvLoop w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPost
                          ws₂.game.decR flip T_A c_A0 qFuelA snap₁' qFuel₂' snap₂'')
                  fuelR1 c_R1' qFuel₂ snap₂'
              else pure false
            else pure false
      else pure false
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 _ =>
      if ∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedHandleValid (Pt := Pt) (ℓ := ℓ) w T_A Q_A Sp_A n_A ans_A p_A kindOf0
            R₁ ws₁ Q_P1_tot n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
            g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
            ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 then do
        let (respBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R₂.resumeP R₂.tRes snap₂ [flip]
        match respBits with
        | [] => pure false
        | _ :: _ =>
            let ans₁ := ws₂.game.decR g1q respBits
            let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
              Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
            let ws := packBits w bits
            let c_R1' : RAMCfg R₁.r :=
              { pc := c_R1.pc + 1
                data := ⟨Function.update c_R1.data.regs outLen1 bits.length,
                         writeWords c_R1.data.mem (c_R1.data.regs outR1) ws⟩
                time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws.length
                queries := c_R1.queries + 1
                touched := c_R1.touched ∪
                  Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∪
                  Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length) }
            let tStep₁ := fStep1 g0q
            if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + ws.length) then
              if c_R1'.time ≤ tStep₁ then
                flatCliStage2R1Run (G₁ := G₁) w R₁.handleP tStep₁ R₂ fPost ws₂.game.decR flip
                  (fun outR1 c_R1_end qFuel₂' snap₂'' =>
                    let ans₀ := ws₁.game.decR g0q outR1
                    let bits0 := BitCodec.encode (⟨g0q, ans₀⟩ : Σ q', G₀.Range q')
                    let ws0 := packBits w bits0
                    let c_A' : RAMCfg r_A :=
                      { pc := c_A.pc + 1
                        data := ⟨Function.update c_A.data.regs outLen0 bits0.length,
                                 writeWords c_A.data.mem (c_A.data.regs outR0) ws0⟩
                        time := c_A.time + 1 + wordsFor w (c_A.data.regs len0) + ws0.length
                        queries := c_A.queries + 1
                        touched := c_A.touched ∪
                          Finset.Ico (c_A.data.regs ptr0) (c_A.data.regs ptr0 + wordsFor w (c_A.data.regs len0)) ∪
                          Finset.Ico (c_A.data.regs outR0) (c_A.data.regs outR0 + ws0.length) }
                    let snap₁' : RAMSnapshot R₁.r := ⟨c_R1_end.data, c_R1_end.touched⟩
                    if Fits w bits0.length ∧ Fits w (c_A.data.regs outR0 + ws0.length) then
                      if c_A'.time ≤ T_A then
                        flatCliStage2AdvLoop w T_A p_A R₁ fStep1 ws₁.game.decR R₂ fPost
                          ws₂.game.decR flip fuelA c_A' qFuelA_rem snap₁' qFuel₂' snap₂''
                      else
                        flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost ws₂.game.decR flip false
                          snap₁' qFuel₂' snap₂''
                    else
                      flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ fPost ws₂.game.decR flip false
                        snap₁' qFuel₂' snap₂'')
                  fuelR1 c_R1' qFuel₂ snap₂'
              else pure false
            else pure false
      else pure false
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      if ∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
          FlatCliPausedFinValid (Pt := Pt) (ℓ := ℓ) w R₁ Q_P1_tot n_1 ansG1 kindOf1
            qG_fin g1KindFin R₂ Q_P2_tot InvPaused g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1
            rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2 then do
        let (respBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          R₂.resumeP R₂.tRes snap₂ [flip]
        match respBits with
        | [] => pure false
        | _ :: _ =>
            let ans₁ := ws₂.game.decR g1q respBits
            let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
              Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
            let ws := packBits w bits
            let c_R1' : RAMCfg R₁.r :=
              { pc := c_R1.pc + 1
                data := ⟨Function.update c_R1.data.regs outLen1 bits.length,
                         writeWords c_R1.data.mem (c_R1.data.regs outR1) ws⟩
                time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws.length
                queries := c_R1.queries + 1
                touched := c_R1.touched ∪
                  Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∪
                  Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length) }
            if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + ws.length) then
              if c_R1'.time ≤ R₁.tFin then
                flatCliStage2R1Run (G₁ := G₁) w R₁.finishP R₁.tFin R₂ fPost ws₂.game.decR flip
                  (fun outFin _ _ snap₂'' =>
                    flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outFin) snap₂'')
                  fuelR1 c_R1' qFuel₂ snap₂'
              else pure false
            else pure false
      else pure false

/-- Stage-2 `AdvSubWhere.comp` over `HybS0 w ℓ Pt + SessGA ℓ` with hardware `Q_G2_tot` `SessGA` cap. -/
@[expose] noncomputable def flatCliStage2Comp {ιG0 ιG1 ιT1 ιT2 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A K₀ K₁ : ℕ}
    (w T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ) (p_A : RAMProgram r_A)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (flip : Bool) (Q_P2_tot Q_G2_tot qFuel₂ : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) Bool :=
  capInrChal Q_G2_tot
    (liftMPrimToHybS0 w ℓ
      (flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
        qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
        Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o))

private theorem allGameQueriesShortWhere_evalRAMPhase_true_c2 {Pt : Type} [BitCodec Pt]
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

private theorem supportAnsAt_nonempty_c2 {ι : Type} {spec : OracleSpec ι}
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

private theorem qG_le_of_ramRunHaltsFlat {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S Q_Gb : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hPostG : ∀ o sn tU qP' qG' wP', post o sn tU qP' qG' wP' → qG' ≤ Q_Gb) :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post fuel qP qG wP c →
      qG ≤ Q_Gb
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, _, qG, _, c, ⟨_, _, _, _, _, hst⟩ => by
      obtain ⟨st, hMem⟩ := supportAnsAt_nonempty_c2 hNE
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)
      have hNext := hst st hMem
      cases st with
      | fault => exact False.elim hNext
      | halt out c' => exact hPostG _ _ _ _ _ _ hNext.2.2.2.2
      | next c' =>
          have hIH := qG_le_of_ramRunHaltsFlat hNE hPostG hNext
          split_ifs at hIH <;> omega

set_option maxHeartbeats 2800000 in
/-- Unconditional `AllGameQueriesShortWhere` for `flatCliStage2Comp` at every `o : FlatCliCtx`. -/
theorem flatCliStage2Comp_short {ιG0 ιG1 ιT1 ιT2 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
      nAns_sess : ℕ}
    {ans_A : G₀.Domain → ℕ}
    {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
    {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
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
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁
      qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1
      qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip
      qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess
      InvR1 InvPre InvPaused InvDone InvPost InvFin)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    AllGameQueriesShortWhere (HybS0 w ℓ Pt) (SessGA ℓ) (hybS0CapBudget (Pt := Pt) w ℓ) ansSess
      n_sess qPredSess
      (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁
        qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1
        qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip
        Q_P2_tot Q_G2_tot qFuel₂ InvR1 InvPaused InvDone o) := by
  refine allGameQueriesShortWhere_capInrChal (allGameQueriesShortWhere_liftMPrimToHybS0 ?_)
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hNE1 : ShortAnsNonemptyAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) :=
    fun q => by
      rcases q with pq | g1q
      · obtain ⟨a, ha⟩ := S.hShortNEMPrim pq; exact ⟨a, (shortAnsAt_sum_inl_iff _ _ _ _).2 ha⟩
      · obtain ⟨a, ha⟩ := S.hShortNEG1 g1q; exact ⟨a, (shortAnsAt_sum_inr_iff _ _ _ _).2 ha⟩
  have hR2FinShort : ∀ tR2 qP2 wP2 snap₂ b₂, InvFin tR2 qP2 wP2 snap₂ →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess
        (flatCliStage2R2Fin w R₂ flip b₂ snap₂) := fun tR2 qP2 wP2 snap₂ b₂ hIF =>
    allGameQueriesShortWhere_bind
      (allGameQueriesShortWhere_evalRAMPhase_true_c2 S.hLawMPrim S.hLawSess (S.hR2Fin tR2 qP2 wP2 snap₂ b₂ hIF).2)
      (fun _ _ => trivial)
  -- Phase-level `R₁` runner helper
  have hR1RunShort : ∀ (p₁ : RAMProgram R₁.r) (T₁ qG_max : ℕ) (g1KindOK : Fin K₁ → Prop)
      (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop)
      (hPostG : ∀ out sn t qP qG wP, post₁ out sn t qP qG wP → qG ≤ qG_max)
      (rem₁_0 : Fin K₁ → ℕ) (hKindBound : ∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_0 k₁)
      (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
        OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
      (hOnHalt : ∀ out c₁' t qP qG wP qF2' rem₁' tR2' qP2' wP2' snap₂',
        post₁ out ⟨c₁'.data, c₁'.touched⟩ t qP qG wP →
        RemDecN g1KindOK qG rem₁_0 rem₁' →
        InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' →
        AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess
          (onHalt out c₁' qF2' snap₂'))
      (fuelR1 qP qG wP qF2 tR2 qP2 wP2 : ℕ) (rem₁ : Fin K₁ → ℕ)
      (c_R1 : RAMCfg R₁.r) (snap₂ : RAMSnapshot R₂.r),
      ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
        post₁ fuelR1 qP qG wP c_R1 →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
        (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
        (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c_R1 →
      RemDecN g1KindOK qG rem₁_0 rem₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess
        (flatCliStage2R1Run (G₁ := G₁) w p₁ T₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
          ws₂.game.decR flip onHalt fuelR1 c_R1 qF2 snap₂) := by
    intro p₁ T₁ qG_max g1KindOK post₁ hPostG rem₁_0 hKindBound onHalt hOnHalt fuelR1
    induction fuelR1 with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial
    | succ fuelR1 ih =>
        intro qP qG wP qF2 tR2 qP2 wP2 rem₁ c_R1 snap₂ hH hC hDecN hIP
        unfold flatCliStage2R1Run
        cases hp : p₁[c_R1.pc]? with
        | none =>
            have hStepEq : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₁ p₁ c_R1 = pure .fault := by
              unfold ramStepWithin ramStep; simp [hp]
            rw [hStepEq, pure_bind]; trivial
        | some instr =>
            cases instr with
            | query ptr len outR outLen =>
                dsimp only
                by_cases hPre : c_R1.time + 1 + wordsFor w (c_R1.data.regs len) ≤ T₁
                · simp only [hPre, ↓reduceIte]
                  by_cases hFit : Fits w (c_R1.data.regs ptr + wordsFor w (c_R1.data.regs len))
                  · simp only [hFit, ↓reduceIte]
                    cases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
                        (unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) with
                    | none => trivial
                    | some qrem =>
                        rcases qrem with ⟨q, remQ⟩
                        have hQBuf : flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK (c_R1.data.regs len)
                            (unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len)) := by
                          have h1 := hC.1; rw [hp] at h1; exact h1 (by omega)
                        have hDQ := decode_flatR1QBufOK S.hLawMPrim S.hLawG1 hQBuf hDec
                        rcases q with pq | g1q
                        · have hBs : unpackWords w c_R1.data.mem (c_R1.data.regs ptr) (c_R1.data.regs len) =
                              false :: BitCodec.encode pq := hDQ
                          have hStepAns : ∀ (ans : (MPrimGA ℓ Pt).Range pq),
                              ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq ans →
                              let bits := BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
                              let ws := packBits w bits
                              let c_R1' : RAMCfg R₁.r :=
                                { pc := c_R1.pc + 1
                                  data := ⟨Function.update c_R1.data.regs outLen bits.length,
                                           writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
                                  time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len) + ws.length
                                  queries := c_R1.queries + 1
                                  touched := c_R1.touched ∪
                                    Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor w (c_R1.data.regs len)) ∪
                                    Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
                              Fits w bits.length ∧ Fits w (c_R1.data.regs outR + ws.length) ∧ c_R1'.time ≤ T₁ ∧
                              ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
                                (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
                                post₁ fuelR1 (qP + 1) qG
                                (wP + wordsFor w (c_R1.data.regs len) + ws.length) c_R1' ∧
                              ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
                                (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
                                (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c_R1' := by
                            intro ans hShP
                            have hSh : ShortAnsAt (MPrimGA ℓ Pt + G₁)
                                (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (.inl pq) ans :=
                              (shortAnsAt_sum_inl_iff _ _ _ _).2 hShP
                            have hStMem :
                                (let bits := BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
                                 let ws := packBits w bits
                                 let c_R1' : RAMCfg R₁.r :=
                                   { pc := c_R1.pc + 1
                                     data := ⟨Function.update c_R1.data.regs outLen bits.length,
                                              writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
                                     time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len) + ws.length
                                     queries := c_R1.queries + 1
                                     touched := c_R1.touched ∪
                                       Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor w (c_R1.data.regs len)) ∪
                                       Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
                                 if Fits w bits.length ∧ Fits w (c_R1.data.regs outR + ws.length) then
                                   if c_R1'.time ≤ T₁ then RAMStep.next c_R1' else RAMStep.fault
                                 else RAMStep.fault) ∈
                                supportAnsAt (spec := MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
                                  (ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T₁ p₁ c_R1) := by
                              unfold supportAnsAt ramStepWithin ramStep
                              have hPre' : c_R1.time + (1 + wordsFor w (c_R1.data.regs len)) ≤ T₁ := by omega
                              simp only [hp, MainSecurity.ramInstrPreCost, hPre', hFit, hDec, ↓reduceIte,
                                bind_assoc, simulateQ_bind]
                              refine (mem_support_bind_iff _ _ _).2 ⟨ans, ?_, ?_⟩
                              · change ans ∈ support (restrictAnsAt (spec := MPrimGA ℓ Pt + G₁)
                                  (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (.inr (.inl pq)))
                                simp only [restrictAnsAt, support_map, Set.mem_image]
                                exact ⟨⟨ans, hSh⟩, by simp, rfl⟩
                              · by_cases hF1 : Fits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')).length ∧
                                    Fits w (c_R1.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
                                · simp only [hF1]
                                  by_cases hT1 : c_R1.time + 1 + wordsFor w (c_R1.data.regs len) +
                                      (packBits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length ≤ T₁
                                  · simp [hT1, simulateQ_pure]
                                  · simp [hT1, simulateQ_pure]
                                · simp [hF1, pure_bind, simulateQ_pure]
                            have hResH := hH.2.2.2.2.2 _ hStMem
                            have hResC := hC.2 _ hStMem
                            dsimp only at hResH hResC
                            by_cases hF : Fits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')).length ∧
                                Fits w (c_R1.data.regs outR + (packBits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
                            · simp only [hF.1, hF.2, and_self, ↓reduceIte] at hResH hResC
                              by_cases hT' : c_R1.time + 1 + wordsFor w (c_R1.data.regs len) +
                                  (packBits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length ≤ T₁
                              · simp only [hT', ↓reduceIte] at hResH hResC
                                simp only [hp, hBs, List.head?_cons, beq_self_eq_true, Bool.not_true,
                                  Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hResH
                                have hWPEq : wP + (c_R1.time + 1 + wordsFor w (c_R1.data.regs len) +
                                    (packBits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length -
                                    c_R1.time - 1) =
                                    wP + wordsFor w (c_R1.data.regs len) +
                                    (packBits w (BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length := by
                                  omega
                                rw [hWPEq] at hResH
                                exact ⟨hF.1, hF.2, hT', hResH, hResC⟩
                              · simp only [hT', ↓reduceIte] at hResH
                            · simp only [hF, ↓reduceIte] at hResH
                          refine allGameQueriesShortWhere_bind
                            (show AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess
                                n_sess qPredSess (liftM (OracleSpec.query (spec := MPrimGA ℓ Pt + SessGA ℓ) (.inl pq))) from
                              fun _ _ => trivial)
                            (fun ans hAns => ?_)
                          have hShP : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq ans := by
                            change ans ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
                              (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
                              (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inr (.inl pq)))) at hAns
                            simp only [restrictAnsAt, simulateQ_spec_query, support_map, Set.mem_image] at hAns
                            rcases hAns with ⟨⟨a', ha'⟩, _, rfl⟩
                            exact (shortAnsAt_sum_inl_iff _ _ _ _).1 ha'
                          obtain ⟨hF1, hF2, hT', hHN, hCN⟩ := hStepAns ans hShP
                          simp only [hF1, hF2, and_self, hT', ↓reduceIte]
                          exact ih _ _ _ _ _ _ _ _ _ _ hHN hCN hDecN hIP
                        · obtain ⟨hK1, hG1Len, _, hBs⟩ := hDQ
                          have hStepAns : ∀ (ans : G₁.Range g1q),
                              ShortAnsAt G₁ ansG1 g1q ans →
                              let bits := BitCodec.encode (⟨.inr g1q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
                              let ws := packBits w bits
                              let c_R1' : RAMCfg R₁.r :=
                                { pc := c_R1.pc + 1
                                  data := ⟨Function.update c_R1.data.regs outLen bits.length,
                                           writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
                                  time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len) + ws.length
                                  queries := c_R1.queries + 1
                                  touched := c_R1.touched ∪
                                    Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor w (c_R1.data.regs len)) ∪
                                    Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
                              Fits w bits.length ∧ Fits w (c_R1.data.regs outR + ws.length) ∧ c_R1'.time ≤ T₁ ∧
                              ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ (bankSz w)
                                (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w)
                                post₁ fuelR1 qP (qG + 1) wP c_R1' ∧
                              ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
                                (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T₁
                                (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c_R1' := by
                            intro ans hShG
                            have hSh : ShortAnsAt (MPrimGA ℓ Pt + G₁)
                                (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (.inr g1q) ans :=
                              (shortAnsAt_sum_inr_iff _ _ _ _).2 hShG
                            have hStMem :
                                (let bits := BitCodec.encode (⟨.inr g1q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
                                 let ws := packBits w bits
                                 let c_R1' : RAMCfg R₁.r :=
                                   { pc := c_R1.pc + 1
                                     data := ⟨Function.update c_R1.data.regs outLen bits.length,
                                              writeWords c_R1.data.mem (c_R1.data.regs outR) ws⟩
                                     time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len) + ws.length
                                     queries := c_R1.queries + 1
                                     touched := c_R1.touched ∪
                                       Finset.Ico (c_R1.data.regs ptr) (c_R1.data.regs ptr + wordsFor w (c_R1.data.regs len)) ∪
                                       Finset.Ico (c_R1.data.regs outR) (c_R1.data.regs outR + ws.length) }
                                 if Fits w bits.length ∧ Fits w (c_R1.data.regs outR + ws.length) then
                                   if c_R1'.time ≤ T₁ then RAMStep.next c_R1' else RAMStep.fault
                                 else RAMStep.fault) ∈
                                supportAnsAt (spec := MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1)
                                  (ramStepWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none T₁ p₁ c_R1) := by
                              unfold supportAnsAt ramStepWithin ramStep
                              have hPre' : c_R1.time + (1 + wordsFor w (c_R1.data.regs len)) ≤ T₁ := by omega
                              simp only [hp, MainSecurity.ramInstrPreCost, hPre', hFit, hDec, ↓reduceIte,
                                bind_assoc, simulateQ_bind]
                              refine (mem_support_bind_iff _ _ _).2 ⟨ans, ?_, ?_⟩
                              · change ans ∈ support (restrictAnsAt (spec := MPrimGA ℓ Pt + G₁)
                                  (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (.inr (.inr g1q)))
                                simp only [restrictAnsAt, support_map, Set.mem_image]
                                exact ⟨⟨ans, hSh⟩, by simp, rfl⟩
                              · by_cases hF1 : Fits w (BitCodec.encode (⟨.inr g1q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')).length ∧
                                    Fits w (c_R1.data.regs outR + (packBits w (BitCodec.encode (⟨.inr g1q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
                                · simp only [hF1]
                                  by_cases hT1 : c_R1.time + 1 + wordsFor w (c_R1.data.regs len) +
                                      (packBits w (BitCodec.encode (⟨.inr g1q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length ≤ T₁
                                  · simp [hT1, simulateQ_pure]
                                  · simp [hT1, simulateQ_pure]
                                · simp [hF1, pure_bind, simulateQ_pure]
                            have hResH := hH.2.2.2.2.2 _ hStMem
                            have hResC := hC.2 _ hStMem
                            dsimp only at hResH hResC
                            by_cases hF : Fits w (BitCodec.encode (⟨.inr g1q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')).length ∧
                                Fits w (c_R1.data.regs outR + (packBits w (BitCodec.encode (⟨.inr g1q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length)
                            · simp only [hF.1, hF.2, and_self, ↓reduceIte] at hResH hResC
                              by_cases hT' : c_R1.time + 1 + wordsFor w (c_R1.data.regs len) +
                                  (packBits w (BitCodec.encode (⟨.inr g1q, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q'))).length ≤ T₁
                              · simp only [hT', ↓reduceIte] at hResH hResC
                                simp only [hp, hBs] at hResH
                                exact ⟨hF.1, hF.2, hT', hResH, hResC⟩
                              · simp only [hT', ↓reduceIte] at hResH
                            · simp only [hF, ↓reduceIte] at hResH
                          cases qF2 with
                          | zero => exact hR2FinShort _ _ _ snap₂ false (S.hR2PostToFin _ _ _ _ _ _ hIP)
                          | succ qF2' =>
                              obtain ⟨a0, ha0⟩ := S.hShortNEG1 g1q
                              obtain ⟨_, _, _, hH0, _⟩ := hStepAns a0 ha0
                              have hQGLt : qG < qG_max := by
                                have h1 := qG_le_of_ramRunHaltsFlat hNE1 hPostG hH0
                                omega
                              have hRemPos : 0 < rem₁ (kindOf1 g1q) :=
                                remDecN_pos hKindBound hDecN hQGLt hK1
                              have hDecNext : RemDecN g1KindOK (qG + 1) rem₁_0
                                  (Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)) :=
                                remDecN_step hKindBound hDecN hQGLt hK1
                              obtain ⟨hHPost, hCPost⟩ :=
                                S.hR2Post qF2' rem₁ tR2 qP2 wP2 snap₂ g1q hIP hRemPos hG1Len
                              refine allGameQueriesShortWhere_bind
                                (allGameQueriesShortWhere_evalRAMPhase_true_c2 S.hLawMPrim S.hLawSess hCPost)
                                (fun res hRes => ?_)
                              obtain ⟨tU, qP', _, wP', _, _, _, hOut⟩ :=
                                support_evalRAMPhase_of_haltsFlat hHPost res hRes
                              rcases res with ⟨respBits, snap₂'⟩
                              cases respBits with
                              | nil => trivial
                              | cons b0 tl =>
                                  rcases hOut with hNil | ⟨hRespLen, hPairEnc, hIPNext⟩
                                  · dsimp at hNil; cases hNil
                                  · have hSh1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
                                      shortAnsAt_of_pair_encode_append hRespLen hPairEnc
                                    obtain ⟨hF1, hF2, hT', hHN, hCN⟩ := hStepAns (ws₂.game.decR g1q (b0 :: tl)) hSh1
                                    simp only [hF1, hF2, and_self, hT', ↓reduceIte]
                                    exact ih _ _ _ qF2' _ _ _ _ _ snap₂' hHN hCN hDecNext hIPNext
                  · simp only [hFit, ↓reduceIte]; trivial
                · simp only [hPre, ↓reduceIte]; trivial
            | rand _ _ | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
                dsimp only
                have hNoQ : ∀ p l o ol, p₁[c_R1.pc]? ≠ some (.query p l o ol) := by simp [hp]
                refine allGameQueriesShortWhere_bind
                  (allGameQueriesShortWhere_ramStepWithin_nonquery hNoQ) fun st hSt => ?_
                obtain ⟨_, hStAns1⟩ := ramStepWithin_nonquery_support
                  (S₁ := MPrimGA ℓ Pt + G₁) (ans₁ := ansBudgetSum (mprimAnsBudget ℓ) ansG1) hNoQ st hSt
                cases st with
                | fault => trivial
                | halt out c₁' =>
                    have hHalt := hH.2.2.2.2.2 (.halt out c₁') hStAns1
                    exact hOnHalt out c₁' _ _ _ _ qF2 rem₁ tR2 qP2 wP2 snap₂ hHalt.2.2.2.2 hDecN hIP
                | next c_R1' =>
                    have hHN := hH.2.2.2.2.2 (.next c_R1') hStAns1
                    have hCN := hC.2 (.next c_R1') hStAns1
                    dsimp only at hHN
                    split at hHN
                    · rename_i p l o ol hpQ; exact absurd hpQ (hNoQ p l o ol)
                    · exact ih _ _ _ _ _ _ _ _ _ _ hHN hCN hDecN hIP
  -- Finish helper (`flatCliStage2FinRun`)
  have hFinRunShort : ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 snap₁ snap₂ b₁,
      InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess
        (flatCliStage2FinRun (G₁ := G₁) w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
          ws₂.game.decR flip b₁ snap₁ qF2 snap₂) := by
    intro fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 snap₁ snap₂ b₁ hIR1 hIP
    obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := S.hR1Fin fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ b₁ hIR1
    unfold flatCliStage2FinRun; rw [hLoad]
    exact hR1RunShort R₁.finishP R₁.tFin qG_fin g1KindFin _
      (fun _ _ _ _ _ _ h => h.2.2.2.1) rem₁ (S.hR1FinKindBound _ _ _ _ _ _ _ _ hIR1) _
      (fun out _ _ _ _ _ _ _ tR2' qP2' wP2' snap₂' _ _ hIP' =>
        hR2FinShort _ _ _ snap₂' (decodeOrDefault false out) (S.hR2PostToFin _ _ _ _ _ _ hIP'))
      R₁.tFin 0 0 0 qF2 tR2 qP2 wP2 rem₁ c₀ snap₂ hHFin (hCFin c₀ hLoad) (RemDecN.zero rem₁) hIP
  -- Adversary loop helper (`flatCliStage2AdvLoop`)
  have hAdvLoopShort : ∀ fuelA qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2
      (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r),
      ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G₀ w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A →
      InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
      InvPost qF2 rem₁ tR2 qP2 wP2 snap₂ →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess
        (flatCliStage2AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
          R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip fuelA c_A qFA snap₁ qF2 snap₂) := by
    intro fuelA; induction fuelA with
    | zero =>
        intro qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 _ snap₁ snap₂ _ _ _ hIR1 hIP
        exact hFinRunShort _ _ _ _ _ _ _ _ _ _ _ _ _ false hIR1 hIP
    | succ fuelA ih =>
        intro qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 c_A snap₁ snap₂ hH hC hK hIR1 hIP
        unfold flatCliStage2AdvLoop
        cases hp : p_A[c_A.pc]? with
        | none =>
            have hStepEq : ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A = pure .fault := by
              unfold ramStepWithin ramStep; simp [hp]
            rw [hStepEq, pure_bind]
            exact hFinRunShort _ _ _ _ _ _ _ _ _ _ _ _ _ false hIR1 hIP
        | some instr =>
            cases instr with
            | query ptr len outR outLen =>
                dsimp only
                by_cases hPre : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A
                · simp only [hPre, ↓reduceIte]
                  by_cases hFit : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len))
                  · simp only [hFit, ↓reduceIte]
                    cases hDec : BitCodec.decode (α := G₀.Domain)
                        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with
                    | none => exact hFinRunShort _ _ _ _ _ _ _ _ _ _ _ _ _ false hIR1 hIP
                    | some qrem =>
                        rcases qrem with ⟨g0q, remQ⟩
                        obtain ⟨hLenLe, hUnpEq, _, hCanonNext⟩ :=
                          ramCanonQueriesAt_at_query S.hLawG0 hC hp hPre hFit hDec
                        have hG0Len : (BitCodec.encode g0q).length ≤ n_A := by
                          have := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
                          rw [hUnpEq] at this; omega
                        have hKindStep : 0 < rem₀ (kindOf0 g0q) ∧
                            ∀ ans : G₀.Range g0q, ShortAnsAt G₀ ans_A g0q ans →
                              let bits := BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q')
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
                              RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA
                                (Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)) c_A' := by
                          unfold RAMKindBudgetAt AutoFlatlinkAdvLoop.RAMKindBudgetAt at hK
                          simp only [hp, hPre, hFit, hDec, ↓reduceIte] at hK
                          exact hK
                        have hHNextOf : ∀ ans : G₀.Range g0q, ShortAnsAt G₀ ans_A g0q ans →
                            let bits := BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q')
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
                            ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < bankSz w)
                              (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A' := by
                          intro ans hSh
                          have hStMem :
                              (let bits := BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q')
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
                              supportAnsAt (spec := G₀) ans_A
                                (ramStepWithin (spec := G₀) w RAMMacros.none T_A p_A c_A) := by
                            unfold supportAnsAt ramStepWithin ramStep
                            have hPre' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
                            simp only [hp, MainSecurity.ramInstrPreCost, hPre', hFit, hDec, ↓reduceIte,
                              bind_assoc, simulateQ_bind]
                            refine (mem_support_bind_iff _ _ _).2 ⟨ans, ?_, ?_⟩
                            · change ans ∈ support (restrictAnsAt (spec := G₀) ans_A (.inr g0q))
                              simp only [restrictAnsAt, support_map, Set.mem_image]
                              exact ⟨⟨ans, hSh⟩, by simp, rfl⟩
                            · by_cases hF1 : Fits w (BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q')).length ∧
                                  Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q'))).length)
                              · simp only [hF1]
                                by_cases hT1 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
                                    (packBits w (BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q'))).length ≤ T_A
                                · simp [hT1, simulateQ_pure]
                                · simp [hT1, simulateQ_pure]
                              · simp [hF1, pure_bind, simulateQ_pure]
                          have hRes := hH.2.2.2.2.2 _ hStMem
                          dsimp only at hRes
                          by_cases hF : Fits w (BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q')).length ∧
                              Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q'))).length)
                          · simp only [hF.1, hF.2, and_self, ↓reduceIte] at hRes
                            by_cases hT' : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
                                (packBits w (BitCodec.encode (⟨g0q, ans⟩ : Σ q', G₀.Range q'))).length ≤ T_A
                            · simp only [hT', ↓reduceIte] at hRes
                              exact ⟨hF.1, hF.2, hT', hRes⟩
                            · simp only [hT', ↓reduceIte] at hRes
                          · simp only [hF, ↓reduceIte] at hRes
                        cases qFA with
                        | zero => exact hFinRunShort _ _ _ _ _ _ _ _ _ _ _ _ _ false hIR1 hIP
                        | succ qFA' =>
                            obtain ⟨⟨c₀_h, hLoadH, hHH⟩, hCH⟩ :=
                              S.hR1Handle qFA' rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q hIR1 hKindStep.1 hG0Len
                            dsimp only; rw [hLoadH]
                            exact hR1RunShort R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q)
                              (qG_step g0q) (g1KindStep g0q) _
                              (fun _ _ _ _ _ _ h => h.2.2.2.1) rem₁
                              (S.hR1HandleKindBound _ _ _ _ _ _ _ _ g0q hIR1 hKindStep.1 hG0Len) _
                              (fun outR1 c_R1' _ _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂' hP hDec' hIP' => by
                                obtain ⟨_, _, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hP
                                have hSh0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q outR1) :=
                                  shortAnsAt_of_pair_encode_append hOutLen hPairEnc
                                obtain ⟨hFb, hFo, hT', hHN⟩ := hHNextOf (ws₁.game.decR g0q outR1) hSh0
                                simp only [hFb, hFo, and_self, hT', ↓reduceIte]
                                exact ih qFA' _ _ _ _ _ rem₁' qF2' tR2' qP2' wP2' _ _ snap₂'
                                  hHN (hCanonNext _ hSh0 hFb hFo hT') (hKindStep.2 _ hSh0 hFb hFo hT')
                                  (hIR1Next rem₁' hDec') hIP')
                              (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) 0 0 0 qF2 tR2 qP2 wP2 rem₁ c₀_h snap₂
                              hHH (hCH c₀_h hLoadH) (RemDecN.zero rem₁) hIP
                  · simp only [hFit, ↓reduceIte]
                    exact hFinRunShort _ _ _ _ _ _ _ _ _ _ _ _ _ false hIR1 hIP
                · simp only [hPre, ↓reduceIte]
                  exact hFinRunShort _ _ _ _ _ _ _ _ _ _ _ _ _ false hIR1 hIP
            | rand _ _ | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
                dsimp only
                have hNoQ : ∀ p l o ol, p_A[c_A.pc]? ≠ some (.query p l o ol) := by simp [hp]
                refine allGameQueriesShortWhere_bind
                  (allGameQueriesShortWhere_ramStepWithin_nonquery hNoQ) fun st hSt => ?_
                obtain ⟨hStG, hStAnsG⟩ :=
                  ramStepWithin_nonquery_support (S₁ := G₀) (ans₁ := ans_A) hNoQ st hSt
                cases st with
                | fault => exact hFinRunShort _ _ _ _ _ _ _ _ _ _ _ _ _ false hIR1 hIP
                | halt out _ => exact hFinRunShort _ _ _ _ _ _ _ _ _ _ _ _ _ (decodeOrDefault false out) hIR1 hIP
                | next c_A' =>
                    have hHN := hH.2.2.2.2.2 (.next c_A') hStAnsG
                    have hCN := hC.2 (.next c_A') hStAnsG
                    have hKN : RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A' := by
                      unfold RAMKindBudgetAt AutoFlatlinkAdvLoop.RAMKindBudgetAt at hK
                      split at hK
                      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
                      · exact hK c_A' hStG
                    exact ih qFA rem₀ tR1 qP1 qG1 wP1 rem₁ qF2 tR2 qP2 wP2 c_A' snap₁ snap₂ hHN hCN hKN hIR1 hIP
  -- Dispatch on the 5 variants of `o.2`
  rcases o with ⟨ctx, mid⟩
  cases mid with
  | aborted => unfold flatCliStage2Raw; trivial
  | done b₂ snap₂ =>
      unfold flatCliStage2Raw; dsimp only
      split_ifs with hEx
      · obtain ⟨tR2, qP2, wP2, _, hID⟩ := hEx
        exact hR2FinShort _ _ _ snap₂ b₂ (S.hR2DoneToFin _ _ _ _ hID)
      · trivial
  | pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 =>
      unfold flatCliStage2Raw; dsimp only
      split_ifs with hEx
      · obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2,
          _, _, _, _, _, _, hIPaused, qP_u, qG_u, wP_u, _, _, _, hKB, hDecN, hPausedR1⟩ := hEx
        obtain ⟨hHRes, hCRes⟩ := S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hIPaused
        refine allGameQueriesShortWhere_bind
          (allGameQueriesShortWhere_evalRAMPhase_true_c2 S.hLawMPrim S.hLawSess hCRes)
          (fun res hRes => ?_)
        obtain ⟨tU, qP', _, wP', _, _, _, hOut⟩ := support_evalRAMPhase_of_haltsFlat hHRes res hRes
        rcases res with ⟨respBits, snap₂'⟩
        cases respBits with
        | nil => trivial
        | cons b0 tl =>
            rcases hOut with hNil | ⟨hRespLen, hPairEnc, hIPost⟩
            · dsimp at hNil; cases hNil
            · have hSh1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
                shortAnsAt_of_pair_encode_append hRespLen hPairEnc
              obtain ⟨hF1, hF2, hT', _, hHR1, hCR1⟩ := hPausedR1 (ws₂.game.decR g1q (b0 :: tl)) hSh1
              simp only [hF1, hF2, and_self, hT', ↓reduceIte]
              refine hR1RunShort R₁.initP R₁.tInit qG_init g1KindInit _
                (fun _ _ _ _ _ _ h => h.2.2.2.1) counts1 hKB _ ?_
                fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ _ _ _ rem₁ _ snap₂' hHR1 hCR1 hDecN hIPost
              intro _ c_R1' _ _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂'' hP hDec' hIP'
              have hIR1 := hP.2.2.2.2.2 rem₁' hDec'
              obtain ⟨c_A0, hLoadA0, hHA0⟩ := S.hAdvHalts
              rw [hLoadA0]
              exact hAdvLoopShort T_A qFuelA counts0 _ _ _ _ rem₁' qF2' tR2' qP2' wP2'
                c_A0 ⟨c_R1'.data, c_R1'.touched⟩ snap₂'' hHA0 (S.hAdvCanon c_A0 hLoadA0)
                (S.hAdvKind c_A0 hLoadA0) hIR1 hIP'
      · trivial
  | pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 k0 =>
      unfold flatCliStage2Raw; dsimp only
      split_ifs with hEx
      · obtain ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2,
          _, _, hIPaused, hAdvOK, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
          _, _, _, _, _, _, hKB, hDecN, hPausedR1⟩ := hEx
        obtain ⟨hHRes, hCRes⟩ := S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hIPaused
        refine allGameQueriesShortWhere_bind
          (allGameQueriesShortWhere_evalRAMPhase_true_c2 S.hLawMPrim S.hLawSess hCRes)
          (fun res hRes => ?_)
        obtain ⟨tU, qP', _, wP', _, _, _, hOut⟩ := support_evalRAMPhase_of_haltsFlat hHRes res hRes
        rcases res with ⟨respBits, snap₂'⟩
        cases respBits with
        | nil => trivial
        | cons b0 tl =>
            rcases hOut with hNil | ⟨hRespLen, hPairEnc, hIPost⟩
            · dsimp at hNil; cases hNil
            · have hSh1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
                shortAnsAt_of_pair_encode_append hRespLen hPairEnc
              obtain ⟨hF1, hF2, hT', _, hHR1, hCR1⟩ := hPausedR1 (ws₂.game.decR g1q (b0 :: tl)) hSh1
              simp only [hF1, hF2, and_self, hT', ↓reduceIte]
              refine hR1RunShort R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q)
                (qG_step g0q) (g1KindStep g0q) _
                (fun _ _ _ _ _ _ h => h.2.2.2.1) rem₁_0 hKB _ ?_
                fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ _ _ _ rem₁ _ snap₂' hHR1 hCR1 hDecN hIPost
              intro outR1 c_R1' _ _ _ _ qF2' rem₁' tR2' qP2' wP2' snap₂'' hP hDec' hIP'
              obtain ⟨_, _, _, _, _, hOutLen, hPairEnc0, hIR1Next⟩ := hP
              have hSh0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q outR1) :=
                shortAnsAt_of_pair_encode_append hOutLen hPairEnc0
              obtain ⟨hFb0, hFo0, hT0', _, hHA', hCA', hKA'⟩ :=
                hAdvOK (ws₁.game.decR g0q outR1) hSh0
              simp only [hFb0, hFo0, and_self, hT0', ↓reduceIte]
              exact hAdvLoopShort fuelA qFuelA_rem rem₀ _ _ _ _ rem₁' qF2' tR2' qP2' wP2'
                _ ⟨c_R1'.data, c_R1'.touched⟩ snap₂'' hHA' hCA' hKA' (hIR1Next rem₁' hDec') hIP'
      · trivial
  | pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁ =>
      unfold flatCliStage2Raw; dsimp only
      split_ifs with hEx
      · obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2,
          _, _, hIPaused, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
          _, _, _, _, _, _, hKB, hDecN, hPausedR1⟩ := hEx
        obtain ⟨hHRes, hCRes⟩ := S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hIPaused
        refine allGameQueriesShortWhere_bind
          (allGameQueriesShortWhere_evalRAMPhase_true_c2 S.hLawMPrim S.hLawSess hCRes)
          (fun res hRes => ?_)
        obtain ⟨tU, qP', _, wP', _, _, _, hOut⟩ := support_evalRAMPhase_of_haltsFlat hHRes res hRes
        rcases res with ⟨respBits, snap₂'⟩
        cases respBits with
        | nil => trivial
        | cons b0 tl =>
            rcases hOut with hNil | ⟨hRespLen, hPairEnc, hIPost⟩
            · dsimp at hNil; cases hNil
            · have hSh1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
                shortAnsAt_of_pair_encode_append hRespLen hPairEnc
              obtain ⟨hF1, hF2, hT', _, hHR1, hCR1⟩ := hPausedR1 (ws₂.game.decR g1q (b0 :: tl)) hSh1
              simp only [hF1, hF2, and_self, hT', ↓reduceIte]
              refine hR1RunShort R₁.finishP R₁.tFin qG_fin g1KindFin _
                (fun _ _ _ _ _ _ h => h.2.2.2.1) rem₁_0 hKB _ ?_
                fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ _ _ _ rem₁ _ snap₂' hHR1 hCR1 hDecN hIPost
              intro outFin _ _ _ _ _ _ _ tR2' qP2' wP2' snap₂'' _ _ hIP'
              exact hR2FinShort _ _ _ snap₂'' (decodeOrDefault false outFin)
                (S.hR2PostToFin _ _ _ _ _ _ hIP')
      · trivial

end Stage2Comp

/-! ## §2. Stage-2 Machine Code (`flatCliSubCode`), `ProgAllowed`, Tight Bit Bound, & `flatCliSkel` -/

section CliStage2Code

/-- Offset from `basePC` to the `SessGA` answer return bridge `qRetPC` inside `flatCliSubCode`. -/
@[expose] def flatCliSubQRetOff {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) : ℕ :=
  relocCallUnit2ALen R₂.finishP + relocCallUnit2ALen R₂.resumeP +
    relocCallUnit2ALen R₁.initP + advUnitLenF p_A +
    relocCallUnit2ALen R₁.handleP + relocCallUnit2ALen R₁.finishP +
    relocCallUnit2ALen R₂.handlePostP + 365

/-- Exact PC-independent instruction count of `flatCliSubCode`. -/
@[expose] def flatCliSubLen {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) : ℕ :=
  flatCliSubQRetOff p_A R₁ R₂ + 140

/-- Single `PrimHub` return target of `flatCliSubCode` (at caller slot `0`, shared by `R₁` and `R₂`
via `fcHybOwner`). -/
@[expose] def flatCliSubRetTargets {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC : ℕ) : List ℕ :=
  [basePC + flatCliSubQRetOff p_A R₁ R₂ + 56 + 1 + 34]

/-- Stage-2 flat Bank-`0..3` CLI coroutine code (`depth = 0`, `numCallers = 1`, `entryOff = 0`)
supporting `fcPaused ∈ {0 (done), 1 (paused in R₁.{initP,handleP,finishP}), 2 (Stage-1 Catch-C abort)}`,
Stage-2 Catch-C `outBits = []` early-abort in `R₂.{resumeP,handlePostP}`, shared `PrimHub` caller `0`
demuxed via `fcHybOwner`, and 5-instruction pre-bridge `fcSessCap` enforcement (`Q_G2_tot` hardware
cap on `SessGA` queries). -/
@[expose] def flatCliSubCode {r_A : ℕ}
    (isCoin : Bool) (w slotWords Q_G2_tot : ℕ) (flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  let midMinus := if isCoin then 325 else 81
  let afterDPC := midPrimPC - midMinus
  let doneEntryPC := basePC + 4
  let uR2FinPC := doneEntryPC + 8
  let pausedEntryPC := uR2FinPC + relocCallUnit2ALen R₂.finishP
  let uR2ResPC := pausedEntryPC + 6
  let resAbortChkPC := uR2ResPC + relocCallUnit2ALen R₂.resumeP
  let r1GameRetPC := resAbortChkPC + 1
  let uR1InitPC := r1GameRetPC + 59
  let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
  let advBasePC := loadAdvPC + 2
  let advQBridgePC := advBasePC + advUnitLenF p_A
  let uR1HandlePC := advQBridgePC + 56
  let advQRetPC := uR1HandlePC + relocCallUnit2ALen R₁.handleP
  let advHaltPC := advQRetPC + 52
  let advFuelZeroPC := advHaltPC + 6
  let uR1FinPC := advHaltPC + 12
  let r1HaltPC := uR1FinPC + relocCallUnit2ALen R₁.finishP
  let r1FuelZeroPC := r1HaltPC + 6
  let abortSubPC := r1HaltPC + 8
  let r1QRouterPC := abortSubPC + 3
  let uR2PostPC := r1QRouterPC + 87
  let postAbortChkPC := uR2PostPC + relocCallUnit2ALen R₂.handlePostP
  let sessRouterPC := postAbortChkPC + 2
  let sessBridgePC := sessRouterPC + 5
  let qRetPC := sessBridgePC + 60
  let r1PrimCallPC := qRetPC + 53
  let r2PrimCallPC := r1PrimCallPC + 2
  let primCallPC := r2PrimCallPC + 1
  let hybRetPC := primCallPC + 69
  let r2DispIdxPC := hybRetPC + 1
  let r1DispIdxPC := r2DispIdxPC + 7
  let advDispPC := advDispBasePC advBasePC p_A
  let r1InitDispPC := relocCallDispPC2 uR1InitPC R₁.initP
  let r1HandleDispPC := relocCallDispPC2 uR1HandlePC R₁.handleP
  let r1FinDispPC := relocCallDispPC2 uR1FinPC R₁.finishP
  let r2ResDispPC := relocCallDispPC2 uR2ResPC R₂.resumeP
  let r2PostDispPC := relocCallDispPC2 uR2PostPC R₂.handlePostP
  let r2FinDispPC := relocCallDispPC2 uR2FinPC R₂.finishP
  [ .const fcSessCap Q_G2_tot,
    .branch (.eq fcPaused regZero) doneEntryPC,
    .branch (.eq fcPaused regOne) pausedEntryPC,
    .jump abortSubPC ] ++
  flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++
  [ .const fcR2SavePh 2 ] ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uR2FinPC sessRouterPC hDonePC faultPC R₂.finishP ++
  flatLoadFlipCode (2 * bankSz w) flip ++
  [ .const fcR2SavePh 0 ] ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uR2ResPC sessRouterPC resAbortChkPC faultPC R₂.resumeP ++
  [ .branch (.eq regALen regZero) abortSubPC ] ++
  flatR1GameRetCode w slotWords r1GameRetPC r1InitDispPC r1HandleDispPC r1FinDispPC faultPC ++
  relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
    uR1InitPC r1QRouterPC loadAdvPC faultPC R₁.initP ++
  flatLoadEmptyCode 0 ++
  compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    advBasePC advQBridgePC advHaltPC faultPC p_A ++
  flatAdvQBridgeCode w slotWords (bankSz w) 1 advQBridgePC advFuelZeroPC fcFuel1A fcR1SavePh ++
  relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
    uR1HandlePC r1QRouterPC advQRetPC faultPC R₁.handleP ++
  flatAdvQRetCode w slotWords advQRetPC advDispPC ++
  flatAdvHaltCode (bankSz w) 2 advHaltPC fcBit1 fcR1SavePh ++
  relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
    uR1FinPC r1QRouterPC r1HaltPC faultPC R₁.finishP ++
  extractBoolBitCode fcBit2 r1HaltPC ++
  [ .jump doneEntryPC,
    .const fcBit2 0,
    .jump doneEntryPC,
    .const regAPtr (2 * bankSz w),
    .const regALen 0,
    .jump hDonePC ] ++
  flatR1GameQCode w slotWords 1 r1QRouterPC r1PrimCallPC r1FuelZeroPC fcFuel2P ++
  relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
    uR2PostPC sessRouterPC postAbortChkPC faultPC R₂.handlePostP ++
  [ .branch (.eq regALen regZero) abortSubPC,
    .jump r1GameRetPC,
    .load regTmp1 regAPtr,
    .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regZero) sessBridgePC,
    .branch (.eq fcSessCap regZero) abortSubPC,
    .bin .sub fcSessCap fcSessCap regOne ] ++
  flatR2SessBridgeCode w slotWords sessBridgePC r2PrimCallPC qUpPC ++
  flatR2SessRetCode w slotWords qRetPC ++
  [ .copy regRetIdx fcR2SaveRet,
    .jump r2DispIdxPC,
    .const fcHybOwner 0,
    .jump primCallPC,
    .const fcHybOwner 1,
    .const (regHubCaller hrChain) 0 ] ++
  flatHybCallCode isCoin w afterDPC (primCallPC + 1) hybRetPC ++
  [ .branch (.eq fcHybOwner regZero) r1DispIdxPC ] ++
  idxTableCode fcR2SavePh regTmp1 0 [r2ResDispPC, r2PostDispPC, r2FinDispPC] faultPC ++
  idxTableCode fcR1SavePh regTmp1 0 [r1InitDispPC, r1HandleDispPC, r1FinDispPC] faultPC

@[simp] theorem flatCliSubCode_length {r_A : ℕ}
    (isCoin : Bool) (w slotWords Q_G2_tot : ℕ) (flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) :
    (flatCliSubCode isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
      basePC qUpPC hDonePC midPrimPC faultPC).length = flatCliSubLen p_A R₁ R₂ := by
  unfold flatCliSubCode flatCliSubLen flatCliSubQRetOff
  simp only [List.length_append, List.length_cons, List.length_nil,
    flatLoadBoolPairCode_length, relocCallUnit2A_length, flatLoadFlipCode_length,
    flatR1GameRetCode_length, flatLoadEmptyCode_length, compileAdvUnit_length_eq_advUnitLenF,
    flatAdvQBridgeCode_length, flatAdvQRetCode_length, flatAdvHaltCode_length,
    extractBoolBitCode_length, flatR1GameQCode_length, flatR2SessBridgeCode_length,
    flatR2SessRetCode_length, flatHybCallCode_length, idxTableCode_length]
  omega

theorem flatCliSubRetTargets_bounds {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC t : ℕ)
    (ht : t ∈ flatCliSubRetTargets p_A R₁ R₂ basePC) :
    basePC ≤ t ∧ t ≤ basePC + flatCliSubLen p_A R₁ R₂ := by
  simp only [flatCliSubRetTargets, List.mem_singleton] at ht
  subst ht; unfold flatCliSubLen flatCliSubQRetOff; omega

set_option maxHeartbeats 1600000 in
theorem flatCliSubCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (isCoin : Bool) (w slotWords Q_G2_tot : ℕ) (flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hQUp : tgtOK qUpPC) (hHD : tgtOK hDonePC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) (hGe21 : ∀ t, 21 ≤ t → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatCliSubCode isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
        basePC qUpPC hDonePC midPrimPC faultPC) := by
  have pAP : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have pAL : isProtectedCapReg (regALen (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have pRI : isProtectedCapReg (regRetIdx (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have pT1 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := flatRShift + r_A)) = false := rfl
  have pHC : isProtectedCapReg (regHubCaller (r_A := flatRShift + r_A) hrChain) = false := by
    simp [regHubCaller, not_isProtectedCapReg_fR]
  have mkU1 : ∀ uPC rPC ePC (p₀ : RAMProgram R₁.r), basePC ≤ uPC → tgtOK rPC → tgtOK ePC →
      ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
        (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w) uPC rPC ePC faultPC p₀) :=
    fun uPC rPC ePC p₀ h1 hR hE =>
      relocCallUnit2A_progAllowed_bounded (embFlatR1 hr₁) fcBank1 (fun i => not_isProtectedCapReg_embFlatR1 hr₁ i)
        (bankSz w) (bankSz w) uPC rPC ePC faultPC p₀ hR hE hFault (fun t ht _ => hGe t (by omega))
  have mkU2 : ∀ uPC rPC ePC (p₀ : RAMProgram R₂.r), basePC ≤ uPC → tgtOK rPC → tgtOK ePC →
      ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
        (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀) :=
    fun uPC rPC ePC p₀ h1 hR hE =>
      relocCallUnit2A_progAllowed_bounded (embFlatR2 hr₂) fcBank2 (fun i => not_isProtectedCapReg_embFlatR2 hr₂ i)
        (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀ hR hE hFault (fun t ht _ => hGe t (by omega))
  unfold flatCliSubCode; dsimp only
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
  · exact flatR1GameRetCode_progAllowed _ _ _ _ _ _ _ (hGe _ (by unfold relocCallDispPC2; omega))
      (hGe _ (by unfold relocCallDispPC2; omega)) (hGe _ (by unfold relocCallDispPC2; omega))
      hFault (fun t h1 _ => hGe t (by omega))
  · exact mkU1 _ _ _ _ (by omega) (hGe _ (by omega)) (hGe _ (by omega))
  · exact flatLoadEmptyCode_progAllowed _
  · exact compileAdvUnit_progAllowed_bounded _ _ _ _ _ _ _ _ _ _ _ _
      (fun k => by simp [fAAdv, fAShift, not_isProtectedCapReg_fA]) rfl rfl rfl rfl rfl
      (hGe _ (by omega)) (hGe _ (by omega)) hFault (fun t h1 _ => hGe t (by omega))
  · exact flatAdvQBridgeCode_progAllowed _ _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (hGe _ (by omega)) (fun t h1 _ => hGe t (by omega))
  · exact mkU1 _ _ _ _ (by omega) (hGe _ (by omega)) (hGe _ (by omega))
  · exact flatAdvQRetCode_progAllowed _ _ _ _ (hGe _ (by unfold advDispBasePC; omega)) (fun t h1 _ => hGe t (by omega))
  · exact flatAdvHaltCode_progAllowed _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (fun t h1 _ => hGe t (by omega))
  · exact mkU1 _ _ _ _ (by omega) (hGe _ (by omega)) (hGe _ (by omega))
  · exact extractBoolBitCode_progAllowed _ _ (by simp [fcBit2, not_isProtectedCapReg_flatCtrl]) (hGe _ (by omega))
  · simp [ProgAllowed, InstrAllowed, fcBit2, not_isProtectedCapReg_flatCtrl, pAP, pAL, hHD]
    exact hGe _ (by omega)
  · exact flatR1GameQCode_progAllowed _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (hGe _ (by omega)) (hGe _ (by omega)) (fun t h1 _ => hGe t (by omega))
  · exact mkU2 _ _ _ _ (by omega) (hGe _ (by omega)) (hGe _ (by omega))
  · simp [ProgAllowed, InstrAllowed, pT1, fcSessCap, not_isProtectedCapReg_flatCtrl]
    exact ⟨hGe _ (by omega), hGe _ (by omega), hGe _ (by omega), hGe _ (by omega)⟩
  · exact flatR2SessBridgeCode_progAllowed _ _ _ _ _ (hGe _ (by omega)) hQUp (fun t h1 _ => hGe t (by omega))
  · exact flatR2SessRetCode_progAllowed _ _ _ (fun t h1 _ => hGe t (by omega))
  · simp [ProgAllowed, InstrAllowed, pRI, pHC, fcHybOwner, not_isProtectedCapReg_flatCtrl]
    exact ⟨hGe _ (by omega), hGe _ (by omega)⟩
  · exact flatHybCallCode_progAllowed _ _ _ _ _ (hGe21 _ (by omega)) (hGe _ (by omega))
      (fun t h1 _ => hGe t (by omega))
  · simp [ProgAllowed, InstrAllowed]; exact hGe _ (by omega)
  · exact idxTableCode_progAllowed _ _ (by simp [pT1]) hFault 0 _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact hGe _ (by unfold relocCallDispPC2; omega)
  · exact idxTableCode_progAllowed _ _ (by simp [pT1]) hFault 0 _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact hGe _ (by unfold relocCallDispPC2; omega)

set_option maxHeartbeats 1800000 in
/-- Tight `< immCapC` description-bit bound for `flatCliSubCode`:
`512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ +
  relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
  relocPhaseBitsTight R₂.finishP + 255000`. -/
theorem flatCliSubCode_instrBits_le {r_A w slotWords Q_G2_tot : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin : Bool) (flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (hQGS : Q_G2_tot < immCapC)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + flatCliSubLen p_A R₁ R₂ + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFault : faultPC < immCapC) :
    ((flatCliSubCode isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
        basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
        relocPhaseBitsTight R₂.finishP + 255000 := by
  have hB : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (k := 2) (by decide)
  have hBSz : bankSz w < immCapC := by omega
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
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
  have mkB1 : ∀ uPC rPC ePC (p₀ : RAMProgram R₁.r),
      uPC + relocCallUnit2ALen p₀ < immCapC → rPC < immCapC → ePC < immCapC →
      ((relocCallUnit2A (embFlatR1 (r_A := r_A) hr₁) fcBank1 (bankSz w) (bankSz w) uPC rPC ePC faultPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p₀ := fun uPC rPC ePC p₀ h1 h2 h3 =>
    relocCallUnit2A_instrSum_le_sites_immCapC (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uPC rPC ePC faultPC p₀ (fun i => regSmall_embFlatR1 hr₁ i) (regSmall_flatCtrl 5 (by decide)) hBSz hBSz h1 h2 h3 hFault
  have mkB2 : ∀ uPC rPC ePC (p₀ : RAMProgram R₂.r),
      uPC + relocCallUnit2ALen p₀ < immCapC → rPC < immCapC → ePC < immCapC →
      ((relocCallUnit2A (embFlatR2 (r_A := r_A) hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p₀ := fun uPC rPC ePC p₀ h1 h2 h3 =>
    relocCallUnit2A_instrSum_le_sites_immCapC (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uPC rPC ePC faultPC p₀ (fun i => regSmall_embFlatR2 hr₂ i) (regSmall_flatCtrl 6 (by decide)) hB hBSz h1 h2 h3 hFault
  have hApp : ∀ {q₁ q₂ : RAMProgram (linkRegs rChain (flatRShift + r_A))} {a b : ℕ},
      (q₁.map ramInstrBits).sum ≤ a → (q₂.map ramInstrBits).sum ≤ b →
      ((q₁ ++ q₂).map ramInstrBits).sum ≤ a + b := fun h1 h2 => by
    simpa [List.map_append, List.sum_append] using Nat.add_le_add h1 h2
  unfold flatCliSubLen flatCliSubQRetOff at hEnd
  unfold flatCliSubCode; dsimp only
  refine le_trans (?_ : _ ≤
    500 * 4 + 500 * 7 + 500 * 1 + relocPhaseBitsTight R₂.finishP + 500 * 5 + 500 * 1 +
    relocPhaseBitsTight R₂.resumeP + 500 * 1 + 500 * 59 + relocPhaseBitsTight R₁.initP +
    500 * 2 + (512 * (p_A.map ramInstrBits).sum + 456) + 500 * 56 +
    relocPhaseBitsTight R₁.handleP + 500 * 52 + 500 * 12 + relocPhaseBitsTight R₁.finishP +
    500 * 5 + 500 * 6 + 500 * 87 + relocPhaseBitsTight R₂.handlePostP + 500 * 7 +
    500 * 60 + 500 * 51 + 500 * 6 + 500 * 68 + 500 * 1 + 500 * 7 + 500 * 7)
    (by unfold relocTransducer1BitsTight; omega)
  repeat apply hApp
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcSessCap, fcPaused, hQGS]; omega) le_rfl
  · exact hSm (flatLoadBoolPairCode_progSmallC fcBit2 (regSmall_flatCtrl 3 (by decide)) flip hB) (by rw [flatLoadBoolPairCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcR2SavePh, c2]) le_rfl
  · exact mkB2 _ _ _ _ (by omega) (by omega) hHD
  · exact hSm (flatLoadFlipCode_progSmallC flip hB) (by rw [flatLoadFlipCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_flatCtrl, fcR2SavePh, c0]) le_rfl
  · exact mkB2 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys]; omega) le_rfl
  · exact hSm (flatR1GameRetCode_progSmallC G_geom (hDispLt _ _ (by omega)) (hDispLt _ _ (by omega))
      (hDispLt _ _ (by omega)) hFault (by omega)) (by rw [flatR1GameRetCode_length])
  · exact mkB1 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (flatLoadEmptyCode_progSmallC c0) (by rw [flatLoadEmptyCode_length])
  · exact compileAdvUnit_instrSum_le_shifted flatRShift_off_lt _ _ _ _ p_A
      (by change _ + (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB _ _ _ _ p_A).length < 2 ^ 198
          rw [compileAdvUnit_length_eq_advUnitLenF]; unfold immCapC at hEnd; omega)
      (by unfold immCapC at hEnd; omega) (by unfold immCapC at hEnd; omega) (by unfold immCapC at hFault; omega)
  · exact hSm (flatAdvQBridgeCode_progSmallC G_geom fcFuel1A fcR1SavePh (regSmall_flatCtrl 7 (by decide))
      (regSmall_flatCtrl 16 (by decide)) hBSz c1 (by omega) (by omega)) (by rw [flatAdvQBridgeCode_length])
  · exact mkB1 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (flatAdvQRetCode_progSmallC G_geom (hAdvDispLt _ (by omega)) (by omega)) (by rw [flatAdvQRetCode_length])
  · exact hSm (flatAdvHaltCode_progSmallC fcBit1 fcR1SavePh (regSmall_flatCtrl 4 (by decide))
      (regSmall_flatCtrl 16 (by decide)) hBSz c2 (by omega)) (by rw [flatAdvHaltCode_length])
  · exact mkB1 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (extractBoolBitCode_progSmallC fcBit2 _ (regSmall_flatCtrl 3 (by decide)) (by omega)) (by rw [extractBoolBitCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcBit2, c0, hB, hHD]; omega) le_rfl
  · exact hSm (flatR1GameQCode_progSmallC G_geom fcFuel2P (regSmall_flatCtrl 9 (by decide))
      c1 (by omega) (by omega) (by omega)) (by rw [flatR1GameQCode_length])
  · exact mkB2 _ _ _ _ (by omega) (by omega) (by omega)
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcSessCap]; omega) le_rfl
  · exact hSm (flatR2SessBridgeCode_progSmallC G_geom (by omega) hQUp (by omega)) (by rw [flatR2SessBridgeCode_length])
  · exact hSm (flatR2SessRetCode_progSmallC G_geom (by omega)) (by rw [flatR2SessRetCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcR2SaveRet,
      fcHybOwner, regHubCaller, regSmall_fR_chain, c0, c1]; omega) le_rfl
  · exact hSm (flatHybCallCode_progSmallC G_geom isCoin
      (by have h45 : 45 < immCapC := (by unfold immCapC; decide); split_ifs <;> omega)
      (by omega) (by omega)) (by rw [flatHybCallCode_length])
  · exact hSm (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_flatCtrl, fcHybOwner]; omega) le_rfl
  · exact hSm (idxTableCode_progSmallC (regKey := fcR2SavePh) (regTmp := regTmp1) (startIdx := 0) (tgts := _) (faultPC := faultPC)
      (regSmall_flatCtrl 20 (by decide)) (regSmall_sys _)
      (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hFault fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> exact hDispLt _ _ (by omega)) (by rw [idxTableCode_length]; rfl)
  · exact hSm (idxTableCode_progSmallC (regKey := fcR1SavePh) (regTmp := regTmp1) (startIdx := 0) (tgts := _) (faultPC := faultPC)
      (regSmall_flatCtrl 16 (by decide)) (regSmall_sys _)
      (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hFault fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> exact hDispLt _ _ (by omega)) (by rw [idxTableCode_length]; rfl)

/-- Static `SubSkel` for `flatCliSubCode` (`numCallers = 1`, `entryOff = 0`, `qRetOff = flatCliSubQRetOff`). -/
@[expose] def flatCliSkel {r_A w slotWords Q_G2_tot : ℕ}
    (G_geom : BankGeom w slotWords) (isCoin : Bool) (flip : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (hQGS : Q_G2_tot < immCapC) (timeBudget Q_P_tot : ℕ) :
    SubSkel (flatRShift + r_A) where
  numCallers := 1
  mkRetTargets := flatCliSubRetTargets p_A R₁ R₂
  hRetLen _ := rfl
  codeLen := flatCliSubLen p_A R₁ R₂
  entryOff := 0
  qRetOff := flatCliSubQRetOff p_A R₁ R₂
  hEntryOff := Nat.zero_le _
  hQRetOff := by unfold flatCliSubLen flatCliSubQRetOff; omega
  mkCode := flatCliSubCode isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
  hCodeLen := flatCliSubCode_length isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
  hRetBounds := flatCliSubRetTargets_bounds p_A R₁ R₂
  hProgAllowed := fun basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD _ hFlt hGe hGe21 =>
    flatCliSubCode_progAllowed isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
      basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hFlt hGe hGe21
  instrBitsBound := 512 * (p_A.map ramInstrBits).sum +
    relocTransducer1BitsTight R₁ +
    relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
    relocPhaseBitsTight R₂.finishP + 255000
  hInstrBits := fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
    flatCliSubCode_instrBits_le G_geom isCoin flip p_A R₁ hr₁ R₂ hr₂ hQGS
      basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt
  timeBudget := timeBudget
  queryBudget := Q_P_tot

/-- Fixed Bank-`0..3` CLI 2-stage prologue + Stage-2 glue bits (`natFieldBits` shift + Stage-1 &
Stage-2 control/bridge/hub glue). -/
abbrev flatCliProlSubGlue : ℕ := 506000

/-- **Combined CLI 2-Stage (`A → R₁ → R₂`) Tight Description-Bit Bound:**
`natFieldBits (flatRShift + r_A) + prol.instrBitsBound + skel.instrBitsBound ≤
  ramLinkFactor * ramProgramBits p_A + 2 * relocTransducer1BitsTight R₁ +
  relocTransducer2BitsTight R₂ + flatCliProlSubGlue`
(exponent **1** on `ramLinkFactor = 2^10`, down from `2^30`!). -/
theorem flatCli_combined_bits_le {r_A : ℕ} (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) :
    natFieldBits (flatRShift + r_A) +
      (512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP +
        relocPhaseBitsTight R₂.chDoneP + 250000) +
      (512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
        relocPhaseBitsTight R₂.finishP + 255000) ≤
      ramLinkFactor * ramProgramBits p_A +
        2 * relocTransducer1BitsTight R₁ +
        relocTransducer2BitsTight R₂ + flatCliProlSubGlue := by
  have hShift : natFieldBits (flatRShift + r_A) ≤ natFieldBits r_A + 26 := by
    have h1 := natFieldBits_add_le_small (c := flatRShift) (by unfold flatRShift; decide) r_A
    omega
  have hProg : natFieldBits r_A + (p_A.map ramInstrBits).sum ≤ ramProgramBits p_A := by
    unfold ramProgramBits; omega
  have hLF : ramLinkFactor = 1024 := by decide
  unfold relocTransducer2BitsTight flatCliProlSubGlue
  rw [hLF]
  omega

end CliStage2Code

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A
